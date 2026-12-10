import CommHypLean.Countable.Distribution
import Mathlib.Probability.Distributions.Uniform

/-!
# The queue competition problem

Two queues `A`, `B` compete for arrivals by choosing service rules: where an arrival is placed,
whom to serve, how to move the waiting customers after a service (seminar slides 12–13 of
Joe Root, `reference/ref-queueCompetition`; note `QueueCompetitionNote/Problem.tex`, Section
"The queue competition problem").

Customers are rational: an arriving customer observes the state, knows both rules, and joins the
queue where its expected waiting time is shorter, taking into account where later customers go.
So how customers join is an equilibrium (`QueueProblem.IsJoiningEq`), not a primitive.

The state (the occupied slots of each queue) lives in a countable set, so distributions are
Mathlib's `PMF`. Continuous time is not formalized: the Lean object is the chain of states at
event times (arrivals at rate `λ`, services at rate `1` at each queue, merged into one stream
with rate `λ + 2`).

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/FinDist.lean`).
-/

open Classical
noncomputable section

/-! ## Queues, events, states, service rules -/

-- APPROVED (user, 2026-12-10)
/-- `Queue` is the set of queues `{A, B}`. -/
inductive Queue : Type
  | A : Queue
  | B : Queue
  deriving DecidableEq, Inhabited

/-- `Queue` is finite: its elements are `A` and `B`. -/
instance : Fintype Queue :=
  Fintype.mk {Queue.A, Queue.B} (by
    -- Step 1: every queue is `A` or `B`.
    intro q
    cases q <;> simp)

-- APPROVED (user, 2026-12-10)
/-- `Queue.other q` is the other queue `-q`. -/
def Queue.other : Queue → Queue
  | Queue.A => Queue.B
  | Queue.B => Queue.A

/-- `Queue.pickLower a b` names the queue with the lower value: `some A` if `a < b`, `some B` if
`b < a`, and `none` (a tie) if `a = b`. Used for joining by expected wait and by slot. -/
def Queue.pickLower {α : Type} [LinearOrder α] (a b : α) : Option Queue :=
  if a < b then some Queue.A else if b < a then some Queue.B else none

/-- `QueueEvent` is the kind of an event: an arrival `arr`, or a service event `svc q` at
queue `q`. -/
inductive QueueEvent : Type
  | arr : QueueEvent
  | svc : Queue → QueueEvent
  deriving DecidableEq

/-- `QueueEvent` is finite: its elements are `arr`, `svc A`, `svc B`. -/
instance : Fintype QueueEvent :=
  Fintype.mk {QueueEvent.arr, QueueEvent.svc Queue.A, QueueEvent.svc Queue.B} (by
    -- Step 1: every event is an arrival or a service at `A` or at `B`.
    intro e
    rcases e with _ | ⟨_ | _⟩ <;> simp)

/-! ## Histories: the general state -/

/-- `EventRecord` is the record of one event in a history: `arr q` is an arrival that joined
queue `q`; `svc q (some i)` is a service event at `q` that served customer `i`; `svc q none` is a
service event at `q` when `q` was empty (it does nothing). -/
inductive EventRecord : Type
  | arr : Queue → EventRecord
  | svc : Queue → Option ℕ → EventRecord
  deriving DecidableEq

/-- `History` is a history: the list of the event records so far, the newest first. The empty
list is the start, before any event. -/
abbrev History : Type := List EventRecord

/-- `History.numArrivals h` is the number of arrivals in the history `h`. Customers are numbered
`0, 1, 2, …` in arrival order, so this is also the number of the next customer to arrive. -/
def History.numArrivals : History → ℕ
  | [] => 0
  | EventRecord.arr _ :: h => History.numArrivals h + 1
  | EventRecord.svc _ _ :: h => History.numArrivals h

/-- `History.present h q` is the set of customers present at queue `q` after the history `h`:
the customers who joined `q` and have not been served yet. -/
def History.present : History → Queue → Finset ℕ
  | [], _ => ∅
  | EventRecord.arr q' :: h, q =>
      if q' = q then insert (History.numArrivals h) (History.present h q)
      else History.present h q
  | EventRecord.svc q' (some i) :: h, q =>
      if q' = q then Finset.erase (History.present h q) i else History.present h q
  | EventRecord.svc _ none :: h, q => History.present h q

/-- `QueueState` is the state `(S_A, S_B)`: `x q` is the finite set of occupied slots of
queue `q`. -/
abbrev QueueState : Type := Queue → Finset ℕ

/-- `ServiceRule` is a service rule for one queue. Each map takes the queue's own state `S`
first and the other queue's state `S'` second.
* `place S S'` is the free slot where an arrival goes (`α_q`);
* `select S S'` is the distribution of the slot served next (`σ_q`), on the occupied slots;
* `reassign T S'` moves the waiting customers after a service (`ρ_q`): it is applied to the set
  `T` of slots left after the service, and must be one-to-one on every set a service can leave.
  It does not see which slot was served. -/
structure ServiceRule : Type where
  place : Finset ℕ → Finset ℕ → ℕ
  place_free : ∀ (S S' : Finset ℕ), place S S' ∉ S
  select : Finset ℕ → Finset ℕ → PMF ℕ
  select_occupied : ∀ (S S' : Finset ℕ), Finset.Nonempty S →
    ∀ k : ℕ, k ∈ PMF.support (select S S') → k ∈ S
  reassign : Finset ℕ → Finset ℕ → ℕ → ℕ
  reassign_injOn : ∀ (S S' : Finset ℕ), Finset.Nonempty S →
    ∀ k : ℕ, k ∈ PMF.support (select S S') →
      Set.InjOn (reassign (Finset.erase S k) S') (↑(Finset.erase S k) : Set ℕ)

-- APPROVED (user, 2026-12-10)
/-- `QueueProblem` is a queue competition environment: the arrival rate `λ` (`arrRate`, with
`0 < λ < 2`); service rates are normalized to `1`. -/
structure QueueProblem : Type where
  arrRate : ℝ
  arrRate_pos : 0 < arrRate
  arrRate_lt_two : arrRate < 2

/-- `JoiningStrategy` is a joining strategy `β`, used by every arrival: `β x = some q` means an
arrival in state `x` joins queue `q`; `β x = none` means it is indifferent, and a fair coin
decides. -/
abbrev JoiningStrategy : Type := QueueState → Option Queue

/-! ## Dynamics -/

/-- `offer R q x` is the slot that queue `q` offers an arrival in state `x`:
`α_q(S_q, S_{-q})`, the placement of `q`'s rule applied to its own state and the other's. -/
def offer (R : Queue → ServiceRule) (q : Queue) (x : QueueState) : ℕ :=
  (R q).place (x q) (x (Queue.other q))

/-- `arriveAt R q x` is the state after an arrival in state `x` joins queue `q`: it is placed
in the slot `offer R q x`. -/
def arriveAt (R : Queue → ServiceRule) (q : Queue) (x : QueueState) : QueueState :=
  Function.update x q (insert (offer R q x) (x q))

/-- `serveAt R q x k` is the state after the customer in slot `k` of queue `q` is served in
state `x`: the slots `T = S_q \ {k}` remain, and every remaining customer moves by
`reassign T S_{-q}`. -/
def serveAt (R : Queue → ServiceRule) (q : Queue) (x : QueueState) (k : ℕ) : QueueState :=
  Function.update x q
    (Finset.image ((R q).reassign (Finset.erase (x q) k) (x (Queue.other q)))
      (Finset.erase (x q) k))

/-- `serve R q x` is the distribution of the state after a service at queue `q` in state `x`:
nothing happens if `q` is empty; otherwise a slot `k` is drawn from `select` and its customer is
served (`serveAt R q x k`). -/
def serve (R : Queue → ServiceRule) (q : Queue) (x : QueueState) : PMF QueueState :=
  if Finset.Nonempty (x q) then
    PMF.map (fun (k : ℕ) => serveAt R q x k) ((R q).select (x q) (x (Queue.other q)))
  else
    PMF.pure x
-- Short form: if S_q ≠ ∅ then serveAt R q x <$> σ_q(S_q, S_{-q}) else δ_x

/-- `serveTagged R q j y` is the distribution, after a service at queue `q` in state `y`, of the
new state together with what happens to a tagged customer in slot `j` of `q`: `none` if it is the
one served, and otherwise `some j'`, its new slot. The new state is distributed as in
`serve R q y`. -/
def serveTagged (R : Queue → ServiceRule) (q : Queue) (j : ℕ) (y : QueueState) :
    PMF (QueueState × Option ℕ) :=
  if Finset.Nonempty (y q) then
    PMF.map (fun (k : ℕ) => (serveAt R q y k,
        if k = j then none
        else some ((R q).reassign (Finset.erase (y q) k) (y (Queue.other q)) j)))
      ((R q).select (y q) (y (Queue.other q)))
  else
    PMF.pure (y, some j)
-- Short form: (fun k => (serveAt R q y k, if k = j then none else some (ρ j))) <$> σ_q

/-! ## The chain at event times -/

/-- `QueueProblem.eventWeight P e` is the probability that the next event is `e`:
`λ / (λ + 2)` for an arrival, `1 / (λ + 2)` for a service at each queue. -/
def QueueProblem.eventWeight (P : QueueProblem) : QueueEvent → ENNReal
  | QueueEvent.arr => ENNReal.ofReal (P.arrRate / (P.arrRate + 2))
  | QueueEvent.svc _ => ENNReal.ofReal (1 / (P.arrRate + 2))

/-- `QueueProblem.eventLaw P` is the distribution of the kind of the next event, with the
weights `QueueProblem.eventWeight P`. -/
def QueueProblem.eventLaw (P : QueueProblem) : PMF QueueEvent :=
  PMF.ofFintype (QueueProblem.eventWeight P) (by
    -- Step 1: write the sum over the three events.
    have h3 : (Finset.univ : Finset QueueEvent) =
        {QueueEvent.arr, QueueEvent.svc Queue.A, QueueEvent.svc Queue.B} := rfl
    rw [h3, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [QueueProblem.eventWeight]
    -- Step 2: combine the real numbers: `λ/(λ+2) + 1/(λ+2) + 1/(λ+2) = 1`.
    have hp : 0 < P.arrRate + 2 := by linarith [P.arrRate_pos]
    have h0 : 0 ≤ P.arrRate := le_of_lt P.arrRate_pos
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring)

/-- `QueueProblem.step P R β x` is the transition kernel of the chain at event times under the
rule profile `R` and the joining strategy `β`: draw the next event; an arrival joins `β x` (or,
if `β x = none`, a queue drawn by a fair coin); a service at `q` uses `serve R q`. -/
def QueueProblem.step (P : QueueProblem) (R : Queue → ServiceRule) (β : JoiningStrategy)
    (x : QueueState) : PMF QueueState :=
  PMF.bind (QueueProblem.eventLaw P) (fun (e : QueueEvent) =>
    match e with
    | QueueEvent.arr =>
        PMF.map (fun (u : Queue) => arriveAt R (Option.getD (β x) u) x)
          (PMF.uniformOfFintype Queue)
    | QueueEvent.svc q => serve R q x)
-- Short form: eventLaw P >>= fun e => match e with
--   | arr => (fun u => arriveAt R ((β x).getD u) x) <$> uniform | svc q => serve R q x

/-- `QueueProblem.stateLaw P R β n` is the distribution `μ_n` of the state after `n` events,
starting from empty queues. -/
def QueueProblem.stateLaw (P : QueueProblem) (R : Queue → ServiceRule) (β : JoiningStrategy) :
    ℕ → PMF QueueState
  | 0 => PMF.pure (fun (_ : Queue) => ∅)
  | n + 1 => PMF.bind (QueueProblem.stateLaw P R β n) (QueueProblem.step P R β)
-- Short form: μ_{n+1} = μ_n >>= step P R β

/-- `joinProb β q x` is the probability `j_q(x)` that an arrival in state `x` joins queue `q`
under the joining strategy `β`: `1` if `β x = some q`, `0` if `β x = some (-q)`, `1/2` if
`β x = none`. -/
def joinProb (β : JoiningStrategy) (q : Queue) (x : QueueState) : ℝ :=
  match β x with
  | some q' => if q' = q then 1 else 0
  | none => 1 / 2

/-- `QueueProblem.shareAverage P R β q n` is the average, over the first `n` events, of the
expected joining probability of queue `q`: `(1/n) ∑_{k<n} 𝔼[j_q ; μ_k]`, under the rule profile
`R` and the joining strategy `β`. It lies in `[0, 1]`. -/
def QueueProblem.shareAverage (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) (q : Queue) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, PMF.E (QueueProblem.stateLaw P R β k) (joinProb β q)
-- Short form: a_n = (1/n) ∑_{k<n} 𝔼[j_q ; μ_k]

/-- `QueueProblem.lowerShare P R β q` is the lower arrival share of queue `q`: the `liminf` of the
averages `QueueProblem.shareAverage`, the long-run share `q` is sure to get. It always exists
(the averages lie in `[0, 1]`), and it equals the limit when the averages converge. -/
def QueueProblem.lowerShare (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) (q : Queue) : ℝ :=
  Filter.liminf (fun (n : ℕ) => QueueProblem.shareAverage P R β q n) Filter.atTop
-- Short form: liminf a_n

/-- `QueueProblem.upperShare P R β q` is the upper arrival share of queue `q`: the `limsup` of
the averages `QueueProblem.shareAverage`, the most `q` can get in the long run. It always exists,
and it equals the limit when the averages converge. -/
def QueueProblem.upperShare (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) (q : Queue) : ℝ :=
  Filter.limsup (fun (n : ℕ) => QueueProblem.shareAverage P R β q n) Filter.atTop
-- Short form: limsup a_n

/-! ## Two service rules -/

/-- `ServiceRule.fcfs` is first come, first served: an arrival takes the lowest free slot, the
lowest occupied slot is served, and everyone still waiting moves up one slot (`k ↦ k - 1`). -/
def ServiceRule.fcfs : ServiceRule where
  place := fun (S _ : Finset ℕ) => Nat.find (Infinite.exists_notMem_finset S)
  place_free := by
    -- Step 1: `Nat.find` returns a slot that satisfies `· ∉ S`.
    intro S _
    exact Nat.find_spec (Infinite.exists_notMem_finset S)
  select := fun (S _ : Finset ℕ) =>
    if h : Finset.Nonempty S then PMF.pure (Finset.min' S h) else PMF.pure 0
  select_occupied := by
    -- Step 1: the selection is the point mass at `min' S`, which lies in `S`.
    intro S _ h k hk
    simp only [h, dite_true, PMF.support_pure, Set.mem_singleton_iff] at hk
    exact hk ▸ Finset.min'_mem S h
  reassign := fun (_ _ : Finset ℕ) (k : ℕ) => k - 1
  reassign_injOn := by
    -- Step 1: the served slot is `min' S`, so every remaining slot is at least 1.
    intro S _ h k hk a ha b hb hab
    simp only [h, dite_true, PMF.support_pure, Set.mem_singleton_iff] at hk
    subst hk
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
    have ha1 : 1 ≤ a := by
      have := Finset.min'_le S a ha.1
      omega
    have hb1 : 1 ≤ b := by
      have := Finset.min'_le S b hb.1
      omega
    -- Step 2: `k ↦ k - 1` is injective on slots `≥ 1`.
    simp only at hab
    omega

/-- `ServiceRule.ledger` is the ledger rule (for queue `A`, against an FCFS queue `B` of length
`k_B = |S_B|`, the other queue's state `S'`): an arrival takes the largest free slot `l < k_B`
if there is one, and otherwise the lowest free slot. Selection and reassignment are those of
FCFS. -/
def ServiceRule.ledger : ServiceRule :=
  { ServiceRule.fcfs with
    place := fun (S S' : Finset ℕ) =>
      if h : Finset.Nonempty (Finset.range (Finset.card S') \ S) then
        Finset.max' (Finset.range (Finset.card S') \ S) h
      else
        Nat.find (Infinite.exists_notMem_finset S)
    place_free := by
      intro S S'
      by_cases h : Finset.Nonempty (Finset.range (Finset.card S') \ S)
      · -- Step 1: some free slot below `k_B`; the largest one is free.
        simp only [h, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (Finset.max'_mem (Finset.range (Finset.card S') \ S) h)).2
      · -- Step 2: otherwise the lowest free slot, as in FCFS.
        simp only [h, ↓reduceDIte]
        exact Nat.find_spec (Infinite.exists_notMem_finset S) }
-- Short form: { fcfs with place := max of the free slots below k_B, else the lowest free slot }

/-- `vsFCFS r` is the rule profile in which queue `A` uses the service rule `r` and queue `B`
uses FCFS. -/
def vsFCFS (r : ServiceRule) : Queue → ServiceRule
  | Queue.A => r
  | Queue.B => ServiceRule.fcfs

/-! ## Customers: expected waiting time and joining equilibrium -/

/-- `QueueProblem.taggedStep P R β q z` is one event of the chain with a tagged customer in
queue `q`. `z = (y, some j)`: the state is `y` and the tagged customer waits in slot `j` of `q`;
`z = (y, none)`: it has been served, which is absorbing. Arrivals and services move `y` as in
`QueueProblem.step`; a service at `q` may serve the tagged customer (`serveTagged`). -/
def QueueProblem.taggedStep (P : QueueProblem) (R : Queue → ServiceRule) (β : JoiningStrategy)
    (q : Queue) (z : QueueState × Option ℕ) : PMF (QueueState × Option ℕ) :=
  match z with
  | (y, none) => PMF.pure (y, none)
  | (y, some j) =>
      PMF.bind (QueueProblem.eventLaw P) (fun (e : QueueEvent) =>
        match e with
        | QueueEvent.arr =>
            PMF.map (fun (u : Queue) => (arriveAt R (Option.getD (β y) u) y, some j))
              (PMF.uniformOfFintype Queue)
        | QueueEvent.svc q' =>
            if q' = q then serveTagged R q j y
            else PMF.map (fun (y' : QueueState) => (y', some j)) (serve R q' y))
-- Short form: (y, none) ↦ δ; (y, some j) ↦ eventLaw P >>= (arrival: tag kept;
--   service at q: serveTagged; service at -q: tag kept)

/-- `QueueProblem.taggedLaw P R β q x n` is the distribution, after `n` events, of the chain with
a tagged customer who arrived in state `x` and joined queue `q` (placed in the slot
`offer R q x`), while every later arrival follows `β`. -/
def QueueProblem.taggedLaw (P : QueueProblem) (R : Queue → ServiceRule) (β : JoiningStrategy)
    (q : Queue) (x : QueueState) : ℕ → PMF (QueueState × Option ℕ)
  | 0 => PMF.pure (arriveAt R q x, some (offer R q x))
  | n + 1 => PMF.bind (QueueProblem.taggedLaw P R β q x n) (QueueProblem.taggedStep P R β q)
-- Short form: ν_0 = δ_(arriveAt R q x, offer R q x), ν_{n+1} = ν_n >>= taggedStep P R β q

/-- `QueueProblem.expectedWait P R β q x` is the expected waiting time `W_q(x)` of a customer who
arrives in state `x` and joins queue `q`, while every later arrival follows `β`: the expected
time from its arrival to its own service event. Let `τ` be the number of events until it is
served. Then `𝔼[τ] = ∑_{n ≥ 0} P(τ > n)`, where `P(τ > n)` is the probability that it is still
waiting after `n` events, and each event takes expected time `1 / (λ + 2)`. The value lies in
`[1, ∞]`: at least one service event is needed, and it is `∞` when `𝔼[τ] = ∞`, in particular
when the customer may never be served. -/
def QueueProblem.expectedWait (P : QueueProblem) (R : Queue → ServiceRule) (β : JoiningStrategy)
    (q : Queue) (x : QueueState) : ENNReal :=
  (∑' n : ℕ, PMF.toOuterMeasure (QueueProblem.taggedLaw P R β q x n)
      {z : QueueState × Option ℕ | z.2 ≠ none})
    / ENNReal.ofReal (P.arrRate + 2)
-- Short form: W_q(x) = (∑ₙ P(still waiting after n events)) / (λ + 2)

/-- `CanArise R x` says the state `x` can arise under the rule profile `R`: it is reached from
the empty state by arrivals that join any queue and by services (each with a selection of
positive probability). Every state a customer can face, including after its own choice of
queue, is of this kind. -/
inductive CanArise (R : Queue → ServiceRule) : QueueState → Prop
  /-- The empty state can arise. -/
  | start : CanArise R (fun (_ : Queue) => ∅)
  /-- After a state that can arise, an arrival may join any queue `q`. -/
  | arrival (q : Queue) (x : QueueState) :
      CanArise R x → CanArise R (arriveAt R q x)
  /-- After a state that can arise, a service at `q` may lead to any state of positive
  probability. -/
  | service (q : Queue) (x y : QueueState) :
      CanArise R x → y ∈ PMF.support (serve R q x) → CanArise R y

/-- `QueueProblem.IsJoiningEq P R β` says `β` is a joining equilibrium for the rule profile `R`:
at every state `x` that can arise under `R`, an arrival joins the queue with the strictly
shorter expected wait (computed while later arrivals follow `β` itself), and is indifferent
(`none`, so the fair coin decides) if the two expected waits are equal, also when both are
infinite. -/
def QueueProblem.IsJoiningEq (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) : Prop :=
  ∀ x : QueueState, CanArise R x →
    β x = Queue.pickLower (QueueProblem.expectedWait P R β Queue.A x)
      (QueueProblem.expectedWait P R β Queue.B x)
-- Short form: ∀ x that can arise, β x = pickLower (W_A x) (W_B x)

/-- `QueueProblem.favorableLowerShare P R` is queue `A`'s payoff under the rule profile `R` with
the note's selection assumption (the joining equilibrium most favorable to `A`), judged by lower
shares: the supremum, not necessarily attained, of `A`'s lower shares over all joining
equilibria. It is `0`, the lowest possible share, if `R` has no joining equilibrium (Lean's
`sSup ∅ = 0`). -/
def QueueProblem.favorableLowerShare (P : QueueProblem) (R : Queue → ServiceRule) : ℝ :=
  sSup {s : ℝ | ∃ β : JoiningStrategy,
    QueueProblem.IsJoiningEq P R β ∧ s = QueueProblem.lowerShare P R β Queue.A}

/-- `QueueProblem.favorableUpperShare P R` is the same as `QueueProblem.favorableLowerShare P R`
but judged by upper shares: the supremum of `A`'s upper shares over all joining equilibria
(`0` if there is none). -/
def QueueProblem.favorableUpperShare (P : QueueProblem) (R : Queue → ServiceRule) : ℝ :=
  sSup {s : ℝ | ∃ β : JoiningStrategy,
    QueueProblem.IsJoiningEq P R β ∧ s = QueueProblem.upperShare P R β Queue.A}

/-! ## The best response to FCFS and the competition game -/

/-- `QueueProblem.IsBestResponseToFCFS P r` says the service rule `r` is a best response of
queue `A` to FCFS: every service rule `r'`, judged by its favorable upper share, does no better
than `r` judged by its favorable lower share. When the shares have limits, this says that `r`
maximizes `A`'s favorable share; when they do not, no rule is dropped. (Taking `r' = r` shows
that the favorable upper and lower shares of `r` must be equal.) -/
def QueueProblem.IsBestResponseToFCFS (P : QueueProblem) (r : ServiceRule) : Prop :=
  ∀ r' : ServiceRule,
    QueueProblem.favorableUpperShare P (vsFCFS r') ≤ QueueProblem.favorableLowerShare P (vsFCFS r)

/-- `QueueProblem.IsJoiningSelection P sel` says the selection `sel` (a joining strategy for
every rule profile) picks a joining equilibrium for every rule profile that has one. -/
def QueueProblem.IsJoiningSelection (P : QueueProblem)
    (sel : (Queue → ServiceRule) → JoiningStrategy) : Prop :=
  ∀ R : Queue → ServiceRule,
    (∃ β : JoiningStrategy, QueueProblem.IsJoiningEq P R β) → QueueProblem.IsJoiningEq P R (sel R)

/-- `QueueProblem.IsEquilibrium P sel R` says the rule profile `R` is an equilibrium of the
competition game under the selection `sel`: `sel` picks a joining equilibrium wherever one
exists, `sel R` is a joining equilibrium for `R`, and no queue `q` has a service rule `r` whose
upper share (under `sel`) exceeds `q`'s lower share under `R`. When the shares have limits, this
is the usual condition; when they do not, no deviation is dropped. (Taking `r = R q` shows that
`q`'s own shares under `R` must have a limit.) Deviations to profiles with no joining equilibrium
are not counted (there is no prediction there). -/
def QueueProblem.IsEquilibrium (P : QueueProblem)
    (sel : (Queue → ServiceRule) → JoiningStrategy) (R : Queue → ServiceRule) : Prop :=
  QueueProblem.IsJoiningSelection P sel ∧
  QueueProblem.IsJoiningEq P R (sel R) ∧
  ∀ (q : Queue) (r : ServiceRule),
    (∃ β : JoiningStrategy, QueueProblem.IsJoiningEq P (Function.update R q r) β) →
    QueueProblem.upperShare P (Function.update R q r) (sel (Function.update R q r)) q
      ≤ QueueProblem.lowerShare P R (sel R) q

/-! ## Ledger against FCFS -/

/-- `slotJoin R` is joining by slot comparison: an arrival in state `x` compares the slots the
two queues offer, `offer R A x` and `offer R B x`, and joins the queue with the lower one
(`none` if they are equal). -/
def slotJoin (R : Queue → ServiceRule) : JoiningStrategy :=
  fun (x : QueueState) => Queue.pickLower (offer R Queue.A x) (offer R Queue.B x)
-- Short form: β x = pickLower α_A α_B

end

/-! ## PROPOSED (statements only, not for the repository file yet) -/

/-- At every state that can arise against FCFS, a customer who joins `B` waits `k_B + 1` in
expectation, whatever `A`'s rule and the joining strategy. (Lecture note,
`prop:QueueCompetition-slot-wait`, item 2.) -/
theorem fcfs_expectedWait_B (P : QueueProblem) (r : ServiceRule) (β : JoiningStrategy)
    (x : QueueState) (hx : CanArise (vsFCFS r) x) :
    QueueProblem.expectedWait P (vsFCFS r) β Queue.B x = (Finset.card (x Queue.B) : ENNReal) + 1 := by
  sorry

/-- Ledger against FCFS: at every state that can arise, and whatever the joining strategy, the
expected waits are ordered as the offered slots. (Lecture note, `prop:QueueCompetition-slot-wait`.) -/
theorem ledger_pickLower_expectedWait (P : QueueProblem) (β : JoiningStrategy) (x : QueueState)
    (hx : CanArise (vsFCFS ServiceRule.ledger) x) :
    Queue.pickLower (QueueProblem.expectedWait P (vsFCFS ServiceRule.ledger) β Queue.A x)
      (QueueProblem.expectedWait P (vsFCFS ServiceRule.ledger) β Queue.B x)
      = slotJoin (vsFCFS ServiceRule.ledger) x := by
  sorry

/-- Ledger against FCFS: a joining strategy is a joining equilibrium if and only if it agrees
with slot comparison at every state that can arise. (Lecture note,
`prop:QueueCompetition-slot-wait`, last claim.) -/
theorem ledger_isJoiningEq_iff (P : QueueProblem) (β : JoiningStrategy) :
    QueueProblem.IsJoiningEq P (vsFCFS ServiceRule.ledger) β ↔
      ∀ x : QueueState, CanArise (vsFCFS ServiceRule.ledger) x →
        β x = slotJoin (vsFCFS ServiceRule.ledger) x := by
  -- Step 1: at a state that can arise, comparing the waits is comparing the slots.
  constructor
  · intro h x hx
    rw [h x hx, ledger_pickLower_expectedWait P β x hx]
  · intro h x hx
    rw [h x hx, ledger_pickLower_expectedWait P β x hx]
