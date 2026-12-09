import CommHyp.Countable.Distribution
import Mathlib.Probability.Distributions.Uniform

/-!
# The queue competition problem

Two queues `A`, `B` compete for arrivals by choosing service rules: where an arrival is placed,
whom to serve, how to move the waiting customers after a service (seminar slides 12–13 of
Joe Root, `reference/ref-queueCompetition`; note `QueueCompetitionNote/Problem.tex`, Section
"The queue competition problem").

The state (the occupied slots of each queue) lives in a countable set, so distributions are
Mathlib's `PMF`. Continuous time is not formalized: the Lean object is the chain of states at
event times (arrivals at rate `λ`, services at rate `1` at each queue, merged into one stream
with rate `λ + 2`).

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/FinDist.lean`).
-/

open Classical
noncomputable section

/-- `Queue` is the set of queues `{A, B}`. -/
inductive Queue : Type
  | A : Queue
  | B : Queue
  deriving DecidableEq, Inhabited

/-- `Queue` is finite: its elements are `A` and `B`. -/
instance : Fintype Queue :=
  ⟨{Queue.A, Queue.B}, by intro q; cases q <;> simp⟩

/-- `Queue.other q` is the other queue `-q`. -/
def Queue.other : Queue → Queue
  | Queue.A => Queue.B
  | Queue.B => Queue.A

/-- `QueueEvent` is the kind of an event: an arrival `arr`, or a service event `svc q` at
queue `q`. -/
inductive QueueEvent : Type
  | arr : QueueEvent
  | svc : Queue → QueueEvent
  deriving DecidableEq

/-- `QueueEvent` is finite: its elements are `arr`, `svc A`, `svc B`. -/
instance : Fintype QueueEvent :=
  ⟨{QueueEvent.arr, QueueEvent.svc Queue.A, QueueEvent.svc Queue.B},
    by intro e; rcases e with _ | ⟨_ | _⟩ <;> simp⟩

/-- `QueueState` is the state `(S_A, S_B)`: `x q` is the finite set of occupied slots of
queue `q`. -/
abbrev QueueState : Type := Queue → Finset ℕ

/-- `ServiceRule` is a service rule for one queue. Each map takes the queue's own state `S`
first and the other queue's state `S'` second.
* `place S S'` is the free slot where an arrival goes (`α_q`);
* `select S S'` is the distribution of the slot served next (`σ_q`), on the occupied slots;
* `reassign S S'` moves the waiting customers after a service (`ρ_q`); it is applied to the
  slots left after the service, and must be injective on them. -/
structure ServiceRule : Type where
  place : Finset ℕ → Finset ℕ → ℕ
  place_free : ∀ (S S' : Finset ℕ), place S S' ∉ S
  select : Finset ℕ → Finset ℕ → PMF ℕ
  select_occupied : ∀ (S S' : Finset ℕ), S.Nonempty → ∀ k : ℕ, k ∈ (select S S').support → k ∈ S
  reassign : Finset ℕ → Finset ℕ → ℕ → ℕ
  reassign_injOn : ∀ (S S' : Finset ℕ), S.Nonempty → ∀ k : ℕ, k ∈ (select S S').support →
    Set.InjOn (reassign (Finset.erase S k) S') (↑(Finset.erase S k) : Set ℕ)

/-- `QueueProblem` is a queue competition environment: the arrival rate `λ` (`arrRate`,
`0 < λ < 2`; service rates are normalized to `1`) and the joining rule `join`. `join R x` is
the queue an arrival joins under the rule profile `R` in state `x`; `none` means the arrival is
indifferent and the tie-break decides. -/
structure QueueProblem : Type where
  arrRate : ℝ
  arrRate_pos : 0 < arrRate
  arrRate_lt_two : arrRate < 2
  join : (Queue → ServiceRule) → QueueState → Option Queue

/-- `QueueProblem.arrive P R u x` is the state after an arrival in state `x` with tie-break
`u`: the arrival joins `q = join R x` (or `u` if indifferent) and is placed in the slot
`place (x q) (x (-q))` of queue `q`. -/
def QueueProblem.arrive (P : QueueProblem) (R : Queue → ServiceRule) (u : Queue)
    (x : QueueState) : QueueState :=
  let q : Queue := Option.getD (P.join R x) u
  Function.update x q (insert ((R q).place (x q) (x (Queue.other q))) (x q))

/-- `serve R q x` is the distribution of the state after a service at queue `q` in state `x`:
nothing happens if `q` is empty; otherwise a slot `k` is drawn from `select`, its customer
leaves, and the remaining slots are moved by `reassign`. -/
def serve (R : Queue → ServiceRule) (q : Queue) (x : QueueState) : PMF QueueState :=
  if (x q).Nonempty then
    PMF.bind ((R q).select (x q) (x (Queue.other q))) (fun (k : ℕ) =>
      let S : Finset ℕ := Finset.erase (x q) k
      PMF.pure (Function.update x q (Finset.image ((R q).reassign S (x (Queue.other q))) S)))
  else
    PMF.pure x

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

/-- `QueueProblem.step P R x` is the transition kernel of the chain at event times: draw the
next event; an arrival uses a fresh uniform tie-break, a service at `q` uses `serve R q`. -/
def QueueProblem.step (P : QueueProblem) (R : Queue → ServiceRule) (x : QueueState) :
    PMF QueueState :=
  PMF.bind (QueueProblem.eventLaw P) (fun (e : QueueEvent) =>
    match e with
    | QueueEvent.arr =>
        PMF.map (fun (u : Queue) => QueueProblem.arrive P R u x) (PMF.uniformOfFintype Queue)
    | QueueEvent.svc q => serve R q x)
-- Short form: eventLaw P >>= fun e => match e with
--   | arr => (fun u => arrive P R u x) <$> uniform | svc q => serve R q x

/-- `QueueProblem.stateLaw P R n` is the distribution `μ_n` of the state after `n` events,
starting from empty queues. -/
def QueueProblem.stateLaw (P : QueueProblem) (R : Queue → ServiceRule) : ℕ → PMF QueueState
  | 0 => PMF.pure (fun (_ : Queue) => ∅)
  | n + 1 => PMF.bind (QueueProblem.stateLaw P R n) (QueueProblem.step P R)
-- Short form: μ_{n+1} = μ_n >>= step P R

/-- `QueueProblem.joinProb P R q x` is the probability `j_q(x)` that an arrival in state `x`
joins queue `q`: `1` if it prefers `q`, `0` if it prefers `-q`, `1/2` if indifferent. -/
def QueueProblem.joinProb (P : QueueProblem) (R : Queue → ServiceRule) (q : Queue)
    (x : QueueState) : ℝ :=
  match P.join R x with
  | some q' => if q' = q then 1 else 0
  | none => 1 / 2

/-- `QueueProblem.IsArrivalShare P R q s` says `s` is the arrival share of queue `q` under the
rule profile `R`: the average over the first `n` events of the expected joining probability
`𝔼[j_q ; μ_k]` tends to `s`. -/
def QueueProblem.IsArrivalShare (P : QueueProblem) (R : Queue → ServiceRule) (q : Queue)
    (s : ℝ) : Prop :=
  Filter.Tendsto
    (fun (n : ℕ) => (1 / (n : ℝ)) *
      ∑ k ∈ Finset.range n, PMF.E (QueueProblem.stateLaw P R k) (QueueProblem.joinProb P R q))
    Filter.atTop (nhds s)
-- Short form: (1/n) ∑_{k<n} 𝔼[j_q ; μ_k] → s

/-- `QueueProblem.IsEquilibrium P R s` says the rule profile `R`, with arrival shares `s`, is
an equilibrium of the competition game: no queue `q` has a service rule `r` under which its
arrival share is higher. (Deviations whose share has no limit are not counted.) -/
def QueueProblem.IsEquilibrium (P : QueueProblem) (R : Queue → ServiceRule) (s : Queue → ℝ) :
    Prop :=
  (∀ q : Queue, QueueProblem.IsArrivalShare P R q (s q)) ∧
  ∀ (q : Queue) (r : ServiceRule) (s' : ℝ),
    QueueProblem.IsArrivalShare P (Function.update R q r) q s' → s' ≤ s q

/-- `ServiceRule.fcfs` is first come, first served: an arrival takes the lowest free slot, the
lowest occupied slot is served, and everyone still waiting moves up one slot (`k ↦ k - 1`). -/
def ServiceRule.fcfs : ServiceRule where
  place := fun (S _ : Finset ℕ) => Nat.find (Infinite.exists_notMem_finset S)
  place_free := by
    -- Step 1: `Nat.find` returns a slot that satisfies `· ∉ S`.
    intro S _
    exact Nat.find_spec (Infinite.exists_notMem_finset S)
  select := fun (S _ : Finset ℕ) =>
    if h : S.Nonempty then PMF.pure (Finset.min' S h) else PMF.pure 0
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
`k_B = |S_B|`, the other queue's state `S'`): an arrival takes the largest free slot
`j ≤ k_B` if there is one, and otherwise the lowest free slot. Selection and reassignment are
those of FCFS. -/
def ServiceRule.ledger : ServiceRule :=
  { ServiceRule.fcfs with
    place := fun (S S' : Finset ℕ) =>
      if ∃ j : ℕ, j ∉ S ∧ j ≤ Finset.card S' then
        Nat.findGreatest (fun (j : ℕ) => j ∉ S) (Finset.card S')
      else
        Nat.find (Infinite.exists_notMem_finset S)
    place_free := by
      intro S S'
      by_cases h : ∃ j : ℕ, j ∉ S ∧ j ≤ Finset.card S'
      · -- Step 1: some free slot `j ≤ k_B`; the largest one is free.
        simp only [h, ite_true]
        obtain ⟨j, hj, hjk⟩ := h
        exact Nat.findGreatest_spec (P := fun (j : ℕ) => j ∉ S) hjk hj
      · -- Step 2: otherwise the lowest free slot, as in FCFS.
        simp only [h, ite_false]
        exact Nat.find_spec (Infinite.exists_notMem_finset S) }
-- Short form: { fcfs with place := ledger placement }

end
