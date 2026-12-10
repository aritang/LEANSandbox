import QueueCompetitionDrafts.Problem

/-!
# History-dependent policies

The service rules of `QueueCompetition/Problem.lean` see only the current slots. In general,
a queue may use any history-dependent policy to choose whom to serve. This file sets up the history-dependent design (note `QueueCompetitionNote/HistoryPolicy.tex`).

Histories (`History`, `History.present`) are defined in `QueueCompetition/Problem.lean`. A
history-dependent policy of queue `q` draws the customer to serve from the whole history. Customers
also see the whole history. The chain at event times, waits, joining equilibria and shares are
defined exactly as for slot rules, with histories in place of states. Finally, `slotReplay` and
`ServiceRule.toHistoryPolicy` view a slot rule profile as history-dependent policies.

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/FinDist.lean`).
-/

open Classical
noncomputable section

/-! ## History-dependent policies and joining strategies -/

/-- `HistoryPolicy q` is a history-dependent policy of queue `q`: after the history `h`, a service
event at `q` serves customer `i` with probability `select h i`. When `q` has customers, the
customer served is one of them (`select_present`: no idling). -/
structure HistoryPolicy (q : Queue) : Type where
  select : History → PMF ℕ
  select_present : ∀ h : History, Finset.Nonempty (History.present h q) →
    ∀ i : ℕ, i ∈ PMF.support (select h) → i ∈ History.present h q

/-- `HistoryJoiningStrategy` is a joining strategy of customers who see the whole history, used
by every arrival: `b h = some q` means an arrival after the history `h` joins queue `q`;
`b h = none` means it is indifferent, and a fair coin decides. -/
abbrev HistoryJoiningStrategy : Type := History → Option Queue

/-! ## The chain of histories at event times -/

/-- `historyServe π q h` is the distribution of the history after a service event at queue `q`
following the history `h`: if `q` has customers, a customer `i` is drawn from `q`'s policy and the
record `svc q (some i)` is added; otherwise the record `svc q none` is added. -/
def historyServe (π : (q : Queue) → HistoryPolicy q) (q : Queue) (h : History) : PMF History :=
  if Finset.Nonempty (History.present h q) then
    PMF.map (fun (i : ℕ) => EventRecord.svc q (some i) :: h) ((π q).select h)
  else
    PMF.pure (EventRecord.svc q none :: h)
-- Short form: if C_q(h) ≠ ∅ then (fun i => svc q i :: h) <$> π_q(h) else δ_(svc q none :: h)

/-- `QueueProblem.historyStep P π b h` is the transition kernel of the chain of histories under
the policy profile `π` and the joining strategy `b`: draw the next event; an arrival joins `b h`
(or, if `b h = none`, a queue drawn by a fair coin); a service at `q` uses `historyServe π q`. -/
def QueueProblem.historyStep (P : QueueProblem) (π : (q : Queue) → HistoryPolicy q)
    (b : HistoryJoiningStrategy) (h : History) : PMF History :=
  PMF.bind (QueueProblem.eventLaw P) (fun (e : QueueEvent) =>
    match e with
    | QueueEvent.arr =>
        PMF.map (fun (u : Queue) => EventRecord.arr (Option.getD (b h) u) :: h)
          (PMF.uniformOfFintype Queue)
    | QueueEvent.svc q => historyServe π q h)
-- Short form: eventLaw P >>= fun e => match e with
--   | arr => (fun u => arr ((b h).getD u) :: h) <$> uniform | svc q => historyServe π q h

/-- `QueueProblem.historyLawFrom P π b h₀ n` is the distribution of the history after `n` more
events, starting from the history `h₀`. -/
def QueueProblem.historyLawFrom (P : QueueProblem) (π : (q : Queue) → HistoryPolicy q)
    (b : HistoryJoiningStrategy) (h₀ : History) : ℕ → PMF History
  | 0 => PMF.pure h₀
  | n + 1 => PMF.bind (QueueProblem.historyLawFrom P π b h₀ n) (QueueProblem.historyStep P π b)
-- Short form: η_0 = δ_{h₀}, η_{n+1} = η_n >>= historyStep P π b

/-- `QueueProblem.historyLaw P π b n` is the distribution of the history after `n` events,
starting from the empty history (empty queues). -/
def QueueProblem.historyLaw (P : QueueProblem) (π : (q : Queue) → HistoryPolicy q)
    (b : HistoryJoiningStrategy) (n : ℕ) : PMF History :=
  QueueProblem.historyLawFrom P π b [] n

/-- `historyJoinProb b q h` is the probability that an arrival after the history `h` joins queue
`q` under the joining strategy `b`: `1` if `b h = some q`, `0` if `b h = some (-q)`, `1/2` if
`b h = none`. -/
def historyJoinProb (b : HistoryJoiningStrategy) (q : Queue) (h : History) : ℝ :=
  match b h with
  | some q' => if q' = q then 1 else 0
  | none => 1 / 2

/-- `QueueProblem.historyShareAverage P π b q n` is the average, over the first `n` events, of the
expected joining probability of queue `q`: `(1/n) ∑_{k<n} 𝔼[j_q ; η_k]`, under the policy profile
`π` and the joining strategy `b`. -/
def QueueProblem.historyShareAverage (P : QueueProblem) (π : (q : Queue) → HistoryPolicy q)
    (b : HistoryJoiningStrategy) (q : Queue) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ k ∈ Finset.range n, PMF.E (QueueProblem.historyLaw P π b k) (historyJoinProb b q)
-- Short form: a_n = (1/n) ∑_{k<n} 𝔼[j_q ; η_k]

/-- `QueueProblem.historyLowerShare P π b q` is the lower arrival share of queue `q`: the `liminf`
of the averages `QueueProblem.historyShareAverage`. -/
def QueueProblem.historyLowerShare (P : QueueProblem) (π : (q : Queue) → HistoryPolicy q)
    (b : HistoryJoiningStrategy) (q : Queue) : ℝ :=
  Filter.liminf (fun (n : ℕ) => QueueProblem.historyShareAverage P π b q n) Filter.atTop
-- Short form: liminf a_n

/-- `QueueProblem.historyUpperShare P π b q` is the upper arrival share of queue `q`: the `limsup`
of the averages `QueueProblem.historyShareAverage`. -/
def QueueProblem.historyUpperShare (P : QueueProblem) (π : (q : Queue) → HistoryPolicy q)
    (b : HistoryJoiningStrategy) (q : Queue) : ℝ :=
  Filter.limsup (fun (n : ℕ) => QueueProblem.historyShareAverage P π b q n) Filter.atTop
-- Short form: limsup a_n

/-! ## Customers: expected waiting time and joining equilibrium -/

/-- `HistoryCanArise π h` says the history `h` can arise under the policy profile `π`: it is
reached from the empty history by arrivals that join any queue and by services (each serving a
customer of positive probability, or nothing at an empty queue). -/
inductive HistoryCanArise (π : (q : Queue) → HistoryPolicy q) : History → Prop
  /-- The empty history can arise. -/
  | start : HistoryCanArise π []
  /-- After a history that can arise, an arrival may join any queue `q`. -/
  | arrival (q : Queue) (h : History) :
      HistoryCanArise π h → HistoryCanArise π (EventRecord.arr q :: h)
  /-- After a history that can arise, a service at `q` may lead to any history of positive
  probability. -/
  | service (q : Queue) (h h' : History) :
      HistoryCanArise π h → h' ∈ PMF.support (historyServe π q h) → HistoryCanArise π h'

/-- `QueueProblem.historyExpectedWait P π b q h` is the expected waiting time of the customer who
arrives right after the history `h` (customer number `History.numArrivals h`) and joins queue `q`,
while every later arrival follows `b`: the expected time from its arrival to its own service.
As for slot rules, it is `(∑_{n ≥ 0} P(still waiting after n events)) / (λ + 2)`, where the
chain starts from the history `arr q :: h`. -/
def QueueProblem.historyExpectedWait (P : QueueProblem) (π : (q : Queue) → HistoryPolicy q)
    (b : HistoryJoiningStrategy) (q : Queue) (h : History) : ENNReal :=
  (∑' n : ℕ, PMF.toOuterMeasure
      (QueueProblem.historyLawFrom P π b (EventRecord.arr q :: h) n)
      {h' : History | History.numArrivals h ∈ History.present h' q})
    / ENNReal.ofReal (P.arrRate + 2)
-- Short form: W_q(h) = (∑ₙ P(customer #h still at q after n events)) / (λ + 2)

/-- `QueueProblem.IsHistoryJoiningEq P π b` says `b` is a joining equilibrium for the policy
profile `π`: after every history that can arise, an arrival joins the queue with the strictly
shorter expected wait (computed while later arrivals follow `b` itself), and is indifferent
(`none`) if the two expected waits are equal. -/
def QueueProblem.IsHistoryJoiningEq (P : QueueProblem) (π : (q : Queue) → HistoryPolicy q)
    (b : HistoryJoiningStrategy) : Prop :=
  ∀ h : History, HistoryCanArise π h →
    b h = Queue.pickLower (QueueProblem.historyExpectedWait P π b Queue.A h)
      (QueueProblem.historyExpectedWait P π b Queue.B h)
-- Short form: ∀ h that can arise, b h = pickLower (W_A h) (W_B h)

/-- `QueueProblem.historyFavorableLowerShare P π` is queue `A`'s payoff under the policy profile
`π` with the joining equilibrium most favorable to `A`, judged by lower shares: the supremum of
`A`'s lower shares over all joining equilibria (`0` if there is none). -/
def QueueProblem.historyFavorableLowerShare (P : QueueProblem)
    (π : (q : Queue) → HistoryPolicy q) : ℝ :=
  sSup {s : ℝ | ∃ b : HistoryJoiningStrategy,
    QueueProblem.IsHistoryJoiningEq P π b ∧ s = QueueProblem.historyLowerShare P π b Queue.A}

/-- `QueueProblem.historyFavorableUpperShare P π` is the same, judged by upper shares: the
supremum of `A`'s upper shares over all joining equilibria (`0` if there is none). -/
def QueueProblem.historyFavorableUpperShare (P : QueueProblem)
    (π : (q : Queue) → HistoryPolicy q) : ℝ :=
  sSup {s : ℝ | ∃ b : HistoryJoiningStrategy,
    QueueProblem.IsHistoryJoiningEq P π b ∧ s = QueueProblem.historyUpperShare P π b Queue.A}

/-! ## Slot rules as history-dependent policies -/

/-- `slotReplay R h` replays the history `h` under the rule profile `R`. It returns the state
reached and, for each queue `q`, the slot of every customer (meaningful for the customers present
at `q`). An arrival that joins `q` gets the slot `offer R q x`; a service of customer `i` at `q`
removes `i`'s slot `k` and moves every other customer of `q` by `reassign (S_q \ {k}) S_{-q}`; a
service at an empty queue changes nothing. -/
def slotReplay (R : Queue → ServiceRule) : History → QueueState × (Queue → ℕ → ℕ)
  | [] => (fun (_ : Queue) => ∅, fun (_ : Queue) (_ : ℕ) => 0)
  | EventRecord.arr q :: h =>
      let x : QueueState := (slotReplay R h).1
      let slot : Queue → ℕ → ℕ := (slotReplay R h).2
      (arriveAt R q x,
        Function.update slot q (Function.update (slot q) (History.numArrivals h) (offer R q x)))
  | EventRecord.svc q (some i) :: h =>
      let x : QueueState := (slotReplay R h).1
      let slot : Queue → ℕ → ℕ := (slotReplay R h).2
      (serveAt R q x (slot q i),
        Function.update slot q
          (fun (c : ℕ) =>
            (R q).reassign (Finset.erase (x q) (slot q i)) (x (Queue.other q)) (slot q c)))
  | EventRecord.svc _ none :: h => slotReplay R h

/-- `slotCustomer R h q k` is the customer in slot `k` of queue `q` after the history `h`,
replayed under the rule profile `R`: a customer present at `q` whose slot is `k`, if there is one.
Otherwise (this happens only off the replay's support) it is the lowest-numbered customer present
at `q`, or `0` if `q` is empty. -/
def slotCustomer (R : Queue → ServiceRule) (h : History) (q : Queue) (k : ℕ) : ℕ :=
  if hk : ∃ i : ℕ, i ∈ History.present h q ∧ (slotReplay R h).2 q i = k then
    Classical.choose hk
  else if hq : Finset.Nonempty (History.present h q) then
    Finset.min' (History.present h q) hq
  else
    0

/-- `ServiceRule.toHistoryPolicy R q` is queue `q`'s slot rule in the profile `R`, viewed as a
history-dependent policy: after the history `h`, replay `h` under `R`, draw a slot from `q`'s
selection at the replayed state, and serve the customer in that slot (`slotCustomer`). -/
def ServiceRule.toHistoryPolicy (R : Queue → ServiceRule) (q : Queue) : HistoryPolicy q where
  select := fun (h : History) =>
    PMF.map (slotCustomer R h q)
      ((R q).select ((slotReplay R h).1 q) ((slotReplay R h).1 (Queue.other q)))
  select_present := by
    intro h hq i hi
    -- Step 1: the customer served is `slotCustomer R h q k` for a selected slot `k`.
    rw [PMF.mem_support_map_iff] at hi
    obtain ⟨k, _, rfl⟩ := hi
    -- Step 2: `slotCustomer` returns a present customer whenever `q` has customers.
    unfold slotCustomer
    split_ifs with hk
    · exact (Classical.choose_spec hk).1
    · exact Finset.min'_mem (History.present h q) hq
-- Short form: π_q(h) = slotCustomer <$> σ_q(replay h)

/-! ## Customers present and occupied slots -/

/-- Every customer present after the history `h` has a number below `History.numArrivals h`:
customers are numbered in arrival order. -/
theorem History.lt_numArrivals_of_mem_present (h : History) (q : Queue) (i : ℕ)
    (hi : i ∈ History.present h q) : i < History.numArrivals h := by
  -- Step 1: induction on the history.
  induction h generalizing i with
  | nil => simp [History.present] at hi
  | cons r h ih =>
    rcases r with q' | ⟨q', _ | j⟩
    · -- Step 2: an arrival adds customer `numArrivals h`.
      simp only [History.present, History.numArrivals] at hi ⊢
      split_ifs at hi with hq
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · omega
        · have := ih i hi'
          omega
      · have := ih i hi
        omega
    · -- Step 3: a service at an empty queue changes nothing.
      simp only [History.present, History.numArrivals] at hi ⊢
      exact ih i hi
    · -- Step 4: a service only removes a customer.
      simp only [History.present, History.numArrivals] at hi ⊢
      split_ifs at hi with hq
      · exact ih i (Finset.mem_of_mem_erase hi)
      · exact ih i hi

/-- `slotReplay_bijOn`: on every history that can arise under the lifted profile, the replay's
slot map is a one-to-one correspondence between the customers present at `q` and the occupied
slots of `q`. -/
theorem slotReplay_bijOn (R : Queue → ServiceRule) (h : History)
    (hh : HistoryCanArise (fun (q : Queue) => ServiceRule.toHistoryPolicy R q) h) (q : Queue) :
    Set.BijOn ((slotReplay R h).2 q) (↑(History.present h q) : Set ℕ)
      (↑((slotReplay R h).1 q) : Set ℕ) := by
  induction hh generalizing q with
  | start =>
    -- Step 1: the empty history: no customers, no occupied slots.
    simp only [History.present, slotReplay, Finset.coe_empty]
    exact Set.bijOn_empty _
  | arrival q' h _ ih =>
    -- Step 2: an arrival at `q'`: the new customer takes the free slot `offer R q' x`.
    by_cases hq : q' = q
    · subst hq
      have hfree : offer R q' (slotReplay R h).1 ∉ (slotReplay R h).1 q' :=
        (R q').place_free _ _
      have hnew : History.numArrivals h ∉ History.present h q' := fun hmem =>
        lt_irrefl _ (History.lt_numArrivals_of_mem_present h q' _ hmem)
      have hcongr : Set.BijOn
          (Function.update ((slotReplay R h).2 q') (History.numArrivals h)
            (offer R q' (slotReplay R h).1))
          (↑(History.present h q') : Set ℕ) (↑((slotReplay R h).1 q') : Set ℕ) := by
        refine (ih q').congr ?_
        intro c hc
        have hne : c ≠ History.numArrivals h := fun hce => hnew (hce ▸ hc)
        simp [Function.update_of_ne hne]
      have hins := hcongr.insert (a := History.numArrivals h) (by simpa using hfree)
      simpa [History.present, slotReplay, arriveAt, Finset.coe_insert] using hins
    · have hq' : q ≠ q' := fun e => hq e.symm
      simpa [History.present, slotReplay, arriveAt, hq, Function.update_of_ne hq'] using ih q
  | service q' h h' hh hsupp ih =>
    -- Step 3: a service at `q'`.
    unfold historyServe at hsupp
    split_ifs at hsupp with hne
    · -- Step 3a: `q'` has customers; the served customer `i` sits in a selected slot `k`.
      rw [PMF.mem_support_map_iff] at hsupp
      obtain ⟨i, hi, rfl⟩ := hsupp
      have hsel := hi
      simp only [ServiceRule.toHistoryPolicy] at hsel
      rw [PMF.mem_support_map_iff] at hsel
      obtain ⟨k, hk, hik⟩ := hsel
      have hbij := ih q'
      have hxne : Finset.Nonempty ((slotReplay R h).1 q') := by
        obtain ⟨c, hc⟩ := hne
        exact ⟨_, hbij.mapsTo hc⟩
      have hkS : k ∈ (slotReplay R h).1 q' := (R q').select_occupied _ _ hxne k hk
      -- the customer in slot `k` is present and has slot `k`
      have hex : ∃ c : ℕ, c ∈ History.present h q' ∧ (slotReplay R h).2 q' c = k := by
        obtain ⟨c, hc, hck⟩ := hbij.surjOn hkS
        exact ⟨c, hc, hck⟩
      have hiP : i ∈ History.present h q' ∧ (slotReplay R h).2 q' i = k := by
        rw [← hik]
        unfold slotCustomer
        rw [dite_eq_left hex]
        exact Classical.choose_spec hex
      have hinj : Set.InjOn
          ((R q').reassign (Finset.erase ((slotReplay R h).1 q') k)
            ((slotReplay R h).1 (Queue.other q')))
          (↑(Finset.erase ((slotReplay R h).1 q') k) : Set ℕ) :=
        (R q').reassign_injOn _ _ hxne k hk
      by_cases hq : q' = q
      · subst hq
        -- remove customer `i` and slot `k`, then move the others by `reassign`
        have h1 := hbij.sdiff_singleton hiP.1
        rw [hiP.2] at h1
        have h2 := hinj.bijOn_image
        have h3 := h2.comp (by simpa [Finset.coe_erase] using h1)
        simpa [History.present, slotReplay, serveAt, hiP.2, Finset.coe_erase, Finset.coe_image,
          Function.comp_def] using h3
      · have hq' : q ≠ q' := fun e => hq e.symm
        simpa [History.present, slotReplay, serveAt, hq, Function.update_of_ne hq'] using ih q
    · -- Step 3b: `q'` is empty; the record `svc q' none` changes nothing.
      rw [PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      simpa [History.present, slotReplay] using ih q

end
