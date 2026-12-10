import QueueCompetitionDrafts.HistoryPolicy

/-!
# Reduction: history-dependent policies and slot rules (DRAFT: statements only)

Queue `B` uses FCFS. A history-dependent policy of queue `A` is induced by a slot rule (on every
history that can arise) if and only if it is ticket-measurable: it depends on the history only
through the tickets of the universal ticket rule. Then it has the same law of histories, the
same waits and the same joining equilibria as that slot rule, for every joining strategy; and
A's favorable share over ticket-measurable policies equals its favorable share over slot rules.
Note `QueueCompetitionNote/Reduction.tex`.

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/FinDist.lean`).
-/

open Classical
noncomputable section

/-! ## Tickets -/

/-- `ticketCode S` is the binary code `∑_{i ∈ S} 2^i` of a finite set of slots `S`. Different
sets get different codes (it is the inverse of Mathlib's `Nat.equivBitIndices`). -/
def ticketCode (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i

/-- `ticketPlace S S'` is the ticket the ticket rule gives an arrival at queue `A` when `A`'s
tickets are `S` and `B`'s slots are `S'`: the code `3 ⟨code S, code S'⟩ + 1`, which is larger
than every ticket in `S`. -/
def ticketPlace (S S' : Finset ℕ) : ℕ := 3 * Nat.pair (ticketCode S) (ticketCode S') + 1

/-- `ticketReassign T S' i` is the new ticket, after a service at `A`, of the customer with
ticket `i`, when the tickets left are `T` and `B`'s slots are `S'`: the code
`3 ⟨i, ⟨code T, code S'⟩⟩ + 2`. It is one-to-one in `i`. -/
def ticketReassign (T S' : Finset ℕ) (i : ℕ) : ℕ :=
  3 * Nat.pair i (Nat.pair (ticketCode T) (ticketCode S')) + 2

/-- Every ticket in `S` is below the arrival ticket `ticketPlace S S'`. -/
theorem lt_ticketPlace (S S' : Finset ℕ) (i : ℕ) (hi : i ∈ S) : i < ticketPlace S S' := by
  -- Step 1: `i < 2 ^ i ≤ code S ≤ ⟨code S, code S'⟩`.
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i ≤ ticketCode S :=
    Finset.single_le_sum (f := fun (j : ℕ) => 2 ^ j) (fun _ _ => Nat.zero_le _) hi
  have h3 : ticketCode S ≤ Nat.pair (ticketCode S) (ticketCode S') := Nat.left_le_pair _ _
  -- Step 2: and `⟨code S, code S'⟩ < 3 ⟨code S, code S'⟩ + 1`.
  unfold ticketPlace
  omega

/-- `ticketReassign T S'` is one-to-one. -/
theorem ticketReassign_injective (T S' : Finset ℕ) : Function.Injective (ticketReassign T S') := by
  -- Step 1: equal codes have equal first components (`Nat.pair` is one-to-one).
  intro i i' hii'
  unfold ticketReassign at hii'
  have h : Nat.pair i (Nat.pair (ticketCode T) (ticketCode S')) =
      Nat.pair i' (Nat.pair (ticketCode T) (ticketCode S')) := by omega
  exact (Nat.pair_eq_pair.mp h).1

/-- `ServiceRule.ofTickets F` is the ticket rule with selection `F`: an arrival gets the ticket
`ticketPlace`, after every service each remaining customer's ticket is rewritten by
`ticketReassign`, and the ticket served is drawn from `F S S'` (from the lowest ticket instead,
if `F S S'` puts mass outside the occupied tickets `S`). -/
def ServiceRule.ofTickets (F : Finset ℕ → Finset ℕ → PMF ℕ) : ServiceRule where
  place := ticketPlace
  place_free := fun (S S' : Finset ℕ) (h : ticketPlace S S' ∈ S) =>
    lt_irrefl _ (lt_ticketPlace S S' _ h)
  select := fun (S S' : Finset ℕ) =>
    if hS : Finset.Nonempty S ∧ ¬ (∀ k : ℕ, k ∈ PMF.support (F S S') → k ∈ S) then
      PMF.pure (Finset.min' S hS.1)
    else F S S'
  select_occupied := by
    intro S S' hS k hk
    by_cases hF : ∀ k : ℕ, k ∈ PMF.support (F S S') → k ∈ S
    · -- Step 1: `F S S'` lives on `S`, and it is used.
      have hn : ¬ (Finset.Nonempty S ∧ ¬ (∀ k : ℕ, k ∈ PMF.support (F S S') → k ∈ S)) :=
        fun h => h.2 hF
      simp only [hn, dite_false] at hk
      exact hF k hk
    · -- Step 2: otherwise the lowest ticket is served.
      have hy : Finset.Nonempty S ∧ ¬ (∀ k : ℕ, k ∈ PMF.support (F S S') → k ∈ S) := ⟨hS, hF⟩
      simp only [hy, and_self, not_false_eq_true, dite_true, PMF.support_pure,
        Set.mem_singleton_iff] at hk
      exact hk ▸ Finset.min'_mem S hS
  reassign := ticketReassign
  reassign_injOn := fun (S S' : Finset ℕ) _ _ _ =>
    Set.injOn_of_injective (ticketReassign_injective _ S')

/-- `ticketReplay h` is the ticket state after the history `h`: the tickets of `A`'s customers
(replayed with the ticket rule) and `B`'s FCFS slots, and every customer's ticket. It does not
depend on the selection of the ticket rule (`slotReplay_ofTickets`). -/
def ticketReplay (h : History) : QueueState × (Queue → ℕ → ℕ) :=
  slotReplay (vsFCFS (ServiceRule.ofTickets (fun (_ _ : Finset ℕ) => PMF.pure 0))) h

/-- The replay under a ticket rule is the ticket replay, whatever the selection `F`. -/
theorem slotReplay_ofTickets (F : Finset ℕ → Finset ℕ → PMF ℕ) (h : History) :
    slotReplay (vsFCFS (ServiceRule.ofTickets F)) h = ticketReplay h := by
  sorry

/-! ## The setting: `A` uses a history-dependent policy, `B` uses FCFS -/

/-- `vsFCFSHistory πA` is the policy profile in which queue `A` uses the history-dependent
policy `πA` and queue `B` uses FCFS (as a history-dependent policy). -/
def vsFCFSHistory (πA : HistoryPolicy Queue.A) : (q : Queue) → HistoryPolicy q
  | Queue.A => πA
  | Queue.B => ServiceRule.toHistoryPolicy (vsFCFS ServiceRule.fcfs) Queue.B

/-- `HistoryPolicy.IsTicketMeasurable πA` says the policy `πA` of queue `A` depends on the
history only through the tickets: after two histories that can arise with the same ticket
state, two customers present at `A` with the same ticket are served with the same probability. -/
def HistoryPolicy.IsTicketMeasurable (πA : HistoryPolicy Queue.A) : Prop :=
  ∀ (h h' : History) (i i' : ℕ),
    HistoryCanArise (vsFCFSHistory πA) h → HistoryCanArise (vsFCFSHistory πA) h' →
    (ticketReplay h).1 = (ticketReplay h').1 →
    i ∈ History.present h Queue.A → i' ∈ History.present h' Queue.A →
    (ticketReplay h).2 Queue.A i = (ticketReplay h').2 Queue.A i' →
    (HistoryPolicy.select πA h) i = (HistoryPolicy.select πA h') i'

/-- `QueueProblem.recordFavorableLowerShare P πA` is `A`'s favorable lower share when `A` uses
`πA` against FCFS and customers observe the ticket state (joining strategies `β ∘ ticketReplay`):
the supremum of `A`'s lower shares over such joining equilibria (`0` if there is none). -/
def QueueProblem.recordFavorableLowerShare (P : QueueProblem) (πA : HistoryPolicy Queue.A) : ℝ :=
  sSup {s : ℝ | ∃ β : JoiningStrategy,
    QueueProblem.IsHistoryJoiningEq P (vsFCFSHistory πA)
      (fun (h : History) => β (ticketReplay h).1) ∧
    s = QueueProblem.historyLowerShare P (vsFCFSHistory πA)
      (fun (h : History) => β (ticketReplay h).1) Queue.A}

/-- `QueueProblem.recordFavorableUpperShare P πA` is the same, judged by upper shares. -/
def QueueProblem.recordFavorableUpperShare (P : QueueProblem) (πA : HistoryPolicy Queue.A) : ℝ :=
  sSup {s : ℝ | ∃ β : JoiningStrategy,
    QueueProblem.IsHistoryJoiningEq P (vsFCFSHistory πA)
      (fun (h : History) => β (ticketReplay h).1) ∧
    s = QueueProblem.historyUpperShare P (vsFCFSHistory πA)
      (fun (h : History) => β (ticketReplay h).1) Queue.A}

/-! ## The reduction theorem -/

/-- **Theorem (reduction), part (a).** A history-dependent policy of `A` serves like some slot
rule after every history that can arise if and only if it is ticket-measurable. -/
theorem exists_serviceRule_iff_isTicketMeasurable (πA : HistoryPolicy Queue.A) :
    (∃ r : ServiceRule, ∀ h : History, HistoryCanArise (vsFCFSHistory πA) h →
      historyServe (vsFCFSHistory πA) Queue.A h =
        historyServe (ServiceRule.toHistoryPolicy (vsFCFS r)) Queue.A h) ↔
    HistoryPolicy.IsTicketMeasurable πA := by
  sorry

/-- **Theorem (reduction), part (b).** A ticket-measurable policy has, for every joining
strategy, the law of histories of a slot rule (its ticket rule), and the same joining
equilibria. -/
theorem historyLaw_eq_of_isTicketMeasurable (P : QueueProblem) (πA : HistoryPolicy Queue.A)
    (hπ : HistoryPolicy.IsTicketMeasurable πA) :
    ∃ r : ServiceRule,
      (∀ (b : HistoryJoiningStrategy) (n : ℕ),
        QueueProblem.historyLaw P (vsFCFSHistory πA) b n =
          QueueProblem.historyLaw P (ServiceRule.toHistoryPolicy (vsFCFS r)) b n) ∧
      (∀ b : HistoryJoiningStrategy,
        QueueProblem.IsHistoryJoiningEq P (vsFCFSHistory πA) b ↔
          QueueProblem.IsHistoryJoiningEq P (ServiceRule.toHistoryPolicy (vsFCFS r)) b) := by
  sorry

/-- **Theorem (reduction), part (c).** `A`'s favorable lower share over ticket-measurable
policies (customers observing the ticket state) equals its favorable lower share over slot
rules. -/
theorem sSup_recordFavorableLowerShare (P : QueueProblem) :
    sSup {s : ℝ | ∃ πA : HistoryPolicy Queue.A, HistoryPolicy.IsTicketMeasurable πA ∧
        s = QueueProblem.recordFavorableLowerShare P πA} =
      sSup {s : ℝ | ∃ r : ServiceRule, s = QueueProblem.favorableLowerShare P (vsFCFS r)} := by
  sorry

/-- **Theorem (reduction), part (c), upper shares.** -/
theorem sSup_recordFavorableUpperShare (P : QueueProblem) :
    sSup {s : ℝ | ∃ πA : HistoryPolicy Queue.A, HistoryPolicy.IsTicketMeasurable πA ∧
        s = QueueProblem.recordFavorableUpperShare P πA} =
      sSup {s : ℝ | ∃ r : ServiceRule, s = QueueProblem.favorableUpperShare P (vsFCFS r)} := by
  sorry

/-! ## Key lemmas -/

/-- **Lemma (universality).** For every slot rule `r` of `A` there is a map `g` from tickets to
slots such that, after every history that can arise, each customer's slot is `g` of its ticket. -/
theorem exists_slot_eq_comp_ticket (r : ServiceRule) :
    ∃ g : ℕ → ℕ, ∀ h : History, HistoryCanArise (ServiceRule.toHistoryPolicy (vsFCFS r)) h →
      ∀ i : ℕ, i ∈ History.present h Queue.A →
        (slotReplay (vsFCFS r) h).2 Queue.A i = g ((ticketReplay h).2 Queue.A i) := by
  sorry

/-- **Lemma (same kernels, same laws).** If two policy profiles serve alike after every history
that can arise under the first, they have the same law of histories from every such history. -/
theorem historyLawFrom_eq_of_historyServe_eq (P : QueueProblem)
    (π π' : (q : Queue) → HistoryPolicy q)
    (hπ : ∀ (q : Queue) (h : History), HistoryCanArise π h →
      historyServe π q h = historyServe π' q h)
    (b : HistoryJoiningStrategy) (h₀ : History) (h₀arise : HistoryCanArise π h₀) (n : ℕ) :
    QueueProblem.historyLawFrom P π b h₀ n = QueueProblem.historyLawFrom P π' b h₀ n := by
  sorry

/-- **Lemma (intertwining).** Under a slot rule profile `R` and customers who observe the slot
state (`β ∘ replay`), the replayed state of the history chain is the slot chain. -/
theorem map_slotReplay_historyLaw (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) (n : ℕ) :
    PMF.map (fun (h : History) => (slotReplay R h).1)
        (QueueProblem.historyLaw P (ServiceRule.toHistoryPolicy R)
          (fun (h : History) => β (slotReplay R h).1) n) =
      QueueProblem.stateLaw P R β n := by
  sorry

/-- **Lemma (waits).** The expected wait after a history that can arise is the slot model's
expected wait at the replayed state. -/
theorem historyExpectedWait_lift (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) (q : Queue) (h : History)
    (hh : HistoryCanArise (ServiceRule.toHistoryPolicy R) h) :
    QueueProblem.historyExpectedWait P (ServiceRule.toHistoryPolicy R)
        (fun (h' : History) => β (slotReplay R h').1) q h =
      QueueProblem.expectedWait P R β q (slotReplay R h).1 := by
  sorry

/-- **Lemma (states that can arise).** A state can arise under `R` if and only if it is the
replay of a history that can arise. -/
theorem canArise_iff_exists_history (R : Queue → ServiceRule) (x : QueueState) :
    CanArise R x ↔
      ∃ h : History, HistoryCanArise (ServiceRule.toHistoryPolicy R) h ∧ (slotReplay R h).1 = x := by
  sorry

/-- **Lemma (equilibria).** `β` is a joining equilibrium for `R` if and only if `β ∘ replay` is a
joining equilibrium for `R` viewed as history-dependent policies. -/
theorem isJoiningEq_iff_isHistoryJoiningEq (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) :
    QueueProblem.IsJoiningEq P R β ↔
      QueueProblem.IsHistoryJoiningEq P (ServiceRule.toHistoryPolicy R)
        (fun (h : History) => β (slotReplay R h).1) := by
  sorry

/-- **Lemma (shares).** Lower shares are the same in the slot chain and in the history chain. -/
theorem historyLowerShare_lift (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) (q : Queue) :
    QueueProblem.historyLowerShare P (ServiceRule.toHistoryPolicy R)
        (fun (h : History) => β (slotReplay R h).1) q =
      QueueProblem.lowerShare P R β q := by
  sorry

end
