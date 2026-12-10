import QueueCompetitionDrafts.Problem

/-!
# Conservation of queue lengths

Whatever the service rules, a queue's length goes up by one when an arrival joins it and down by
one when it serves someone (no idling). So the lengths `(|S_A|, |S_B|)` are a fixed function of
the record of event kinds and joined queues, the *outcome* of the chain (lecture note
`QueueCompetitionNote/Conservation.tex`). Consequences: if customers join by lengths only, the law
of the lengths is the same under every rule profile; and when the record says both queues are
empty, the state is the empty state, whatever the rules (nothing about the past survives).

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/FinDist.lean`).
-/

open Classical
noncomputable section

/-! ## Lengths -/

/-- `stateLength x` is the length vector of the state `x`: `stateLength x q = |S_q|`, the number
of customers at queue `q`. -/
def stateLength (x : QueueState) : Queue → ℕ := fun (q : Queue) => Finset.card (x q)

/-- `lengthArrive q n` is the length vector after an arrival joins `q`: `n q` goes up by one. -/
def lengthArrive (q : Queue) (n : Queue → ℕ) : Queue → ℕ := Function.update n q (n q + 1)

/-- `lengthServe q n` is the length vector after a service event at `q`: `n q` goes down by one,
and stays `0` if `q` is empty (truncated subtraction). -/
def lengthServe (q : Queue) (n : Queue → ℕ) : Queue → ℕ := Function.update n q (n q - 1)

/-- Conservation at an arrival: whatever the rule profile, the state after an arrival joins `q`
has the length vector `lengthArrive q` of the old one. -/
theorem stateLength_arriveAt (R : Queue → ServiceRule) (q : Queue) (x : QueueState) :
    stateLength (arriveAt R q x) = lengthArrive q (stateLength x) := by
  -- Step 1: compare queue by queue.
  funext q'
  by_cases h : q' = q
  · -- Step 2: at the joined queue, a free slot is added (`place_free`).
    subst h
    simp only [stateLength, lengthArrive, arriveAt, Function.update_self]
    exact Finset.card_insert_of_notMem ((R q').place_free (x q') (x (Queue.other q')))
  · -- Step 3: the other queue is unchanged.
    simp only [stateLength, lengthArrive, arriveAt, Function.update_of_ne h]

/-- Conservation at a service, pathwise: if `q` is nonempty and `k` is a slot its selection can
draw, the state after serving `k` has the length vector `lengthServe q` of the old one. -/
theorem stateLength_serveAt (R : Queue → ServiceRule) (q : Queue) (x : QueueState) (k : ℕ)
    (hne : Finset.Nonempty (x q))
    (hk : k ∈ PMF.support ((R q).select (x q) (x (Queue.other q)))) :
    stateLength (serveAt R q x k) = lengthServe q (stateLength x) := by
  -- Step 1: compare queue by queue.
  funext q'
  by_cases h : q' = q
  · -- Step 2: the served slot is occupied, so erasing it removes one customer, and the
    -- reassignment is one-to-one on the slots left (`reassign_injOn`).
    subst h
    simp only [stateLength, lengthServe, serveAt, Function.update_self]
    rw [Finset.card_image_of_injOn ((R q').reassign_injOn (x q') (x (Queue.other q')) hne k hk)]
    exact Finset.card_erase_of_mem ((R q').select_occupied (x q') (x (Queue.other q')) hne k hk)
  · -- Step 3: the other queue is unchanged.
    simp only [stateLength, lengthServe, serveAt, Function.update_of_ne h]

/-- A distribution whose outcomes all map to the same value `c` maps to the point mass at `c`.
(Mathlib's `PMF.map_const` needs `f` constant everywhere; here it need only be constant on the
support.) -/
theorem PMF.map_eq_pure_of_support {α β : Type} (p : PMF α) (f : α → β) (c : β)
    (h : ∀ a : α, a ∈ PMF.support p → f a = c) : PMF.map f p = PMF.pure c := by
  -- Step 1: the support of the image is `{c}`.
  have hs : PMF.support (PMF.map f p) = {c} := by
    rw [PMF.support_map]
    ext b
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact h a ha
    · rintro rfl
      obtain ⟨a, ha⟩ := PMF.support_nonempty p
      exact ⟨a, ha, h a ha⟩
  -- Step 2: a PMF with support `{c}` is the point mass at `c`.
  apply PMF.ext
  intro b
  by_cases hb : b = c
  · subst hb
    rw [(PMF.apply_eq_one_iff (PMF.map f p) b).mpr hs, PMF.pure_apply_self]
  · rw [PMF.pure_apply_of_ne c b hb]
    apply (PMF.apply_eq_zero_iff (PMF.map f p) b).mpr
    rw [hs]
    exact hb

/-- Conservation at a service, in law: whatever the rule profile and whichever slot is drawn,
the length vector after a service at `q` is `lengthServe q` of the old one (also when `q` is
empty). -/
theorem map_stateLength_serve (R : Queue → ServiceRule) (q : Queue) (x : QueueState) :
    PMF.map stateLength (serve R q x) = PMF.pure (lengthServe q (stateLength x)) := by
  unfold serve
  by_cases hne : Finset.Nonempty (x q)
  · -- Step 1: nonempty queue: every drawable slot gives the same length vector.
    simp only [hne, ↓reduceIte, PMF.map_comp]
    apply PMF.map_eq_pure_of_support
    intro k hk
    exact stateLength_serveAt R q x k hne hk
  · -- Step 2: empty queue: nothing happens, and `0 - 1 = 0`.
    simp only [hne, ↓reduceIte, PMF.pure_map]
    congr 1
    funext q'
    by_cases h : q' = q
    · subst h
      have h0 : x q' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [stateLength, lengthServe, h0]
    · simp [stateLength, lengthServe, Function.update_of_ne h]

/-! ## Conservation in law: joining by lengths -/

/-- `LengthJoiningStrategy` is a joining strategy that looks only at the length vector:
`r n = some q` means an arrival who sees the lengths `n` joins `q`; `none` means a fair coin
decides. -/
abbrev LengthJoiningStrategy : Type := (Queue → ℕ) → Option Queue

/-- `QueueProblem.lengthStep P r n` is the transition of the length chain: draw the next event;
an arrival joins `r n` (or a fair coin's queue if `r n = none`); a service at `q` lowers `n q`
by one if it is positive. -/
def QueueProblem.lengthStep (P : QueueProblem) (r : LengthJoiningStrategy) (n : Queue → ℕ) :
    PMF (Queue → ℕ) :=
  PMF.bind (QueueProblem.eventLaw P) (fun (e : QueueEvent) =>
    match e with
    | QueueEvent.arr =>
        PMF.map (fun (u : Queue) => lengthArrive (Option.getD (r n) u) n)
          (PMF.uniformOfFintype Queue)
    | QueueEvent.svc q => PMF.pure (lengthServe q n))
-- Short form: eventLaw P >>= fun e => match e with
--   | arr => (fun u => lengthArrive ((r n).getD u) n) <$> uniform | svc q => pure (lengthServe q n)

/-- `QueueProblem.lengthLaw P r k` is the law of the length vector after `k` events of the length
chain started at `(0, 0)`. -/
def QueueProblem.lengthLaw (P : QueueProblem) (r : LengthJoiningStrategy) :
    ℕ → PMF (Queue → ℕ)
  | 0 => PMF.pure (fun (_ : Queue) => 0)
  | k + 1 => PMF.bind (QueueProblem.lengthLaw P r k) (QueueProblem.lengthStep P r)
-- Short form: ℓ_{k+1} = ℓ_k >>= lengthStep P r

/-- One step of conservation in law: under any rule profile, if arrivals join by the length
vector only, the length vector after one event has the law of one step of the length chain. -/
theorem map_stateLength_step (P : QueueProblem) (R : Queue → ServiceRule)
    (r : LengthJoiningStrategy) (x : QueueState) :
    PMF.map stateLength (QueueProblem.step P R (fun (y : QueueState) => r (stateLength y)) x) =
      QueueProblem.lengthStep P r (stateLength x) := by
  unfold QueueProblem.step QueueProblem.lengthStep
  rw [PMF.map_bind]
  congr 1
  funext e
  cases e with
  | arr =>
      -- Step 1: an arrival changes the lengths by `lengthArrive`, whatever the slot.
      simp only [PMF.map_comp]
      congr 1
      funext u
      exact stateLength_arriveAt R _ x
  | svc q =>
      -- Step 2: a service changes the lengths by `lengthServe`, whatever slot is drawn.
      exact map_stateLength_serve R q x

/-- Conservation of queue lengths (in law): if arrivals join by the length vector only, the law
of the length vector after `k` events is the same under every rule profile: that of the length
chain. -/
theorem map_stateLength_stateLaw (P : QueueProblem) (R : Queue → ServiceRule)
    (r : LengthJoiningStrategy) (k : ℕ) :
    PMF.map stateLength
        (QueueProblem.stateLaw P R (fun (y : QueueState) => r (stateLength y)) k) =
      QueueProblem.lengthLaw P r k := by
  induction k with
  | zero =>
      -- Step 1: the empty state has lengths `(0, 0)`.
      simp only [QueueProblem.stateLaw, QueueProblem.lengthLaw, PMF.pure_map]
      congr 1
  | succ k ih =>
      -- Step 2: push the map through the bind and use one step of conservation.
      simp only [QueueProblem.stateLaw, QueueProblem.lengthLaw]
      rw [PMF.map_bind, ← ih, PMF.bind_map]
      congr 1
      funext x
      exact map_stateLength_step P R r x

/-! ## Conservation along paths: the outcome record -/

/-- `OutcomeRecord` is what the outcome records about one event: an arrival and the queue it
joined (`arr q`), or a service event at a queue (`svc q`); whom a service served is not
recorded. A list of records, most recent first, is an outcome path `(κ_n, J_n)`. -/
inductive OutcomeRecord : Type
  | arr : Queue → OutcomeRecord
  | svc : Queue → OutcomeRecord

/-- `outcomeLength g` is the length vector computed from an outcome path `g` (most recent record
first), starting from `(0, 0)`: an arrival raises the joined queue's length, a service lowers the
served queue's length if it is positive. It involves no service rule. -/
def outcomeLength : List OutcomeRecord → (Queue → ℕ)
  | [] => fun (_ : Queue) => 0
  | OutcomeRecord.arr q :: g => lengthArrive q (outcomeLength g)
  | OutcomeRecord.svc q :: g => lengthServe q (outcomeLength g)

/-- `QueueProblem.outcomeLaw P R β n` is the joint law of the outcome path (most recent record
first) and the state after `n` events, under the rule profile `R` and the joining strategy `β`:
the chain of `QueueProblem.step`, with each event's record written down. -/
def QueueProblem.outcomeLaw (P : QueueProblem) (R : Queue → ServiceRule) (β : JoiningStrategy) :
    ℕ → PMF (List OutcomeRecord × QueueState)
  | 0 => PMF.pure ([], fun (_ : Queue) => ∅)
  | n + 1 => PMF.bind (QueueProblem.outcomeLaw P R β n)
      (fun (z : List OutcomeRecord × QueueState) =>
        PMF.bind (QueueProblem.eventLaw P) (fun (e : QueueEvent) =>
          match e with
          | QueueEvent.arr =>
              PMF.map (fun (u : Queue) =>
                  (OutcomeRecord.arr (Option.getD (β z.2) u) :: z.1,
                    arriveAt R (Option.getD (β z.2) u) z.2))
                (PMF.uniformOfFintype Queue)
          | QueueEvent.svc q =>
              PMF.map (fun (y : QueueState) => (OutcomeRecord.svc q :: z.1, y)) (serve R q z.2)))

/-- Writing the records down does not change the chain: the state part of
`QueueProblem.outcomeLaw` is the state law `QueueProblem.stateLaw`. -/
theorem map_snd_outcomeLaw (P : QueueProblem) (R : Queue → ServiceRule) (β : JoiningStrategy)
    (n : ℕ) :
    PMF.map Prod.snd (QueueProblem.outcomeLaw P R β n) = QueueProblem.stateLaw P R β n := by
  induction n with
  | zero =>
      -- Step 1: both start at the empty state.
      simp only [QueueProblem.outcomeLaw, QueueProblem.stateLaw, PMF.pure_map]
  | succ n ih =>
      -- Step 2: push the projection through the bind; one event projects to `step`.
      simp only [QueueProblem.outcomeLaw, QueueProblem.stateLaw]
      rw [PMF.map_bind, ← ih, PMF.bind_map]
      congr 1
      funext z
      unfold QueueProblem.step
      rw [PMF.map_bind]
      congr 1
      funext e
      cases e with
      | arr => simp only [PMF.map_comp, Function.comp_def]
      | svc q =>
          simp only [PMF.map_comp, Function.comp_def]
          exact PMF.map_id (serve R q z.2)

/-- Conservation of queue lengths (pathwise): on every path the chain can take, under every rule
profile and joining strategy, the lengths of the state are the lengths computed from the outcome
path alone. -/
theorem stateLength_eq_outcomeLength (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) (n : ℕ) :
    ∀ z : List OutcomeRecord × QueueState, z ∈ PMF.support (QueueProblem.outcomeLaw P R β n) →
      stateLength z.2 = outcomeLength z.1 := by
  induction n with
  | zero =>
      -- Step 1: at the start both are `(0, 0)`.
      intro z hz
      simp only [QueueProblem.outcomeLaw, PMF.mem_support_pure_iff] at hz
      subst hz
      funext q
      simp [stateLength, outcomeLength]
  | succ n ih =>
      -- Step 2: unfold one event; the previous pair satisfies the claim by induction.
      intro z hz
      simp only [QueueProblem.outcomeLaw, PMF.mem_support_bind_iff] at hz
      obtain ⟨w, hw, e, -, hze⟩ := hz
      have hprev := ih w hw
      cases e with
      | arr =>
          -- Step 3: an arrival: lengths and outcome lengths both use `lengthArrive`.
          rw [PMF.mem_support_map_iff] at hze
          obtain ⟨u, -, rfl⟩ := hze
          simp only [outcomeLength]
          rw [stateLength_arriveAt, hprev]
      | svc q =>
          -- Step 4: a service: every possible next state has lengths `lengthServe`.
          rw [PMF.mem_support_map_iff] at hze
          obtain ⟨y, hy, rfl⟩ := hze
          simp only [outcomeLength]
          have hmap := map_stateLength_serve R q w.2
          have hy' : stateLength y ∈ PMF.support (PMF.map stateLength (serve R q w.2)) :=
            (PMF.mem_support_map_iff stateLength (serve R q w.2) (stateLength y)).mpr
              ⟨y, hy, rfl⟩
          rw [hmap, PMF.mem_support_pure_iff] at hy'
          rw [hy', hprev]

/-- Regeneration of slot states: on every path, if the outcome path says both queues are empty,
the state is the empty state, whatever the rule profile. So nothing about the past survives
there: the joining probability is `joinProb β q (fun _ => ∅)` after every such outcome path. -/
theorem state_eq_empty_of_outcomeLength_eq_zero (P : QueueProblem) (R : Queue → ServiceRule)
    (β : JoiningStrategy) (n : ℕ) (z : List OutcomeRecord × QueueState)
    (hz : z ∈ PMF.support (QueueProblem.outcomeLaw P R β n))
    (h0 : outcomeLength z.1 = fun (_ : Queue) => 0) :
    z.2 = fun (_ : Queue) => ∅ := by
  -- Step 1: the lengths of the state are those of the outcome path, here `0`.
  have hl := stateLength_eq_outcomeLength P R β n z hz
  rw [h0] at hl
  -- Step 2: a finite set with `0` elements is empty.
  funext q
  exact Finset.card_eq_zero.mp (congrFun hl q)

/-! ## The shape of an FCFS queue -/

/-- Against FCFS, queue `B`'s slots are always `{0, ..., k_B - 1}`: at every state that can
arise, `S_B = range |S_B|`. -/
theorem fcfs_B_eq_range (r : ServiceRule) (x : QueueState) (hx : CanArise (vsFCFS r) x) :
    x Queue.B = Finset.range (Finset.card (x Queue.B)) := by
  induction hx with
  | start => simp
  | arrival q x _ ih =>
      cases q with
      | A =>
          -- Step 1: an arrival at `A` leaves `B` unchanged.
          simp only [arriveAt, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
          exact ih
      | B =>
          -- Step 2: an arrival at `B` takes the lowest free slot of `range k`, which is `k`.
          simp only [arriveAt, Function.update_self, offer, vsFCFS, ServiceRule.fcfs]
          set k := Finset.card (x Queue.B) with hk
          have hfind : Nat.find (Infinite.exists_notMem_finset (x Queue.B)) = k := by
            rw [Nat.find_eq_iff]
            refine ⟨?_, ?_⟩
            · rw [ih]; simp
            · intro m hm; rw [ih]; simp; omega
          rw [hfind, ih, Finset.card_insert_of_notMem (by simp), Finset.card_range,
            Finset.range_add_one]
  | service q x y _ hy ih =>
      cases q with
      | A =>
          -- Step 3: a service at `A` leaves `B` unchanged.
          unfold serve at hy
          split_ifs at hy with hne
          · rw [PMF.mem_support_map_iff] at hy
            obtain ⟨k, -, rfl⟩ := hy
            simp only [serveAt, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
            exact ih
          · rw [PMF.mem_support_pure_iff] at hy
            subst hy; exact ih
      | B =>
          -- Step 4: a service at `B` serves slot `0` and moves everyone up one slot.
          unfold serve at hy
          split_ifs at hy with hne
          · rw [PMF.mem_support_map_iff] at hy
            obtain ⟨k, hk, rfl⟩ := hy
            simp only [vsFCFS, ServiceRule.fcfs, hne, dite_true, PMF.support_pure,
              Set.mem_singleton_iff] at hk
            simp only [serveAt, Function.update_self, vsFCFS, ServiceRule.fcfs]
            set n := Finset.card (x Queue.B) with hn
            have hpos : 0 < n := by rw [hn]; exact Finset.card_pos.mpr hne
            have hmin : Finset.min' (x Queue.B) hne = 0 := by
              apply le_antisymm _ (Nat.zero_le _)
              apply Finset.min'_le
              rw [ih]; simp [hpos]
            rw [hk, hmin]
            have himg : Finset.image (fun (i : ℕ) => i - 1) (Finset.erase (x Queue.B) 0) =
                Finset.range (n - 1) := by
              rw [ih]
              ext m
              simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range]
              constructor
              · rintro ⟨i, ⟨hi0, hin⟩, rfl⟩; omega
              · intro hm; exact ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩
            rw [himg, Finset.card_range]
          · rw [PMF.mem_support_pure_iff] at hy
            subst hy; exact ih

end
