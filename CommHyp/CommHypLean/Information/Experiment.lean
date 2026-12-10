import CommHypLean.FinDist

/-!
# Experiments

An experiment sends a signal whose distribution depends on the state (Kamenica, Lecture 2).

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/CommHypLean/FinDist.lean`).
-/

open Classical
noncomputable section

/-- `Experiment Ω S` is an experiment with signal set `S` on state space `Ω`:
`π ω` is the distribution of the signal when the state is `ω`. -/
abbrev Experiment (Ω S : Type) [Fintype S] : Type :=
  Ω → FinDist S

end
