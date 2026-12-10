import CommHypLean.Countable.Distribution
import Mathlib.Probability.Distributions.Uniform

/-!
# The queue competition problem

Two queues `A`, `B` compete for arriving customers by announcing service rules (note
`QueueCompetition/QueueCompetitionNote/Problem.tex`, Section "The queue competition problem").

This file holds the approved part of the model. The rest of the model is drafted, shown in the
note under "Lean (draft)", and is added here once approved.

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/CommHypLean/FinDist.lean`).
-/

open Classical
noncomputable section

/-! ## Queues and the environment -/

-- APPROVED (user, 2026-12-10)
/-- `Queue` is the set of queues `{A, B}`. -/
inductive Queue : Type
  | A : Queue
  | B : Queue
  deriving DecidableEq, Inhabited

-- APPROVED (user, 2026-12-10)
/-- `Queue.other q` is the other queue `-q`. -/
def Queue.other : Queue → Queue
  | Queue.A => Queue.B
  | Queue.B => Queue.A

-- APPROVED (user, 2026-12-10)
/-- `QueueProblem` is a queue competition environment: the arrival rate `λ` (`arrRate`, with
`0 < λ < 2`); service rates are normalized to `1`. -/
structure QueueProblem : Type where
  arrRate : ℝ
  arrRate_pos : 0 < arrRate
  arrRate_lt_two : arrRate < 2

end
