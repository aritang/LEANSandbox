import CommHypLean.Information.Experiment
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The information design problem

States `Ω` with a prior, players `i : ι` with actions `A i` and signals `S i` (all finite).
A designer chooses an information structure (signal sets and an experiment); the players play
the induced game (Lecture note, Section "The information design problem", Definitions 4.1 and
4.3–4.6; Bergemann and Morris 2016).

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/CommHypLean/FinDist.lean`).
-/

open Classical
noncomputable section

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {A S : ι → Type} [∀ i : ι, Fintype (A i)] [∀ i : ι, Fintype (S i)]

/-- `InfoDesignProblem ι Ω A` is an information design problem: a prior `μ₀` on states,
payoffs `u i a ω` of each player `i`, and the designer's payoff `v a ω`. -/
structure InfoDesignProblem (ι Ω : Type) (A : ι → Type) [Fintype Ω] where
  μ₀ : FinDist Ω
  u : ι → (∀ i : ι, A i) → Ω → ℝ
  v : (∀ i : ι, A i) → Ω → ℝ

/-- `InfoStructure ι Ω S` is an information structure: player `i` receives signals in `S i`,
and `π ω` is the distribution of the signal profile in state `ω`. -/
abbrev InfoStructure (ι Ω : Type) [Fintype ι] (S : ι → Type) [∀ i : ι, Fintype (S i)] : Type :=
  Experiment Ω (∀ i : ι, S i)

/-- `InfoStrategy S A i` is a strategy of player `i`: a distribution of actions for each
signal `i` can receive. -/
abbrev InfoStrategy (S A : ι → Type) [∀ i : ι, Fintype (A i)] (i : ι) : Type :=
  S i → FinDist (A i)

/-- `actionLaw π σ ω` is the distribution of action profiles in state `ω`: draw the signal
profile `s` from `π ω`, then each player's action `a i` from `σ i (s i)`, independently. -/
def actionLaw (π : InfoStructure ι Ω S) (σ : ∀ i : ι, InfoStrategy S A i) (ω : Ω) :
    FinDist (∀ i : ι, A i) :=
  FinDist.bind (π ω) (fun (s : ∀ i : ι, S i) => FinDist.pi (fun (i : ι) => σ i (s i)))
-- Short form: π ω >>= fun s => ⨂ (fun i => σ i (s i))

/-- `playerPayoff P π σ i` is player `i`'s expected payoff `U_i(σ)` in the induced game. -/
def InfoDesignProblem.playerPayoff (P : InfoDesignProblem ι Ω A) (π : InfoStructure ι Ω S)
    (σ : ∀ i : ι, InfoStrategy S A i) (i : ι) : ℝ :=
  FinDist.E P.μ₀ (fun (ω : Ω) =>
    FinDist.E (actionLaw π σ ω) (fun (a : ∀ j : ι, A j) => P.u i a ω))
-- Short form: 𝔼[fun ω => 𝔼[fun a => P.u i a ω ; actionLaw π σ ω] ; P.μ₀]

/-- `designerPayoff P π σ` is the designer's expected payoff `V(π, σ)` in the induced game. -/
def InfoDesignProblem.designerPayoff (P : InfoDesignProblem ι Ω A) (π : InfoStructure ι Ω S)
    (σ : ∀ i : ι, InfoStrategy S A i) : ℝ :=
  FinDist.E P.μ₀ (fun (ω : Ω) =>
    FinDist.E (actionLaw π σ ω) (fun (a : ∀ j : ι, A j) => P.v a ω))
-- Short form: 𝔼[fun ω => 𝔼[fun a => P.v a ω ; actionLaw π σ ω] ; P.μ₀]

/-- `IsBayesNash P π σ` says `σ` is a Bayes–Nash equilibrium of the induced game: no player
`i` gains by switching to another strategy `σ'`. -/
def InfoDesignProblem.IsBayesNash (P : InfoDesignProblem ι Ω A) (π : InfoStructure ι Ω S)
    (σ : ∀ i : ι, InfoStrategy S A i) : Prop :=
  ∀ (i : ι) (σ' : InfoStrategy S A i),
    InfoDesignProblem.playerPayoff P π (Function.update σ i σ') i
      ≤ InfoDesignProblem.playerPayoff P π σ i

/-- `designerValue P` is the designer's value: the supremum of the designer's payoff over all
information structures (finite signal sets `S` and an experiment `π`) and all Bayes–Nash
equilibria `σ` of the induced game. (Lean's `sSup` of an empty or unbounded set of reals is
`0`; the set here is bounded, and it is nonempty once an equilibrium exists.) -/
def InfoDesignProblem.designerValue (P : InfoDesignProblem ι Ω A) : ℝ :=
  sSup {x : ℝ | ∃ (S : ι → Type) (_ : ∀ i : ι, Fintype (S i)) (π : InfoStructure ι Ω S)
    (σ : ∀ i : ι, InfoStrategy S A i),
    InfoDesignProblem.IsBayesNash P π σ ∧ InfoDesignProblem.designerPayoff P π σ = x}

end
