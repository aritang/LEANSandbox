import CommHypLean.FinDist
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Distributions on countable sets

The countable counterpart of `CommHyp/CommHypLean/FinDist.lean`. Distributions on countable sets are
Mathlib's `PMF α` (weights in `ℝ≥0∞`, summed with infinite sums), used directly. This file
connects `FinDist` to `PMF`.

**Convention:** explicit code first, then a `Short form:` comment (see `CommHyp/CommHypLean/FinDist.lean`).
-/

noncomputable section

-- APPROVED (user, 2026-12-07)
/-- `toPMF μ` is the finite distribution `μ` as a Mathlib probability mass function:
the same weights, read in `ℝ≥0∞` instead of `ℝ`. -/
def FinDist.toPMF {α : Type} [Fintype α] (μ : FinDist α) : PMF α :=
  PMF.ofFintype (fun (a : α) => ENNReal.ofReal (μ.w a)) (by
    -- Step 1: move `ofReal` outside the sum (every weight is ≥ 0).
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (a : α) (_ : a ∈ Finset.univ) => μ.nonneg a)]
    -- Step 2: the weights sum to 1.
    rw [μ.sum_one, ENNReal.ofReal_one])
-- Short form: μ.toPMF

-- APPROVED (user, 2026-12-07)
/-- `ofPMF p` is a probability mass function `p` on a finite set as a finite distribution:
the same weights, read in `ℝ` instead of `ℝ≥0∞`. -/
def FinDist.ofPMF {α : Type} [Fintype α] (p : PMF α) : FinDist α where
  w := fun (a : α) => (p a).toReal
  nonneg := fun (a : α) => ENNReal.toReal_nonneg
  sum_one := by
    -- Step 1: move `toReal` outside the sum (no weight is `∞`).
    rw [← ENNReal.toReal_sum (fun (a : α) (_ : a ∈ Finset.univ) => PMF.apply_ne_top p a)]
    -- Step 2: on a finite set the infinite sum of weights is the finite sum, and it is 1.
    rw [← tsum_fintype (L := SummationFilter.unconditional α), PMF.tsum_coe, ENNReal.toReal_one]
-- Short form: FinDist.ofPMF p

-- APPROVED (user, 2026-12-07)
/-- Going from `FinDist` to `PMF` and back returns the same finite distribution. -/
theorem FinDist.ofPMF_toPMF {α : Type} [Fintype α] (μ : FinDist α) :
    FinDist.ofPMF (FinDist.toPMF μ) = μ := by
  -- Step 1: two finite distributions are equal if their weights are equal.
  apply FinDist.ext
  funext a
  -- Step 2: the weight at `a` is `(ofReal (μ.w a)).toReal`, which is `μ.w a` since `μ.w a ≥ 0`.
  show (ENNReal.ofReal (μ.w a)).toReal = μ.w a
  exact ENNReal.toReal_ofReal (μ.nonneg a)
-- Short form: (FinDist.toPMF μ).ofPMF = μ

-- APPROVED (user, 2026-12-07)
/-- Going from `PMF` to `FinDist` and back returns the same probability mass function. -/
theorem FinDist.toPMF_ofPMF {α : Type} [Fintype α] (p : PMF α) :
    FinDist.toPMF (FinDist.ofPMF p) = p := by
  -- Step 1: two probability mass functions are equal if their values are equal.
  apply PMF.ext
  intro a
  -- Step 2: the value at `a` is `ofReal (p a).toReal`, which is `p a` since `p a ≠ ∞`.
  show ENNReal.ofReal (p a).toReal = p a
  exact ENNReal.ofReal_toReal (PMF.apply_ne_top p a)
-- Short form: (FinDist.ofPMF p).toPMF = p

-- APPROVED (user, 2026-12-07)
/-- A point mass becomes Mathlib's point mass. -/
theorem FinDist.toPMF_pure {α : Type} [Fintype α] (a : α) :
    FinDist.toPMF (FinDist.pure a) = PMF.pure a := by
  -- Step 1: two probability mass functions are equal if their values are equal.
  apply PMF.ext
  intro b
  -- Step 2: both sides are `1` at `a` and `0` elsewhere.
  simp only [FinDist.toPMF, FinDist.pure, PMF.ofFintype_apply, PMF.pure_apply]
  split_ifs <;> simp
-- Short form: (FinDist.pure a).toPMF = PMF.pure a

-- APPROVED (user, 2026-12-07)
/-- A mixture becomes Mathlib's mixture of the converted parts. -/
theorem FinDist.toPMF_bind {α β : Type} [Fintype α] [Fintype β]
    (μ : FinDist α) (f : α → FinDist β) :
    FinDist.toPMF (FinDist.bind μ f)
      = PMF.bind (FinDist.toPMF μ) (fun (a : α) => FinDist.toPMF (f a)) := by
  -- Step 1: two probability mass functions are equal if their values are equal.
  apply PMF.ext
  intro b
  -- Step 2: write out both sides at `b`.
  simp only [FinDist.toPMF, FinDist.bind, PMF.ofFintype_apply, PMF.bind_apply]
  -- Step 3: the infinite sum over the finite type `α` is the finite sum.
  rw [tsum_fintype (L := SummationFilter.unconditional α)]
  -- Step 4: move `ofReal` through the sum, then through each product (all weights are ≥ 0).
  rw [ENNReal.ofReal_sum_of_nonneg (fun (a : α) (_ : a ∈ Finset.univ) =>
    mul_nonneg (μ.nonneg a) ((f a).nonneg b))]
  exact Finset.sum_congr rfl (fun (a : α) (_ : a ∈ Finset.univ) =>
    ENNReal.ofReal_mul (μ.nonneg a))
-- Short form: (μ >>= f).toPMF = μ.toPMF.bind (fun a => (f a).toPMF)

-- APPROVED (user, 2026-12-07)
/-- A pushforward becomes Mathlib's pushforward. -/
theorem FinDist.toPMF_map {α β : Type} [Fintype α] [Fintype β]
    (g : α → β) (μ : FinDist α) :
    FinDist.toPMF (FinDist.map g μ) = PMF.map g (FinDist.toPMF μ) := by
  -- Step 1: both `map`s are `bind` followed by `pure`.
  show FinDist.toPMF (FinDist.bind μ (fun (a : α) => FinDist.pure (g a)))
    = PMF.bind (FinDist.toPMF μ) (fun (a : α) => PMF.pure (g a))
  -- Step 2: convert the mixture, then each point mass.
  rw [FinDist.toPMF_bind]
  simp only [FinDist.toPMF_pure]
-- Short form: (g <$> μ).toPMF = μ.toPMF.map g

-- APPROVED (user, 2026-12-07)
/-- `IsBoundedPayoff g`: the payoff `g` is bounded: `|g a| ≤ B` for some `B` and every `a`. -/
def IsBoundedPayoff {α : Type} (g : α → ℝ) : Prop :=
  ∃ B : ℝ, ∀ a : α, |g a| ≤ B

-- APPROVED (user, 2026-12-07)
/-- `PMF.E p g` is the expected value of `g : α → ℝ` under `p`: `∑ a, p(a) · g(a)`, an
infinite sum. It is meaningful for bounded `g` (`PMF.summable_E`); otherwise Lean may give `0`. -/
def PMF.E {α : Type} (p : PMF α) (g : α → ℝ) : ℝ :=
  ∑' a : α, (p a).toReal * g a
-- Short form: p.E g

-- APPROVED (user, 2026-12-07)
/-- For a bounded payoff, the sum defining `PMF.E p g` converges. -/
theorem PMF.summable_E {α : Type} (p : PMF α) (g : α → ℝ) (hg : IsBoundedPayoff g) :
    Summable (fun (a : α) => (p a).toReal * g a) := by
  -- Step 1: take the bound `B`.
  obtain ⟨B, hB⟩ := hg
  -- Step 2: the weights `p(a)` have a finite sum, so `B · p(a)` is summable.
  have hp : Summable (fun (a : α) => (p a).toReal * B) :=
    (ENNReal.summable_toReal (PMF.tsum_coe_ne_top p)).mul_right B
  -- Step 3: each term is at most `B · p(a)` in absolute value; compare.
  refine Summable.of_norm_bounded hp (fun (a : α) => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hB a) ENNReal.toReal_nonneg
-- Short form: Summable (fun a => (p a).toReal * g a)

-- APPROVED (user, 2026-12-07)
/-- The finite expectation equals the countable expectation of the converted distribution. -/
theorem FinDist.E_toPMF {α : Type} [Fintype α] (μ : FinDist α) (g : α → ℝ) :
    PMF.E (FinDist.toPMF μ) g = FinDist.E μ g := by
  -- Step 1: write out both sides; the infinite sum over the finite type `α` is the finite sum.
  simp only [PMF.E, FinDist.E, FinDist.toPMF, PMF.ofFintype_apply]
  rw [tsum_fintype (L := SummationFilter.unconditional α)]
  -- Step 2: each weight read back in `ℝ` is `μ.w a`, since `μ.w a ≥ 0`.
  exact Finset.sum_congr rfl (fun (a : α) (_ : a ∈ Finset.univ) => by
    rw [ENNReal.toReal_ofReal (μ.nonneg a)])
-- Short form: μ.toPMF.E g = μ.E g

end
