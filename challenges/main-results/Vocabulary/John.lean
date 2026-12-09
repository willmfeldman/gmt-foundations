module

public import Vocabulary.Main

/-!
# Trusted vocabulary: the Hurri-Syrjänen inequality on John domains

John domains (distance-carrot form) and closed cubes, defined from Mathlib, and the claim of
Hurri-Syrjänen's improved Poincaré inequality. It uses `ℝⁿ` from `Vocabulary/Main.lean`. See
`Vocabulary.lean` for the complete trusted surface.

## References

* [HS] R. Hurri-Syrjänen, An improved Poincaré inequality, Proc. Amer. Math. Soc. 120 (1994),
  213–222.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace GMTChallenge

/-- `Ω` is an `L₀`-John domain with base point `x₀` (distance-carrot form): `x₀ ∈ Ω`, and every
`x ∈ Ω` is joined to `x₀` by a curve `γ : [0, 1] → Ω`, continuous on `[0, 1]`, with
`L₀⁻¹ |γ(t) − x| ≤ dist(γ(t), ℝⁿ \ Ω)` for all `t ∈ [0, 1]`. -/
def IsJohnDomain {n : ℕ} (Ω : Set (Rn n)) (L₀ : ℝ) (x₀ : Rn n) : Prop :=
  x₀ ∈ Ω ∧ ∀ x ∈ Ω, ∃ γ : ℝ → Rn n, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = x₀ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω ∧ L₀⁻¹ * ‖γ t - x‖ ≤ infDist (γ t) Ωᶜ

/-- The closed cube `{y | ∀ i, |yᵢ − xᵢ| ≤ s/2}` with centre `x` and side `s`. -/
def closedCube {n : ℕ} (x : Rn n) (s : ℝ) : Set (Rn n) := {y | ∀ i, |y i - x i| ≤ s / 2}

/-- **Hurri-Syrjänen's improved Poincaré inequality** ([HS], `p = 2`, weight `d^{1/2}`). For
`n ≥ 2` and `L₀ > 0` there is `C` such that: if `Ω ⊆ ℝⁿ` is an open `L₀`-John domain with base
point `x₀`, `Q₀` is the closed cube of side `s > 0` centred at `x₀` with
`s √n ≤ dist(Q₀, ℝⁿ \ Ω) ≤ 4 s √n`, and `f ∈ C¹(Ω)`, then
`‖f − f_{Q₀}‖_{L^{2n/(n−1)}(Ω)} ≤ C (∫_Ω |∇f|² d)^{1/2}`, `d = dist(·, ℝⁿ \ Ω)`. -/
def HurriSyrjanenClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ L₀ : ℝ, 0 < L₀ → ∃ C : ℝ, ∀ {Ω : Set (Rn n)} {x₀ : Rn n} {s : ℝ},
    IsOpen Ω → IsJohnDomain Ω L₀ x₀ → 0 < s →
    s * Real.sqrt n ≤ sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) →
    sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) ≤ 4 * (s * Real.sqrt n) →
    ∀ f : Rn n → ℝ, ContDiffOn ℝ 1 f Ω →
      eLpNorm (fun x ↦ f x - ⨍ y in closedCube x₀ s, f y) (ENNReal.ofReal (2 * n / (n - 1)))
          (volume.restrict Ω) ≤
        ENNReal.ofReal C *
          (∫⁻ x in Ω, ‖gradient f x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ)) ^ (2⁻¹ : ℝ)

end GMTChallenge

end
