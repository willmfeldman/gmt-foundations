module

public import Vocabulary.Main

/-!
# Trusted vocabulary: the divergence theorem on bounded `C²` domains

`C²` defining functions and the unit normal, defined from Mathlib, and the two claims about
bounded `C²` domains. They use the notions of `Vocabulary/Main.lean` (`ℝⁿ`, `ℋ^{n-1}`, the
divergence, smooth test fields, Gauss–Green pairs). See `Vocabulary.lean` for the complete trusted
surface.

## References

* [EG] L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, CRC Press, 2015.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace GMTChallenge

/-- `ρ` is a `C²` defining function of `Ω`: `ρ ∈ C²(ℝⁿ)`, `Ω = {ρ < 0}`, and the gradient of `ρ`
does not vanish on `{ρ = 0}`. Then `Ω` is open and `∂Ω = {ρ = 0}` is a `C²` hypersurface. -/
structure IsC2DefiningFunction {n : ℕ} (Ω : Set (Rn n)) (ρ : Rn n → ℝ) : Prop where
  /-- `ρ` is twice continuously differentiable on `ℝⁿ`. -/
  contDiff : ContDiff ℝ 2 ρ
  /-- `Ω` is the sublevel set `{ρ < 0}`. -/
  eq_setOf : Ω = {x | ρ x < 0}
  /-- `∇ρ ≠ 0` on the zero set of `ρ`. -/
  gradient_ne_zero : ∀ x, ρ x = 0 → gradient ρ x ≠ 0

/-- The unit normal `∇ρ(x)/|∇ρ(x)|` of the level sets of `ρ` (and `0` where `∇ρ(x) = 0`). On
`∂Ω = {ρ = 0}` it is the outer unit normal of `Ω = {ρ < 0}`. -/
def unitNormal {n : ℕ} (ρ : Rn n → ℝ) (x : Rn n) : Rn n :=
  ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- **Gauss–Green pair of a bounded `C²` domain** ([EG, Theorem 5.16] for a `C²` boundary).
For `n ≥ 2` and a bounded `Ω` with a `C²` defining function `ρ`: `ℋ^{n-1}(∂Ω) < ∞`, and
`(ℋ^{n-1}⌊∂Ω, ∇ρ/|∇ρ|)` is a Gauss–Green pair of `Ω` in `ℝⁿ`, that is,
`∫_Ω div φ = ∫_{∂Ω} ⟪φ, ∇ρ/|∇ρ|⟫ dℋ^{n-1}` for every `φ ∈ C^∞_c(ℝⁿ; ℝⁿ)`. -/
def C2DomainGaussGreenClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {Ω : Set (Rn n)} {ρ : Rn n → ℝ}, IsC2DefiningFunction Ω ρ →
    Bornology.IsBounded Ω →
    hausdorffN n (n - 1) (frontier Ω) < ∞ ∧
    IsGaussGreenPair univ Ω ((hausdorffN n (n - 1)).restrict (frontier Ω)) (unitNormal ρ)

/-- **Divergence theorem on a bounded `C²` domain**, for fields continuous up to the boundary
([EG, Theorem 5.16], extended from `C¹_c` fields). For `n ≥ 2`, a bounded `Ω` with a `C²` defining
function `ρ`, and `F : ℝⁿ → ℝⁿ` continuous on `Ω̄`, `C¹` in `Ω`, with `div F ∈ L¹(Ω)`:
`∫_Ω div F = ∫_{∂Ω} ⟪F, ∇ρ/|∇ρ|⟫ dℋ^{n-1}`. -/
def C2DomainDivergenceClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {Ω : Set (Rn n)} {ρ : Rn n → ℝ}, IsC2DefiningFunction Ω ρ →
    Bornology.IsBounded Ω →
    ∀ F : Rn n → Rn n, ContinuousOn F (closure Ω) → ContDiffOn ℝ 1 F Ω →
      IntegrableOn (divergence F) Ω →
      ∫ x in Ω, divergence F x = ∫ x in frontier Ω, ⟪F x, unitNormal ρ x⟫ ∂hausdorffN n (n - 1)

end GMTChallenge

end
