/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Domain
public import GMTFoundations.Defs.GMT

/-!
# Statements: the divergence theorem on bounded `C²` domains

Two headline statements about a bounded `Ω = {ρ < 0}` with a `C²` defining function `ρ`
(`IsC2DefiningFunction`), with `σ = ℋ^{n-1}⌊∂Ω` and `ν = ∇ρ/|∇ρ|` (`unitNormal`).

* `C2DomainGaussGreenStatement`: `σ` is finite and `(σ, ν)` is a Gauss–Green pair of `Ω` in `ℝⁿ`
  (Evans–Gariepy, Thm 5.16 for `C²` boundaries). Proved as `c2DomainGaussGreen` in
  `Domain/GaussGreen.lean`.
* `C2DomainDivergenceStatement`: `∫_Ω div F = ∫_{∂Ω} ⟨F, ν⟩ dℋ^{n-1}` for every field `F` that is
  continuous on `Ω̄`, `C¹` in `Ω`, with `div F ∈ L¹(Ω)` (Evans–Gariepy, Thm 5.16, extended to fields
  that are only continuous up to the boundary). Proved as `c2DomainDivergence` in
  `Domain/Divergence.lean`.

## Statement pattern

As in `Statements/Perimeter.lean`: `FooStatement n` is the `∀`-closure of the theorem over all
its binders except the dimension `n`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- **Gauss–Green pair of a `C²` domain.** For a bounded `Ω` with a `C²` defining function `ρ`,
`ℋ^{n-1}(∂Ω) < ∞` and `(ℋ^{n-1}⌊∂Ω, ∇ρ/|∇ρ|)` is a Gauss–Green pair of `Ω` in `ℝⁿ`. -/
def C2DomainGaussGreenStatement (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) {Ω : Set (Rn n)} {ρ : Rn n → ℝ}, IsC2DefiningFunction Ω ρ →
    Bornology.IsBounded Ω →
    hausdorffN n (n - 1) (frontier Ω) < ∞ ∧
    IsGaussGreenPair univ Ω ((hausdorffN n (n - 1)).restrict (frontier Ω)) (unitNormal ρ)

set_option linter.unusedVariables false in
/-- **Divergence theorem on a `C²` domain**, for fields continuous up to the boundary. For a
bounded `Ω` with a `C²` defining function `ρ` and `F` continuous on `Ω̄`, `C¹` in `Ω`, with
integrable divergence on `Ω`: `∫_Ω div F = ∫_{∂Ω} ⟨F, ∇ρ/|∇ρ|⟩ dℋ^{n-1}`. -/
def C2DomainDivergenceStatement (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) {Ω : Set (Rn n)} {ρ : Rn n → ℝ}, IsC2DefiningFunction Ω ρ →
    Bornology.IsBounded Ω →
    ∀ F : Rn n → Rn n, ContinuousOn F (closure Ω) → ContDiffOn ℝ 1 F Ω →
      IntegrableOn (divergence F) Ω →
      ∫ x in Ω, divergence F x = ∫ x in frontier Ω, ⟪F x, unitNormal ρ x⟫ ∂hausdorffN n (n - 1)

end GMTFoundations
