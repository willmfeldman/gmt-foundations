/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Domain vocabulary: `C²` defining functions and the unit normal

* `IsC2DefiningFunction Ω ρ`: `Ω = {ρ < 0}` for a `C²` function `ρ : ℝⁿ → ℝ` whose gradient does
  not vanish on `{ρ = 0}`. Then `Ω` is open with `∂Ω = {ρ = 0}`, a `C²` hypersurface.
* `unitNormal ρ x = ∇ρ(x)/|∇ρ(x)|` (and `0` where `∇ρ(x) = 0`): on `∂Ω` it is the outer unit
  normal of `Ω = {ρ < 0}`.

The divergence theorem for such domains is `C2DomainGaussGreenStatement` and
`C2DomainDivergenceStatement` (`Statements/Domain.lean`), proved in `Domain/`.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set
open scoped Gradient

variable {n : ℕ}

/-- `ρ` is a `C²` defining function of `Ω`: `Ω = {ρ < 0}`, `ρ ∈ C²(ℝⁿ)` and `∇ρ ≠ 0` on
`{ρ = 0}`. -/
structure IsC2DefiningFunction (Ω : Set (Rn n)) (ρ : Rn n → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 ρ
  eq_setOf : Ω = {x | ρ x < 0}
  gradient_ne_zero : ∀ x, ρ x = 0 → ∇ ρ x ≠ 0

/-- The unit normal `∇ρ/|∇ρ|` of the level sets of `ρ` (`0` where `∇ρ = 0`). -/
def unitNormal (ρ : Rn n → ℝ) (x : Rn n) : Rn n := ‖∇ ρ x‖⁻¹ • ∇ ρ x

end GMTFoundations
