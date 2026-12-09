/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.John
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Statements: the Hurri-Syrjänen inequality on John domains

* `HurriSyrjanenStatement`: on an `L₀`-John domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, with base point `x₀`, for a
  cube `Q₀` centred at `x₀` with `diam Q₀ ≤ dist(Q₀, ℝⁿ \ Ω) ≤ 4 diam Q₀` and `f ∈ C¹(Ω)`,
  `‖f - f_{Q₀}‖_{L^{2n/(n-1)}(Ω)} ≤ C(n, L₀) ‖|∇f| d^{1/2}‖_{L²(Ω)}`, `d = dist(·, ℝⁿ \ Ω)`
  (R. Hurri-Syrjänen, *An improved Poincaré inequality*, Proc. AMS 120 (1994) 213–222, case
  `p = 2`, `α = 1/2`). Proved as `hurriSyrjanen` in `Sobolev/John/HurriSyrjanen.lean`, by the
  Boman chain argument and Bojarski's lemma.

## Statement pattern

As in `Statements/Perimeter.lean`: `FooStatement n` is the `∀`-closure of the theorem over all
its binders except the dimension `n`.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set
open scoped ENNReal Gradient

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- **Hurri-Syrjänen's improved Poincaré inequality** (`p = 2`, weight `d^{1/2}`). For an open
`L₀`-John domain `Ω ⊆ ℝⁿ` with base point `x₀`, a closed cube `Q₀` of side `s` centred at `x₀`
with `s √n ≤ dist(Q₀, ℝⁿ \ Ω) ≤ 4 s √n`, and `f ∈ C¹(Ω)`:
`‖f - f_{Q₀}‖_{L^{2n/(n-1)}(Ω)} ≤ C (∫_Ω |∇f|² d)^{1/2}`, with `C` depending only on `n` and
`L₀`. -/
def HurriSyrjanenStatement (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (L₀ : ℝ), 0 < L₀ → ∃ C : ℝ, ∀ {Ω : Set (Rn n)} {x₀ : Rn n} {s : ℝ},
    IsOpen Ω → IsJohnDomain Ω L₀ x₀ → 0 < s →
    s * Real.sqrt n ≤ sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) →
    sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) ≤ 4 * (s * Real.sqrt n) →
    ∀ f : Rn n → ℝ, ContDiffOn ℝ 1 f Ω →
      eLpNorm (fun x ↦ f x - ⨍ y in closedCube x₀ s, f y) (ENNReal.ofReal (2 * n / (n - 1)))
          (volume.restrict Ω) ≤
        ENNReal.ofReal C * (∫⁻ x in Ω, ‖∇ f x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ)) ^ (2⁻¹ : ℝ)

end GMTFoundations
