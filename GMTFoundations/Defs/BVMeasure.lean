/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.BV

/-!
# The derivative measure `|Du|` of a function of locally bounded variation

For `u : ℝⁿ → ℝ` locally integrable on an open set `U` with locally finite variation, the
distributional gradient `Du` is a Radon vector measure on `U` (Evans–Gariepy, Thm 5.1, the
structure theorem for `BV_loc`; Ambrosio–Fusco–Pallara, Def 3.4 and Prop 3.6). This file names it.

* `IsRieszPair U L μ ν`: `(μ, ν)` represents the linear functional `L` on `C^∞_c(U; ℝⁿ)`:
  `μ` is a Radon measure concentrated on `U`, `ν` a measurable `μ`-a.e. unit vector field, and
  `L φ = ∫ ⟪φ, ν⟫ dμ` for every `φ ∈ C^∞_c(U; ℝⁿ)` (the polar decomposition of the vector measure
  representing `L`, AFP Ch. 1).
* `IsBVPair U u μ ν`: `(μ, ν)` represents the distributional gradient of `u` on `U`:
  `∫_U u div φ = ∫ ⟪φ, ν⟫ dμ` for every `φ ∈ C^∞_c(U; ℝⁿ)`. The fields are those of
  `IsGaussGreenPair`; for `u = 1_E` the two notions agree (`isBVPair_indicator_iff`).
* `HasLocallyFiniteVariation U u`: every compact `K ⊆ U` has an open neighbourhood `V ⊆ U` on which
  `u` has finite total variation.
* `bvMeasure U u = |Du|⌊U` and `bvNormal U u`: a pair chosen by `Classical.choose` when one exists
  (otherwise `0` and `0`). The measure is unique when `U` is open (`IsBVPair.unique`).

## Sign convention

As for `IsGaussGreenPair`, the pair is written with the **outer-normal** convention:
`∫_U u div φ = ∫ ⟪φ, ν⟫ dμ`, that is `Du = -ν μ`. Evans–Gariepy (Thm 5.1) write
`∫ u div φ = -∫ φ · σ d‖Du‖`, so `ν = -σ`, and AFP write `Du = ν_u |Du|` with `ν_u = -ν`.
For `u = 1_E` and `E` with smooth boundary, `ν` is the outer unit normal of `E`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, Thm 5.1.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Def 3.4, Prop 3.6.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

/-- `(μ, ν)` represents the functional `L` on `C^∞_c(U; ℝⁿ)`: `μ` is concentrated on `U` and
finite on compact subsets of `U`, `ν` is a measurable `μ`-a.e. unit vector field, and
`L φ = ∫ ⟪φ, ν⟫ dμ` for every `φ ∈ C^∞_c(U; ℝⁿ)`. Every order-zero functional has such a pair
(`exists_isRieszPair`), and on an open `U` it is unique (`IsRieszPair.unique`). -/
structure IsRieszPair (U : Set (Rn n)) (L : (Rn n → Rn n) → ℝ) (μ : Measure (Rn n))
    (ν : Rn n → Rn n) : Prop where
  /-- `μ` is concentrated on `U`. -/
  measure_compl : μ Uᶜ = 0
  /-- `μ` is finite on compact subsets of `U`. -/
  lt_top_of_isCompact : ∀ K, IsCompact K → K ⊆ U → μ K < ∞
  /-- `ν` is measurable. -/
  measurable_normal : Measurable ν
  /-- `ν` is a unit vector `μ`-a.e. -/
  norm_normal : ∀ᵐ x ∂μ, ‖ν x‖ = 1
  /-- The representation formula. -/
  integral_eq : ∀ φ : Rn n → Rn n, IsSmoothTestField U φ → L φ = ∫ x, ⟪φ x, ν x⟫ ∂μ

/-- `(μ, ν)` represents the distributional gradient of `u` on `U` (Evans–Gariepy, Thm 5.1;
AFP Ch. 3): `μ` is a Radon measure concentrated on `U`, `ν` a measurable `μ`-a.e. unit vector
field, and `∫_U u div φ = ∫ ⟪φ, ν⟫ dμ` for every `φ ∈ C^∞_c(U; ℝⁿ)`. Outer-normal sign
convention: `Du = -ν μ`. For `u = 1_E` this is `IsGaussGreenPair U E μ ν`
(`isBVPair_indicator_iff`). When `U` is open and `u` is locally integrable on `U`,
`μ = |Du|⌊U` (`IsBVPair.measure_eq_totalVariationOn`, `IsBVPair.varOuter_eq`). -/
structure IsBVPair (U : Set (Rn n)) (u : Rn n → ℝ) (μ : Measure (Rn n)) (ν : Rn n → Rn n) :
    Prop where
  /-- `μ` is concentrated on `U`. -/
  measure_compl : μ Uᶜ = 0
  /-- `μ` is finite on compact subsets of `U`. -/
  lt_top_of_isCompact : ∀ K, IsCompact K → K ⊆ U → μ K < ∞
  /-- `ν` is measurable. -/
  measurable_normal : Measurable ν
  /-- `ν` is a unit vector `μ`-a.e. -/
  norm_normal : ∀ᵐ x ∂μ, ‖ν x‖ = 1
  /-- The integration-by-parts formula `∫_U u div φ = ∫ ⟪φ, ν⟫ dμ`. -/
  integral_div : ∀ φ : Rn n → Rn n, IsSmoothTestField U φ →
    ∫ x in U, u x * divergence φ x = ∫ x, ⟪φ x, ν x⟫ ∂μ

/-- `u` has locally finite variation on `U`: every compact `K ⊆ U` has an open neighbourhood
`V ⊆ U` with `|Du|(V) < ∞`. For `u` locally integrable on an open `U` this is equivalent to the
existence of a pair (`exists_isBVPair`, `IsBVPair.hasLocallyFiniteVariation`). -/
def HasLocallyFiniteVariation (U : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ totalVariationOn V u < ∞

open Classical in
/-- The derivative measure `|Du|⌊U` (Evans–Gariepy, Thm 5.1; AFP Ch. 3): the measure of a
pair `IsBVPair U u`, chosen by `Classical.choose`, and `0` if there is none. On an open `U` the
pair's measure is unique (`IsBVPair.unique`), and for `u` locally integrable with locally finite
variation `bvMeasure U u V = totalVariationOn V u` for open `V ⊆ U` and
`bvMeasure U u B = varOuter U u B` for every `B ⊆ U`. -/
def bvMeasure (U : Set (Rn n)) (u : Rn n → ℝ) : Measure (Rn n) :=
  if h : ∃ μ ν, IsBVPair U u μ ν then h.choose else 0

open Classical in
/-- The polar vector `ν` of `Du = -ν |Du|` (outer-normal convention), from the same chosen pair as
`bvMeasure U u`, and `0` if there is none. It is unique `|Du|`-a.e. on an open `U`. -/
def bvNormal (U : Set (Rn n)) (u : Rn n → ℝ) : Rn n → Rn n :=
  if h : ∃ μ ν, IsBVPair U u μ ν then h.choose_spec.choose else 0

end GMTFoundations
