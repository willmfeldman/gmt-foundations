/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.BVMeasure
public import GMTFoundations.Defs.FreeDiscontinuity
public import GMTFoundations.Perimeter.VectorRiesz
import GMTFoundations.BV.Coarea
import GMTFoundations.BV.GoodLevels
import GMTFoundations.BV.OuterRegular
import GMTFoundations.BV.TotalVariation
import GMTFoundations.Perimeter.GaussGreenPair.Basic
import GMTFoundations.Perimeter.GaussGreenPair.WeightedTV
import GMTFoundations.Perimeter.Mollify
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The derivative measure of a function of locally bounded variation

Let `U ⊆ ℝⁿ` be open and `u` locally integrable on `U`. This file proves the structure theorem
for `BV_loc(U)` (Evans–Gariepy, Thm 5.1; AFP Ch. 3) in the vocabulary of
`Defs/BVMeasure.lean`, by generalizing this library's Gauss–Green pairs (`IsGaussGreenPair`, the
case `u = 1_E`) from indicators to functions.

## Main results

* Riesz pairs (`IsRieszPair U L μ ν`, any functional `L`):
  `IsRieszPair.measure_eq_iSup` (`μ V = sup {L φ : φ ∈ C^∞_c(V; ℝⁿ), |φ| ≤ 1}` for open
  `V ⊆ U`), `IsRieszPair.unique`, `IsRieszPair.restrict`, `exists_isRieszPair`.
* `isBVPair_indicator_iff`: for measurable `E`, `IsBVPair U 1_E μ ν ↔ IsGaussGreenPair U E μ ν`.
* `exists_isBVPair`: `u ∈ L¹_loc(U)` with locally finite variation has a pair; conversely
  `IsBVPair.hasLocallyFiniteVariation`. `isBVPair_bvMeasure`: the chosen pair is one.
* `IsBVPair.integral_mul_divergence_of_contDiff`: the formula for `C¹_c` test fields.
* `IsBVPair.measure_eq_totalVariationOn`: `μ V = |Du|(V) = totalVariationOn V u` for open
  `V ⊆ U`.
* `IsBVPair.unique`, `IsBVPair.bvMeasure_eq`, `IsBVPair.restrict`, `IsBVPair.congr_ae`,
  `isBVPair_const`, `IsBVPair.const_smul`, `bvMeasure_const_smul`.
* `IsBVPair.varOuter_eq`, `varOuter_eq_bvMeasure`: `varOuter U u B = |Du|(B)` for **every**
  `B ⊆ U` (with `BV/OuterRegular.lean`), and `isSBV_iff_bvMeasure_null`.

## Sign convention

Outer-normal convention throughout: `∫_U u div φ = ∫ ⟪φ, ν⟫ dμ`, i.e. `Du = -ν μ`.

## Implementation notes

The approximation lemma `IsRieszPair.exists_smooth_integral_norm_sub_le`, the uniqueness of the
normal and the `C¹` formula are the proofs of `IsGaussGreenPair.exists_smooth_integral_norm_sub_le`,
`IsGaussGreenPair.ae_eq_normal` (`Perimeter/GaussGreenPair/{Basic,API}.lean`) and
`IsGaussGreenPair.integral_divergence_of_contDiff` (`Perimeter/GaussGreenPair/WeightedTV.lean`),
restated for an arbitrary functional (resp. for `u` instead of `1_E`); those proofs use only the
first four fields of the pair. Uniqueness of the measure is derived instead from the outer
regularity of `BV/OuterRegular.lean`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, Thm 1.38, Thm 5.1.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Def 3.4, Prop 3.6.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal RealInnerProductSpace

public section

namespace GMTFoundations

variable {n : ℕ}

/-! ### Riesz pairs -/

section RieszPair

variable {U V : Set (Rn n)} {L : (Rn n → Rn n) → ℝ} {μ : Measure (Rn n)} {ν : Rn n → Rn n}

/-- Every order-zero functional on `C^∞_c(U; ℝⁿ)`, `U` open, has a Riesz pair. -/
theorem exists_isRieszPair (hU : IsOpen U) (hL : IsVecOrderZero U L) :
    ∃ μ ν, IsRieszPair U L μ ν := by
  obtain ⟨μ, ν, h1, h2, h3, h4, h5⟩ := exists_rieszPair hU hL
  exact ⟨μ, ν, ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsRieszPair

/-- `⟪φ, ν⟫` is `μ`-integrable for continuous `φ` with compact support in `U`. -/
theorem integrable_inner (h : IsRieszPair U L μ ν) {φ : Rn n → Rn n}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x ↦ ⟪φ x, ν x⟫) μ := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hT : μ (tsupport φ) < ⊤ := h.lt_top_of_isCompact _ hφc hφU
  refine Integrable.mono' ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2
    (integrableOn_const hT.ne) : Integrable ((tsupport φ).indicator fun _ ↦ C) μ)
    (hφ.measurable.inner h.measurable_normal).aestronglyMeasurable ?_
  filter_upwards [h.norm_normal] with x hx
  by_cases hxT : x ∈ tsupport φ
  · rw [indicator_of_mem hxT, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hx, mul_one]; exact hC x)
  · have : φ x = 0 := image_eq_zero_of_notMem_tsupport hxT
    simp [this, indicator_of_notMem hxT]

/-- A field bounded by `1` and vanishing off a measurable `V` pairs with `ν` to at most `μ V`. -/
theorem ofReal_integral_inner_le (h : IsRieszPair U L μ ν) (hV : MeasurableSet V)
    {φ : Rn n → Rn n} (hφV : ∀ x ∉ V, φ x = 0) (hφ1 : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, ⟪φ x, ν x⟫ ∂μ) ≤ μ V := by
  rcases eq_top_or_lt_top (μ V) with hμV | hμV
  · rw [hμV]; exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hind : Integrable (V.indicator (1 : Rn n → ℝ)) μ :=
    (integrable_indicator_iff hV).2 (integrableOn_const hμV.ne)
  have := norm_integral_le_of_norm_le hind (f := fun x ↦ ⟪φ x, ν x⟫) (by
    filter_upwards [h.norm_normal] with x hx
    by_cases hxV : x ∈ V
    · rw [indicator_of_mem hxV, Pi.one_apply, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hx, mul_one]
      exact hφ1 x
    · simp [hφV x hxV, indicator_of_notMem hxV])
  rw [integral_indicator_one hV] at this
  exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])

end IsRieszPair

/-! #### The total-variation formula for Riesz pairs -/

/-- The radial retraction `v ↦ v / max(1, |v|)` onto the closed unit ball. -/
private noncomputable def retract (v : Rn n) : Rn n := (max 1 ‖v‖)⁻¹ • v

private theorem max_one_norm_pos (v : Rn n) : 0 < max 1 ‖v‖ :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

private theorem norm_retract (v : Rn n) : ‖retract v‖ = ‖v‖ / max 1 ‖v‖ := by
  rw [retract, norm_smul, norm_inv, Real.norm_of_nonneg (max_one_norm_pos v).le, inv_mul_eq_div]

private theorem norm_retract_le_one (v : Rn n) : ‖retract v‖ ≤ 1 := by
  rw [norm_retract, div_le_one (max_one_norm_pos v)]
  exact le_max_right _ _

private theorem norm_retract_le (v : Rn n) : ‖retract v‖ ≤ ‖v‖ := by
  rw [norm_retract]
  exact div_le_self (norm_nonneg _) (le_max_left _ _)

private theorem continuous_retract : Continuous (retract : Rn n → Rn n) :=
  ((continuous_const.max continuous_norm).inv₀ fun v ↦ (max_one_norm_pos v).ne').smul
    continuous_id

private theorem norm_sub_retract_le {u v : Rn n} (hu : ‖u‖ = 1) : ‖v - retract v‖ ≤ ‖u - v‖ := by
  rcases le_total ‖v‖ 1 with h | h
  · simp [retract, max_eq_left h]
  · have hv : 0 < ‖v‖ := lt_of_lt_of_le one_pos h
    have hinv : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    calc ‖v - retract v‖ = ‖(1 - ‖v‖⁻¹) • v‖ := by
          rw [retract, max_eq_right h, sub_smul, one_smul]
      _ = (1 - ‖v‖⁻¹) * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      _ = ‖v‖ - ‖u‖ := by rw [hu]; field_simp
      _ ≤ ‖v - u‖ := norm_sub_norm_le v u
      _ = ‖u - v‖ := norm_sub_rev v u

namespace IsRieszPair

/-- The approximation step (EG Thm 1.38): on a compact `K ⊆ V`, the field `1_K ν` is the
`L¹(μ)`-limit of fields `φ ∈ C^∞_c(V; ℝⁿ)` with `|φ| ≤ 1`. -/
theorem exists_smooth_integral_norm_sub_le (h : IsRieszPair U L μ ν) (hV : IsOpen V)
    (hVU : V ⊆ U) {K : Set (Rn n)} (hK : IsCompact K) (hKV : K ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, IsSmoothTestField V φ ∧ (∀ x, ‖φ x‖ ≤ 1) ∧
      Integrable (fun x ↦ ‖φ x - K.indicator ν x‖) μ ∧
      ∫ x, ‖φ x - K.indicator ν x‖ ∂μ ≤ 3 * ε := by
  obtain ⟨K', hK', hKK', hK'V⟩ := exists_compact_between hK hV hKV
  have hμK' : μ K' < ⊤ := h.lt_top_of_isCompact K' hK' (hK'V.trans hVU)
  set m := μ.restrict K' with hm
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hμK'.ne
  have : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
  have hν1 : ∀ᵐ x ∂m, ‖ν x‖ = 1 := ae_restrict_of_ae h.norm_normal
  set g : Rn n → Rn n := K.indicator ν with hg_def
  have hg : Integrable g m := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (h.measurable_normal.indicator hK.measurableSet).aestronglyMeasurable ?_
    filter_upwards [hν1] with x hx
    by_cases hxK : x ∈ K <;> simp [hg_def, hxK, hx]
  obtain ⟨ψ, -, hψint, hψcont, hψi⟩ := hg.exists_hasCompactSupport_integral_sub_le hε
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKK')
  set φ₀ : Rn n → Rn n := fun x ↦ χ x • retract (ψ x) with hφ₀
  have hφ₀cont : Continuous φ₀ := χ.continuous.smul (continuous_retract.comp hψcont)
  have hφ₀supp : support φ₀ ⊆ K' := by
    intro x hx
    by_contra hxK'
    have : χ x = 0 := hχ0 (fun hi ↦ hxK' (interior_subset hi))
    exact hx (by simp [hφ₀, this])
  have hφ₀norm : ∀ x, ‖φ₀ x‖ ≤ 1 := by
    intro x
    rw [hφ₀, norm_smul, Real.norm_of_nonneg (hχI x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχI x).2).trans (norm_retract_le_one _)
  have hpt₀ : ∀ᵐ x ∂m, ‖φ₀ x - g x‖ ≤ 2 * ‖g x - ψ x‖ := by
    filter_upwards [hν1] with x hx
    by_cases hxK : x ∈ K
    · have h1 := norm_sub_retract_le (v := ψ x) hx
      simp only [hφ₀, hχ1 hxK, Pi.one_apply, one_smul, hg_def, indicator_of_mem hxK]
      have h2 := norm_sub_rev (retract (ψ x)) (ψ x)
      have h3 := norm_sub_rev (ψ x) (ν x)
      have h4 := norm_sub_le_norm_sub_add_norm_sub (retract (ψ x)) (ψ x) (ν x)
      linarith
    · simp only [hg_def, indicator_of_notMem hxK, sub_zero, zero_sub, norm_neg]
      rw [hφ₀, norm_smul, Real.norm_of_nonneg (hχI x).1]
      have := (mul_le_of_le_one_left (norm_nonneg _) (hχI x).2).trans (norm_retract_le (ψ x))
      linarith [norm_nonneg (ψ x)]
  set t := (μ K').toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  set δ := min (1 / 2) (ε / (2 * (t + 1))) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδε : 2 * δ * t ≤ ε := by
    have : δ ≤ ε / (2 * (t + 1)) := min_le_right _ _
    calc 2 * δ * t ≤ 2 * (ε / (2 * (t + 1))) * t := by gcongr
      _ = ε * (t / (t + 1)) := by field_simp
      _ ≤ ε * 1 := by gcongr; exact div_le_one_of_le₀ (by linarith) (by linarith)
      _ = ε := mul_one ε
  obtain ⟨φ, hφs, hφapprox, hφsupp⟩ :=
    (by fun_prop : Continuous fun x ↦ (1 - δ) • φ₀ x).exists_contDiff_approx
      (ε := fun _ ↦ δ) ⊤ continuous_const (fun _ ↦ hδpos)
  have hφsupp' : support φ ⊆ K' := hφsupp.trans
    ((support_const_smul_subset (1 - δ) φ₀).trans hφ₀supp)
  have hφts : tsupport φ ⊆ K' := closure_minimal hφsupp' hK'.isClosed
  have hφclose : ∀ x, ‖φ x - φ₀ x‖ ≤ 2 * δ := by
    intro x
    have h1 := (hφapprox x).le
    rw [dist_eq_norm] at h1
    have h2 : ‖φ₀ x - (1 - δ) • φ₀ x‖ ≤ δ := by
      rw [show φ₀ x - (1 - δ) • φ₀ x = δ • φ₀ x by rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_of_nonneg hδpos.le]
      exact mul_le_of_le_one_right hδpos.le (hφ₀norm x)
    calc ‖φ x - φ₀ x‖ = ‖(φ x - (1 - δ) • φ₀ x) - (φ₀ x - (1 - δ) • φ₀ x)‖ := by abel_nf
      _ ≤ ‖φ x - (1 - δ) • φ₀ x‖ + ‖φ₀ x - (1 - δ) • φ₀ x‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  have hφnorm : ∀ x, ‖φ x‖ ≤ 1 := by
    intro x
    have h1 := (hφapprox x).le
    rw [dist_eq_norm] at h1
    have h2 : ‖(1 - δ) • φ₀ x‖ ≤ 1 - δ := by
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) (hφ₀norm x)
    calc ‖φ x‖ = ‖(φ x - (1 - δ) • φ₀ x) + (1 - δ) • φ₀ x‖ := by abel_nf
      _ ≤ ‖φ x - (1 - δ) • φ₀ x‖ + ‖(1 - δ) • φ₀ x‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have hφsupp_g : ∀ x ∉ K', ‖φ x - g x‖ = 0 := by
    intro x hx
    have h1 : φ x = 0 := by by_contra hne; exact hx (hφsupp' hne)
    have h2 : g x = 0 := by
      rw [hg_def, indicator_of_notMem fun hxK ↦ hx (hKK'.trans interior_subset hxK)]
    simp [h1, h2]
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖φ x - g x‖) m :=
    ((hφs.continuous.measurable.sub
      (h.measurable_normal.indicator hK.measurableSet)).norm).aestronglyMeasurable
  have hbd2 : ∀ᵐ x ∂m, ‖φ x - g x‖ ≤ 2 * δ + 2 * ‖g x - ψ x‖ := by
    filter_upwards [hpt₀] with x hx
    calc ‖φ x - g x‖ ≤ ‖φ x - φ₀ x‖ + ‖φ₀ x - g x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ + 2 * ‖g x - ψ x‖ := add_le_add (hφclose x) hx
  have hdiff : Integrable (fun x ↦ ‖g x - ψ x‖) m := (hg.sub hψi).norm
  have hintm : Integrable (fun x ↦ ‖φ x - g x‖) m := by
    refine Integrable.mono' ((integrable_const (2 * δ)).add (hdiff.const_mul 2)) hmeas ?_
    filter_upwards [hbd2] with x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hint : Integrable (fun x ↦ ‖φ x - g x‖) μ :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero hintm hφsupp_g
  refine ⟨φ, ⟨hφs, HasCompactSupport.of_support_subset_isCompact hK' hφsupp', hφts.trans hK'V⟩,
    hφnorm, hint, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hφsupp_g]
  have hmt : m.real univ = t := by
    rw [measureReal_def, hm, Measure.restrict_apply_univ]
  calc ∫ x, ‖φ x - g x‖ ∂m ≤ ∫ x, (2 * δ + 2 * ‖g x - ψ x‖) ∂m :=
        integral_mono_ae hintm ((integrable_const _).add (hdiff.const_mul 2)) hbd2
    _ = 2 * δ * t + 2 * ∫ x, ‖g x - ψ x‖ ∂m := by
        rw [integral_add (integrable_const _) (hdiff.const_mul 2), integral_const, smul_eq_mul,
          hmt, integral_const_mul]; ring
    _ ≤ ε + 2 * ε := add_le_add hδε (by linarith)
    _ = 3 * ε := by ring

/-- On a compact `K ⊆ V`, `μ K` is almost attained by `L φ` with `φ ∈ C^∞_c(V; ℝⁿ)`, `|φ| ≤ 1`. -/
private theorem exists_smooth_of_isCompact (h : IsRieszPair U L μ ν) (hV : IsOpen V)
    (hVU : V ⊆ U) {K : Set (Rn n)} (hK : IsCompact K) (hKV : K ⊆ V) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ, IsSmoothTestField V φ ∧ (∀ x, ‖φ x‖ ≤ 1) ∧
      (μ K).toReal - 3 * ε ≤ ∫ x, ⟪φ x, ν x⟫ ∂μ := by
  obtain ⟨φ, hφ, hφ1, hint, hL1⟩ := h.exists_smooth_integral_norm_sub_le hV hVU hK hKV hε
  refine ⟨φ, hφ, hφ1, ?_⟩
  have hμK : μ K < ⊤ := h.lt_top_of_isCompact K hK (hKV.trans hVU)
  have hgν : (fun x ↦ ⟪K.indicator ν x, ν x⟫) =ᵐ[μ] K.indicator (1 : Rn n → ℝ) := by
    filter_upwards [h.norm_normal] with x hx
    by_cases hxK : x ∈ K
    · simp [indicator_of_mem hxK, hx]
    · simp [indicator_of_notMem hxK]
  have hind : Integrable (K.indicator (1 : Rn n → ℝ)) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hμK.ne)
  have hgint : Integrable (fun x ↦ ⟪K.indicator ν x, ν x⟫) μ := hind.congr hgν.symm
  have hdint : Integrable (fun x ↦ ⟪φ x - K.indicator ν x, ν x⟫) μ := by
    refine hint.mono' ((hφ.1.continuous.measurable.sub (h.measurable_normal.indicator
      hK.measurableSet)).inner h.measurable_normal).aestronglyMeasurable ?_
    filter_upwards [h.norm_normal] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hx, mul_one])
  have hsplit : ∫ x, ⟪φ x, ν x⟫ ∂μ =
      ∫ x, ⟪K.indicator ν x, ν x⟫ ∂μ + ∫ x, ⟪φ x - K.indicator ν x, ν x⟫ ∂μ := by
    rw [← integral_add hgint hdint]
    congr 1; funext x; rw [← inner_add_left, add_sub_cancel]
  have h1 : ∫ x, ⟪K.indicator ν x, ν x⟫ ∂μ = (μ K).toReal := by
    rw [integral_congr_ae hgν, integral_indicator_one hK.measurableSet, measureReal_def]
  have h2 : -(3 * ε) ≤ ∫ x, ⟪φ x - K.indicator ν x, ν x⟫ ∂μ := by
    have hn := norm_integral_le_of_norm_le hint
      (f := fun x ↦ ⟪φ x - K.indicator ν x, ν x⟫) (by
        filter_upwards [h.norm_normal] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by rw [hx, mul_one]))
    rw [Real.norm_eq_abs] at hn
    have := neg_abs_le (∫ x, ⟪φ x - K.indicator ν x, ν x⟫ ∂μ)
    linarith
  linarith

/-- **Total-variation formula for a Riesz pair.** For an open `V ⊆ U`,
`μ V = sup {L φ : φ ∈ C^∞_c(V; ℝⁿ), |φ| ≤ 1}`. -/
theorem measure_eq_iSup (h : IsRieszPair U L μ ν) (hV : IsOpen V) (hVU : V ⊆ U) :
    μ V = ⨆ (φ : Rn n → Rn n) (_ : IsSmoothTestField V φ) (_ : ∀ x, ‖φ x‖ ≤ 1),
      ENNReal.ofReal (L φ) := by
  refine le_antisymm ?_ (iSup₂_le fun φ hφ ↦ iSup_le fun hφ1 ↦ ?_)
  · refine measure_le_of_forall_isCompact hV fun K hK hKV ↦ ?_
    have hμK : μ K < ⊤ := h.lt_top_of_isCompact K hK (hKV.trans hVU)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨φ, hφ, hφ1, hlow⟩ := exists_smooth_of_isCompact h hV hVU hK hKV
      (ε := (ε : ℝ) / 3) (by positivity)
    have hS : ENNReal.ofReal (L φ) ≤
        ⨆ (φ : Rn n → Rn n) (_ : IsSmoothTestField V φ) (_ : ∀ x, ‖φ x‖ ≤ 1),
          ENNReal.ofReal (L φ) :=
      le_iSup₂_of_le φ hφ (le_iSup_of_le hφ1 le_rfl)
    rw [h.integral_eq φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩] at hS
    calc μ K = ENNReal.ofReal (μ K).toReal := (ENNReal.ofReal_toReal hμK.ne).symm
      _ ≤ ENNReal.ofReal (∫ x, ⟪φ x, ν x⟫ ∂μ + ε) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∫ x, ⟪φ x, ν x⟫ ∂μ) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ ≤ _ := by rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add hS le_rfl
  · rw [h.integral_eq φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩]
    exact h.ofReal_integral_inner_le hV.measurableSet
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hφ.2.2 hx')) hφ1

/-- **Uniqueness of the measure.** Two Riesz pairs of the same functional on an open `U` have the
same measure. -/
theorem measure_eq {μ₁ μ₂ : Measure (Rn n)} {ν₁ ν₂ : Rn n → Rn n} (h₁ : IsRieszPair U L μ₁ ν₁)
    (h₂ : IsRieszPair U L μ₂ ν₂) (hU : IsOpen U) : μ₁ = μ₂ :=
  measure_ext_of_forall_isOpen_subset hU h₁.measure_compl h₂.measure_compl
    h₁.lt_top_of_isCompact h₂.lt_top_of_isCompact fun V hV hVU ↦ by
      rw [h₁.measure_eq_iSup hV hVU, h₂.measure_eq_iSup hV hVU]

/-- **Uniqueness of the normal.** Two Riesz pairs of the same functional on an open `U` with the
same measure have `μ`-a.e. equal normals. -/
theorem ae_eq_normal {ν₁ ν₂ : Rn n → Rn n} (h₁ : IsRieszPair U L μ ν₁)
    (h₂ : IsRieszPair U L μ ν₂) (hU : IsOpen U) : ν₁ =ᵐ[μ] ν₂ := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hloc : LocallyIntegrableOn (fun x ↦ ν₁ x - ν₂ x) U μ := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    have : IsFiniteMeasure (μ.restrict K) :=
      isFiniteMeasure_restrict.2 (h₁.lt_top_of_isCompact K hK hKU).ne
    refine Integrable.mono' (integrable_const (2 : ℝ))
      (h₁.measurable_normal.sub h₂.measurable_normal).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae h₁.norm_normal, ae_restrict_of_ae h₂.norm_normal]
      with x hx1 hx2
    exact (norm_sub_le _ _).trans (by rw [hx1, hx2]; norm_num)
  have hc : ∀ᵐ x ∂μ, x ∈ U := by
    rw [ae_iff]
    simpa [compl_def] using h₁.measure_compl
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgU ↦ by
    have hφ : ∀ i, IsSmoothTestField U (fun x ↦ g x • b i) := fun i ↦
      IsTestFunction.smul_const ⟨hg, hgc, hgU⟩ (b i)
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
    have hT : μ (tsupport g) < ⊤ := h₁.lt_top_of_isCompact _ hgc hgU
    have hvec : Integrable (fun x ↦ g x • (ν₁ x - ν₂ x)) μ := by
      refine Integrable.mono' ((integrable_indicator_iff (isClosed_tsupport g).measurableSet).2
        (integrableOn_const hT.ne) : Integrable ((tsupport g).indicator fun _ ↦ C * 2) μ)
        (hg.continuous.measurable.smul
          (h₁.measurable_normal.sub h₂.measurable_normal)).aestronglyMeasurable ?_
      filter_upwards [h₁.norm_normal, h₂.norm_normal] with x hx1 hx2
      by_cases hxT : x ∈ tsupport g
      · rw [indicator_of_mem hxT, norm_smul]
        exact mul_le_mul (hC x) ((norm_sub_le _ _).trans (by rw [hx1, hx2]; norm_num))
          (norm_nonneg _) ((norm_nonneg _).trans (hC x))
      · have : g x = 0 := image_eq_zero_of_notMem_tsupport hxT
        simp [this, indicator_of_notMem hxT]
    rw [← b.sum_repr' (∫ x, g x • (ν₁ x - ν₂ x) ∂μ)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpt : (fun x ↦ ⟪b i, g x • (ν₁ x - ν₂ x)⟫) =
        fun x ↦ ⟪g x • b i, ν₁ x⟫ - ⟪g x • b i, ν₂ x⟫ := by
      funext x
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [← integral_inner hvec, hpt,
      integral_sub (h₁.integrable_inner (hφ i).1.continuous (hφ i).2.1 (hφ i).2.2)
        (h₂.integrable_inner (hφ i).1.continuous (hφ i).2.1 (hφ i).2.2),
      ← h₁.integral_eq _ (hφ i), ← h₂.integral_eq _ (hφ i), sub_self, zero_smul]
  filter_upwards [hzero, hc] with x hx hxU
  exact sub_eq_zero.1 (hx hxU)

/-- **Uniqueness of the Riesz pair** on an open set: `μ₁ = μ₂` and `ν₁ = ν₂` `μ₁`-a.e. -/
theorem unique {μ₁ μ₂ : Measure (Rn n)} {ν₁ ν₂ : Rn n → Rn n} (h₁ : IsRieszPair U L μ₁ ν₁)
    (h₂ : IsRieszPair U L μ₂ ν₂) (hU : IsOpen U) : μ₁ = μ₂ ∧ ν₁ =ᵐ[μ₁] ν₂ := by
  have hμ := h₁.measure_eq h₂ hU
  subst hμ
  exact ⟨rfl, h₁.ae_eq_normal h₂ hU⟩

/-- **Restriction.** A Riesz pair on `U` restricts to `(μ⌊V, ν)` on an open `V ⊆ U`. -/
theorem restrict (h : IsRieszPair U L μ ν) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsRieszPair V L (μ.restrict V) ν where
  measure_compl := by
    rw [Measure.restrict_apply hV.measurableSet.compl, compl_inter_self, measure_empty]
  lt_top_of_isCompact K hK hKV :=
    (Measure.restrict_apply_le _ _).trans_lt (h.lt_top_of_isCompact K hK (hKV.trans hVU))
  measurable_normal := h.measurable_normal
  norm_normal := ae_restrict_of_ae h.norm_normal
  integral_eq φ hφ := by
    rw [h.integral_eq φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hφ.2.2 hx')
    simp [this]

/-- The functional of a Riesz pair is determined by the pair, so a pair for `L` is one for any
functional agreeing with `L` on test fields. -/
theorem congr (h : IsRieszPair U L μ ν) {L' : (Rn n → Rn n) → ℝ}
    (hL : ∀ φ, IsSmoothTestField U φ → L φ = L' φ) : IsRieszPair U L' μ ν where
  measure_compl := h.measure_compl
  lt_top_of_isCompact := h.lt_top_of_isCompact
  measurable_normal := h.measurable_normal
  norm_normal := h.norm_normal
  integral_eq φ hφ := (hL φ hφ).symm.trans (h.integral_eq φ hφ)

end IsRieszPair

end RieszPair

/-! ### Pairs for functions -/

section BVPair

variable {U V : Set (Rn n)} {u v : Rn n → ℝ} {μ : Measure (Rn n)} {ν : Rn n → Rn n}

/-- A pair for `u` is a Riesz pair of the functional `φ ↦ ∫_U u div φ`. -/
theorem isBVPair_iff_isRieszPair :
    IsBVPair U u μ ν ↔ IsRieszPair U (fun φ ↦ ∫ x in U, u x * divergence φ x) μ ν :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- A pair for `u` as a Riesz pair. -/
theorem IsBVPair.isRieszPair (h : IsBVPair U u μ ν) :
    IsRieszPair U (fun φ ↦ ∫ x in U, u x * divergence φ x) μ ν :=
  isBVPair_iff_isRieszPair.1 h

/-- **Bridge to Gauss–Green pairs.** For measurable `E`, a pair for `1_E` is exactly a
Gauss–Green pair for `E`. -/
theorem isBVPair_indicator_iff {E : Set (Rn n)} (hE : MeasurableSet E) :
    IsBVPair U (E.indicator 1) μ ν ↔ IsGaussGreenPair U E μ ν := by
  have key : ∀ φ : Rn n → Rn n, IsSmoothTestField U φ →
      ∫ x in U, E.indicator (1 : Rn n → ℝ) x * divergence φ x = ∫ x in E, divergence φ x :=
    fun φ hφ ↦ setIntegral_indicator_mul_divergence hE hφ.2.2
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, fun φ hφ ↦ (key φ hφ).symm.trans (h.5 φ hφ)⟩,
    fun h ↦ ⟨h.1, h.2, h.3, h.4, fun φ hφ ↦ (key φ hφ).trans (h.5 φ hφ)⟩⟩

/-- `u div φ` is integrable for `u ∈ L¹_loc(U)` and `φ ∈ C¹_c(U; ℝⁿ)`. -/
theorem integrable_mul_divergence (hu : LocallyIntegrableOn u U) {φ : Rn n → Rn n}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x ↦ u x * divergence φ x) := by
  have hK : IntegrableOn u (tsupport φ) := hu.integrableOn_compact_subset hφU hφc
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (hK.mul_continuousOn (continuous_divergence hφ).continuousOn hφc) fun x hx ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (tsupport_divergence_subset φ h'), mul_zero]

private theorem divergence_add {φ ψ : Rn n → Rn n} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) : divergence (φ + ψ) = divergence φ + divergence ψ := by
  funext x
  simp only [divergence, Pi.add_apply, fderiv_add (hφ x) (hψ x),
    ContinuousLinearMap.toLinearMap_add, map_add]

private theorem divergence_smul (c : ℝ) {φ : Rn n → Rn n} (hφ : Differentiable ℝ φ) :
    divergence (c • φ) = c • divergence φ := by
  funext x
  simp only [divergence, Pi.smul_apply, fderiv_const_smul (hφ x),
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- Additivity of `φ ↦ ∫_U u div φ` on smooth test fields, for `u ∈ L¹_loc(U)`. -/
theorem setIntegral_mul_divergence_add (hu : LocallyIntegrableOn u U) {φ ψ : Rn n → Rn n}
    (hφ : IsSmoothTestField U φ) (hψ : IsSmoothTestField U ψ) :
    ∫ x in U, u x * divergence (φ + ψ) x =
      (∫ x in U, u x * divergence φ x) + ∫ x in U, u x * divergence ψ x := by
  simp only [divergence_add hφ.differentiable hψ.differentiable, Pi.add_apply, mul_add]
  exact integral_add (integrable_mul_divergence hu (hφ.1.of_le (by simp)) hφ.2.1
    hφ.2.2).integrableOn (integrable_mul_divergence hu (hψ.1.of_le (by simp)) hψ.2.1
    hψ.2.2).integrableOn

/-- Homogeneity of `φ ↦ ∫_U u div φ` on smooth test fields (no integrability needed). -/
theorem setIntegral_mul_divergence_smul (c : ℝ) {φ : Rn n → Rn n}
    (hφ : IsSmoothTestField U φ) :
    ∫ x in U, u x * divergence (c • φ) x = c * ∫ x in U, u x * divergence φ x := by
  simp only [divergence_smul c hφ.differentiable, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul c _

/-- **Order zero.** For `u ∈ L¹_loc(U)` with locally finite variation, `φ ↦ ∫_U u div φ` is an
order-zero functional: on a compact `K ⊆ U` its norm is at most `|Du|(V)` for an open
`V ⊇ K` with finite variation. -/
theorem isVecOrderZero_integral_mul_divergence (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) :
    IsVecOrderZero U (fun φ ↦ ∫ x in U, u x * divergence φ x) where
  map_add _ _ hφ hψ := setIntegral_mul_divergence_add hu hφ hψ
  map_smul c _ hφ := setIntegral_mul_divergence_smul c hφ
  bound K hK hKU := by
    obtain ⟨W, hWo, hKW, hWU, hWfin⟩ := hv K hK hKU
    refine ⟨(totalVariationOn W u).toReal, fun φ hφ hφK M hM ↦ ?_⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    rcases hM0.eq_or_lt with rfl | hMpos
    · have : φ = 0 := funext fun x ↦ norm_le_zero_iff.1 (hM x)
      subst this
      simp [divergence]
    -- the normalized fields `±φ / M` are admissible on `W`
    have hadm : ∀ s : ℝ, |s| = 1 → IsTVTestField W 1 ((s / M) • φ) := by
      intro s hs
      have hφs := hφ.smul (s / M)
      refine ⟨hφs.1.of_le (m := 1) (by simp), hφs.2.1, ?_, fun x ↦ ?_⟩
      · exact (tsupport_smul_subset_right (fun _ ↦ s / M) φ).trans (hφK.trans hKW)
      · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_div, hs, abs_of_pos hMpos,
          Pi.one_apply, div_mul_eq_mul_div, one_mul, div_le_one hMpos]
        exact hM x
    have hint : ∀ s : ℝ, ∫ x, u x * divergence ((s / M) • φ) x =
        (s / M) * ∫ x in U, u x * divergence φ x := by
      intro s
      rw [divergence_smul _ hφ.differentiable, setIntegral_mul_divergence_eq_integral u hφ.2.2,
        ← integral_const_mul]
      congr 1; funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hle : ∀ s : ℝ, |s| = 1 →
        s / M * ∫ x in U, u x * divergence φ x ≤ (totalVariationOn W u).toReal := by
      intro s hs
      have := ofReal_integral_mul_divergence_le_totalVariationOn (hadm s hs) u
      rw [hint s] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hWfin.ne).1 this
    have h1 := hle 1 (by simp)
    have h2 := hle (-1) (by simp)
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left h2 hMpos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hMpos.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h1 hMpos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hMpos.ne'] at this
      linarith

/-- **Existence (Evans–Gariepy, Thm 5.1).** A function `u ∈ L¹_loc(U)` with locally finite
variation on the open set `U` has a pair: `∫_U u div φ = ∫ ⟪φ, ν⟫ dμ`, `Du = -ν μ`. -/
theorem exists_isBVPair (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) : ∃ μ ν, IsBVPair U u μ ν := by
  obtain ⟨μ, ν, h⟩ := exists_isRieszPair hU (isVecOrderZero_integral_mul_divergence hu hv)
  exact ⟨μ, ν, isBVPair_iff_isRieszPair.2 h⟩

namespace IsBVPair

/-- `⟪φ, ν⟫` is `μ`-integrable for continuous `φ` with compact support in `U`. -/
theorem integrable_inner (h : IsBVPair U u μ ν) {φ : Rn n → Rn n} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x ↦ ⟪φ x, ν x⟫) μ :=
  h.isRieszPair.integrable_inner hφ hφc hφU

/-- **Variation formula with smooth fields.** For an open `V ⊆ U`,
`μ V = sup {∫_U u div φ : φ ∈ C^∞_c(V; ℝⁿ), |φ| ≤ 1}`. -/
theorem measure_eq_iSup (h : IsBVPair U u μ ν) (hV : IsOpen V) (hVU : V ⊆ U) :
    μ V = ⨆ (φ : Rn n → Rn n) (_ : IsSmoothTestField V φ) (_ : ∀ x, ‖φ x‖ ≤ 1),
      ENNReal.ofReal (∫ x in U, u x * divergence φ x) :=
  h.isRieszPair.measure_eq_iSup hV hVU

/-- **Uniqueness of the pair** on an open set: `μ₁ = μ₂` and `ν₁ = ν₂` `μ₁`-a.e. No
integrability of `u` is needed. -/
theorem unique {μ₁ μ₂ : Measure (Rn n)} {ν₁ ν₂ : Rn n → Rn n} (h₁ : IsBVPair U u μ₁ ν₁)
    (h₂ : IsBVPair U u μ₂ ν₂) (hU : IsOpen U) : μ₁ = μ₂ ∧ ν₁ =ᵐ[μ₁] ν₂ :=
  h₁.isRieszPair.unique h₂.isRieszPair hU

/-- **Restriction.** A pair on `U` restricts to a pair `(μ⌊V, ν)` on an open `V ⊆ U`. -/
theorem restrict (h : IsBVPair U u μ ν) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsBVPair V u (μ.restrict V) ν :=
  isBVPair_iff_isRieszPair.2 <| (h.isRieszPair.restrict hV hVU).congr fun φ hφ ↦ by
    rw [setIntegral_mul_divergence_eq_integral u (hφ.2.2.trans hVU),
      setIntegral_mul_divergence_eq_integral u hφ.2.2]

/-- **Locality.** The pair depends only on the Lebesgue class of `u` on `U`. -/
theorem congr_ae (h : IsBVPair U u μ ν) (huv : u =ᵐ[volume.restrict U] v) :
    IsBVPair U v μ ν :=
  isBVPair_iff_isRieszPair.2 <| h.isRieszPair.congr fun φ _ ↦
    integral_congr_ae (huv.mono fun x hx ↦ by simp only [hx])

/-- **Scaling.** `(|c| μ, sign(c) ν)` is a pair for `c u`. -/
theorem const_smul (h : IsBVPair U u μ ν) (c : ℝ) :
    IsBVPair U (c • u) (‖c‖₊ • μ) ((SignType.sign c : ℝ) • ν) where
  measure_compl := by simp [h.measure_compl]
  lt_top_of_isCompact K hK hKU := by
    rw [Measure.coe_nnreal_smul_apply]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (h.lt_top_of_isCompact K hK hKU)
  measurable_normal := h.measurable_normal.const_smul _
  norm_normal := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · filter_upwards [Measure.ae_smul_measure h.norm_normal ‖c‖₊] with x hx
      rw [Pi.smul_apply, norm_smul, hx, mul_one, Real.norm_eq_abs]
      rcases hc.lt_or_gt with hc | hc <;> simp [sign_neg, sign_pos, hc]
  integral_div φ hφ := by
    simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_right]
    rw [integral_smul_nnreal_measure, integral_const_mul, ← h.integral_div φ hφ]
    simp_rw [mul_assoc]
    rw [integral_const_mul, NNReal.smul_def, smul_eq_mul, coe_nnNorm, Real.norm_eq_abs,
      ← mul_assoc, mul_comm |c|, sign_mul_abs]

end IsBVPair

/-- **Constants.** A constant function has the zero measure (with any measurable `ν`). -/
theorem isBVPair_const (U : Set (Rn n)) (c : ℝ) {ν : Rn n → Rn n} (hν : Measurable ν) :
    IsBVPair U (fun _ ↦ c) 0 ν where
  measure_compl := rfl
  lt_top_of_isCompact _ _ _ := by simp
  measurable_normal := hν
  norm_normal := by simp
  integral_div φ hφ := by
    rw [setIntegral_mul_divergence_eq_integral _ hφ.2.2, integral_const_mul,
      integral_divergence_eq_zero (hφ.1.of_le (by simp)) hφ.2.1]
    simp

end BVPair

end GMTFoundations
