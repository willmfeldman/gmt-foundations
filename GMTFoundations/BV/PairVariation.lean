/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.Pair
public import GMTFoundations.BV.OuterRegular
import GMTFoundations.BV.Coarea
import GMTFoundations.BV.GoodLevels
import GMTFoundations.BV.TotalVariation
import GMTFoundations.Perimeter.GaussGreenPair.Basic
import GMTFoundations.Perimeter.Mollify
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The derivative measure `|Du|` and the total variation

For `u` locally integrable on an open `U ⊆ ℝⁿ`, a pair `IsBVPair U u μ ν` computes the total
variation: `μ V = |Du|(V) = totalVariationOn V u` on open `V ⊆ U`, and, by the outer regularity
of `BV/OuterRegular.lean`, `μ B = varOuter U u B` on **every** `B ⊆ U` (measurable or not). Hence
the definition of `IsSBV` through `varOuter` is AFP Ch. 4.

## Main results

* `IsBVPair.integral_mul_divergence_of_contDiff`: `∫_U u div ψ = ∫ ⟪ψ, ν⟫ dμ` for
  `ψ ∈ C¹_c(U; ℝⁿ)`.
* `IsBVPair.measure_eq_totalVariationOn`: `μ V = totalVariationOn V u` for open `V ⊆ U`.
* `IsBVPair.hasLocallyFiniteVariation`: the converse of `exists_isBVPair`.
* `isBVPair_bvMeasure`, `IsBVPair.bvMeasure_eq`, `IsBVPair.ae_eq_bvNormal`,
  `bvMeasure_apply_of_isOpen`, `bvMeasure_congr_ae`, `bvMeasure_const`, `bvMeasure_const_smul`,
  `bvMeasure_neg`, `bvMeasure_restrict`: the API of `bvMeasure`.
* `IsBVPair.varOuter_eq`, `varOuter_eq_bvMeasure`: `varOuter U u B = |Du|(B)` for every `B ⊆ U`.
* `isSBV_iff_bvMeasure_null`: `IsSBV U v ↔ MemBV U v ∧ |Dv|` vanishes on Lebesgue-null subsets
  of `U \ S_v`.

## Implementation notes

`IsBVPair.integral_mul_divergence_of_contDiff` is the proof of
`IsGaussGreenPair.integral_divergence_of_contDiff` (`Perimeter/GaussGreenPair/WeightedTV.lean`)
with `1_E` replaced by `u ∈ L¹_loc(U)`; the mollification lemma is copied from there.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, Thm 5.1.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Prop 3.6, Def 4.1.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal RealInnerProductSpace

public section

namespace GMTFoundations

variable {n : ℕ}

/-! ### The formula for `C¹` test fields -/

section ContDiff

/-- Mollification of a `C¹` compactly supported field: smooth, supported in the `η`-neighbourhood
of the support, and `ε`-close in `C¹` (uniformly). (Copied from
`Perimeter/GaussGreenPair/WeightedTV.lean`, where it is private.) -/
private theorem exists_smooth_approx_of_contDiff_one {ψ : Rn n → Rn n} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ φ : Rn n → Rn n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      support φ ⊆ Metric.thickening η (support ψ) ∧ (∀ x, ‖φ x - ψ x‖ ≤ ε) ∧
      ∀ x, ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε := by
  have : ContinuousSMul ℝ (Rn n) := IsBoundedSMul.continuousSMul
  have : ContinuousSMul ℝ (Rn n →L[ℝ] Rn n) := IsBoundedSMul.continuousSMul
  have hψcont : Continuous ψ := hψ.continuous
  have hDcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hDc : HasCompactSupport (fderiv ℝ ψ) := hψc.fderiv ℝ
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.uniformContinuous_iff.1
    (hψc.uniformContinuous_of_continuous hψcont) ε hε
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.uniformContinuous_iff.1
    (hDc.uniformContinuous_of_continuous hDcont) ε hε
  set r := min (min r₁ r₂) η with hr_def
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) hη
  let ρ : ContDiffBump (0 : Rn n) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨convolution (ρ.normed volume) ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume, ?_, ?_, ?_, ?_⟩
  · exact ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
      hψcont.locallyIntegrable
  · refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [ρ.support_normed_eq] at ha
    refine Metric.mem_thickening_iff.2 ⟨b, hb, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_right]
    have := mem_ball_zero_iff.1 ha
    exact this.trans_le ((min_le_right _ _).trans_eq' rfl)
  · intro x
    rw [← dist_eq_norm]
    refine ρ.dist_normed_convolution_le hψcont.aestronglyMeasurable fun y hy ↦ (h₁ ?_).le
    exact (mem_ball.1 hy).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · intro x
    have hderiv := (hψc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ.integrable_normed (μ := volume)).locallyIntegrable hψ x).fderiv
    have hconv : convolution (ρ.normed volume) (fderiv ℝ ψ)
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (Rn n)) volume x =
        convolution (ρ.normed volume) (fderiv ℝ ψ) (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
      rw [convolution_def, convolution_def]
      congr 1
    have : CompleteSpace (Rn n →L[ℝ] Rn n) := FiniteDimensional.completeSpace ℝ _
    rw [hderiv, hconv, ← dist_eq_norm]
    refine ρ.dist_normed_convolution_le hDcont.aestronglyMeasurable fun y hy ↦ (h₂ ?_).le
    exact (mem_ball.1 hy).trans_le ((min_le_left _ _).trans (min_le_right _ _))

/-- The trace as a continuous linear functional. -/
private noncomputable def traceCLM : (Rn n →L[ℝ] Rn n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ (Rn n)).comp (ContinuousLinearMap.coeLM ℝ))

private theorem divergence_eq_traceCLM (φ : Rn n → Rn n) (x : Rn n) :
    divergence φ x = traceCLM (fderiv ℝ φ x) := rfl

variable {U : Set (Rn n)} {u : Rn n → ℝ} {μ : Measure (Rn n)} {ν : Rn n → Rn n}

/-- **The formula for `C¹` fields.** A pair for `u ∈ L¹_loc(U)` satisfies
`∫_U u div ψ = ∫ ⟪ψ, ν⟫ dμ` also for `ψ ∈ C¹_c(U; ℝⁿ)` (mollification). -/
theorem IsBVPair.integral_mul_divergence_of_contDiff (h : IsBVPair U u μ ν) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) {ψ : Rn n → Rn n} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x in U, u x * divergence ψ x = ∫ x, ⟪ψ x, ν x⟫ ∂μ := by
  obtain ⟨δ, hδ, hδU⟩ := hψc.exists_cthickening_subset_open hU hψU
  set K' := Metric.cthickening δ (tsupport ψ) with hK'
  have hK'c : IsCompact K' := hψc.cthickening
  have hK'm : MeasurableSet K' := Metric.isClosed_cthickening.measurableSet
  have hψK'ts : tsupport ψ ⊆ K' := Metric.self_subset_cthickening _
  have hψK' : ∀ x ∉ K', ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hψK'ts h')
  have huK' : IntegrableOn u K' := hu.integrableOn_compact_subset hδU hK'c
  have hμK' : μ K' < ⊤ := h.lt_top_of_isCompact K' hK'c hδU
  obtain ⟨A, hA_def⟩ : ∃ A, A = ∫ x in K', ‖u x‖ := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B, B = μ.real K' := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T, T = ‖(traceCLM : (Rn n →L[ℝ] Rn n) →L[ℝ] ℝ)‖ := ⟨_, rfl⟩
  have hA : 0 ≤ A := hA_def ▸ integral_nonneg fun _ ↦ norm_nonneg _
  have hB : 0 ≤ B := hB_def ▸ measureReal_nonneg
  have hT : 0 ≤ T := hT_def ▸ ContinuousLinearMap.opNorm_nonneg _
  refine eq_of_forall_dist_le fun ε' hε' ↦ ?_
  set ε := ε' / (T * A + B + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨φ, hφs, hφsupp, hφ0, hφ1⟩ := exists_smooth_approx_of_contDiff_one hψ hψc hδ hε
  have hφK' : support φ ⊆ K' :=
    hφsupp.trans ((Metric.thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_of_subset _ (subset_tsupport ψ)))
  have hφK'' : ∀ x ∉ K', φ x = 0 := fun x hx ↦ by by_contra hne; exact hx (hφK' hne)
  have hφK'ts : tsupport φ ⊆ K' := closure_minimal hφK' Metric.isClosed_cthickening
  have hφtest : IsSmoothTestField U φ :=
    ⟨hφs, HasCompactSupport.of_support_subset_isCompact hK'c hφK', hφK'ts.trans hδU⟩
  have hGG := h.integral_div φ hφtest
  -- the divergence estimate, weighted by `|u|`
  have e1 : |(∫ x in U, u x * divergence ψ x) - ∫ x in U, u x * divergence φ x| ≤
      (T * ε) * A := by
    have hφ1' : ContDiff ℝ 1 φ := hφs.of_le (by simp)
    rw [setIntegral_mul_divergence_eq_integral u hψU,
      setIntegral_mul_divergence_eq_integral u hφtest.2.2,
      ← setIntegral_mul_divergence_eq_integral u hψK'ts,
      ← setIntegral_mul_divergence_eq_integral u hφK'ts,
      ← integral_sub (huK'.mul_continuousOn (continuous_divergence hψ).continuousOn hK'c)
        (huK'.mul_continuousOn (continuous_divergence hφ1').continuousOn hK'c),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (huK'.norm.const_mul (T * ε))
      (ae_of_all _ fun x ↦ ?_)).trans ?_
    · rw [← mul_sub, norm_mul, mul_comm]
      gcongr
      rw [divergence_eq_traceCLM, divergence_eq_traceCLM, ← ContinuousLinearMap.map_sub, hT_def]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _))
      rw [norm_sub_rev]; exact hφ1 x
    · rw [integral_const_mul, hA_def]
  have e2 : |∫ x, ⟪φ x, ν x⟫ ∂μ - ∫ x, ⟪ψ x, ν x⟫ ∂μ| ≤ ε * B := by
    have hr : ∀ f : Rn n → Rn n, (∀ x ∉ K', f x = 0) →
        ∫ x, ⟪f x, ν x⟫ ∂μ = ∫ x, ⟪f x, K'.indicator ν x⟫ ∂μ := by
      intro f hf
      congr 1; funext x
      by_cases hx : x ∈ K'
      · rw [indicator_of_mem hx]
      · simp [hf x hx]
    rw [hr φ hφK'', hr ψ hψK', ← integral_sub, ← Real.norm_eq_abs]
    rotate_left
    · exact (h.integrable_inner hφs.continuous hφtest.2.1 hφtest.2.2).congr
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ K' <;> simp [hx, hφK'' x])
    · exact (h.integrable_inner hψ.continuous hψc hψU).congr
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ K' <;> simp [hx, hψK' x])
    have hind : Integrable (K'.indicator fun _ ↦ ε) μ :=
      (integrable_indicator_iff hK'm).2 (integrableOn_const hμK'.ne)
    refine (norm_integral_le_of_norm_le hind ?_).trans ?_
    · filter_upwards [h.norm_normal] with x hx
      by_cases hxK : x ∈ K'
      · rw [indicator_of_mem hxK, indicator_of_mem hxK, ← inner_sub_left, Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hx, mul_one]; exact hφ0 x
      · simp [indicator_of_notMem hxK]
    · rw [integral_indicator_const _ hK'm, smul_eq_mul, mul_comm, hB_def]
  have hsum : (T * ε) * A + ε * B ≤ ε' := by
    have : (T * ε) * A + ε * B = ε * (T * A + B) := by ring
    rw [this]
    calc ε * (T * A + B) ≤ ε * (T * A + B + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = ε' := div_mul_cancel₀ _ (by positivity)
  rw [Real.dist_eq]
  calc |(∫ x in U, u x * divergence ψ x) - ∫ x, ⟪ψ x, ν x⟫ ∂μ|
      = |((∫ x in U, u x * divergence ψ x) - ∫ x in U, u x * divergence φ x) +
          (∫ x, ⟪φ x, ν x⟫ ∂μ - ∫ x, ⟪ψ x, ν x⟫ ∂μ)| := by rw [← hGG]; congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (T * ε) * A + ε * B := add_le_add e1 e2
    _ ≤ ε' := hsum

end ContDiff

/-! ### The total variation on open sets -/

section Variation

variable {U V B : Set (Rn n)} {u v : Rn n → ℝ} {μ : Measure (Rn n)} {ν : Rn n → Rn n}

/-- **`|Du|` on open sets.** For a pair of `u ∈ L¹_loc(U)` on the open `U` and an open `V ⊆ U`,
`μ V = totalVariationOn V u`. -/
theorem IsBVPair.measure_eq_totalVariationOn (h : IsBVPair U u μ ν) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hV : IsOpen V) (hVU : V ⊆ U) :
    μ V = totalVariationOn V u := by
  apply le_antisymm
  · rw [h.measure_eq_iSup hV hVU]
    refine iSup₂_le fun φ hφ ↦ iSup_le fun hφ1 ↦ ?_
    rw [setIntegral_mul_divergence_eq_integral u (hφ.2.2.trans hVU)]
    exact ofReal_integral_mul_divergence_le_totalVariationOn
      ⟨hφ.1.of_le (by simp), hφ.2.1, hφ.2.2, fun x ↦ by simpa using hφ1 x⟩ u
  · refine iSup₂_le fun ψ hψ ↦ ?_
    obtain ⟨hψ1, hψc, hψV, hψn⟩ := hψ
    rw [setIntegral_mul_divergence_eq_integral u hψV,
      ← setIntegral_mul_divergence_eq_integral u (hψV.trans hVU),
      h.integral_mul_divergence_of_contDiff hU hu hψ1 hψc (hψV.trans hVU)]
    exact h.isRieszPair.ofReal_integral_inner_le hV.measurableSet
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hψV h'))
      (fun x ↦ by simpa using hψn x)

/-- A pair forces locally finite variation (the converse of `exists_isBVPair`). -/
theorem IsBVPair.hasLocallyFiniteVariation (h : IsBVPair U u μ ν) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) : HasLocallyFiniteVariation U u := by
  intro K hK hKU
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  refine ⟨W, hWo, hKW, subset_closure.trans hWU, ?_⟩
  rw [← h.measure_eq_totalVariationOn hU hu hWo (subset_closure.trans hWU)]
  exact (measure_mono subset_closure).trans_lt (h.lt_top_of_isCompact _ hWc hWU)

/-- For `u ∈ L¹_loc(U)` on an open `U`, a pair exists iff the variation is locally finite. -/
theorem exists_isBVPair_iff (hU : IsOpen U) (hu : LocallyIntegrableOn u U) :
    (∃ μ ν, IsBVPair U u μ ν) ↔ HasLocallyFiniteVariation U u :=
  ⟨fun ⟨_, _, h⟩ ↦ h.hasLocallyFiniteVariation hU hu, exists_isBVPair hU hu⟩

/-- A function of bounded variation on an open set has locally finite variation. -/
theorem MemBV.hasLocallyFiniteVariation (hv : MemBV U v) (hU : IsOpen U) :
    HasLocallyFiniteVariation U v :=
  fun _ _ hKU ↦ ⟨U, hU, hKU, subset_rfl, hv.2⟩

/-- **Outer variation.** For a pair of `u ∈ L¹_loc(U)` on the open `U`,
`varOuter U u B = μ B` for every `B ⊆ U`, measurable or not. -/
theorem IsBVPair.varOuter_eq (h : IsBVPair U u μ ν) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hB : B ⊆ U) : varOuter U u B = μ B := by
  rw [measure_eq_iInf_isOpen_subset hU h.lt_top_of_isCompact hB, varOuter]
  exact iInf_congr fun V ↦ iInf_congr fun hV ↦
    (h.measure_eq_totalVariationOn hU hu hV.1 hV.2.2).symm

end Variation

/-! ### The derivative measure `bvMeasure` -/

section BVMeasure

variable {U V B : Set (Rn n)} {u v : Rn n → ℝ} {μ : Measure (Rn n)} {ν : Rn n → Rn n}

/-- When some pair exists, the chosen one is a pair. -/
theorem isBVPair_bvMeasure_of_exists (h : ∃ μ ν, IsBVPair U u μ ν) :
    IsBVPair U u (bvMeasure U u) (bvNormal U u) := by
  rw [bvMeasure, bvNormal, dite_eq_left h, dite_eq_left h]
  exact h.choose_spec.choose_spec

/-- **Existence of `|Du|`.** For `u ∈ L¹_loc(U)` with locally finite variation on the open `U`,
`(bvMeasure U u, bvNormal U u)` is a pair: `∫_U u div φ = ∫ ⟪φ, ν⟫ d|Du|`, `Du = -ν |Du|`. -/
theorem isBVPair_bvMeasure (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) : IsBVPair U u (bvMeasure U u) (bvNormal U u) :=
  isBVPair_bvMeasure_of_exists (exists_isBVPair hU hu hv)

/-- With no pair, `bvMeasure` is `0`. -/
theorem bvMeasure_of_not_exists (h : ¬ ∃ μ ν, IsBVPair U u μ ν) : bvMeasure U u = 0 := by
  rw [bvMeasure, dite_eq_right h]

/-- The measure of any pair on an open set is `bvMeasure`. -/
theorem IsBVPair.bvMeasure_eq (h : IsBVPair U u μ ν) (hU : IsOpen U) : bvMeasure U u = μ :=
  ((isBVPair_bvMeasure_of_exists ⟨μ, ν, h⟩).unique h hU).1

/-- The normal of any pair on an open set is `bvNormal`, `μ`-a.e. -/
theorem IsBVPair.ae_eq_bvNormal (h : IsBVPair U u μ ν) (hU : IsOpen U) :
    ν =ᵐ[μ] bvNormal U u := by
  have h' := isBVPair_bvMeasure_of_exists ⟨μ, ν, h⟩
  rw [h.bvMeasure_eq hU] at h'
  exact (h.unique h' hU).2

/-- `bvMeasure U u` is concentrated on `U`. -/
theorem bvMeasure_compl : bvMeasure U u Uᶜ = 0 := by
  by_cases h : ∃ μ ν, IsBVPair U u μ ν
  · exact (isBVPair_bvMeasure_of_exists h).measure_compl
  · rw [bvMeasure_of_not_exists h]; rfl

/-- `bvMeasure U u` is finite on compact subsets of `U`. -/
theorem bvMeasure_lt_top_of_isCompact {K : Set (Rn n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    bvMeasure U u K < ∞ := by
  by_cases h : ∃ μ ν, IsBVPair U u μ ν
  · exact (isBVPair_bvMeasure_of_exists h).lt_top_of_isCompact K hK hKU
  · rw [bvMeasure_of_not_exists h]; simp

/-- **`|Du|(V) = totalVariationOn V u`** for open `V ⊆ U`. -/
theorem bvMeasure_apply_of_isOpen (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) (hV : IsOpen V) (hVU : V ⊆ U) :
    bvMeasure U u V = totalVariationOn V u :=
  (isBVPair_bvMeasure hU hu hv).measure_eq_totalVariationOn hU hu hV hVU

/-- **`varOuter U u B = |Du|(B)`** for every `B ⊆ U`. -/
theorem varOuter_eq_bvMeasure (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) (hB : B ⊆ U) : varOuter U u B = bvMeasure U u B :=
  (isBVPair_bvMeasure hU hu hv).varOuter_eq hU hu hB

/-- **SBV through `|Dv|` (AFP Ch. 4).** `v ∈ SBV(U)` iff `v ∈ BV(U)` and `|Dv|` vanishes on every
Lebesgue-null subset of `U \ S_v`. -/
theorem isSBV_iff_bvMeasure_null (hU : IsOpen U) {v : Rn n → ℝ} :
    IsSBV U v ↔ MemBV U v ∧ ∀ Z ⊆ U \ jumpSet v, volume Z = 0 → bvMeasure U v Z = 0 := by
  refine and_congr_right fun hv ↦ forall₂_congr fun Z hZ ↦ imp_congr_right fun _ ↦ ?_
  rw [varOuter_eq_bvMeasure hU hv.1.locallyIntegrableOn (hv.hasLocallyFiniteVariation hU)
    (hZ.trans sdiff_subset)]

/-- **Locality.** `|Du|` depends only on the Lebesgue class of `u` on `U`. -/
theorem bvMeasure_congr_ae (hU : IsOpen U) (huv : u =ᵐ[volume.restrict U] v) :
    bvMeasure U u = bvMeasure U v := by
  by_cases h : ∃ μ ν, IsBVPair U u μ ν
  · obtain ⟨μ, ν, h⟩ := h
    rw [h.bvMeasure_eq hU, (h.congr_ae huv).bvMeasure_eq hU]
  · have h' : ¬ ∃ μ ν, IsBVPair U v μ ν := fun ⟨μ, ν, h'⟩ ↦ h ⟨μ, ν, h'.congr_ae huv.symm⟩
    rw [bvMeasure_of_not_exists h, bvMeasure_of_not_exists h']

/-- **Constants** have `|Du| = 0`. -/
theorem bvMeasure_const (hU : IsOpen U) (c : ℝ) : bvMeasure U (fun _ ↦ c) = 0 :=
  (isBVPair_const U c (measurable_const (a := (0 : Rn n)))).bvMeasure_eq hU

/-- **Scaling.** `|D(c u)| = |c| |Du|`. -/
theorem bvMeasure_const_smul (hU : IsOpen U) (c : ℝ) :
    bvMeasure U (c • u) = ‖c‖₊ • bvMeasure U u := by
  by_cases h : ∃ μ ν, IsBVPair U u μ ν
  · obtain ⟨μ, ν, h⟩ := h
    rw [(h.const_smul c).bvMeasure_eq hU, h.bvMeasure_eq hU]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, nnNorm_zero, zero_smul]
    exact bvMeasure_const hU 0
  have h' : ¬ ∃ μ ν, IsBVPair U (c • u) μ ν := by
    rintro ⟨μ, ν, h'⟩
    have := h'.const_smul c⁻¹
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    exact h ⟨_, _, this⟩
  rw [bvMeasure_of_not_exists h, bvMeasure_of_not_exists h', smul_zero]

/-- `|D(-u)| = |Du|`. -/
theorem bvMeasure_neg (hU : IsOpen U) : bvMeasure U (-u) = bvMeasure U u := by
  rw [show -u = (-1 : ℝ) • u by simp, bvMeasure_const_smul hU]
  simp

/-- **Restriction.** For an open `V ⊆ U`, `|Du|⌊V` is the derivative measure of `u` on `V`. -/
theorem bvMeasure_restrict (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) (hV : IsOpen V) (hVU : V ⊆ U) :
    bvMeasure V u = (bvMeasure U u).restrict V :=
  ((isBVPair_bvMeasure hU hu hv).restrict hV hVU).bvMeasure_eq hV

end BVMeasure

end GMTFoundations
