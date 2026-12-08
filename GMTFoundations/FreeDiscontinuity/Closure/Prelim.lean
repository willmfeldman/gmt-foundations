/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.LebesgueDecomposition
public import GMTFoundations.Defs.FreeDiscontinuity
public import GMTFoundations.FreeDiscontinuity.Clamp
public import GMTFoundations.FreeDiscontinuity.JumpPart
import GMTFoundations.BV.ApproxDiff
import GMTFoundations.BV.CoareaGeneral
import GMTFoundations.BV.MeasureCompare
import GMTFoundations.FreeDiscontinuity.ApproxGrad
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.ClosureTools
import GMTFoundations.FreeDiscontinuity.DensityCalculus
import GMTFoundations.FreeDiscontinuity.SBVStructure
import GMTFoundations.FreeDiscontinuity.Zigzag
import GMTFoundations.Perimeter.SetOps

/-!
# Preliminaries for Ambrosio's SBV closure theorem

Small facts used in the proof of Ambrosio's closure and compactness theorem (AFP Ch. 4;
`FreeDiscontinuity/Closure/`). None of them is specific to that proof.

## Main results

* `ae_le_rnDeriv_of_withDensity_le`, `ae_restrict_le_rnDeriv_of_withDensity_le`: if
  `ν.withDensity f ≤ ρ` then `f ≤ dρ/dν` `ν`-a.e..
* `apLimsup_le_of_ae_le_on`, `le_apLiminf_of_ae_le_on`, `jumpSize_le_of_ae_abs_sub_le_on`: an a.e.
  bound on an open set bounds the approximate limits and the jump size there.
* `notMem_jumpSet_comp_of_continuous`, `jumpSet_comp_inter_subset`: a continuous image of a
  function is approximately continuous where the function is, with a finite limit. This is
  the version of `jumpSet_comp_subset` for non-monotone `w` (zigzags, `ε sin(·/ε)`).
* `IsSBVLoc.locallyIntegrableOn`, `IsSBVLoc.hasLocallyFiniteVariation`: `SBV_loc(U) ⊆ BV_loc(U)`.
* `IsSBVLoc.aestronglyMeasurable_apGrad`, `IsSBVLoc.memLp_apGrad`: measurability and
  integrability of the approximate gradient of an `SBV_loc` function.
* `ae_norm_apGrad_comp_le`: `|∇(w ∘ u)| ≤ L |∇u|` a.e. for `L`-Lipschitz `w`.
* `apGrad_comp_ae_eq`: the a.e. chain rule `∇(w ∘ u) = w'(u) ∇u` for differentiable `w` (the
  absolutely continuous part of AFP Ch. 3, proved as AFP do via approximate differentiability,
  AFP Ch. 3).
* `IsSBVLoc.totalVariationOn_le`: the uniform variation bound on `V ⋐ U` for the class of
  `SBVCompactnessStatement` (AFP Ch. 4, first step).
* `monotone_jumpClamp`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thms 3.83, 3.96, 4.7, 4.8.
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace GMTFoundations

@[expose] public noncomputable section

/-! ### Domination of absolutely continuous densities -/

section RnDeriv

variable {α : Type*} [MeasurableSpace α] {ν ρ : Measure α} {f : α → ℝ≥0∞}

/-- **Domination of densities.** If `ν.withDensity f ≤ ρ`, then `f ≤ dρ/dν` `ν`-a.e. -/
theorem ae_le_rnDeriv_of_withDensity_le [SigmaFinite ν] [SigmaFinite ρ] (hf : Measurable f)
    (h : ν.withDensity f ≤ ρ) : f ≤ᵐ[ν] ρ.rnDeriv ν := by
  obtain ⟨T, hT, hρT, hνT⟩ := Measure.mutuallySingular_singularPart ρ ν
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf fun s hs _ ↦ ?_
  have hdec : ρ (s ∩ T) = ∫⁻ x in s ∩ T, ρ.rnDeriv ν x ∂ν := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add ρ ν]
    rw [add_apply, measure_mono_null inter_subset_right hρT, zero_add,
      withDensity_apply _ (hs.inter hT)]
  calc ∫⁻ x in s, f x ∂ν = ν.withDensity f s := (withDensity_apply _ hs).symm
    _ ≤ ν.withDensity f (s ∩ T ∪ Tᶜ) := measure_mono fun x hx ↦ by
        by_cases hxT : x ∈ T
        · exact Or.inl ⟨hx, hxT⟩
        · exact Or.inr hxT
    _ ≤ ν.withDensity f (s ∩ T) + ν.withDensity f Tᶜ := measure_union_le _ _
    _ = ν.withDensity f (s ∩ T) := by
        rw [withDensity_absolutelyContinuous ν f hνT, add_zero]
    _ ≤ ρ (s ∩ T) := h _
    _ = ∫⁻ x in s ∩ T, ρ.rnDeriv ν x ∂ν := hdec
    _ ≤ ∫⁻ x in s, ρ.rnDeriv ν x ∂ν := lintegral_mono_set inter_subset_left

/-- **Domination of densities, restricted form.** If `(ν⌊s).withDensity f ≤ ρ` for a measurable
`s`, then `f ≤ dρ/dν` `ν`-a.e. on `s`. -/
theorem ae_restrict_le_rnDeriv_of_withDensity_le [SigmaFinite ν] [SigmaFinite ρ] {s : Set α}
    (hs : MeasurableSet s) (hf : Measurable f) (h : (ν.restrict s).withDensity f ≤ ρ) :
    ∀ᵐ x ∂ν.restrict s, f x ≤ ρ.rnDeriv ν x := by
  rw [← withDensity_indicator hs] at h
  filter_upwards [ae_restrict_of_ae (ae_le_rnDeriv_of_withDensity_le (hf.indicator hs) h),
    ae_restrict_mem hs] with x hx hxs
  rwa [indicator_of_mem hxs] at hx

end RnDeriv

variable {n : ℕ} {U V : Set (Rn n)} {u v : Rn n → ℝ} {x : Rn n}

/-! ### Approximate limits under an a.e. bound on an open set -/

section Bounds

private theorem volume_setOf_mem_and_not_eq_zero {P : Rn n → Prop}
    (h : ∀ᵐ y, y ∈ V → P y) : volume {y | y ∈ V ∧ ¬ P y} = 0 := by
  rw [ae_iff] at h
  refine measure_mono_null (fun y hy ↦ ?_) h
  simpa only [mem_ofPred_eq, not_imp] using hy

/-- An a.e. upper bound on an open set `V` bounds `u^∨` at every point of `V`. -/
theorem apLimsup_le_of_ae_le_on (hV : IsOpen V) (hx : x ∈ V) {M : ℝ}
    (h : ∀ᵐ y, y ∈ V → u y ≤ M) : apLimsup u x ≤ M := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
  exact apLimsup_le_of_hasDensity ((hasDensity_zero_of_measure_eq_zero
    (volume_setOf_mem_and_not_eq_zero h)).zero_of_inter_ball_subset hr
      fun y hy ↦ ⟨hrV hy.2, not_le.2 hy.1⟩)

/-- An a.e. lower bound on an open set `V` bounds `u^∧` at every point of `V`. -/
theorem le_apLiminf_of_ae_le_on (hV : IsOpen V) (hx : x ∈ V) {M : ℝ}
    (h : ∀ᵐ y, y ∈ V → M ≤ u y) : (M : EReal) ≤ apLiminf u x := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
  exact le_apLiminf_of_hasDensity ((hasDensity_zero_of_measure_eq_zero
    (volume_setOf_mem_and_not_eq_zero h)).zero_of_inter_ball_subset hr
      fun y hy ↦ ⟨hrV hy.2, not_le.2 hy.1⟩)

/-- If `|u - c| ≤ K` a.e. on an open set `V`, the jump size `u^∨ - u^∧` is at most `2K` at every
point of `V`. -/
theorem jumpSize_le_of_ae_abs_sub_le_on (hV : IsOpen V) (hx : x ∈ V) {c K : ℝ}
    (h : ∀ᵐ y, y ∈ V → |u y - c| ≤ K) : jumpSize u x ≤ ENNReal.ofReal (2 * K) := by
  have h1 : apLimsup u x ≤ ((c + K : ℝ) : EReal) := apLimsup_le_of_ae_le_on hV hx
    (h.mono fun y hy hyV ↦ by linarith [(abs_le.1 (hy hyV)).2])
  have h2 : ((c - K : ℝ) : EReal) ≤ apLiminf u x := le_apLiminf_of_ae_le_on hV hx
    (h.mono fun y hy hyV ↦ by linarith [(abs_le.1 (hy hyV)).1])
  have h3 : apLimsup u x - apLiminf u x ≤ ((2 * K : ℝ) : EReal) := by
    refine (EReal.sub_le_sub h1 h2).trans_eq ?_
    rw [← EReal.coe_sub]
    congr 1
    ring
  refine (EReal.toENNReal_le_toENNReal h3).trans_eq ?_
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

end Bounds

/-! ### Continuous images at points of approximate continuity -/

section ContinuousComp

/-- A continuous image `w ∘ u` is approximately continuous at every point where `u` is
approximately continuous with a finite limit. (`jumpSet_comp_subset` needs `w` monotone.) -/
theorem notMem_jumpSet_comp_of_continuous {w : ℝ → ℝ} (hw : Continuous w) {c : ℝ}
    (hx : x ∉ jumpSet u) (hc : apLimsup u x = c) : x ∉ jumpSet (w ∘ u) := by
  have key : ∀ δ > 0, HasDensity {y | δ ≤ |w (u y) - w c|} x 0 := by
    intro δ hδ
    obtain ⟨η, hη, hηw⟩ := Metric.continuous_iff.1 hw c δ hδ
    refine (hasDensity_compl_setOf_mem_Ioo_of_notMem_jumpSet hx hc
      (p := c - η) (q := c + η) ⟨by linarith, by linarith⟩).zero_of_subset fun y hy hy' ↦ ?_
    have hd : dist (u y) c < η := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    have := hηw (u y) hd
    rw [Real.dist_eq] at this
    exact (not_le.2 this) hy
  have hsup : apLimsup (w ∘ u) x ≤ w c := by
    refine EReal.le_of_forall_lt_coe_imp_le fun r hr ↦ ?_
    have hr' : w c < r := EReal.coe_lt_coe_iff.1 hr
    refine apLimsup_le_of_hasDensity ((key (r - w c) (by linarith)).zero_of_subset fun y hy ↦ ?_)
    have hy' : r < w (u y) := hy
    change r - w c ≤ |w (u y) - w c|
    rw [abs_of_pos (by linarith)]
    linarith
  have hinf : (w c : EReal) ≤ apLiminf (w ∘ u) x := by
    refine EReal.le_of_forall_coe_lt_imp_le fun r hr ↦ ?_
    have hr' : r < w c := EReal.coe_lt_coe_iff.1 hr
    refine le_apLiminf_of_hasDensity ((key (w c - r) (by linarith)).zero_of_subset fun y hy ↦ ?_)
    have hy' : w (u y) < r := hy
    change w c - r ≤ |w (u y) - w c|
    rw [abs_of_neg (by linarith)]
    linarith
  exact notMem_jumpSet_iff.2 (le_antisymm apLiminf_le_apLimsup (hsup.trans hinf))

/-- If `|u| ≤ M` a.e. on an open `V`, then `S_{w ∘ u} ∩ V ⊆ S_u` for every continuous `w`. -/
theorem jumpSet_comp_inter_subset {w : ℝ → ℝ} (hw : Continuous w) (hV : IsOpen V) {M : ℝ}
    (hM : ∀ᵐ y, y ∈ V → |u y| ≤ M) : jumpSet (w ∘ u) ∩ V ⊆ jumpSet u := by
  rintro x ⟨hxw, hxV⟩
  by_contra hx
  have h1 : apLimsup u x ≤ (M : EReal) :=
    apLimsup_le_of_ae_le_on hV hxV (hM.mono fun y hy hyV ↦ (abs_le.1 (hy hyV)).2)
  have h2 : ((-M : ℝ) : EReal) ≤ apLimsup u x :=
    (le_apLiminf_of_ae_le_on hV hxV (hM.mono fun y hy hyV ↦ (abs_le.1 (hy hyV)).1)).trans
      apLiminf_le_apLimsup
  have hc : apLimsup u x = ((apLimsup u x).toReal : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) h1)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2)).symm
  exact notMem_jumpSet_comp_of_continuous hw hx hc hxw

end ContinuousComp

/-! ### Approximate gradients of `BV_loc` and `SBV_loc` functions -/

section ApGrad

/-- An `SBV_loc(U)` function is locally integrable on the open set `U`. -/
theorem IsSBVLoc.locallyIntegrableOn (hU : IsOpen U) (hv : IsSBVLoc U v) :
    LocallyIntegrableOn v U := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK ↦ ?_
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  exact (hv V hV ⟨hVc, hVU⟩).1.1.mono_set hKV

/-- An `SBV_loc(U)` function has locally finite variation on the open set `U`. -/
theorem IsSBVLoc.hasLocallyFiniteVariation (hU : IsOpen U) (hv : IsSBVLoc U v) :
    HasLocallyFiniteVariation U v := fun K hK hKU ↦ by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  exact ⟨V, hV, hKV, subset_closure.trans hVU, (hv V hV ⟨hVc, hVU⟩).1.2⟩

/-- The approximate gradient of an `SBV_loc(U)` function is a.e.-strongly measurable on `U`
(it agrees with `bvGrad` on each `V ⋐ U`). -/
theorem IsSBVLoc.aestronglyMeasurable_apGrad (hU : IsOpen U) (hv : IsSBVLoc U v) :
    AEStronglyMeasurable (apGrad v) (volume.restrict U) := by
  obtain ⟨W, hWo, hWc, hWU, -, hW⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  rw [← hW, aestronglyMeasurable_iUnion_iff]
  intro j
  have hs := hv (W j) (hWo j) ⟨hWc j, hWU j⟩
  exact measurable_bvGrad.aestronglyMeasurable.congr (apGrad_ae_eq_bvGrad (hWo j)
    hs.1.1.locallyIntegrableOn (hs.1.hasLocallyFiniteVariation (hWo j))).symm

/-- The approximate gradient of an `SBV_loc(U)` function with `∫_U |∇v|ᵖ ≤ C` is in `Lᵖ(U)`. -/
theorem IsSBVLoc.memLp_apGrad (hU : IsOpen U) (hv : IsSBVLoc U v) {p C : ℝ} (hp : 0 < p)
    (hgrad : ∫⁻ x in U, ‖apGrad v x‖ₑ ^ p ≤ ENNReal.ofReal C) :
    MemLp (apGrad v) (ENNReal.ofReal p) (volume.restrict U) :=
  memLp_of_lintegral_rpow_lt_top hp (hv.aestronglyMeasurable_apGrad hU)
    (hgrad.trans_lt ENNReal.ofReal_lt_top)

/-- **Lipschitz post-composition does not increase the approximate gradient**:
`|∇(w ∘ u)| ≤ L |∇u|` a.e. on `U` for `L`-Lipschitz `w` and `u ∈ BV_loc(U)`. Both sides are the
densities of the absolutely continuous parts of `|D(w ∘ u)| ≤ L |Du|` (`bvMeasure_comp_le`). -/
theorem ae_norm_apGrad_comp_le (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) {w : ℝ → ℝ} {L : ℝ≥0} (hw : LipschitzWith L w) :
    ∀ᵐ x ∂(volume.restrict U), ‖apGrad (w ∘ u) x‖ ≤ L * ‖apGrad u x‖ := by
  have hwu := LocallyIntegrableOn.comp_lipschitz' hu hw
  have hwv := hv.comp_lipschitz hu hw
  have := sigmaFinite_bvMeasure (u := u) hU
  have hle : (volume.restrict U).withDensity (fun x ↦ ‖bvGrad U (w ∘ u) x‖ₑ) ≤
      L • bvMeasure U u :=
    (withDensity_enorm_bvGrad_le hU).trans (bvMeasure_comp_le hU hu hv hw)
  filter_upwards [ae_restrict_le_rnDeriv_of_withDensity_le hU.measurableSet
      measurable_bvGrad.eNorm hle,
    ae_restrict_of_ae (Measure.rnDeriv_smul_left' (bvMeasure U u) volume L),
    ae_restrict_of_ae (ae_enorm_bvGrad_eq_rnDeriv (u := u) hU),
    apGrad_ae_eq_bvGrad hU hu hv, apGrad_ae_eq_bvGrad hU hwu hwv] with x h1 h2 h3 h4 h5
  rw [h4, h5]
  rw [h2, Pi.smul_apply, ← h3, ENNReal.smul_def, smul_eq_mul, ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul L.coe_nonneg] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- **A.e. chain rule for the approximate gradient** (the absolutely continuous part of AFP
Thm 3.96): for `u ∈ BV_loc(U)` and differentiable `w`, `∇(w ∘ u) = w'(u) ∇u` a.e. on `U`. At
a.e. `x ∈ U`, `u` is approximately differentiable with `u^∨(x) = u(x)` (AFP Ch. 3), and the
chain rule holds for approximate gradients (`HasApproxGrad.comp_deriv`). -/
theorem apGrad_comp_ae_eq (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) {w : ℝ → ℝ} (hw : Differentiable ℝ w) :
    (fun x ↦ apGrad (w ∘ u) x) =ᵐ[volume.restrict U] fun x ↦ deriv w (u x) • apGrad u x := by
  filter_upwards [ae_restrict_of_ae (ae_hasApproxGrad_bvGrad hU hu hv),
    ae_restrict_of_ae (ae_apLimsup_eq_and_apLiminf_eq hU.measurableSet
      hu.aestronglyMeasurable.aemeasurable),
    ae_restrict_mem hU.measurableSet] with x h1 h2 h3
  have hg := h1 h3
  have hc := hg.comp_deriv hw
  rw [(h2 h3).1, EReal.toReal_coe] at hc
  rw [hg.apGrad_eq]
  exact hc.apGrad_eq

end ApGrad

/-! ### The variation bound for the class of `SBVCompactnessStatement` -/

/-- `a ≤ 1 + aᵖ` for `p ≥ 1`. -/
private theorem le_one_add_rpow {a : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) : a ≤ 1 + a ^ p := by
  rcases le_total a 1 with h | h
  · exact h.trans le_self_add
  · calc a = a ^ (1 : ℝ) := (ENNReal.rpow_one a).symm
      _ ≤ a ^ p := ENNReal.rpow_le_rpow_of_exponent_le h hp
      _ ≤ 1 + a ^ p := le_add_self

/-- **Uniform variation bound** (AFP Ch. 4, first step): if `v ∈ SBV_loc(U)`, `|v| ≤ M` a.e. on
`U`, `∫_U |∇v|ᵖ ≤ C` (`p ≥ 1`) and `ℋ^{n-1}(S_v ∩ U) ≤ C`, then on every open `V ⋐ U`
`|Dv|(V) ≤ |V| + C + 2MC`. (`|Dv|(V) = ∫_V |∇v| + ∫_{S_v ∩ V} (v^∨ - v^∧) dℋ^{n-1}` with
`|∇v| ≤ 1 + |∇v|ᵖ` and `v^∨ - v^∧ ≤ 2M`.) -/
theorem IsSBVLoc.totalVariationOn_le (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) (hU : IsOpen U)
    (hv : IsSBVLoc U v) (hV : IsOpen V) (hVU : CompactlyContained V U) {M C : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict U), |v x| ≤ M)
    (hgrad : ∫⁻ x in U, ‖apGrad v x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : hausdorffN n (n - 1) (jumpSet v ∩ U) ≤ ENNReal.ofReal C) :
    totalVariationOn V v ≤
      volume V + ENNReal.ofReal C + ENNReal.ofReal (2 * M) * ENNReal.ofReal C := by
  have hs := hv V hV hVU
  have hVU' : V ⊆ U := subset_closure.trans hVU.2
  rw [← bvMeasure_apply_of_isOpen hV hs.1.1.locallyIntegrableOn (hs.1.hasLocallyFiniteVariation hV)
    hV subset_rfl, hs.bvMeasure_apply hn hV hV.measurableSet, inter_self]
  refine add_le_add ?_ ?_
  · calc ∫⁻ x in V, ‖apGrad v x‖ₑ ≤ ∫⁻ x in V, (1 + ‖apGrad v x‖ₑ ^ p) :=
          lintegral_mono fun x ↦ le_one_add_rpow hp
      _ = volume V + ∫⁻ x in V, ‖apGrad v x‖ₑ ^ p := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
      _ ≤ volume V + ENNReal.ofReal C := by
          gcongr
          exact (lintegral_mono_set hVU').trans hgrad
  · have hMV : ∀ᵐ y, y ∈ V → |v y - 0| ≤ M := by
      filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hM] with y hy hyV
      rw [sub_zero]
      exact hy (hVU' hyV)
    calc ∫⁻ x in V ∩ (jumpSet v ∩ V), jumpSize v x ∂hausdorffN n (n - 1)
        ≤ ∫⁻ _ in V ∩ (jumpSet v ∩ V), ENNReal.ofReal (2 * M) ∂hausdorffN n (n - 1) :=
          setLIntegral_mono' (hV.measurableSet.inter ((measurableSet_jumpSet v).inter
            hV.measurableSet)) fun x hx ↦ jumpSize_le_of_ae_abs_sub_le_on hV hx.1 hMV
      _ = ENNReal.ofReal (2 * M) * hausdorffN n (n - 1) (V ∩ (jumpSet v ∩ V)) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal C := by
          gcongr
          exact (measure_mono (inter_subset_right.trans (inter_subset_inter_right _ hVU'))).trans
            hjump

/-- The clamps `jumpClamp q k` are monotone. -/
theorem monotone_jumpClamp (q : ℚ) (k : ℕ) : Monotone (jumpClamp q k) := fun _ _ hab ↦
  max_le_max le_rfl (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) k.cast_nonneg))

end

end GMTFoundations
