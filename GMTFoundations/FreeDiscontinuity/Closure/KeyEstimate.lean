/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.Closure.Prelim
public import GMTFoundations.BV.MeasureCompare
import GMTFoundations.BV.ApproxDiff
import GMTFoundations.BV.Pair
import GMTFoundations.BV.TotalVariation
import GMTFoundations.FreeDiscontinuity.ClosureTools
import GMTFoundations.FreeDiscontinuity.GSBV
import GMTFoundations.FreeDiscontinuity.SBVCalculus
import GMTFoundations.FreeDiscontinuity.SBVStructure
import GMTFoundations.Sobolev.WeakLp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Ambrosio's closure theorem: the key estimate

This file proves the key estimate in the proof of Ambrosio's SBV closure theorem (AFP Ch. 4,
proof). Let `u_h ∈ SBV_loc(U)` on a bounded open `U ⊆ ℝⁿ` (`n ≥ 2`) with
`|u_h| ≤ M`, `∫_U |∇u_h|ᵖ ≤ C`, `ℋ^{n-1}(S_{u_h} ∩ U) ≤ C`, `u_h → u` in `L¹(U)` and a.e., and
`λ_h = ℋ^{n-1}⌊(S_{u_h} ∩ U) → λ` weakly (the setting `IsAmbrosioSeq`). For a bounded Lipschitz
`w` with `|w - c| ≤ K` and any weak `Lᵖ(U)` limit `b` of `∇(w ∘ u_h)`,

  `|D(w ∘ u) - b ℒⁿ| ≤ 2K λ`   as measures on `U`,

stated against test fields (`IsAmbrosioSeq.abs_integral_comp_mul_divergence_add_le`). This is AFP's
inequality `|D(w ∘ u) - w'(u) a ℒⁿ| ≤ 2‖w‖_∞ λ`, obtained as AFP do from the SBV chain rule for
`u_h` (here: the Lipschitz chain rule in SBV and the SBV identity of
`FreeDiscontinuity/SBVStructure.lean`) by passing to the limit.

## Main results

The labels Lemma A, Lemma B, Lemma C and (B′) are used in this file only.

* `ae_enorm_bvGrad_sub_le_rnDeriv_of_functional_le` (Lemma C): if
  `|⟨Du - b ℒⁿ, φ⟩| ≤ ∫ |φ| dρ` for all test fields, then `|∇u - b| ≤ dρ/dℒⁿ` a.e. on `U`: the
  absolutely continuous part of the measure inequality (AFP's chain-rule characterization of SBV,
  step (i), before the trigonometric functions are chosen).
* `IsSBVLoc.abs_integral_mul_divergence_add_le` (Lemma A): for `w ∈ SBV_loc(U)` with
  `|w - c| ≤ K`, `|⟨Dw - ∇w ℒⁿ, ψ⟩| ≤ 2K ∫ |ψ| dℋ^{n-1}⌊S` for any `S ⊇ S_w ∩ U`.
* `IsAmbrosioSeq`: the setting of the closure theorem after the extractions of AFP's proof;
  `IsAmbrosioSeq.comp` (subsequences), `IsAmbrosioSeq.ae_abs_le`.
* `IsAmbrosioSeq.abs_integral_comp_mul_divergence_add_le` (Lemma B, the key estimate (E)).
* `IsAmbrosioSeq.locallyIntegrableOn_comp`, `IsAmbrosioSeq.hasLocallyFiniteVariation_comp`:
  `w ∘ u ∈ BV_loc(U)` for Lipschitz `w` (lower semicontinuity of the variation).
* `IsAmbrosioSeq.bvMeasure_comp_le` (B′): `|D(w ∘ u)|(Z) ≤ 2K λ(Z)` for Lebesgue-null `Z`.

## Departures from AFP

The test functions `w` are bounded Lipschitz rather than `C¹` (the zigzag and the clamps
used later are not `C¹`), and the measure inequality is stated as a bound on the functional
`φ ↦ ∫_U (w ∘ u) div φ + ∫_U ⟪φ, b⟫` (the library has no vector measures);
`exists_isRieszPair_le_of_functional_le` (`BV/MeasureCompare.lean`) turns it into a measure
inequality.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thms 4.7, 4.8 and their proofs.
* L. Ambrosio, A compactness theorem for a new class of functions of bounded variation, Boll.
  Un. Mat. Ital. (7) 3-B (1989), 857–881.
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace GMTFoundations

@[expose] public noncomputable section

variable {n : ℕ} {U : Set (Rn n)} {u : Rn n → ℝ}

/-! ### The absolutely continuous part of a functional bound (Lemma C) -/

section LemmaC

private theorem measurable_bvNormal : Measurable (bvNormal U u) := by
  by_cases h : ∃ μ ν, IsBVPair U u μ ν
  · exact (isBVPair_bvMeasure_of_exists h).measurable_normal
  · rw [bvNormal, dite_eq_right h]; exact measurable_const

/-- `⟪φ, τ⟫` is `μ`-integrable for continuous compactly supported `φ` and a measurable `τ` with
`|τ| ≤ 1` `μ`-a.e., if `μ` is finite on the support of `φ`. -/
private theorem integrable_inner_of_ae_norm_le {μ : Measure (Rn n)} {φ τ : Rn n → Rn n}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hτ : Measurable τ)
    (hτ1 : ∀ᵐ x ∂μ, ‖τ x‖ ≤ 1) (hT : μ (tsupport φ) < ∞) :
    Integrable (fun x ↦ ⟪φ x, τ x⟫) μ := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  refine Integrable.mono' ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2
    (integrableOn_const hT.ne) : Integrable ((tsupport φ).indicator fun _ ↦ C) μ)
    (hφ.measurable.inner hτ).aestronglyMeasurable ?_
  filter_upwards [hτ1] with x hx
  by_cases hxT : x ∈ tsupport φ
  · rw [indicator_of_mem hxT, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (hC x))
  · have : φ x = 0 := image_eq_zero_of_notMem_tsupport hxT
    simp [this, indicator_of_notMem hxT]

/-- **The absolutely continuous part of a functional bound** (Lemma C; AFP's
chain-rule characterization of SBV, step (i)). Let `u ∈ BV_loc(U)`, `b ∈ L¹_loc(U; ℝⁿ)` and `ρ` a
σ-finite measure, finite on compact subsets of `U`, with
`|∫_U u div φ + ∫_U ⟪φ, b⟫| ≤ ∫ |φ| dρ` for all `φ ∈ C^∞_c(U; ℝⁿ)`, that is
`|Du - b ℒⁿ| ≤ ρ`. Then `|∇u - b| ≤ dρ/dℒⁿ` a.e. on `U`, where `∇u = bvGrad U u` is the density
of the absolutely continuous part of `Du`.

Proof: `Du - b ℒⁿ = (∇u - b) ℒⁿ⌊U + Dˢu`, so the functional has the Riesz pair
`(|∇u - b| ℒⁿ⌊U + |Dˢu|, τ)` with `τ = -(∇u - b)/|∇u - b|` off a Lebesgue-null carrier `Z` of
`Dˢu` and `τ = ν_u` on `Z`. By uniqueness of Riesz pairs its measure is at most `ρ`, so
`|∇u - b| ℒⁿ⌊U ≤ ρ`. -/
theorem ae_enorm_bvGrad_sub_le_rnDeriv_of_functional_le (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {b : Rn n → Rn n}
    (hb : LocallyIntegrableOn b U) {ρ : Measure (Rn n)} [SigmaFinite ρ]
    (hρ : ∀ K, IsCompact K → K ⊆ U → ρ K < ∞)
    (hbd : ∀ φ, IsSmoothTestField U φ →
      |(∫ x in U, u x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫| ≤ ∫ x, ‖φ x‖ ∂ρ) :
    ∀ᵐ x ∂(volume.restrict U), ‖bvGrad U u x - b x‖ₑ ≤ ρ.rnDeriv volume x := by
  classical
  set b' := hb.aestronglyMeasurable.mk b with hb'_def
  have hb'm : Measurable b' := hb.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hbb' : b =ᵐ[volume.restrict U] b' := hb.aestronglyMeasurable.ae_eq_mk
  set g : Rn n → Rn n := fun x ↦ bvGrad U u x - b' x with hg_def
  have hgm : Measurable g := measurable_bvGrad.sub hb'm
  have hfm : Measurable fun x ↦ ‖g x‖ₑ := hgm.eNorm
  obtain ⟨Z, hZm, -, hZ0, hSZ⟩ := exists_bvSingular_carrier (u := u) hU
  set A : Measure (Rn n) := (volume.restrict U).withDensity fun x ↦ ‖g x‖ₑ with hA_def
  set m : Measure (Rn n) := A + bvSingular U u with hm_def
  set τ : Rn n → Rn n := Z.piecewise (bvNormal U u) (fun x ↦ -‖g x‖⁻¹ • g x) with hτ_def
  have hτm : Measurable τ := measurable_bvNormal.piecewise hZm (by fun_prop)
  have hZc : ∀ᵐ x ∂(volume.restrict U), x ∉ Z :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hZ0)
  have hSZ' : ∀ᵐ x ∂bvSingular U u, x ∈ Z := mem_ae_iff.2 hSZ
  have hSν : ∀ᵐ x ∂bvSingular U u, ‖bvNormal U u x‖ = 1 :=
    (Measure.absolutelyContinuous_of_le bvSingular_le).ae_le ae_norm_bvNormal_eq_one
  have hAτ : ∀ᵐ x ∂A, ‖τ x‖ = 1 := by
    refine (ae_withDensity_iff hfm).2 ?_
    filter_upwards [hZc] with x hxZ hg0
    have hgx : g x ≠ 0 := fun h0 ↦ hg0 (by simp [h0])
    rw [hτ_def, piecewise_eq_of_notMem _ _ _ hxZ, norm_smul, norm_neg, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hgx)]
  have hSτ : ∀ᵐ x ∂bvSingular U u, τ x = bvNormal U u x := by
    filter_upwards [hSZ'] with x hx
    rw [hτ_def, piecewise_eq_of_mem _ _ _ hx]
  have hτ1 : ∀ᵐ x ∂m, ‖τ x‖ = 1 := by
    rw [hm_def, ae_add_measure_iff]
    refine ⟨hAτ, ?_⟩
    filter_upwards [hSτ, hSν] with x h1 h2
    rw [h1, h2]
  have hAK : ∀ K, IsCompact K → K ⊆ U → A K < ∞ := by
    intro K hK hKU
    rw [hA_def, withDensity_apply _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.2 hKU]
    have hgK : IntegrableOn g K :=
      ((locallyIntegrableOn_bvGrad hU).integrableOn_compact_subset hKU hK).sub
        ((hb.integrableOn_compact_subset hKU hK).congr_fun_ae
          (ae_restrict_of_ae_restrict_of_subset hKU hbb'))
    exact hgK.2
  have hpair : IsRieszPair U
      (fun φ ↦ (∫ x in U, u x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫) m τ := by
    refine ⟨?_, fun K hK hKU ↦ ?_, hτm, hτ1, fun φ hφ ↦ ?_⟩
    · rw [hm_def, add_apply, bvSingular_compl, add_zero, hA_def]
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [Measure.restrict_apply' hU.measurableSet, compl_inter_self, measure_empty]
    · rw [hm_def, add_apply]
      exact ENNReal.add_lt_top.2 ⟨hAK K hK hKU,
        (bvSingular_le K).trans_lt (bvMeasure_lt_top_of_isCompact hK hKU)⟩
    · have hT : m (tsupport φ) < ∞ := by
        rw [hm_def, add_apply]
        exact ENNReal.add_lt_top.2 ⟨hAK _ hφ.2.1 hφ.2.2,
          (bvSingular_le _).trans_lt (bvMeasure_lt_top_of_isCompact hφ.2.1 hφ.2.2)⟩
      have hint := integrable_inner_of_ae_norm_le hφ.1.continuous hφ.2.1 hτm
        (hτ1.mono fun x hx ↦ hx.le) hT
      rw [hm_def, integrable_add_measure] at hint
      have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
      have hiG := integrableOn_inner_of_locallyIntegrableOn (locallyIntegrableOn_bvGrad (u := u) hU)
        hφ.1.continuous hφ.2.1 hφ.2.2
      have hib := integrableOn_inner_of_locallyIntegrableOn hb hφ.1.continuous hφ.2.1 hφ.2.2
      have hb'' : ∫ x in U, ⟪φ x, b x⟫ = ∫ x in U, ⟪φ x, b' x⟫ :=
        integral_congr_ae (hbb'.mono fun x hx ↦ by simp only [hx])
      have hib' : IntegrableOn (fun x ↦ ⟪φ x, b' x⟫) U :=
        hib.integrableOn.congr_fun_ae (hbb'.mono fun x hx ↦ by simp only [hx])
      rw [integral_mul_divergence_eq_bvGrad_add_singular hU hu hv hφ1 hφ.2.1 hφ.2.2, hm_def,
        integral_add_measure hint.1 hint.2,
        show ∫ x, ⟪φ x, τ x⟫ ∂bvSingular U u = ∫ x, ⟪φ x, bvNormal U u x⟫ ∂bvSingular U u from
          integral_congr_ae (hSτ.mono fun x hx ↦ by simp only [hx]), hA_def,
        integral_withDensity_eq_integral_toReal_smul hfm (ae_of_all _ fun _ ↦ eNorm_lt_top), hb'']
      have hAeq : ∫ x in U, (‖g x‖ₑ).toReal • ⟪φ x, τ x⟫ =
          -(∫ x in U, ⟪φ x, bvGrad U u x⟫) + ∫ x in U, ⟪φ x, b' x⟫ := by
        rw [neg_add_eq_sub, ← integral_sub hib' hiG.integrableOn]
        refine integral_congr_ae ?_
        filter_upwards [hZc] with x hxZ
        rw [hτ_def, piecewise_eq_of_notMem _ _ _ hxZ, toReal_eNorm, smul_eq_mul,
          inner_smul_right, hg_def]
        dsimp only
        rcases eq_or_ne (bvGrad U u x - b' x) 0 with h0 | h0
        · rw [h0, sub_eq_zero.1 h0]; simp
        · rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_mul,
            inner_sub_right]
          ring
      rw [hAeq]
      ring
  obtain ⟨σ, τ', hσ, hσρ⟩ := exists_isRieszPair_le_of_functional_le hU hu hb hρ hbd
  have hmσ : m = σ := (hpair.unique hσ hU).1
  have hAρ : A ≤ ρ := (Measure.le_add_right le_rfl).trans (hmσ ▸ hσρ)
  filter_upwards [ae_restrict_le_rnDeriv_of_withDensity_le hU.measurableSet hfm hAρ, hbb']
    with x hx hbx
  rw [hbx]
  exact hx

end LemmaC

/-! ### The first-variation bound for `SBV_loc` functions (Lemma A) -/

/-- **First-variation bound in `SBV_loc`** (Lemma A; the SBV chain rule of the closure-theorem proof
in AFP Ch. 4 for one function). Let `w ∈ SBV_loc(U)`, `n ≥ 2`, with `|w - c| ≤ K` a.e. on `U`, and
let `S ⊇ S_w ∩ U` have finite `ℋ^{n-1}` measure. Then for every `ψ ∈ C¹_c(U; ℝⁿ)`

  `|∫_U w div ψ + ∫_U ⟪ψ, ∇w⟫| ≤ 2K ∫ |ψ| dℋ^{n-1}⌊S`.

The left side is the jump part `∫ ⟪ψ, ν_w⟫ d|Dw|⌊S_w` of `Dw` (the SBV identity of
`SBVStructure.lean` on some `V ⋐ U` containing the support of `ψ`), and
`|Dw|⌊S_w = (w^∨ - w^∧) ℋ^{n-1}⌊S_w` with `w^∨ - w^∧ ≤ 2K`. -/
theorem IsSBVLoc.abs_integral_mul_divergence_add_le (hn : 2 ≤ n) (hU : IsOpen U)
    {w : Rn n → ℝ} (hw : IsSBVLoc U w) {c K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ x ∂(volume.restrict U), |w x - c| ≤ K) {S : Set (Rn n)} (hS : jumpSet w ∩ U ⊆ S)
    (hSfin : hausdorffN n (n - 1) S ≠ ∞) {ψ : Rn n → Rn n} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    |(∫ x in U, w x * divergence ψ x) + ∫ x in U, ⟪ψ x, apGrad w x⟫| ≤
      2 * K * ∫ x, ‖ψ x‖ ∂(hausdorffN n (n - 1)).restrict S := by
  set H := hausdorffN n (n - 1) with hH
  obtain ⟨V, hV, hψV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hψc hU hψU
  have hVU' : V ⊆ U := subset_closure.trans hVU
  have hs : IsSBV V w := hw V hV ⟨hVc, hVU⟩
  have hwi : LocallyIntegrableOn w V := hs.1.1.locallyIntegrableOn
  have hwv : HasLocallyFiniteVariation V w := hs.1.hasLocallyFiniteVariation hV
  have hψ0 : ∀ x ∉ V, ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψV h)
  have hdiv0 : ∀ x ∉ V, divergence ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψV (tsupport_divergence_subset ψ h))
  have e1 : ∫ x in U, w x * divergence ψ x = ∫ x in V, w x * divergence ψ x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU' fun x hx ↦ by
      rw [hdiv0 x hx.2, mul_zero]
  have e2 : ∫ x in U, ⟪ψ x, apGrad w x⟫ = ∫ x in V, ⟪ψ x, apGrad w x⟫ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU' fun x hx ↦ by
      rw [hψ0 x hx.2, inner_zero_left]
  rw [e1, e2, hs.integral_mul_divergence_eq hV hψ hψc hψV,
    show ∀ a b : ℝ, -a + b + a = b from fun a b ↦ by ring]
  -- the jump part, estimated in `ℝ≥0∞`
  have hψm : Measurable fun x ↦ ‖ψ x‖ₑ := hψ.continuous.measurable.eNorm
  have hKV : ∀ᵐ y, y ∈ V → |w y - c| ≤ K :=
    ((ae_restrict_iff' hU.measurableSet).1 hK).mono fun y hy hyV ↦ hy (hVU' hyV)
  set I := ∫⁻ x, ‖ψ x‖ₑ ∂H.restrict S with hI_def
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hI : I ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)
      ((lintegral_mono fun x ↦ ?_).trans_eq (setLIntegral_const S (ENNReal.ofReal Cψ)))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hCψ x)
  have hX : ENNReal.ofReal |∫ x, ⟪ψ x, bvNormal V w x⟫ ∂(bvMeasure V w).restrict (jumpSet w)| ≤
      ENNReal.ofReal (2 * K) * I := by
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ x, ‖⟪ψ x, bvNormal V w x⟫‖ₑ ∂(bvMeasure V w).restrict (jumpSet w)
        ≤ ∫⁻ x, ‖ψ x‖ₑ ∂(bvMeasure V w).restrict (jumpSet w) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (ae_norm_bvNormal_eq_one (U := V) (u := w))]
            with x hx
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans (by rw [hx, mul_one]))
      _ = ∫⁻ x, jumpSize w x * ‖ψ x‖ₑ ∂H.restrict (jumpSet w ∩ V) := by
          rw [bvMeasure_restrict_jumpSet_eq hn hV hwi hwv,
            lintegral_withDensity_eq_lintegral_mul _ (measurable_jumpSize w) hψm]
          rfl
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 * K) * ‖ψ x‖ₑ ∂H.restrict (jumpSet w ∩ V) := by
          refine lintegral_mono_ae ((ae_restrict_iff' ((measurableSet_jumpSet w).inter
            hV.measurableSet)).2 (ae_of_all _ fun x hx ↦ ?_))
          gcongr
          exact jumpSize_le_of_ae_abs_sub_le_on hV hx.2 hKV
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 * K) * ‖ψ x‖ₑ ∂H.restrict S :=
          lintegral_mono_set ((inter_subset_inter_right _ hVU').trans hS)
      _ = ENNReal.ofReal (2 * K) * I := lintegral_const_mul _ hψm
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)).1 hX
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hreal
  rwa [integral_norm_eq_lintegral_eNorm hψ.continuous.aestronglyMeasurable]

/-! ### The setting of the closure theorem -/

/-- **The setting of Ambrosio's closure theorem** after the extractions of AFP's proof of
Thm 4.7: `u h ∈ SBV_loc(U)` on a bounded open `U ⊆ ℝⁿ` (`n ≥ 2`, `1 < p`) with `|u h| ≤ M`,
`∫_U |∇u h|ᵖ ≤ C` and `ℋ^{n-1}(S_{u h} ∩ U) ≤ C`; `u h → u₀` in `L¹(U)` and a.e. on `U`, with
`u₀` measurable; and the jump measures `λ_h = ℋ^{n-1}⌊(S_{u h} ∩ U)` converge weakly to the finite
measure `lam` (tested against bounded continuous functions), with `lam A ≤ liminf λ_h(A)` for
open `A`. The weak limit of the gradients is not part of the setting: each use extracts its own. -/
structure IsAmbrosioSeq (n : ℕ) (p : ℝ) (U : Set (Rn n)) (M C : ℝ) (u : ℕ → Rn n → ℝ)
    (u₀ : Rn n → ℝ) (lam : Measure (Rn n)) : Prop where
  two_le : 2 ≤ n
  one_lt : 1 < p
  isOpen : IsOpen U
  isBounded : Bornology.IsBounded U
  sbv : ∀ h, IsSBVLoc U (u h)
  bound : ∀ h, ∀ᵐ x ∂(volume.restrict U), |u h x| ≤ M
  grad : ∀ h, ∫⁻ x in U, ‖apGrad (u h) x‖ₑ ^ p ≤ ENNReal.ofReal C
  jump : ∀ h, hausdorffN n (n - 1) (jumpSet (u h) ∩ U) ≤ ENNReal.ofReal C
  measurable : Measurable u₀
  tendsto_lintegral : Tendsto (fun h ↦ ∫⁻ x in U, ‖u h x - u₀ x‖ₑ) atTop (𝓝 0)
  tendsto_ae : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun h ↦ u h x) atTop (𝓝 (u₀ x))
  isFiniteMeasure : IsFiniteMeasure lam
  tendsto_integral : ∀ f : Rn n →ᵇ ℝ, Tendsto
    (fun h ↦ ∫ x, f x ∂(hausdorffN n (n - 1)).restrict (jumpSet (u h) ∩ U)) atTop
    (𝓝 (∫ x, f x ∂lam))
  le_liminf : ∀ A, IsOpen A →
    lam A ≤ liminf (fun h ↦ (hausdorffN n (n - 1)).restrict (jumpSet (u h) ∩ U) A) atTop

namespace IsAmbrosioSeq

variable {p M C : ℝ} {u : ℕ → Rn n → ℝ} {u₀ : Rn n → ℝ} {lam : Measure (Rn n)}

/-- The setting passes to subsequences. -/
theorem comp (H : IsAmbrosioSeq n p U M C u u₀ lam) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsAmbrosioSeq n p U M C (u ∘ φ) u₀ lam where
  two_le := H.two_le
  one_lt := H.one_lt
  isOpen := H.isOpen
  isBounded := H.isBounded
  sbv h := H.sbv (φ h)
  bound h := H.bound (φ h)
  grad h := H.grad (φ h)
  jump h := H.jump (φ h)
  measurable := H.measurable
  tendsto_lintegral := H.tendsto_lintegral.comp hφ.tendsto_atTop
  tendsto_ae := H.tendsto_ae.mono fun _ hx ↦ hx.comp hφ.tendsto_atTop
  isFiniteMeasure := H.isFiniteMeasure
  tendsto_integral f := (H.tendsto_integral f).comp hφ.tendsto_atTop
  le_liminf A hA := (H.le_liminf A hA).trans hφ.tendsto_atTop.liminf_le_liminf_comp

/-- The bound `|u h| ≤ M`, in the form `∀ᵐ y, y ∈ U → …`. -/
theorem ae_bound_on (H : IsAmbrosioSeq n p U M C u u₀ lam) (h : ℕ) :
    ∀ᵐ y, y ∈ U → |u h y| ≤ M :=
  (ae_restrict_iff' H.isOpen.measurableSet).1 (H.bound h)

/-- The limit satisfies the same bound: `|u₀| ≤ M` a.e. on `U`. -/
theorem ae_abs_le (H : IsAmbrosioSeq n p U M C u u₀ lam) :
    ∀ᵐ x ∂(volume.restrict U), |u₀ x| ≤ M := by
  filter_upwards [H.tendsto_ae, ae_all_iff.2 H.bound] with x hx hb
  exact le_of_tendsto' hx.abs hb

/-! ### The key estimate (Lemma B) -/

/-- **The key estimate (E)** (Lemma B; the closure-theorem proof in AFP Ch. 4). In the setting
`IsAmbrosioSeq`, let `w` be `L`-Lipschitz with `|w - c| ≤ K`, and let `b` be a weak `Lᵖ(U)` limit
of `∇(w ∘ u h)`. Then for every `ψ ∈ C¹_c(U; ℝⁿ)`

  `|∫_U (w ∘ u₀) div ψ + ∫_U ⟪ψ, b⟫| ≤ 2K ∫ |ψ| dλ`,

that is, `|D(w ∘ u₀) - b ℒⁿ| ≤ 2K λ` as measures on `U`. Proof: the same bound with
`λ_h` holds for `w ∘ u h` (Lemma A, the Lipschitz chain rule in SBV, `S_{w ∘ u h} ∩ U ⊆ S_{u h}`);
pass to the limit using the `L¹` convergence of `w ∘ u h`, the weak convergence of the gradients and
the weak convergence `λ_h → λ`. -/
theorem abs_integral_comp_mul_divergence_add_le (H : IsAmbrosioSeq n p U M C u u₀ lam)
    {w : ℝ → ℝ} {L : ℝ≥0} (hw : LipschitzWith L w) {c K : ℝ} (hK : ∀ t, |w t - c| ≤ K)
    {b : Rn n → Rn n} (hb : TendstoWeakLp p U (fun h ↦ apGrad (w ∘ u h)) b)
    {ψ : Rn n → Rn n} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    |(∫ x in U, (w ∘ u₀) x * divergence ψ x) + ∫ x in U, ⟪ψ x, b x⟫| ≤
      2 * K * ∫ x, ‖ψ x‖ ∂lam := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hU := H.isOpen
  have hwb : ∀ t, ‖w t‖ ≤ |c| + K := fun t ↦ by
    rw [Real.norm_eq_abs]
    calc |w t| = |(w t - c) + c| := by rw [sub_add_cancel]
      _ ≤ |w t - c| + |c| := abs_add_le _ _
      _ ≤ |c| + K := by linarith [hK t]
  -- the bound for each `h`
  have hle : ∀ h, |(∫ x in U, (w ∘ u h) x * divergence ψ x) +
      ∫ x in U, ⟪ψ x, apGrad (w ∘ u h) x⟫| ≤
        2 * K * ∫ x, ‖ψ x‖ ∂(hausdorffN n (n - 1)).restrict (jumpSet (u h) ∩ U) := fun h ↦
    ((H.sbv h).comp_lipschitz H.two_le hw).abs_integral_mul_divergence_add_le H.two_le hU hK0
      (S := jumpSet (u h) ∩ U) (ae_of_all _ fun x ↦ hK _)
      (fun x hx ↦ ⟨jumpSet_comp_inter_subset hw.continuous hU (H.ae_bound_on h) hx, hx.2⟩)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H.jump h)) hψ hψc hψU
  -- (i) the term `∫ (w ∘ u h) div ψ`
  have hdivc : Continuous (divergence ψ) := continuous_divergence hψ
  have hdivs : HasCompactSupport (divergence ψ) :=
    IsCompact.of_isClosed_subset hψc (isClosed_tsupport _) (tsupport_divergence_subset ψ)
  obtain ⟨Bd, hBd⟩ := hdivc.bounded_above_of_compact_support hdivs
  have hdivi : Integrable (divergence ψ) (volume.restrict U) :=
    (hdivc.integrable_of_hasCompactSupport hdivs).integrableOn
  have T1 : Tendsto (fun h ↦ ∫ x in U, (w ∘ u h) x * divergence ψ x) atTop
      (𝓝 (∫ x in U, (w ∘ u₀) x * divergence ψ x)) := by
    refine tendsto_integral_of_L1 _ (((hw.continuous.measurable.comp
      H.measurable).aestronglyMeasurable).mul hdivc.aestronglyMeasurable)
      (Eventually.of_forall fun h ↦ hdivi.bdd_mul (hw.continuous.comp_aestronglyMeasurable
        ((H.sbv h).aemeasurable hU).aestronglyMeasurable) (ae_of_all _ fun x ↦ hwb _)) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (tendsto_lintegral_enorm_comp_sub hw
        H.tendsto_lintegral) (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal Bd))
      (fun _ ↦ zero_le) fun h ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    rw [← sub_mul, eNorm_mul, mul_comm]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hBd x)
  -- (ii) the term `∫ ⟪ψ, ∇(w ∘ u h)⟫`
  have e : ∀ f : Rn n → Rn n, ∫ x in U, ⟪ψ x, f x⟫ = ∫ x in U, ⟪f x, ψ x⟫ := fun f ↦
    integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
  have T2 : Tendsto (fun h ↦ ∫ x in U, ⟪ψ x, apGrad (w ∘ u h) x⟫) atTop
      (𝓝 (∫ x in U, ⟪ψ x, b x⟫)) := by
    rw [e b]
    exact (hb.2.2.2 ψ ((hψ.continuous.memLp_of_hasCompactSupport hψc).restrict U)).congr
      fun h ↦ (e _).symm
  -- (iii) the jump measures
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have T3 : Tendsto (fun h ↦ ∫ x, ‖ψ x‖ ∂(hausdorffN n (n - 1)).restrict (jumpSet (u h) ∩ U))
      atTop (𝓝 (∫ x, ‖ψ x‖ ∂lam)) :=
    H.tendsto_integral (BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ‖ψ x‖)
      hψ.continuous.norm Cψ fun x ↦ by simpa using hCψ x)
  exact le_of_tendsto_of_tendsto' (T1.add T2).abs (T3.const_mul (2 * K)) hle

/-! ### `w ∘ u₀ ∈ BV_loc(U)` -/

/-- `w ∘ u₀` is integrable on `U` for Lipschitz `w` (it is bounded and `|U| < ∞`). -/
theorem integrableOn_comp (H : IsAmbrosioSeq n p U M C u u₀ lam) {w : ℝ → ℝ} {L : ℝ≥0}
    (hw : LipschitzWith L w) : IntegrableOn (w ∘ u₀) U := by
  refine Measure.integrableOn_of_bounded H.isBounded.measure_lt_top.ne
    (hw.continuous.measurable.comp H.measurable).aestronglyMeasurable (M := |w 0| + L * M) ?_
  filter_upwards [H.ae_abs_le] with x hx
  have h1 := hw.dist_le_mul (u₀ x) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
  rw [Real.norm_eq_abs, Function.comp_apply]
  calc |w (u₀ x)| = |(w (u₀ x) - w 0) + w 0| := by rw [sub_add_cancel]
    _ ≤ |w (u₀ x) - w 0| + |w 0| := abs_add_le _ _
    _ ≤ L * |u₀ x| + |w 0| := by linarith
    _ ≤ |w 0| + L * M := by nlinarith [L.coe_nonneg]

/-- `w ∘ u₀` is locally integrable on `U` for Lipschitz `w`. -/
theorem locallyIntegrableOn_comp (H : IsAmbrosioSeq n p U M C u u₀ lam) {w : ℝ → ℝ}
    {L : ℝ≥0} (hw : LipschitzWith L w) : LocallyIntegrableOn (w ∘ u₀) U :=
  (H.integrableOn_comp hw).locallyIntegrableOn

/-- **`w ∘ u₀` has locally finite variation on `U`** for Lipschitz `w`: on `V ⋐ U`,
`|D(w ∘ u₀)|(V) ≤ liminf |D(w ∘ u h)|(V) ≤ L (|V| + C + 2MC)` (lower semicontinuity of the
variation under `L¹_loc` convergence, AFP Ch. 3; the bound is `IsSBVLoc.totalVariationOn_le`). -/
theorem hasLocallyFiniteVariation_comp (H : IsAmbrosioSeq n p U M C u u₀ lam) {w : ℝ → ℝ}
    {L : ℝ≥0} (hw : LipschitzWith L w) : HasLocallyFiniteVariation U (w ∘ u₀) := by
  intro K hK hKU
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK H.isOpen hKU
  have hVU' : V ⊆ U := subset_closure.trans hVU
  refine ⟨V, hV, hKV, hVU', ?_⟩
  have hui : ∀ h, LocallyIntegrableOn (u h) V := fun h ↦
    (H.sbv h V hV ⟨hVc, hVU⟩).1.1.locallyIntegrableOn
  have hli : ∀ h, LocallyIntegrableOn (w ∘ u h) V := fun h ↦
    LocallyIntegrableOn.comp_lipschitz' (hui h) hw
  have hconv : TendstoLpLoc 1 volume V (fun h ↦ w ∘ u h) (w ∘ u₀) atTop := by
    intro A hAV hA
    have hm : ∀ h, AEStronglyMeasurable ((w ∘ u h) - w ∘ u₀) (volume.restrict A) := fun h ↦
      ((hli h).aestronglyMeasurable.mono_set hAV).sub
        (((H.integrableOn_comp hw).mono_set (hAV.trans hVU')).aestronglyMeasurable)
    simp_rw [eLpNorm_one_eq_lintegral_eNorm (hm _)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_lintegral_enorm_comp_sub hw H.tendsto_lintegral) (fun _ ↦ zero_le)
      fun h ↦ lintegral_mono_set (hAV.trans hVU')
  set P := volume V + ENNReal.ofReal C + ENNReal.ofReal (2 * M) * ENNReal.ofReal C
  have hP : P < ∞ := by
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ENNReal.ofReal_lt_top⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    exact (measure_mono hVU').trans_lt H.isBounded.measure_lt_top
  refine (weightedTV_le_liminf 1 _ _ hli ((H.locallyIntegrableOn_comp hw).mono_set hVU')
    hconv).trans_lt (lt_of_le_of_lt (b := (L : ℝ≥0∞) * P) (liminf_le_of_frequently_le'
      (Frequently.of_forall fun h ↦ ?_)) (ENNReal.mul_lt_top ENNReal.coe_lt_top hP))
  exact (totalVariationOn_comp_le hV (hui h) hw).trans (by
    gcongr
    exact (H.sbv h).totalVariationOn_le H.two_le H.one_lt.le H.isOpen hV ⟨hVc, hVU⟩
      (H.bound h) (H.grad h) (H.jump h))

/-! ### Null sets (B′) -/

/-- **The key estimate on null sets** (B′): in the setting `IsAmbrosioSeq`,
for `L`-Lipschitz `w` with `|w - c| ≤ K`, `|D(w ∘ u₀)|(Z) ≤ 2K λ(Z)` for every Lebesgue-null `Z`.
A weak `Lᵖ(U)` limit `b` of `∇(w ∘ u h)` exists along a subsequence (the gradients are bounded in
`Lᵖ`, `ae_norm_apGrad_comp_le`); then `IsAmbrosioSeq.abs_integral_comp_mul_divergence_add_le` and
`bvMeasure_le_of_functional_le`. The subsequence does not appear in the conclusion. -/
theorem bvMeasure_comp_le (H : IsAmbrosioSeq n p U M C u u₀ lam) {w : ℝ → ℝ} {L : ℝ≥0}
    (hw : LipschitzWith L w) {c K : ℝ} (hK : ∀ t, |w t - c| ≤ K) {Z : Set (Rn n)}
    (hZ : volume Z = 0) : bvMeasure U (w ∘ u₀) Z ≤ ENNReal.ofReal (2 * K) * lam Z := by
  have hU := H.isOpen
  have hp0 : 0 < p := zero_lt_one.trans H.one_lt
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have := H.isFiniteMeasure
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 H.isBounded.measure_lt_top.ne
  set B : ℝ≥0∞ := (L : ℝ≥0∞) ^ p * ENNReal.ofReal C with hB_def
  have hB : B < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le
    ENNReal.coe_ne_top) ENNReal.ofReal_lt_top
  have hgradB : ∀ h, ∫⁻ x in U, ‖apGrad (w ∘ u h) x‖ₑ ^ p ≤ B := by
    intro h
    have hpt := ae_norm_apGrad_comp_le hU ((H.sbv h).locallyIntegrableOn hU)
      ((H.sbv h).hasLocallyFiniteVariation hU) hw
    calc ∫⁻ x in U, ‖apGrad (w ∘ u h) x‖ₑ ^ p
        ≤ ∫⁻ x in U, (L : ℝ≥0∞) ^ p * ‖apGrad (u h) x‖ₑ ^ p := by
          refine lintegral_mono_ae (hpt.mono fun x hx ↦ ?_)
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          gcongr
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul L.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal hx
      _ = (L : ℝ≥0∞) ^ p * ∫⁻ x in U, ‖apGrad (u h) x‖ₑ ^ p :=
          lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.coe_ne_top).ne
      _ ≤ B := by rw [hB_def]; gcongr; exact H.grad h
  have hsm : ∀ h, AEStronglyMeasurable (apGrad (w ∘ u h)) (volume.restrict U) := fun h ↦
    ((H.sbv h).comp_lipschitz H.two_le hw).aestronglyMeasurable_apGrad hU
  obtain ⟨φ, hφ, b, hb⟩ := exists_tendstoWeakLp_subseq H.one_lt
    (fun h ↦ memLp_of_lintegral_rpow_lt_top hp0 (hsm h) ((hgradB h).trans_lt hB))
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB.ne)
    (fun h ↦ eLpNorm_le_rpow_of_lintegral_le hp0 (hsm h) (hgradB h))
  have hbloc : LocallyIntegrableOn b U :=
    IntegrableOn.locallyIntegrableOn (hb.2.1.integrable (ENNReal.one_le_ofReal.2 H.one_lt.le))
  have hρ : ∀ K', IsCompact K' → K' ⊆ U → (ENNReal.ofReal (2 * K) • lam) K' < ∞ :=
    fun K' _ _ ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top lam K')
  have hbd : ∀ φ', IsSmoothTestField U φ' →
      |(∫ x in U, (w ∘ u₀) x * divergence φ' x) + ∫ x in U, ⟪φ' x, b x⟫| ≤
        ∫ x, ‖φ' x‖ ∂(ENNReal.ofReal (2 * K) • lam) := fun φ' hφ' ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    exact (H.comp hφ).abs_integral_comp_mul_divergence_add_le hw hK hb
      (hφ'.1.of_le (by exact_mod_cast le_top)) hφ'.2.1 hφ'.2.2
  exact (bvMeasure_le_of_functional_le hU hbloc hρ hbd hZ).trans_eq (by
    rw [smul_apply, smul_eq_mul])

end IsAmbrosioSeq

end

end GMTFoundations
