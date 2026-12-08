/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.BV.PairVariation
import GMTFoundations.BV.Coarea
import GMTFoundations.BV.CoareaGeneral
import GMTFoundations.Common.Divergence
import GMTFoundations.BV.OuterRegular
import GMTFoundations.BV.TotalVariation
import GMTFoundations.Perimeter.GaussGreenPair.Basic
import GMTFoundations.Perimeter.Mollify
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Comparison of derivative measures

Measure-level inequalities between the derivative measures `|Du| = bvMeasure U u` on an open
`U ⊆ ℝⁿ`. Each is first proved on open subsets of `U` (where `|Du|` is a supremum over test
fields) and then extended to all sets by the outer regularity of `BV/OuterRegular.lean`
(`measure_le_of_forall_isOpen_subset`).

## Main results

* `bvMeasure_add_le`: `|D(u + v)| ≤ |Du| + |Dv|`; `bvMeasure_sub_le`.
* `totalVariationOn_comp_le`: `TV(φ ∘ u; V) ≤ L TV(u; V)` for `L`-Lipschitz `φ : ℝ → ℝ` and
  `u ∈ L¹_loc(V)`, `V` open; `bvMeasure_comp_le`: `|D(φ ∘ u)| ≤ L |Du|` as measures.
* `exists_isBVPair_of_weakGradient`, `bvMeasure_eq_withDensity_of_weakGradient`,
  `bvMeasure_eq_withDensity_of_hasWeakGradient`: if `∫_U u div φ = -∫_U ⟪φ, G⟫` with
  `G ∈ L¹_loc(U; ℝⁿ)`, then `|Du| = |G| ℒⁿ⌊U` and `ν = -G / |G|` a.e. where `G ≠ 0`.
* `IsRieszPair.measure_le_of_functional_le`: a Riesz pair of a functional bounded by
  `∫ |φ| dρ` has `μ ≤ ρ`.
* `bvMeasure_le_of_functional_le`: domination from a functional bound. If
  `|∫_U u div φ + ∫_U ⟪φ, b⟫| ≤ ∫ |φ| dρ` for all test fields (that is,
  `|⟨Du - b ℒⁿ, φ⟩| ≤ ∫ |φ| dρ`), then the vector measure `Du - b ℒⁿ⌊U` has variation `≤ ρ`
  (`exists_isRieszPair_le_of_functional_le`), `|Du| ≤ ρ + |b| ℒⁿ⌊U`, and `|Du|(B) ≤ ρ(B)` on
  Lebesgue-null `B`.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Paths: `TauCeti/Analysis/BoundedVariation/Composition.lean`,
  `TauCeti/Analysis/Calculus/FDeriv/NormComparison.lean`,
  `TauCeti/MeasureTheory/Function/LocallyIntegrable.lean`,
  `TauCeti/MeasureTheory/Integral/Lebesgue/DominatedConvergence.lean`
* Commit: f98bd9c3c208db35fc8f57a4d28b8c152fb83008
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Extent: the proof of the Lipschitz composition inequality, restated for this library's
  `totalVariationOn` on `EuclideanSpace ℝ (Fin n)` with Lebesgue measure and `Set` domains:
  - `totalVariationOn_comp_le_of_contDiff`, `totalVariationOn_comp_le_of_isCompact_closure`,
    `totalVariationOn_comp_lipschitz_le` (Composition) →
    `totalVariationOn_comp_le_of_lipschitz`, `totalVariationOn_comp_le_of_isCompact_closure`,
    `totalVariationOn_comp_le`. Changed: the inner approximants are Lipschitz (from
    `exists_lipschitz_seq_of_isCompact_closure`), so the derivative bound is used a.e.
    (Rademacher) instead of everywhere.
  - `HasFDerivAt.norm_apply_le_mul_norm_apply`, `LipschitzWith.norm_fderiv_comp_le`
    (NormComparison) → private lemmas of the same names (specialized to `ℝ`).
  - `LocallyIntegrableOn.comp_lipschitz` (LocallyIntegrable),
    `LipschitzWith.tendsto_lintegral_enorm_comp_sub` (DominatedConvergence) → lemmas
    `locallyIntegrableOn_comp_lipschitz` (private), `tendsto_lintegral_enorm_comp_sub` (public).
* Changes (W. M. Feldman, 2026-12): restated for `GMTFoundations.totalVariationOn`, namespace
  `TauCeti` → `GMTFoundations`, ported to Lean/Mathlib v4.36.0 for gmt-foundations; the
  measure-level statements are new.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Prop 3.6, Thm 3.96 (Lipschitz composition).
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, Thm 5.1.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal RealInnerProductSpace

public section

namespace GMTFoundations

variable {n : ℕ}

/-- `ofReal (∫ f) ≤ ∫⁻ ‖f‖ₑ`. -/
private theorem ofReal_integral_le_lintegral_enorm {α : Type*} [MeasurableSpace α]
    {m : Measure α} (f : α → ℝ) : ENNReal.ofReal (∫ x, f x ∂m) ≤ ∫⁻ x, ‖f x‖ₑ ∂m := by
  refine le_trans ?_ (eNorm_integral_le_lintegral_eNorm f)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-! ### Pairing estimates -/

section Pairing

variable {U V : Set (Rn n)} {u : Rn n → ℝ} {μ : Measure (Rn n)} {ν : Rn n → Rn n}

/-- Each `φ ∈ C^∞_c(V; ℝⁿ)` with `|φ| ≤ 1` gives `∫_U u div φ ≤ μ V`. -/
theorem IsBVPair.ofReal_integral_mul_divergence_le (h : IsBVPair U u μ ν) (hV : IsOpen V)
    (hVU : V ⊆ U) {φ : Rn n → Rn n} (hφ : IsSmoothTestField V φ) (hφ1 : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x in U, u x * divergence φ x) ≤ μ V := by
  rw [h.measure_eq_iSup hV hVU]
  exact le_iSup₂_of_le φ hφ (le_iSup_of_le hφ1 le_rfl)

/-- `⟪φ, b⟫` is integrable on `U` for continuous `φ` with compact support in `U` and
`b ∈ L¹_loc(U; ℝⁿ)`. -/
theorem integrableOn_inner_of_locallyIntegrableOn {b : Rn n → Rn n}
    (hb : LocallyIntegrableOn b U) {φ : Rn n → Rn n} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x ↦ ⟪φ x, b x⟫) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hK : IntegrableOn b (tsupport φ) := hb.integrableOn_compact_subset hφU hφc
  have hint : IntegrableOn (fun x ↦ ⟪φ x, b x⟫) (tsupport φ) :=
    (hK.norm.const_mul C).mono' (hφ.aestronglyMeasurable.inner hK.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)))
  refine hint.integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

end Pairing

/-! ### Sums -/

section Add

variable {U : Set (Rn n)} {u v : Rn n → ℝ}

/-- **Subadditivity.** `|D(u + v)| ≤ |Du| + |Dv|` as measures, for `u, v ∈ L¹_loc(U)` with
locally finite variation on the open `U`. -/
theorem bvMeasure_add_le (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : LocallyIntegrableOn v U) (hu' : HasLocallyFiniteVariation U u)
    (hv' : HasLocallyFiniteVariation U v) :
    bvMeasure U (u + v) ≤ bvMeasure U u + bvMeasure U v := by
  have pu := isBVPair_bvMeasure hU hu hu'
  have pv := isBVPair_bvMeasure hU hv hv'
  by_cases h : ∃ μ ν, IsBVPair U (u + v) μ ν
  swap
  · rw [bvMeasure_of_not_exists h]; exact Measure.zero_le _
  have p := isBVPair_bvMeasure_of_exists h
  refine measure_le_of_forall_isOpen_subset hU p.measure_compl
    (fun K hK hKU ↦ by
      rw [FunLike.coe_add, Pi.add_apply]
      exact ENNReal.add_lt_top.2 ⟨pu.lt_top_of_isCompact K hK hKU,
        pv.lt_top_of_isCompact K hK hKU⟩) fun V hV hVU ↦ ?_
  rw [p.measure_eq_iSup hV hVU, FunLike.coe_add, Pi.add_apply]
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hφ1 ↦ ?_
  have hφ1' : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have e : ∫ x in U, (u + v) x * divergence φ x =
      (∫ x in U, u x * divergence φ x) + ∫ x in U, v x * divergence φ x := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add
      (integrable_mul_divergence hu hφ1' hφ.2.1 (hφ.2.2.trans hVU)).integrableOn
      (integrable_mul_divergence hv hφ1' hφ.2.1 (hφ.2.2.trans hVU)).integrableOn
  rw [e]
  exact ENNReal.ofReal_add_le.trans (add_le_add (pu.ofReal_integral_mul_divergence_le hV hVU hφ hφ1)
    (pv.ofReal_integral_mul_divergence_le hV hVU hφ hφ1))

/-- `-v` has locally finite variation when `v` does. -/
theorem HasLocallyFiniteVariation.neg (hU : IsOpen U) (hv : LocallyIntegrableOn v U)
    (hv' : HasLocallyFiniteVariation U v) : HasLocallyFiniteVariation U (-v) := by
  have := (isBVPair_bvMeasure hU hv hv').const_smul (-1)
  rw [neg_one_smul] at this
  exact this.hasLocallyFiniteVariation hU hv.neg

/-- `|D(u - v)| ≤ |Du| + |Dv|`. -/
theorem bvMeasure_sub_le (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : LocallyIntegrableOn v U) (hu' : HasLocallyFiniteVariation U u)
    (hv' : HasLocallyFiniteVariation U v) :
    bvMeasure U (u - v) ≤ bvMeasure U u + bvMeasure U v := by
  rw [sub_eq_add_neg, ← bvMeasure_neg (u := v) hU]
  exact bvMeasure_add_le hU hu hv.neg hu' (hv'.neg hU hv)

end Add

/-! ### Lipschitz composition -/

section Composition

/-- A norm comparison of increments passes to the derivative (TauCeti `NormComparison`). -/
private theorem norm_apply_le_mul_norm_apply {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : E → F} {φ' : E →L[ℝ] F} {x : E}
    (hφ : HasFDerivAt φ φ' x) {L : F →L[ℝ] G} {M : F →L[ℝ] H} {A : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖L (φ y - φ x)‖ ≤ A * ‖M (φ y - φ x)‖) (k : E) :
    ‖L (φ' k)‖ ≤ A * ‖M (φ' k)‖ := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • k) k 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) k).const_add x
  have hγ : HasDerivAt (fun s : ℝ ↦ φ (x + s • k)) (φ' k) 0 := by
    have : HasFDerivAt φ φ' (x + (0 : ℝ) • k) := by simpa using hφ
    exact this.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hγ
  have hmem : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      ‖L (φ (x + s • k) - φ x)‖ ≤ A * ‖M (φ (x + s • k) - φ x)‖ :=
    nhdsWithin_le_nhds (hline.continuousAt.tendsto.eventually
      (p := fun y ↦ ‖L (φ y - φ x)‖ ≤ A * ‖M (φ y - φ x)‖) (by simpa using h))
  refine le_of_tendsto_of_tendsto (((L.continuous.tendsto _).comp hslope).norm)
    ((((M.continuous.tendsto _).comp hslope).norm).const_mul A) ?_
  filter_upwards [hmem] with s hs
  simp only [zero_add, zero_smul, add_zero, Function.comp_apply, map_smul, norm_smul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

/-- Postcomposition by a `C`-Lipschitz map multiplies the norm of the derivative by at most `C`
(TauCeti `NormComparison`). The outer map need not be differentiable. -/
private theorem norm_fderiv_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : F → G} {C : ℝ≥0}
    (hg : LipschitzWith C g) {x : E} (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (g ∘ f) x‖ ≤ C * ‖fderiv ℝ f x‖ := by
  by_cases hgf : DifferentiableAt ℝ (g ∘ f) x
  · have hpair := hgf.hasFDerivAt.prodMk hf.hasFDerivAt
    have hbound (v : E) : ‖fderiv ℝ (g ∘ f) x v‖ ≤ C * ‖fderiv ℝ f x v‖ := by
      simpa using norm_apply_le_mul_norm_apply hpair
        (L := ContinuousLinearMap.fst ℝ G F) (M := ContinuousLinearMap.snd ℝ G F)
        (.of_forall fun y => hg.norm_sub_le (f y) (f x)) v
    exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg C.coe_nonneg (norm_nonneg _))
      fun v => (hbound v).trans <| by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left ((fderiv ℝ f x).le_opNorm v) C.coe_nonneg
  · simp [fderiv_zero_of_not_differentiableAt hgf, mul_nonneg C.coe_nonneg (norm_nonneg _)]

/-- A Lipschitz image of a locally integrable function is locally integrable (TauCeti
`LocallyIntegrableOn.comp_lipschitz`). -/
private theorem locallyIntegrableOn_comp_lipschitz {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {m : Measure α} [IsLocallyFiniteMeasure m] {s : Set α} {u : α → ℝ}
    {g : ℝ → ℝ} {C : ℝ≥0} (hu : LocallyIntegrableOn u s m) (hg : LipschitzWith C g) :
    LocallyIntegrableOn (g ∘ u) s m := by
  intro x hx
  obtain ⟨t, ht, hut⟩ := hu x hx
  obtain ⟨v, hv, hmv⟩ := m.finiteAt_nhds x
  have huK := hut.mono_set (inter_subset_left (t := v))
  have : IsFiniteMeasure (m.restrict (t ∩ v)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt hmv).ne
  refine ⟨t ∩ v, Filter.inter_mem ht (mem_nhdsWithin_of_mem_nhds hv), ?_⟩
  refine ((huK.norm.const_mul (C : ℝ)).add (integrable_const ‖g 0‖)).mono'
    (hg.continuous.comp_aestronglyMeasurable huK.aestronglyMeasurable) (.of_forall fun x => ?_)
  calc ‖g (u x)‖ ≤ ‖g (u x) - g 0‖ + ‖g 0‖ := norm_le_norm_sub_add _ _
    _ ≤ C * ‖u x‖ + ‖g 0‖ := add_le_add (by simpa using hg.norm_sub_le (u x) 0) le_rfl

/-- Postcomposition with a Lipschitz map preserves `L¹` convergence (TauCeti
`LipschitzWith.tendsto_lintegral_enorm_comp_sub`). -/
theorem tendsto_lintegral_enorm_comp_sub {α ι : Type*} [MeasurableSpace α]
    {l : Filter ι} {m : Measure α} {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    {f : ι → α → ℝ} {f₀ : α → ℝ} (hf : Tendsto (fun i => ∫⁻ x, ‖f i x - f₀ x‖ₑ ∂m) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖g (f i x) - g (f₀ x)‖ₑ ∂m) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hf (Or.inr ENNReal.coe_ne_top) (a := K))
    (fun _ => zero_le) fun i => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_mono fun x => by
    simpa only [eDist_eq_eNorm_sub] using hg.edist_le_mul (f i x) (f₀ x)

variable {U V W : Set (Rn n)} {u : Rn n → ℝ} {φ : ℝ → ℝ} {L : ℝ≥0}

/-- The Lipschitz composition inequality for a Lipschitz inner function. -/
private theorem totalVariationOn_comp_le_of_lipschitz {w : Rn n → ℝ} {K : ℝ≥0}
    (hw : LipschitzWith K w) (hφ : LipschitzWith L φ) (hW : IsOpen W) :
    totalVariationOn W (φ ∘ w) ≤ L * totalVariationOn W w := by
  rw [totalVariationOn_eq_setLIntegral_enorm_fderiv (hφ.comp hw) hW,
    totalVariationOn_eq_setLIntegral_enorm_fderiv hw hW,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hw.ae_differentiableAt] with x hx
  simpa only [← ofReal_norm, ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal (norm_fderiv_comp_le hφ hx)

/-- The Lipschitz composition inequality on an open `W` with compact closure in `V`. -/
private theorem totalVariationOn_comp_le_of_isCompact_closure (hV : IsOpen V)
    (hu : LocallyIntegrableOn u V) (hφ : LipschitzWith L φ) (hW : IsOpen W)
    (hc : IsCompact (closure W)) (hsub : closure W ⊆ V) :
    totalVariationOn W (φ ∘ u) ≤ L * totalVariationOn V u := by
  obtain ⟨w, hw, hconv, hvar⟩ := exists_lipschitz_seq_of_isCompact_closure hV hu hc hsub
  have hli : ∀ k, LocallyIntegrableOn (φ ∘ w k) W := fun k ↦
    (hφ.continuous.comp (hw k).choose_spec.continuous).locallyIntegrable.locallyIntegrableOn _
  have hlim : TendstoLpLoc 1 volume W (fun k ↦ φ ∘ w k) (φ ∘ u) atTop := by
    intro A hAW hA
    have hm : ∀ k, AEStronglyMeasurable ((φ ∘ w k) - φ ∘ u) (volume.restrict A) := fun k ↦
      ((hφ.continuous.comp (hw k).choose_spec.continuous).aestronglyMeasurable.sub
        (hφ.continuous.comp_aestronglyMeasurable
          ((hu.mono_set (subset_closure.trans hsub)).aestronglyMeasurable.mono_set
            hAW)))
    simp_rw [eLpNorm_one_eq_lintegral_eNorm (hm _)]
    exact tendsto_lintegral_enorm_comp_sub hφ (hconv A hA (hAW.trans subset_closure))
  refine (weightedTV_le_liminf 1 _ _ hli
    (locallyIntegrableOn_comp_lipschitz (hu.mono_set (subset_closure.trans hsub)) hφ)
    hlim).trans (liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
  filter_upwards [hvar] with k hk
  exact (totalVariationOn_comp_le_of_lipschitz (hw k).choose_spec hφ hW).trans
    (by gcongr)

/-- **Lipschitz composition** (AFP Ch. 3, variation form). For `u ∈ L¹_loc(V)` on an open
`V` and an `L`-Lipschitz `φ : ℝ → ℝ`, `TV(φ ∘ u; V) ≤ L TV(u; V)`, finite or infinite. -/
theorem totalVariationOn_comp_le (hV : IsOpen V) (hu : LocallyIntegrableOn u V)
    (hφ : LipschitzWith L φ) : totalVariationOn V (φ ∘ u) ≤ L * totalVariationOn V u := by
  refine iSup₂_le fun ψ hψ ↦ ?_
  obtain ⟨hψ1, hψc, hψV, hψn⟩ := hψ
  obtain ⟨W, hW, hψW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure
    hψc.isCompact hV hψV
  rw [setIntegral_mul_divergence_eq_integral _ hψV]
  exact (ofReal_integral_mul_divergence_le_totalVariationOn ⟨hψ1, hψc, hψW, hψn⟩ _).trans
    (totalVariationOn_comp_le_of_isCompact_closure hV hu hφ hW hWc hWV)

/-- **Lipschitz composition, measure form.** For `u ∈ L¹_loc(U)` with locally finite variation
on the open `U` and an `L`-Lipschitz `φ : ℝ → ℝ`, `|D(φ ∘ u)| ≤ L |Du|` as measures. -/
theorem bvMeasure_comp_le (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) (hφ : LipschitzWith L φ) :
    bvMeasure U (φ ∘ u) ≤ L • bvMeasure U u := by
  have hφu : LocallyIntegrableOn (φ ∘ u) U := locallyIntegrableOn_comp_lipschitz hu hφ
  have hv' : HasLocallyFiniteVariation U (φ ∘ u) := by
    intro K hK hKU
    obtain ⟨V, hVo, hKV, hVU, hVfin⟩ := hv K hK hKU
    exact ⟨V, hVo, hKV, hVU, (totalVariationOn_comp_le hVo (hu.mono_set hVU) hφ).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hVfin)⟩
  refine measure_le_of_forall_isOpen_subset hU bvMeasure_compl
    (fun K hK hKU ↦ by
      rw [Measure.coe_nnreal_smul_apply]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (bvMeasure_lt_top_of_isCompact hK hKU))
    fun V hV hVU ↦ ?_
  rw [Measure.coe_nnreal_smul_apply, bvMeasure_apply_of_isOpen hU hφu hv' hV hVU,
    bvMeasure_apply_of_isOpen hU hu hv hV hVU]
  exact totalVariationOn_comp_le hV (hu.mono_set hVU) hφ

/-- A Lipschitz image of a function of locally finite variation has locally finite variation. -/
theorem HasLocallyFiniteVariation.comp_lipschitz (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) (hφ : LipschitzWith L φ) :
    HasLocallyFiniteVariation U (φ ∘ u) := by
  intro K hK hKU
  obtain ⟨V, hVo, hKV, hVU, hVfin⟩ := hv K hK hKU
  exact ⟨V, hVo, hKV, hVU, (totalVariationOn_comp_le hVo (hu.mono_set hVU) hφ).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hVfin)⟩

/-- A Lipschitz image of a locally integrable function is locally integrable. -/
theorem LocallyIntegrableOn.comp_lipschitz' (hu : LocallyIntegrableOn u U)
    (hφ : LipschitzWith L φ) : LocallyIntegrableOn (φ ∘ u) U :=
  locallyIntegrableOn_comp_lipschitz hu hφ

end Composition

/-! ### Representation by a density -/

section Density

variable {U : Set (Rn n)} {u : Rn n → ℝ} {G : Rn n → Rn n}

/-- **Representation by a density.** If `∫_U u div φ = -∫_U ⟪φ, G⟫` for every
`φ ∈ C^∞_c(U; ℝⁿ)`, with `G ∈ L¹_loc(U; ℝⁿ)` (that is, `Du = G ℒⁿ⌊U`), then
`(|G| ℒⁿ⌊U, ν)` is a pair for `u`, with `ν = -G / |G|` a.e. where `G ≠ 0` (outer-normal
convention, `Du = -ν |Du|`). -/
theorem exists_isBVPair_of_weakGradient (hU : IsOpen U) (hG : LocallyIntegrableOn G U)
    (h : ∀ φ, IsSmoothTestField U φ →
      ∫ x in U, u x * divergence φ x = -∫ x in U, ⟪φ x, G x⟫) :
    ∃ ν, IsBVPair U u ((volume.restrict U).withDensity fun x ↦ ‖G x‖ₑ) ν ∧
      ∀ᵐ x ∂volume.restrict U, G x ≠ 0 → ν x = -‖G x‖⁻¹ • G x := by
  set g := hG.aestronglyMeasurable.mk G with hg_def
  have hgm : Measurable g := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgG : G =ᵐ[volume.restrict U] g := hG.aestronglyMeasurable.ae_eq_mk
  have hfm : Measurable fun x ↦ ‖g x‖ₑ := hgm.eNorm
  have hμ : (volume.restrict U).withDensity (fun x ↦ ‖G x‖ₑ) =
      (volume.restrict U).withDensity (fun x ↦ ‖g x‖ₑ) :=
    withDensity_congr_ae (hgG.mono fun x hx ↦ by simp only [hx])
  refine ⟨fun x ↦ -‖g x‖⁻¹ • g x, ?_, ?_⟩
  swap
  · filter_upwards [hgG] with x hx _
    rw [hx]
  rw [hμ]
  refine ⟨?_, fun K hK hKU ↦ ?_, by fun_prop, ?_, fun φ hφ ↦ ?_⟩
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply' hU.measurableSet, compl_inter_self, measure_empty]
  · rw [withDensity_apply _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.2 hKU]
    have hint := (hG.integrableOn_compact_subset hKU hK).2
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hint
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU hgG] with x hx
    rw [hx]
  · refine (ae_withDensity_iff hfm).2 (ae_of_all _ fun x hx ↦ ?_)
    have hgx : g x ≠ 0 := fun h0 ↦ hx (by simp [h0])
    rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hgx)]
  · rw [integral_withDensity_eq_integral_toReal_smul hfm (ae_of_all _ fun _ ↦ eNorm_lt_top),
      h φ hφ, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hgG] with x hx
    rw [hx, toReal_eNorm, inner_smul_right, smul_eq_mul]
    rcases eq_or_ne (g x) 0 with h0 | h0
    · simp [h0]
    · field_simp [norm_ne_zero_iff.2 h0]

/-- **`|Du| = |G| ℒⁿ⌊U`** when `Du = G ℒⁿ⌊U` with `G ∈ L¹_loc(U; ℝⁿ)`. -/
theorem bvMeasure_eq_withDensity_of_weakGradient (hU : IsOpen U)
    (hG : LocallyIntegrableOn G U)
    (h : ∀ φ, IsSmoothTestField U φ →
      ∫ x in U, u x * divergence φ x = -∫ x in U, ⟪φ x, G x⟫) :
    bvMeasure U u = (volume.restrict U).withDensity fun x ↦ ‖G x‖ₑ :=
  (exists_isBVPair_of_weakGradient hU hG h).choose_spec.1.bvMeasure_eq hU

/-- **The polar vector of a weak gradient**: `bvNormal U u = -G / |G|` a.e. where `G ≠ 0`. -/
theorem bvNormal_ae_eq_of_weakGradient (hU : IsOpen U) (hG : LocallyIntegrableOn G U)
    (h : ∀ φ, IsSmoothTestField U φ →
      ∫ x in U, u x * divergence φ x = -∫ x in U, ⟪φ x, G x⟫) :
    ∀ᵐ x ∂volume.restrict U, G x ≠ 0 → bvNormal U u x = -‖G x‖⁻¹ • G x := by
  obtain ⟨ν, hp, hν⟩ := exists_isBVPair_of_weakGradient hU hG h
  have hae := (ae_withDensity_iff' hG.aestronglyMeasurable.eNorm).1 (hp.ae_eq_bvNormal hU)
  filter_upwards [hae, hν] with x h1 h2 hx
  rw [← h1 (by simpa using hx), h2 hx]

/-- The vector form of a weak gradient (`HasWeakGradient`): if `G` is a weak gradient of `u` on `U`
(`HasWeakGradient`, tested with scalar test functions and directions), then
`∫_U u div φ = -∫_U ⟪φ, G⟫` for every `φ ∈ C^∞_c(U; ℝⁿ)`. -/
theorem HasWeakGradient.integral_mul_divergence (h : HasWeakGradient U u G) {φ : Rn n → Rn n}
    (hφ : IsSmoothTestField U φ) :
    ∫ x in U, u x * divergence φ x = -∫ x in U, ⟪φ x, G x⟫ := by
  obtain ⟨hu, hG, hw⟩ := h
  set e : Fin n → Rn n := fun i ↦ EuclideanSpace.single i 1
  have hφi : ∀ i, IsTestFunction U (fun y ↦ φ y i) := fun i ↦
    ⟨(EuclideanSpace.proj i : Rn n →L[ℝ] ℝ).contDiff.comp hφ.1,
      hφ.2.1.comp_left (g := fun v : Rn n ↦ v i) rfl,
      (tsupport_comp_subset (g := fun v : Rn n ↦ v i) rfl φ).trans hφ.2.2⟩
  have hcomp : ∀ i, ContDiff ℝ 1 (fun y ↦ φ y i) := fun i ↦ (hφi i).1.of_le (by simp)
  have hdiv : ∀ x, u x * divergence φ x =
      ∑ i, u x * fderiv ℝ (fun y ↦ φ y i) x (e i) := by
    intro x
    rw [divergence_eq_sum_fderiv_coord (hφ.differentiable x), Finset.mul_sum]
  have hint1 : ∀ i, Integrable (fun x ↦ u x * fderiv ℝ (fun y ↦ φ y i) x (e i))
      (volume.restrict U) := by
    intro i
    have hc : Continuous fun x ↦ fderiv ℝ (fun y ↦ φ y i) x (e i) :=
      ((hcomp i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hK : IntegrableOn u (tsupport φ) := hu.integrableOn_compact_subset hφ.2.2 hφ.2.1
    refine (IntegrableOn.integrable_of_forall_notMem_eq_zero
      (hK.mul_continuousOn hc.continuousOn hφ.2.1) fun x hx ↦ ?_).integrableOn
    have : x ∉ tsupport (fun y ↦ φ y i) := fun h' ↦ hx
      ((tsupport_comp_subset (g := fun v : Rn n ↦ v i) rfl φ) h')
    simp [fderiv_of_notMem_tsupport ℝ this]
  have hint2 : ∀ i, Integrable (fun x ↦ ⟪G x, e i⟫ * φ x i) (volume.restrict U) := by
    intro i
    have hψ : Continuous (fun x ↦ φ x i • e i) := (hφi i).1.continuous.smul continuous_const
    have := (integrableOn_inner_of_locallyIntegrableOn (φ := fun x ↦ φ x i • e i) hG hψ
      (HasCompactSupport.smul_right (f' := fun _ ↦ e i) (hφi i).2.1)
      ((tsupport_smul_subset_left (fun y ↦ φ y i) (fun _ ↦ e i)).trans
        (hφi i).2.2)).integrableOn (s := U)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_left, mul_comm, real_inner_comm]
  simp_rw [hdiv]
  rw [integral_finsetSum _ fun i _ ↦ hint1 i]
  have hsum : ∀ x, ⟪φ x, G x⟫ = ∑ i, ⟪G x, e i⟫ * φ x i := by
    intro x
    simp [e, PiLp.inner_apply]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ ↦ hint2 i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hw _ (hφi i).1 (hφi i).2.1 (hφi i).2.2 (e i)

/-- **`|Du| = |G| ℒⁿ⌊U`** for a weak gradient `G` of `u` on `U`. -/
theorem bvMeasure_eq_withDensity_of_hasWeakGradient (hU : IsOpen U)
    (h : HasWeakGradient U u G) :
    bvMeasure U u = (volume.restrict U).withDensity fun x ↦ ‖G x‖ₑ :=
  bvMeasure_eq_withDensity_of_weakGradient hU h.2.1 fun _ hφ ↦ h.integral_mul_divergence hφ

end Density

/-! ### Domination from a functional bound -/

section Domination

/-- `ofReal (∫ |φ| dρ) ≤ ρ V` for `|φ| ≤ 1` vanishing off a measurable `V`. -/
private theorem ofReal_integral_norm_le {ρ : Measure (Rn n)} {V : Set (Rn n)}
    (hV : MeasurableSet V) {φ : Rn n → Rn n} (hφV : ∀ x ∉ V, φ x = 0) (hφ1 : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, ‖φ x‖ ∂ρ) ≤ ρ V := by
  refine (ofReal_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_indicator_one hV]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx, Pi.one_apply, eNorm_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hφ1 x)
  · simp [hφV x hx]

/-- `∫ |φ| dρ ≤ ρ(K) M` for `|φ| ≤ M` supported in a compact `K` with `ρ K < ∞`. -/
private theorem integral_norm_le_of_tsupport_subset {ρ : Measure (Rn n)} {K : Set (Rn n)}
    (hK : MeasurableSet K) (hρK : ρ K < ∞) {φ : Rn n → Rn n} (hφK : tsupport φ ⊆ K) {M : ℝ}
    (hM : ∀ x, ‖φ x‖ ≤ M) : ∫ x, ‖φ x‖ ∂ρ ≤ (ρ K).toReal * M := by
  have hind : Integrable (K.indicator fun _ ↦ M) ρ :=
    (integrable_indicator_iff hK).2 (integrableOn_const hρK.ne)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hind
    (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
  · by_cases hx : x ∈ K
    · simpa [indicator_of_mem hx] using hM x
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hφK h')]
  · rw [integral_indicator_const _ hK, smul_eq_mul, measureReal_def]

variable {U : Set (Rn n)} {L : (Rn n → Rn n) → ℝ} {μ ρ : Measure (Rn n)} {ν : Rn n → Rn n}

/-- **Domination of a Riesz pair, open-set form.** If `L φ ≤ ρ V` (in `ℝ≥0∞`) for every
`φ ∈ C^∞_c(V; ℝⁿ)` with `|φ| ≤ 1` and every open `V ⊆ U`, then `μ ≤ ρ`. -/
theorem IsRieszPair.measure_le_of_forall_le (h : IsRieszPair U L μ ν) (hU : IsOpen U)
    (hρ : ∀ K, IsCompact K → K ⊆ U → ρ K < ∞)
    (hL : ∀ V, IsOpen V → V ⊆ U → ∀ φ, IsSmoothTestField V φ → (∀ x, ‖φ x‖ ≤ 1) →
      ENNReal.ofReal (L φ) ≤ ρ V) : μ ≤ ρ :=
  measure_le_of_forall_isOpen_subset hU h.measure_compl hρ fun V hV hVU ↦ by
    rw [h.measure_eq_iSup hV hVU]
    exact iSup₂_le fun φ hφ ↦ iSup_le fun hφ1 ↦ hL V hV hVU φ hφ hφ1

/-- **Domination of a Riesz pair.** If `L φ ≤ ∫ |φ| dρ` for every `φ ∈ C^∞_c(U; ℝⁿ)`, with `ρ`
finite on compact subsets of the open `U`, then `μ ≤ ρ`. -/
theorem IsRieszPair.measure_le_of_functional_le (h : IsRieszPair U L μ ν) (hU : IsOpen U)
    (hρ : ∀ K, IsCompact K → K ⊆ U → ρ K < ∞)
    (hL : ∀ φ, IsSmoothTestField U φ → L φ ≤ ∫ x, ‖φ x‖ ∂ρ) : μ ≤ ρ :=
  h.measure_le_of_forall_le hU hρ fun _ hV hVU φ hφ hφ1 ↦
    (ENNReal.ofReal_le_ofReal (hL φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩)).trans
      (ofReal_integral_norm_le hV.measurableSet
        (fun _ hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hφ.2.2 h')) hφ1)

variable {u : Rn n → ℝ} {b : Rn n → Rn n}

/-- The functional `φ ↦ ∫_U u div φ + ∫_U ⟪φ, b⟫ = -⟨Du - b ℒⁿ, φ⟩` is order zero when it is
bounded by `∫ |φ| dρ`. -/
theorem isVecOrderZero_of_functional_le (hu : LocallyIntegrableOn u U)
    (hb : LocallyIntegrableOn b U) (hρ : ∀ K, IsCompact K → K ⊆ U → ρ K < ∞)
    (hbd : ∀ φ, IsSmoothTestField U φ →
      |(∫ x in U, u x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫| ≤ ∫ x, ‖φ x‖ ∂ρ) :
    IsVecOrderZero U
      (fun φ ↦ (∫ x in U, u x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫) where
  map_add φ ψ hφ hψ := by
    have hb' : ∫ x in U, ⟪(φ + ψ) x, b x⟫ =
        (∫ x in U, ⟪φ x, b x⟫) + ∫ x in U, ⟪ψ x, b x⟫ := by
      simp only [Pi.add_apply, inner_add_left]
      exact integral_add
        (integrableOn_inner_of_locallyIntegrableOn hb hφ.1.continuous hφ.2.1 hφ.2.2).integrableOn
        (integrableOn_inner_of_locallyIntegrableOn hb hψ.1.continuous hψ.2.1 hψ.2.2).integrableOn
    rw [setIntegral_mul_divergence_add hu hφ hψ, hb']
    ring
  map_smul c φ hφ := by
    simp only [Pi.smul_apply, real_inner_smul_left]
    rw [setIntegral_mul_divergence_smul c hφ, integral_const_mul]
    ring
  bound K hK hKU := ⟨(ρ K).toReal, fun φ hφ hφK M hM ↦ (hbd φ hφ).trans
    (integral_norm_le_of_tsupport_subset hK.measurableSet (hρ K hK hKU) hφK hM)⟩

/-- **Domination from a functional bound, vector form.** If
`|∫_U u div φ + ∫_U ⟪φ, b⟫| ≤ ∫ |φ| dρ` for every `φ ∈ C^∞_c(U; ℝⁿ)` (that is,
`|⟨Du - b ℒⁿ, φ⟩| ≤ ∫ |φ| dρ`), then the vector measure `Du - b ℒⁿ⌊U`, written as a Riesz pair
`(σ, τ)` of `φ ↦ -⟨Du - b ℒⁿ, φ⟩`, has variation `σ ≤ ρ`. -/
theorem exists_isRieszPair_le_of_functional_le (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hb : LocallyIntegrableOn b U) (hρ : ∀ K, IsCompact K → K ⊆ U → ρ K < ∞)
    (hbd : ∀ φ, IsSmoothTestField U φ →
      |(∫ x in U, u x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫| ≤ ∫ x, ‖φ x‖ ∂ρ) :
    ∃ σ τ, IsRieszPair U
      (fun φ ↦ (∫ x in U, u x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫) σ τ ∧ σ ≤ ρ := by
  obtain ⟨σ, τ, hσ⟩ := exists_isRieszPair hU (isVecOrderZero_of_functional_le hu hb hρ hbd)
  exact ⟨σ, τ, hσ, hσ.measure_le_of_functional_le hU hρ fun φ hφ ↦
    (le_abs_self _).trans (hbd φ hφ)⟩

/-- **Domination from a functional bound, measure form.** Under the bound
`|∫_U u div φ + ∫_U ⟪φ, b⟫| ≤ ∫ |φ| dρ`, `|Du| ≤ ρ + |b| ℒⁿ⌊U`. -/
theorem bvMeasure_le_add_withDensity_of_functional_le (hU : IsOpen U)
    (hb : LocallyIntegrableOn b U) (hρ : ∀ K, IsCompact K → K ⊆ U → ρ K < ∞)
    (hbd : ∀ φ, IsSmoothTestField U φ →
      |(∫ x in U, u x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫| ≤ ∫ x, ‖φ x‖ ∂ρ) :
    bvMeasure U u ≤ ρ + (volume.restrict U).withDensity fun x ↦ ‖b x‖ₑ := by
  by_cases h : ∃ μ ν, IsBVPair U u μ ν
  swap
  · rw [bvMeasure_of_not_exists h]; exact Measure.zero_le _
  have p := isBVPair_bvMeasure_of_exists h
  have hW : ∀ V, MeasurableSet V → V ⊆ U →
      (volume.restrict U).withDensity (fun x ↦ ‖b x‖ₑ) V = ∫⁻ x in V, ‖b x‖ₑ := by
    intro V hV hVU
    rw [withDensity_apply _ hV, Measure.restrict_restrict hV, inter_eq_left.2 hVU]
  refine p.isRieszPair.measure_le_of_forall_le hU (fun K hK hKU ↦ ?_)
    fun V hV hVU φ hφ hφ1 ↦ ?_
  · rw [FunLike.coe_add, Pi.add_apply, hW K hK.measurableSet hKU]
    exact ENNReal.add_lt_top.2 ⟨hρ K hK hKU, (hb.integrableOn_compact_subset hKU hK).2⟩
  have hφU : IsSmoothTestField U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have hφV : ∀ x ∉ V, φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦
    hx (hφ.2.2 h')
  have h1 : ∫ x in U, u x * divergence φ x ≤
      (∫ x, ‖φ x‖ ∂ρ) + |∫ x in U, ⟪φ x, b x⟫| := by
    have := (le_abs_self _).trans (hbd φ hφU)
    linarith [neg_abs_le (∫ x in U, ⟪φ x, b x⟫)]
  have h2 : ENNReal.ofReal |∫ x in U, ⟪φ x, b x⟫| ≤ ∫⁻ x in V, ‖b x‖ₑ := by
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_indicator hV.measurableSet]
    refine (setLIntegral_le_lintegral U _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hφ1 x)))
    · simp [hφV x hx]
  rw [FunLike.coe_add, Pi.add_apply, hW V hV.measurableSet hVU]
  exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans (add_le_add
    (ofReal_integral_norm_le hV.measurableSet hφV hφ1) h2))

/-- **Domination on null sets** (the form used for Ambrosio's closure theorem). Under the bound
`|∫_U u div φ + ∫_U ⟪φ, b⟫| ≤ ∫ |φ| dρ` for all `φ ∈ C^∞_c(U; ℝⁿ)`, with `b ∈ L¹_loc(U; ℝⁿ)` and
`ρ` finite on compact subsets of `U`, `|Du|(B) ≤ ρ(B)` for every Lebesgue-null `B`. -/
theorem bvMeasure_le_of_functional_le (hU : IsOpen U) (hb : LocallyIntegrableOn b U)
    (hρ : ∀ K, IsCompact K → K ⊆ U → ρ K < ∞)
    (hbd : ∀ φ, IsSmoothTestField U φ →
      |(∫ x in U, u x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫| ≤ ∫ x, ‖φ x‖ ∂ρ)
    {B : Set (Rn n)} (hB : volume B = 0) : bvMeasure U u B ≤ ρ B := by
  have hle := Measure.le_iff'.1 (bvMeasure_le_add_withDensity_of_functional_le hU hb hρ hbd) B
  have h0 : (volume.restrict U).withDensity (fun x ↦ ‖b x‖ₑ) B = 0 :=
    withDensity_absolutelyContinuous _ _
      (nonpos_iff_eq_zero.1 ((Measure.restrict_le_self B).trans hB.le))
  rwa [FunLike.coe_add, Pi.add_apply, h0, add_zero] at hle

end Domination

end GMTFoundations
