/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.BV.PairVariation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import GMTFoundations.BV.CoareaGeneral
import GMTFoundations.BV.MeasureCompare
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Lebesgue decomposition of the derivative measure

For `u` locally integrable with locally finite variation on an open `U ⊆ ℝⁿ`, write
`μ = bvMeasure U u = |Du|⌊U` and `ν = bvNormal U u` (so `Du = -ν μ`, outer-normal convention of
`Defs/BVMeasure.lean`). The Lebesgue decomposition of `μ` with respect to Lebesgue measure splits
`Du` into an absolutely continuous part with vector density

  `bvGrad U u = -(dμ/dℒⁿ) ν`

(for smooth `u` this is `∇u`, `bvGrad_ae_eq_of_weakGradient`) and the singular part
`bvSingular U u = μ.singularPart ℒⁿ` (AFP Ch. 3, `Du = Dᵃu + Dˢu`).

## Main definitions

* `bvGrad U u : ℝⁿ → ℝⁿ`: the density of the absolutely continuous part of `Du`.
* `bvSingular U u`: the singular part `|Dˢu| = |Du|.singularPart ℒⁿ`.

## Main results

* `bvMeasure_eq_withDensity_add_singularPart`:
  `|Du| = |bvGrad U u| ℒⁿ⌊U + bvSingular U u`, with `bvSingular U u ⟂ₘ ℒⁿ`
  (`bvSingular_mutuallySingular`).
* `integral_mul_divergence_eq_bvGrad_add_singular`: the distributional identity
  `∫_U u div φ = -∫_U ⟪φ, bvGrad U u⟫ + ∫ ⟪φ, ν⟫ d(bvSingular U u)` for every
  `φ ∈ C¹_c(U; ℝⁿ)`.
* `exists_bvSingular_carrier`: a Borel `ℒⁿ`-null set `Z ⊆ U` carrying `bvSingular U u`.
* `ae_enorm_bvGrad_eq_rnDeriv`, `setLIntegral_enorm_bvGrad_le`, `locallyIntegrableOn_bvGrad`,
  `integrable_bvGrad`: `|bvGrad U u| = dμ/dℒⁿ` and its integrability.
* `bvMeasure_eq_bvSingular_of_volume_eq_zero`: on Lebesgue-null sets `|Du| = |Dˢu|`.
* `bvGrad_ae_eq_of_weakGradient`: if `G ∈ L¹_loc(U; ℝⁿ)` is a weak gradient of `u`, then
  `bvGrad U u = G` a.e. on `U`.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Paths: `TauCeti/Analysis/BoundedVariation/LebesgueDecomposition.lean`,
  `TauCeti/MeasureTheory/Measure/Decomposition/Lebesgue.lean`
* Commit: f98bd9c3c208db35fc8f57a4d28b8c152fb83008
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Extent: the definition `acDerivativeDensity` (→ `bvGrad`, with Lebesgue measure on `ℝⁿ` as the
  reference measure instead of a measure on the subtype `Ω`, and with the sign of this library's
  outer-normal convention), and the proof plans of
  `withDensity_enorm_acDerivativeDensity_add_singularPart` (→
  `bvMeasure_eq_withDensity_add_singularPart`),
  `integral_divergenceCLM_mul_eq_neg_integral_inner_acDerivativeDensity_sub_singularPart` (→
  `integral_mul_divergence_eq_bvGrad_add_singular`, for `C¹_c` fields),
  `locallyIntegrable_acDerivativeDensity`, `integrable_acDerivativeDensity`; the lemmas
  `Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero`,
  `Measure.ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv` (→ private lemmas
  `ae_rnDeriv_eq_zero_of_measure_eq_zero`, `ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv`).
* Changes (W. M. Feldman, 2026-12): restated for `GMTFoundations.bvMeasure`/`bvNormal` on
  `EuclideanSpace ℝ (Fin n)` with Lebesgue measure and `Set` domains, namespace `TauCeti` →
  `GMTFoundations`, ported to Lean/Mathlib v4.36.0 for gmt-foundations;
  `exists_bvSingular_carrier`, `bvMeasure_eq_bvSingular_of_volume_eq_zero` and
  `bvGrad_ae_eq_of_weakGradient` are new.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, §3.9 (Def 3.91).
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, §6.1.
-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ} {U : Set (Rn n)} {u : Rn n → ℝ}

/-- The density of the absolutely continuous part of `Du` (AFP Ch. 3, `∇u`):
`bvGrad U u = -(d|Du|/dℒⁿ) ν` with `ν = bvNormal U u`. The sign makes `bvGrad U u = ∇u` for
smooth `u` (outer-normal convention `Du = -ν |Du|`; `bvGrad_ae_eq_of_weakGradient`). -/
def bvGrad (U : Set (Rn n)) (u : Rn n → ℝ) (x : Rn n) : Rn n :=
  -(((bvMeasure U u).rnDeriv volume x).toReal • bvNormal U u x)

/-- The singular part `|Dˢu| = |Du|.singularPart ℒⁿ` of the derivative measure (AFP Ch. 3). -/
def bvSingular (U : Set (Rn n)) (u : Rn n → ℝ) : Measure (Rn n) :=
  (bvMeasure U u).singularPart volume

/-! ### Two facts on Radon–Nikodym derivatives -/

section RNDeriv

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- On a `μ`-null set, `dμ/dν` vanishes `ν`-a.e. -/
private theorem ae_rnDeriv_eq_zero_of_measure_eq_zero {s : Set α} (hs : μ s = 0) :
    ∀ᵐ x ∂ν, x ∈ s → μ.rnDeriv ν x = 0 :=
  (ae_restrict_iff (Measure.measurable_rnDeriv μ ν (measurableSet_singleton 0))).1 <|
    (lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ ν)).1 <|
      le_antisymm ((Measure.setLIntegral_rnDeriv_le s).trans hs.le) zero_le

/-- For a `μ`-a.e. unit field `η`, `‖(dμ/dν).toReal • η‖ₑ = dμ/dν`, `ν`-a.e. -/
private theorem ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv [SigmaFinite μ] {η : α → Rn n}
    (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1) :
    (fun x ↦ ‖(μ.rnDeriv ν x).toReal • η x‖ₑ) =ᵐ[ν] μ.rnDeriv ν := by
  filter_upwards [ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := ν) (ae_iff.1 hη),
    Measure.rnDeriv_lt_top μ ν] with x hx hlt
  rw [eNorm_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
  by_cases h1 : ‖η x‖ = 1
  · simp [← ofReal_norm, h1]
  · simp [hx h1]

end RNDeriv

/-! ### The decomposition -/

/-- `|Du|` is σ-finite on an open `U` (it is concentrated on `U` and finite on compact subsets). -/
theorem sigmaFinite_bvMeasure (hU : IsOpen U) : SigmaFinite (bvMeasure U u) := by
  obtain ⟨W, -, hWc, hWU, -, hWun⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  let S : ℕ → Set (Rn n) := fun m ↦ closure (W m) ∪ Uᶜ
  refine ⟨⟨⟨S, fun _ ↦ trivial, fun m ↦ ?_, ?_⟩⟩⟩
  · refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact bvMeasure_lt_top_of_isCompact (hWc m) (hWU m)
    · rw [bvMeasure_compl]; exact ENNReal.zero_lt_top
  · refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ U
    · rw [← hWun] at hx
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨m, Or.inl (subset_closure hm)⟩
    · exact mem_iUnion.2 ⟨0, Or.inr hx⟩

/-- `bvNormal U u` is a unit vector `|Du|`-a.e. (no hypotheses: with no pair, `|Du| = 0`). -/
theorem ae_norm_bvNormal_eq_one : ∀ᵐ x ∂bvMeasure U u, ‖bvNormal U u x‖ = 1 := by
  by_cases h : ∃ μ ν, IsBVPair U u μ ν
  · exact (isBVPair_bvMeasure_of_exists h).norm_normal
  · rw [bvMeasure_of_not_exists h]; simp

/-- `bvGrad U u` is measurable. -/
theorem measurable_bvGrad : Measurable (bvGrad U u) := by
  have hν : Measurable (bvNormal U u) := by
    by_cases h : ∃ μ ν, IsBVPair U u μ ν
    · exact (isBVPair_bvMeasure_of_exists h).measurable_normal
    · rw [bvNormal, dite_eq_right h]; exact measurable_const
  exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal.smul hν).neg

/-- **`|bvGrad U u| = d|Du|/dℒⁿ`**, Lebesgue-a.e. -/
theorem ae_enorm_bvGrad_eq_rnDeriv (hU : IsOpen U) :
    (fun x ↦ ‖bvGrad U u x‖ₑ) =ᵐ[volume] (bvMeasure U u).rnDeriv volume := by
  have := sigmaFinite_bvMeasure (u := u) hU
  filter_upwards [ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv (ν := volume)
    (ae_norm_bvNormal_eq_one (U := U) (u := u))] with x hx
  rw [bvGrad, eNorm_neg, hx]

/-- `d|Du|/dℒⁿ` vanishes a.e. off `U`. -/
theorem ae_rnDeriv_bvMeasure_eq_zero_of_notMem :
    ∀ᵐ x, x ∉ U → (bvMeasure U u).rnDeriv volume x = 0 :=
  ae_rnDeriv_eq_zero_of_measure_eq_zero bvMeasure_compl

/-- `bvGrad U u` vanishes a.e. off `U`. -/
theorem ae_bvGrad_eq_zero_of_notMem : ∀ᵐ x, x ∉ U → bvGrad U u x = 0 := by
  filter_upwards [ae_rnDeriv_bvMeasure_eq_zero_of_notMem (U := U) (u := u)] with x hx hxU
  simp [bvGrad, hx hxU]

/-- `volume.withDensity (d|Du|/dℒⁿ)` is concentrated on `U`. -/
private theorem withDensity_rnDeriv_eq_restrict (hU : IsOpen U) :
    volume.withDensity ((bvMeasure U u).rnDeriv volume) =
      (volume.restrict U).withDensity fun x ↦ ‖bvGrad U u x‖ₑ := by
  have hnull : volume.withDensity ((bvMeasure U u).rnDeriv volume) Uᶜ = 0 :=
    le_antisymm ((Measure.withDensity_rnDeriv_le _ _ Uᶜ).trans bvMeasure_compl.le) zero_le
  rw [← Measure.restrict_eq_self_of_ae_mem (μ := volume.withDensity _) (s := U)
    (by rwa [ae_iff, show {a | a ∉ U} = Uᶜ from rfl]), restrict_withDensity hU.measurableSet]
  exact withDensity_congr_ae (ae_restrict_of_ae (ae_enorm_bvGrad_eq_rnDeriv hU).symm)

/-- **Lebesgue decomposition of `|Du|`** (AFP Ch. 3): on an open `U`,
`|Du| = |bvGrad U u| ℒⁿ⌊U + |Dˢu|` with `|Dˢu| = bvSingular U u ⟂ₘ ℒⁿ`. -/
theorem bvMeasure_eq_withDensity_add_singularPart (hU : IsOpen U) :
    bvMeasure U u = (volume.restrict U).withDensity (fun x ↦ ‖bvGrad U u x‖ₑ) +
      bvSingular U u := by
  have := sigmaFinite_bvMeasure (u := u) hU
  rw [← withDensity_rnDeriv_eq_restrict hU, add_comm, bvSingular]
  exact Measure.haveLebesgueDecomposition_add _ _

/-- The singular part is singular with respect to Lebesgue measure. -/
theorem bvSingular_mutuallySingular : bvSingular U u ⟂ₘ volume :=
  Measure.mutuallySingular_singularPart _ _

/-- `|Dˢu| ≤ |Du|`. -/
theorem bvSingular_le : bvSingular U u ≤ bvMeasure U u :=
  Measure.singularPart_le _ _

/-- `|Dˢu|` is concentrated on `U`. -/
theorem bvSingular_compl : bvSingular U u Uᶜ = 0 :=
  le_antisymm ((bvSingular_le Uᶜ).trans bvMeasure_compl.le) zero_le

/-- The absolutely continuous part is at most `|Du|`. -/
theorem withDensity_enorm_bvGrad_le (hU : IsOpen U) :
    (volume.restrict U).withDensity (fun x ↦ ‖bvGrad U u x‖ₑ) ≤ bvMeasure U u := by
  rw [← withDensity_rnDeriv_eq_restrict hU]
  exact Measure.withDensity_rnDeriv_le _ _

/-- **A null carrier of the singular part.** There is a Borel `ℒⁿ`-null `Z ⊆ U` with
`|Dˢu|(Zᶜ) = 0`. -/
theorem exists_bvSingular_carrier (hU : IsOpen U) :
    ∃ Z, MeasurableSet Z ∧ Z ⊆ U ∧ volume Z = 0 ∧ bvSingular U u Zᶜ = 0 := by
  obtain ⟨s, hs, hμs, hvs⟩ := (bvSingular_mutuallySingular (U := U) (u := u))
  refine ⟨sᶜ ∩ U, hs.compl.inter hU.measurableSet, inter_subset_right,
    measure_mono_null inter_subset_left hvs, ?_⟩
  rw [compl_inter, compl_compl]
  exact measure_union_null hμs bvSingular_compl

/-- **On Lebesgue-null sets `|Du| = |Dˢu|`.** -/
theorem bvMeasure_eq_bvSingular_of_volume_eq_zero (hU : IsOpen U) {B : Set (Rn n)}
    (hB : volume B = 0) : bvMeasure U u B = bvSingular U u B := by
  conv_lhs => rw [bvMeasure_eq_withDensity_add_singularPart hU]
  rw [add_apply, withDensity_absolutelyContinuous _ _
    (Measure.restrict_le_self.absolutelyContinuous hB), zero_add]

/-- `∫⁻_s |bvGrad U u| ≤ |Du|(s)` for every set `s`. -/
theorem setLIntegral_enorm_bvGrad_le (hU : IsOpen U) (s : Set (Rn n)) :
    ∫⁻ x in s, ‖bvGrad U u x‖ₑ ≤ bvMeasure U u s := by
  rw [lintegral_congr_ae (ae_restrict_of_ae (ae_enorm_bvGrad_eq_rnDeriv hU))]
  exact Measure.setLIntegral_rnDeriv_le s

/-- `bvGrad U u ∈ L¹_loc(U; ℝⁿ)`. -/
theorem locallyIntegrableOn_bvGrad (hU : IsOpen U) : LocallyIntegrableOn (bvGrad U u) U := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK ↦ ?_
  refine ⟨measurable_bvGrad.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (setLIntegral_enorm_bvGrad_le hU K).trans_lt (bvMeasure_lt_top_of_isCompact hK hKU)

/-- If `|Du|(U) < ∞` then `bvGrad U u ∈ L¹(ℝⁿ; ℝⁿ)`. -/
theorem integrable_bvGrad (hU : IsOpen U) (hfin : bvMeasure U u U ≠ ∞) :
    Integrable (bvGrad U u) := by
  refine ⟨measurable_bvGrad.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← setLIntegral_univ]
  refine (setLIntegral_enorm_bvGrad_le hU univ).trans_lt ?_
  rw [← union_compl_self U]
  exact (measure_union_le _ _).trans_lt (by rw [bvMeasure_compl, add_zero]; exact hfin.lt_top)

/-! ### The distributional identity -/

/-- **The Lebesgue decomposition of `Du`** (AFP Ch. 3): for `u ∈ L¹_loc(U)` with locally finite
variation on the open `U` and every `φ ∈ C¹_c(U; ℝⁿ)`,
`∫_U u div φ = -∫_U ⟪φ, bvGrad U u⟫ + ∫ ⟪φ, ν⟫ d|Dˢu|`, that is
`Du = bvGrad U u · ℒⁿ⌊U - ν |Dˢu|`. -/
theorem integral_mul_divergence_eq_bvGrad_add_singular (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {φ : Rn n → Rn n}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x in U, u x * divergence φ x =
      -(∫ x in U, ⟪φ x, bvGrad U u x⟫) + ∫ x, ⟪φ x, bvNormal U u x⟫ ∂bvSingular U u := by
  have := sigmaFinite_bvMeasure (u := u) hU
  have hp := isBVPair_bvMeasure hU hu hv
  set μ := bvMeasure U u
  have hint : Integrable (fun x ↦ ⟪φ x, bvNormal U u x⟫) μ :=
    hp.integrable_inner hφ.continuous hφc hφU
  have hdec : μ = volume.withDensity (μ.rnDeriv volume) + μ.singularPart volume := by
    rw [add_comm]; exact Measure.haveLebesgueDecomposition_add _ _
  rw [hp.integral_mul_divergence_of_contDiff hU hu hφ hφc hφU]
  conv_lhs => rw [hdec]
  rw [integral_add_measure (hint.mono_measure (Measure.withDensity_rnDeriv_le _ _))
    (hint.mono_measure (Measure.singularPart_le _ _)),
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _)]
  congr 1
  have hφ0 : ∀ x, x ∉ U → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφU h)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hφ0 x hx],
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [bvGrad, inner_smul_right, μ]

/-! ### Weak gradients -/

/-- **Sobolev functions.** If `G ∈ L¹_loc(U; ℝⁿ)` satisfies `∫_U u div φ = -∫_U ⟪φ, G⟫` for
every `φ ∈ C^∞_c(U; ℝⁿ)`, then `bvGrad U u = G` a.e. on `U` (and `|Dˢu| = 0`,
`bvMeasure_eq_withDensity_of_weakGradient`). -/
theorem bvGrad_ae_eq_of_weakGradient (hU : IsOpen U) {G : Rn n → Rn n}
    (hG : LocallyIntegrableOn G U)
    (h : ∀ φ, IsSmoothTestField U φ →
      ∫ x in U, u x * divergence φ x = -∫ x in U, ⟪φ x, G x⟫) :
    bvGrad U u =ᵐ[volume.restrict U] G := by
  have hμ := bvMeasure_eq_withDensity_of_weakGradient hU hG h
  have hGm : AEMeasurable (U.indicator fun x ↦ ‖G x‖ₑ) volume :=
    (aemeasurable_indicator_iff hU.measurableSet).2 hG.aestronglyMeasurable.eNorm
  have hrn : (bvMeasure U u).rnDeriv volume =ᵐ[volume] U.indicator fun x ↦ ‖G x‖ₑ := by
    rw [hμ, ← withDensity_indicator hU.measurableSet]
    exact Measure.rnDeriv_withDensity₀ _ hGm
  filter_upwards [ae_restrict_of_ae hrn, bvNormal_ae_eq_of_weakGradient hU hG h,
    ae_restrict_mem hU.measurableSet] with x hx hν hxU
  rw [indicator_of_mem hxU] at hx
  by_cases hG0 : G x = 0
  · simp [bvGrad, hx, hG0]
  · rw [bvGrad, hx, hν hG0, toReal_eNorm, smul_smul, mul_neg, neg_smul, neg_neg,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hG0), one_smul]

end GMTFoundations
