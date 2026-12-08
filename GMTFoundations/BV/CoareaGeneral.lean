/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.BV.Coarea
public import GMTFoundations.Perimeter.Mollify
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import GMTFoundations.BV.CountableTests
import GMTFoundations.BV.TotalVariation
import GMTFoundations.Sobolev.WeakL2
import GMTFoundations.Sobolev.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The coarea formula for locally integrable functions

For an open set `Ω ⊆ ℝᵈ` and `u` locally integrable on `Ω` (Fleming–Rishel; Evans–Gariepy,
Thm 5.9; Ambrosio–Fusco–Pallara, Thm 3.40)
`TV(u; Ω) = ∫_ℝ P({u > t}; Ω) dt`, where `P(E; Ω) = totalVariationOn Ω (E.indicator 1)` and
`TV(u; Ω) = totalVariationOn Ω u`, both sides finite or infinite. The Lipschitz case is
`GMTFoundations/BV/Coarea.lean`.

* `≤` (layer cake): `∫ u div ψ = ∫_ℝ ∫_{u > t} div ψ dt dx` (signed layer cake, Fubini, and
  `∫ div ψ = 0`), then the supremum over the admissible fields `ψ`.
* `≥`: for `Ω'` open with `closure Ω'` a compact subset of `Ω`, mollify the localization of `u`;
  the mollifications `wₙ` are `C_c^∞`, hence Lipschitz, with `TV(wₙ; Ω') ≤ TV(u; Ω)` eventually
  (a Fubini/translation argument on the test fields), so the Lipschitz coarea formula applies to
  them. Since `∫_ℝ |{wₙ > t} Δ {u > t} ∩ A| dt = ∫_A |wₙ - u|`, a subsequence has
  `L¹_loc`-convergent superlevel sets at a.e. level; lower semicontinuity
  (`weightedTV_le_liminf`) and Fatou give `∫_ℝ P({u > t}; Ω') dt ≤ TV(u; Ω)`. Finally exhaust
  `Ω` by such `Ω'` (inner continuity of `TV(u; ·)` and monotone convergence).
* Measurability of `t ↦ P({u > t}; Ω)` comes from the countable family of test fields computing
  the variation (`exists_countable_totalVariationOn_eq_iSup`), applied on the bounded pieces
  `Ω ∩ B_j`; no lower-semicontinuity argument is needed.

## Main results

* `GMTFoundations.totalVariationOn_eq_lintegral_totalVariationOn_superlevel`: the coarea
  formula `TV(u; Ω) = ∫⁻ t, TV({y | t < u y}.indicator 1; Ω)` for `u` locally integrable on the
  open set `Ω`.
* `GMTFoundations.aemeasurable_totalVariationOn_superlevel`: `t ↦ TV({u > t}.indicator 1; Ω)` is
  a.e. measurable for `u` a.e. measurable on the open set `Ω`.
* `GMTFoundations.totalVariationOn_le_lintegral_totalVariationOn_of_locallyIntegrableOn`: the
  layer-cake inequality `TV(u; Ω) ≤ ∫⁻ t, P({u > t}; Ω)`.
* `GMTFoundations.lintegral_totalVariationOn_le_of_isCompact_closure`: the reverse inequality on
  an open `Ω'` with compact closure in `Ω`.
* `GMTFoundations.totalVariationOn_mollify_le`: mollification does not increase the variation.
* `GMTFoundations.totalVariationOn_iUnion_of_directed`,
  `GMTFoundations.totalVariationOn_congr_ae_restrict`: inner continuity and locality of
  `totalVariationOn`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, §5.5, Theorem 5.9.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Theorem 3.40.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Paths: `TauCeti/Analysis/BoundedVariation/Coarea.lean`,
  `TauCeti/Analysis/BoundedVariation/Convolution.lean`,
  `TauCeti/Analysis/BoundedVariation/TotalVariation.lean`,
  `TauCeti/Analysis/Convolution/Basic.lean`, `TauCeti/MeasureTheory/Integral/LayerCake.lean`,
  `TauCeti/MeasureTheory/Integral/Lebesgue/Subsequence.lean`
* Commit: f98bd9c3c208db35fc8f57a4d28b8c152fb83008
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Extent: the proof architecture of the coarea formula and these upstream declarations, restated
  for this library's `totalVariationOn` on `EuclideanSpace ℝ (Fin d)` with Lebesgue measure,
  `Set` domains and `C¹_c` test fields (upstream: Haar measure, `Opens` domains, test functions):
  - `totalVariationOn_eq_lintegral_perimeter`,
    `lintegral_perimeter_le_of_isCompact_closure`,
    `integral_divergenceCLM_mul_eq_integral_integral_indicator`,
    `integrable_mul_indicator_Iio_sub_indicator_Iio_zero` and
    `totalVariationOn_le_lintegral_perimeter` (Coarea) →
    `totalVariationOn_eq_lintegral_totalVariationOn_superlevel`,
    `lintegral_totalVariationOn_le_of_isCompact_closure`,
    `integral_mul_divergence_eq_integral_integral_indicator`,
    `integrable_divergence_mul_indicator`,
    `totalVariationOn_le_lintegral_totalVariationOn_of_locallyIntegrableOn`. Changed: the
    Lipschitz approximants are `C_c^∞` (hence globally Lipschitz) so this library's Lipschitz coarea
    formula applies; open sets are `Set`s with compact-closure exhaustions built by hand.
  - `measurable_perimeter_setOf_lt` (Coarea) → `aemeasurable_totalVariationOn_superlevel`.
    Changed: a different proof (the countable family of test fields instead of lower
    semicontinuity in the level), a.e. measurability only.
  - `exists_mollifier_seq_of_isCompact_closure`, `totalVariationOn_convolution_le`
    (Convolution), `integral_mul_convolution_eq_integral_mul_integral_comp_sub`
    (Convolution/Basic) → `exists_lipschitz_seq_of_isCompact_closure`,
    `totalVariationOn_mollify_le`, `integral_mul_mollify`. Changed: mollification `mollify`
    of this library; integrable `u` and the translation of test fields.
  - `totalVariationOn_congr_ae`, `totalVariationOn_iSup` (TotalVariation) →
    `totalVariationOn_congr_ae_restrict`, `totalVariationOn_iUnion_of_directed`. Changed: the
    cover by directed open `Set`s.
  - `lintegral_enorm_sub_eq_lintegral_measure_symmDiff(_setOf_lt)`,
    `exists_strictMono_ae_tendsto_measure_symmDiff_setOf_lt` (LayerCake),
    `exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral` (Subsequence) →
    `lintegral_measure_symmDiff_setOf_lt`,
    `exists_strictMono_ae_tendsto_measure_symmDiff_setOf_lt`. Changed: measurable functions
    only, one Fubini computation, and a direct Borel–Cantelli-type subsequence.
  - `integrable_indicator_Iio_sub_indicator_Iio_zero`,
    `integral_indicator_Iio_sub_indicator_Iio_zero` (LayerCake) → the lemmas of the same name here.
* Changes (W. M. Feldman, 2026-12): restated for `GMTFoundations.totalVariationOn`, namespace
  `TauCeti` → `GMTFoundations`, ported to Lean/Mathlib v4.36.0 for gmt-foundations, proofs
  rewritten as described above.
-/

public section

open Set Filter Topology MeasureTheory Metric
open ContinuousLinearMap (lsmul)
open scoped ENNReal NNReal Convolution ContDiff symmDiff

namespace GMTFoundations

variable {d : ℕ}

/-! ### Locality and inner continuity of the total variation -/

/-- **Locality.** `TV(u; V)` only depends on `u` almost everywhere on `V`. -/
theorem totalVariationOn_congr_ae_restrict {V : Set (E d)} {f g : E d → ℝ}
    (hfg : f =ᵐ[volume.restrict V] g) : totalVariationOn V f = totalVariationOn V g := by
  unfold totalVariationOn weightedTV
  congr 1
  ext ψ
  congr 1
  ext _
  congr 1
  exact integral_congr_ae (hfg.mono fun y hy ↦ by simp only [hy])

/-- An admissible field with support in `W` bounds the pairing with `u` by `TV(u; W)`. -/
theorem ofReal_integral_mul_divergence_le_totalVariationOn_of_tsupport_subset {W : Set (E d)}
    {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψW : tsupport ψ ⊆ W)
    (hψn : ∀ x, ‖ψ x‖ ≤ 1) (u : E d → ℝ) :
    ENNReal.ofReal (∫ x, u x * divergence ψ x) ≤ totalVariationOn W u :=
  ofReal_integral_mul_divergence_le_totalVariationOn ⟨hψ, hψc, hψW, hψn⟩ u

/-- **Inner continuity in the open set.** For a directed family of open sets,
`TV(u; ⋃ Vᵢ) = ⨆ TV(u; Vᵢ)`. -/
theorem totalVariationOn_iUnion_of_directed {ι : Type*} [Nonempty ι] {V : ι → Set (E d)}
    (hV : ∀ i, IsOpen (V i)) (hdir : Directed (· ⊆ ·) V) (u : E d → ℝ) :
    totalVariationOn (⋃ i, V i) u = ⨆ i, totalVariationOn (V i) u := by
  refine le_antisymm (iSup₂_le fun ψ hψ ↦ ?_)
    (iSup_le fun i ↦ totalVariationOn_mono (subset_iUnion V i) u)
  obtain ⟨hψ1, hψc, hψV, hψn⟩ := hψ
  obtain ⟨i, hi⟩ := hψc.isCompact.elim_directed_cover V hV hψV hdir
  rw [setIntegral_mul_divergence_eq_integral u hψV]
  refine le_iSup_of_le i ?_
  exact ofReal_integral_mul_divergence_le_totalVariationOn_of_tsupport_subset hψ1 hψc hi hψn u

/-! ### The layer-cake inequality for locally integrable functions -/

section LayerCake

lemma indicator_Iio_sub_indicator_Iio_zero (a t : ℝ) :
    (Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t =
      (Ico 0 a).indicator 1 t - (Ico a 0).indicator 1 t := by
  by_cases h1 : t < a <;> by_cases h2 : t < 0 <;> by_cases h3 : 0 ≤ t <;>
    by_cases h4 : a ≤ t <;> simp [h1, h2, h3, h4] <;> linarith

lemma integrable_indicator_Ico_one (a b : ℝ) : Integrable ((Ico a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))

lemma integrable_indicator_Iio_sub_indicator_Iio_zero (a : ℝ) :
    Integrable (fun t ↦ (Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) := by
  simp_rw [indicator_Iio_sub_indicator_Iio_zero]
  exact (integrable_indicator_Ico_one 0 a).sub (integrable_indicator_Ico_one a 0)

lemma integral_indicator_Iio_sub_indicator_Iio_zero (a : ℝ) :
    ∫ t, ((Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) = a := by
  simp_rw [indicator_Iio_sub_indicator_Iio_zero]
  refine (integral_sub (integrable_indicator_Ico_one 0 a)
    (integrable_indicator_Ico_one a 0)).trans ?_
  rw [integral_indicator_one measurableSet_Ico, integral_indicator_one measurableSet_Ico]
  simp only [Real.volume_real_Ico, sub_zero, zero_sub]
  rcases le_total 0 a with h | h
  · simp [h]
  · simp [h]

lemma integral_norm_indicator_Iio_sub_indicator_Iio_zero (a : ℝ) :
    ∫ t, ‖(Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t‖ = |a| := by
  have h : (fun t ↦ ‖(Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t‖) =
      (Ico 0 a).indicator 1 + (Ico a 0).indicator 1 := by
    ext t
    by_cases h1 : t < a <;> by_cases h2 : t < 0 <;> by_cases h3 : 0 ≤ t <;>
      by_cases h4 : a ≤ t <;> simp [h1, h2, h3, h4] <;> linarith
  rw [h]
  refine (integral_add (integrable_indicator_Ico_one 0 a)
    (integrable_indicator_Ico_one a 0)).trans ?_
  rw [integral_indicator_one measurableSet_Ico, integral_indicator_one measurableSet_Ico]
  simp only [Real.volume_real_Ico]
  rcases le_total 0 a with h | h
  · simp [h, abs_of_nonneg]
  · simp [h, abs_of_nonpos]

private lemma integrable_divergence' {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) : Integrable (divergence ψ) :=
  (continuous_divergence hψ).integrable_of_hasCompactSupport
    (hψc.mono' (subset_closure.trans (tsupport_divergence_subset ψ)))

/-- The signed layer-cake integrand `(x, t) ↦ div ψ(x) (1_{t < u x} - 1_{t < 0})` is integrable
for measurable `u` integrable on the support of `ψ`. -/
private lemma integrable_divergence_mul_indicator {u : E d → ℝ} (hum : Measurable u)
    {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hu : IntegrableOn u (tsupport ψ)) :
    Integrable (fun p : E d × ℝ ↦ divergence ψ p.1 *
      ((Iio (u p.1)).indicator (1 : ℝ → ℝ) p.2 - (Iio 0).indicator 1 p.2))
      (volume.prod volume) := by
  have hS : MeasurableSet {p : E d × ℝ | p.2 < u p.1} :=
    measurableSet_lt measurable_snd (hum.comp measurable_fst)
  have hm : AEStronglyMeasurable (fun p : E d × ℝ ↦ divergence ψ p.1 *
      ((Iio (u p.1)).indicator (1 : ℝ → ℝ) p.2 - (Iio 0).indicator 1 p.2))
      (volume.prod volume) := by
    refine ((continuous_divergence hψ).measurable.comp measurable_fst).aestronglyMeasurable.mul ?_
    refine AEStronglyMeasurable.sub ?_ ?_
    · have : (fun p : E d × ℝ ↦ (Iio (u p.1)).indicator (1 : ℝ → ℝ) p.2) =
          {p : E d × ℝ | p.2 < u p.1}.indicator 1 := by
        funext p
        simp [indicator_apply]
      rw [this]
      exact (measurable_one.indicator hS).aestronglyMeasurable
    · exact ((measurable_one.indicator measurableSet_Iio).comp measurable_snd).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · exact (integrable_indicator_Iio_sub_indicator_Iio_zero (u x)).const_mul (divergence ψ x)
  simp_rw [norm_mul, integral_const_mul, integral_norm_indicator_Iio_sub_indicator_Iio_zero]
  have hdiv := integrable_divergence' hψ hψc
  have h0 : ∀ x ∉ tsupport ψ, ‖divergence ψ x‖ * |u x| = 0 := fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_divergence_subset ψ h)]
  obtain ⟨C, hC⟩ := (continuous_divergence hψ).bounded_above_of_compact_support
    (hψc.mono' (subset_closure.trans (tsupport_divergence_subset ψ)))
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport ψ) ?_ h0
  refine Integrable.mono' (hu.norm.const_mul C) ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact ((continuous_divergence hψ).measurable.norm.mul hum.norm).aestronglyMeasurable
  · simp only [norm_mul, Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
private lemma integral_signed_eq {u : E d → ℝ} (hum : Measurable u) {ψ : E d → E d}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (t : ℝ) :
    ∫ x, divergence ψ x * ((Iio (u x)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) =
      ∫ x, {x | t < u x}.indicator 1 x * divergence ψ x := by
  have hdiv := integrable_divergence' hψ hψc
  have hA : Integrable (fun x ↦ divergence ψ x * {x | t < u x}.indicator 1 x) := by
    refine hdiv.mul_bdd (c := 1) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (measurable_one.indicator
        (measurableSet_lt measurable_const hum)).aestronglyMeasurable
    · by_cases hx : t < u x <;> simp [hx]
  have hI : ∀ x, (Iio (u x)).indicator (1 : ℝ → ℝ) t = {x | t < u x}.indicator 1 x := fun x ↦ by
    simp [indicator_apply]
  simp only [hI, mul_sub]
  rw [integral_sub hA (hdiv.mul_const _), integral_mul_const,
    integral_divergence_eq_zero hψ hψc, zero_mul, sub_zero]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- **Layer-cake formula for the pairing.** For measurable `u` integrable on the support of
`ψ ∈ C¹_c`: `∫ u div ψ = ∫_ℝ ∫_{u > t} div ψ dt`. -/
theorem integral_mul_divergence_eq_integral_integral_indicator {u : E d → ℝ}
    (hum : Measurable u) {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hu : IntegrableOn u (tsupport ψ)) :
    ∫ x, u x * divergence ψ x = ∫ t, ∫ x, {x | t < u x}.indicator 1 x * divergence ψ x := by
  have hG := integrable_divergence_mul_indicator hum hψ hψc hu
  calc ∫ x, u x * divergence ψ x
      = ∫ x, ∫ t, divergence ψ x *
          ((Iio (u x)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [integral_const_mul, integral_indicator_Iio_sub_indicator_Iio_zero, mul_comm]
    _ = ∫ t, ∫ x, divergence ψ x *
          ((Iio (u x)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) :=
        integral_integral_swap (f := fun x t ↦ divergence ψ x *
          ((Iio (u x)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t)) hG
    _ = _ := integral_congr_ae (Eventually.of_forall fun t ↦ integral_signed_eq hum hψ hψc t)

/-- **Layer-cake inequality for locally integrable functions**:
`TV(u; Ω) ≤ ∫_ℝ P({u > t}; Ω) dt`, for measurable `u` locally integrable on `Ω`. -/
theorem totalVariationOn_le_lintegral_totalVariationOn_of_locallyIntegrableOn {u : E d → ℝ}
    (hum : Measurable u) {Ω : Set (E d)} (hu : LocallyIntegrableOn u Ω) :
    totalVariationOn Ω u ≤ ∫⁻ t, totalVariationOn Ω ({x | t < u x}.indicator 1) := by
  refine iSup₂_le fun ψ hψ ↦ ?_
  obtain ⟨hψ1, hψc, hψΩ, hψn⟩ := hψ
  rw [setIntegral_mul_divergence_eq_integral u hψΩ]
  have huK : IntegrableOn u (tsupport ψ) := hu.integrableOn_compact_subset hψΩ hψc
  rw [integral_mul_divergence_eq_integral_integral_indicator hum hψ1 hψc huK]
  have hG := integrable_divergence_mul_indicator hum hψ1 hψc huK
  have hint : Integrable (fun t ↦ ∫ x, {x | t < u x}.indicator 1 x * divergence ψ x) :=
    hG.integral_prod_right.congr (Eventually.of_forall fun t ↦ integral_signed_eq hum hψ1 hψc t)
  refine (ofReal_integral_le_lintegral_ofReal hint).trans (lintegral_mono fun t ↦ ?_)
  exact ofReal_integral_mul_divergence_le_totalVariationOn ⟨hψ1, hψc, hψΩ, hψn⟩ _

end LayerCake

/-! ### Superlevel sets along an `L¹`-convergent sequence -/

section SymmDiff

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
private lemma mem_symmDiff_setOf_lt_iff (f g : α → ℝ) (x : α) (t : ℝ) :
    x ∈ {x | t < f x} ∆ {x | t < g x} ↔ t ∈ Ico (min (f x) (g x)) (max (f x) (g x)) := by
  simp only [mem_symmDiff, mem_ofPred_eq, mem_Ico, not_lt]
  rcases le_total (f x) (g x) with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨h2, h1⟩
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h2, h1⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h2, h1⟩

/-- **The area between two graphs.** For measurable `f, g` and an s-finite measure `m`,
`∫_ℝ m({f > t} Δ {g > t}) dt = ∫ |f - g| dm`. -/
theorem lintegral_measure_symmDiff_setOf_lt (m : Measure α) [SFinite m] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ t, m ({x | t < f x} ∆ {x | t < g x}) = ∫⁻ x, ‖f x - g x‖ₑ ∂m := by
  set F : Set (α × ℝ) := {q | q.2 ∈ Ico (min (f q.1) (g q.1)) (max (f q.1) (g q.1))} with hF
  have hFm : MeasurableSet F :=
    (measurableSet_le ((hf.comp measurable_fst).min (hg.comp measurable_fst)) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hf.comp measurable_fst).max (hg.comp measurable_fst)))
  have h1 : ∀ t, m ({x | t < f x} ∆ {x | t < g x}) = ∫⁻ x, F.indicator 1 (x, t) ∂m := by
    intro t
    have : (fun x ↦ F.indicator (1 : α × ℝ → ℝ≥0∞) (x, t)) =
        ({x | t < f x} ∆ {x | t < g x}).indicator 1 := by
      funext x
      have hmem : (x, t) ∈ F ↔ x ∈ {x | t < f x} ∆ {x | t < g x} :=
        (mem_symmDiff_setOf_lt_iff f g x t).symm
      by_cases hx : x ∈ {x | t < f x} ∆ {x | t < g x}
      · simp [hmem.2 hx, hx]
      · simp [hx, mt hmem.1 hx]
    rw [this, lintegral_indicator_one
      ((measurableSet_lt measurable_const hf).symmDiff (measurableSet_lt measurable_const hg))]
  have h2 : ∀ x, ∫⁻ t, F.indicator (1 : α × ℝ → ℝ≥0∞) (x, t) = ‖f x - g x‖ₑ := by
    intro x
    have : (fun t ↦ F.indicator (1 : α × ℝ → ℝ≥0∞) (x, t)) =
        (Ico (min (f x) (g x)) (max (f x) (g x))).indicator 1 := by
      funext t
      have hmem : (x, t) ∈ F ↔ t ∈ Ico (min (f x) (g x)) (max (f x) (g x)) := Iff.rfl
      by_cases ht : t ∈ Ico (min (f x) (g x)) (max (f x) (g x))
      · simp [hmem.2 ht, ht]
      · simp [ht, mt hmem.1 ht]
    rw [this, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, max_sub_min_eq_abs,
      abs_sub_comm, Real.eNorm_eq_ofReal_abs]
  simp_rw [h1, ← h2]
  exact lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := m)
    (f := fun t x ↦ F.indicator (1 : α × ℝ → ℝ≥0∞) (x, t))
    (((measurable_const.indicator hFm).comp measurable_swap).aemeasurable)

private lemma measurable_measure_symmDiff_setOf_lt (m : Measure α) [SFinite m] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun t : ℝ ↦ m ({x | t < f x} ∆ {x | t < g x}) :=
  measurable_measure_prodMk_right (μ := m) (s := {q : α × ℝ | q.2 < f q.1} ∆ {q | q.2 < g q.1})
    ((measurableSet_lt measurable_snd (hf.comp measurable_fst)).symmDiff
      (measurableSet_lt measurable_snd (hg.comp measurable_fst)))

/-- **Superlevel sets along an `L¹`-convergent sequence.** If `wₙ → u` in `L¹(m)` (measurable
functions), then along a subsequence `m({w_{nⱼ} > t} Δ {u > t}) → 0` for a.e. level `t`. -/
theorem exists_strictMono_ae_tendsto_measure_symmDiff_setOf_lt (m : Measure α) [SFinite m]
    {w : ℕ → α → ℝ} {u : α → ℝ} (hw : ∀ n, Measurable (w n)) (hu : Measurable u)
    (h : Tendsto (fun n ↦ ∫⁻ x, ‖w n x - u x‖ₑ ∂m) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ t, Tendsto (fun j ↦ m ({x | t < w (ns j) x} ∆ {x | t < u x})) atTop (𝓝 0) := by
  set D : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ m ({x | t < w n x} ∆ {x | t < u x}) with hD
  have hDm : ∀ n, Measurable (D n) := fun n ↦ measurable_measure_symmDiff_setOf_lt m (hw n) hu
  have hint : ∀ n, ∫⁻ t, D n t = ∫⁻ x, ‖w n x - u x‖ₑ ∂m := fun n ↦
    lintegral_measure_symmDiff_setOf_lt m (hw n) hu
  obtain ⟨φ, hφ, hlt⟩ := extraction_forall_of_eventually fun j : ℕ ↦
    (h.eventually (gt_mem_nhds (ENNReal.pow_pos (a := 2⁻¹) (by simp) j)))
  refine ⟨φ, hφ, ?_⟩
  have hsum : ∫⁻ t, ∑' j, D (φ j) t ≠ (⊤ : ℝ≥0∞) := by
    rw [lintegral_tsum fun j ↦ (hDm (φ j)).aemeasurable]
    simp_rw [hint]
    exact ((tsum_le_tsum fun j ↦ (hlt j).le).trans_lt (by simp)).ne
  filter_upwards [ae_lt_top (Measurable.tsum fun j ↦ hDm (φ j)) hsum] with t ht
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne

end SymmDiff

/-! ### Mollification does not increase the variation -/

section Mollify

/-- The translate `y ↦ ψ (y + t)` of an admissible field. -/
private lemma isTVTestField_translate {V Ω' : Set (E d)} {ψ : E d → E d} {r : ℝ} {t : E d}
    (hψ : IsTVTestField Ω' 1 ψ) (hr : ∀ x ∈ Ω', closedBall x r ⊆ V) (ht : ‖t‖ ≤ r) :
    IsTVTestField V 1 (fun y ↦ ψ (y + t)) := by
  obtain ⟨hψ1, hψc, hψΩ, hψn⟩ := hψ
  refine ⟨hψ1.comp (contDiff_id.add contDiff_const),
    hψc.comp_homeomorph (Homeomorph.addRight t), ?_, fun y ↦ hψn _⟩
  have : tsupport (fun y ↦ ψ (y + t)) = (Homeomorph.addRight t) ⁻¹' tsupport ψ := by
    have h1 : Function.support (fun y ↦ ψ (y + t)) =
        (Homeomorph.addRight t) ⁻¹' Function.support ψ := rfl
    rw [tsupport, h1, tsupport, (Homeomorph.addRight t).preimage_closure]
  rw [this]
  intro y hy
  have hy' := hψΩ hy
  refine hr _ hy' ?_
  rw [mem_closedBall, dist_eq_norm]
  simpa using ht

private lemma divergence_translate (ψ : E d → E d) (t : E d) :
    divergence (fun y ↦ ψ (y + t)) = fun y ↦ divergence ψ (y + t) := by
  funext y
  simp only [divergence]
  rw [fderiv_comp_add_right (𝕜 := ℝ) (f := ψ) t]

/-- **Pairing a mollification with a test function.** -/
private lemma integral_mul_mollify (ρ : ContDiffBump (0 : E d)) {u : E d → ℝ} (hu : Integrable u)
    {g : E d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, g x * mollify ρ u x = ∫ t, ρ.normed volume t * ∫ x, g x * u (x - t) := by
  rw [show mollify ρ u = ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u from
    mollify_eq_normed_convolution ρ u]
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hint : Integrable (fun p : E d × E d ↦ g p.1 * (ρ.normed volume p.2 * u (p.1 - p.2)))
      (volume.prod volume) :=
    (ρ.integrable_normed.convolution_integrand (lsmul ℝ ℝ) hu).bdd_mul
      (hg.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p ↦ hC p.1)
  calc ∫ x, g x * (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x
      = ∫ x, ∫ t, g x * (ρ.normed volume t * u (x - t)) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [convolution_lsmul, smul_eq_mul, ← integral_const_mul]
    _ = ∫ t, ∫ x, g x * (ρ.normed volume t * u (x - t)) := integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp only [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- **Mollification does not increase the variation.** If `B̄_r(x) ⊆ V` for `x ∈ Ω'` and the
bump has outer radius `≤ r`, then `TV(ρ ⋆ u; Ω') ≤ TV(u; V)` for integrable `u`. -/
theorem totalVariationOn_mollify_le (ρ : ContDiffBump (0 : E d)) {u : E d → ℝ}
    (hu : Integrable u) {Ω' V : Set (E d)} (hV : ∀ x ∈ Ω', closedBall x ρ.rOut ⊆ V) :
    totalVariationOn Ω' (mollify ρ u) ≤ totalVariationOn V u := by
  rcases eq_or_ne (totalVariationOn V u) ⊤ with hT | hT
  · simp [hT]
  refine iSup₂_le fun ψ hψ ↦ ?_
  have hψ' := hψ
  obtain ⟨hψ1, hψc, hψΩ, hψn⟩ := hψ
  rw [setIntegral_mul_divergence_eq_integral _ hψΩ]
  have hdivc := continuous_divergence hψ1
  have hdivcs : HasCompactSupport (divergence ψ) :=
    hψc.mono' (subset_closure.trans (tsupport_divergence_subset ψ))
  simp_rw [mul_comm (mollify ρ u _)]
  rw [integral_mul_mollify ρ hu hdivc hdivcs]
  set T := (totalVariationOn V u).toReal with hTdef
  have hpt : ∀ t, ρ.normed volume t ≠ 0 → ∫ x, divergence ψ x * u (x - t) ≤ T := by
    intro t ht
    have htr : ‖t‖ ≤ ρ.rOut := by
      have : t ∈ Function.support (ρ.normed volume) := ht
      rw [ρ.support_normed_eq, mem_ball, dist_zero_right] at this
      exact this.le
    have hψt := isTVTestField_translate hψ' hV htr
    have h1 := ofReal_integral_mul_divergence_le_totalVariationOn hψt u
    rw [ENNReal.ofReal_le_iff_le_toReal hT, ← hTdef] at h1
    have h2 : ∫ x, divergence ψ x * u (x - t) = ∫ y, u y * divergence (fun y ↦ ψ (y + t)) y := by
      rw [divergence_translate ψ t]
      rw [← integral_add_right_eq_self (fun x ↦ divergence ψ x * u (x - t)) t]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [mul_comm]
    rwa [h2]
  by_cases hI : Integrable fun t ↦ ρ.normed volume t * ∫ x, divergence ψ x * u (x - t)
  · calc ENNReal.ofReal (∫ t, ρ.normed volume t * ∫ x, divergence ψ x * u (x - t))
        ≤ ENNReal.ofReal (∫ t, ρ.normed volume t * T) := by
          refine ENNReal.ofReal_le_ofReal (integral_mono hI (ρ.integrable_normed.mul_const T)
            fun t ↦ ?_)
          by_cases ht : ρ.normed volume t = 0
          · simp [ht]
          · exact mul_le_mul_of_nonneg_left (hpt t ht) (ρ.nonneg_normed t)
      _ = totalVariationOn V u := by
          rw [integral_mul_const, ρ.integral_normed, one_mul, hTdef, ENNReal.ofReal_toReal hT]
  · rw [integral_undef hI]
    simp

/-- On an open set with compact closure in `Ω`, a function locally integrable on `Ω` has
Lipschitz (indeed `C^∞_c`) approximations converging in `L¹` on compact subsets of the closure,
whose variation on `Ω'` is eventually bounded by `TV(u; Ω)`. -/
theorem exists_lipschitz_seq_of_isCompact_closure {u : E d → ℝ} {Ω Ω' : Set (E d)}
    (hΩ : IsOpen Ω) (hu : LocallyIntegrableOn u Ω) (hc : IsCompact (closure Ω'))
    (hsub : closure Ω' ⊆ Ω) :
    ∃ w : ℕ → E d → ℝ, (∀ n, ∃ K : ℝ≥0, LipschitzWith K (w n)) ∧
      (∀ A : Set (E d), IsCompact A → A ⊆ closure Ω' →
        Tendsto (fun n ↦ ∫⁻ x in A, ‖w n x - u x‖ₑ) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, totalVariationOn Ω' (w n) ≤ totalVariationOn Ω u := by
  obtain ⟨δ, hδ, hδΩ⟩ := hc.exists_cthickening_subset_open hΩ hsub
  set K := cthickening (δ / 2) (closure Ω') with hKdef
  have hK : IsCompact K := hc.cthickening
  have hKΩ : K ⊆ Ω := (cthickening_mono (by linarith) _).trans hδΩ
  set V := thickening (δ / 2) (closure Ω') with hVdef
  have hVo : IsOpen V := isOpen_thickening
  have hVK : V ⊆ K := thickening_subset_cthickening _ _
  set u' := K.indicator u with hu'def
  have hu'u : ∀ x ∈ K, u' x = u x := fun x hx ↦ indicator_of_mem hx u
  have hu'i : Integrable u' :=
    ((hu.integrableOn_compact_subset hKΩ hK).integrable_indicator hK.measurableSet)
  have hu'l : LocallyIntegrable u' := hu'i.locallyIntegrable
  have hu'c : HasCompactSupport u' :=
    HasCompactSupport.intro hK fun x hx ↦ indicator_of_notMem hx u
  set w : ℕ → E d → ℝ := fun n ↦ mollify (mollifierBump n) u' with hw
  have hwc : ∀ n, HasCompactSupport (w n) := fun n ↦ hasCompactSupport_mollify _ hu'c
  refine ⟨w, fun n ↦ ?_, ?_, ?_⟩
  · exact ContDiff.lipschitzWith_of_hasCompactSupport (hwc n)
      ((contDiff_mollify _ hu'l).of_le (by norm_num)) one_ne_zero
  · intro A hA hAΩ'
    have h := tendstoLpLoc_mollify (n := d) tendsto_mollifierBump_rOut hu'l univ A (subset_univ _)
      hA
    refine h.congr fun n ↦ ?_
    have hm : AEStronglyMeasurable ((fun i ↦ mollify (mollifierBump i) u') n - u')
        (volume.restrict A) :=
      ((contDiff_mollify (mollifierBump n) hu'l).continuous.aestronglyMeasurable.sub
        hu'i.aestronglyMeasurable).restrict
    rw [eLpNorm_one_eq_lintegral_eNorm hm]
    refine setLIntegral_congr_fun hA.measurableSet fun x hx ↦ ?_
    simp only [Pi.sub_apply, hw]
    rw [hu'u x (self_subset_cthickening _ (hAΩ' hx))]
  · have hev : ∀ᶠ n in atTop, (mollifierBump n : ContDiffBump (0 : E d)).rOut ≤ δ / 4 :=
      tendsto_mollifierBump_rOut.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hev] with n hn
    calc totalVariationOn Ω' (w n) ≤ totalVariationOn V u' := by
          refine totalVariationOn_mollify_le _ hu'i fun x hx ↦ ?_
          refine (closedBall_subset_closedBall hn).trans ?_
          exact (closedBall_subset_ball (by linarith)).trans
            (ball_subset_thickening (subset_closure hx) _)
      _ = totalVariationOn V u := totalVariationOn_congr_ae_restrict
          ((ae_restrict_mem hVo.measurableSet).mono fun x hx ↦ hu'u x (hVK hx))
      _ ≤ totalVariationOn Ω u := totalVariationOn_mono (hVK.trans hKΩ) u

end Mollify

/-! ### Measurability in the level -/

section Measurability

/-- **Measurability in the level.** For `u` a.e. measurable on the open set `Ω`, the perimeter of
the superlevel set `t ↦ TV({u > t}; Ω)` is a.e. measurable. -/
theorem aemeasurable_totalVariationOn_superlevel {u : E d → ℝ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hu : AEMeasurable u (volume.restrict Ω)) :
    AEMeasurable (fun t : ℝ ↦ totalVariationOn Ω ({x | t < u x}.indicator 1)) := by
  set v := hu.mk u with hv
  have hvm : Measurable v := hu.measurable_mk
  have hcongr : ∀ t : ℝ, totalVariationOn Ω ({x | t < u x}.indicator 1) =
      totalVariationOn Ω ({x | t < v x}.indicator 1) := fun t ↦
    totalVariationOn_congr_ae_restrict (by
      filter_upwards [hu.ae_eq_mk] with x hx
      simp only [indicator_apply, mem_ofPred_eq, hx, hv])
  simp_rw [hcongr]
  have hΩU : Ω = ⋃ j : ℕ, Ω ∩ ball 0 j := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    exact ⟨j, hx, hj⟩
  have hdir : Directed (· ⊆ ·) fun j : ℕ ↦ Ω ∩ ball (0 : E d) j := by
    refine Monotone.directed_le fun i j hij ↦ inter_subset_inter_right _ (ball_subset_ball ?_)
    exact_mod_cast hij
  have hopen : ∀ j : ℕ, IsOpen (Ω ∩ ball (0 : E d) j) := fun j ↦ hΩ.inter isOpen_ball
  have hsup : ∀ t : ℝ, totalVariationOn Ω ({x | t < v x}.indicator 1) =
      ⨆ j : ℕ, totalVariationOn (Ω ∩ ball 0 j) ({x | t < v x}.indicator 1) := fun t ↦ by
    conv_lhs => rw [hΩU]
    exact totalVariationOn_iUnion_of_directed hopen hdir _
  simp_rw [hsup]
  refine AEMeasurable.iSup fun j ↦ ?_
  set S : Set (ℝ × E d) := {p | p.1 < v p.2 ∧ p.2 ∈ ball 0 j} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_fst (hvm.comp measurable_snd)).inter
      (measurable_snd measurableSet_ball)
  have hf : AEStronglyMeasurable (S.indicator (1 : ℝ × E d → ℝ)) (volume.prod volume) :=
    (measurable_one.indicator hSm).aestronglyMeasurable
  have hint : ∀ᵐ t : ℝ, Integrable fun x ↦ S.indicator (1 : ℝ × E d → ℝ) (t, x) := by
    refine Eventually.of_forall fun t ↦ ?_
    have : (fun x ↦ S.indicator (1 : ℝ × E d → ℝ) (t, x)) =
        ({x | t < v x} ∩ ball 0 j).indicator 1 := by
      funext x
      by_cases hx : t < v x ∧ x ∈ ball (0 : E d) j
      · rw [indicator_of_mem (show (t, x) ∈ S from hx),
          indicator_of_mem (show x ∈ {x | t < v x} ∩ ball 0 j from hx)]
        rfl
      · rw [indicator_of_notMem (show (t, x) ∉ S from hx),
          indicator_of_notMem (show x ∉ {x | t < v x} ∩ ball 0 j from hx)]
    rw [this, integrable_indicator_iff ((measurableSet_lt measurable_const hvm).inter
      measurableSet_ball)]
    exact integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  refine (aemeasurable_totalVariationOn_section (ν := volume) (Ω ∩ ball 0 j) hf hint).congr
    (Eventually.of_forall fun t ↦ ?_)
  refine totalVariationOn_congr_ae_restrict ?_
  filter_upwards [ae_restrict_mem (hopen j).measurableSet] with x hx
  have : x ∈ ball (0 : E d) j := hx.2
  by_cases h : t < v x
  · rw [indicator_of_mem (show (t, x) ∈ S from ⟨h, this⟩),
      indicator_of_mem (show x ∈ {x | t < v x} from h)]
    rfl
  · rw [indicator_of_notMem (show (t, x) ∉ S from fun h' ↦ h h'.1),
      indicator_of_notMem (show x ∉ {x | t < v x} from h)]

end Measurability

/-! ### The coarea formula for locally integrable functions -/

section Main

private lemma enorm_indicator_sub_indicator_le {α : Type*} (A B : Set α) (x : α) :
    ‖A.indicator (1 : α → ℝ) x - B.indicator 1 x‖ₑ ≤ (A ∆ B).indicator (1 : α → ℝ≥0∞) x := by
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB, mem_symmDiff]

private lemma locallyIntegrable_indicator_one {s : Set (E d)} (hs : MeasurableSet s) :
    LocallyIntegrable (s.indicator (1 : E d → ℝ)) :=
  ((locallyIntegrable_const (1 : ℝ)).indicator hs)

/-- **The reverse coarea inequality on a compactly contained open set**:
`∫_ℝ P({u > t}; Ω') dt ≤ TV(u; Ω)` for measurable `u` locally integrable on `Ω`, and `Ω'` open
with `closure Ω'` a compact subset of `Ω`. -/
theorem lintegral_totalVariationOn_le_of_isCompact_closure {u : E d → ℝ} {Ω Ω' : Set (E d)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hum : Measurable u) (hu : LocallyIntegrableOn u Ω)
    (hc : IsCompact (closure Ω')) (hsub : closure Ω' ⊆ Ω) :
    ∫⁻ t, totalVariationOn Ω' ({x | t < u x}.indicator 1) ≤ totalVariationOn Ω u := by
  obtain ⟨w, hwL, hconv, hvar⟩ := exists_lipschitz_seq_of_isCompact_closure hΩ hu hc hsub
  have hwc : ∀ n, Continuous (w n) := fun n ↦ (hwL n).choose_spec.continuous
  have hwm : ∀ n, Measurable (w n) := fun n ↦ (hwc n).measurable
  obtain ⟨ns, hns, hae⟩ := exists_strictMono_ae_tendsto_measure_symmDiff_setOf_lt
    (volume.restrict (closure Ω')) hwm hum (hconv _ hc subset_rfl)
  have hlsc : ∀ᵐ t : ℝ, totalVariationOn Ω' ({x | t < u x}.indicator 1) ≤
      liminf (fun j ↦ totalVariationOn Ω' ({x | t < w (ns j) x}.indicator 1)) atTop := by
    filter_upwards [hae] with t ht
    refine weightedTV_le_liminf (1 : E d → ℝ) (fun j ↦ {x | t < w (ns j) x}.indicator 1)
      ({x | t < u x}.indicator 1) (fun j ↦ (locallyIntegrable_indicator_one
        (measurableSet_lt measurable_const (hwm _))).locallyIntegrableOn _)
      ((locallyIntegrable_indicator_one
        (measurableSet_lt measurable_const hum)).locallyIntegrableOn _) ?_
    intro K hKΩ' hK
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
      fun j ↦ ?_
    set A : Set (E d) := {x | t < w (ns j) x} with hA
    set B : Set (E d) := {x | t < u x} with hB
    have hAm : MeasurableSet A := measurableSet_lt measurable_const (hwm _)
    have hBm : MeasurableSet B := measurableSet_lt measurable_const hum
    have hm : AEStronglyMeasurable (A.indicator (1 : E d → ℝ) - B.indicator 1)
        (volume.restrict K) :=
      ((measurable_one.indicator hAm).sub (measurable_one.indicator hBm)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hm]
    calc ∫⁻ x in K, ‖A.indicator (1 : E d → ℝ) x - B.indicator 1 x‖ₑ
        ≤ ∫⁻ x in K, (A ∆ B).indicator (1 : E d → ℝ≥0∞) x :=
          lintegral_mono fun x ↦ enorm_indicator_sub_indicator_le A B x
      _ = volume.restrict K (A ∆ B) := by rw [lintegral_indicator_one (hAm.symmDiff hBm)]
      _ ≤ volume.restrict (closure Ω') (A ∆ B) :=
          Measure.le_iff'.1 (Measure.restrict_mono (hKΩ'.trans subset_closure) le_rfl) _
  calc ∫⁻ t, totalVariationOn Ω' ({x | t < u x}.indicator 1)
      ≤ ∫⁻ t, liminf (fun j ↦ totalVariationOn Ω' ({x | t < w (ns j) x}.indicator 1)) atTop :=
        lintegral_mono_ae hlsc
    _ ≤ liminf (fun j ↦ ∫⁻ t, totalVariationOn Ω' ({x | t < w (ns j) x}.indicator 1)) atTop :=
        lintegral_liminf_le' fun j ↦
          aemeasurable_totalVariationOn_superlevel hΩ' (hwm (ns j)).aemeasurable
    _ ≤ totalVariationOn Ω u := by
        refine (liminf_le_liminf ((hns.tendsto_atTop.eventually hvar).mono fun j hj ↦ ?_)).trans_eq
          (liminf_const _)
        obtain ⟨K, hK⟩ := hwL (ns j)
        rw [← totalVariationOn_eq_lintegral_totalVariationOn hK hΩ']
        exact hj

/-- An open set is the union of a monotone sequence of open sets with compact closures in it. -/
theorem exists_monotone_isOpen_isCompact_closure_iUnion_eq {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    ∃ W : ℕ → Set (E d), (∀ n, IsOpen (W n)) ∧ (∀ n, IsCompact (closure (W n))) ∧
      (∀ n, closure (W n) ⊆ Ω) ∧ Monotone W ∧ ⋃ n, W n = Ω := by
  obtain ⟨F, hFc, hFΩ, hFU, hFm⟩ := hΩ.exists_iUnion_isClosed
  set K : ℕ → Set (E d) := fun n ↦ F n ∩ closedBall 0 n with hK
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ (isCompact_closedBall (0 : E d) n).inter_left (hFc n)
  have hKΩ : ∀ n, K n ⊆ Ω := fun n ↦ inter_subset_left.trans (hFΩ n)
  have hKU : ⋃ n, K n = Ω := by
    refine subset_antisymm (iUnion_subset hKΩ) fun x hx ↦ ?_
    rw [← hFU] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm⟩ := exists_nat_ge (max (n : ℝ) ‖x‖)
    have hnm : n ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
    refine mem_iUnion.2 ⟨m, hFm hnm hn, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (le_max_right _ _).trans hm
  have := fun n ↦ exists_open_between_and_isCompact_closure (hKc n) hΩ (hKΩ n)
  choose V hVo hKV hVΩ hVc using this
  refine ⟨fun n ↦ ⋃ k ∈ Iic n, V k, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, ?_, ?_⟩
  · exact isOpen_biUnion fun k _ ↦ hVo k
  · change IsCompact (closure (⋃ k ∈ Iic n, V k))
    rw [(Set.finite_Iic n).closure_biUnion]
    exact (Set.finite_Iic n).isCompact_biUnion fun k _ ↦ hVc k
  · change closure (⋃ k ∈ Iic n, V k) ⊆ Ω
    rw [(Set.finite_Iic n).closure_biUnion]
    exact iUnion₂_subset fun k _ ↦ hVΩ k
  · intro m n hmn
    exact biUnion_subset_biUnion_left (Iic_subset_Iic.2 hmn)
  · refine subset_antisymm (iUnion_subset fun n ↦ iUnion₂_subset fun k _ ↦
      (subset_closure).trans (hVΩ k)) ?_
    rw [← hKU]
    refine iUnion_subset fun n ↦ (hKV n).trans ?_
    exact subset_iUnion_of_subset n (subset_iUnion₂_of_subset n (mem_Iic.2 le_rfl) subset_rfl)

/-- **The coarea formula for locally integrable functions** (Fleming–Rishel; Evans–Gariepy,
Thm 5.9; Ambrosio–Fusco–Pallara, Thm 3.40): for `u` locally integrable on the open set `Ω`,
`TV(u; Ω) = ∫_ℝ P({u > t}; Ω) dt`, finite or infinite. -/
theorem totalVariationOn_eq_lintegral_totalVariationOn_superlevel {u : E d → ℝ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) (hu : LocallyIntegrableOn u Ω) :
    totalVariationOn Ω u = ∫⁻ t, totalVariationOn Ω ({y | t < u y}.indicator 1) := by
  have hum : AEMeasurable u (volume.restrict Ω) := hu.aestronglyMeasurable.aemeasurable
  set v := hum.mk u with hv
  have hvm : Measurable v := hum.measurable_mk
  have hvu : u =ᵐ[volume.restrict Ω] v := hum.ae_eq_mk
  have hvl : LocallyIntegrableOn v Ω := hu.congr hvu
  have hset : ∀ t : ℝ, totalVariationOn Ω ({y | t < u y}.indicator 1) =
      totalVariationOn Ω ({y | t < v y}.indicator 1) := fun t ↦
    totalVariationOn_congr_ae_restrict (by
      filter_upwards [hvu] with x hx
      simp only [indicator_apply, mem_ofPred_eq, hx])
  simp_rw [hset]
  rw [totalVariationOn_congr_ae_restrict hvu]
  refine le_antisymm
    (totalVariationOn_le_lintegral_totalVariationOn_of_locallyIntegrableOn hvm hvl) ?_
  obtain ⟨W, hWo, hWc, hWΩ, hWm, hWU⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hΩ
  have hsup : ∀ t : ℝ, totalVariationOn Ω ({y | t < v y}.indicator 1) =
      ⨆ j, totalVariationOn (W j) ({y | t < v y}.indicator 1) := fun t ↦ by
    conv_lhs => rw [← hWU]
    exact totalVariationOn_iUnion_of_directed hWo hWm.directed_le _
  simp_rw [hsup]
  rw [lintegral_iSup' (fun j ↦ aemeasurable_totalVariationOn_superlevel (hWo j) hvm.aemeasurable)
    (Eventually.of_forall fun t i j hij ↦ totalVariationOn_mono (hWm hij) _)]
  exact iSup_le fun j ↦ lintegral_totalVariationOn_le_of_isCompact_closure hΩ (hWo j) hvm hvl
    (hWc j) (hWΩ j)

end Main

end GMTFoundations
