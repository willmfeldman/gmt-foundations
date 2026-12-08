/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Perimeter.SetOpsSubmodular
public import GMTFoundations.Perimeter.Isoperimetric

/-!
# Sets of locally finite perimeter: Boolean operations and localization

Reference: L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free
Discontinuity Problems*, OUP 2000, Prop. 3.38; L. C. Evans, R. F. Gariepy, *Measure Theory and Fine
Properties of Functions*, rev. ed., CRC Press, 2015, Thm 5.11 (isoperimetric inequality).

* `hasLocallyFinitePerimeter_of_locally_totalVariationOn_ne_top` and
  `HasLocallyFinitePerimeter.exists_totalVariationOn_ne_top`: locally finite perimeter in an open
  `Ω` means `P(E; W) < ∞` for some open `W ⊇ K`, `W ⊆ Ω`, for every compact `K ⊆ Ω`.
* `HasLocallyFinitePerimeter.union`, `.inter`, `.diff`, `.compl`, `.biUnion`, `.biInter`: locally
  finite perimeter is closed under the Boolean operations (measurable sets). Together with
  `totalVariationOn_union_add_inter_le` and `hausdorffN_essentialBoundary_union_add_inter_le`
  this gives AFP Ch. 3.
* `HasLocallyFinitePerimeter.congr_ae`: invariance under a.e. equal sets.
* Localization: if `E ⊆ K` a.e. for a compact `K ⊆ Ω` and `E` has locally finite perimeter in `Ω`,
  then `E` has finite perimeter in `ℝⁿ` (`totalVariationOn_univ_ne_top_of_ae_subset`,
  `hasLocallyFinitePerimeter_univ_of_ae_subset`) and `∂ᵉE ⊆ K`
  (`essentialBoundary_subset_of_ae_subset`).
* `volume_rpow_le_hausdorffN_essentialBoundary`: the isoperimetric inequality
  `|E|^{(n-1)/n} ≤ C_n ℋ^{n-1}(∂ᵉE)` for such `E` (`n ≥ 2`).
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal ContDiff

@[expose] public section

namespace GMTFoundations

variable {n : ℕ} {Ω E A B K : Set (Rn n)}

/-! ### Local criteria for locally finite perimeter -/

/-- A set of locally finite perimeter in `Ω` has finite perimeter in a neighbourhood of every
compact `K ⊆ Ω`. -/
theorem HasLocallyFinitePerimeter.exists_totalVariationOn_ne_top (hΩ : IsOpen Ω)
    (hE : MeasurableSet E) (hP : HasLocallyFinitePerimeter Ω E) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ totalVariationOn W (E.indicator 1) ≠ ⊤ := by
  obtain ⟨μ, ν, h⟩ := hP
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hWΩ : thickening δ K ⊆ Ω := (thickening_subset_cthickening δ K).trans hsub
  refine ⟨thickening δ K, isOpen_thickening, self_subset_thickening hδ K, hWΩ, ?_⟩
  rw [h.totalVariationOn_indicator_eq hE isOpen_thickening hWΩ]
  exact ((measure_mono (thickening_subset_cthickening δ K)).trans_lt
    (h.lt_top_of_isCompact _ hK.cthickening hsub)).ne

/-- **Local criterion.** A measurable `E` has locally finite perimeter in the open `Ω` as soon as
every compact `K ⊆ Ω` has an open neighbourhood `W ⊆ Ω` with `P(E; W) < ∞`. -/
theorem hasLocallyFinitePerimeter_of_locally_totalVariationOn_ne_top (hΩ : IsOpen Ω)
    (hE : MeasurableSet E)
    (h : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ totalVariationOn W (E.indicator 1) ≠ ⊤) :
    HasLocallyFinitePerimeter Ω E := by
  obtain ⟨μ, ν, hp⟩ := exists_isGaussGreenPair_of_bound hΩ (E := E) fun K hK hKΩ => by
    obtain ⟨W, hW, hKW, hWΩ, hT⟩ := h K hK hKΩ
    exact ⟨(totalVariationOn W (E.indicator 1)).toReal, fun φ hφ hφK M hM =>
      abs_integral_divergence_le_totalVariationOn hE hT ⟨hφ.1, hφ.2.1, hφK.trans hKW⟩ hM⟩
  exact ⟨μ, ν, hp⟩

/-- Invariance of Gauss–Green pairs under a.e. equal sets. -/
theorem IsGaussGreenPair.congr_ae {F : Set (Rn n)} {μ : Measure (Rn n)} {ν : Rn n → Rn n}
    (h : IsGaussGreenPair Ω E μ ν) (hEF : E =ᵐ[volume] F) : IsGaussGreenPair Ω F μ ν where
  measure_compl := h.measure_compl
  lt_top_of_isCompact := h.lt_top_of_isCompact
  measurable_normal := h.measurable_normal
  norm_normal := h.norm_normal
  integral_divergence φ hφ := (setIntegral_congr_set hEF.symm).trans (h.integral_divergence φ hφ)

/-- Locally finite perimeter only depends on the a.e. class. -/
theorem HasLocallyFinitePerimeter.congr_ae {F : Set (Rn n)} (hP : HasLocallyFinitePerimeter Ω E)
    (hEF : E =ᵐ[volume] F) : HasLocallyFinitePerimeter Ω F :=
  let ⟨μ, ν, h⟩ := hP
  ⟨μ, ν, h.congr_ae hEF⟩

/-! ### Boolean operations -/

/-- The empty set has locally finite perimeter. -/
theorem hasLocallyFinitePerimeter_empty (hΩ : IsOpen Ω) :
    HasLocallyFinitePerimeter Ω (∅ : Set (Rn n)) :=
  hasLocallyFinitePerimeter_of_locally_totalVariationOn_ne_top hΩ MeasurableSet.empty
    fun K _ hKΩ => ⟨Ω, hΩ, hKΩ, subset_rfl, by simp [totalVariationOn, weightedTV]⟩

/-- **Complement.** -/
theorem HasLocallyFinitePerimeter.compl (hE : MeasurableSet E)
    (hP : HasLocallyFinitePerimeter Ω E) : HasLocallyFinitePerimeter Ω Eᶜ :=
  let ⟨μ, ν, h⟩ := hP
  ⟨μ, -ν, h.compl hE⟩

/-- **Union** (AFP Ch. 3). The union of two measurable sets of locally finite perimeter in an
open `Ω` has locally finite perimeter. -/
theorem HasLocallyFinitePerimeter.union (hΩ : IsOpen Ω) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hPA : HasLocallyFinitePerimeter Ω A)
    (hPB : HasLocallyFinitePerimeter Ω B) : HasLocallyFinitePerimeter Ω (A ∪ B) := by
  refine hasLocallyFinitePerimeter_of_locally_totalVariationOn_ne_top hΩ (hA.union hB)
    fun K hK hKΩ => ?_
  obtain ⟨W₁, hW₁, hKW₁, hW₁Ω, hT₁⟩ := hPA.exists_totalVariationOn_ne_top hΩ hA hK hKΩ
  obtain ⟨W₂, hW₂, hKW₂, hW₂Ω, hT₂⟩ := hPB.exists_totalVariationOn_ne_top hΩ hB hK hKΩ
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, subset_inter hKW₁ hKW₂, inter_subset_left.trans hW₁Ω, ?_⟩
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    (totalVariationOn_union_le (hW₁.inter hW₂) hA hB)
  · exact ne_top_of_le_ne_top hT₁ (totalVariationOn_mono inter_subset_left _)
  · exact ne_top_of_le_ne_top hT₂ (totalVariationOn_mono inter_subset_right _)

/-- **Intersection** (AFP Ch. 3). -/
theorem HasLocallyFinitePerimeter.inter (hΩ : IsOpen Ω) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hPA : HasLocallyFinitePerimeter Ω A)
    (hPB : HasLocallyFinitePerimeter Ω B) : HasLocallyFinitePerimeter Ω (A ∩ B) := by
  have h : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by rw [compl_union, compl_compl, compl_compl]
  rw [h]
  exact (HasLocallyFinitePerimeter.union hΩ hA.compl hB.compl (hPA.compl hA) (hPB.compl hB)).compl
    (hA.compl.union hB.compl)

/-- **Difference** (AFP Ch. 3). -/
theorem HasLocallyFinitePerimeter.diff (hΩ : IsOpen Ω) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hPA : HasLocallyFinitePerimeter Ω A)
    (hPB : HasLocallyFinitePerimeter Ω B) : HasLocallyFinitePerimeter Ω (A \ B) := by
  rw [sdiff_eq]
  exact HasLocallyFinitePerimeter.inter hΩ hA hB.compl hPA (hPB.compl hB)

/-- **Finite unions.** -/
theorem HasLocallyFinitePerimeter.biUnion {ι : Type*} (hΩ : IsOpen Ω) (s : Finset ι)
    {E : ι → Set (Rn n)} (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hP : ∀ i ∈ s, HasLocallyFinitePerimeter Ω (E i)) :
    HasLocallyFinitePerimeter Ω (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLocallyFinitePerimeter_empty hΩ
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact HasLocallyFinitePerimeter.union hΩ (hE a (by simp))
      (s.measurableSet_biUnion fun i hi => hE i (by simp [hi])) (hP a (by simp))
      (ih (fun i hi => hE i (by simp [hi])) fun i hi => hP i (by simp [hi]))

/-- **Finite intersections** (empty intersection excluded). -/
theorem HasLocallyFinitePerimeter.biInter {ι : Type*} (hΩ : IsOpen Ω) {s : Finset ι}
    (hs : s.Nonempty) {E : ι → Set (Rn n)} (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hP : ∀ i ∈ s, HasLocallyFinitePerimeter Ω (E i)) :
    HasLocallyFinitePerimeter Ω (⋂ i ∈ s, E i) := by
  have _ := hs
  have h : (⋂ i ∈ s, E i) = (⋃ i ∈ s, (E i)ᶜ)ᶜ := by simp
  rw [h]
  exact (HasLocallyFinitePerimeter.biUnion hΩ s (fun i hi => (hE i hi).compl)
    fun i hi => (hP i hi).compl (hE i hi)).compl
    (s.measurableSet_biUnion fun i hi => (hE i hi).compl)

/-! ### Localization -/

/-- **Essential boundary of a set contained a.e. in a closed set.** -/
theorem essentialBoundary_subset_of_ae_subset (hK : IsClosed K) (hEK : volume (E \ K) = 0) :
    essentialBoundary E ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hxK
  refine hx.1 ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r (hr : r ∈ Ioo 0 ε)
  have hsub : E ∩ ball x r ⊆ E \ K := fun y hy =>
    ⟨hy.1, fun hyK => hεK (ball_subset_ball hr.2.le hy.2) hyK⟩
  have : volume (E ∩ ball x r) = 0 := measure_mono_null hsub hEK
  simp [this]

/-- A smooth cutoff: `0 ≤ χ ≤ 1`, `χ = 1` on a neighbourhood `N` of `K`, with compact support
in `K'`, where `K ⊆ K' ⊆ Ω` is a compact thickening of `K`. -/
private theorem exists_smooth_cutoff_nhds (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (δ : ℝ) (f : Rn n → ℝ), 0 < δ ∧ cthickening δ K ⊆ Ω ∧ ContDiff ℝ ∞ f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ HasCompactSupport f ∧ tsupport f ⊆ cthickening δ K ∧
      ∀ x ∈ thickening (δ / 2) K, f x = 1 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hd : Disjoint (thickening (δ / 3 * 2) K)ᶜ (cthickening (δ / 3) K) := by
    rw [disjoint_compl_left_iff]
    exact cthickening_subset_thickening' (by positivity) (by linarith) K
  obtain ⟨f, hf, hrange, hs0, ht1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    isOpen_thickening.isClosed_compl isClosed_cthickening hd
  have hK' : IsCompact (cthickening (δ / 3 * 2) K) := hK.cthickening
  have hsupp : Function.support f ⊆ cthickening (δ / 3 * 2) K := fun x hx =>
    thickening_subset_cthickening _ _ (by_contra fun h => hx ((hs0 x).1 h))
  refine ⟨δ / 3 * 2, f, by positivity, (cthickening_mono (by linarith) K).trans hsub, hf,
    fun x => ⟨(hrange ⟨x, rfl⟩).1, (hrange ⟨x, rfl⟩).2⟩,
    HasCompactSupport.of_support_subset_isCompact hK' hsupp, closure_minimal hsupp hK'.isClosed,
    fun x hx => (ht1 x).1 (thickening_subset_cthickening _ _ (by
      rwa [show δ / 3 * 2 / 2 = δ / 3 by ring] at hx))⟩

/-- **Localization.** If `E ⊆ K` a.e. for a compact `K ⊆ Ω` and `E` has locally finite perimeter
in the open `Ω`, then `P(E; ℝⁿ) ≤ P(E; W)` for some open `W ⊆ Ω` with `P(E; W) < ∞`. In
particular `E` has finite perimeter in `ℝⁿ`. -/
theorem totalVariationOn_univ_ne_top_of_ae_subset (hΩ : IsOpen Ω) (hE : MeasurableSet E)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hEK : volume (E \ K) = 0)
    (hP : HasLocallyFinitePerimeter Ω E) : totalVariationOn univ (E.indicator 1) ≠ ⊤ := by
  obtain ⟨δ, f, hδ, hsub, hf, hrange, hfc, hfsupp, hf1⟩ := exists_smooth_cutoff_nhds hΩ hK hKΩ
  obtain ⟨W, hW, hK'W, hWΩ, hT⟩ := hP.exists_totalVariationOn_ne_top hΩ hE
    (hK.cthickening (r := δ)) hsub
  refine ne_top_of_le_ne_top hT (iSup₂_le fun ψ hψ => ?_)
  obtain ⟨hψ1, hψc, -, hψn⟩ := hψ
  set ψ' : Rn n → Rn n := f • ψ with hψ'
  have hψ'1 : ContDiff ℝ 1 ψ' := (hf.of_le (by simp)).smul hψ1
  have hψ'c : HasCompactSupport ψ' := hψc.smul_left
  have hψ'W : tsupport ψ' ⊆ W := (tsupport_smul_subset_left f ψ).trans (hfsupp.trans hK'W)
  have hψ'n : ∀ x, ‖ψ' x‖ ≤ 1 := fun x => by
    rw [hψ', Pi.smul_apply', norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
    calc f x * ‖ψ x‖ ≤ 1 * 1 := mul_le_mul (hrange x).2 (by simpa using hψn x) (norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1
  have hdiv : ∫ x in E, divergence ψ x = ∫ x in E, divergence ψ' x := by
    refine setIntegral_congr_ae hE ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hEK] with x hx hxE
    have hxK : x ∈ K := by by_contra hxK; exact hx ⟨hxE, hxK⟩
    have hev : ψ' =ᶠ[𝓝 x] ψ := by
      filter_upwards [isOpen_thickening.mem_nhds
        (self_subset_thickening (E := K) (half_pos hδ) hxK)] with y hy
      rw [hψ', Pi.smul_apply', hf1 y hy, one_smul]
    simp only [divergence, hev.fderiv_eq]
  have hψ'T : IsTVTestField W 1 ψ' := ⟨hψ'1, hψ'c, hψ'W, fun x => by simpa using hψ'n x⟩
  rw [setIntegral_indicator_mul_divergence hE (subset_univ _), hdiv,
    ← setIntegral_indicator_mul_divergence hE hψ'W]
  exact le_iSup₂ (f := fun ψ (_ : IsTVTestField W 1 ψ) =>
    ENNReal.ofReal (∫ x in W, E.indicator (1 : Rn n → ℝ) x * divergence ψ x)) ψ' hψ'T

/-- **Localization.** If `E ⊆ K` a.e. for a compact `K ⊆ Ω` and `E` has locally finite perimeter
in `Ω`, then `E` has (locally) finite perimeter in all of `ℝⁿ`. -/
theorem hasLocallyFinitePerimeter_univ_of_ae_subset (hΩ : IsOpen Ω) (hE : MeasurableSet E)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hEK : volume (E \ K) = 0)
    (hP : HasLocallyFinitePerimeter Ω E) : HasLocallyFinitePerimeter univ E :=
  hasLocallyFinitePerimeter_of_totalVariationOn_ne_top isOpen_univ hE
    (totalVariationOn_univ_ne_top_of_ae_subset hΩ hE hK hKΩ hEK hP)

/-- **Localization, perimeter as `ℋ^{n-1}`.** Under the hypotheses of
`totalVariationOn_univ_ne_top_of_ae_subset` and `n ≥ 2`,
`P(E; ℝⁿ) = ℋ^{n-1}(∂ᵉE)` is finite and `∂ᵉE ⊆ K`. -/
theorem hausdorffN_essentialBoundary_ne_top_of_ae_subset (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hE : MeasurableSet E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hEK : volume (E \ K) = 0)
    (hP : HasLocallyFinitePerimeter Ω E) :
    totalVariationOn univ (E.indicator 1) = hausdorffN n (n - 1) (essentialBoundary E) ∧
      hausdorffN n (n - 1) (essentialBoundary E) ≠ ⊤ := by
  have hP' := hasLocallyFinitePerimeter_univ_of_ae_subset hΩ hE hK hKΩ hEK hP
  have h := totalVariationOn_indicator_eq_hausdorffN hn isOpen_univ hE hP' isOpen_univ subset_rfl
  rw [univ_inter] at h
  exact ⟨h, h ▸ totalVariationOn_univ_ne_top_of_ae_subset hΩ hE hK hKΩ hEK hP⟩

/-- **Isoperimetric inequality for the essential boundary** (EG Thm 5.11 (i), `n ≥ 2`).
If `E ⊆ K` a.e. for a compact `K ⊆ Ω` and `E` has locally finite perimeter in the open `Ω`,
then `|E|^{(n-1)/n} ≤ C_n ℋ^{n-1}(∂ᵉE)`. -/
theorem volume_rpow_le_hausdorffN_essentialBoundary (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hE : MeasurableSet E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hEK : volume (E \ K) = 0)
    (hP : HasLocallyFinitePerimeter Ω E) :
    volume E ^ (((n : ℝ) - 1) / n) ≤
      isoperimetricConst n * hausdorffN n (n - 1) (essentialBoundary E) := by
  have hF : MeasurableSet (E ∩ K) := hE.inter hK.isClosed.measurableSet
  have hae : E =ᵐ[volume] E ∩ K := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rwa [show E \ (E ∩ K) = E \ K by rw [sdiff_self_inter]]
    · rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]
  have h1 := volume_rpow_le_totalVariationOn hn hF (hK.isBounded.subset inter_subset_right)
  rw [totalVariationOn_congr_ae (indicator_ae_eq_of_ae_eq_set hae.symm),
    (hausdorffN_essentialBoundary_ne_top_of_ae_subset hn hΩ hE hK hKΩ hEK hP).1] at h1
  rwa [measure_congr hae]

end GMTFoundations
