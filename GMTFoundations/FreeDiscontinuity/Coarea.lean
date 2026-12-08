/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.GSBV
public import GMTFoundations.FreeDiscontinuity.Gluing

/-!
# Gluing and diffuse coarea for `GSBV`, conditional on the SBV statements

Two consequences for `GSBV` functions of the diffuse coarea formula (`SBVDiffuseCoareaStatement`),
gluing along Caccioppoli partitions (`SBVGluingStatement`) and the Lipschitz chain rule in SBV
(`SBVLipschitzCompStatement`), each taken as an explicit hypothesis.

## Main results

* `isSBVLoc_glue_of_statements` (gluing and the chain rule):
  for `u ∈ GSBV(U)`, a finite partition `E_0, …, E_{m-1}` of `U` (up to a null set) into
  measurable sets of locally finite perimeter in `U`, and coefficients `α_i`, `c_i` with
  `|α_i u + c_i| ≤ K` a.e. on `E_i`, the glued function
  `w = Σ_i (α_i u + c_i) 1_{E_i}` (`glueAffine`) is in `SBV_loc(U)`, `|w| ≤ K` a.e.,
  `S_w ∩ U ⊆ (S_u ∩ U) ∪ ⋃_i (U ∩ ∂ᵉE_i)`, and `∇w = α_i ∇u` a.e. on `E_i`. Each piece agrees on
  `E_i` with `max (-K) (min (α_i T_k u + c_i) K)`, a Lipschitz image of `T_k u ∈ SBV_loc(U)`
  (chain rule), and the gluing statement glues the bounded pieces. Any real `α_i` is allowed.
* `lintegral_hausdorffN_essentialBoundary_diff_jumpSet_le_of_statements` (diffuse coarea):
  `∫_ℝ ℋ^{n-1}((U ∩ ∂ᵉ{u > t}) \ S_u) dt ≤ ∫_U ‖∇u‖` for `u ∈ GSBV(U)`. For `-m ≤ t < m`,
  `{u > t} = {T_m u > t}` and `S_{T_m u} ⊆ S_u`, so the diffuse coarea formula for `T_m u` bounds
  the integral over `[-m, m)`; then `m → ∞`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thms 3.40, 3.84, 3.96.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {U : Set (Rn n)} {u : Rn n → ℝ}

/-! ### Gluing -/

/-- The affine map `t ↦ α t + c` is `‖α‖₊`-Lipschitz. -/
theorem lipschitzWith_mul_add (α c : ℝ) : LipschitzWith ‖α‖₊ (fun t : ℝ => α * t + c) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    simp

/-- On the set where `|α u + c| ≤ K`, the clamped affine image of a truncation `T_k u` with
`k ≥ (K + |c|) / |α|` is `α u + c`. -/
theorem max_min_mul_truncate_add_eq {α c K k : ℝ} (hk : (K + |c|) / |α| ≤ k) {x : Rn n}
    (hx : |α * u x + c| ≤ K) :
    max (-K) (min (α * truncate k u x + c) K) = α * u x + c := by
  have hclamp : ∀ s : ℝ, |s| ≤ K → max (-K) (min s K) = s := fun s hs => by
    rw [abs_le] at hs
    rw [min_eq_left hs.2, max_eq_right hs.1]
  rcases eq_or_ne α 0 with rfl | hα
  · simp only [zero_mul, zero_add] at hx ⊢
    exact hclamp c hx
  · have hu : |u x| ≤ k := by
      refine le_trans ?_ hk
      rw [le_div_iff₀ (abs_pos.2 hα)]
      have h1 : |α * u x| ≤ |α * u x + c| + |c| := by
        simpa [abs_neg] using abs_add_le (α * u x + c) (-c)
      rw [abs_mul] at h1
      linarith
    rw [truncate_of_abs_le hu]
    exact hclamp _ hx

/-- **Gluing affine images of a `GSBV` function** (conditional on the gluing statement and the
Lipschitz chain rule). Let `U` be open, `u ∈ GSBV(U)`, `E_0, …, E_{m-1}` measurable, pairwise
disjoint, of locally finite perimeter in `U`, covering `U` up to a null set, and `α_i`, `c_i`,
`K ≥ 0` with `|α_i u + c_i| ≤ K` a.e. on `E_i`. Then `w = Σ_i (α_i u + c_i) 1_{E_i}` satisfies:
`w ∈ SBV_loc(U)`; `|w| ≤ K` a.e.; `S_w ∩ U ⊆ (S_u ∩ U) ∪ ⋃_i (U ∩ ∂ᵉE_i)`; and `∇w = α_i ∇u` a.e. on
each `E_i`. -/
theorem isSBVLoc_glue_of_statements (hR3 : SBVGluingStatement n)
    (hR4 : SBVLipschitzCompStatement n) (hn : 2 ≤ n) (hU : IsOpen U) (hu : IsGSBV U u)
    {m : ℕ} (E : Fin m → Set (Rn n)) (α c : Fin m → ℝ) {K : ℝ} (hK0 : 0 ≤ K)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (Function.onFun Disjoint E))
    (hcover : volume (U \ ⋃ i, E i) = 0) (hper : ∀ i, HasLocallyFinitePerimeter U (E i))
    (hK : ∀ i, ∀ᵐ y ∂volume, y ∈ E i → |α i * u y + c i| ≤ K) :
    IsSBVLoc U (glueAffine E α c u) ∧ (∀ᵐ y ∂volume, |glueAffine E α c u y| ≤ K) ∧
      jumpSet (glueAffine E α c u) ∩ U ⊆
        (jumpSet u ∩ U) ∪ ⋃ i, U ∩ essentialBoundary (E i) ∧
      ∀ i, ∀ᵐ x ∂volume, x ∈ E i → apGrad (glueAffine E α c u) x = α i • apGrad u x := by
  have hd : Pairwise (AEDisjoint volume on E) := fun i j hij => (hdisj hij).aedisjoint
  have hEn : ∀ i, NullMeasurableSet (E i) volume := fun i => (hE i).nullMeasurableSet
  -- the bounded `SBV_loc` pieces
  choose k hk using fun i => exists_nat_ge ((K + |c i|) / |α i|)
  set v : Fin m → Rn n → ℝ := fun i y => max (-K) (min (α i * truncate (k i) u y + c i) K)
    with hv
  have hvS : ∀ i, IsSBVLoc U (v i) := fun i =>
    hR4 hn hU (truncate (k i) u) (fun t => max (-K) (min (α i * t + c i) K)) (1 * ‖α i‖₊)
      ((lipschitzWith_max_min (-K) K).comp (lipschitzWith_mul_add (α i) (c i))) (hu.2 (k i))
  have hvM : ∀ i, ∀ᵐ x ∂(volume.restrict U), |v i x| ≤ K := fun i => ae_of_all _ fun x => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hglue := hR3 hn hU v E K hvS hvM hE hdisj hcover hper
  have heq : ∀ᵐ y ∂volume, glueAffine E α c u y = ∑ i, (E i).indicator (v i) y := by
    filter_upwards [ae_all_iff.2 hK] with y hy
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hyi : y ∈ E i
    · rw [indicator_of_mem hyi, indicator_of_mem hyi]
      exact (max_min_mul_truncate_add_eq (hk i) (hy i hyi)).symm
    · rw [indicator_of_notMem hyi, indicator_of_notMem hyi]
  have hcov : ∀ᵐ y ∂volume, y ∈ U → ∃ i, y ∈ E i := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcover] with y hy hyU
    by_contra h
    exact hy ⟨hyU, by simpa only [mem_iUnion] using h⟩
  refine ⟨hglue.congr_ae (heq.mono fun y hy _ => hy.symm),
    ae_abs_glueAffine_le hd hK0 hK, fun x hx => ?_, fun i => ae_apGrad_glueAffine hEn hd i⟩
  rcases jumpSet_glueAffine_subset hEn hd hU hcov hx with h | h
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨i, hx.2, hi⟩)

/-! ### Diffuse coarea inequality -/

/-- **Diffuse coarea inequality for `GSBV`** (conditional on the diffuse coarea formula for SBV).
For `u ∈ GSBV(U)`, `U` open: `∫_ℝ ℋ^{n-1}((U ∩ ∂ᵉ{u > t}) \ S_u) dt ≤ ∫_U ‖∇u‖`. -/
theorem lintegral_hausdorffN_essentialBoundary_diff_jumpSet_le_of_statements
    (hR2 : SBVDiffuseCoareaStatement n) (hn : 2 ≤ n) (hU : IsOpen U) (hu : IsGSBV U u) :
    ∫⁻ t, hausdorffN n (n - 1) ((U ∩ essentialBoundary {y | t < u y}) \ jumpSet u) ≤
      ∫⁻ x in U, ‖apGrad u x‖ₑ := by
  set f : ℝ → ℝ≥0∞ := fun t =>
    hausdorffN n (n - 1) ((U ∩ essentialBoundary {y | t < u y}) \ jumpSet u)
  set I : ℕ → Set ℝ := fun m => Ico (-(m : ℝ)) m
  have hmono : Monotone I := fun m m' hmm' =>
    Ico_subset_Ico (neg_le_neg (by exact_mod_cast hmm')) (by exact_mod_cast hmm')
  have hcover : ⋃ m, I m = univ := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt |t|
    exact mem_iUnion.2 ⟨m, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have key : ∀ m : ℕ, ∫⁻ t in I m, f t ≤ ∫⁻ x in U, ‖apGrad u x‖ₑ := by
    intro m
    have hR := hR2 hn hU (truncate m u) (hu.2 m)
    have hE : ∫⁻ x in U, ‖apGrad (truncate m u) x‖ₑ ≤ ∫⁻ x in U, ‖apGrad u x‖ₑ := by
      simpa only [ENNReal.rpow_one] using
        lintegral_apGrad_truncate_le (p := 1) hU hu.1 (Nat.cast_nonneg m) zero_le_one
    refine le_trans ?_ (hR.trans hE)
    refine (setLIntegral_mono' measurableSet_Ico fun t ht => ?_).trans
      (setLIntegral_le_lintegral _ _)
    refine measure_mono fun x hx =>
      ⟨⟨hx.1.1, ?_⟩, fun hxS => hx.2 (jumpSet_truncate_subset _ _ hxS)⟩
    rw [setOf_lt_truncate_eq ht.1 ht.2]
    exact hx.1.2
  calc ∫⁻ t, f t = ∫⁻ t in ⋃ m, I m, f t := by rw [hcover, Measure.restrict_univ]
    _ = ⨆ m, ∫⁻ t in I m, f t := setLIntegral_iUnion_of_directed f hmono.directed_le
    _ ≤ _ := iSup_le key

end GMTFoundations
