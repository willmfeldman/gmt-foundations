/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.ApproxGrad
public import GMTFoundations.FreeDiscontinuity.ApproxLimitCalculus

/-!
# Gluing affine images of a function along a finite partition

For a finite family `E : ι → Set ℝⁿ` of null-measurable, pairwise a.e.-disjoint sets and
coefficients `α c : ι → ℝ`, the glued function
`glueAffine E α c u = Σ_i (α_i u + c_i) 1_{E_i}` equals `α_i u + c_i` a.e. on `E_i`. Locality of
approximate limits and gradients (`FreeDiscontinuity/ApproxLimit.lean`,
`FreeDiscontinuity/ApproxGrad.lean`) then controls its jump set and approximate gradient. This is
the unconditional part of gluing along a Caccioppoli partition (`SBVGluingStatement`).

## Main results

* `ae_glueAffine_eq`: `glueAffine E α c u = α_i u + c_i` a.e. on `E_i`.
* `jumpSet_glueAffine_subset`: if the `E_i` cover the open set `U` a.e., then
  `S_w ∩ U ⊆ (S_u ∩ U) ∪ ⋃_i ∂ᵉE_i`.
* `ae_apGrad_glueAffine`: `∇w = α_i ∇u` a.e. on `E_i`.
* `ae_abs_glueAffine_le`: `|w| ≤ M` a.e. when `|α_i u + c_i| ≤ M` a.e. on each `E_i`.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The function `Σ_i (α_i u + c_i) 1_{E_i}` obtained by gluing the affine images
`α_i u + c_i` of `u` along the sets `E_i`. -/
def glueAffine (E : ι → Set (Rn n)) (α c : ι → ℝ) (u : Rn n → ℝ) : Rn n → ℝ :=
  fun y => ∑ i, (E i).indicator (fun z => α i * u z + c i) y

variable {E : ι → Set (Rn n)} {α c : ι → ℝ} {u : Rn n → ℝ} {x : Rn n}

/-- At a point lying in `E i` and in no other `E j`, the glued function is `α i u + c i`. -/
theorem glueAffine_apply_of_mem {i : ι} {y : Rn n} (hi : y ∈ E i)
    (hj : ∀ j, j ≠ i → y ∉ E j) : glueAffine E α c u y = α i * u y + c i := by
  rw [glueAffine, Finset.sum_eq_single i (fun j _ hji => indicator_of_notMem (hj j hji) _)
    (fun h => absurd (Finset.mem_univ i) h), indicator_of_mem hi]

/-- At a point lying in no `E i`, the glued function is `0`. -/
theorem glueAffine_apply_of_forall_notMem {y : Rn n} (h : ∀ i, y ∉ E i) :
    glueAffine E α c u y = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (h i) _

omit [Fintype ι] in
/-- For countably many pairwise a.e.-disjoint `E i`, a.e. point of `E i` lies in no other
`E j`. -/
theorem ae_notMem_of_pairwise_aedisjoint [Countable ι] (hd : Pairwise (AEDisjoint volume on E))
    (i : ι) :
    ∀ᵐ y ∂volume, y ∈ E i → ∀ j, j ≠ i → y ∉ E j := by
  have : ∀ᵐ y ∂volume, ∀ j, j ≠ i → y ∉ E i ∩ E j := by
    rw [ae_all_iff]
    intro j
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ h => absurd hji h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hd (Ne.symm hji))] with y hy _
      exact hy
  filter_upwards [this] with y hy hyi j hji hyj
  exact hy j hji ⟨hyi, hyj⟩

/-- **The glued function is `α i u + c i` a.e. on `E i`.** -/
theorem ae_glueAffine_eq (hd : Pairwise (AEDisjoint volume on E)) (i : ι) :
    ∀ᵐ y ∂volume, y ∈ E i → glueAffine E α c u y = α i * u y + c i := by
  filter_upwards [ae_notMem_of_pairwise_aedisjoint hd i] with y hy hyi
  exact glueAffine_apply_of_mem hyi (hy hyi)

/-- **Jump set of a glued function**: if the `E i` are null-measurable, pairwise a.e.-disjoint
and cover the open set `U` a.e., then `S_w ∩ U ⊆ (S_u ∩ U) ∪ ⋃_i ∂ᵉE_i`. At a point of `U`
outside every `∂ᵉE_i`, some `E i` has density `1` (otherwise all have density `0` and so does
their union, which covers `U` a.e.), and locality applies. -/
theorem jumpSet_glueAffine_subset (hE : ∀ i, NullMeasurableSet (E i) volume)
    (hd : Pairwise (AEDisjoint volume on E)) {U : Set (Rn n)} (hU : IsOpen U)
    (hcover : ∀ᵐ y ∂volume, y ∈ U → ∃ i, y ∈ E i) :
    jumpSet (glueAffine E α c u) ∩ U ⊆ (jumpSet u ∩ U) ∪ ⋃ i, essentialBoundary (E i) := by
  rintro x ⟨hx, hxU⟩
  by_cases hb : x ∈ ⋃ i, essentialBoundary (E i)
  · exact Or.inr hb
  refine Or.inl ⟨?_, hxU⟩
  simp only [mem_iUnion, essentialBoundary, mem_ofPred_eq, not_exists, not_and_or, not_not]
    at hb
  -- some `E i` has density `1` at `x`
  obtain ⟨i, hi⟩ : ∃ i, HasDensity (E i) x 1 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ i, HasDensity (E i) x 0 := fun i => (hb i).resolve_right (hnone i)
    refine not_hasDensity_univ_zero
      (((hasDensity_zero_iUnion h0).zero_union
        (hasDensity_compl_zero_of_isOpen hU hxU)).zero_of_ae_subset
          (eventuallySubset_iff.2 (hcover.mono fun y hy _ => ?_)))
    by_cases hyU : y ∈ U
    · obtain ⟨j, hj⟩ := hy hyU
      exact Or.inl (mem_iUnion.2 ⟨j, hj⟩)
    · exact Or.inr hyU
  rw [mem_jumpSet_congr_of_hasDensity_one (hE i) hi (ae_glueAffine_eq hd i)] at hx
  exact jumpSet_const_mul_add_subset (α i) (c i) hx

/-- **Approximate gradient of a glued function**: `∇w = α_i ∇u` a.e. on `E_i`. -/
theorem ae_apGrad_glueAffine (hE : ∀ i, NullMeasurableSet (E i) volume)
    (hd : Pairwise (AEDisjoint volume on E)) (i : ι) :
    ∀ᵐ x ∂volume, x ∈ E i → apGrad (glueAffine E α c u) x = α i • apGrad u x := by
  filter_upwards [ae_hasDensity_one (hE i)] with x hx hxi
  rw [apGrad_congr_of_hasDensity_one (hE i) (hx hxi) (ae_glueAffine_eq hd i)]
  exact apGrad_const_mul_add (α i) (c i)

/-- **Bounds for a glued function**: if `|α_i u + c_i| ≤ M` a.e. on each `E_i` and `M ≥ 0`, then
`|w| ≤ M` a.e. -/
theorem ae_abs_glueAffine_le (hd : Pairwise (AEDisjoint volume on E)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, ∀ᵐ y ∂volume, y ∈ E i → |α i * u y + c i| ≤ M) :
    ∀ᵐ y ∂volume, |glueAffine E α c u y| ≤ M := by
  filter_upwards [ae_all_iff.2 hb, ae_all_iff.2 (ae_glueAffine_eq (α := α) (c := c) (u := u) hd)]
    with y hyb hyw
  by_cases h : ∃ i, y ∈ E i
  · obtain ⟨i, hi⟩ := h
    rw [hyw i hi]
    exact hyb i hi
  · push Not at h
    rw [glueAffine_apply_of_forall_notMem h, abs_zero]
    exact hM

end GMTFoundations
