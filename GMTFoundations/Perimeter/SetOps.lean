/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Perimeter.ReducedBoundary
public import GMTFoundations.Perimeter.EssentialBoundary
public import GMTFoundations.Perimeter.Structure
public import GMTFoundations.Perimeter.GaussGreenPair.WeightedTV

/-!
# Set algebra for the essential boundary

Densities and the essential boundary `∂ᵉE = {x | E has neither density 0 nor density 1 at x}`
interact with the Boolean operations on sets by pure density arguments (no perimeter is
involved). This file collects these facts.

## Main results

* `hasDensity_congr_ae`, `essentialBoundary_congr_ae`: `∂ᵉ` only depends on the a.e. class.
* `essentialBoundary_compl`: `∂ᵉEᶜ = ∂ᵉE` (null-measurable `E`).
* `essentialBoundary_union_subset`, `essentialBoundary_biUnion_subset`,
  `essentialBoundary_inter_subset`, `essentialBoundary_diff_subset`: the essential boundary of a
  union, intersection, difference, finite union lies in the union of the essential boundaries.
* `mem_essentialBoundary_inter_of_mem_union`: a point of both `∂ᵉ(A ∪ B)` and `∂ᵉ(A ∩ B)` lies in
  `∂ᵉA ∩ ∂ᵉB`.
* `hausdorffN_essentialBoundary_union_add_inter_le`: submodularity
  `ℋ^{n-1}(V ∩ ∂ᵉ(A ∪ B)) + ℋ^{n-1}(V ∩ ∂ᵉ(A ∩ B)) ≤ ℋ^{n-1}(V ∩ ∂ᵉA) + ℋ^{n-1}(V ∩ ∂ᵉB)`,
  and the finite union/intersection bound
  `hausdorffN_essentialBoundary_biUnion_inter_le`.
* `HasDensity.union`, `HasDensity.biUnion_finset`: densities of a.e. disjoint sets add.
* `exists_unique_hasDensity_one_or_mem_essentialBoundary`: for a finite a.e. partition of an open
  set `V`, every `x ∈ V` either lies in `⋃ᵢ ∂ᵉEᵢ` or has density `1` for exactly one `Eᵢ`.
* `totalVariationOn_indicator_eq_hausdorffN`: `P(E; V) = ℋ^{n-1}(V ∩ ∂ᵉE)` for `E` of locally
  finite perimeter in an open `Ω ⊇ V`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

@[expose] public section

namespace GMTFoundations

variable {n : ℕ}

/-! ### Density ratios -/

/-- The real density ratio `|E ∩ B_r(x)| / |B_r(x)|`. -/
private noncomputable def densityRatio (E : Set (Rn n)) (x : Rn n) (r : ℝ) : ℝ :=
  (volume (E ∩ ball x r)).toReal / (volume (ball x r)).toReal

private theorem hasDensity_iff_tendsto_densityRatio {E : Set (Rn n)} {x : Rn n} {d : ℝ} :
    HasDensity E x d ↔ Tendsto (densityRatio E x) (𝓝[>] 0) (𝓝 d) := Iff.rfl

private theorem volume_ball_toReal_pos (x : Rn n) {r : ℝ} (hr : 0 < r) :
    0 < (volume (ball x r)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

private theorem volume_inter_ball_ne_top (E : Set (Rn n)) (x : Rn n) (r : ℝ) :
    volume (E ∩ ball x r) ≠ ∞ :=
  ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne

private theorem densityRatio_nonneg (E : Set (Rn n)) (x : Rn n) (r : ℝ) :
    0 ≤ densityRatio E x r :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem densityRatio_le_one' (E : Set (Rn n)) (x : Rn n) {r : ℝ} (hr : 0 < r) :
    densityRatio E x r ≤ 1 := by
  rw [densityRatio, div_le_one (volume_ball_toReal_pos x hr)]
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)

private theorem densityRatio_mono {E F : Set (Rn n)} (h : E ⊆ F) (x : Rn n) (r : ℝ) :
    densityRatio E x r ≤ densityRatio F x r :=
  div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (volume_inter_ball_ne_top F x r)
      (measure_mono (inter_subset_inter_left _ h))) ENNReal.toReal_nonneg

private theorem densityRatio_union_le (A B : Set (Rn n)) (x : Rn n) (r : ℝ) :
    densityRatio (A ∪ B) x r ≤ densityRatio A x r + densityRatio B x r := by
  rw [densityRatio, densityRatio, densityRatio, ← add_div]
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_add (volume_inter_ball_ne_top A x r) (volume_inter_ball_ne_top B x r)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨volume_inter_ball_ne_top A x r, volume_inter_ball_ne_top B x r⟩) ?_
  rw [union_inter_distrib_right]
  exact measure_union_le _ _

/-- Density does not depend on the a.e. class of the set. -/
theorem hasDensity_congr_ae {E F : Set (Rn n)} (h : E =ᵐ[volume] F) {x : Rn n} {d : ℝ} :
    HasDensity E x d ↔ HasDensity F x d := by
  have : ∀ r, volume (E ∩ ball x r) = volume (F ∩ ball x r) := fun r =>
    measure_congr (h.inter (Eq.eventuallyEqSet rfl))
  simp only [HasDensity, this]

/-- Uniqueness of the density. -/
theorem HasDensity.unique {E : Set (Rn n)} {x : Rn n} {d d' : ℝ} (h : HasDensity E x d)
    (h' : HasDensity E x d') : d = d' :=
  tendsto_nhds_unique h h'

theorem hasDensity_empty {x : Rn n} : HasDensity (∅ : Set (Rn n)) x 0 := by
  simp [HasDensity]

theorem hasDensity_univ {x : Rn n} : HasDensity (univ : Set (Rn n)) x 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp [(volume_ball_toReal_pos x hr).ne']

/-- Density `1` passes to supersets. -/
theorem HasDensity.mono_one {E F : Set (Rn n)} {x : Rn n} (h : HasDensity E x 1) (hEF : E ⊆ F) :
    HasDensity F x 1 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (Eventually.of_forall fun r => densityRatio_mono hEF x r)
    (by filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using densityRatio_le_one' F x hr)

/-- Density `0` passes to subsets. -/
theorem HasDensity.mono_zero {E F : Set (Rn n)} {x : Rn n} (h : HasDensity F x 0) (hEF : E ⊆ F) :
    HasDensity E x 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun r => densityRatio_nonneg E x r)
    (Eventually.of_forall fun r => densityRatio_mono hEF x r)

/-- The union of two sets of density `0` has density `0`. -/
theorem HasDensity.union_zero {A B : Set (Rn n)} {x : Rn n} (hA : HasDensity A x 0)
    (hB : HasDensity B x 0) : HasDensity (A ∪ B) x 0 := by
  have := hA.add hB
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    (Eventually.of_forall fun r => densityRatio_nonneg _ x r)
    (Eventually.of_forall fun r => densityRatio_union_le A B x r)

/-! ### Essential boundary: congruence, complement -/

/-- `∂ᵉE` depends only on the a.e. class of `E`. -/
theorem essentialBoundary_congr_ae {E F : Set (Rn n)} (h : E =ᵐ[volume] F) :
    essentialBoundary E = essentialBoundary F := by
  ext x
  simp only [essentialBoundary, mem_ofPred_eq, hasDensity_congr_ae h]

theorem notMem_essentialBoundary_iff {E : Set (Rn n)} {x : Rn n} :
    x ∉ essentialBoundary E ↔ HasDensity E x 0 ∨ HasDensity E x 1 := by
  simp only [essentialBoundary, mem_ofPred_eq, not_and_or, not_not]

theorem essentialBoundary_empty : essentialBoundary (∅ : Set (Rn n)) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  exact notMem_essentialBoundary_iff.2 (Or.inl hasDensity_empty)

theorem essentialBoundary_univ : essentialBoundary (univ : Set (Rn n)) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  exact notMem_essentialBoundary_iff.2 (Or.inr hasDensity_univ)

/-- **The essential boundary of the complement.** `∂ᵉEᶜ = ∂ᵉE` for null-measurable `E`. -/
theorem essentialBoundary_compl {E : Set (Rn n)} (hE : NullMeasurableSet E volume) :
    essentialBoundary Eᶜ = essentialBoundary E := by
  ext x
  have h1 := hasDensity_compl_zero_iff hE (x := x)
  have h2 := hasDensity_compl_zero_iff hE.compl (x := x)
  rw [compl_compl] at h2
  simp only [essentialBoundary, mem_ofPred_eq, h1, ← h2, and_comm]

/-! ### Essential boundary of unions, intersections, differences -/

/-- **The essential boundary of a union.** `∂ᵉ(A ∪ B) ⊆ ∂ᵉA ∪ ∂ᵉB` (no measurability needed). -/
theorem essentialBoundary_union_subset (A B : Set (Rn n)) :
    essentialBoundary (A ∪ B) ⊆ essentialBoundary A ∪ essentialBoundary B := by
  intro x hx
  by_contra hxn
  rw [mem_union, not_or] at hxn
  rcases notMem_essentialBoundary_iff.1 hxn.1 with hA | hA <;>
    rcases notMem_essentialBoundary_iff.1 hxn.2 with hB | hB
  · exact (notMem_essentialBoundary_iff.2 (Or.inl (hA.union_zero hB)) hx).elim
  · exact (notMem_essentialBoundary_iff.2 (Or.inr (hB.mono_one subset_union_right)) hx).elim
  · exact (notMem_essentialBoundary_iff.2 (Or.inr (hA.mono_one subset_union_left)) hx).elim
  · exact (notMem_essentialBoundary_iff.2 (Or.inr (hA.mono_one subset_union_left)) hx).elim

/-- **The essential boundary of a finite union.** -/
theorem essentialBoundary_biUnion_subset {ι : Type*} (s : Finset ι) (E : ι → Set (Rn n)) :
    essentialBoundary (⋃ i ∈ s, E i) ⊆ ⋃ i ∈ s, essentialBoundary (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [essentialBoundary_empty]
  | insert a s ha ih =>
    intro x hx
    rw [Finset.set_biUnion_insert] at hx ⊢
    rcases essentialBoundary_union_subset _ _ hx with h | h
    · exact Or.inl h
    · exact Or.inr (ih h)

/-- **The essential boundary of an intersection** (null-measurable sets). -/
theorem essentialBoundary_inter_subset {A B : Set (Rn n)} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) :
    essentialBoundary (A ∩ B) ⊆ essentialBoundary A ∪ essentialBoundary B := by
  have h : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by rw [compl_union, compl_compl, compl_compl]
  rw [h, essentialBoundary_compl (hA.compl.union hB.compl), ← essentialBoundary_compl hA,
    ← essentialBoundary_compl hB]
  exact essentialBoundary_union_subset _ _

/-- **The essential boundary of a difference** (null-measurable sets). -/
theorem essentialBoundary_diff_subset {A B : Set (Rn n)} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) :
    essentialBoundary (A \ B) ⊆ essentialBoundary A ∪ essentialBoundary B := by
  rw [sdiff_eq, ← essentialBoundary_compl hB]
  exact essentialBoundary_inter_subset hA hB.compl

/-- **The essential boundary of a finite intersection.** -/
theorem essentialBoundary_biInter_subset {ι : Type*} (s : Finset ι) {E : ι → Set (Rn n)}
    (hE : ∀ i ∈ s, NullMeasurableSet (E i) volume) :
    essentialBoundary (⋂ i ∈ s, E i) ⊆ ⋃ i ∈ s, essentialBoundary (E i) := by
  have h : (⋂ i ∈ s, E i) = (⋃ i ∈ s, (E i)ᶜ)ᶜ := by simp
  have hm : NullMeasurableSet (⋃ i ∈ s, (E i)ᶜ) volume :=
    NullMeasurableSet.biUnion s.countable_toSet fun i hi => (hE i hi).compl
  rw [h, essentialBoundary_compl hm]
  refine (essentialBoundary_biUnion_subset s _).trans (iUnion₂_mono fun i hi => ?_)
  rw [essentialBoundary_compl (hE i hi)]

/-- A point of `∂ᵉ(A ∪ B) ∩ ∂ᵉ(A ∩ B)` lies in `∂ᵉA ∩ ∂ᵉB` (no measurability needed). -/
theorem mem_essentialBoundary_inter_of_mem_union (A B : Set (Rn n)) {x : Rn n}
    (hU : x ∈ essentialBoundary (A ∪ B)) (hI : x ∈ essentialBoundary (A ∩ B)) :
    x ∈ essentialBoundary A ∧ x ∈ essentialBoundary B := by
  refine ⟨?_, ?_⟩ <;> by_contra h <;> rcases notMem_essentialBoundary_iff.1 h with h0 | h1
  · exact (notMem_essentialBoundary_iff.2 (Or.inl (h0.mono_zero inter_subset_left)) hI)
  · exact (notMem_essentialBoundary_iff.2 (Or.inr (h1.mono_one subset_union_left)) hU)
  · exact (notMem_essentialBoundary_iff.2 (Or.inl (h0.mono_zero inter_subset_right)) hI)
  · exact (notMem_essentialBoundary_iff.2 (Or.inr (h1.mono_one subset_union_right)) hU)

/-! ### Hausdorff measure of essential boundaries of set operations -/

/-- **Submodularity of `ℋ^{n-1}(V ∩ ∂ᵉ ·)`**: for null-measurable `A`, `B` and measurable `V`,
`ℋ^{n-1}(V ∩ ∂ᵉ(A ∪ B)) + ℋ^{n-1}(V ∩ ∂ᵉ(A ∩ B)) ≤ ℋ^{n-1}(V ∩ ∂ᵉA) + ℋ^{n-1}(V ∩ ∂ᵉB)`.
This is a purely set-theoretic statement: `1_{∂ᵉ(A∪B)} + 1_{∂ᵉ(A∩B)} ≤ 1_{∂ᵉA} + 1_{∂ᵉB}`. -/
theorem hausdorffN_essentialBoundary_union_add_inter_le {A B : Set (Rn n)}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume) {V : Set (Rn n)}
    (hV : MeasurableSet V) (d : ℕ) :
    hausdorffN n d (V ∩ essentialBoundary (A ∪ B)) + hausdorffN n d (V ∩ essentialBoundary (A ∩ B))
      ≤ hausdorffN n d (V ∩ essentialBoundary A) + hausdorffN n d (V ∩ essentialBoundary B) := by
  set μ := hausdorffN n d
  have h1 := measure_union_add_inter (μ := μ) (V ∩ essentialBoundary (A ∪ B))
    (hV.inter (measurableSet_essentialBoundary (A ∩ B)))
  have h2 := measure_union_add_inter (μ := μ) (V ∩ essentialBoundary A)
    (hV.inter (measurableSet_essentialBoundary B))
  rw [← h1, ← h2]
  refine add_le_add (measure_mono ?_) (measure_mono ?_)
  · rintro x (⟨hxV, hx⟩ | ⟨hxV, hx⟩)
    · rcases essentialBoundary_union_subset A B hx with h | h
      exacts [Or.inl ⟨hxV, h⟩, Or.inr ⟨hxV, h⟩]
    · rcases essentialBoundary_inter_subset hA hB hx with h | h
      exacts [Or.inl ⟨hxV, h⟩, Or.inr ⟨hxV, h⟩]
  · exact fun x hx => ⟨⟨hx.1.1, (mem_essentialBoundary_inter_of_mem_union A B hx.1.2 hx.2.2).1⟩,
      hx.1.1, (mem_essentialBoundary_inter_of_mem_union A B hx.1.2 hx.2.2).2⟩

/-- `ℋ^{d}(V ∩ ∂ᵉ(A ∪ B)) ≤ ℋ^{d}(V ∩ ∂ᵉA) + ℋ^{d}(V ∩ ∂ᵉB)`, for any measure. -/
theorem measure_inter_essentialBoundary_union_le (μ : Measure (Rn n)) (V A B : Set (Rn n)) :
    μ (V ∩ essentialBoundary (A ∪ B)) ≤ μ (V ∩ essentialBoundary A) + μ (V ∩ essentialBoundary B) :=
  calc μ (V ∩ essentialBoundary (A ∪ B))
      ≤ μ (V ∩ essentialBoundary A ∪ V ∩ essentialBoundary B) := by
        refine measure_mono fun x hx => ?_
        rcases essentialBoundary_union_subset A B hx.2 with h | h
        exacts [Or.inl ⟨hx.1, h⟩, Or.inr ⟨hx.1, h⟩]
    _ ≤ _ := measure_union_le _ _

/-- `ℋ^{d}(V ∩ ∂ᵉ(A ∩ B)) ≤ ℋ^{d}(V ∩ ∂ᵉA) + ℋ^{d}(V ∩ ∂ᵉB)`. -/
theorem hausdorffN_essentialBoundary_inter_le {A B : Set (Rn n)}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume) (V : Set (Rn n))
    (d : ℕ) :
    hausdorffN n d (V ∩ essentialBoundary (A ∩ B)) ≤
      hausdorffN n d (V ∩ essentialBoundary A) + hausdorffN n d (V ∩ essentialBoundary B) :=
  calc hausdorffN n d (V ∩ essentialBoundary (A ∩ B))
      ≤ hausdorffN n d (V ∩ essentialBoundary A ∪ V ∩ essentialBoundary B) := by
        refine measure_mono fun x hx => ?_
        rcases essentialBoundary_inter_subset hA hB hx.2 with h | h
        exacts [Or.inl ⟨hx.1, h⟩, Or.inr ⟨hx.1, h⟩]
    _ ≤ _ := measure_union_le _ _

/-- `ℋ^{d}(V ∩ ∂ᵉ(A \ B)) ≤ ℋ^{d}(V ∩ ∂ᵉA) + ℋ^{d}(V ∩ ∂ᵉB)`. -/
theorem hausdorffN_essentialBoundary_diff_le {A B : Set (Rn n)}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume) (V : Set (Rn n))
    (d : ℕ) :
    hausdorffN n d (V ∩ essentialBoundary (A \ B)) ≤
      hausdorffN n d (V ∩ essentialBoundary A) + hausdorffN n d (V ∩ essentialBoundary B) :=
  calc hausdorffN n d (V ∩ essentialBoundary (A \ B))
      ≤ hausdorffN n d (V ∩ essentialBoundary A ∪ V ∩ essentialBoundary B) := by
        refine measure_mono fun x hx => ?_
        rcases essentialBoundary_diff_subset hA hB hx.2 with h | h
        exacts [Or.inl ⟨hx.1, h⟩, Or.inr ⟨hx.1, h⟩]
    _ ≤ _ := measure_union_le _ _

/-- **Finite unions.** `ℋ^{d}(V ∩ ∂ᵉ ⋃_{i∈s} Eᵢ) ≤ Σ_{i∈s} ℋ^{d}(V ∩ ∂ᵉEᵢ)`. -/
theorem measure_inter_essentialBoundary_biUnion_le {ι : Type*} (μ : Measure (Rn n))
    (s : Finset ι) (V : Set (Rn n)) (E : ι → Set (Rn n)) :
    μ (V ∩ essentialBoundary (⋃ i ∈ s, E i)) ≤ ∑ i ∈ s, μ (V ∩ essentialBoundary (E i)) :=
  calc μ (V ∩ essentialBoundary (⋃ i ∈ s, E i))
      ≤ μ (⋃ i ∈ s, V ∩ essentialBoundary (E i)) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (essentialBoundary_biUnion_subset s E hx.2)
        exact mem_iUnion₂.2 ⟨i, hi, hx.1, h⟩
    _ ≤ _ := measure_biUnion_finset_le s _

/-- **Finite unions of intersections.**
`ℋ^{d}(V ∩ ∂ᵉ ⋃_{i∈s} (Eᵢ ∩ Fᵢ)) ≤ Σ_{i∈s} (ℋ^{d}(V ∩ ∂ᵉEᵢ) + ℋ^{d}(V ∩ ∂ᵉFᵢ))`. -/
theorem hausdorffN_essentialBoundary_biUnion_inter_le {ι : Type*} (s : Finset ι)
    {E F : ι → Set (Rn n)} (hE : ∀ i ∈ s, NullMeasurableSet (E i) volume)
    (hF : ∀ i ∈ s, NullMeasurableSet (F i) volume) (V : Set (Rn n)) (d : ℕ) :
    hausdorffN n d (V ∩ essentialBoundary (⋃ i ∈ s, (E i ∩ F i))) ≤
      ∑ i ∈ s, (hausdorffN n d (V ∩ essentialBoundary (E i)) +
        hausdorffN n d (V ∩ essentialBoundary (F i))) :=
  (measure_inter_essentialBoundary_biUnion_le _ s V _).trans
    (Finset.sum_le_sum fun i hi => hausdorffN_essentialBoundary_inter_le (hE i hi) (hF i hi) V d)

/-! ### Densities of a.e. disjoint sets add -/

/-- **Densities add** for a.e. disjoint sets. -/
theorem HasDensity.union {A B : Set (Rn n)} {x : Rn n} {a b : ℝ} (hA : HasDensity A x a)
    (hB : HasDensity B x b) (hd : AEDisjoint volume A B) (hBm : NullMeasurableSet B volume) :
    HasDensity (A ∪ B) x (a + b) := by
  refine (hA.add hB).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  change densityRatio A x r + densityRatio B x r = densityRatio (A ∪ B) x r
  rw [densityRatio, densityRatio, densityRatio, ← add_div, union_inter_distrib_right,
    measure_union₀ (hBm.inter measurableSet_ball.nullMeasurableSet)
      (hd.mono inter_subset_left inter_subset_left),
    ENNReal.toReal_add (volume_inter_ball_ne_top A x r) (volume_inter_ball_ne_top B x r)]

/-- **Densities add** over a finite family of pairwise a.e. disjoint null-measurable sets. -/
theorem HasDensity.biUnion_finset {ι : Type*} {s : Finset ι} {E : ι → Set (Rn n)} {x : Rn n}
    {d : ι → ℝ} (hE : ∀ i ∈ s, HasDensity (E i) x (d i))
    (hd : (s : Set ι).Pairwise fun i j => AEDisjoint volume (E i) (E j))
    (hm : ∀ i ∈ s, NullMeasurableSet (E i) volume) :
    HasDensity (⋃ i ∈ s, E i) x (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDensity_empty (x := x))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : (s : Set ι).Pairwise fun i j => AEDisjoint volume (E i) (E j) :=
      hd.mono (by simp)
    refine (hE a (by simp)).union (ih (fun i hi => hE i (by simp [hi])) hs
      (fun i hi => hm i (by simp [hi]))) ?_ ?_
    · have : ∀ i ∈ s, AEDisjoint volume (E a) (E i) := fun i hi =>
        hd (by simp) (by simp [hi]) (fun h => ha (h ▸ hi))
      change volume (E a ∩ ⋃ i ∈ s, E i) = 0
      rw [inter_iUnion₂]
      exact (measure_biUnion_null_iff s.countable_toSet).2 fun i hi => (this i hi).eq
    · exact NullMeasurableSet.biUnion s.countable_toSet fun i hi => hm i (by simp [hi])

/-- A set that fills an open set `V` up to a null set has density `1` at every point of `V`. -/
theorem hasDensity_one_of_volume_diff_eq_zero {V F : Set (Rn n)} (hV : IsOpen V)
    (hF : volume (V \ F) = 0) {x : Rn n} (hx : x ∈ V) : HasDensity F x 1 := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r (hr : r ∈ Ioo 0 ε)
  have hrV : ball x r ⊆ V := (ball_subset_ball hr.2.le).trans hεV
  have h1 : volume (F ∩ ball x r) = volume (ball x r) := by
    refine le_antisymm (measure_mono inter_subset_right) ?_
    calc volume (ball x r) ≤ volume (F ∩ ball x r ∪ (V \ F)) := by
          refine measure_mono fun y hy => ?_
          by_cases hyF : y ∈ F
          · exact Or.inl ⟨hyF, hy⟩
          · exact Or.inr ⟨hrV hy, hyF⟩
      _ ≤ volume (F ∩ ball x r) + volume (V \ F) := measure_union_le _ _
      _ = _ := by rw [hF, add_zero]
  simp [h1, (volume_ball_toReal_pos x hr.1).ne']

/-- If values in `{0, 1}` over a finite index set add up to `1`, exactly one of them is `1`. -/
theorem existsUnique_eq_one_of_sum_eq_one {ι : Type*} {s : Finset ι} {d : ι → ℝ}
    (h01 : ∀ i ∈ s, d i = 0 ∨ d i = 1) (hsum : ∑ i ∈ s, d i = 1) :
    ∃! i, i ∈ s ∧ d i = 1 := by
  classical
  obtain ⟨i, hi, hdi⟩ : ∃ i ∈ s, d i = 1 := by
    by_contra! h
    have h0 : ∀ i ∈ s, d i = 0 := fun i hi => (h01 i hi).resolve_right (h i hi)
    rw [Finset.sum_eq_zero h0] at hsum
    exact zero_ne_one hsum
  refine ⟨i, ⟨hi, hdi⟩, fun j ⟨hj, hdj⟩ => ?_⟩
  by_contra hji
  have h2 : d i + d j ≤ ∑ k ∈ s, d k := by
    rw [← Finset.sum_pair (Ne.symm hji)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff, hi, hj])
      fun k hk _ => (h01 k hk).elim (fun h => h.ge) fun h => h ▸ zero_le_one
  rw [hdi, hdj, hsum] at h2
  norm_num at h2

/-- **Finite partitions: densities at a point of the partitioned open set.** Let `V` be open and
`E_i`, `i ∈ s` (finite), pairwise a.e. disjoint null-measurable sets covering `V` a.e.
Then every `x ∈ V` either lies in `⋃ᵢ ∂ᵉEᵢ` or has density `1` for exactly one `Eᵢ`. -/
theorem exists_unique_hasDensity_one_or_mem_essentialBoundary {ι : Type*} (s : Finset ι)
    {E : ι → Set (Rn n)} {V : Set (Rn n)} (hV : IsOpen V)
    (hm : ∀ i ∈ s, NullMeasurableSet (E i) volume)
    (hd : (s : Set ι).Pairwise fun i j => AEDisjoint volume (E i) (E j))
    (hcov : volume (V \ ⋃ i ∈ s, E i) = 0) {x : Rn n} (hx : x ∈ V) :
    x ∈ (⋃ i ∈ s, essentialBoundary (E i)) ∨ ∃! i, i ∈ s ∧ HasDensity (E i) x 1 := by
  classical
  by_cases hxb : x ∈ ⋃ i ∈ s, essentialBoundary (E i)
  · exact Or.inl hxb
  refine Or.inr ?_
  have hdens : ∀ i ∈ s, HasDensity (E i) x (if HasDensity (E i) x 1 then 1 else 0) := by
    intro i hi
    have : x ∉ essentialBoundary (E i) := fun h => hxb (mem_iUnion₂.2 ⟨i, hi, h⟩)
    by_cases h1 : HasDensity (E i) x 1
    · simp [h1]
    · simpa [h1] using (notMem_essentialBoundary_iff.1 this).resolve_right h1
  have hsum := (HasDensity.biUnion_finset hdens hd hm).unique
    (hasDensity_one_of_volume_diff_eq_zero hV hcov hx)
  obtain ⟨i, ⟨hi, hdi⟩, hu⟩ := existsUnique_eq_one_of_sum_eq_one
    (fun i _ => by by_cases h : HasDensity (E i) x 1 <;> simp [h]) hsum
  have hmem : ∀ j, (j ∈ s ∧ (if HasDensity (E j) x 1 then (1 : ℝ) else 0) = 1) ↔
      (j ∈ s ∧ HasDensity (E j) x 1) := fun j => by
    by_cases h : HasDensity (E j) x 1 <;> simp [h]
  refine ⟨i, (hmem i).1 ⟨hi, hdi⟩, fun j hj => hu j ((hmem j).2 hj)⟩

/-! ### Perimeter as `ℋ^{n-1}` of the essential boundary -/

/-- **The perimeter in an open set is `ℋ^{n-1}` of the essential boundary there.** For a measurable
`E` of locally finite perimeter in an open `Ω`, and open `V ⊆ Ω`,
`totalVariationOn V χ_E = ℋ^{n-1}(V ∩ ∂ᵉE)`. -/
theorem totalVariationOn_indicator_eq_hausdorffN (hn : 2 ≤ n) {Ω E V : Set (Rn n)}
    (hΩ : IsOpen Ω) (hE : MeasurableSet E) (hP : HasLocallyFinitePerimeter Ω E)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) :
    totalVariationOn V (E.indicator 1) = hausdorffN n (n - 1) (V ∩ essentialBoundary E) := by
  obtain ⟨μ, ν, h⟩ := hP
  rw [h.totalVariationOn_indicator_eq hE hV hVΩ, IsGaussGreenPair.eq_hausdorffN_restrict hn hΩ hE h,
    Measure.restrict_apply hV.measurableSet]
  congr 1
  ext x
  have := @hVΩ x
  simp only [mem_inter_iff]
  tauto

end GMTFoundations
