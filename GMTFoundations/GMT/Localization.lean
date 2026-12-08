/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Setup
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Localizing `ℋ^k` of finitely many sets to disjoint open sets

For measurable `J₁, …, J_d ⊆ Ω` (`Ω` open) with `ℋ^k(J_i) < ∞` and `η > 0` there are pairwise
disjoint open `U_i ⊆ Ω` with `ℋ^k(⋃ J_i) ≤ ∑ ℋ^k(J_i ∩ U_i) + η`
(`exists_disjoint_isOpen_hausdorffN_le`). With `k = n - 1` this localizes the jump sets of the
components of a vector-valued map to disjoint open sets.

The proof disjointifies the sets, chooses compact `K_i ⊆ A_i` by inner regularity of the finite
measure `ℋ^k ⌊ ⋃ J_i`, and separates the `K_i` by the open sets
`{x ∈ Ω | ∀ j ≠ i, infEDist x K_i < infEDist x K_j}`.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped ENNReal

public section

namespace GMTFoundations

variable {n : ℕ}

/-- Pairwise disjoint compact sets in an open set `Ω` have pairwise disjoint open neighbourhoods
inside `Ω`. -/
theorem exists_disjoint_isOpen_superset_of_isCompact {ι : Type*} [Finite ι] {Ω : Set (Rn n)}
    (hΩ : IsOpen Ω) (K : ι → Set (Rn n)) (hK : ∀ i, IsCompact (K i)) (hKΩ : ∀ i, K i ⊆ Ω)
    (hdisj : Pairwise (Disjoint on K)) :
    ∃ U : ι → Set (Rn n), (∀ i, IsOpen (U i)) ∧ (∀ i, U i ⊆ Ω) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise (Disjoint on U) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun i => Ω ∩ ⋂ j ∈ ({i}ᶜ : Set ι), {x | infEDist x (K i) < infEDist x (K j)},
    ?_, fun i => inter_subset_left, ?_, ?_⟩
  · intro i
    refine hΩ.inter ((Set.toFinite _).isOpen_biInter fun j _ => ?_)
    exact isOpen_lt (continuous_infEDist) (continuous_infEDist)
  · intro i x hx
    refine ⟨hKΩ i hx, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    intro j hj
    have h0 : infEDist x (K i) = 0 := infEDist_zero_of_mem hx
    have hxj : x ∉ K j := fun h => Set.disjoint_left.1 (hdisj (Ne.symm hj)) hx h
    have hpos : infEDist x (K j) ≠ 0 := fun h =>
      hxj (by simpa [(hK j).isClosed.closure_eq] using mem_closure_iff_infEDist_zero.2 h)
    rw [h0]; exact pos_iff_ne_zero.2 hpos
  · intro i j hij
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    have h1 := (mem_iInter₂.1 hxi.2) j (by simpa using hij.symm)
    have h2 := (mem_iInter₂.1 hxj.2) i (by simpa using hij)
    exact lt_asymm (show infEDist x (K i) < infEDist x (K j) from h1)
      (show infEDist x (K j) < infEDist x (K i) from h2)

/-- **Localization of `ℋ^k` to disjoint open sets** For measurable
`J_i ⊆ Ω` of finite `ℋ^k`-measure and `η > 0` there are pairwise disjoint open `U_i ⊆ Ω` with
`ℋ^k(⋃ J_i) ≤ ∑ ℋ^k(J_i ∩ U_i) + η`. -/
theorem exists_disjoint_isOpen_hausdorffN_le {d : ℕ} (k : ℕ) {Ω : Set (Rn n)} (hΩ : IsOpen Ω)
    (J : Fin d → Set (Rn n)) (hJm : ∀ i, MeasurableSet (J i)) (hJΩ : ∀ i, J i ⊆ Ω)
    (hJf : ∀ i, hausdorffN n k (J i) < ∞) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ U : Fin d → Set (Rn n), (∀ i, IsOpen (U i)) ∧ (∀ i, U i ⊆ Ω) ∧
      Pairwise (Disjoint on U) ∧
      hausdorffN n k (⋃ i, J i) ≤ ∑ i, hausdorffN n k (J i ∩ U i) + η := by
  classical
  set H := hausdorffN n k with hH
  set A : Fin d → Set (Rn n) := disjointed J with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i => by
    rw [hA, disjointed_eq_inter_compl]
    exact (hJm i).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hJm j).compl)
  have hAJ : ∀ i, A i ⊆ J i := fun i => disjointed_subset J i
  have hAdisj : Pairwise (Disjoint on A) := disjoint_disjointed J
  have hAU : ⋃ i, A i = ⋃ i, J i := iUnion_disjointed
  have hSm : MeasurableSet (⋃ i, J i) := MeasurableSet.iUnion hJm
  have hSfin : H (⋃ i, J i) < ∞ :=
    (measure_iUnion_le _).trans_lt
      ((tsum_fintype (L := .unconditional _) (fun i => H (J i))).symm ▸
        ENNReal.sum_lt_top.2 fun i _ => hJf i)
  have : IsFiniteMeasure (H.restrict (⋃ i, J i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hSfin⟩
  obtain ⟨ε, hε0, hεsum⟩ := ENNReal.exists_pos_sum_of_countable hη (Fin d)
  have hεsum' : ∑ i, (ε i : ℝ≥0∞) ≤ η := by
    exact (tsum_fintype (L := .unconditional _) (fun i => (ε i : ℝ≥0∞)) ▸ hεsum).le
  have hK : ∀ i, ∃ K ⊆ A i, IsCompact K ∧ H (A i) ≤ H K + ε i := by
    intro i
    have hAS : A i ⊆ ⋃ j, J j := fun x hx => mem_iUnion.2 ⟨i, hAJ i hx⟩
    have hne : (H.restrict (⋃ j, J j)) (A i) ≠ ∞ := by
      exact measure_ne_top _ _
    obtain ⟨K, hKA, hKc, hlt⟩ := (hAm i).exists_isCompact_lt_add hne (ENNReal.coe_pos.2 (hε0 i)).ne'
    refine ⟨K, hKA, hKc, ?_⟩
    have hKS : K ⊆ ⋃ j, J j := hKA.trans hAS
    rw [Measure.restrict_apply (hAm i), inter_eq_left.2 hAS] at hlt
    rw [Measure.restrict_apply hKc.measurableSet, inter_eq_left.2 hKS] at hlt
    exact hlt.le
  choose K hKA hKc hKle using hK
  obtain ⟨U, hUo, hUΩ, hKU, hUd⟩ := exists_disjoint_isOpen_superset_of_isCompact hΩ K hKc
    (fun i => (hKA i).trans ((hAJ i).trans (hJΩ i)))
    (fun i j hij => (hAdisj hij).mono (hKA i) (hKA j))
  refine ⟨U, hUo, hUΩ, hUd, ?_⟩
  calc H (⋃ i, J i) = H (⋃ i, A i) := by rw [hAU]
    _ = ∑ i, H (A i) := measure_iUnion hAdisj hAm |>.trans (tsum_fintype _)
    _ ≤ ∑ i, (H (J i ∩ U i) + ε i) := by
        refine Finset.sum_le_sum fun i _ => (hKle i).trans ?_
        gcongr
        exact subset_inter ((hKA i).trans (hAJ i)) (hKU i)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; gcongr

end GMTFoundations
