/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# List lemmas for chains of cubes

Generic list lemmas used in the chain step of the proof of
the Hurri-Syrjänen inequality (R. Hurri-Syrjänen,
*An improved Poincaré inequality*, Proc. AMS 120 (1994) 213–222).

* `exists_nodup_sublist_isChain`: **loop erasure.** Every `R`-chain contains, as a sublist, a
  duplicate-free `R`-chain with the same first and last entries.
* `enorm_sub_le_two_mul_sum_of_isChain`: **telescoping.** If `‖v i - v j‖ₑ ≤ a i + a j` along
  every link of a chain from `i` to `j`, then `‖v i - v j‖ₑ ≤ 2 Σ_{k ∈ l} a k`.
* `sum_map_le_tsum_of_nodup`, `sum_map_le_tsum_indicator_of_nodup`: the sum over a
  duplicate-free list is at most the `tsum` over any set containing it; in the second form the
  terms are indicators `(B i).indicator (fun _ ↦ a i) x` of sets `B i` containing `x`.

Imports Mathlib only (written for later upstreaming).
-/

open Set
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {ι : Type*}

/-- **Loop erasure.** An `R`-chain `l` contains a duplicate-free `R`-chain, as a sublist, with the
same first and last entries. -/
theorem exists_nodup_sublist_isChain {R : ι → ι → Prop} :
    ∀ {l : List ι}, l.IsChain R → ∃ l' : List ι, l'.Nodup ∧ l'.Sublist l ∧ l'.IsChain R ∧
      l'.head? = l.head? ∧ l'.getLast? = l.getLast?
  | [], _ => ⟨[], List.nodup_nil, List.Sublist.slnil, List.IsChain.nil, rfl, rfl⟩
  | a :: rest, hl => by
    obtain ⟨r, hnd, hsub, hch, hhd, hlast⟩ := exists_nodup_sublist_isChain (l := rest) hl.tail
    by_cases ha : a ∈ r
    · obtain ⟨u, v, rfl⟩ := List.mem_iff_append.1 ha
      have hsuf : a :: v <:+ u ++ a :: v := List.suffix_append u _
      refine ⟨a :: v, hsuf.nodup hnd, ?_, hch.suffix hsuf, rfl, ?_⟩
      · exact (((List.sublist_cons_self a v).trans (List.sublist_append_right u _)).trans
          hsub).cons_cons a
      · rw [List.getLast?_cons, List.getLast?_cons]
        rw [List.getLast?_append, List.getLast?_cons] at hlast
        rw [Option.some_or] at hlast
        rw [← hlast, Option.getD_some]
    · refine ⟨a :: r, List.nodup_cons.2 ⟨ha, hnd⟩, hsub.cons_cons a, ?_, rfl, ?_⟩
      · rw [List.isChain_cons] at hl ⊢
        exact ⟨by rw [hhd]; exact hl.1, hch⟩
      · rw [List.getLast?_cons, List.getLast?_cons, hlast]

/-- The induction behind `enorm_sub_le_two_mul_sum_of_isChain`. -/
theorem enorm_sub_add_le_two_mul_sum_of_isChain {G : Type*} [SeminormedAddCommGroup G]
    {v : ι → G} {a : ι → ℝ≥0∞} {R : ι → ι → Prop}
    (hR : ∀ i j, R i j → ‖v i - v j‖ₑ ≤ a i + a j) :
    ∀ {l : List ι}, l.IsChain R → ∀ {i j : ι}, l.head? = some i → l.getLast? = some j →
      ‖v i - v j‖ₑ + (a i + a j) ≤ 2 * (l.map a).sum
  | [], _, _, _, hi, _ => by simp at hi
  | [b], _, i, j, hi, hj => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hi hj
    subst hi hj
    simp [two_mul]
  | b :: c :: rest, hl, i, j, hi, hj => by
    simp only [List.head?_cons, Option.some.injEq] at hi
    subst hi
    rw [List.isChain_cons_cons] at hl
    rw [List.getLast?_cons_cons] at hj
    have ih := enorm_sub_add_le_two_mul_sum_of_isChain hR hl.2 (List.head?_cons ..) hj
    have htri : ‖v b - v j‖ₑ ≤ ‖v b - v c‖ₑ + ‖v c - v j‖ₑ := by
      simpa using eNorm_add_le (v b - v c) (v c - v j)
    have h1 := hR b c hl.1
    rw [List.map_cons, List.sum_cons, mul_add]
    calc ‖v b - v j‖ₑ + (a b + a j)
        ≤ a b + a c + ‖v c - v j‖ₑ + (a b + a j) := by gcongr; exact htri.trans (by gcongr)
      _ = 2 * a b + (‖v c - v j‖ₑ + (a c + a j)) := by ring
      _ ≤ 2 * a b + 2 * (List.map a (c :: rest)).sum := by gcongr

/-- **Telescoping along a chain.** If `‖v i - v j‖ₑ ≤ a i + a j` whenever `R i j`, then along an
`R`-chain `l` from `i` to `j` we get `‖v i - v j‖ₑ ≤ 2 Σ_{k ∈ l} a k`. -/
theorem enorm_sub_le_two_mul_sum_of_isChain {G : Type*} [SeminormedAddCommGroup G]
    {v : ι → G} {a : ι → ℝ≥0∞} {R : ι → ι → Prop}
    (hR : ∀ i j, R i j → ‖v i - v j‖ₑ ≤ a i + a j) {l : List ι} (hl : l.IsChain R) {i j : ι}
    (hi : l.head? = some i) (hj : l.getLast? = some j) :
    ‖v i - v j‖ₑ ≤ 2 * (l.map a).sum :=
  le_self_add.trans (enorm_sub_add_le_two_mul_sum_of_isChain hR hl hi hj)

/-- The sum of `a` over a duplicate-free list is at most the `tsum` of `a` over any set
containing the list. -/
theorem sum_map_le_tsum_of_nodup {l : List ι} (hl : l.Nodup) {S : Set ι} (hS : ∀ i ∈ l, i ∈ S)
    (a : ι → ℝ≥0∞) : (l.map a).sum ≤ ∑' i : S, a i := by
  classical
  rw [← List.sum_toFinset a hl, tsum_subtype S a]
  calc ∑ i ∈ l.toFinset, a i = ∑ i ∈ l.toFinset, S.indicator a i :=
        Finset.sum_congr rfl fun i hi ↦
          (indicator_of_mem (hS i (List.mem_toFinset.1 hi)) a).symm
    _ ≤ ∑' i, S.indicator a i := sum_le_tsum _

/-- Indicator form of `sum_map_le_tsum_of_nodup`: if `x ∈ B i` for every `i` in a duplicate-free
list `l ⊆ S`, then `Σ_{i ∈ l} a i ≤ Σ'_{i ∈ S} a i 1_{B i}(x)`. -/
theorem sum_map_le_tsum_indicator_of_nodup {X : Type*} {l : List ι} (hl : l.Nodup) {S : Set ι}
    (hS : ∀ i ∈ l, i ∈ S) {B : ι → Set X} {x : X} (hx : ∀ i ∈ l, x ∈ B i) (a : ι → ℝ≥0∞) :
    (l.map a).sum ≤ ∑' i : S, (B i).indicator (fun _ ↦ a i) x := by
  have : l.map a = l.map fun i ↦ (B i).indicator (fun _ ↦ a i) x :=
    List.map_congr_left fun i hi ↦ (indicator_of_mem (hx i hi) (fun _ ↦ a i)).symm
  rw [this]
  exact sum_map_le_tsum_of_nodup hl hS _

end GMTFoundations
