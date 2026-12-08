/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The countable-supremum lemma

If `f_j ≥ 0` are measurable and `∫_B f_j dρ ≤ λ B` for every `j` and every measurable `B`, then
`∫_B (⨆ j, f_j) dρ ≤ λ B` for every measurable `B`. This is the step of Ambrosio's closure
theorem (`FreeDiscontinuity/Closure/Ambrosio.lean`) that upgrades the bounds
`∫_B |φ_j(u⁺) - φ_j(u⁻)| dℋ ≤ 2 λ B` for the countable family of clamps to `2 ℋ B ≤ 2 λ B`.

## Main results

* `GMTFoundations.lintegral_iSup_le_of_forall_lintegral_le`: the lemma, for `ℝ≥0∞`-valued
  measurable `f_j`, arbitrary measures `ρ`, `λ`.

## Proof

Fix `t < 1` and a cap `N`, and let `g = min (⨆ j, f_j) N`. Every point has a first index `j` with
`t g ≤ f_j`; these first-index sets partition `B`, so `t ∫_B g ≤ Σ_j ∫_{B_j} f_j ≤ Σ_j λ B_j =
λ B`. Let `t → 1`, then `N → ∞` (monotone convergence).
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace GMTFoundations

public section

variable {α : Type*} [MeasurableSpace α]

/-- The capped version of the countable-supremum lemma: for `t < 1` and `g = min (⨆ j, f j) N`
one has `t * ∫_B g dρ ≤ λ B`. -/
lemma mul_setLIntegral_min_iSup_le {ρ lam : Measure α} {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j))
    (h : ∀ j B, MeasurableSet B → ∫⁻ x in B, f j x ∂ρ ≤ lam B) {B : Set α}
    (hB : MeasurableSet B) {t : ℝ≥0∞} (ht : t < 1) (N : ℝ≥0) :
    t * ∫⁻ x in B, min (⨆ j, f j x) N ∂ρ ≤ lam B := by
  set g : α → ℝ≥0∞ := fun x => min (⨆ j, f j x) N with hg
  have hgm : Measurable g := (Measurable.iSup hf).min measurable_const
  -- the "good" sets and the first-index sets
  let P : ℕ → Set α := fun j => {x | t * g x ≤ f j x}
  have hP : ∀ j, MeasurableSet (P j) := fun j =>
    measurableSet_le (hgm.const_mul t) (hf j)
  let D : ℕ → Set α := fun j => P j \ ⋃ i < j, P i
  have hD : ∀ j, MeasurableSet (D j) := fun j =>
    (hP j).diff (MeasurableSet.biUnion (Set.to_countable _) fun i _ => hP i)
  have hDd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    refine Set.disjoint_left.2 fun x hxi hxj => hxj.2 ?_
    exact Set.mem_iUnion₂.2 ⟨i, hlt, hxi.1⟩
  have hcover : ∀ x, ∃ j, x ∈ P j := by
    intro x
    by_cases h0 : g x = 0
    · exact ⟨0, by simp [P, h0]⟩
    · have hfin : g x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
      have hgt : t * g x < g x := by
        have hr : ((g x).toNNReal : ℝ≥0∞) = g x := ENNReal.coe_toNNReal hfin
        have hu : (t.toNNReal : ℝ≥0∞) = t := ENNReal.coe_toNNReal (ht.trans ENNReal.one_lt_top).ne
        have hr0 : 0 < (g x).toNNReal :=
          pos_iff_ne_zero.2 fun h' => h0 (by rw [← hr, h']; rfl)
        rw [← hr, ← hu, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
        refine mul_lt_of_lt_one_left hr0 ?_
        rw [← hu] at ht
        exact_mod_cast ht
      have hlt : t * g x < ⨆ j, f j x := hgt.trans_le (min_le_left _ _)
      obtain ⟨j, hj⟩ := lt_iSup_iff.1 hlt
      exact ⟨j, hj.le⟩
  have hU : (⋃ j, B ∩ D j) = B := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
      exact hj.1
    · classical
      let j₀ := Nat.find (hcover x)
      refine Set.mem_iUnion.2 ⟨j₀, hx, Nat.find_spec (hcover x), ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro i hi hxi
      exact Nat.find_min (hcover x) hi hxi
  have hE : ∀ j, MeasurableSet (B ∩ D j) := fun j => hB.inter (hD j)
  have hEd : Pairwise (Function.onFun Disjoint fun j => B ∩ D j) := fun i j hij =>
    (hDd hij).mono Set.inter_subset_right Set.inter_subset_right
  calc t * ∫⁻ x in B, g x ∂ρ = ∫⁻ x in B, t * g x ∂ρ :=
        (MeasureTheory.lintegral_const_mul t hgm).symm
    _ = ∫⁻ x in ⋃ j, B ∩ D j, t * g x ∂ρ := by rw [hU]
    _ = ∑' j, ∫⁻ x in B ∩ D j, t * g x ∂ρ := lintegral_iUnion hE hEd _
    _ ≤ ∑' j, lam (B ∩ D j) := by
        refine tsum_le_tsum fun j => ?_
        calc ∫⁻ x in B ∩ D j, t * g x ∂ρ ≤ ∫⁻ x in B ∩ D j, f j x ∂ρ :=
              setLIntegral_mono' (hE j) fun x hx => hx.2.1
          _ ≤ lam (B ∩ D j) := h j _ (hE j)
    _ = lam B := by rw [← measure_iUnion hEd hE, hU]

/-- **Countable-supremum lemma**. If `f_j` are measurable and
`∫_B f_j dρ ≤ λ B` for every `j` and every measurable `B`, then `∫_B (⨆ j, f_j) dρ ≤ λ B` for every
measurable `B`. -/
theorem lintegral_iSup_le_of_forall_lintegral_le {ρ lam : Measure α} {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j))
    (h : ∀ j B, MeasurableSet B → ∫⁻ x in B, f j x ∂ρ ≤ lam B) {B : Set α}
    (hB : MeasurableSet B) :
    ∫⁻ x in B, ⨆ j, f j x ∂ρ ≤ lam B := by
  have hcap : ∀ N : ℕ, ∫⁻ x in B, min (⨆ j, f j x) (N : ℝ≥0) ∂ρ ≤ lam B := fun N =>
    ENNReal.le_of_forall_lt_one_mul_le fun t ht => mul_setLIntegral_min_iSup_le hf h hB ht N
  have hmono : Monotone fun N : ℕ => fun x => min (⨆ j, f j x) (N : ℝ≥0) := by
    intro a b hab x
    exact min_le_min le_rfl (ENNReal.coe_le_coe.2 (by exact_mod_cast hab))
  have hsup : ∀ x, ⨆ N : ℕ, min (⨆ j, f j x) (N : ℝ≥0) = ⨆ j, f j x := by
    intro x
    have : ⨆ N : ℕ, ((N : ℝ≥0) : ℝ≥0∞) = ⊤ := by simp [ENNReal.iSup_natCast]
    change ⨆ N : ℕ, (⨆ j, f j x) ⊓ ((N : ℝ≥0) : ℝ≥0∞) = _
    rw [← inf_iSup_eq, this, inf_top_eq]
  have hmeas : ∀ N : ℕ, Measurable fun x => min (⨆ j, f j x) (N : ℝ≥0) := fun N =>
    (Measurable.iSup hf).min measurable_const
  calc ∫⁻ x in B, ⨆ j, f j x ∂ρ
      = ∫⁻ x in B, ⨆ N : ℕ, min (⨆ j, f j x) (N : ℝ≥0) ∂ρ := by simp_rw [hsup]
    _ = ⨆ N : ℕ, ∫⁻ x in B, min (⨆ j, f j x) (N : ℝ≥0) ∂ρ := lintegral_iSup hmeas hmono
    _ ≤ lam B := iSup_le hcap

end

end GMTFoundations
