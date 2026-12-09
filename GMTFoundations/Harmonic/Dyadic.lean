/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Setup
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic cubes in `ℝᴺ`

The half-open dyadic cube of generation `k : ℤ` with index `z : Fin N → ℤ` is
`{y | ∀ i, ⌊2^k y_i⌋ = z_i} = ∏ᵢ [z_i 2^{-k}, (z_i + 1) 2^{-k})`. This file gives its index map,
diameter bound `dyadicDiam N k = √N 2^{-k}`, centre, volume `(2^{-k})^N` and the nesting of
generations. It is the first step of the Whitney decomposition (`Harmonic/Whitney.lean`), used
for the Hurri-Syrjänen inequality (R. Hurri-Syrjänen,
*An improved Poincaré inequality*, Proc. AMS 120 (1994) 213–222).

Source: E. M. Stein, *Singular integrals and differentiability properties of functions*, VI.1.

Mathlib-only (apart from the notation `Rn N`), written for later upstreaming.

## Main results

* `dyadicCube_eq_preimage`: the cube as a product of half-open intervals.
* `measurableSet_dyadicCube`, `volume_dyadicCube`.
* `dist_le_dyadicDiam`, `dyadicCenter_mem`, `dist_dyadicCenter_le`.
* `dyadicIndex_eq_of_le`: cubes of a finer generation lie in cubes of a coarser one.
-/

open Set Metric MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-- The index of the dyadic cube of generation `k` containing `x`: `i ↦ ⌊2^k x_i⌋`. -/
def dyadicIndex (k : ℤ) (x : Rn N) : Fin N → ℤ := fun i ↦ ⌊(2 : ℝ) ^ k * x i⌋

/-- The half-open dyadic cube of generation `k` (side `2^{-k}`) with index `z`. -/
def dyadicCube (k : ℤ) (z : Fin N → ℤ) : Set (Rn N) := {y | dyadicIndex k y = z}

/-- The diameter bound `√N 2^{-k}` of a dyadic cube of generation `k`. -/
def dyadicDiam (N : ℕ) (k : ℤ) : ℝ := √N * (2 : ℝ) ^ (-k)

/-- The centre `((z_i + 1/2) 2^{-k})_i` of the dyadic cube with index `z`. -/
def dyadicCenter (k : ℤ) (z : Fin N → ℤ) : Rn N :=
  WithLp.toLp 2 fun i ↦ ((z i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k)

theorem zpow_neg_two_pos (k : ℤ) : 0 < (2 : ℝ) ^ (-k) := zpow_pos two_pos _

theorem dyadicDiam_nonneg (N : ℕ) (k : ℤ) : 0 ≤ dyadicDiam N k :=
  mul_nonneg (Real.sqrt_nonneg _) (zpow_neg_two_pos k).le

@[simp] theorem dyadicCenter_apply (k : ℤ) (z : Fin N → ℤ) (i : Fin N) :
    dyadicCenter k z i = ((z i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k) := rfl

theorem mem_dyadicCube {k : ℤ} {z : Fin N → ℤ} {y : Rn N} :
    y ∈ dyadicCube k z ↔
      ∀ i, (z i : ℝ) * (2 : ℝ) ^ (-k) ≤ y i ∧ y i < ((z i : ℝ) + 1) * (2 : ℝ) ^ (-k) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
  simp only [dyadicCube, dyadicIndex, mem_ofPred_eq, funext_iff, Int.floor_eq_iff, zpow_neg,
    mul_inv_le_iff₀ h2, lt_mul_inv_iff₀ h2]
  exact forall_congr' fun i ↦ by rw [mul_comm (y i)]

theorem mem_dyadicCube_index (k : ℤ) (x : Rn N) : x ∈ dyadicCube k (dyadicIndex k x) := rfl

theorem dyadicCube_eq_preimage (k : ℤ) (z : Fin N → ℤ) :
    dyadicCube k z = WithLp.ofLp ⁻¹'
      (univ.pi fun i ↦ Ico ((z i : ℝ) * (2 : ℝ) ^ (-k)) (((z i : ℝ) + 1) * (2 : ℝ) ^ (-k))) := by
  ext y
  simp [mem_dyadicCube]

theorem measurableSet_dyadicCube (k : ℤ) (z : Fin N → ℤ) : MeasurableSet (dyadicCube k z) := by
  rw [dyadicCube_eq_preimage]
  exact WithLp.measurable_ofLp 2 (Fin N → ℝ) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

theorem volume_dyadicCube (k : ℤ) (z : Fin N → ℤ) :
    volume (dyadicCube k z) = ENNReal.ofReal ((2 : ℝ) ^ (-k)) ^ N := by
  rw [dyadicCube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin N)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp [add_mul]

/-- Coordinatewise closeness gives closeness in `ℝᴺ`. -/
theorem dist_le_sqrt_mul_of_forall_abs_le {x y : Rn N} {a : ℝ}
    (h : ∀ i, |x i - y i| ≤ a) : dist x y ≤ √N * a := by
  rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨i₀⟩⟩
  · obtain rfl : N = 0 := by simpa using hN
    simp [EuclideanSpace.dist_eq, Finset.univ_eq_empty]
  have ha : 0 ≤ a := (abs_nonneg _).trans (h i₀)
  rw [EuclideanSpace.dist_eq]
  calc √(∑ i, dist (x i) (y i) ^ 2) ≤ √(∑ _i : Fin N, a ^ 2) := by
        gcongr with i
        rw [Real.dist_eq]
        exact h i
    _ = √N * a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha]

theorem dist_le_dyadicDiam {k : ℤ} {z : Fin N → ℤ} {x y : Rn N} (hx : x ∈ dyadicCube k z)
    (hy : y ∈ dyadicCube k z) : dist x y ≤ dyadicDiam N k := by
  rw [mem_dyadicCube] at hx hy
  refine dist_le_sqrt_mul_of_forall_abs_le fun i ↦ abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
  · have := hx i; have := hy i; linarith

theorem dyadicCenter_mem (k : ℤ) (z : Fin N → ℤ) : dyadicCenter k z ∈ dyadicCube k z := by
  rw [mem_dyadicCube]
  intro i
  have := zpow_neg_two_pos k
  simp only [dyadicCenter_apply]
  constructor <;> nlinarith

theorem dist_dyadicCenter_le {k : ℤ} {z : Fin N → ℤ} {x : Rn N} (hx : x ∈ dyadicCube k z) :
    dist x (dyadicCenter k z) ≤ dyadicDiam N k / 2 := by
  rw [mem_dyadicCube] at hx
  rw [dyadicDiam, mul_div_assoc]
  refine dist_le_sqrt_mul_of_forall_abs_le fun i ↦ abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
  · have := hx i; simp only [dyadicCenter_apply]; linarith

theorem dyadicCube_subset_closedBall (k : ℤ) (z : Fin N → ℤ) :
    dyadicCube k z ⊆ closedBall (dyadicCenter k z) (dyadicDiam N k / 2) :=
  fun _ hx ↦ dist_dyadicCenter_le hx

/-- Coarsening a dyadic index: `⌊2^j a⌋ = ⌊2^k a⌋ / 2^(k - j)` (integer division) for `j ≤ k`. -/
theorem dyadicIndex_apply_of_le {j k : ℤ} (hjk : j ≤ k) (x : Rn N) (i : Fin N) :
    dyadicIndex j x i = dyadicIndex k x i / (2 ^ (k - j).toNat : ℕ) := by
  simp only [dyadicIndex]
  rw [← Int.floor_div_natCast]
  congr 1
  have hm : (((k - j).toNat : ℤ)) = k - j := Int.toNat_of_nonneg (by omega)
  have h2 : (2 : ℝ) ^ k = 2 ^ j * 2 ^ (k - j).toNat := by
    rw [← zpow_natCast, hm, ← zpow_add₀ two_ne_zero]; ring_nf
  rw [Nat.cast_pow, Nat.cast_ofNat, h2]
  field_simp

theorem dyadicIndex_eq_of_le {j k : ℤ} (hjk : j ≤ k) {x y : Rn N}
    (h : dyadicIndex k x = dyadicIndex k y) : dyadicIndex j x = dyadicIndex j y := by
  funext i
  rw [dyadicIndex_apply_of_le hjk, dyadicIndex_apply_of_le hjk, h]

/-- A dyadic cube of generation `k` lies in the cube of generation `j ≤ k` containing any of its
points. -/
theorem dyadicCube_subset_of_le {j k : ℤ} (hjk : j ≤ k) (x : Rn N) :
    dyadicCube k (dyadicIndex k x) ⊆ dyadicCube j (dyadicIndex j x) :=
  fun _ hy ↦ dyadicIndex_eq_of_le hjk hy

end GMTFoundations
