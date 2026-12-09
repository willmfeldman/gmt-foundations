/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Harmonic.Maximal

/-!
# Bojarski's lemma on `EuclideanSpace ℝ (Fin N)`

Let `P i` be measurable sets with `0 < |P i| < ∞`, and `B i` measurable sets such that for every
`y ∈ P i` there is a ball `B(y, ρ) ⊇ B i` with `|B(y, ρ)| ≤ K |P i|`. Then for `q > 1` and any
coefficients `a i ∈ [0, ∞]`,
`∫ (∑ a_i 1_{B_i})^q ≤ bojarskiConst N q K ∫ (∑ a_i 1_{P_i})^q`.

It is used in the proof of the Hurri-Syrjänen inequality (R. Hurri-Syrjänen,
*An improved Poincaré inequality*, Proc. AMS 120 (1994) 213–222).
It is a reusable library file (Mathlib and `Harmonic/Maximal` imports only).

## Main results

* `setLIntegral_le_mul_setLIntegral_maximalFn`: `∫_B g ≤ K 2ᴺ ∫_P maximalFn g`.
* `lintegral_tsum_indicator_rpow_le`: Bojarski's lemma.

## Proof

Duality without abstract duality. With `F = ∑ a_i 1_{B_i}` and `G = ∑ a_i 1_{P_i}`,
`∫ F^q = ∑ a_i ∫_{B_i} F^{q-1} ≤ K 2ᴺ ∑ a_i ∫_{P_i} M(F^{q-1}) = K 2ᴺ ∫ G M(F^{q-1})`, then
Hölder and the strong type of `M` at `q' = q/(q-1)` give
`∫ F^q ≤ K 2ᴺ ‖G‖_q (maximalConst N q' ∫ F^q)^{1/q'}`; divide when `0 < ∫ F^q < ∞`.
We apply this to the truncations `F_n = min F n · 1_{B(0,n)} ≤ F`, which have finite integral,
and let `n → ∞` by monotone convergence. The disjointness of the `P i` is not needed.

## References

* B. Bojarski, *Remarks on Sobolev imbedding inequalities*, LNM 1351 (1988).
* P. Hajłasz, P. Koskela, *Sobolev met Poincaré*, Mem. AMS 688 (2000), §9.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-- The constant `(K 2ᴺ)^q (maximalConst N q')^{q-1}`, `q' = q/(q-1)`, of Bojarski's lemma
`lintegral_tsum_indicator_rpow_le`. -/
def bojarskiConst (N : ℕ) (q K : ℝ) : ℝ :=
  (K * 2 ^ N) ^ q * maximalConst N (q / (q - 1)) ^ (q - 1)

/-- If every point `y` of `P` sees a ball `B(y, ρ) ⊇ B` with `|B(y, ρ)| ≤ c |P|`, then
`∫_B g ≤ c 2ᴺ ∫_P maximalFn g` (average the bound `∫_B g ≤ c |P| 2ᴺ maximalFn g y` over `P`). -/
theorem setLIntegral_le_mul_setLIntegral_maximalFn {g : Rn N → ℝ≥0∞} (hg : AEMeasurable g)
    {P B : Set (Rn N)} (hP : MeasurableSet P) (hP0 : volume P ≠ 0) (hPt : volume P ≠ ∞)
    {c : ℝ≥0∞} (hPB : ∀ y ∈ P, ∃ ρ, B ⊆ ball y ρ ∧ volume (ball y ρ) ≤ c * volume P) :
    ∫⁻ x in B, g x ≤ c * 2 ^ N * ∫⁻ y in P, maximalFn g y := by
  have hpt : ∀ y ∈ P, ∫⁻ x in B, g x ≤ c * volume P * 2 ^ N * maximalFn g y := by
    intro y hy
    obtain ⟨ρ, hBρ, hV⟩ := hPB y hy
    rcases B.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    have hρ : 0 < ρ := nonempty_ball.1 ⟨z, hBρ hz⟩
    calc ∫⁻ x in B, g x ≤ ∫⁻ x in ball y ρ, g x := lintegral_mono_set hBρ
      _ = volume (ball y ρ) * ⨍⁻ x in ball y ρ, g x :=
          (measure_mul_setLAverage _ measure_ball_lt_top.ne).symm
      _ ≤ (c * volume P) * (2 ^ N * maximalFn g y) :=
          mul_le_mul' hV (laverage_ball_le_maximalFn g y hρ)
      _ = _ := by ring
  have key : volume P * ∫⁻ x in B, g x ≤ volume P * (c * 2 ^ N * ∫⁻ y in P, maximalFn g y) :=
    calc volume P * ∫⁻ x in B, g x = ∫⁻ _ in P, ∫⁻ x in B, g x := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in P, c * volume P * 2 ^ N * maximalFn g y := setLIntegral_mono' hP hpt
      _ = c * volume P * 2 ^ N * ∫⁻ y in P, maximalFn g y :=
          lintegral_const_mul _ (measurable_maximalFn hg)
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right hP0 hPt).1 key

/-- `∫ (∑ a_i 1_{S_i}) h = ∑ a_i ∫_{S_i} h`. -/
theorem lintegral_tsum_indicator_mul {ι : Type*} [Countable ι] {S : ι → Set (Rn N)}
    (hS : ∀ i, MeasurableSet (S i)) (a : ι → ℝ≥0∞) {h : Rn N → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, (∑' i, (S i).indicator (fun _ ↦ a i) x) * h x = ∑' i, a i * ∫⁻ x in S i, h x := by
  have hpt : ∀ i x, (S i).indicator (fun _ ↦ a i) x * h x = (S i).indicator (fun y ↦ a i * h y) x :=
    fun i x ↦ by by_cases hx : x ∈ S i <;> simp [hx]
  simp_rw [← ENNReal.tsum_mul_right, hpt]
  rw [lintegral_tsum fun i ↦ ((hh.const_mul _).indicator (hS i)).aemeasurable]
  congr 1 with i
  rw [lintegral_indicator (hS i), lintegral_const_mul _ hh]

theorem measurable_tsum_indicator {ι : Type*} [Countable ι] {S : ι → Set (Rn N)}
    (hS : ∀ i, MeasurableSet (S i)) (a : ι → ℝ≥0∞) :
    Measurable fun x ↦ ∑' i, (S i).indicator (fun _ ↦ a i) x :=
  Measurable.tsum fun i ↦ measurable_const.indicator (hS i)

/-- `ofReal (bojarskiConst N q K)` as a product in `ℝ≥0∞`. -/
theorem ofReal_bojarskiConst {q K : ℝ} (hq : 1 < q) (hK : 0 ≤ K) :
    ENNReal.ofReal (bojarskiConst N q K) =
      (ENNReal.ofReal K * 2 ^ N) ^ q * ENNReal.ofReal (maximalConst N (q / (q - 1))) ^ (q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  have hM : 0 ≤ maximalConst N (q / (q - 1)) := by
    unfold maximalConst
    have : 0 ≤ q / (q - 1) := by positivity
    have : 0 ≤ q / (q - 1) - 1 := by rw [div_sub_one hq1.ne']; simp [hq1.le]
    positivity
  unfold bojarskiConst
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by linarith), ← ENNReal.ofReal_rpow_of_nonneg hM hq1.le, ENNReal.ofReal_mul hK,
    ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]

/-- Bojarski's lemma for a measurable `F ≤ ∑ a_i 1_{B_i}` with `∫ F^q < ∞`. -/
theorem lintegral_rpow_le_of_le_tsum_indicator {ι : Type*} [Countable ι] {P B : ι → Set (Rn N)}
    (hP : ∀ i, MeasurableSet (P i)) (hB : ∀ i, MeasurableSet (B i))
    (hP0 : ∀ i, volume (P i) ≠ 0) (hPt : ∀ i, volume (P i) ≠ ⊤) {K : ℝ} (hK : 0 ≤ K)
    (hPB : ∀ i, ∀ y ∈ P i, ∃ ρ, B i ⊆ ball y ρ ∧
      volume (ball y ρ) ≤ ENNReal.ofReal K * volume (P i))
    (a : ι → ℝ≥0∞) {q : ℝ} (hq : 1 < q) {F : Rn N → ℝ≥0∞} (hF : Measurable F)
    (hFle : ∀ x, F x ≤ ∑' i, (B i).indicator (fun _ ↦ a i) x) (hFt : ∫⁻ x, F x ^ q ≠ ∞) :
    ∫⁻ x, F x ^ q ≤
      ENNReal.ofReal (bojarskiConst N q K) * ∫⁻ x, (∑' i, (P i).indicator (fun _ ↦ a i) x) ^ q := by
  set q' := q / (q - 1) with hq'
  have hq1 : 0 < q - 1 := by linarith
  have hpq : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  set G := fun x ↦ ∑' i, (P i).indicator (fun _ ↦ a i) x
  set h := fun x ↦ F x ^ (q - 1)
  have hh : Measurable h := hF.pow_const _
  set I := ∫⁻ x, F x ^ q
  set J := ∫⁻ x, G x ^ q
  set A := ENNReal.ofReal K * 2 ^ N
  set cM := ENNReal.ofReal (maximalConst N q')
  -- Step 1: `∫ F^q ≤ K 2ᴺ ∫ G M(F^{q-1})`.
  have h1 : I ≤ A * ∫⁻ x, G x * maximalFn h x := by
    calc I = ∫⁻ x, F x * h x := lintegral_congr fun x ↦ by
          simp only [h]
          conv_lhs => rw [show q = 1 + (q - 1) by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq1.le, ENNReal.rpow_one]
      _ ≤ ∫⁻ x, (∑' i, (B i).indicator (fun _ ↦ a i) x) * h x :=
          lintegral_mono fun x ↦ mul_le_mul_left (hFle x) _
      _ = ∑' i, a i * ∫⁻ x in B i, h x := lintegral_tsum_indicator_mul hB a hh
      _ ≤ ∑' i, a i * (A * ∫⁻ y in P i, maximalFn h y) := by
          gcongr with i
          exact setLIntegral_le_mul_setLIntegral_maximalFn hh.aemeasurable (hP i) (hP0 i) (hPt i)
            (hPB i)
      _ = A * ∑' i, a i * ∫⁻ y in P i, maximalFn h y := by
          rw [← ENNReal.tsum_mul_left]; congr 1; funext i; ring
      _ = A * ∫⁻ x, G x * maximalFn h x := by
          rw [lintegral_tsum_indicator_mul hP a (measurable_maximalFn hh.aemeasurable)]
  -- Step 2: Hölder and the strong type of `M` at `q'`.
  have h2 : ∫⁻ x, G x * maximalFn h x ≤ J ^ (1 / q) * (cM * I) ^ (1 / q') := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      (measurable_tsum_indicator hP a).aemeasurable
      (measurable_maximalFn hh.aemeasurable).aemeasurable).trans ?_
    gcongr
    refine (lintegral_maximalFn_rpow_le hh.aemeasurable hpq.symm.lt).trans_eq ?_
    refine congrArg _ (lintegral_congr fun x ↦ ?_)
    simp only [h]
    rw [← ENNReal.rpow_mul, hq', mul_div_cancel₀ _ hq1.ne']
  -- Step 3: divide by `I^{1/q'}`.
  rw [ofReal_bojarskiConst hq hK]
  rcases eq_or_ne I 0 with hI0 | hI0
  · rw [hI0]; exact zero_le
  have hq0 : 0 < q := by linarith
  have hq'0 : 0 < q' := hpq.symm.pos
  have hsplit : I = I ^ (1 / q) * I ^ (1 / q') := by
    rw [← ENNReal.rpow_add _ _ hI0 hFt, one_div, one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  have h3 : I ^ (1 / q) * I ^ (1 / q') ≤ (A * J ^ (1 / q) * cM ^ (1 / q')) * I ^ (1 / q') := by
    rw [← hsplit]
    refine (h1.trans (mul_le_mul_right h2 _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    ring
  have h4 := (ENNReal.mul_le_mul_iff_left (by simp [hI0, hq'0.le])
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hFt)).1 h3
  calc I = (I ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ (A * J ^ (1 / q) * cM ^ (1 / q')) ^ q := ENNReal.rpow_le_rpow h4 hq0.le
    _ = A ^ q * cM ^ (q - 1) * J := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        have : 1 / q' * q = q - 1 := by rw [hq']; field_simp
        rw [this]
        ring

/-- **Bojarski's lemma.** If the `P i` are measurable with `0 < |P i| < ∞` and every `y ∈ P i`
sees a ball `B(y, ρ) ⊇ B i` with `|B(y, ρ)| ≤ K |P i|`, then for `q > 1`
`∫ (∑ a_i 1_{B_i})^q ≤ bojarskiConst N q K ∫ (∑ a_i 1_{P_i})^q`.
The `P i` need not be disjoint (when they are, the right side is `∑ a_iᵠ |P i|`). -/
theorem lintegral_tsum_indicator_rpow_le {ι : Type*} [Countable ι] {P B : ι → Set (Rn N)}
    (hP : ∀ i, MeasurableSet (P i)) (hB : ∀ i, MeasurableSet (B i))
    (hP0 : ∀ i, volume (P i) ≠ 0) (hPt : ∀ i, volume (P i) ≠ ⊤) {K : ℝ} (hK : 0 ≤ K)
    (hPB : ∀ i, ∀ y ∈ P i, ∃ ρ, B i ⊆ ball y ρ ∧
      volume (ball y ρ) ≤ ENNReal.ofReal K * volume (P i))
    (a : ι → ℝ≥0∞) {q : ℝ} (hq : 1 < q) :
    ∫⁻ x, (∑' i, (B i).indicator (fun _ ↦ a i) x) ^ q ≤
      ENNReal.ofReal (bojarskiConst N q K) * ∫⁻ x, (∑' i, (P i).indicator (fun _ ↦ a i) x) ^ q := by
  set F := fun x ↦ ∑' i, (B i).indicator (fun _ ↦ a i) x with hFdef
  have hF : Measurable F := measurable_tsum_indicator hB a
  have hq0 : 0 < q := by linarith
  -- truncations `F_n = min F n · 1_{B(0,n)}`
  set Fn : ℕ → Rn N → ℝ≥0∞ := fun n ↦ (ball (0 : Rn N) n).indicator fun x ↦ min (F x) n
  have hFn : ∀ n, Measurable (Fn n) := fun n ↦
    (hF.min measurable_const).indicator measurableSet_ball
  have hFn_le : ∀ n x, Fn n x ≤ F x := fun n x ↦ by
    by_cases hx : x ∈ ball (0 : Rn N) n <;> simp [Fn, hx]
  have hmono : Monotone fun n x ↦ Fn n x ^ q := by
    intro n m hnm x
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    by_cases hx : x ∈ ball (0 : Rn N) n
    · have hx' : x ∈ ball (0 : Rn N) m := ball_subset_ball (by exact_mod_cast hnm) hx
      simp only [Fn, indicator_of_mem hx, indicator_of_mem hx']
      exact min_le_min_left _ (by exact_mod_cast hnm)
    · simp [Fn, hx]
  have hsup : ∀ x, ⨆ n, Fn n x ^ q = F x ^ q := by
    intro x
    rw [← ENNReal.iSup_rpow_of_pos hq0]
    congr 1
    refine le_antisymm (iSup_le fun n ↦ hFn_le n x) ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ‖x‖
    have hF' : F x = ⨆ n : ℕ, min (F x) n := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [hF']
    refine iSup_le fun n ↦ le_iSup_of_le (max n n₀) ?_
    have hx : x ∈ ball (0 : Rn N) (max n n₀ : ℕ) := by
      rw [mem_ball_zero_iff]
      exact hn₀.trans_le (by exact_mod_cast le_max_right n n₀)
    simp only [Fn, indicator_of_mem hx]
    exact min_le_min_left _ (by exact_mod_cast le_max_left n n₀)
  have hfin : ∀ n, ∫⁻ x, Fn n x ^ q ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (ball (0 : Rn N) n).indicator (fun _ ↦ (n : ℝ≥0∞) ^ q) x)
      ?_ (lintegral_mono fun x ↦ ?_)
    · rw [lintegral_indicator_const measurableSet_ball]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp))
        measure_ball_lt_top.ne
    · by_cases hx : x ∈ ball (0 : Rn N) n
      · simp only [Fn, indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hq0.le
      · simp [Fn, hx, ENNReal.zero_rpow_of_pos hq0]
  calc ∫⁻ x, F x ^ q = ∫⁻ x, ⨆ n, Fn n x ^ q := by simp_rw [hsup]
    _ = ⨆ n, ∫⁻ x, Fn n x ^ q :=
        lintegral_iSup (fun n ↦ (hFn n).pow_const q) hmono
    _ ≤ _ := iSup_le fun n ↦ lintegral_rpow_le_of_le_tsum_indicator hP hB hP0 hPt hK hPB a hq
        (hFn n) (fun x ↦ hFn_le n x) (hfin n)

end GMTFoundations
