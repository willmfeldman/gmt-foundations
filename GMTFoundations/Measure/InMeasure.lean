/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Setup
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# Convergence in measure: a metric and the diagonal argument

* `exists_strictMono_tendsto_diag`: for a nonnegative function `d` satisfying the triangle
  inequality, if `d (x k n, y k) → 0` as `n → ∞` for each `k` and `d (y k, z) → 0`, then there are
  strictly increasing `n k` with `d (x k (n k), z) → 0`.
* `tendstoInMeasure_iff_tendsto_integral_min`: on a finite measure space, convergence in measure of
  a sequence of a.e. strongly measurable functions is equivalent to
  `∫ min 1 ‖f n - g‖ → 0` (so `d (u, v) = ∫ min 1 ‖u - v‖` metrizes convergence in measure).
* `exists_diagonal_tendstoInMeasure`: the diagonal lemma for convergence in measure (finite
  measure), with a strictly increasing selection.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

/-- **Diagonal argument** for a nonnegative triangle-inequality functional `d`. -/
theorem exists_strictMono_tendsto_diag {X : Type*} (d : X → X → ℝ) (hd0 : ∀ a b, 0 ≤ d a b)
    (hd : ∀ a b c, d a c ≤ d a b + d b c) {x : ℕ → ℕ → X} {y : ℕ → X} {z : X}
    (hx : ∀ k, Tendsto (fun m => d (x k m) (y k)) atTop (𝓝 0))
    (hy : Tendsto (fun k => d (y k) z) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k => d (x k (n k)) z) atTop (𝓝 0) := by
  have hex : ∀ k m : ℕ, ∃ N, m < N ∧ d (x k N) (y k) < 1 / ((k : ℝ) + 1) := by
    intro k m
    have h1 := (hx k).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
    exact (h1.and (Filter.eventually_gt_atTop m)).exists.imp fun N hN => ⟨hN.2, hN.1⟩
  choose f hf1 hf2 using hex
  let n : ℕ → ℕ := fun k => Nat.rec (f 0 0) (fun k nk => f (k + 1) nk) k
  have hn0 : n 0 = f 0 0 := rfl
  have hns : ∀ k, n (k + 1) = f (k + 1) (n k) := fun k => rfl
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k => by
    rw [hns]; exact hf1 _ _
  have hlt : ∀ k, d (x k (n k)) (y k) < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => rw [hn0]; exact hf2 0 0
    | succ k => rw [hns]; exact hf2 _ _
  refine ⟨n, hmono, ?_⟩
  have hbound : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) + d (y k) z) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add hy
  exact squeeze_zero (fun k => hd0 _ _) (fun k => (hd _ (y k) _).trans (by linarith [hlt k]))
    hbound

/-- **Diagonal argument in a pseudometrizable space** (for example `ℕ → ℝ`): if `x k n → y k` as
`n → ∞` and `y k → z`, there are strictly increasing `n k` with `x k (n k) → z`. -/
theorem exists_strictMono_tendsto_diag_of_pseudoMetrizable {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] {x : ℕ → ℕ → Y} {y : ℕ → Y} {z : Y}
    (hx : ∀ k, Tendsto (x k) atTop (𝓝 (y k))) (hy : Tendsto y atTop (𝓝 z)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k => x k (n k)) atTop (𝓝 z) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  obtain ⟨n, hn, h⟩ := exists_strictMono_tendsto_diag (fun a b : Y => dist a b)
    (fun a b => dist_nonneg) (fun a b c => dist_triangle a b c)
    (fun k => tendsto_iff_dist_tendsto_zero.1 (hx k)) (tendsto_iff_dist_tendsto_zero.1 hy)
  exact ⟨n, hn, tendsto_iff_dist_tendsto_zero.2 h⟩

section InMeasure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]

theorem min_one_le_add_min_one {r s t : ℝ} (h : r ≤ s + t) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min 1 r ≤ min 1 s + min 1 t := by
  rcases le_total 1 s with h1 | h1
  · have := min_le_left 1 r
    have := min_eq_left h1
    have := le_min zero_le_one ht
    linarith
  · rcases le_total 1 t with h2 | h2
    · have := min_le_left 1 r
      have := min_eq_left h2
      have := le_min zero_le_one hs
      linarith
    · rw [min_eq_right h1, min_eq_right h2]
      exact (min_le_right _ _).trans h

theorem integrable_min_one_norm_sub [IsFiniteMeasure μ] {u v : α → E}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    Integrable (fun x => min 1 ‖u x - v x‖) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((aemeasurable_const.min (hu.sub hv).norm.aemeasurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]
  exact min_le_left _ _

/-- On a finite measure space, `f n → g` in measure iff `∫ min 1 ‖f n - g‖ → 0`. -/
theorem tendstoInMeasure_iff_tendsto_integral_min [IsFiniteMeasure μ] {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ) :
    TendstoInMeasure μ f atTop g ↔
      Tendsto (fun n => ∫ x, min 1 ‖f n x - g x‖ ∂μ) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  constructor
  · intro hconv
    rw [Metric.tendsto_atTop]
    intro η hη
    set M : ℝ := μ.real univ
    have hM : 0 ≤ M := measureReal_nonneg
    set ε : ℝ := min 1 (η / (2 * (M + 1))) with hε
    have hεpos : 0 < ε := lt_min one_pos (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hconv ε hεpos) (η / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
    set S : Set α := {x | ε ≤ ‖f n x - g x‖}
    set S' := toMeasurable μ S
    have hS'm : MeasurableSet S' := measurableSet_toMeasurable μ S
    have hpt : ∀ x, min 1 ‖f n x - g x‖ ≤ ε + S'.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ S
      · have : x ∈ S' := subset_toMeasurable μ S hx
        rw [Set.indicator_of_mem this]
        linarith [min_le_left 1 ‖f n x - g x‖]
      · have hlt : ‖f n x - g x‖ < ε := not_le.1 hx
        have : 0 ≤ S'.indicator (fun _ => (1 : ℝ)) x :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) x
        linarith [min_le_right 1 ‖f n x - g x‖]
    have hint := integrable_min_one_norm_sub (hf n) hg
    have hbd : Integrable (fun x => ε + S'.indicator (fun _ => (1 : ℝ)) x) μ :=
      (integrable_const ε).add ((integrable_const (1 : ℝ)).indicator hS'm)
    have h2 := integral_mono hint hbd hpt
    rw [integral_add (integrable_const ε) ((integrable_const (1 : ℝ)).indicator hS'm),
      integral_const, integral_indicator_const _ hS'm] at h2
    simp only [smul_eq_mul, mul_one] at h2
    have h3 : μ.real S' = μ.real S := by simp [measureReal_def, S', measure_toMeasurable]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x =>
      le_min zero_le_one (norm_nonneg _))]
    have h4 : M * ε ≤ η / 2 := by
      calc M * ε ≤ M * (η / (2 * (M + 1))) := by gcongr; exact min_le_right _ _
        _ ≤ η / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    calc _ ≤ _ := h2
      _ < η := by rw [h3]; nlinarith
  · intro hint ε hε
    set ε' : ℝ := min ε 1 with hε'
    have hε'pos : 0 < ε' := lt_min hε one_pos
    have hbound : ∀ n, μ.real {x | ε ≤ ‖f n x - g x‖} ≤ (∫ x, min 1 ‖f n x - g x‖ ∂μ) / ε' := by
      intro n
      rw [le_div_iff₀ hε'pos, mul_comm]
      refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun x => le_min zero_le_one (norm_nonneg _))
        (integrable_min_one_norm_sub (hf n) hg) ε')
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) hε'pos.le
      intro x hx
      exact le_min (min_le_right ε 1) ((min_le_left ε 1).trans hx)
    exact squeeze_zero (fun n => measureReal_nonneg) hbound (by simpa using hint.div_const ε')

/-- **Diagonal lemma for convergence in measure.** On a finite measure space, if
`x k n → y k` in measure as `n → ∞` for each `k` and `y k → z` in measure, then there are strictly
increasing `n k` with `x k (n k) → z` in measure. -/
theorem exists_diagonal_tendstoInMeasure [IsFiniteMeasure μ] {x : ℕ → ℕ → α → E} {y : ℕ → α → E}
    {z : α → E} (hx_m : ∀ k m, AEStronglyMeasurable (x k m) μ)
    (hy_m : ∀ k, AEStronglyMeasurable (y k) μ) (hz_m : AEStronglyMeasurable z μ)
    (hx : ∀ k, TendstoInMeasure μ (x k) atTop (y k)) (hy : TendstoInMeasure μ y atTop z) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ TendstoInMeasure μ (fun k => x k (n k)) atTop z := by
  let X := {f : α → E // AEStronglyMeasurable f μ}
  let d : X → X → ℝ := fun a b => ∫ t, min 1 ‖a.1 t - b.1 t‖ ∂μ
  have hd0 : ∀ a b, 0 ≤ d a b := fun a b =>
    integral_nonneg fun t => le_min zero_le_one (norm_nonneg _)
  have hd : ∀ a b c, d a c ≤ d a b + d b c := by
    intro a b c
    change ∫ t, min 1 ‖a.1 t - c.1 t‖ ∂μ ≤
      (∫ t, min 1 ‖a.1 t - b.1 t‖ ∂μ) + ∫ t, min 1 ‖b.1 t - c.1 t‖ ∂μ
    rw [← integral_add (integrable_min_one_norm_sub a.2 b.2) (integrable_min_one_norm_sub b.2 c.2)]
    refine integral_mono (integrable_min_one_norm_sub a.2 c.2)
      ((integrable_min_one_norm_sub a.2 b.2).add (integrable_min_one_norm_sub b.2 c.2))
      fun t => ?_
    refine min_one_le_add_min_one ?_ (norm_nonneg _) (norm_nonneg _)
    calc ‖a.1 t - c.1 t‖ = ‖(a.1 t - b.1 t) + (b.1 t - c.1 t)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have key := exists_strictMono_tendsto_diag d hd0 hd
    (x := fun k m => (⟨x k m, hx_m k m⟩ : X)) (y := fun k => (⟨y k, hy_m k⟩ : X))
    (z := (⟨z, hz_m⟩ : X))
    (fun k => (tendstoInMeasure_iff_tendsto_integral_min (hx_m k) (hy_m k)).1 (hx k))
    ((tendstoInMeasure_iff_tendsto_integral_min hy_m hz_m).1 hy)
  obtain ⟨n, hn, hlim⟩ := key
  exact ⟨n, hn, (tendstoInMeasure_iff_tendsto_integral_min (fun k => hx_m k (n k)) hz_m).2 hlim⟩

/-- The diagonal lemma on a bounded subset `U` of `Rn n`. -/
theorem exists_diagonal_tendstoInMeasure_of_isBounded {n : ℕ} {U : Set (Rn n)}
    (hU : Bornology.IsBounded U) {x : ℕ → ℕ → Rn n → E} {y : ℕ → Rn n → E} {z : Rn n → E}
    (hx_m : ∀ k m, AEStronglyMeasurable (x k m) (volume.restrict U))
    (hy_m : ∀ k, AEStronglyMeasurable (y k) (volume.restrict U))
    (hz_m : AEStronglyMeasurable z (volume.restrict U))
    (hx : ∀ k, TendstoInMeasure (volume.restrict U) (x k) atTop (y k))
    (hy : TendstoInMeasure (volume.restrict U) y atTop z) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      TendstoInMeasure (volume.restrict U) (fun k => x k (n k)) atTop z := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  exact exists_diagonal_tendstoInMeasure hx_m hy_m hz_m hx hy

end InMeasure

end GMTFoundations
