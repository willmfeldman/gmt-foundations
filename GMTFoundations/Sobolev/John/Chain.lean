/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Harmonic.Whitney
public import GMTFoundations.Common.ChainList
public import GMTFoundations.Sobolev.John.Basic

/-!
# Whitney chains in a John domain

The chain step of the proof of the Hurri-Syrjänen inequality (R. Hurri-Syrjänen, *An improved
Poincaré inequality*, Proc. AMS 120 (1994) 213–222), following Boman's chain argument
(J. Boman, *Lᵖ-estimates for very strongly elliptic systems*, 1982). The John condition is used
in the distance-carrot form of `IsJohnDomain`: a continuous curve `γ` on `[0, 1]` from `x` to
`x₀` with `|γ(t) - x| ≤ L₀ d(γ(t))`, `d = infDist · Ωᶜ`.

* `WNear i j`: the cube `j` lies in `B(c_i, 3 D_i)` and `D_i ≤ 4 D_j`.
* `wNear_whitneyIdx`: if `100 |y' - y| < d(y)` then `WNear (W y) (W y')`.
* `mem_ball_whitneyIdx_of_norm_sub_le`: the shadow property; if `|y - x| ≤ L₀ d(y)` then
  `x ∈ B(c_{W y}, (18 L₀ + 1) D_{W y})`.
* `exists_whitney_chain`: a duplicate-free chain of Whitney cubes from `W(x)` to `W(x₀)`,
  consecutive cubes near (in one order or the other), with `x` in the `(18 L₀ + 1)`-dilate of
  every cube of the chain.
* `IsJohnDomain.compl_nonempty`: for `N ≥ 1` an open John domain has nonempty complement.

The curve is discretized by uniform continuity (`t_j = j / m`, `|γ(t_{j+1}) - γ(t_j)| < δ / 100`
with `δ = min d ∘ γ`), and the chain of cubes `W(γ(t_j))` is made duplicate-free by loop erasure
(`exists_nodup_sublist_isChain`).
-/

open Set Metric
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ} {Ω : Set (Rn N)} {L₀ : ℝ} {x₀ x y y' : Rn N}

/-- Two Whitney cubes are *near* if `j ⊆ B(c_i, 3 D_i)` and `D_i ≤ 4 D_j`. -/
def WNear (i j : WIdx N) : Prop :=
  wCube j ⊆ ball (wCenter i) (3 * wDiam i) ∧ wDiam i ≤ 4 * wDiam j

theorem whitneyIdx_mem_whitneyIdxSet (hy : y ∈ Ω) : whitneyIdx Ω y ∈ whitneyIdxSet Ω :=
  mem_image_of_mem _ hy

/-- **Consecutive cubes are near.** If `100 |y' - y| < d(y)` then `W(y')` lies in
`B(c, 3 D)` and `D ≤ 4 D'`, where `c, D` belong to `W(y)` and `D'` to `W(y')`. -/
theorem wNear_whitneyIdx (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hy : y ∈ Ω) (hy' : y' ∈ Ω)
    (h : 100 * dist y' y < infDist y Ωᶜ) : WNear (whitneyIdx Ω y) (whitneyIdx Ω y') := by
  have hb := whitney_bounds hΩ hc hy
  have hb' := whitney_bounds hΩ hc hy'
  have h1 := infDist_le_infDist_add_dist (x := y) (y := y') (s := Ωᶜ)
  have h2 := infDist_le_infDist_add_dist (x := y') (y := y) (s := Ωᶜ)
  rw [dist_comm] at h1
  have hD := wDiam_nonneg (whitneyIdx Ω y)
  have hdist := dist_nonneg (x := y') (y := y)
  refine ⟨fun z hz ↦ ?_, by linarith⟩
  have hz' := dist_le_wDiam hz (mem_wCube_whitneyIdx Ω y')
  have hyc := wCube_subset_closedBall _ (mem_wCube_whitneyIdx Ω y)
  rw [mem_closedBall] at hyc
  rw [mem_ball]
  have := dist_triangle4 z y' y (wCenter (whitneyIdx Ω y))
  linarith

/-- **The shadow property.** If `|y - x| ≤ L₀ d(y)` with `y ∈ Ω`, then `x` lies in the
`(18 L₀ + 1)`-dilate `B(c, (18 L₀ + 1) D)` of the Whitney cube `W(y)`. -/
theorem mem_ball_whitneyIdx_of_norm_sub_le (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hL₀ : 0 < L₀)
    (hy : y ∈ Ω) (h : ‖y - x‖ ≤ L₀ * infDist y Ωᶜ) :
    x ∈ ball (wCenter (whitneyIdx Ω y)) ((18 * L₀ + 1) * wDiam (whitneyIdx Ω y)) := by
  have hb := whitney_bounds hΩ hc hy
  have hD := wDiam_pos hΩ hc (whitneyIdx_mem_whitneyIdxSet hy)
  have hyc := wCube_subset_closedBall _ (mem_wCube_whitneyIdx Ω y)
  rw [mem_closedBall] at hyc
  have h3 : L₀ * infDist y Ωᶜ < L₀ * (18 * wDiam (whitneyIdx Ω y)) :=
    mul_lt_mul_of_pos_left hb.2 hL₀
  rw [mem_ball]
  have := dist_triangle x y (wCenter (whitneyIdx Ω y))
  rw [← dist_eq_norm, dist_comm] at h
  linarith

/-- For `N ≥ 1` an open `L₀`-John domain (`L₀ > 0`) has nonempty complement. -/
theorem IsJohnDomain.compl_nonempty (hN : 1 ≤ N) (hΩ : IsOpen Ω) (hJ : IsJohnDomain Ω L₀ x₀)
    (hL₀ : 0 < L₀) : Ωᶜ.Nonempty := by
  have h := hJ.infDist_pos hN hΩ hL₀
  by_contra hc
  rw [not_nonempty_iff_eq_empty] at hc
  rw [hc, infDist_empty] at h
  exact lt_irrefl _ h

/-- **Discretization of the John curve.** A chain (possibly with repetitions) of Whitney cubes from
`W(x)` to `W(x₀)`, consecutive cubes `WNear`, with `x` in the `(18 L₀ + 1)`-dilate of each. -/
theorem exists_whitney_isChain (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hJ : IsJohnDomain Ω L₀ x₀)
    (hL₀ : 0 < L₀) (hx : x ∈ Ω) :
    ∃ l : List (WIdx N), l.head? = some (whitneyIdx Ω x) ∧
      l.getLast? = some (whitneyIdx Ω x₀) ∧ l.IsChain WNear ∧
      ∀ i ∈ l, i ∈ whitneyIdxSet Ω ∧ x ∈ ball (wCenter i) ((18 * L₀ + 1) * wDiam i) := by
  obtain ⟨γ, hγc, hγ0, hγ1, hγ⟩ := hJ.2 x hx
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hdc : ContinuousOn (fun t ↦ infDist (γ t) Ωᶜ) (Icc 0 1) :=
    (continuous_infDist_pt _).comp_continuousOn hγc
  obtain ⟨t₀, ht₀, hmin⟩ := hK.exists_isMinOn (nonempty_Icc.2 zero_le_one) hdc
  have hδ : 0 < infDist (γ t₀) Ωᶜ := infDist_compl_pos hΩ hc (hγ t₀ ht₀).1
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hγc) (infDist (γ t₀) Ωᶜ / 100) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have ht : ∀ j ≤ n + 1, (j : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun j hj ↦
    ⟨by positivity, (div_le_one hm).2 (by exact_mod_cast hj)⟩
  refine ⟨(List.range (n + 1 + 1)).map fun j : ℕ ↦ whitneyIdx Ω (γ (j / ((n + 1 : ℕ) : ℝ))),
    ?_, ?_, ?_, ?_⟩
  · rw [List.head?_map, List.head?_range]
    simp [hγ0]
  · rw [List.getLast?_map, List.getLast?_range]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Option.map_some,
      div_self hm.ne', hγ1]
  · rw [List.isChain_map, List.isChain_range_succ]
    intro k hk
    have hk1 := ht k hk.le
    have hk2 := ht (k + 1) hk
    apply wNear_whitneyIdx hΩ hc (hγ _ hk1).1 (hγ _ hk2).1
    have hd : dist (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) < η := by
      rw [Real.dist_eq, Nat.cast_succ k, add_div, add_sub_cancel_left,
        abs_of_pos (by positivity)]
      push_cast
      exact hn
    have h1 := hu _ hk2 _ hk1 hd
    have h2 : infDist (γ t₀) Ωᶜ ≤ infDist (γ (k / ((n + 1 : ℕ) : ℝ))) Ωᶜ := hmin hk1
    linarith
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have htj := ht j (Nat.lt_succ_iff.1 (List.mem_range.1 hj))
    obtain ⟨hmem, hcar⟩ := hγ _ htj
    refine ⟨whitneyIdx_mem_whitneyIdxSet hmem,
      mem_ball_whitneyIdx_of_norm_sub_le hΩ hc hL₀ hmem ?_⟩
    rwa [inv_mul_le_iff₀ hL₀] at hcar

/-- **Whitney chain in a John domain.** For `x ∈ Ω` there is a duplicate-free chain of Whitney
cubes from `W(x)` to `W(x₀)` in which consecutive cubes are `WNear` (in one order or the other)
and `x` lies in the `(18 L₀ + 1)`-dilate `B(c_P, (18 L₀ + 1) D_P)` of every cube `P`. -/
theorem exists_whitney_chain (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hJ : IsJohnDomain Ω L₀ x₀)
    (hL₀ : 0 < L₀) (hx : x ∈ Ω) :
    ∃ l : List (WIdx N), l.Nodup ∧ l.head? = some (whitneyIdx Ω x) ∧
      l.getLast? = some (whitneyIdx Ω x₀) ∧ l.IsChain (fun i j ↦ WNear i j ∨ WNear j i) ∧
      ∀ i ∈ l, i ∈ whitneyIdxSet Ω ∧ x ∈ ball (wCenter i) ((18 * L₀ + 1) * wDiam i) := by
  obtain ⟨l, hhd, hlast, hch, hmem⟩ := exists_whitney_isChain hΩ hc hJ hL₀ hx
  obtain ⟨l', hnd, hsub, hch', hhd', hlast'⟩ :=
    exists_nodup_sublist_isChain (hch.imp fun _ _ h ↦ Or.inl h)
  exact ⟨l', hnd, hhd'.trans hhd, hlast'.trans hlast, hch', fun i hi ↦ hmem i (hsub.subset hi)⟩

end GMTFoundations
