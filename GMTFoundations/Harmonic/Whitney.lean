/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Harmonic.Dyadic

/-!
# The Whitney decomposition of an open set in `ℝᴺ`

For an open `Ω ⊆ ℝᴺ` with `Ωᶜ ≠ ∅`, write `d(x) = infDist x Ωᶜ`. A dyadic cube `P` of
generation `k` is *admissible* if `8 D_k ≤ d` on `P`, where `D_k = √N 2^{-k}` bounds its
diameter. The Whitney cube `W(x)` of `x ∈ Ω` is the admissible
dyadic cube of least generation containing `x` (Stein's construction, ratio `8`). Then:

* the Whitney cubes partition `Ω` (`whitneyIdx_eq_of_mem`, `wCube_disjoint`);
* `8 D ≤ d(x) < 18 D` on a Whitney cube of size `D` (`whitney_bounds`, `whitney_bounds_of_mem`);
* the enlarged ball `B*_P = B(c_P, 4 D_P)` satisfies `B̄*_P ⊆ Ω` and `4 D_P ≤ d < 22 D_P` on it
  (`closedBall_wCenter_subset`, `le_infDist_of_mem_closedBall`);
* the balls `B*_P` have bounded overlap `≤ whitneyOverlap N = (44√N)^N |B(0,1)|`
  (`tsum_indicator_wBall_le`), by a measure argument: the cubes `P` with `y ∈ B*_P` are disjoint,
  lie in `B(y, 2 d(y))` and have volume `≥ (d(y)/(22√N))^N`.

This is the covering step of the proof of the Hurri-Syrjänen inequality (R. Hurri-Syrjänen,
*An improved Poincaré inequality*, Proc. AMS 120 (1994) 213–222).

Source: E. M. Stein, *Singular integrals and differentiability properties of functions*, VI.1.

Mathlib-only (apart from the notation `Rn N`), written for later upstreaming.
-/

open Set Metric MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-- Indices of dyadic cubes: generation and position. -/
abbrev WIdx (N : ℕ) := ℤ × (Fin N → ℤ)

/-- The dyadic cube of generation `k` containing `x` is *admissible* for `Ω`: `8 D_k ≤ d` on it,
where `d = infDist · Ωᶜ`. -/
def WhitneyAdmissible (Ω : Set (Rn N)) (k : ℤ) (x : Rn N) : Prop :=
  ∀ y ∈ dyadicCube k (dyadicIndex k x), 8 * dyadicDiam N k ≤ infDist y Ωᶜ

/-- The least admissible generation of a dyadic cube containing `x` (junk value `0` if there is
none, e.g. for `x ∉ Ω`). -/
def whitneyGen (Ω : Set (Rn N)) (x : Rn N) : ℤ := by
  classical
  exact if h : ∃ k, WhitneyAdmissible Ω k x ∧ ∀ j, WhitneyAdmissible Ω j x → k ≤ j then
    h.choose else 0

/-- The index of the Whitney cube containing `x`. -/
def whitneyIdx (Ω : Set (Rn N)) (x : Rn N) : WIdx N :=
  (whitneyGen Ω x, dyadicIndex (whitneyGen Ω x) x)

/-- The indices of the Whitney cubes of `Ω`. -/
def whitneyIdxSet (Ω : Set (Rn N)) : Set (WIdx N) := whitneyIdx Ω '' Ω

/-- The dyadic cube with index `i`. -/
def wCube (i : WIdx N) : Set (Rn N) := dyadicCube i.1 i.2

/-- The diameter bound of the dyadic cube with index `i`. -/
def wDiam (i : WIdx N) : ℝ := dyadicDiam N i.1

/-- The centre of the dyadic cube with index `i`. -/
def wCenter (i : WIdx N) : Rn N := dyadicCenter i.1 i.2

/-- The bounded-overlap constant `(44√N)^N |B(0,1)|` of the enlarged Whitney balls. -/
def whitneyOverlap (N : ℕ) : ℝ := (44 * √N) ^ N * (volume (ball (0 : Rn N) 1)).toReal

/-- The constant `(r√N)^N |B(0,1)|` comparing `|B(c, r D_P)|` with `|P|`. -/
def wBallConst (N : ℕ) (r : ℝ) : ℝ := (r * √N) ^ N * (volume (ball (0 : Rn N) 1)).toReal

/-! ### Basic properties of indexed cubes -/

theorem wDiam_nonneg (i : WIdx N) : 0 ≤ wDiam i := dyadicDiam_nonneg N i.1

theorem measurableSet_wCube (i : WIdx N) : MeasurableSet (wCube i) :=
  measurableSet_dyadicCube i.1 i.2

theorem wCenter_mem_wCube (i : WIdx N) : wCenter i ∈ wCube i := dyadicCenter_mem i.1 i.2

theorem wCube_subset_closedBall (i : WIdx N) :
    wCube i ⊆ closedBall (wCenter i) (wDiam i / 2) :=
  dyadicCube_subset_closedBall i.1 i.2

theorem dist_le_wDiam {i : WIdx N} {x y : Rn N} (hx : x ∈ wCube i) (hy : y ∈ wCube i) :
    dist x y ≤ wDiam i :=
  dist_le_dyadicDiam hx hy

theorem volume_wCube (i : WIdx N) :
    volume (wCube i) = ENNReal.ofReal ((2 : ℝ) ^ (-i.1)) ^ N :=
  volume_dyadicCube i.1 i.2

theorem volume_wCube_ne_zero (i : WIdx N) : volume (wCube i) ≠ 0 := by
  rw [volume_wCube]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (zpow_neg_two_pos _)).ne'

theorem volume_wCube_ne_top (i : WIdx N) : volume (wCube i) ≠ ⊤ := by
  simp [volume_wCube]

theorem volume_wCube_eq_wDiam (i : WIdx N) :
    volume (wCube i) = ENNReal.ofReal (wDiam i / √N) ^ N := by
  rw [volume_wCube]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [wDiam, dyadicDiam, mul_div_cancel_left₀ _ (by positivity)]

/-- `|B(c, r D_P)| ≤ (r√N)^N |B(0,1)| |P|` (an equality for `r > 0`). -/
theorem volume_ball_mul_wDiam_le (c : Rn N) (r : ℝ) (i : WIdx N) :
    volume (ball c (r * wDiam i)) ≤ ENNReal.ofReal (wBallConst N r) * volume (wCube i) := by
  rcases le_or_gt (r * wDiam i) 0 with h | h
  · simp [ball_eq_empty.2 h]
  have hB : volume (ball (0 : Rn N) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hr : 0 ≤ r := by
    by_contra hr
    push Not at hr
    nlinarith [wDiam_nonneg i]
  rw [Measure.addHaar_ball_of_pos _ _ h, finrank_euclideanSpace_fin, volume_wCube, wBallConst,
    ENNReal.ofReal_mul (pow_nonneg (by positivity) _), ENNReal.ofReal_toReal hB, wDiam, dyadicDiam,
    ← ENNReal.ofReal_pow (zpow_neg_two_pos _).le]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _), ← mul_pow, mul_assoc]

theorem whitneyIdxSet_countable (Ω : Set (Rn N)) : (whitneyIdxSet Ω).Countable :=
  Set.to_countable _

/-! ### The Whitney generation -/

section Whitney

variable {Ω : Set (Rn N)} {x y : Rn N}

theorem infDist_compl_pos (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω) :
    0 < infDist x Ωᶜ :=
  (hΩ.isClosed_compl.notMem_iff_infDist_pos hc).1 (by simpa using hx)

theorem one_le_of_mem_of_compl_nonempty (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨y, hy⟩ := hc
    have : y = x := by ext i; exact i.elim0
    exact absurd (this ▸ hx) hy
  · exact hN

theorem exists_whitneyAdmissible (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω) :
    ∃ k, WhitneyAdmissible Ω k x := by
  have hd := infDist_compl_pos hΩ hc hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd (by positivity : (0 : ℝ) < 9 * √N + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun y hy ↦ ?_⟩
  have hxy := dist_le_dyadicDiam hy (mem_dyadicCube_index (n : ℤ) x)
  have h1 := infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ)
  rw [dist_comm] at hxy
  have h2 : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2) ^ n := by simp
  rw [lt_div_iff₀ (by positivity)] at hn
  have h3 : (1 / 2 : ℝ) ^ n * (9 * √N + 1) = 9 * (√N * (1 / 2) ^ n) + (1 / 2) ^ n := by ring
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  simp only [dyadicDiam, h2] at hxy ⊢
  linarith

theorem whitneyAdmissible_bddBelow (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω) :
    ∃ b : ℤ, ∀ k, WhitneyAdmissible Ω k x → b ≤ k := by
  have hN : (1 : ℝ) ≤ √N := by
    rw [Real.one_le_sqrt]; exact_mod_cast one_le_of_mem_of_compl_nonempty hc hx
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (infDist x Ωᶜ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨-M, fun k hk ↦ ?_⟩
  have h := hk x (mem_dyadicCube_index k x)
  have hpos := zpow_neg_two_pos k
  rw [dyadicDiam] at h
  have : (2 : ℝ) ^ (-k) < 2 ^ (M : ℤ) := by
    rw [zpow_natCast]; nlinarith
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  omega

theorem whitneyGen_spec (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω) :
    WhitneyAdmissible Ω (whitneyGen Ω x) x ∧
      ∀ j, WhitneyAdmissible Ω j x → whitneyGen Ω x ≤ j := by
  classical
  have h : ∃ k, WhitneyAdmissible Ω k x ∧ ∀ j, WhitneyAdmissible Ω j x → k ≤ j := by
    obtain ⟨b, hb⟩ := whitneyAdmissible_bddBelow hc hx
    obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd ⟨b, hb⟩ (exists_whitneyAdmissible hΩ hc hx)
    exact ⟨k, hk, hmin⟩
  rw [whitneyGen, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

theorem whitneyGen_eq (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω) {k : ℤ}
    (hk : WhitneyAdmissible Ω k x) (hmin : ∀ j, WhitneyAdmissible Ω j x → k ≤ j) :
    whitneyGen Ω x = k :=
  le_antisymm ((whitneyGen_spec hΩ hc hx).2 k hk) (hmin _ (whitneyGen_spec hΩ hc hx).1)

theorem mem_wCube_whitneyIdx (Ω : Set (Rn N)) (x : Rn N) : x ∈ wCube (whitneyIdx Ω x) :=
  mem_dyadicCube_index _ x

theorem whitneyAdmissible_iff_of_le {j k : ℤ} (hjk : j ≤ k)
    (h : dyadicIndex k y = dyadicIndex k x) :
    WhitneyAdmissible Ω j y ↔ WhitneyAdmissible Ω j x := by
  rw [WhitneyAdmissible, WhitneyAdmissible, dyadicIndex_eq_of_le hjk h]

/-- **Whitney bounds** `8 D ≤ d(x) < 18 D`. -/
theorem whitney_bounds (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω) :
    8 * wDiam (whitneyIdx Ω x) ≤ infDist x Ωᶜ ∧ infDist x Ωᶜ < 18 * wDiam (whitneyIdx Ω x) := by
  obtain ⟨hk, hmin⟩ := whitneyGen_spec hΩ hc hx
  set k := whitneyGen Ω x
  refine ⟨hk x (mem_dyadicCube_index k x), ?_⟩
  have hnot : ¬ WhitneyAdmissible Ω (k - 1) x := fun h ↦ by have := hmin _ h; omega
  simp only [WhitneyAdmissible, not_forall, not_le] at hnot
  obtain ⟨y, hy, hlt⟩ := hnot
  have hxy := dist_le_dyadicDiam (mem_dyadicCube_index (k - 1) x) hy
  have h1 := infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ)
  have h2 : dyadicDiam N (k - 1) = 2 * dyadicDiam N k := by
    rw [dyadicDiam, dyadicDiam, show -(k - 1) = -k + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]
    ring
  change _ < 18 * dyadicDiam N k
  rw [h2] at hxy hlt
  linarith

/-- **Partition.** The Whitney cube of any point of `W(x)` is `W(x)`. -/
theorem whitneyIdx_eq_of_mem (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hx : x ∈ Ω)
    (hy : y ∈ wCube (whitneyIdx Ω x)) : whitneyIdx Ω y = whitneyIdx Ω x := by
  obtain ⟨hk, hmin⟩ := whitneyGen_spec hΩ hc hx
  set k := whitneyGen Ω x
  have hyx : dyadicIndex k y = dyadicIndex k x := hy
  have hk' : WhitneyAdmissible Ω k y := (whitneyAdmissible_iff_of_le le_rfl hyx).2 hk
  have hyΩ : y ∈ Ω := by
    by_contra hyΩ
    have := hk' y (mem_dyadicCube_index k y)
    rw [infDist_zero_of_mem hyΩ] at this
    have := infDist_compl_pos hΩ hc hx
    have := (whitney_bounds hΩ hc hx).2
    change _ < 18 * dyadicDiam N k at this
    linarith
  have hgen : whitneyGen Ω y = k := by
    refine whitneyGen_eq hΩ hc hyΩ hk' fun j hj ↦ ?_
    by_contra hjk
    push Not at hjk
    exact absurd (hmin j ((whitneyAdmissible_iff_of_le hjk.le hyx).1 hj)) (not_le.2 hjk)
  simp only [whitneyIdx, hgen]
  exact Prod.ext rfl hyx

/-- The index set of Whitney cubes, unpacked. -/
theorem whitneyIdx_eq_of_mem_wCube (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) (hy : y ∈ wCube i) : whitneyIdx Ω y = i := by
  obtain ⟨x, hx, rfl⟩ := hi
  exact whitneyIdx_eq_of_mem hΩ hc hx hy

theorem mem_of_mem_wCube (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) (hy : y ∈ wCube i) : y ∈ Ω := by
  obtain ⟨x, hx, rfl⟩ := hi
  have hb := whitney_bounds hΩ hc hx
  have hd := (whitneyGen_spec hΩ hc hx).1 y hy
  by_contra hyΩ
  rw [infDist_zero_of_mem hyΩ] at hd
  have := infDist_compl_pos hΩ hc hx
  change 8 * wDiam (whitneyIdx Ω x) ≤ 0 at hd
  linarith [hb.1, hb.2]

/-- The Whitney bounds hold at every point of a Whitney cube. -/
theorem whitney_bounds_of_mem (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) (hy : y ∈ wCube i) :
    8 * wDiam i ≤ infDist y Ωᶜ ∧ infDist y Ωᶜ < 18 * wDiam i := by
  have := whitney_bounds hΩ hc (mem_of_mem_wCube hΩ hc hi hy)
  rwa [whitneyIdx_eq_of_mem_wCube hΩ hc hi hy] at this

theorem wDiam_pos (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N} (hi : i ∈ whitneyIdxSet Ω) :
    0 < wDiam i := by
  have hc' := wCenter_mem_wCube i
  have h := whitney_bounds_of_mem hΩ hc hi hc'
  have := infDist_compl_pos hΩ hc (mem_of_mem_wCube hΩ hc hi hc')
  linarith [h.2]

theorem wCube_subset_ball (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) : wCube i ⊆ ball (wCenter i) (wDiam i) :=
  (wCube_subset_closedBall i).trans
    (closedBall_subset_ball (half_lt_self (wDiam_pos hΩ hc hi)))

theorem wCube_subset (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) : wCube i ⊆ Ω :=
  fun _ hy ↦ mem_of_mem_wCube hΩ hc hi hy

/-- On the closed enlarged ball `B̄(c_P, 4 D_P)`: `4 D_P ≤ d < 22 D_P`. -/
theorem le_infDist_of_mem_closedBall (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) (hy : y ∈ closedBall (wCenter i) (4 * wDiam i)) :
    4 * wDiam i ≤ infDist y Ωᶜ ∧ infDist y Ωᶜ < 22 * wDiam i := by
  have h := whitney_bounds_of_mem hΩ hc hi (wCenter_mem_wCube i)
  rw [mem_closedBall] at hy
  have h1 := infDist_le_infDist_add_dist (x := y) (y := wCenter i) (s := Ωᶜ)
  have h2 := infDist_le_infDist_add_dist (x := wCenter i) (y := y) (s := Ωᶜ)
  rw [dist_comm] at h2
  constructor <;> linarith [h.1, h.2]

theorem le_infDist_of_mem_ball (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) (hy : y ∈ ball (wCenter i) (4 * wDiam i)) :
    4 * wDiam i ≤ infDist y Ωᶜ :=
  (le_infDist_of_mem_closedBall hΩ hc hi (ball_subset_closedBall hy)).1

/-- The closed enlarged ball `B̄(c_P, 4 D_P)` lies in `Ω`. -/
theorem closedBall_wCenter_subset (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) : closedBall (wCenter i) (4 * wDiam i) ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  have h := (le_infDist_of_mem_closedBall hΩ hc hi hy).1
  rw [infDist_zero_of_mem hyΩ] at h
  linarith [wDiam_pos hΩ hc hi]

theorem ball_wCenter_subset (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) : ball (wCenter i) (4 * wDiam i) ⊆ Ω :=
  ball_subset_closedBall.trans (closedBall_wCenter_subset hΩ hc hi)

/-- Distinct Whitney cubes are disjoint. -/
theorem wCube_disjoint (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {i j : WIdx N}
    (hi : i ∈ whitneyIdxSet Ω) (hj : j ∈ whitneyIdxSet Ω) (hij : i ≠ j) :
    Disjoint (wCube i) (wCube j) :=
  Set.disjoint_left.2 fun _ hyi hyj ↦
    hij ((whitneyIdx_eq_of_mem_wCube hΩ hc hi hyi).symm.trans
      (whitneyIdx_eq_of_mem_wCube hΩ hc hj hyj))

theorem pairwise_disjoint_wCube (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) :
    Pairwise (Function.onFun Disjoint fun i : whitneyIdxSet Ω ↦ wCube (i : WIdx N)) :=
  fun i j hij ↦ wCube_disjoint hΩ hc i.2 j.2 (Subtype.coe_ne_coe.2 hij)

/-- The Whitney cubes cover `Ω`. -/
theorem iUnion_wCube (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) :
    ⋃ i : whitneyIdxSet Ω, wCube (i : WIdx N) = Ω := by
  refine subset_antisymm (iUnion_subset fun i ↦ wCube_subset hΩ hc i.2) fun x hx ↦ ?_
  exact mem_iUnion.2 ⟨⟨whitneyIdx Ω x, x, hx, rfl⟩, mem_wCube_whitneyIdx Ω x⟩

/-! ### Bounded overlap of the enlarged balls -/

/-- **Bounded overlap.** Every point lies in at most `whitneyOverlap N` of the enlarged Whitney
balls `B(c_P, 4 D_P)`. -/
theorem tsum_indicator_wBall_le (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (y : Rn N) :
    ∑' i : whitneyIdxSet Ω, (ball (wCenter (i : WIdx N)) (4 * wDiam (i : WIdx N))).indicator 1 y
      ≤ ENNReal.ofReal (whitneyOverlap N) := by
  by_cases hex : ∃ i : whitneyIdxSet Ω, y ∈ ball (wCenter (i : WIdx N)) (4 * wDiam (i : WIdx N))
  swap
  · push Not at hex
    simp [indicator_of_notMem (hex _)]
  obtain ⟨i₀, hi₀⟩ := hex
  set d := infDist y Ωᶜ
  have hD₀ := wDiam_pos hΩ hc i₀.2
  have hd : 0 < d := by linarith [le_infDist_of_mem_ball hΩ hc i₀.2 hi₀]
  have hN : 0 < √(N : ℝ) := by
    obtain ⟨x, hx, -⟩ := i₀.2
    exact Real.sqrt_pos.2 (by exact_mod_cast one_le_of_mem_of_compl_nonempty hc hx)
  set m : ℝ := (d / (22 * √N)) ^ N
  have hm : 0 < m := by positivity
  -- each cube whose enlarged ball contains `y` lies in `B(y, 2d)` and has volume `≥ m`
  have key : ∀ i : whitneyIdxSet Ω,
      ENNReal.ofReal m * (ball (wCenter (i : WIdx N)) (4 * wDiam (i : WIdx N))).indicator 1 y ≤
        volume (wCube (i : WIdx N) ∩ ball y (2 * d)) := by
    intro i
    by_cases hy : y ∈ ball (wCenter (i : WIdx N)) (4 * wDiam (i : WIdx N))
    swap
    · simp [indicator_of_notMem hy]
    rw [indicator_of_mem hy, Pi.one_apply, mul_one]
    obtain ⟨h4, h22⟩ := le_infDist_of_mem_closedBall hΩ hc i.2 (ball_subset_closedBall hy)
    have hsub : wCube (i : WIdx N) ⊆ ball y (2 * d) := by
      intro z hz
      have h1 := wCube_subset_closedBall _ hz
      rw [mem_closedBall] at h1
      rw [mem_ball] at hy ⊢
      have := dist_triangle_right z y (wCenter (i : WIdx N))
      linarith
    rw [inter_eq_left.2 hsub, volume_wCube_eq_wDiam,
      ← ENNReal.ofReal_pow (div_nonneg (wDiam_nonneg _) hN.le)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ N)
    rw [div_le_div_iff₀ (by positivity) hN]
    nlinarith
  have hsum : ENNReal.ofReal m * ∑' i : whitneyIdxSet Ω,
      (ball (wCenter (i : WIdx N)) (4 * wDiam (i : WIdx N))).indicator 1 y ≤
        volume (ball y (2 * d)) := by
    rw [← ENNReal.tsum_mul_left]
    calc _ ≤ ∑' i : whitneyIdxSet Ω, volume (wCube (i : WIdx N) ∩ ball y (2 * d)) :=
          tsum_le_tsum key
      _ = volume (⋃ i : whitneyIdxSet Ω, wCube (i : WIdx N) ∩ ball y (2 * d)) :=
          (measure_iUnion (fun i j hij ↦ ((pairwise_disjoint_wCube hΩ hc hij).mono
            inter_subset_left inter_subset_left))
            fun i ↦ (measurableSet_wCube _).inter measurableSet_ball).symm
      _ ≤ _ := measure_mono (iUnion_subset fun _ ↦ inter_subset_right)
  have hball : volume (ball y (2 * d)) = ENNReal.ofReal m * ENNReal.ofReal (whitneyOverlap N) := by
    have hB : volume (ball (0 : Rn N) 1) ≠ ⊤ := measure_ball_lt_top.ne
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace_fin,
      whitneyOverlap, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB, ← mul_assoc,
      ← ENNReal.ofReal_mul hm.le, ← mul_pow]
    congr 3
    field_simp
    ring
  rw [hball] at hsum
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hm) ENNReal.ofReal_ne_top).1 hsum

end Whitney

end GMTFoundations
