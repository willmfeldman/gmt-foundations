/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Measure.UltrafilterLimit
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.Filter.AtTopBot.Floor

/-!
# Construction of the bubble decomposition

The recursive construction behind `GMTFoundations.exists_bubbleDecomposition`
(`GMTFoundations/Measure/ConcentrationCompactness.lean`). It works with a sequence of finite
measures `μ n` on `ℝ` of total mass `≤ M` and takes every limit along the hyperfilter on `ℕ`
(`GMTFoundations.ulim`); one subsequence is extracted at the end.

At stage `j` the current remainder `rem j n` has Lions' concentration level
`Λ_j = ⨆ R, ulim_n sup_c rem j n (B(c, R))`. If `Λ_j > 0`, a centre `a_j n` is chosen whose
profile carries more than `Λ_j / 2`; if `Λ_j = 0`, a dummy centre far from all earlier ones is
used. A cut radius `ρ_j n → ∞` is chosen so that the cut ball `B(a_j n, ρ_j n)` carries the whole
bubble mass `λ_j` in the limit, and the next remainder is `rem j n` restricted to the complement
of the cut ball. The pieces `piece j n = rem j n ⌊ B(a_j n, ρ_j n)` decompose `μ n` exactly
(`eq_rem_add_sum_piece`).

## Main definitions

* `maxBallMass ν R`: Lévy's concentration function `sup_c ν (B(c, R))`.
* `concLevel g`, `profile g b R`, `profileMass g b`: Lions' concentration level and the profile
  of a sequence of measures around the centres `b n`.
* `stage μ j`: the stage-`j` remainder and a bound on the earlier centres;
  `centre μ j`, `cutRadius μ j`, `piece μ j`, `bmass μ j`: the bubbles.

## Main results

* `exists_stepSpec`: one step of the construction.
* `stepSpec_stage` (I1), `eq_rem_add_sum_piece` (I2), `rem_eq_zero_of_subset_cutBall` (I3),
  `abs_centre_le_far` (I4): the invariants of the recursion.

## References

* P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The
  locally compact case, part 1*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 109–145.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

namespace ConcentrationCompactness

/-- The hyperfilter on `ℕ`, along which all limits of the construction are taken. -/
local notation "𝒰" => ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

/-! ### Concentration functions of a sequence of measures -/

/-- Lévy's concentration function of a measure: the largest mass of a ball of radius `R`. -/
def maxBallMass (ν : Measure ℝ) (R : ℝ) : ℝ≥0∞ :=
  ⨆ c : ℝ, ν (ball c R)

/-- The hyperfilter limit of the concentration functions at radius `R`. -/
def concLim (g : ℕ → Measure ℝ) (R : ℕ) : ℝ≥0∞ :=
  ulim fun n => maxBallMass (g n) R

/-- Lions' concentration level `Λ = lim_R lim_n sup_c g n (B(c, R))` (limits along the
hyperfilter in `n`). -/
def concLevel (g : ℕ → Measure ℝ) : ℝ≥0∞ :=
  ⨆ R : ℕ, concLim g R

/-- The profile `ν(R) = lim_n g n (B(b n, R))` of `g` around the centres `b`. -/
def profile (g : ℕ → Measure ℝ) (b : ℕ → ℝ) (R : ℕ) : ℝ≥0∞ :=
  ulim fun n => g n (ball (b n) R)

/-- The mass `sup_R ν(R)` of the profile of `g` around the centres `b`. -/
def profileMass (g : ℕ → Measure ℝ) (b : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ R : ℕ, profile g b R

section Bounds

variable {g : ℕ → Measure ℝ} {M : ℝ≥0∞}

/-- Ball masses grow with the (natural) radius. -/
theorem monotone_measure_ball (ν : Measure ℝ) (c : ℝ) : Monotone fun R : ℕ => ν (ball c R) :=
  fun _ _ h => measure_mono (ball_subset_ball (Nat.cast_le.2 h))

theorem maxBallMass_le (hg : ∀ n, g n univ ≤ M) (n : ℕ) (R : ℝ) : maxBallMass (g n) R ≤ M :=
  iSup_le fun _ => (measure_mono (subset_univ _)).trans (hg n)

theorem concLevel_le (hg : ∀ n, g n univ ≤ M) : concLevel g ≤ M :=
  iSup_le fun _ => ulim_le (Eventually.of_forall fun n => maxBallMass_le hg n _)

theorem profile_le (hg : ∀ n, g n univ ≤ M) (b : ℕ → ℝ) (R : ℕ) : profile g b R ≤ M :=
  ulim_le (Eventually.of_forall fun n => (measure_mono (subset_univ _)).trans (hg n))

theorem profileMass_le (hg : ∀ n, g n univ ≤ M) (b : ℕ → ℝ) : profileMass g b ≤ M :=
  iSup_le (profile_le hg b)

theorem profile_mono (g : ℕ → Measure ℝ) (b : ℕ → ℝ) : Monotone (profile g b) :=
  fun _ _ h => ulim_mono (Eventually.of_forall fun n => monotone_measure_ball (g n) (b n) h)

theorem profile_le_profileMass (g : ℕ → Measure ℝ) (b : ℕ → ℝ) (R : ℕ) :
    profile g b R ≤ profileMass g b :=
  le_iSup (profile g b) R

end Bounds

/-! ### One step -/

/-- The specification of one step: centres `b` and cut radii `ρ → ∞` such that the cut balls
carry the whole profile mass in the limit, the profile mass is at least half the concentration
level, and either the centres are far (`b n = D n + n + 1`, the dummy case) or the profile is
nonzero at some radius. -/
structure StepSpec (g : ℕ → Measure ℝ) (D : ℕ → ℝ) (b : ℕ → ℝ) (ρ : ℕ → ℕ) : Prop where
  tendsto_radius : Tendsto ρ 𝒰 atTop
  tendsto_cut : Tendsto (fun n => g n (ball (b n) (ρ n))) 𝒰 (𝓝 (profileMass g b))
  concLevel_le : concLevel g ≤ 2 * profileMass g b
  far_or_pos : (∀ n, b n = D n + n + 1) ∨ ∃ R₀ : ℕ, 0 < profile g b R₀

/-- **One step** (Lemma S): a half-maximal bubble with its cut radii. -/
theorem exists_stepSpec {g : ℕ → Measure ℝ} {M : ℝ≥0∞} (hg : ∀ n, g n univ ≤ M) (hM : M ≠ ∞)
    (D : ℕ → ℝ) : ∃ b ρ, StepSpec g D b ρ := by
  classical
  -- the centres, with `concLevel_le` and `far_or_pos`
  obtain ⟨b, hle, hfar⟩ : ∃ b : ℕ → ℝ, concLevel g ≤ 2 * profileMass g b ∧
      ((∀ n, b n = D n + n + 1) ∨ ∃ R₀ : ℕ, 0 < profile g b R₀) := by
    by_cases hΛ : concLevel g = 0
    · exact ⟨fun n => D n + n + 1, by simp [hΛ], Or.inl fun _ => rfl⟩
    have hΛt : concLevel g ≠ ∞ := ne_top_of_le_ne_top hM (concLevel_le hg)
    obtain ⟨R₀, hR₀⟩ := lt_iSup_iff.1 (ENNReal.half_lt_self hΛ hΛt)
    obtain ⟨q, hq1, hq2⟩ := exists_between hR₀
    have hev : ∀ᶠ n in 𝒰, ∃ c, q < g n (ball c R₀) := by
      filter_upwards [(tendsto_ulim _).eventually_const_lt hq2] with n hn
      exact lt_iSup_iff.1 hn
    let b : ℕ → ℝ := fun n => if h : ∃ c, q < g n (ball c R₀) then h.choose else 0
    have hb : ∀ᶠ n in 𝒰, q < g n (ball (b n) R₀) := by
      filter_upwards [hev] with n hn
      simp only [b, dite_eq_left hn]
      exact hn.choose_spec
    have hqP : q ≤ profile g b R₀ := le_ulim (hb.mono fun _ h => h.le)
    refine ⟨b, ?_, Or.inr ⟨R₀, zero_le.trans_lt (hq1.trans_le hqP)⟩⟩
    have h1 : concLevel g / 2 < profileMass g b :=
      hq1.trans_le (hqP.trans (profile_le_profileMass g b R₀))
    rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at h1
    rw [mul_comm]
    exact h1.le
  -- the cut radii
  obtain ⟨ρ, hρ, hcut⟩ := exists_tendsto_diag_of_tendsto
    (y := fun n R => g n (ball (b n) R)) (fun n => monotone_measure_ball (g n) (b n))
    (ν := profile g b) (fun R => tendsto_ulim _)
    (ne_top_of_le_ne_top hM (profileMass_le hg b))
  exact ⟨b, ρ, ⟨hρ, hcut, hle, hfar⟩⟩

/-! ### The recursion -/

/-- The state of the recursion before stage `j`: the remainder (indexed by the original `n`) and
a bound `far n` on the absolute values of the earlier centres. -/
structure Stage where
  /-- The remainder before this stage's cut. -/
  rem : ℕ → Measure ℝ
  /-- A bound on `|centre i n|` for all earlier `i`. -/
  far : ℕ → ℝ

/-- The centres and cut radii chosen at a stage (junk if no step exists). -/
def stepChoice (s : Stage) : (ℕ → ℝ) × (ℕ → ℕ) := by
  classical
  exact if h : ∃ p : (ℕ → ℝ) × (ℕ → ℕ), StepSpec s.rem s.far p.1 p.2 then h.choose else (0, 0)

/-- The stages of the construction. -/
def stage (μ : ℕ → Measure ℝ) : ℕ → Stage
  | 0 => ⟨μ, fun _ => 0⟩
  | j + 1 =>
    let s := stage μ j
    let p := stepChoice s
    ⟨fun n => (s.rem n).restrict (ball (p.1 n) (p.2 n))ᶜ, fun n => max (s.far n) |p.1 n|⟩

variable (μ : ℕ → Measure ℝ)

/-- The centre `a_j n` of the `j`-th bubble. -/
def centre (j : ℕ) : ℕ → ℝ := (stepChoice (stage μ j)).1

/-- The cut radius `ρ_j n` of the `j`-th bubble. -/
def cutRadius (j : ℕ) : ℕ → ℕ := (stepChoice (stage μ j)).2

/-- The cut ball `B(a_j n, ρ_j n)`. -/
def cutBall (j n : ℕ) : Set ℝ := ball (centre μ j n) (cutRadius μ j n)

/-- The `j`-th bubble piece: the stage-`j` remainder restricted to the cut ball. -/
def piece (j n : ℕ) : Measure ℝ := ((stage μ j).rem n).restrict (cutBall μ j n)

/-- The profile `ν_j` of the `j`-th bubble. -/
def prof (j R : ℕ) : ℝ≥0∞ := profile (stage μ j).rem (centre μ j) R

/-- The mass `λ_j` of the `j`-th bubble. -/
def bmass (j : ℕ) : ℝ≥0∞ := profileMass (stage μ j).rem (centre μ j)

@[simp] theorem stage_zero_rem : (stage μ 0).rem = μ := rfl

@[simp] theorem stage_succ_rem (j n : ℕ) :
    (stage μ (j + 1)).rem n = ((stage μ j).rem n).restrict (cutBall μ j n)ᶜ := rfl

@[simp] theorem stage_succ_far (j n : ℕ) :
    (stage μ (j + 1)).far n = max ((stage μ j).far n) |centre μ j n| := rfl

theorem measurableSet_cutBall (j n : ℕ) : MeasurableSet (cutBall μ j n) := measurableSet_ball

/-! ### Invariants -/

/-- I0: the remainders decrease. -/
theorem rem_succ_le (j n : ℕ) : (stage μ (j + 1)).rem n ≤ (stage μ j).rem n := by
  rw [stage_succ_rem]; exact Measure.restrict_le_self

/-- I0: the remainders decrease. -/
theorem rem_le_rem {i j : ℕ} (hij : i ≤ j) (n : ℕ) : (stage μ j).rem n ≤ (stage μ i).rem n := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (rem_succ_le μ j n).trans ih

/-- I0: every remainder lies below `μ`. -/
theorem rem_le (j n : ℕ) : (stage μ j).rem n ≤ μ n := rem_le_rem μ (Nat.zero_le j) n

variable {μ}

/-- I0: the remainders have mass at most `M`. -/
theorem rem_univ_le {M : ℝ≥0∞} (hμ : ∀ n, μ n univ ≤ M) (j n : ℕ) : (stage μ j).rem n univ ≤ M :=
  (rem_le μ j n univ).trans (hμ n)

/-- I1: every stage satisfies the step specification. -/
theorem stepSpec_stage {M : ℝ≥0∞} (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (j : ℕ) :
    StepSpec (stage μ j).rem (stage μ j).far (centre μ j) (cutRadius μ j) := by
  classical
  have h : ∃ p : (ℕ → ℝ) × (ℕ → ℕ), StepSpec (stage μ j).rem (stage μ j).far p.1 p.2 := by
    obtain ⟨b, ρ, hs⟩ := exists_stepSpec (rem_univ_le hμ j) hM (stage μ j).far
    exact ⟨(b, ρ), hs⟩
  have : stepChoice (stage μ j) = h.choose := by
    unfold stepChoice; rw [dite_eq_left h]
  simp only [centre, cutRadius, this]
  exact h.choose_spec

variable (μ)

/-- I2 (one step): the remainder is the next piece plus the next remainder. -/
theorem rem_eq_piece_add_rem_succ (j n : ℕ) :
    (stage μ j).rem n = piece μ j n + (stage μ (j + 1)).rem n := by
  rw [stage_succ_rem, piece, Measure.restrict_add_restrict_compl (measurableSet_cutBall μ j n)]

/-- I2: the exact decomposition `μ n = rem_j n + ∑_{i < j} piece_i n`. -/
theorem eq_rem_add_sum_piece (j n : ℕ) :
    μ n = (stage μ j).rem n + ∑ i ∈ Finset.range j, piece μ i n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, rem_eq_piece_add_rem_succ μ j n, Finset.sum_range_succ]
    abel

/-- I2, evaluated at a set. -/
theorem apply_eq_rem_add_sum_piece (j n : ℕ) (s : Set ℝ) :
    μ n s = (stage μ j).rem n s + ∑ i ∈ Finset.range j, piece μ i n s := by
  conv_lhs => rw [eq_rem_add_sum_piece μ j n]
  simp

/-- I3: later remainders vanish on earlier cut balls. -/
theorem rem_eq_zero_of_subset_cutBall {i j : ℕ} (hij : i < j) (n : ℕ) {s : Set ℝ}
    (hs : s ⊆ cutBall μ i n) : (stage μ j).rem n s = 0 := by
  have h1 : (stage μ (i + 1)).rem n (cutBall μ i n) = 0 := by
    rw [stage_succ_rem, Measure.restrict_apply (measurableSet_cutBall μ i n), inter_compl_self,
      measure_empty]
  refine le_antisymm ?_ zero_le
  calc (stage μ j).rem n s ≤ (stage μ (i + 1)).rem n s := rem_le_rem μ hij n s
    _ ≤ (stage μ (i + 1)).rem n (cutBall μ i n) := measure_mono hs
    _ = 0 := h1

/-- I4 (monotonicity of `far`). -/
theorem far_mono {i j : ℕ} (hij : i ≤ j) (n : ℕ) : (stage μ i).far n ≤ (stage μ j).far n := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [stage_succ_far]; exact le_max_left _ _)

/-- I4: `far` bounds the earlier centres. -/
theorem abs_centre_le_far {i j : ℕ} (hij : i < j) (n : ℕ) : |centre μ i n| ≤ (stage μ j).far n :=
  (by rw [stage_succ_far]; exact le_max_right _ _ : |centre μ i n| ≤ (stage μ (i + 1)).far n).trans
    (far_mono μ hij n)

/-! ### Bubble properties -/

/-- Piece masses are bounded by the remainder. -/
theorem piece_le_rem (j n : ℕ) : piece μ j n ≤ (stage μ j).rem n := Measure.restrict_le_self

/-- The ball masses of the remainder converge to the profile along the hyperfilter. -/
theorem tendsto_rem_ball (j R : ℕ) :
    Tendsto (fun n => (stage μ j).rem n (ball (centre μ j n) R)) 𝒰 (𝓝 (prof μ j R)) :=
  tendsto_ulim _

variable {μ} {M : ℝ≥0∞}

/-- B1: separation along the hyperfilter. -/
theorem tendsto_abs_centre_sub (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) {i j : ℕ} (hij : i < j) :
    Tendsto (fun n => |centre μ j n - centre μ i n|) 𝒰 atTop := by
  rcases (stepSpec_stage hμ hM j).far_or_pos with hfar | ⟨R₀, hR₀⟩
  · refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
    have h1 := abs_centre_le_far μ hij n
    have h2 := le_abs_self (centre μ i n)
    have h3 := le_abs_self (centre μ j n - centre μ i n)
    rw [hfar n] at h3 ⊢
    linarith
  · refine tendsto_atTop.2 fun A => ?_
    rcases hyperfilter_eventually_or_not (fun n => A ≤ |centre μ j n - centre μ i n|) with h | h
    · exact h
    exfalso
    have hρ := tendsto_atTop.1 (stepSpec_stage hμ hM i).tendsto_radius ⌈A + R₀⌉₊
    have hzero : ∀ᶠ n in 𝒰, (stage μ j).rem n (ball (centre μ j n) R₀) ≤ 0 := by
      filter_upwards [h, hρ] with n hn hn'
      refine (rem_eq_zero_of_subset_cutBall μ hij n (ball_subset_ball' ?_)).le
      rw [Real.dist_eq]
      have : A + R₀ ≤ (cutRadius μ i n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn')
      push Not at hn
      linarith
    exact absurd (hR₀.trans_le (ulim_le hzero)) (lt_irrefl 0)

/-- B2: the piece masses converge to the bubble mass. -/
theorem tendsto_piece_univ (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (j : ℕ) :
    Tendsto (fun n => piece μ j n univ) 𝒰 (𝓝 (bmass μ j)) := by
  have h := (stepSpec_stage hμ hM j).tendsto_cut
  simpa only [piece, Measure.restrict_apply_univ, cutBall, bmass] using h

/-- B3: the bubble masses of the first `J` bubbles add up to at most `M`. -/
theorem sum_bmass_le (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (J : ℕ) :
    ∑ i ∈ Finset.range J, bmass μ i ≤ M := by
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range J, piece μ i n univ) 𝒰
      (𝓝 (∑ i ∈ Finset.range J, bmass μ i)) :=
    tendsto_finsetSum _ fun i _ => tendsto_piece_univ hμ hM i
  refine le_of_tendsto' ht fun n => ?_
  calc ∑ i ∈ Finset.range J, piece μ i n univ
      ≤ (stage μ J).rem n univ + ∑ i ∈ Finset.range J, piece μ i n univ := le_add_self
    _ = μ n univ := (apply_eq_rem_add_sum_piece μ J n univ).symm
    _ ≤ M := hμ n

/-- B3: the bubble masses add up to at most `M`. -/
theorem tsum_bmass_le (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) : ∑' i, bmass μ i ≤ M :=
  ENNReal.tsum_le_of_sum_range_le (sum_bmass_le hμ hM)

theorem bmass_ne_top (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (j : ℕ) : bmass μ j ≠ ∞ :=
  ne_top_of_le_ne_top hM (profileMass_le (rem_univ_le hμ j) _)

/-- B3: the bubble masses tend to `0`. -/
theorem tendsto_bmass_zero (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) :
    Tendsto (bmass μ) atTop (𝓝 0) :=
  ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top hM (tsum_bmass_le hμ hM))

variable (μ) in
/-- B4: the profiles are monotone. -/
theorem prof_mono (j : ℕ) : Monotone (prof μ j) := profile_mono _ _

variable (μ) in
/-- B4: the profiles lie below the bubble mass. -/
theorem prof_le_bmass (j R : ℕ) : prof μ j R ≤ bmass μ j := profile_le_profileMass _ _ R

variable (μ) in
/-- B4: the profiles converge to the bubble mass. -/
theorem tendsto_prof (j : ℕ) : Tendsto (prof μ j) atTop (𝓝 (bmass μ j)) :=
  tendsto_atTop_iSup (prof_mono μ j)

/-- B4: the profile defect `λ_j - ν_j(K)` tends to `0`. -/
theorem tendsto_bmass_sub_prof (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (j : ℕ) :
    Tendsto (fun K => bmass μ j - prof μ j K) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_prof μ j)
    (Or.inl (bmass_ne_top hμ hM j))

/-- B5: the tails of a piece converge to the profile defect. -/
theorem tendsto_piece_compl (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (i K : ℕ) :
    Tendsto (fun n => piece μ i n (ball (centre μ i n) K)ᶜ) 𝒰 (𝓝 (bmass μ i - prof μ i K)) := by
  have h1 : Tendsto (fun n => piece μ i n univ - (stage μ i).rem n (ball (centre μ i n) K)) 𝒰
      (𝓝 (bmass μ i - prof μ i K)) :=
    ENNReal.Tendsto.sub (tendsto_piece_univ hμ hM i) (tendsto_rem_ball μ i K)
      (Or.inl (bmass_ne_top hμ hM i))
  refine h1.congr' ?_
  filter_upwards [tendsto_atTop.1 (stepSpec_stage hμ hM i).tendsto_radius K] with n hn
  have hball : piece μ i n (ball (centre μ i n) K) = (stage μ i).rem n (ball (centre μ i n) K) := by
    rw [piece, Measure.restrict_apply measurableSet_ball, cutBall,
      inter_eq_left.2 (ball_subset_ball (by exact_mod_cast hn))]
  have hfin : piece μ i n (ball (centre μ i n) K) ≠ ∞ :=
    ne_top_of_le_ne_top hM (((piece_le_rem μ i n) _).trans
      ((measure_mono (subset_univ _)).trans (rem_univ_le hμ i n)))
  rw [← measure_add_measure_compl (μ := piece μ i n) measurableSet_ball, ← hball,
    ENNReal.add_sub_cancel_left hfin]

/-- B6: earlier pieces do not see later bubbles. -/
theorem tendsto_piece_ball_zero (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) {i j : ℕ} (hij : i < j)
    (R : ℕ) : Tendsto (fun n => piece μ i n (ball (centre μ j n) R)) 𝒰 (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨K, hK⟩ := ((tendsto_bmass_sub_prof hμ hM i).eventually_lt_const hε).exists
  filter_upwards [(tendsto_piece_compl hμ hM i K).eventually_lt_const hK,
    tendsto_atTop.1 (tendsto_abs_centre_sub hμ hM hij) ((R : ℝ) + K)] with n h1 h2
  refine (measure_mono ?_).trans h1.le
  intro x hx hx'
  rw [mem_ball, Real.dist_eq] at hx hx'
  have := abs_sub_le (centre μ j n) x (centre μ i n)
  rw [abs_sub_comm (centre μ j n) x] at this
  linarith

/-- B7: the ball masses of the original sequence around a bubble converge to its profile. -/
theorem tendsto_measure_ball_centre (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (j R : ℕ) :
    Tendsto (fun n => μ n (ball (centre μ j n) R)) 𝒰 (𝓝 (prof μ j R)) := by
  have h := (tendsto_rem_ball μ j R).add (tendsto_finsetSum (Finset.range j) fun i hi =>
    tendsto_piece_ball_zero hμ hM (Finset.mem_range.1 hi) R)
  simp only [Finset.sum_const_zero, add_zero] at h
  exact h.congr fun n => (apply_eq_rem_add_sum_piece μ j n _).symm

/-- B8: the concentration level of the stage-`j` remainder is at most twice the bubble mass. -/
theorem concLevel_rem_le (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (j : ℕ) :
    concLevel (stage μ j).rem ≤ 2 * bmass μ j :=
  (stepSpec_stage hμ hM j).concLevel_le

variable (μ) in
/-- The union of the balls `B(a_i n, K)`, `i < J`. -/
def outerSet (J K n : ℕ) : Set ℝ := ⋃ i < J, ball (centre μ i n) K

variable (μ) in
/-- The largest mass of `μ n` in a ball of radius `R` off the balls `B(a_i n, K)`, `i < J`. -/
def outerMass (J K R n : ℕ) : ℝ≥0∞ := ⨆ c : ℝ, μ n ((outerSet μ J K n)ᶜ ∩ ball c R)

variable (μ) in
theorem measurableSet_outerSet (J K n : ℕ) : MeasurableSet (outerSet μ J K n) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_ball

/-- B9: vanishing along the hyperfilter. -/
theorem ulim_outerMass_le (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) (J K R : ℕ) :
    ulim (outerMass μ J K R) ≤
      2 * bmass μ J + ∑ i ∈ Finset.range J, (bmass μ i - prof μ i K) := by
  set T : ℕ → ℝ≥0∞ := fun n => ∑ i ∈ Finset.range J, piece μ i n (ball (centre μ i n) K)ᶜ
  have hle : ∀ n, outerMass μ J K R n ≤ maxBallMass ((stage μ J).rem n) R + T n := by
    intro n
    refine iSup_le fun c => ?_
    rw [apply_eq_rem_add_sum_piece μ J n]
    refine add_le_add ((measure_mono inter_subset_right).trans
      (le_iSup (fun c => (stage μ J).rem n (ball c R)) c)) ?_
    refine Finset.sum_le_sum fun i hi => measure_mono ?_
    intro x hx hxi
    exact hx.1 (mem_iUnion₂.2 ⟨i, Finset.mem_range.1 hi, hxi⟩)
  have hlim : Tendsto (fun n => maxBallMass ((stage μ J).rem n) R + T n) 𝒰
      (𝓝 (concLim (stage μ J).rem R + ∑ i ∈ Finset.range J, (bmass μ i - prof μ i K))) :=
    (tendsto_ulim _).add (tendsto_finsetSum _ fun i _ => tendsto_piece_compl hμ hM i K)
  calc ulim (outerMass μ J K R)
      ≤ concLim (stage μ J).rem R + ∑ i ∈ Finset.range J, (bmass μ i - prof μ i K) :=
        le_of_tendsto_of_tendsto' (tendsto_ulim _) hlim hle
    _ ≤ 2 * bmass μ J + ∑ i ∈ Finset.range J, (bmass μ i - prof μ i K) := by
        gcongr
        exact (le_iSup (concLim (stage μ J).rem) R).trans (concLevel_rem_le hμ hM J)

/-! ### Extraction -/

/-- **Measure core** (E1–E3): along one strictly monotone `φ`, the centres separate, the ball
masses around each centre converge to the profile at every natural radius, and the off-bubble
concentration functions converge to their hyperfilter limits. -/
theorem exists_extraction (hμ : ∀ n, μ n univ ≤ M) (hM : M ≠ ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i j, i ≠ j → ∀ A : ℕ, ∀ᶠ k in atTop, (A : ℝ) ≤ |centre μ i (φ k) - centre μ j (φ k)|) ∧
      (∀ j K : ℕ, Tendsto (fun k => μ (φ k) (ball (centre μ j (φ k)) K)) atTop
        (𝓝 (prof μ j K))) ∧
      (∀ J K R : ℕ, Tendsto (fun k => outerMass μ J K R (φ k)) atTop
        (𝓝 (ulim (outerMass μ J K R)))) := by
  let F : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → Filter ℕ := fun x =>
    match x with
    | .inl (i, j, A) => 𝓟 {n | i = j ∨ (A : ℝ) ≤ |centre μ i n - centre μ j n|}
    | .inr (.inl (j, K)) => comap (fun n => μ n (ball (centre μ j n) K)) (𝓝 (prof μ j K))
    | .inr (.inr (J, K, R)) => comap (outerMass μ J K R) (𝓝 (ulim (outerMass μ J K R)))
  have hF : ∀ x, (F x).IsCountablyGenerated := by
    rintro (⟨i, j, A⟩ | ⟨j, K⟩ | ⟨J, K, R⟩) <;> dsimp only [F] <;> infer_instance
  have hUF : ∀ x, 𝒰 ≤ F x := by
    rintro (⟨i, j, A⟩ | ⟨j, K⟩ | ⟨J, K, R⟩) <;> dsimp only [F]
    · rw [le_principal_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · filter_upwards [tendsto_atTop.1 (tendsto_abs_centre_sub hμ hM h) A] with n hn
        exact Or.inr (by rwa [abs_sub_comm])
      · exact Eventually.of_forall fun n => Or.inl rfl
      · filter_upwards [tendsto_atTop.1 (tendsto_abs_centre_sub hμ hM h) A] with n hn
        exact Or.inr hn
    · exact (tendsto_measure_ball_centre hμ hM j K).le_comap
    · exact (tendsto_ulim _).le_comap
  obtain ⟨φ, hφ, hφF⟩ := exists_strictMono_tendsto_of_ultrafilter (hyperfilter ℕ)
    Nat.hyperfilter_le_atTop F hF hUF
  refine ⟨φ, hφ, fun i j hij A => ?_, fun j K => ?_, fun J K R => ?_⟩
  · have h := hφF (.inl (i, j, A))
    dsimp only [F] at h
    filter_upwards [tendsto_principal.1 h] with k hk
    exact hk.resolve_left hij
  · have h := hφF (.inr (.inl (j, K)))
    dsimp only [F] at h
    exact tendsto_comap_iff.1 h
  · have h : Tendsto φ atTop (comap (outerMass μ J K R) (𝓝 (ulim (outerMass μ J K R)))) :=
      hφF (.inr (.inr (J, K, R)))
    have h2 := tendsto_comap_iff.1 h
    exact h2

end ConcentrationCompactness

end GMTFoundations
