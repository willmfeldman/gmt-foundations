/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Setup
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Hardy–Littlewood maximal theorem on `EuclideanSpace ℝ (Fin N)`

For `g : ℝᴺ → ℝ≥0∞` we define the centred maximal function over balls of positive rational radius,
`maximalFn g x = ⨆ r ∈ ℚ>0, ⨍⁻_{B(x,r)} g`, and prove the Hardy–Littlewood maximal theorem.
This is a reusable library file (Mathlib imports and `Rn N` only), written for
the Hurri-Syrjänen inequality (R. Hurri-Syrjänen,
*An improved Poincaré inequality*, Proc. AMS 120 (1994) 213–222),
where the Bojarski lemma (`Harmonic/Bojarski.lean`) needs the strong type at `p = 2N/(N+1)`.

## Main results

* `measurable_maximalFn`: `maximalFn g` is measurable for a.e.-measurable `g`.
* `laverage_ball_le_maximalFn`: for every real radius `ρ > 0`,
  `⨍⁻_{B(x,ρ)} g ≤ 2ᴺ maximalFn g x`.
* `volume_lt_maximalFn_le`: weak type `(1,1)`, `|{maximalFn g > t}| ≤ 4ᴺ t⁻¹ ∫ g`.
* `lintegral_maximalFn_rpow_le`: strong type `(p,p)` for `p > 1`,
  `∫ (maximalFn g)ᵖ ≤ maximalConst N p ∫ gᵖ` with `maximalConst N p = 2ᵖ 4ᴺ p/(p-1)`.

## Proof

Weak type: Vitali's covering lemma (`Vitali.exists_disjoint_subfamily_covering_enlargement_ball`,
`τ = 4`) applied to the balls of radius `≤ n` with average `> t`; the disjoint subfamily is
countable, and we let `n → ∞` by continuity from below (no compactness is needed).
Strong type: `maximalFn g ≤ maximalFn (g 1_{2g > s}) + s/2`, the weak type for `g 1_{2g > s}`,
and the layer-cake formula `aᵖ = p ∫₀^∞ 1_{t < a} t^{p-1} dt` (proved here for `a : ℝ≥0∞`)
with Tonelli twice.

## References

* E. M. Stein, *Singular integrals and differentiability properties of functions*, §I.1.
* Vitali covering lemma; layer-cake representation.
-/

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-- The centred Hardy–Littlewood maximal function of `g`, over balls of positive rational
radius. By `laverage_ball_le_maximalFn` it controls averages over balls of any real radius. -/
def maximalFn (g : Rn N → ℝ≥0∞) (x : Rn N) : ℝ≥0∞ :=
  ⨆ r : {r : ℚ // 0 < r}, ⨍⁻ y in ball x (r : ℝ), g y

/-- The constant `2ᵖ 4ᴺ p/(p-1)` of the strong type `(p,p)` bound `lintegral_maximalFn_rpow_le`. -/
def maximalConst (N : ℕ) (p : ℝ) : ℝ := 2 ^ p * 4 ^ N * p / (p - 1)

/-! ### Volumes of balls -/

/-- `|B(x,r)| = rᴺ |B(0,1)|`. -/
theorem volume_ball_eq_ofReal_pow_mul (x : Rn N) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ N) * volume (ball (0 : Rn N) 1) := by
  rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin]

/-- `|B(x,ar)| = aᴺ |B(x,r)|`. -/
theorem volume_ball_mul_eq (x : Rn N) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    volume (ball x (a * r)) = (ENNReal.ofReal a) ^ N * volume (ball x r) := by
  rw [volume_ball_eq_ofReal_pow_mul x (mul_pos ha hr), volume_ball_eq_ofReal_pow_mul x hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.ofReal_pow ha.le]

private theorem volume_ball_ne_zero (x : Rn N) {r : ℝ} (hr : 0 < r) : volume (ball x r) ≠ 0 :=
  (measure_ball_pos volume x hr).ne'

private theorem volume_ball_ne_top (x : Rn N) (r : ℝ) : volume (ball x r) ≠ ∞ :=
  measure_ball_lt_top.ne

/-! ### Basic properties -/

/-- Averages over balls of positive rational radius are bounded by the maximal function. -/
theorem laverage_le_maximalFn (g : Rn N → ℝ≥0∞) (x : Rn N) {r : ℚ} (hr : 0 < r) :
    ⨍⁻ y in ball x (r : ℝ), g y ≤ maximalFn g x :=
  le_iSup (fun r : {r : ℚ // 0 < r} ↦ ⨍⁻ y in ball x (r : ℝ), g y) ⟨r, hr⟩

/-- The maximal function only depends on the a.e. class of `g`. -/
theorem maximalFn_congr_ae {g g' : Rn N → ℝ≥0∞} (h : g =ᵐ[volume] g') :
    maximalFn g = maximalFn g' := by
  funext x
  unfold maximalFn
  congr 1
  funext r
  exact laverage_congr (ae_restrict_of_ae h)

/-- Measurability of the maximal function: Tonelli for `(x, y) ↦ 1_{|x-y|<r} g y`. -/
theorem measurable_maximalFn_of_measurable {g : Rn N → ℝ≥0∞} (hg : Measurable g) :
    Measurable (maximalFn g) := by
  refine Measurable.iSup fun r ↦ ?_
  simp_rw [setLAverage_eq, Measure.addHaar_ball_center volume _ ((r : ℚ) : ℝ)]
  refine Measurable.div_const ?_ _
  have hs : MeasurableSet {p : Rn N × Rn N | dist p.2 p.1 < r} :=
    measurableSet_lt (by fun_prop) measurable_const
  have := (Measurable.indicator (hg.comp measurable_snd) hs).lintegral_prod_right'
    (ν := (volume : Measure (Rn N)))
  convert this using 2 with x
  rw [← lintegral_indicator measurableSet_ball]
  rfl

theorem measurable_maximalFn {g : Rn N → ℝ≥0∞} (hg : AEMeasurable g) :
    Measurable (maximalFn g) := by
  rw [maximalFn_congr_ae hg.ae_eq_mk]
  exact measurable_maximalFn_of_measurable hg.measurable_mk

/-- Averages over balls of any real radius are bounded by `2ᴺ` times the maximal function. -/
theorem laverage_ball_le_maximalFn (g : Rn N → ℝ≥0∞) (x : Rn N) {ρ : ℝ} (hρ : 0 < ρ) :
    ⨍⁻ y in ball x ρ, g y ≤ 2 ^ N * maximalFn g x := by
  obtain ⟨q, hρq, hq2⟩ := exists_rat_btwn (by linarith : ρ < 2 * ρ)
  have hq : (0 : ℝ) < q := hρ.trans hρq
  have hV : volume (ball x q) ≤ 2 ^ N * volume (ball x ρ) := by
    calc volume (ball x q) ≤ volume (ball x (2 * ρ)) := measure_mono (ball_subset_ball hq2.le)
      _ = 2 ^ N * volume (ball x ρ) := by
        rw [volume_ball_mul_eq x two_pos hρ, ENNReal.ofReal_ofNat]
  have h2 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ N ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine le_trans ?_ (mul_le_mul_right (laverage_le_maximalFn g x (by exact_mod_cast hq)) _)
  rw [setLAverage_eq, setLAverage_eq, ← ENNReal.mul_div_mul_left _ _ h2 h2', mul_div_assoc]
  gcongr

/-! ### Weak type `(1,1)` -/

/-- Vitali step: the points with a ball of radius `≤ R` and average `> t`. -/
private theorem volume_setOf_exists_le (g : Rn N → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0) (R : ℝ) :
    volume {x | ∃ r : ℚ, 0 < r ∧ (r : ℝ) ≤ R ∧ t < ⨍⁻ y in ball x (r : ℝ), g y} ≤
      4 ^ N / t * ∫⁻ y, g y := by
  set T : Set (Rn N × ℚ) := {a | 0 < a.2 ∧ (a.2 : ℝ) ≤ R ∧ t < ⨍⁻ y in ball a.1 (a.2 : ℝ), g y}
  obtain ⟨u, huT, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball T
    (fun a ↦ a.1) (fun a ↦ (a.2 : ℝ)) R (fun a ha ↦ ha.2.1) 4 (by norm_num)
  have hpos : ∀ a ∈ T, (0 : ℝ) < a.2 := fun a ha ↦ by exact_mod_cast ha.1
  have hu : u.Countable := hud.countable_of_isOpen (fun a _ ↦ isOpen_ball)
    (fun a ha ↦ nonempty_ball.2 (hpos a (huT ha)))
  have hsub : {x | ∃ r : ℚ, 0 < r ∧ (r : ℝ) ≤ R ∧ t < ⨍⁻ y in ball x (r : ℝ), g y} ⊆
      ⋃ a ∈ u, ball a.1 (4 * (a.2 : ℝ)) := by
    rintro x ⟨r, hr0, hrR, hrt⟩
    obtain ⟨b, hbu, hb⟩ := hcov (x, r) ⟨hr0, hrR, hrt⟩
    exact mem_biUnion hbu (hb (mem_ball_self (by exact_mod_cast hr0)))
  have hball : ∀ a ∈ T, volume (ball a.1 (4 * (a.2 : ℝ))) ≤
      4 ^ N / t * ∫⁻ y in ball a.1 (a.2 : ℝ), g y := by
    intro a ha
    have hr := hpos a ha
    have hlt := ha.2.2
    have htop : t ≠ ∞ := by rintro rfl; exact not_top_lt hlt
    rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (Or.inl (volume_ball_ne_zero _ hr))
      (Or.inl (volume_ball_ne_top _ _))] at hlt
    have hV : volume (ball a.1 (a.2 : ℝ)) ≤ (∫⁻ y in ball a.1 (a.2 : ℝ), g y) / t := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl htop), mul_comm]
      exact hlt.le
    rw [volume_ball_mul_eq _ (by norm_num) hr, ENNReal.ofReal_ofNat, div_eq_mul_inv,
      mul_assoc, mul_comm t⁻¹, ← div_eq_mul_inv]
    gcongr
  have : Countable u := hu.to_subtype
  calc volume {x | ∃ r : ℚ, 0 < r ∧ (r : ℝ) ≤ R ∧ t < ⨍⁻ y in ball x (r : ℝ), g y}
      ≤ volume (⋃ a ∈ u, ball a.1 (4 * (a.2 : ℝ))) := measure_mono hsub
    _ ≤ ∑' a : u, volume (ball a.1.1 (4 * (a.1.2 : ℝ))) := measure_biUnion_le volume hu _
    _ ≤ ∑' a : u, 4 ^ N / t * ∫⁻ y in ball a.1.1 (a.1.2 : ℝ), g y :=
        CompleteLattice.summable.tsum_le_tsum (fun a ↦ hball a (huT a.2))
          CompleteLattice.summable
    _ = 4 ^ N / t * ∫⁻ y in ⋃ a : u, ball a.1.1 (a.1.2 : ℝ), g y := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun _ ↦ measurableSet_ball)
          (hud.subtype _ _)]
    _ ≤ 4 ^ N / t * ∫⁻ y, g y := by
        gcongr
        exact Measure.restrict_le_self

/-- **Weak type `(1,1)`** of the maximal function: `|{maximalFn g > t}| ≤ 4ᴺ t⁻¹ ∫ g`. -/
theorem volume_lt_maximalFn_le (g : Rn N → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0) :
    volume {x | t < maximalFn g x} ≤ 4 ^ N / t * ∫⁻ y, g y := by
  set A : ℕ → Set (Rn N) := fun n ↦
    {x | ∃ r : ℚ, 0 < r ∧ (r : ℝ) ≤ n ∧ t < ⨍⁻ y in ball x (r : ℝ), g y}
  have hA : Monotone A := by
    intro m n hmn x ⟨r, hr0, hrn, hrt⟩
    exact ⟨r, hr0, hrn.trans (by exact_mod_cast hmn), hrt⟩
  have hsub : {x | t < maximalFn g x} ⊆ ⋃ n, A n := by
    intro x hx
    have hx' : t < ⨆ r : {r : ℚ // 0 < r}, ⨍⁻ y in ball x (r : ℝ), g y := hx
    obtain ⟨⟨r, hr0⟩, hr⟩ := lt_iSup_iff.1 hx'
    obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
    exact mem_iUnion.2 ⟨n, r, hr0, hn, hr⟩
  refine (measure_mono hsub).trans ?_
  rw [hA.measure_iUnion]
  exact iSup_le fun n ↦ volume_setOf_exists_le g ht n

/-! ### Strong type `(p,p)` -/

/-- Truncation at height `s/2`: `maximalFn g ≤ maximalFn (g 1_{2g > s}) + s/2`. -/
theorem maximalFn_le_maximalFn_indicator_add (g : Rn N → ℝ≥0∞) (s : ℝ≥0∞) (x : Rn N) :
    maximalFn g x ≤ maximalFn ({y | s < 2 * g y}.indicator g) x + s / 2 := by
  refine iSup_le fun r ↦ ?_
  have hr : (0 : ℝ) < ((r : ℚ) : ℝ) := by exact_mod_cast r.2
  have hpt : ∀ y, g y ≤ {y | s < 2 * g y}.indicator g y + s / 2 := by
    intro y
    by_cases h : s < 2 * g y
    · simp [h]
    · rw [indicator_of_notMem h, zero_add,
        ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
      exact not_lt.1 h
  have hV0 := volume_ball_ne_zero x hr
  have hVt := volume_ball_ne_top x ((r : ℚ) : ℝ)
  calc ⨍⁻ y in ball x ((r : ℚ) : ℝ), g y
      ≤ (∫⁻ y in ball x ((r : ℚ) : ℝ), {y | s < 2 * g y}.indicator g y) /
          volume (ball x ((r : ℚ) : ℝ)) + s / 2 := by
        rw [setLAverage_eq, ENNReal.div_le_iff hV0 hVt, add_mul,
          ENNReal.div_mul_cancel hV0 hVt, ← setLIntegral_const]
        exact (setLIntegral_mono' measurableSet_ball fun y _ ↦ hpt y).trans
          (lintegral_add_right _ measurable_const).le
    _ ≤ maximalFn ({y | s < 2 * g y}.indicator g) x + s / 2 := by
        gcongr
        rw [← setLAverage_eq]
        exact laverage_le_maximalFn _ x r.2

/-- The weak-type bound applied to the truncation `g 1_{2g > s}`. -/
theorem volume_lt_maximalFn_le_indicator (g : Rn N → ℝ≥0∞) {s : ℝ≥0∞} (hs : s ≠ 0) :
    volume {x | s < maximalFn g x} ≤
      4 ^ N / (s / 2) * ∫⁻ y, {y | s < 2 * g y}.indicator g y := by
  refine (measure_mono fun x hx ↦ ?_).trans
    (volume_lt_maximalFn_le _ (ENNReal.half_pos hs).ne')
  have h := (show s < maximalFn g x from hx).trans_le (maximalFn_le_maximalFn_indicator_add g s x)
  have h2 : s / 2 + s / 2 < maximalFn ({y | s < 2 * g y}.indicator g) x + s / 2 := by
    rwa [ENNReal.add_halves]
  exact lt_of_add_lt_add_right h2

/-! ### The layer-cake formula for a single value -/

private theorem ofReal_mul_lintegral_indicator_ofReal {q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c) :
    ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal c}.indicator
        (fun t ↦ ENNReal.ofReal (t ^ (q - 1))) t = ENNReal.ofReal c ^ q := by
  have hmeas : MeasurableSet {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal c} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas]
  have hset : {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal c} ∩ Ioi 0 = Ioo 0 c := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff']
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, h1.trans h2⟩, h1⟩
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Ioo 0 c) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc,
    integral_rpow (Or.inl (by linarith)), ← ENNReal.ofReal_mul hq.le,
    ENNReal.ofReal_rpow_of_nonneg hc hq.le, sub_add_cancel, Real.zero_rpow hq.ne']
  congr 1
  rw [sub_zero]
  field_simp

/-- The layer-cake formula for a single value `a : ℝ≥0∞`:
`a ^ q = q ∫₀^∞ 1_{t < a} t ^ (q - 1) dt` for `q > 0`. -/
theorem rpow_eq_ofReal_mul_lintegral_indicator {q : ℝ} (hq : 0 < q) (a : ℝ≥0∞) :
    a ^ q = ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t ↦ ENNReal.ofReal (t ^ (q - 1))) t := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [ENNReal.top_rpow_of_pos hq]
    symm
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have hc : 0 ≤ (r : ℝ) ^ q⁻¹ := by positivity
    calc (r : ℝ≥0∞) = ENNReal.ofReal ((r : ℝ) ^ q⁻¹) ^ q := by
          rw [ENNReal.ofReal_rpow_of_nonneg hc hq.le,
            Real.rpow_inv_rpow (NNReal.coe_nonneg r) hq.ne', ENNReal.ofReal_coe_nnreal]
      _ = _ := (ofReal_mul_lintegral_indicator_ofReal hq hc).symm
      _ ≤ _ := by
          gcongr ENNReal.ofReal q * ?_
          refine lintegral_mono fun t ↦ indicator_le_indicator_of_subset ?_ (fun _ ↦ zero_le) t
          intro t _
          exact ENNReal.ofReal_lt_top
  · rw [← ENNReal.ofReal_toReal ha]
    exact (ofReal_mul_lintegral_indicator_ofReal hq ENNReal.toReal_nonneg).symm

/-! ### Proof of the strong type bound -/

private theorem ofReal_maximalConst {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (maximalConst N p) =
      2 * 2 ^ (p - 1) * 4 ^ N * ENNReal.ofReal p / ENNReal.ofReal (p - 1) := by
  have h2 : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  unfold maximalConst
  rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), h2, ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

/-- Strong type for measurable `g`; see `lintegral_maximalFn_rpow_le`. -/
private theorem lintegral_maximalFn_rpow_le_of_measurable {g : Rn N → ℝ≥0∞} (hg : Measurable g)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, maximalFn g x ^ p ≤ ENNReal.ofReal (maximalConst N p) * ∫⁻ x, g x ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hM : Measurable (maximalFn g) := measurable_maximalFn_of_measurable hg
  -- the layer-cake formula for `maximalFn g`
  have h1 : ∫⁻ x, maximalFn g x ^ p = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p - 1)) * volume {x | ENNReal.ofReal t < maximalFn g x} := by
    simp_rw [rpow_eq_ofReal_mul_lintegral_indicator hp0 (maximalFn g _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun t ↦ ?_
      rw [← lintegral_indicator_const (measurableSet_lt measurable_const hM)]
      refine lintegral_congr fun x ↦ ?_
      by_cases h : ENNReal.ofReal t < maximalFn g x <;> simp [h]
    · change AEMeasurable ({z : Rn N × ℝ | ENNReal.ofReal z.2 < maximalFn g z.1}.indicator
        fun z ↦ ENNReal.ofReal (z.2 ^ (p - 1))) _
      exact (Measurable.indicator (by fun_prop)
        (measurableSet_lt (by fun_prop) (hM.comp measurable_fst))).aemeasurable
  -- the weak-type bound for `g 1_{2g > t}` at every level `t > 0`
  have h2 : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p - 1)) * volume {x | ENNReal.ofReal t < maximalFn g x} ≤
        ∫⁻ y, 2 * 4 ^ N * g y * {t : ℝ | ENNReal.ofReal t < 2 * g y}.indicator
          (fun t ↦ ENNReal.ofReal (t ^ (p - 1 - 1))) t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht').ne'
    have hh : Measurable ({y | ENNReal.ofReal t < 2 * g y}.indicator g) :=
      hg.indicator (measurableSet_lt measurable_const (by fun_prop))
    have key : ENNReal.ofReal (t ^ (p - 1)) * (ENNReal.ofReal t)⁻¹ =
        ENNReal.ofReal (t ^ (p - 1 - 1)) := by
      rw [← ENNReal.ofReal_inv_of_pos ht', ← ENNReal.ofReal_mul (by positivity),
        Real.rpow_sub_one ht'.ne' (p - 1), div_eq_mul_inv]
    have key2 : (4 : ℝ≥0∞) ^ N / (ENNReal.ofReal t / 2) = 2 * 4 ^ N * (ENNReal.ofReal t)⁻¹ := by
      rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
        div_eq_mul_inv]
      ring
    calc ENNReal.ofReal (t ^ (p - 1)) * volume {x | ENNReal.ofReal t < maximalFn g x}
        ≤ ENNReal.ofReal (t ^ (p - 1)) * (4 ^ N / (ENNReal.ofReal t / 2) *
            ∫⁻ y, {y | ENNReal.ofReal t < 2 * g y}.indicator g y) := by
          gcongr
          exact volume_lt_maximalFn_le_indicator g ht0
      _ = _ := by
          rw [← lintegral_const_mul _ hh, ← lintegral_const_mul _ (hh.const_mul _)]
          refine lintegral_congr fun y ↦ ?_
          by_cases h : ENNReal.ofReal t < 2 * g y
          · rw [indicator_of_mem (show y ∈ {y | ENNReal.ofReal t < 2 * g y} from h),
              indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t < 2 * g y} from h), key2, ← key]
            ring
          · simp [h]
  -- the layer-cake formula for `2 g y`, exponent `p - 1`
  have h3 : ∀ y, ∫⁻ t in Ioi (0 : ℝ), 2 * 4 ^ N * g y *
      {t : ℝ | ENNReal.ofReal t < 2 * g y}.indicator (fun t ↦ ENNReal.ofReal (t ^ (p - 1 - 1))) t =
        2 * 4 ^ N * g y * ((2 * g y) ^ (p - 1) / ENNReal.ofReal (p - 1)) := by
    intro y
    rw [lintegral_const_mul _ (Measurable.indicator (by fun_prop)
      (measurableSet_lt (by fun_prop) measurable_const))]
    congr 1
    rw [ENNReal.eq_div_iff (ENNReal.ofReal_pos.2 hp1).ne' ENNReal.ofReal_ne_top]
    exact (rpow_eq_ofReal_mul_lintegral_indicator hp1 (2 * g y)).symm
  have hgp : ∀ y, g y ^ p = g y * g y ^ (p - 1) := by
    intro y
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le, ENNReal.rpow_one]
  calc ∫⁻ x, maximalFn g x ^ p
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, 2 * 4 ^ N * g y *
          {t : ℝ | ENNReal.ofReal t < 2 * g y}.indicator
            (fun t ↦ ENNReal.ofReal (t ^ (p - 1 - 1))) t := by
        rw [h1]
        gcongr ENNReal.ofReal p * ?_
        exact setLIntegral_mono' measurableSet_Ioi h2
    _ = ENNReal.ofReal p * ∫⁻ y, 2 * 4 ^ N * g y *
          ((2 * g y) ^ (p - 1) / ENNReal.ofReal (p - 1)) := by
        rw [lintegral_lintegral_swap]
        · simp_rw [h3]
        · change AEMeasurable ((fun z : ℝ × Rn N ↦ 2 * 4 ^ N * g z.2) *
            {z : ℝ × Rn N | ENNReal.ofReal z.1 < 2 * g z.2}.indicator
              fun z ↦ ENNReal.ofReal (z.1 ^ (p - 1 - 1))) _
          exact ((by fun_prop : Measurable fun z : ℝ × Rn N ↦ 2 * 4 ^ N * g z.2).mul
            (Measurable.indicator (by fun_prop)
              (measurableSet_lt (by fun_prop) (by fun_prop)))).aemeasurable
    _ = ENNReal.ofReal (maximalConst N p) * ∫⁻ x, g x ^ p := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦ ?_
        rw [ofReal_maximalConst hp, ENNReal.mul_rpow_of_nonneg _ _ hp1.le, hgp]
        simp only [div_eq_mul_inv]
        ring

/-- **Strong type `(p,p)`** of the maximal function, `p > 1`:
`∫ (maximalFn g)ᵖ ≤ 2ᵖ 4ᴺ p/(p-1) ∫ gᵖ`. -/
theorem lintegral_maximalFn_rpow_le {g : Rn N → ℝ≥0∞} (hg : AEMeasurable g) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ x, maximalFn g x ^ p ≤ ENNReal.ofReal (maximalConst N p) * ∫⁻ x, g x ^ p := by
  have h : ∫⁻ x, g x ^ p = ∫⁻ x, hg.mk g x ^ p :=
    lintegral_congr_ae (hg.ae_eq_mk.mono fun x hx ↦ by simp only [hx])
  rw [maximalFn_congr_ae hg.ae_eq_mk, h]
  exact lintegral_maximalFn_rpow_le_of_measurable hg.measurable_mk hp

end GMTFoundations
