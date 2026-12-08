/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.PoincareBall
public import GMTFoundations.BV.LebesgueDecomposition
public import GMTFoundations.FreeDiscontinuity.ApproxGrad
public import GMTFoundations.Perimeter.ReducedBoundary
import GMTFoundations.BV.MeasureCompare

/-!
# Calderón–Zygmund for BV: approximate differentiability a.e.

For `u` locally integrable with locally finite variation on an open `U ⊆ ℝⁿ`, `u` is
approximately differentiable (density form, `HasApproxGrad`) at a.e. `x ∈ U`, with approximate
gradient `bvGrad U u x`, the density of the absolutely continuous part of `Du`
(Ambrosio–Fusco–Pallara, Thm 3.83). Hence `apGrad u = bvGrad U u` a.e. on `U`.

## Main results

* `ae_hasApproxGrad_bvGrad`: `∀ᵐ x, x ∈ U → HasApproxGrad u x (bvGrad U u x)`.
* `apGrad_ae_eq_bvGrad`: `apGrad u =ᵐ[volume.restrict U] bvGrad U u`.
* `hasApproxGrad_bvGrad_of_tendsto`: the same at every point `x ∈ U` where
  `|Dˢu|(B_r(x)) / |B_r(x)| → 0` and `⨍_{B_r(x)} |bvGrad U u - bvGrad U u x| → 0`.
* `ae_tendsto_bvSingular_ball_div`, `ae_tendsto_lintegral_bvGrad_sub_div`: a.e. point of `U`
  is such a point (Besicovitch differentiation with open balls).
* `totalVariationOn_sub_inner_le`: for `V ⊆ U` and `a, x ∈ ℝⁿ`,
  `TV(u - ⟪a, · - x⟫; V) ≤ |Dˢu|(V) + ∫_V |bvGrad U u - a|`.
* `exists_lintegral_enorm_sub_le_of_setAverage`: if the mean oscillation
  `⨍_{B_r(x)} |w - w_{x,r}|` is `o(r)`, then `⨍_{B_r(x)} |w - c| = o(r)` for some `c`.
* `hasApproxGrad_of_lintegral_le`: `L¹` approximate differentiability,
  `⨍_{B_r(x)} |u - c - ⟪g, · - x⟫| = o(r)`, implies `HasApproxGrad u x g`.

## Proof

(1) A.e. point `x ∈ U` is a good point: `|Dˢu|(B_r(x)) = o(rⁿ)` and `x` is a Lebesgue point of
`bvGrad U u`. (2) At a good point `x`, with `w = u - ⟪bvGrad U u x, · - x⟫`, the distributional
identity of `BV/LebesgueDecomposition.lean` gives
`TV(w; B_r(x)) ≤ |Dˢu|(B_r(x)) + ∫_{B_r(x)} |bvGrad U u - bvGrad U u x| = o(rⁿ)`. (3) The
Poincaré inequality on balls (`BV/PoincareBall.lean`) makes the mean oscillation of `w` on
`B_r(x)` `o(r)`. Comparing the averages on `B_s` and `B_t` for `s ≤ t ≤ 2s` and chaining
dyadically, the averages `w_{x,r}` converge to some `c` with `|w_{x,r} - c| = o(r)`, so
`⨍_{B_r(x)} |w - c| = o(r)`. (4) Finally Chebyshev's inequality on `B_r \ B_{τr}` gives
density `0` for `{ε‖y - x‖ < |w y - c|}` (a single cut instead of AFP's dyadic annuli).

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.83.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, §6.1 (`Lᵖ` differentiability).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

public section

namespace GMTFoundations

variable {n : ℕ}

/-! ### Real analysis: chaining dyadic comparisons -/

/-- **Dyadic chaining.** If `|a s - a t| ≤ θ t` for `s ≤ t ≤ 2s` small (for every `θ > 0`),
then `a t → c` as `t → 0+` for some `c`, with `|a t - c| = o(t)`. -/
theorem exists_abs_sub_le_of_abs_sub_le_of_le_two_mul {a : ℝ → ℝ}
    (h : ∀ θ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s, 0 < s → s ≤ t → t ≤ 2 * s →
      |a s - a t| ≤ θ * t) :
    ∃ c, ∀ θ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), |a t - c| ≤ θ * t := by
  have hchain : ∀ θ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s, 0 < s → s ≤ t →
      |a s - a t| ≤ 2 * θ * t := by
    intro θ hθ
    obtain ⟨ρ, hρ, hρs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h θ hθ)
    have key : ∀ k : ℕ, ∀ t ∈ Ioo 0 ρ, ∀ s, 0 < s → s ≤ t → t ≤ 2 ^ k * s →
        |a s - a t| ≤ θ * (2 * t - s) := by
      intro k
      induction k with
      | zero =>
        intro t ht s hs hst hts
        rw [pow_zero, one_mul] at hts
        rw [le_antisymm hst hts, sub_self, abs_zero]
        exact mul_nonneg hθ.le (by linarith [ht.1])
      | succ k ih =>
        intro t ht s hs hst hts
        by_cases h2 : t ≤ 2 * s
        · calc |a s - a t| ≤ θ * t := hρs ht s hs hst h2
            _ ≤ θ * (2 * t - s) := mul_le_mul_of_nonneg_left (by linarith) hθ.le
        · push Not at h2
          have hm : t / 2 ∈ Ioo 0 ρ := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
          have hts' : t / 2 ≤ 2 ^ k * s := by
            rw [pow_succ] at hts
            linarith
          have h1 := ih (t / 2) hm s hs (by linarith) hts'
          have h3 := hρs ht (t / 2) hm.1 (by linarith [ht.1]) (by linarith)
          calc |a s - a t| = |(a s - a (t / 2)) + (a (t / 2) - a t)| := by ring_nf
            _ ≤ |a s - a (t / 2)| + |a (t / 2) - a t| := abs_add_le _ _
            _ ≤ θ * (2 * (t / 2) - s) + θ * (t / 2 * 2) := by
                rw [div_mul_cancel₀ t two_ne_zero]
                exact add_le_add h1 h3
            _ = θ * (2 * t - s) := by ring
    filter_upwards [Ioo_mem_nhdsGT hρ] with t ht s hs hst
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / s) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ hs] at hk
    calc |a s - a t| ≤ θ * (2 * t - s) := key k t ht s hs hst hk.le
      _ ≤ 2 * θ * t := by nlinarith
  set s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hs_def
  have hs0 : ∀ k, 0 < s k := fun k ↦ Nat.one_div_pos_of_nat
  have hsanti : Antitone s := fun i j hij ↦ Nat.one_div_le_one_div hij
  have hslim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcau : CauchySeq (a ∘ s) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨ρ, hρ, hρs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hchain (ε / 4) (by positivity))
    obtain ⟨N, hN⟩ := (hslim.eventually (gt_mem_nhds (lt_min hρ one_pos))).exists
    refine ⟨N, fun k hk ↦ ?_⟩
    have := hρs ⟨hs0 N, hN.trans_le (min_le_left _ _)⟩ (s k) (hs0 k) (hsanti hk)
    have hN1 : s N < 1 := hN.trans_le (min_le_right _ _)
    rw [Real.dist_eq]
    simp only [Function.comp_apply]
    nlinarith [hs0 N]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨c, fun θ hθ ↦ ?_⟩
  filter_upwards [hchain (θ / 2) (half_pos hθ), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have hlim : Tendsto (fun k ↦ |a (s k) - a t|) atTop (𝓝 |c - a t|) :=
    (hc.sub_const (a t)).abs
  have hle : ∀ᶠ k in atTop, |a (s k) - a t| ≤ θ * t := by
    filter_upwards [hslim.eventually (gt_mem_nhds ht0)] with k hk
    have := ht (s k) (hs0 k) hk.le
    linarith
  rw [abs_sub_comm]
  exact le_of_tendsto hlim hle

/-! ### Balls -/

/-- `|B_t(x)| ≤ 2ⁿ |B_s(x)|` for `t ≤ 2s`. -/
theorem volume_ball_le_two_pow_mul {x : Rn n} {s t : ℝ} (hts : t ≤ 2 * s) :
    volume (ball x t) ≤ 2 ^ n * volume (ball x s) := by
  calc volume (ball x t) ≤ volume (ball x (2 * s)) := measure_mono (ball_subset_ball hts)
    _ = 2 ^ n * volume (ball x s) := by
        rw [Measure.addHaar_ball_mul_of_pos volume x two_pos, finrank_euclideanSpace_fin,
          Measure.addHaar_ball_center volume x s, ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat]

/-- `|B_{τr}(x)| = τⁿ |B_r(x)|` for `τ > 0`. -/
theorem volume_ball_mul {x : Rn n} {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    volume (ball x (τ * r)) = ENNReal.ofReal (τ ^ n) * volume (ball x r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume x hτ, finrank_euclideanSpace_fin,
    Measure.addHaar_ball_center volume x r]

/-! ### `L¹` approximate differentiability -/

/-- **Averages with `o(r)` mean oscillation converge at rate `o(r)`** (step (3) of the proof). If
`w` is integrable on `B_{r₀}(x)` and `∫_{B_r(x)} |w - w_{x,r}| ≤ θ r |B_r(x)|` for small `r`
(for every `θ > 0`), then for some `c`, `∫_{B_r(x)} |w - c| ≤ θ r |B_r(x)|` for small `r`. -/
theorem exists_lintegral_enorm_sub_le_of_setAverage {w : Rn n → ℝ} {x : Rn n} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hw : IntegrableOn w (ball x r₀))
    (h : ∀ θ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫⁻ y in ball x r, ‖w y - ⨍ z in ball x r, w z‖ₑ ≤
      ENNReal.ofReal (θ * r) * volume (ball x r)) :
    ∃ c, ∀ θ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫⁻ y in ball x r, ‖w y - c‖ₑ ≤ ENNReal.ofReal (θ * r) * volume (ball x r) := by
  set a : ℝ → ℝ := fun r ↦ ⨍ z in ball x r, w z with ha
  have hstep : ∀ θ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s, 0 < s → s ≤ t → t ≤ 2 * s →
      |a s - a t| ≤ θ * t := by
    intro θ hθ
    filter_upwards [h (θ / 2 ^ n) (by positivity), Ioo_mem_nhdsGT hr₀] with t ht ht0 s hs hst hts
    have hBs0 : volume (ball x s) ≠ 0 := (measure_ball_pos volume x hs).ne'
    have hBst : volume (ball x s) ≠ ⊤ := measure_ball_lt_top.ne
    have hint : IntegrableOn w (ball x s) := hw.mono_set (ball_subset_ball (hst.trans ht0.2.le))
    have h1 : volume (ball x s) * ‖a s - a t‖ₑ ≤
        volume (ball x s) * ENNReal.ofReal (θ * t) := by
      have hav := measure_mul_enorm_setAverage_sub_le hBst hint (integrableOn_const (C := a t) hBst)
      rw [setAverage_const hBs0 hBst] at hav
      calc volume (ball x s) * ‖a s - a t‖ₑ ≤ ∫⁻ y in ball x s, ‖w y - a t‖ₑ := hav
        _ ≤ ∫⁻ y in ball x t, ‖w y - a t‖ₑ := lintegral_mono_set (ball_subset_ball hst)
        _ ≤ ENNReal.ofReal (θ / 2 ^ n * t) * volume (ball x t) := ht
        _ ≤ ENNReal.ofReal (θ / 2 ^ n * t) * (2 ^ n * volume (ball x s)) := by
            gcongr
            exact volume_ball_le_two_pow_mul hts
        _ = volume (ball x s) * ENNReal.ofReal (θ * t) := by
            rw [← mul_assoc, mul_comm _ (volume (ball x s))]
            congr 1
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two,
              ← ENNReal.ofReal_mul (by have := ht0.1; positivity)]
            congr 1
            field_simp
    have h2 := (ENNReal.mul_le_mul_iff_right hBs0 hBst).1 h1
    rw [Real.eNorm_eq_ofReal_abs] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by have := ht0.1; positivity)).1 h2
  obtain ⟨c, hc⟩ := exists_abs_sub_le_of_abs_sub_le_of_le_two_mul hstep
  refine ⟨c, fun θ hθ ↦ ?_⟩
  filter_upwards [h (θ / 2) (half_pos hθ), hc (θ / 2) (half_pos hθ), self_mem_nhdsWithin]
    with r hr hrc (hr0 : 0 < r)
  calc ∫⁻ y in ball x r, ‖w y - c‖ₑ ≤ ∫⁻ y in ball x r, (‖w y - a r‖ₑ + ‖a r - c‖ₑ) :=
        lintegral_mono fun y ↦ by
          rw [← sub_add_sub_cancel (w y) (a r) c]
          exact eNorm_add_le _ _
    _ = (∫⁻ y in ball x r, ‖w y - a r‖ₑ) + ‖a r - c‖ₑ * volume (ball x r) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal (θ / 2 * r) * volume (ball x r) +
          ENNReal.ofReal (θ / 2 * r) * volume (ball x r) := by
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hrc
    _ = ENNReal.ofReal (θ * r) * volume (ball x r) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-! ### Density form -/

/-- A criterion for density `0`: `|E ∩ B_r(x)| ≤ η |B_r(x)|` for small `r`, for every `η > 0`. -/
theorem hasDensity_zero_of_forall_eventually_le {E : Set (Rn n)} {x : Rn n}
    (h : ∀ η > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (E ∩ ball x r) ≤ ENNReal.ofReal η * volume (ball x r)) :
    HasDensity E x 0 := by
  have := (hasDensity_iff_tendsto_div (E := E) (x := x) ENNReal.zero_ne_top).2 ?_
  · simpa using this
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact Eventually.of_forall fun _ ↦ le_top
  filter_upwards [h η.toReal (ENNReal.toReal_pos hη.ne' hηt), self_mem_nhdsWithin]
    with r hr (hr0 : 0 < r)
  rw [ENNReal.div_le_iff (measure_ball_pos volume x hr0).ne' measure_ball_lt_top.ne]
  rwa [ENNReal.ofReal_toReal hηt] at hr

/-- In dimension `0`, the `L¹` hypothesis forces `u x = c`. -/
private theorem hasApproxGrad_of_lintegral_le_of_dim_zero (hn : n = 0) {u : Rn n → ℝ} {x : Rn n}
    {c : ℝ} {g : Rn n}
    (h : ∀ θ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫⁻ y in ball x r, ‖u y - c - ⟪g, y - x⟫‖ₑ ≤
      ENNReal.ofReal (θ * r) * volume (ball x r)) :
    HasApproxGrad u x g := by
  subst hn
  have hsub : ∀ y : Rn 0, y = x := fun y ↦ Subsingleton.elim y x
  have hball : ∀ r, 0 < r → ball x r = univ := fun r hr ↦
    eq_univ_of_forall fun y ↦ by rw [hsub y]; exact mem_ball_self hr
  -- `|u x - c| ≤ r` for all small `r`
  have hv : ‖u x - c - ⟪g, x - x⟫‖ₑ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) zero_le
    obtain ⟨r, hr, hr0⟩ := (Filter.Eventually.and (h 1 one_pos)
      (Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη))).exists
    have hr0' : 0 < r := hr0.1
    have hV0 : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr0').ne'
    have hVt : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hconst : ∫⁻ y in ball x r, ‖u y - c - ⟪g, y - x⟫‖ₑ =
        ‖u x - c - ⟪g, x - x⟫‖ₑ * volume (ball x r) := by
      rw [← setLIntegral_const]
      exact setLIntegral_congr_fun measurableSet_ball fun y _ ↦ by rw [hsub y]
    rw [hconst, one_mul] at hr
    have := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hr
    rw [zero_add]
    exact this.trans (ENNReal.ofReal_le_ofReal hr0.2.le |>.trans (by simp))
  refine ⟨c, fun ε hε ↦ hasDensity_zero_of_measure_eq_zero ?_⟩
  rw [eNorm_eq_zero] at hv
  have hempty : {y : Rn 0 | ε * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|} = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ by
      rw [hsub y] at hy
      have hy' : ε * ‖x - x‖ < |u x - c - ⟪g, x - x⟫| := hy
      rw [hv, abs_zero, sub_self, norm_zero, mul_zero] at hy'
      exact lt_irrefl 0 hy'
  rw [hempty, measure_empty]

/-- **`L¹` approximate differentiability implies approximate differentiability** (step (4) of
the proof). If `u` is a.e.-measurable on a ball around `x` and for every `θ > 0`
`∫_{B_r(x)} |u y - c - ⟪g, y - x⟫| dy ≤ θ r |B_r(x)|` for small `r`, then `HasApproxGrad u x g`
(with the same `c`). -/
theorem hasApproxGrad_of_lintegral_le {u : Rn n → ℝ} {x : Rn n} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hu : AEMeasurable u (volume.restrict (ball x r₀))) {c : ℝ} {g : Rn n}
    (h : ∀ θ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫⁻ y in ball x r, ‖u y - c - ⟪g, y - x⟫‖ₑ ≤
      ENNReal.ofReal (θ * r) * volume (ball x r)) :
    HasApproxGrad u x g := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact hasApproxGrad_of_lintegral_le_of_dim_zero hn h
  refine ⟨c, fun ε hε ↦ hasDensity_zero_of_forall_eventually_le fun η hη ↦ ?_⟩
  set v : Rn n → ℝ := fun y ↦ u y - c - ⟪g, y - x⟫ with hv
  set τ : ℝ := min (η / 2) (1 / 2) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hτn : τ ^ n ≤ η / 2 :=
    (pow_le_of_le_one hτ0.le hτ1 hn.ne').trans (min_le_left _ _)
  filter_upwards [h (ε * τ * (η / 2)) (by positivity), self_mem_nhdsWithin,
    Ioo_mem_nhdsGT hr₀] with r hr (hr0 : 0 < r) hrr₀
  set A := {y | ε * ‖y - x‖ < |v y|}
  have hδ : 0 < ε * τ * r := by positivity
  -- split `A ∩ B_r` at radius `τ r`
  have hsplit : A ∩ ball x r ⊆
      ball x (τ * r) ∪ {y | ENNReal.ofReal (ε * τ * r) ≤ ‖v y‖ₑ} ∩ ball x r := by
    rintro y ⟨hyA, hyB⟩
    by_cases hy : y ∈ ball x (τ * r)
    · exact Or.inl hy
    refine Or.inr ⟨?_, hyB⟩
    rw [mem_ball, dist_eq_norm, not_lt] at hy
    rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((le_of_lt ?_))
    calc ε * τ * r = ε * (τ * r) := by ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_left hy hε.le
      _ < |v y| := hyA
  have hvm : AEMeasurable (fun y ↦ ‖v y‖ₑ) (volume.restrict (ball x r)) :=
    ((hu.mono_measure (Measure.restrict_mono (ball_subset_ball hrr₀.2.le) le_rfl)).sub
      aemeasurable_const |>.sub (by fun_prop)).eNorm
  have hcheb : volume ({y | ENNReal.ofReal (ε * τ * r) ≤ ‖v y‖ₑ} ∩ ball x r) ≤
      ENNReal.ofReal (η / 2) * volume (ball x r) := by
    have := meas_ge_le_lintegral_div hvm (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply' measurableSet_ball] at this
    refine this.trans ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top]
    refine hr.trans (le_of_eq ?_)
    rw [show ε * τ * (η / 2) * r = η / 2 * (ε * τ * r) by ring,
      ENNReal.ofReal_mul (by positivity)]
    ring
  calc volume (A ∩ ball x r)
      ≤ volume (ball x (τ * r)) +
          volume ({y | ENNReal.ofReal (ε * τ * r) ≤ ‖v y‖ₑ} ∩ ball x r) :=
        (measure_mono hsplit).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) * volume (ball x r) +
          ENNReal.ofReal (η / 2) * volume (ball x r) := by
        gcongr
        rw [volume_ball_mul hτ0]
        gcongr
    _ = ENNReal.ofReal η * volume (ball x r) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### The linearized remainder -/

section Remainder

variable {U : Set (Rn n)} {u : Rn n → ℝ}

/-- **Variation of the linearized remainder** (step (2) of the proof). For `u` locally integrable
with locally finite variation on the open `U`, `V ⊆ U` and `a, x ∈ ℝⁿ`,
`TV(u - ⟪a, · - x⟫; V) ≤ |Dˢu|(V) + ∫_V |bvGrad U u - a|`. -/
theorem totalVariationOn_sub_inner_le (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) {V : Set (Rn n)} (hVU : V ⊆ U) (a x : Rn n) :
    totalVariationOn V (fun y ↦ u y - ⟪a, y - x⟫) ≤
      bvSingular U u V + ∫⁻ y in V, ‖bvGrad U u y - a‖ₑ := by
  refine iSup₂_le fun φ hφ ↦ ?_
  obtain ⟨hφ1, hφc, hφV, hφn⟩ := hφ
  have hφn' : ∀ y, ‖φ y‖ ≤ 1 := hφn
  have hφU := hφV.trans hVU
  have hφ0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  set ℓ : Rn n → ℝ := fun y ↦ ⟪a, y - x⟫ with hℓ
  have hℓd : ∀ y, HasFDerivAt ℓ (innerSL ℝ a) y := fun y ↦ by
    have := (innerSL ℝ a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    rwa [ContinuousLinearMap.comp_id] at this
  have hℓc : ContDiff ℝ 1 ℓ :=
    ((innerSL ℝ a).contDiff.comp (contDiff_id.sub contDiff_const))
  have hℓloc : LocallyIntegrableOn ℓ U := hℓc.continuous.locallyIntegrable.locallyIntegrableOn U
  -- integration by parts for the affine part
  have hIBP : ∫ y in U, ℓ y * divergence φ y = -∫ y in U, ⟪φ y, a⟫ := by
    rw [integral_mul_divergence_eq_neg_integral_fderiv hU
      (hℓc.locallyLipschitz.locallyLipschitzOn) hφ1 hφc hφU]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [(hℓd y).fderiv, innerSL_apply_apply, real_inner_comm]
  have hgi : Integrable fun y ↦ ⟪φ y, bvGrad U u y⟫ :=
    integrableOn_inner_of_locallyIntegrableOn (locallyIntegrableOn_bvGrad hU) hφ1.continuous
      hφc hφU
  have hai : Integrable fun y ↦ ⟪φ y, a⟫ :=
    (hφ1.continuous.inner continuous_const).integrable_of_hasCompactSupport
      (hφc.mono fun y hy h0 ↦ hy (by simp [h0]))
  -- the pairing
  set S := ∫ y, ⟪φ y, bvNormal U u y⟫ ∂bvSingular U u
  set T := ∫ y, ⟪φ y, bvGrad U u y - a⟫
  have hφUc : ∀ y, y ∉ U → φ y = 0 := fun y hy ↦ hφ0 y fun h ↦ hy (hφU h)
  have e : ∫ y in V, (u y - ℓ y) * divergence φ y = S - T := by
    rw [setIntegral_mul_divergence_eq_integral (fun y ↦ u y - ℓ y) hφV,
      ← setIntegral_mul_divergence_eq_integral (fun y ↦ u y - ℓ y) hφU]
    simp only [sub_mul]
    rw [integral_sub (integrable_mul_divergence hu hφ1 hφc hφU).integrableOn
      (integrable_mul_divergence hℓloc hφ1 hφc hφU).integrableOn,
      integral_mul_divergence_eq_bvGrad_add_singular hU hu hv hφ1 hφc hφU, hIBP,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hφUc y hy],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hφUc y hy]]
    simp only [T, inner_sub_right]
    rw [integral_sub hgi hai]
    ring
  -- the singular term
  have hS : ENNReal.ofReal |S| ≤ bvSingular U u V := by
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hν : ∀ᵐ y ∂bvSingular U u, ‖bvNormal U u y‖ = 1 :=
      (Measure.absolutelyContinuous_of_le bvSingular_le).ae_le ae_norm_bvNormal_eq_one
    calc ∫⁻ y, ‖⟪φ y, bvNormal U u y⟫‖ₑ ∂bvSingular U u
        ≤ ∫⁻ y, (tsupport φ).indicator 1 y ∂bvSingular U u := by
          refine lintegral_mono_ae (hν.mono fun y hy ↦ ?_)
          by_cases hyφ : y ∈ tsupport φ
          · rw [indicator_of_mem hyφ, Pi.one_apply, ← ofReal_norm, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
            rw [hy, mul_one]
            exact hφn' y
          · simp [hφ0 y hyφ]
      _ = bvSingular U u (tsupport φ) := lintegral_indicator_one (isClosed_tsupport φ).measurableSet
      _ ≤ bvSingular U u V := measure_mono hφV
  -- the absolutely continuous term
  have hT : ENNReal.ofReal |T| ≤ ∫⁻ y in V, ‖bvGrad U u y - a‖ₑ := by
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hφV0 : ∀ y, y ∉ V → φ y = 0 := fun y hy ↦ hφ0 y fun h ↦ hy (hφV h)
    calc ∫⁻ y, ‖⟪φ y, bvGrad U u y - a⟫‖ₑ
        = ∫⁻ y, V.indicator (fun y ↦ ‖⟪φ y, bvGrad U u y - a⟫‖ₑ) y := by
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ V
          · rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy, hφV0 y hy, inner_zero_left, eNorm_zero]
      _ ≤ ∫⁻ y, V.indicator (fun y ↦ ‖bvGrad U u y - a‖ₑ) y := by
          refine lintegral_mono fun y ↦ indicator_le_indicator ?_
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (hφn' y)))
      _ ≤ ∫⁻ y in V, ‖bvGrad U u y - a‖ₑ := by
          exact lintegral_indicator_le _ V
  rw [e, add_comm (bvSingular U u V)]
  calc ENNReal.ofReal (S - T) ≤ ENNReal.ofReal (|T| + |S|) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self S, neg_abs_le T])
    _ ≤ ENNReal.ofReal |T| + ENNReal.ofReal |S| := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add hT hS

end Remainder

/-! ### Good points -/

section GoodPoints

variable {U : Set (Rn n)} {u : Rn n → ℝ}

/-- **The singular part is negligible on small balls** (step (1) of the proof): for a.e. `x ∈ U`,
`|Dˢu|(B_r(x)) / |B_r(x)| → 0` as `r → 0+`. -/
theorem ae_tendsto_bvSingular_ball_div (hU : IsOpen U) :
    ∀ᵐ x, x ∈ U →
      Tendsto (fun r ↦ bvSingular U u (ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨W, hWo, hWc, hWU, -, hWun⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  have hm : ∀ m, ∀ᵐ x, Tendsto (fun r ↦ (bvSingular U u).restrict (W m) (ball x r) /
      volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
    intro m
    have : IsFiniteMeasure ((bvSingular U u).restrict (W m)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact (bvSingular_le (W m)).trans_lt ((measure_mono subset_closure).trans_lt
        (bvMeasure_lt_top_of_isCompact (hWc m) (hWU m)))
    have h0 : ((bvSingular U u).restrict (W m)).rnDeriv volume =ᵐ[volume] 0 :=
      (Measure.rnDeriv_eq_zero _ _).2 (bvSingular_mutuallySingular.restrict _)
    filter_upwards [ae_tendsto_measure_ball_div ((bvSingular U u).restrict (W m)) volume, h0]
      with x hx hx0
    rwa [hx0, Pi.zero_apply] at hx
  filter_upwards [ae_all_iff.2 hm] with x hx hxU
  rw [← hWun] at hxU
  obtain ⟨m, hxm⟩ := mem_iUnion.1 hxU
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 (hWo m) x hxm
  refine (hx m).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  rw [Measure.restrict_apply measurableSet_ball,
    inter_eq_left.2 ((ball_subset_ball hr.2.le).trans hρW)]

/-- **Lebesgue points of `bvGrad`** (step (1) of the proof): for a.e. `x ∈ U`,
`∫_{B_r(x)} |bvGrad U u - bvGrad U u x| / |B_r(x)| → 0` as `r → 0+`. -/
theorem ae_tendsto_lintegral_bvGrad_sub_div (hU : IsOpen U) :
    ∀ᵐ x, x ∈ U → Tendsto (fun r ↦ (∫⁻ y in ball x r, ‖bvGrad U u y - bvGrad U u x‖ₑ) /
      volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨W, hWo, hWc, hWU, -, hWun⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  have hm : ∀ m, ∀ᵐ x, Tendsto (fun r ↦ (∫⁻ y in ball x r,
      ‖(W m).indicator (bvGrad U u) y - (W m).indicator (bvGrad U u) x‖ₑ) / volume (ball x r))
      (𝓝[>] 0) (𝓝 0) := by
    intro m
    set f := (W m).indicator (bvGrad U u)
    have hf : Integrable f := (integrable_indicator_iff (hWo m).measurableSet).2
      (((locallyIntegrableOn_bvGrad hU).integrableOn_compact_subset (hWU m) (hWc m)).mono_set
        subset_closure)
    filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (Rn n))
      ).ae_tendsto_lintegral_eNorm_sub_div hf.locallyIntegrable] with x hx
    have hc := hx.comp (Besicovitch.tendsto_filterAt volume x)
    have hb := tendsto_measure_ball_div_of_closedBall
      (ρ := volume.withDensity fun y ↦ ‖f y - f x‖ₑ) (μ := volume) x (L := 0)
      (hc.congr fun r ↦ by
        simp only [Function.comp_apply]
        rw [withDensity_apply _ measurableSet_closedBall])
    exact hb.congr fun r ↦ by rw [withDensity_apply _ measurableSet_ball]
  filter_upwards [ae_all_iff.2 hm] with x hx hxU
  rw [← hWun] at hxU
  obtain ⟨m, hxm⟩ := mem_iUnion.1 hxU
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 (hWo m) x hxm
  refine (hx m).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  rw [indicator_of_mem ((ball_subset_ball hr.2.le).trans hρW hy), indicator_of_mem hxm]

end GoodPoints

/-! ### The Calderón–Zygmund theorem -/

section Main

variable {U : Set (Rn n)} {u : Rn n → ℝ}

/-- **Approximate differentiability at a good point.** If `x ∈ U`,
`|Dˢu|(B_r(x)) / |B_r(x)| → 0` and `⨍_{B_r(x)} |bvGrad U u - bvGrad U u x| → 0`, then
`HasApproxGrad u x (bvGrad U u x)`. -/
theorem hasApproxGrad_bvGrad_of_tendsto (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) {x : Rn n} (hx : x ∈ U)
    (hs : Tendsto (fun r ↦ bvSingular U u (ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto (fun r ↦ (∫⁻ y in ball x r, ‖bvGrad U u y - bvGrad U u x‖ₑ) /
      volume (ball x r)) (𝓝[>] 0) (𝓝 0)) :
    HasApproxGrad u x (bvGrad U u x) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  set r₀ := ε / 2
  have hr₀ : 0 < r₀ := half_pos hε
  have hcl : closedBall x r₀ ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hBU : ball x r₀ ⊆ U := ball_subset_closedBall.trans hcl
  set a := bvGrad U u x
  set w : Rn n → ℝ := fun y ↦ u y - ⟪a, y - x⟫ with hw
  have hwloc : LocallyIntegrableOn w U :=
    hu.sub ((continuous_const.inner (continuous_id.sub continuous_const)).locallyIntegrable
      |>.locallyIntegrableOn U)
  have hwi : IntegrableOn w (ball x r₀) :=
    (hwloc.integrableOn_compact_subset hcl (isCompact_closedBall x r₀)).mono_set
      ball_subset_closedBall
  -- item 3: `TV(w; B_r(x)) = o(rⁿ)`
  have hTV : ∀ θ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      totalVariationOn (ball x r) w ≤ ENNReal.ofReal θ * volume (ball x r) := by
    intro θ hθ
    have hsum := hs.add hg
    rw [add_zero] at hsum
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum) _ (ENNReal.ofReal_pos.2 hθ),
      Ioo_mem_nhdsGT hr₀] with r hr hrr
    rw [ENNReal.div_add_div_same, ENNReal.div_le_iff (measure_ball_pos volume x hrr.1).ne'
      measure_ball_lt_top.ne] at hr
    exact (totalVariationOn_sub_inner_le hU hu hv ((ball_subset_ball hrr.2.le).trans hBU) a
      x).trans hr
  -- item 1: the mean oscillation of `w` is `o(r)`
  have hosc : ∀ θ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫⁻ y in ball x r, ‖w y - ⨍ z in ball x r, w z‖ₑ ≤
      ENNReal.ofReal (θ * r) * volume (ball x r) := by
    intro θ hθ
    filter_upwards [hTV (θ / 2 ^ (n + 1)) (by positivity), Ioo_mem_nhdsGT hr₀] with r hr hrr
    have hr0 : 0 < r := hrr.1
    calc ∫⁻ y in ball x r, ‖w y - ⨍ z in ball x r, w z‖ₑ
        ≤ 2 ^ (n + 1) * ENNReal.ofReal r * totalVariationOn (ball x r) w :=
          lintegral_enorm_sub_setAverage_le_mul_totalVariationOn_ball
            (hwloc.mono_set ((ball_subset_ball hrr.2.le).trans hBU))
      _ ≤ 2 ^ (n + 1) * ENNReal.ofReal r *
            (ENNReal.ofReal (θ / 2 ^ (n + 1)) * volume (ball x r)) := by gcongr
      _ = ENNReal.ofReal (θ * r) * volume (ball x r) := by
          rw [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  -- item 4, then item 5
  obtain ⟨c, hc⟩ := exists_lintegral_enorm_sub_le_of_setAverage hr₀ hwi hosc
  refine hasApproxGrad_of_lintegral_le hr₀
    (hu.mono_set hBU).aestronglyMeasurable.aemeasurable (c := c) fun θ hθ ↦ ?_
  filter_upwards [hc θ hθ] with r hr
  refine le_of_eq_of_le (lintegral_congr fun y ↦ ?_) hr
  simp only [w]
  rw [sub_right_comm]

/-- **Calderón–Zygmund for BV** (Ambrosio–Fusco–Pallara, Thm 3.83). For `u` locally integrable
with locally finite variation on the open `U ⊆ ℝⁿ`, `u` is approximately differentiable at a.e.
`x ∈ U`, with approximate gradient `bvGrad U u x`, the density of the absolutely
continuous part of `Du`. -/
theorem ae_hasApproxGrad_bvGrad (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) :
    ∀ᵐ x, x ∈ U → HasApproxGrad u x (bvGrad U u x) := by
  filter_upwards [ae_tendsto_bvSingular_ball_div (u := u) hU,
    ae_tendsto_lintegral_bvGrad_sub_div (u := u) hU] with x hs hg hx
  exact hasApproxGrad_bvGrad_of_tendsto hU hu hv hx (hs hx) (hg hx)

/-- **The approximate gradient of a BV function is the absolutely continuous density of its
derivative** (AFP Ch. 3): `apGrad u = bvGrad U u` a.e. on `U`. -/
theorem apGrad_ae_eq_bvGrad (hU : IsOpen U) (hu : LocallyIntegrableOn u U)
    (hv : HasLocallyFiniteVariation U u) : apGrad u =ᵐ[volume.restrict U] bvGrad U u := by
  filter_upwards [ae_restrict_of_ae (ae_hasApproxGrad_bvGrad hU hu hv),
    ae_restrict_mem hU.measurableSet] with x hx hxU
  exact (hx hxU).apGrad_eq

end Main

end GMTFoundations
