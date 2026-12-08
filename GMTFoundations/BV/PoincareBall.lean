/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.CoareaGeneral
public import GMTFoundations.Perimeter.Poincare
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The `L¹` Poincaré inequality on balls for functions of bounded variation

For `u` locally integrable on the open ball `B_r(x) ⊆ ℝⁿ`, with `TV(u; B) = totalVariationOn B u`,

`∫_{B_r(x)} |u - u_{x,r}| ≤ 2^{n+1} r TV(u; B_r(x))`, where `u_{x,r} = ⨍_{B_r(x)} u`

(Evans–Gariepy, Thm 5.10 (ii); Ambrosio–Fusco–Pallara, Remark 3.50). The `ℝ≥0∞` form needs no
other hypothesis: both sides may be infinite. If `TV(u; B_r(x)) < ∞` then `u` is integrable on the
ball, and the real form holds. It is used for the Calderón–Zygmund theorem (`BV/ApproxDiff.lean`);
the constant `2^{n+1}` is the one of the `C¹` inequality
`GMTFoundations.lintegral_enorm_sub_setAverage_le`.

## Main results

* `GMTFoundations.lintegral_enorm_sub_setAverage_le_mul_totalVariationOn_ball`: the inequality in
  `ℝ≥0∞`.
* `GMTFoundations.integrableOn_ball_of_totalVariationOn_ne_top`: finite variation on a ball
  makes a locally integrable function integrable there.
* `GMTFoundations.integral_abs_sub_average_le_mul_totalVariationOn_ball`: the real form.
* `GMTFoundations.measure_mul_enorm_setAverage_sub_le`: `|A| |⨍_A f - ⨍_A g| ≤ ∫_A |f - g|`.

## Proof

This is the smooth-approximation route, not an adaptation of TauCeti's
`Analysis/BoundedVariation/Poincare.lean` (which averages a translation estimate over a convex
domain): every ingredient is already in this library.

(a) For `0 < s < s' < r`, mollify `1_{B̄_{s'}} u` with bumps of radius `< s' - s`. The
mollifications `w_k` are `C^∞_c`, so the `C¹` inequality, the identity `∫ |Dw| = TV(w)` for
Lipschitz `w` (`setLIntegral_enorm_fderiv_le_totalVariationOn`) and the fact that mollification
does not increase the variation (`totalVariationOn_mollify_le`) give
`∫_{B_s} |w_k - (w_k)_s| ≤ 2^{n+1} s TV(u; B_r)`. Since `|B_s| |(w_k)_s - u_s| ≤ ∫_{B_s} |w_k - u|`,
`∫_{B_s} |u - u_s| ≤ 2 ∫_{B_s} |u - w_k| + ∫_{B_s} |w_k - (w_k)_s|`, and `w_k → u` in `L¹(B̄_s)`.

(b) Let `s ↑ r`. If `TV(u; B_r) < ∞`, the averages `u_s` for `s ∈ [r/2, r)` are bounded
(`|B_{r/2}| |u_{r/2} - u_s| ≤ ∫_{B_s} |u - u_s|`), hence so are the integrals `∫_{B_s} |u|`, and
`u ∈ L¹(B_r)`. Then `u_s → u_r` and Fatou's lemma give the inequality on `B_r`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, Thm 5.10.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Remark 3.50.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace GMTFoundations

variable {n : ℕ}

/-- **Averages are `L¹`-Lipschitz.** `|A| |⨍_A f - ⨍_A g| ≤ ∫_A |f - g|` for `f, g` integrable on a
set `A` of finite measure. -/
theorem measure_mul_enorm_setAverage_sub_le {A : Set (Rn n)} (hA : volume A ≠ ⊤)
    {f g : Rn n → ℝ} (hf : IntegrableOn f A) (hg : IntegrableOn g A) :
    volume A * ‖(⨍ y in A, f y) - ⨍ y in A, g y‖ₑ ≤ ∫⁻ y in A, ‖f y - g y‖ₑ := by
  rcases eq_or_ne (volume A) 0 with h0 | h0
  · simp [h0]
  set V := volume.real A with hV
  have hVpos : 0 < V := ENNReal.toReal_pos h0 hA
  have hdiff : (⨍ y in A, f y) - ⨍ y in A, g y = V⁻¹ * ∫ y in A, (f y - g y) := by
    rw [setAverage_eq, setAverage_eq, integral_sub hf hg, smul_eq_mul, smul_eq_mul, mul_sub]
  have hvol : volume A = ENNReal.ofReal V := (ENNReal.ofReal_toReal hA).symm
  rw [hdiff, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.2 hVpos.le), hvol, ← mul_assoc,
    ← ENNReal.ofReal_mul hVpos.le, mul_inv_cancel₀ hVpos.ne', ENNReal.ofReal_one, one_mul]
  exact eNorm_integral_le_lintegral_eNorm _

/-- The inequality of `lintegral_enorm_sub_setAverage_le_mul_totalVariationOn_ball` on an inner
ball `B_s(x)`, `0 < s < r`, with the variation on `B_r(x)`. -/
private theorem lintegral_enorm_sub_setAverage_le_of_lt {u : Rn n → ℝ} {x : Rn n} {r s : ℝ}
    (hu : LocallyIntegrableOn u (ball x r)) (hsr : s < r) :
    ∫⁻ y in ball x s, ‖u y - ⨍ z in ball x s, u z‖ₑ ≤
      2 ^ (n + 1) * ENNReal.ofReal s * totalVariationOn (ball x r) u := by
  set T := 2 ^ (n + 1) * ENNReal.ofReal s * totalVariationOn (ball x r) u with hT
  set s' := (s + r) / 2 with hs'
  have hss' : s < s' := by rw [hs']; linarith
  have hs'r : s' < r := by rw [hs']; linarith
  set K := closedBall x s' with hK
  have hKr : K ⊆ ball x r := closedBall_subset_ball hs'r
  set u' := K.indicator u with hu'
  have hu'i : Integrable u' :=
    (hu.integrableOn_compact_subset hKr (isCompact_closedBall x s')).integrable_indicator
      measurableSet_closedBall
  have hu'l : LocallyIntegrable u' := hu'i.locallyIntegrable
  have hu'c : HasCompactSupport u' :=
    HasCompactSupport.intro (isCompact_closedBall x s') fun y hy ↦ indicator_of_notMem hy u
  have hus : IntegrableOn u (ball x s) :=
    (hu.integrableOn_compact_subset ((closedBall_subset_closedBall hss'.le).trans hKr)
      (isCompact_closedBall x s)).mono_set ball_subset_closedBall
  have hL1 := tendstoLpLoc_mollify tendsto_mollifierBump_rOut hu'l univ (closedBall x s)
    (subset_univ _) (isCompact_closedBall x s)
  set e : ℕ → ℝ≥0∞ := fun k ↦ eLpNorm (mollify (mollifierBump k) u' - u') 1
    (volume.restrict (closedBall x s)) with he
  have hbound : ∀ᶠ k in atTop, ∫⁻ y in ball x s, ‖u y - ⨍ z in ball x s, u z‖ₑ ≤
      e k + e k + T := by
    filter_upwards [(tendsto_order.1 tendsto_mollifierBump_rOut).2 (s' - s) (by linarith)]
      with k hk
    set w := mollify (mollifierBump k : ContDiffBump (0 : Rn n)) u' with hw
    have hwi : ContDiff ℝ ∞ w := contDiff_mollify _ hu'l
    have hw1 : ContDiff ℝ 1 w := hwi.of_le (by simp)
    obtain ⟨L, hwL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_mollify _ hu'c) hw1 one_ne_zero
    have hwis : IntegrableOn w (ball x s) :=
      (hwi.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x s)).mono_set
        ball_subset_closedBall
    -- the smooth inequality and the variation bound
    have hP : ∫⁻ y in ball x s, ‖w y - ⨍ z in ball x s, w z‖ₑ ≤ T := by
      refine (lintegral_enorm_sub_setAverage_le hw1 x s).trans ?_
      rw [hT]
      gcongr
      calc ∫⁻ y in ball x s, ‖fderiv ℝ w y‖ₑ ≤ totalVariationOn (ball x s) w :=
            setLIntegral_enorm_fderiv_le_totalVariationOn hwL isOpen_ball
        _ ≤ totalVariationOn (ball x s') u' :=
            totalVariationOn_mollify_le _ hu'i fun y hy ↦ closedBall_subset_ball'
              (by rw [mem_ball] at hy; linarith)
        _ = totalVariationOn (ball x s') u :=
            totalVariationOn_congr_ae_restrict ((ae_restrict_mem measurableSet_ball).mono
              fun y hy ↦ indicator_of_mem (ball_subset_closedBall hy) u)
        _ ≤ totalVariationOn (ball x r) u := totalVariationOn_mono (ball_subset_ball hs'r.le) u
    -- the `L¹` distance from `u` to `w` on `B_s`
    have hd : ∫⁻ y in ball x s, ‖u y - w y‖ₑ ≤ e k := by
      have hm : AEStronglyMeasurable (w - u') (volume.restrict (closedBall x s)) :=
        hwi.continuous.aestronglyMeasurable.sub hu'i.aestronglyMeasurable.restrict
      calc ∫⁻ y in ball x s, ‖u y - w y‖ₑ = ∫⁻ y in ball x s, ‖(w - u') y‖ₑ := by
            refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
            rw [Pi.sub_apply, hu', indicator_of_mem
              ((ball_subset_closedBall.trans (closedBall_subset_closedBall hss'.le)) hy) u,
              eNorm_sub_rev]
        _ ≤ ∫⁻ y in closedBall x s, ‖(w - u') y‖ₑ := lintegral_mono_set ball_subset_closedBall
        _ = e k := (eLpNorm_one_eq_lintegral_eNorm hm).symm
    have havg : volume (ball x s) * ‖(⨍ z in ball x s, w z) - ⨍ z in ball x s, u z‖ₑ ≤ e k := by
      refine (measure_mul_enorm_setAverage_sub_le measure_ball_lt_top.ne hwis hus).trans ?_
      refine le_of_eq_of_le (lintegral_congr fun y ↦ eNorm_sub_rev _ _) hd
    have hmw : Measurable fun y ↦ ‖w y - ⨍ z in ball x s, w z‖ₑ :=
      (hwi.continuous.measurable.sub measurable_const).eNorm
    calc ∫⁻ y in ball x s, ‖u y - ⨍ z in ball x s, u z‖ₑ
        ≤ ∫⁻ y in ball x s, (‖u y - w y‖ₑ + ‖w y - ⨍ z in ball x s, w z‖ₑ +
            ‖(⨍ z in ball x s, w z) - ⨍ z in ball x s, u z‖ₑ) := by
          refine lintegral_mono fun y ↦ ?_
          calc ‖u y - ⨍ z in ball x s, u z‖ₑ
              = ‖(u y - w y) + (w y - ⨍ z in ball x s, w z) +
                  ((⨍ z in ball x s, w z) - ⨍ z in ball x s, u z)‖ₑ := by ring_nf
            _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
      _ = (∫⁻ y in ball x s, ‖u y - w y‖ₑ) + (∫⁻ y in ball x s, ‖w y - ⨍ z in ball x s, w z‖ₑ) +
            volume (ball x s) * ‖(⨍ z in ball x s, w z) - ⨍ z in ball x s, u z‖ₑ := by
          rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hmw,
            setLIntegral_const, mul_comm (‖_‖ₑ)]
      _ ≤ e k + T + e k := add_le_add (add_le_add hd hP) havg
      _ = e k + e k + T := by ring
  have hlim : Tendsto (fun k ↦ e k + e k + T) atTop (𝓝 (0 + 0 + T)) :=
    (hL1.add hL1).add tendsto_const_nhds
  rw [zero_add, zero_add] at hlim
  exact ge_of_tendsto hlim hbound

/-- Radii `s_k ↑ r` with `r/2 ≤ s_k < r` and `⋃ₖ B_{s_k}(x) = B_r(x)`. -/
private theorem exists_seq_radius {x : Rn n} {r : ℝ} (hr : 0 < r) :
    ∃ s : ℕ → ℝ, Monotone s ∧ (∀ k, r / 2 ≤ s k ∧ s k < r) ∧ ⋃ k, ball x (s k) = ball x r := by
  set s : ℕ → ℝ := fun k ↦ r * (1 - 1 / ((k : ℝ) + 2)) with hs_def
  have hk2 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 2 := fun k ↦ by positivity
  refine ⟨s, fun i j hij ↦ ?_, fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [hs_def]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have : ((i : ℝ) + 2) ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    gcongr
  · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      gcongr
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [hs_def]
    nlinarith
  · have : 0 < r * (1 / ((k : ℝ) + 2)) := by have := hk2 k; positivity
    simp only [hs_def]
    nlinarith
  · refine Subset.antisymm (iUnion_subset fun k ↦ ball_subset_ball ?_) fun y hy ↦ ?_
    · have : 0 < r * (1 / ((k : ℝ) + 2)) := by have := hk2 k; positivity
      simp only [hs_def]
      nlinarith
    have hd : dist y x < r := hy
    obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - dist y x))
    refine mem_iUnion.2 ⟨k, mem_ball.2 ?_⟩
    have hrd : 0 < r - dist y x := by linarith
    have h1 : r / (r - dist y x) < (k : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ hrd] at h1
    have h2 : r / ((k : ℝ) + 2) < r - dist y x := by
      rw [div_lt_iff₀ (hk2 k)]
      linarith
    simp only [hs_def, mul_sub, mul_one, mul_one_div]
    linarith

/-- **Finite variation on a ball gives integrability.** If `u` is locally integrable on `B_r(x)`
and `TV(u; B_r(x)) < ∞`, then `u` is integrable on `B_r(x)`. -/
theorem integrableOn_ball_of_totalVariationOn_ne_top {u : Rn n → ℝ} {x : Rn n} {r : ℝ}
    (hu : LocallyIntegrableOn u (ball x r)) (hT : totalVariationOn (ball x r) u ≠ ⊤) :
    IntegrableOn u (ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    exact integrableOn_empty
  obtain ⟨s, hsm, hsr, hsU⟩ := exists_seq_radius (x := x) hr
  set M := 2 ^ (n + 1) * ENNReal.ofReal r * totalVariationOn (ball x r) u with hM
  have hMt : M ≠ ⊤ := by
    rw [hM]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hT
  have hint : ∀ {t : ℝ}, t < r → IntegrableOn u (ball x t) := fun ht ↦
    (hu.integrableOn_compact_subset (closedBall_subset_ball ht) (isCompact_closedBall x _)).mono_set
      ball_subset_closedBall
  have hP : ∀ k, ∫⁻ y in ball x (s k), ‖u y - ⨍ z in ball x (s k), u z‖ₑ ≤ M := fun k ↦
    (lintegral_enorm_sub_setAverage_le_of_lt hu (hsr k).2).trans (by
      rw [hM]; gcongr; exact (hsr k).2.le)
  set a := ⨍ z in ball x (r / 2), u z
  set V := volume (ball x (r / 2))
  have hV0 : V ≠ 0 := (measure_ball_pos volume x (by positivity)).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  -- the averages `u_{s_k}` are bounded
  have havg : ∀ k, ‖⨍ z in ball x (s k), u z‖ₑ ≤ ‖a‖ₑ + M / V := by
    intro k
    set c := ⨍ z in ball x (s k), u z
    have h1 : V * ‖a - c‖ₑ ≤ M := by
      have hsub : ball x (r / 2) ⊆ ball x (s k) := ball_subset_ball (hsr k).1
      have := measure_mul_enorm_setAverage_sub_le hVt (hint (by linarith))
        (integrableOn_const (C := c) hVt)
      rw [setAverage_const hV0 hVt] at this
      exact this.trans ((lintegral_mono_set hsub).trans (hP k))
    have h2 : ‖a - c‖ₑ ≤ M / V := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt), mul_comm]
      exact h1
    calc ‖c‖ₑ = ‖a - (a - c)‖ₑ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ₑ + ‖a - c‖ₑ := eNorm_sub_le
      _ ≤ ‖a‖ₑ + M / V := by gcongr
  refine ⟨hu.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← withDensity_apply _ measurableSet_ball, ← hsU,
    (Monotone.measure_iUnion fun i j hij ↦ ball_subset_ball (hsm hij))]
  refine lt_of_le_of_lt (iSup_le fun k ↦ ?_) (show M + volume (ball x r) * (‖a‖ₑ + M / V) < ⊤
    from ENNReal.add_lt_top.2 ⟨hMt.lt_top, ENNReal.mul_lt_top measure_ball_lt_top
      (ENNReal.add_lt_top.2 ⟨eNorm_lt_top, ENNReal.div_lt_top hMt hV0⟩)⟩)
  set c := ⨍ z in ball x (s k), u z
  rw [withDensity_apply _ measurableSet_ball]
  calc ∫⁻ y in ball x (s k), ‖u y‖ₑ ≤ ∫⁻ y in ball x (s k), (‖u y - c‖ₑ + ‖c‖ₑ) :=
        lintegral_mono fun y ↦ by
          calc ‖u y‖ₑ = ‖(u y - c) + c‖ₑ := by rw [sub_add_cancel]
            _ ≤ _ := eNorm_add_le _ _
    _ = (∫⁻ y in ball x (s k), ‖u y - c‖ₑ) + volume (ball x (s k)) * ‖c‖ₑ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm (‖c‖ₑ)]
    _ ≤ M + volume (ball x r) * (‖a‖ₑ + M / V) := by
        gcongr
        · exact hP k
        · exact (hsr k).2.le
        · exact havg k

/-- **`L¹` Poincaré inequality on balls for BV functions** (Evans–Gariepy, Thm 5.10 (ii);
Ambrosio–Fusco–Pallara, Remark 3.50). For `u` locally integrable on the open ball `B_r(x)`:
`∫_{B_r(x)} |u - u_{x,r}| ≤ 2^{n+1} r TV(u; B_r(x))`, where `u_{x,r} = ⨍_{B_r(x)} u`. Both sides
are in `ℝ≥0∞` and may be infinite. -/
theorem lintegral_enorm_sub_setAverage_le_mul_totalVariationOn_ball {u : Rn n → ℝ} {x : Rn n}
    {r : ℝ} (hu : LocallyIntegrableOn u (ball x r)) :
    ∫⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z‖ₑ ≤
      2 ^ (n + 1) * ENNReal.ofReal r * totalVariationOn (ball x r) u := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne (totalVariationOn (ball x r) u) ⊤ with hT | hT
  · rw [hT, ENNReal.mul_top (mul_ne_zero (by simp) (ENNReal.ofReal_pos.2 hr).ne')]
    exact le_top
  have hui := integrableOn_ball_of_totalVariationOn_ne_top hu hT
  obtain ⟨s, hsm, hsr, hsU⟩ := exists_seq_radius (x := x) hr
  set M := 2 ^ (n + 1) * ENNReal.ofReal r * totalVariationOn (ball x r) u with hM
  set c : ℕ → ℝ := fun k ↦ ⨍ z in ball x (s k), u z with hc
  set c₀ := ⨍ z in ball x r, u z
  have hmono : Monotone fun k ↦ ball x (s k) := fun i j hij ↦ ball_subset_ball (hsm hij)
  -- the averages converge
  have hclim : Tendsto c atTop (𝓝 c₀) := by
    have hI : Tendsto (fun k ↦ ∫ z in ball x (s k), u z) atTop (𝓝 (∫ z in ball x r, u z)) := by
      have := tendsto_setIntegral_of_monotone (μ := volume) (fun k ↦ measurableSet_ball) hmono
        (by rw [hsU]; exact hui)
      rwa [hsU] at this
    have hV : Tendsto (fun k ↦ volume.real (ball x (s k))) atTop (𝓝 (volume.real (ball x r))) := by
      have := tendsto_measure_iUnion_atTop (μ := volume) hmono
      rw [hsU] at this
      exact (ENNReal.tendsto_toReal measure_ball_lt_top.ne).comp this
    have hV0 : volume.real (ball x r) ≠ 0 :=
      (ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne).ne'
    simp only [hc, c₀, setAverage_eq, smul_eq_mul]
    exact (hV.inv₀ hV0).mul hI
  -- Fatou
  set F : ℕ → Rn n → ℝ≥0∞ := fun k ↦ (ball x (s k)).indicator fun y ↦ ‖u y - c k‖ₑ with hF
  have hFlim : ∀ y ∈ ball x r, liminf (fun k ↦ F k y) atTop = ‖u y - c₀‖ₑ := by
    intro y hy
    rw [← hsU] at hy
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hy
    refine Tendsto.liminf_eq (Tendsto.congr' ?_ ((continuous_eNorm.tendsto _).comp
      (tendsto_const_nhds.sub hclim)))
    filter_upwards [eventually_ge_atTop k₀] with k hk
    simp only [hF, Function.comp_apply]
    rw [indicator_of_mem (hmono hk hk₀)]
  have hFm : ∀ k, AEMeasurable (F k) (volume.restrict (ball x r)) := fun k ↦
    ((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).eNorm).indicator
      measurableSet_ball
  calc ∫⁻ y in ball x r, ‖u y - c₀‖ₑ = ∫⁻ y in ball x r, liminf (fun k ↦ F k y) atTop :=
        (setLIntegral_congr_fun measurableSet_ball hFlim).symm
    _ ≤ liminf (fun k ↦ ∫⁻ y in ball x r, F k y) atTop := lintegral_liminf_le' hFm
    _ ≤ liminf (fun _ : ℕ ↦ M) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
        rw [hF, lintegral_indicator measurableSet_ball,
          Measure.restrict_restrict measurableSet_ball,
          inter_eq_left.2 (ball_subset_ball (hsr k).2.le)]
        refine (lintegral_enorm_sub_setAverage_le_of_lt hu (hsr k).2).trans ?_
        rw [hM]
        gcongr
        exact (hsr k).2.le
    _ = M := liminf_const M

/-- `TV(u; ∅) = 0`. -/
private theorem totalVariationOn_empty (u : Rn n → ℝ) :
    totalVariationOn (∅ : Set (Rn n)) u = 0 := by
  simp [totalVariationOn, weightedTV]

/-- **`L¹` Poincaré inequality on balls, real form.** For `u` locally integrable on `B_r(x)` with
`TV(u; B_r(x)) < ∞`: `∫_{B_r(x)} |u - u_{x,r}| ≤ 2^{n+1} r TV(u; B_r(x))`. (By
`integrableOn_ball_of_totalVariationOn_ne_top`, `u` is integrable on the ball.) -/
theorem integral_abs_sub_average_le_mul_totalVariationOn_ball {u : Rn n → ℝ} {x : Rn n} {r : ℝ}
    (hu : LocallyIntegrableOn u (ball x r)) (hT : totalVariationOn (ball x r) u ≠ ⊤) :
    ∫ y in ball x r, |u y - ⨍ z in ball x r, u z| ≤
      2 ^ (n + 1) * r * (totalVariationOn (ball x r) u).toReal := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr, totalVariationOn_empty]
  have hui := integrableOn_ball_of_totalVariationOn_ne_top hu hT
  have hi : IntegrableOn (fun y ↦ u y - ⨍ z in ball x r, u z) (ball x r) :=
    hui.sub (integrableOn_const measure_ball_lt_top.ne)
  have hR : 0 ≤ 2 ^ (n + 1) * r * (totalVariationOn (ball x r) u).toReal := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hR]
  have h := lintegral_enorm_sub_setAverage_le_mul_totalVariationOn_ball hu
  simp_rw [← Real.norm_eq_abs]
  rw [ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hT, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

end GMTFoundations
