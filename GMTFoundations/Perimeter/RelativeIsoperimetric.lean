/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.Perimeter.PoincareConvex

/-!
# The relative isoperimetric inequality in convex sets, boxes and cubes

For a measurable `s ⊆ ℝᵈ` and a bounded convex open set `C` whose points are at mutual distance
at most `D`, with perimeter `P(s; C) = totalVariationOn C (s.indicator 1)` (the library's
duality perimeter, `GMTFoundations/Defs/BV.lean`), this file proves

* the `L¹` form `min(|s ∩ C|, |C \ s|) ≤ 2ᵈ D P(s; C)`, for every `d`;
* the power form `min(|s ∩ C|, |C \ s|)^{(d-1)/d} |C|^{1/d} ≤ 2^{d+1} D P(s; C)`, for `d ≥ 2`.

The constant of the power form depends only on `d` and the eccentricity `D / |C|^{1/d}`. For the
open cube `Q = cubeE c ℓ` of side `ℓ` (`D = √d ℓ`, `|Q| = ℓᵈ`) and for open boxes with side lengths
in `[ℓ, 2ℓ]`, this gives

* `min(|s ∩ Q|, |Q \ s|) ≤ cubeIsoL1Const d · ℓ · P(s; Q)` with `cubeIsoL1Const d = 2ᵈ √d`;
* `min(|s ∩ Q|, |Q \ s|)^{(d-1)/d} ≤ cubeIsoConst d · P(s; Q)` with `cubeIsoConst d = 2^{d+1} √d`,

and the same with `boxIsoL1Const d = 2^{d+1} √d`, `boxIsoConst d = 2^{d+2} √d` for boxes.

References: L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, rev.
ed., CRC Press, 2015 (EG), Thm 5.11 (ii); F. Maggi, *Sets of Finite Perimeter and Geometric
Variational Problems*, Cambridge University Press, 2012, Proposition 12.37; L. Ambrosio,
N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity Problems*, Oxford
University Press, 2000, Remark 3.50.

## Main results

* `GMTFoundations.min_volume_le_totalVariationOn_of_convex`: the `L¹` form in a bounded convex
  open set.
* `GMTFoundations.min_volume_rpow_mul_le_totalVariationOn_of_convex`: the power form in a bounded
  convex open set.
* `GMTFoundations.min_volume_le_totalVariationOn_cube`,
  `GMTFoundations.min_volume_rpow_le_totalVariationOn_cube`: the two forms in cubes.
* `GMTFoundations.min_volume_le_totalVariationOn_box`,
  `GMTFoundations.min_volume_rpow_le_totalVariationOn_box`: the two forms in boxes with side
  lengths in `[ℓ, 2ℓ]`.

## Proof

Fix an inner parallel set `V = int {x : B̄_δ(x) ⊆ C}`, which is convex and open. The mollifications
`u_k = 1_s ⋆ ρ_k` with `rOut < δ` satisfy `∫_V |Du_k| ≤ P(s; C)` and `u_k → 1_s` in `L¹(V)`
(`GMTFoundations/Perimeter/Mollify.lean`). Let `c_k` be the mean of `u_k` over `V`. For a
measurable `A ⊆ V` the Poincaré inequalities of `GMTFoundations/Perimeter/PoincareConvex.lean` give
`∫_A |1_s - c_k| ≤ ‖1_s - u_k‖_{L¹(V)} + K_A P(s; C)`.

* `L¹` form: `A = V` and `min(|s ∩ V|, |V \ s|) ≤ ∫_V |1_s - c_k|`.
* Power form: since `|1 - c_k| + |c_k| ≥ 1`, the indicator deviates from `c_k` by at least
  `1/2` on `A = s ∩ V` or on `A = V \ s`, for infinitely many `k` on the same piece. On that
  piece the localized inequality with `τ = (|A|/|V|)^{1/d}` gives `|A|/2 ≤ 2ᵈ D τ P(s; C)`,
  that is, `|A|^{(d-1)/d} |V|^{1/d} ≤ 2^{d+1} D P(s; C)`.

Finally `V ↑ C` as `δ ↓ 0`.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Path: `TauCeti/Analysis/BoundedVariation/RelativeIsoperimetric.lean`
* Commit: 09492148db177d8b528339ceea61943aec3fbb81
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Extent: the case split of `measure_inter_ball_rpow_le_perimeter` and
  `min_measure_inter_measure_sdiff_rpow_le_perimeter` (the indicator deviates from its mean by
  at least `1/2` on `s ∩ B` or on `B \ s`; apply the localized Poincaré–Wirtinger inequality on
  that piece and divide by `|A|^{1/d}`) →
  `min_volume_rpow_mul_le_of_inner`. Changed: restated for this library's
  `totalVariationOn` on `EuclideanSpace ℝ (Fin d)` with Lebesgue measure; bounded convex open
  sets instead of balls, with the constant `2^{d+1} D |C|^{-1/d}`; the case split is made for
  the means of the mollifications (along a subsequence) rather than for the mean of `1_s`, since
  the localized Poincaré inequality is only proved for `C¹` functions here.
* Everything else is original: the inner parallel sets, the passage from `C¹` functions to
  indicators, and the cube and box corollaries. The localized Poincaré inequality itself
  (`GMTFoundations/Perimeter/PoincareConvex.lean`) is proved by a different method from upstream's
  `setLIntegral_enorm_sub_setAverage_le_mul_measure_rpow_mul_totalVariationOn_of_convex`
  (Riesz potentials) and contains no upstream code.
* Changes (W. M. Feldman, 2026-12): as above; namespace `TauCeti` → `GMTFoundations`, ported
  to Lean/Mathlib v4.36.0 for gmt-foundations.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal

@[expose] public section

namespace GMTFoundations

variable {d : ℕ}

/-! ### Inner parallel sets -/

/-- The open inner parallel set `int {x : B̄_δ(x) ⊆ C}`. -/
private noncomputable def innerParallel (C : Set (E d)) (δ : ℝ) : Set (E d) :=
  interior {x | closedBall x δ ⊆ C}

private theorem closedBall_subset_of_mem_innerParallel {C : Set (E d)} {δ : ℝ} {x : E d}
    (hx : x ∈ innerParallel C δ) : closedBall x δ ⊆ C :=
  interior_subset hx

private theorem innerParallel_subset {C : Set (E d)} {δ : ℝ} (hδ : 0 ≤ δ) :
    innerParallel C δ ⊆ C := fun _ hx ↦
  closedBall_subset_of_mem_innerParallel hx (mem_closedBall_self hδ)

private theorem convex_innerParallel {C : Set (E d)} (hC : Convex ℝ C) (δ : ℝ) :
    Convex ℝ (innerParallel C δ) := by
  refine Convex.interior ?_
  intro x hx y hy a b ha hb hab w hw
  have hw' : w - (a • x + b • y) ∈ closedBall (0 : E d) δ := by
    rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm]
  have h1 : x + (w - (a • x + b • y)) ∈ C := hx (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa using hw')
  have h2 : y + (w - (a • x + b • y)) ∈ C := hy (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa using hw')
  convert hC h1 h2 ha hb hab using 1
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  abel

private theorem iUnion_innerParallel {C : Set (E d)} (hC : IsOpen C) :
    ⋃ k : ℕ, innerParallel C (1 / ((k : ℝ) + 1)) = C := by
  refine Subset.antisymm (iUnion_subset fun k ↦ innerParallel_subset (by positivity))
    fun x hx ↦ ?_
  obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hC x hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  refine mem_iUnion.2 ⟨k, ?_⟩
  have hsub : ball x (ε / 2) ⊆ {y | closedBall y (1 / ((k : ℝ) + 1)) ⊆ C} := by
    intro y hy z hz
    refine hεC ?_
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hz
    linarith [dist_triangle z y x]
  exact interior_maximal hsub isOpen_ball (mem_ball_self (half_pos hε))

private theorem monotone_innerParallel (C : Set (E d)) :
    Monotone fun k : ℕ ↦ innerParallel C (1 / ((k : ℝ) + 1)) := fun i j hij ↦
  interior_mono fun x hx ↦ (closedBall_subset_closedBall
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))).trans
    hx

/-! ### From `C¹` Poincaré inequalities to indicators -/

/-- If `x ≤ e k + y` frequently and `e k → 0`, then `x ≤ y`. -/
private theorem le_of_frequently_le_add {x y : ℝ≥0∞} {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) (h : ∃ᶠ k in atTop, x ≤ e k + y) : x ≤ y := by
  have hlim : Tendsto (fun k ↦ e k + y) atTop (𝓝 y) := by
    simpa using he.add (tendsto_const_nhds (x := y))
  exact isClosed_Ici.mem_of_frequently_of_tendsto h hlim

/-- The `L¹` error of the mollifications on a set with compact closure tends to `0`. -/
private theorem tendsto_eLpNorm_mollify_sub {s V : Set (E d)} (hs : MeasurableSet s)
    (hVc : IsCompact (closure V)) :
    Tendsto (fun k ↦ eLpNorm (mollify (mollifierBump k) (s.indicator 1) - s.indicator 1) 1
      (volume.restrict (closure V))) atTop (𝓝 0) :=
  tendstoLpLoc_mollify tendsto_mollifierBump_rOut
    ((locallyIntegrable_const (1 : ℝ)).indicator hs) univ (closure V) (subset_univ _) hVc

/-- **Indicator step.** If `B̄_δ(x) ⊆ C` (open) for `x ∈ V`, and every `u ∈ C¹` satisfies
`∫_A |u - u_V| ≤ K ∫_V |Du|`, then eventually
`∫_A |1_s - c_k| ≤ ‖u_k - 1_s‖_{L¹(V̄)} + K P(s; C)`, where `u_k` are the mollifications of `1_s`
and `c_k` their means over `V`. -/
private theorem setLIntegral_indicator_sub_le {s C V A : Set (E d)} (hs : MeasurableSet s)
    (hCo : IsOpen C) {δ : ℝ} (hδ : 0 < δ) (hV : ∀ x ∈ V, closedBall x δ ⊆ C)
    (hVm : MeasurableSet V) (hAV : A ⊆ V) {K : ℝ≥0∞}
    (hP : ∀ u : E d → ℝ, ContDiff ℝ 1 u →
      ∫⁻ x in A, ‖u x - ⨍ y in V, u y‖ₑ ≤ K * ∫⁻ x in V, ‖fderiv ℝ u x‖ₑ) :
    ∀ᶠ k in atTop, ∫⁻ x in A, ‖s.indicator (1 : E d → ℝ) x -
        ⨍ y in V, mollify (mollifierBump k) (s.indicator 1) y‖ₑ ≤
      eLpNorm (mollify (mollifierBump k) (s.indicator 1) - s.indicator 1) 1
        (volume.restrict (closure V)) + K * totalVariationOn C (s.indicator 1) := by
  have hli : LocallyIntegrable (s.indicator (1 : E d → ℝ)) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hs
  filter_upwards [(tendsto_order.1 tendsto_mollifierBump_rOut).2 δ hδ] with k hk
  set u := mollify (mollifierBump k : ContDiffBump (0 : E d)) (s.indicator 1) with hu_def
  set c := ⨍ y in V, u y
  have hu1 : ContDiff ℝ 1 u := (contDiff_mollify _ hli).of_le (by simp)
  have hTV := lintegral_norm_fderiv_mollify_indicator_le_totalVariationOn hCo hs
    (mollifierBump k) hVm fun y hy ↦ (closedBall_subset_closedBall hk.le).trans (hV y hy)
  have hmeas : Measurable fun y ↦ ‖s.indicator (1 : E d → ℝ) y - u y‖ₑ :=
    ((measurable_const.indicator hs).sub (contDiff_mollify _ hli).continuous.measurable).eNorm
  have h1 : ∫⁻ y in A, ‖s.indicator (1 : E d → ℝ) y - u y‖ₑ ≤
      eLpNorm (u - s.indicator 1) 1 (volume.restrict (closure V)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hu1.continuous.aestronglyMeasurable.sub
      (measurable_one.indicator hs).aestronglyMeasurable)]
    refine (lintegral_mono_set (hAV.trans subset_closure)).trans (le_of_eq ?_)
    congr 1
    funext y
    rw [eNorm_sub_rev]
    rfl
  calc ∫⁻ y in A, ‖s.indicator (1 : E d → ℝ) y - c‖ₑ
      ≤ ∫⁻ y in A, (‖s.indicator (1 : E d → ℝ) y - u y‖ₑ + ‖u y - c‖ₑ) :=
        lintegral_mono fun y ↦ by
          rw [← sub_add_sub_cancel (s.indicator (1 : E d → ℝ) y) (u y) c]
          exact eNorm_add_le _ _
    _ ≤ eLpNorm (u - s.indicator 1) 1 (volume.restrict (closure V)) +
          K * totalVariationOn C (s.indicator 1) := by
        rw [lintegral_add_left hmeas]
        exact add_le_add h1 ((hP u hu1).trans (mul_le_mul_right hTV _))

/-- The `L¹` form on an inner set `V`. -/
private theorem min_volume_le_of_inner {s C V : Set (E d)} (hs : MeasurableSet s)
    (hCo : IsOpen C) {δ : ℝ} (hδ : 0 < δ) (hV : ∀ x ∈ V, closedBall x δ ⊆ C)
    (hVc : Convex ℝ V) (hVm : MeasurableSet V) (hVk : IsCompact (closure V)) {D : ℝ}
    (hD : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D) :
    min (volume (s ∩ V)) (volume (V \ s)) ≤
      2 ^ d * ENNReal.ofReal D * totalVariationOn C (s.indicator 1) := by
  by_cases hV0 : volume V = 0
  · exact (min_le_right _ _).trans ((measure_mono sdiff_subset).trans (by simp [hV0]))
  have hstep := setLIntegral_indicator_sub_le hs hCo hδ hV hVm subset_rfl
    fun u hu ↦ lintegral_enorm_sub_setAverage_le_of_convex hu hVc hVm hV0 hD
  refine le_of_frequently_le_add (tendsto_eLpNorm_mollify_sub hs hVk)
    (hstep.mono fun k hk ↦ ?_).frequently
  exact (min_volume_le_lintegral_enorm_indicator_sub hs hVm _).trans hk

/-- From `|A| ≤ M (|A|/|V|)^{1/d}` to `|A|^{(d-1)/d} |V|^{1/d} ≤ M`. -/
private theorem rpow_mul_rpow_le_of_le {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hd : d ≠ 0)
    {M : ℝ≥0∞} (h : ENNReal.ofReal a ≤ M * ENNReal.ofReal ((a / v) ^ (d : ℝ)⁻¹)) :
    ENNReal.ofReal a ^ (((d : ℝ) - 1) / d) * ENNReal.ofReal v ^ (d : ℝ)⁻¹ ≤ M := by
  have hτ : 0 < (a / v) ^ (d : ℝ)⁻¹ := Real.rpow_pos_of_pos (div_pos ha hv) _
  have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  rw [ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hv,
    ← ENNReal.ofReal_mul (by positivity)]
  have heq : a = a ^ (((d : ℝ) - 1) / d) * v ^ (d : ℝ)⁻¹ * (a / v) ^ (d : ℝ)⁻¹ := by
    rw [Real.div_rpow ha.le hv.le, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _
      (Real.rpow_pos_of_pos hv _).ne', ← Real.rpow_add ha]
    conv_lhs => rw [← Real.rpow_one a]
    congr 1
    field_simp
    ring
  rw [show ENNReal.ofReal a = ENNReal.ofReal (a ^ (((d : ℝ) - 1) / d) * v ^ (d : ℝ)⁻¹) *
      ENNReal.ofReal ((a / v) ^ (d : ℝ)⁻¹) by
    rw [← ENNReal.ofReal_mul (by positivity), ← heq]] at h
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hτ).ne' ENNReal.ofReal_ne_top).1 h

/-- The power form on an inner set `V`, on one piece `A ∈ {s ∩ V, V \ s}` where `1_s = b` and
`|b - c_k| ≥ 1/2` for infinitely many `k`. -/
private theorem volume_rpow_mul_le_of_inner_of_frequently (hd : 2 ≤ d) {s C V A : Set (E d)}
    (hs : MeasurableSet s) (hCo : IsOpen C) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ x ∈ V, closedBall x δ ⊆ C) (hVc : Convex ℝ V) (hVm : MeasurableSet V)
    (hVk : IsCompact (closure V)) (hV0 : volume V ≠ 0) {D : ℝ}
    (hD : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D) (hAm : MeasurableSet A) (hAV : A ⊆ V)
    (hA0 : volume A ≠ 0) {b : ℝ} (hb : ∀ x ∈ A, s.indicator (1 : E d → ℝ) x = b)
    (hfreq : ∃ᶠ k in atTop,
      2⁻¹ ≤ ‖b - ⨍ y in V, mollify (mollifierBump k) (s.indicator 1) y‖ₑ) :
    volume A ^ (((d : ℝ) - 1) / d) * volume V ^ (d : ℝ)⁻¹ ≤
      2 ^ (d + 1) * ENNReal.ofReal D * totalVariationOn C (s.indicator 1) := by
  have hVt : volume V ≠ ⊤ := volume_ne_top_of_dist_le hV0 hD
  have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top hVt (measure_mono hAV)
  set a := (volume A).toReal
  set v := (volume V).toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAt
  have hv : 0 < v := ENNReal.toReal_pos hV0 hVt
  have hd0 : d ≠ 0 := by omega
  set τ := (a / v) ^ (d : ℝ)⁻¹ with hτ_def
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos (div_pos ha hv) _
  have hav : a ≤ v := ENNReal.toReal_mono hVt (measure_mono hAV)
  have hτ1 : τ ≤ 1 :=
    Real.rpow_le_one (div_pos ha hv).le ((div_le_one hv).2 hav) (by positivity)
  have hτd : τ ^ d = a / v := Real.rpow_inv_natCast_pow (div_pos ha hv).le hd0
  have hAτ : volume A ≤ ENNReal.ofReal (τ ^ d) * volume V := by
    rw [hτd, ← ENNReal.ofReal_toReal hVt, ← ENNReal.ofReal_mul (div_pos ha hv).le,
      div_mul_cancel₀ _ hv.ne', ENNReal.ofReal_toReal hAt]
  set T := totalVariationOn C (s.indicator (1 : E d → ℝ))
  have hstep := setLIntegral_indicator_sub_le hs hCo hδ hV hVm hAV
    fun u hu ↦ setLIntegral_enorm_sub_setAverage_le_of_convex hd hu hVc hVm hV0 hD hAm hAV hτ0
      hτ1 hAτ
  have hhalf : 2⁻¹ * volume A ≤ 2 ^ d * ENNReal.ofReal (D * τ) * T := by
    refine le_of_frequently_le_add (tendsto_eLpNorm_mollify_sub hs hVk)
      ((hfreq.and_eventually hstep).mono fun k ⟨hk1, hk2⟩ ↦ ?_)
    refine le_trans ?_ hk2
    rw [setLIntegral_congr_fun hAm fun x hx ↦ by rw [hb x hx], setLIntegral_const]
    gcongr
  have hD0 : 0 ≤ D := by
    obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hV0
    simpa using hD x₀ hx₀ x₀ hx₀
  rw [← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_toReal hVt]
  refine rpow_mul_rpow_le_of_le ha hv hd0 ?_
  rw [ENNReal.ofReal_toReal hAt]
  calc volume A = 2 * (2⁻¹ * volume A) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (2 ^ d * ENNReal.ofReal (D * τ) * T) := by gcongr
    _ = 2 ^ (d + 1) * ENNReal.ofReal D * T * ENNReal.ofReal τ := by
        rw [ENNReal.ofReal_mul hD0, pow_succ]
        ring

/-- The power form on an inner set `V`. -/
private theorem min_volume_rpow_mul_le_of_inner (hd : 2 ≤ d) {s C V : Set (E d)}
    (hs : MeasurableSet s) (hCo : IsOpen C) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ x ∈ V, closedBall x δ ⊆ C) (hVc : Convex ℝ V) (hVm : MeasurableSet V)
    (hVk : IsCompact (closure V)) {D : ℝ} (hD : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D) :
    min (volume (s ∩ V)) (volume (V \ s)) ^ (((d : ℝ) - 1) / d) * volume V ^ (d : ℝ)⁻¹ ≤
      2 ^ (d + 1) * ENNReal.ofReal D * totalVariationOn C (s.indicator 1) := by
  have hp : 0 < ((d : ℝ) - 1) / d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (by linarith) (by linarith)
  by_cases hV0 : volume V = 0
  · rw [hV0, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
    exact zero_le
  by_cases h1 : volume (s ∩ V) = 0
  · rw [min_eq_left (h1 ▸ zero_le), h1, ENNReal.zero_rpow_of_pos hp, zero_mul]
    exact zero_le
  by_cases h2 : volume (V \ s) = 0
  · rw [min_eq_right (h2 ▸ zero_le), h2, ENNReal.zero_rpow_of_pos hp, zero_mul]
    exact zero_le
  set c : ℕ → ℝ := fun k ↦ ⨍ y in V, mollify (mollifierBump k) (s.indicator 1) y
  have hor : ∀ k, 2⁻¹ ≤ ‖(1 : ℝ) - c k‖ₑ ∨ 2⁻¹ ≤ ‖(0 : ℝ) - c k‖ₑ := fun k ↦ by
    by_contra! h
    have h1 : (1 : ℝ≥0∞) ≤ ‖(1 : ℝ) - c k‖ₑ + ‖(0 : ℝ) - c k‖ₑ := by
      calc (1 : ℝ≥0∞) = ‖((1 : ℝ) - c k) - ((0 : ℝ) - c k)‖ₑ := by simp
        _ ≤ _ := eNorm_sub_le
    have h2 := ENNReal.add_lt_add h.1 h.2
    rw [ENNReal.inv_two_add_inv_two] at h2
    exact absurd h1 (not_le.2 h2)
  rcases frequently_or_distrib.1 (Eventually.of_forall (f := atTop) hor).frequently with hf | hf
  · refine le_trans (mul_le_mul_left (ENNReal.rpow_le_rpow (min_le_left _ _) hp.le) _) ?_
    exact volume_rpow_mul_le_of_inner_of_frequently hd hs hCo hδ hV hVc hVm hVk hV0 hD
      (hs.inter hVm) inter_subset_right h1 (fun x hx ↦ by simp [hx.1]) hf
  · refine le_trans (mul_le_mul_left (ENNReal.rpow_le_rpow (min_le_right _ _) hp.le) _) ?_
    exact volume_rpow_mul_le_of_inner_of_frequently hd hs hCo hδ hV hVc hVm hVk hV0 hD
      (hVm.diff hs) sdiff_subset h2 (fun x hx ↦ indicator_of_notMem hx.2 _) hf

/-! ### Convex sets -/

/-- Properties of the inner parallel sets `V_k` of a bounded convex open set. -/
private theorem innerParallel_props {C : Set (E d)} (hC : Convex ℝ C) {D : ℝ}
    (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) (k : ℕ) :
    let V := innerParallel C (1 / ((k : ℝ) + 1))
    (∀ x ∈ V, closedBall x (1 / ((k : ℝ) + 1)) ⊆ C) ∧ Convex ℝ V ∧ MeasurableSet V ∧
      IsCompact (closure V) ∧ ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D := by
  have hsub : innerParallel C (1 / ((k : ℝ) + 1)) ⊆ C := innerParallel_subset (by positivity)
  refine ⟨fun x hx ↦ closedBall_subset_of_mem_innerParallel hx, convex_innerParallel hC _,
    isOpen_interior.measurableSet, ?_, fun x hx y hy ↦ hD x (hsub hx) y (hsub hy)⟩
  exact (Metric.isBounded_iff.2 ⟨D, fun x hx y hy ↦ hD x (hsub hx) y (hsub hy)⟩).isCompact_closure

/-- `|s ∩ V_k| → |s ∩ C|` and `|V_k \ s| → |C \ s|` along the inner parallel sets. -/
private theorem tendsto_volume_innerParallel {C : Set (E d)} (hCo : IsOpen C) (s : Set (E d)) :
    Tendsto (fun k : ℕ ↦ volume (s ∩ innerParallel C (1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (volume (s ∩ C))) ∧
    Tendsto (fun k : ℕ ↦ volume (innerParallel C (1 / ((k : ℝ) + 1)) \ s)) atTop
      (𝓝 (volume (C \ s))) ∧
    Tendsto (fun k : ℕ ↦ volume (innerParallel C (1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (volume C)) := by
  have hU := iUnion_innerParallel (d := d) hCo
  have hmono := monotone_innerParallel C
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [← hU, inter_iUnion]
    exact tendsto_measure_iUnion_atTop fun i j hij ↦ inter_subset_inter_right _ (hmono hij)
  · conv_rhs => rw [← hU, iUnion_sdiff]
    exact tendsto_measure_iUnion_atTop fun i j hij ↦ sdiff_subset_sdiff_left (hmono hij)
  · conv_rhs => rw [← hU]
    exact tendsto_measure_iUnion_atTop hmono

/-- **Relative isoperimetric inequality in a convex set, `L¹` form** (EG Thm 5.11 (ii) with the
power `1 - 1/d` replaced by `1`). For measurable `s` and a convex open `C` with `dist ≤ D` on `C`:
`min(|s ∩ C|, |C \ s|) ≤ 2ᵈ D P(s; C)`. -/
theorem min_volume_le_totalVariationOn_of_convex {s C : Set (E d)} (hs : MeasurableSet s)
    (hC : Convex ℝ C) (hCo : IsOpen C) {D : ℝ} (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) :
    min (volume (s ∩ C)) (volume (C \ s)) ≤
      2 ^ d * ENNReal.ofReal D * totalVariationOn C (s.indicator 1) := by
  obtain ⟨h1, h2, -⟩ := tendsto_volume_innerParallel hCo s
  refine le_of_tendsto' (h1.min h2) fun k ↦ ?_
  obtain ⟨hV, hVc, hVm, hVk, hVD⟩ := innerParallel_props hC hD k
  exact min_volume_le_of_inner hs hCo (by positivity) hV hVc hVm hVk hVD

/-- **Relative isoperimetric inequality in a convex set** (EG Thm 5.11 (ii); Maggi Prop. 12.37).
For `d ≥ 2`, measurable `s` and a convex open `C` with `dist ≤ D` on `C`:
`min(|s ∩ C|, |C \ s|)^{(d-1)/d} |C|^{1/d} ≤ 2^{d+1} D P(s; C)`. -/
theorem min_volume_rpow_mul_le_totalVariationOn_of_convex (hd : 2 ≤ d) {s C : Set (E d)}
    (hs : MeasurableSet s) (hC : Convex ℝ C) (hCo : IsOpen C) {D : ℝ}
    (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) :
    min (volume (s ∩ C)) (volume (C \ s)) ^ (((d : ℝ) - 1) / d) * volume C ^ (d : ℝ)⁻¹ ≤
      2 ^ (d + 1) * ENNReal.ofReal D * totalVariationOn C (s.indicator 1) := by
  have hp : 0 ≤ ((d : ℝ) - 1) / d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by linarith)
  obtain ⟨h1, h2, h3⟩ := tendsto_volume_innerParallel hCo s
  have hCt : volume C ≠ ⊤ := by
    rcases C.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · simp [h]
    exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono fun y hy ↦ mem_closedBall.2 (hD y hy x₀ hx₀))
  have hmt : min (volume (s ∩ C)) (volume (C \ s)) ^ (((d : ℝ) - 1) / d) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp
      (ne_top_of_le_ne_top hCt ((min_le_right _ _).trans (measure_mono sdiff_subset)))
  have hlim := ENNReal.Tendsto.mul
    ((ENNReal.continuous_rpow_const (y := ((d : ℝ) - 1) / d).tendsto _).comp (h1.min h2))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hCt))
    ((ENNReal.continuous_rpow_const (y := (d : ℝ)⁻¹).tendsto _).comp h3) (Or.inr hmt)
  refine le_of_tendsto' hlim fun k ↦ ?_
  obtain ⟨hV, hVc, hVm, hVk, hVD⟩ := innerParallel_props hC hD k
  exact min_volume_rpow_mul_le_of_inner hd hs hCo (by positivity) hV hVc hVm hVk hVD

/-! ### Boxes and cubes -/

/-- The open box `∏ᵢ (aᵢ, bᵢ)`, in the coordinates of `EuclideanSpace ℝ (Fin d)`. -/
def boxE (a b : Fin d → ℝ) : Set (E d) := {x | ∀ i, a i < x i ∧ x i < b i}

/-- The open cube `{x : |xᵢ - cᵢ| < ℓ/2 for all i}` of side `ℓ` centred at `c`. -/
def cubeE (c : E d) (ℓ : ℝ) : Set (E d) := {x | ∀ i, |x i - c i| < ℓ / 2}

/-- The constant `2ᵈ √d` of the `L¹` relative isoperimetric inequality in cubes. -/
noncomputable def cubeIsoL1Const (d : ℕ) : ℝ := 2 ^ d * √(d : ℝ)

/-- The constant `2^{d+1} √d` of the relative isoperimetric inequality in cubes. -/
noncomputable def cubeIsoConst (d : ℕ) : ℝ := 2 ^ (d + 1) * √(d : ℝ)

/-- The constant `2^{d+1} √d` of the `L¹` relative isoperimetric inequality in boxes with side
lengths in `[ℓ, 2ℓ]`. -/
noncomputable def boxIsoL1Const (d : ℕ) : ℝ := 2 ^ (d + 1) * √(d : ℝ)

/-- The constant `2^{d+2} √d` of the relative isoperimetric inequality in boxes with side lengths
in `[ℓ, 2ℓ]`. -/
noncomputable def boxIsoConst (d : ℕ) : ℝ := 2 ^ (d + 2) * √(d : ℝ)

/-- The constant `cubeIsoL1Const d` is positive for `d ≠ 0`. -/
theorem cubeIsoL1Const_pos (hd : d ≠ 0) : 0 < cubeIsoL1Const d := by
  unfold cubeIsoL1Const
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  positivity

/-- The constant `cubeIsoConst d` is positive for `d ≠ 0`. -/
theorem cubeIsoConst_pos (hd : d ≠ 0) : 0 < cubeIsoConst d := by
  unfold cubeIsoConst
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  positivity

/-- The constant `boxIsoL1Const d` is positive for `d ≠ 0`. -/
theorem boxIsoL1Const_pos (hd : d ≠ 0) : 0 < boxIsoL1Const d := by
  unfold boxIsoL1Const
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  positivity

/-- The constant `boxIsoConst d` is positive for `d ≠ 0`. -/
theorem boxIsoConst_pos (hd : d ≠ 0) : 0 < boxIsoConst d := by
  unfold boxIsoConst
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  positivity

/-- The open box `∏ᵢ (aᵢ, bᵢ)` is the preimage of the product of the intervals under
`WithLp.ofLp`. -/
theorem boxE_eq_preimage (a b : Fin d → ℝ) :
    boxE a b = WithLp.ofLp ⁻¹' univ.pi fun i ↦ Ioo (a i) (b i) := by
  ext x
  simp [boxE]

/-- The open cube of side `ℓ` centred at `c` is the box with corners `c ∓ ℓ/2`. -/
theorem cubeE_eq_boxE (c : E d) (ℓ : ℝ) :
    cubeE c ℓ = boxE (fun i ↦ c i - ℓ / 2) (fun i ↦ c i + ℓ / 2) := by
  ext x
  simp only [cubeE, boxE, mem_ofPred_eq, abs_sub_lt_iff]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Open boxes are open. -/
theorem isOpen_boxE (a b : Fin d → ℝ) : IsOpen (boxE a b) := by
  rw [boxE_eq_preimage]
  exact (isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

/-- Open boxes are convex. -/
theorem convex_boxE (a b : Fin d → ℝ) : Convex ℝ (boxE a b) := by
  intro x hx y hy θ η hθ hη hθη i
  have := convex_Ioo (a i) (b i) (x := x i) (y := y i) ⟨(hx i).1, (hx i).2⟩
    ⟨(hy i).1, (hy i).2⟩ hθ hη hθη
  simpa using this

/-- The volume of the open box `∏ᵢ (aᵢ, bᵢ)` is `∏ᵢ (bᵢ - aᵢ)⁺`. -/
theorem volume_boxE (a b : Fin d → ℝ) :
    volume (boxE a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [boxE_eq_preimage, (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]

/-- `ℓᵈ ≤ |∏ᵢ (aᵢ, bᵢ)|` when every side has length at least `ℓ`. -/
theorem ofReal_pow_le_volume_boxE {a b : Fin d → ℝ} {ℓ : ℝ} (hℓ : ∀ i, ℓ ≤ b i - a i) :
    ENNReal.ofReal ℓ ^ d ≤ volume (boxE a b) := by
  rw [volume_boxE]
  calc ENNReal.ofReal ℓ ^ d = ∏ _i : Fin d, ENNReal.ofReal ℓ := by simp
    _ ≤ _ := Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal (hℓ i)

/-- Points of a box whose sides have length at most `L` are at distance at most `√d L`. -/
theorem dist_le_of_mem_boxE {a b : Fin d → ℝ} {L : ℝ} (hL : ∀ i, b i - a i ≤ L) {x y : E d}
    (hx : x ∈ boxE a b) (hy : y ∈ boxE a b) : dist x y ≤ √(d : ℝ) * L := by
  rw [EuclideanSpace.dist_eq]
  rcases isEmpty_or_nonempty (Fin d) with hι | ⟨⟨i₀⟩⟩
  · have hd0 := Fintype.card_eq_zero_iff.2 hι
    rw [Fintype.card_fin] at hd0
    subst hd0
    simp
  have hL0 : 0 ≤ L := by linarith [(hx i₀).1, (hx i₀).2, hL i₀]
  have hi : ∀ i, dist (x i) (y i) ^ 2 ≤ L ^ 2 := fun i ↦ by
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2, hL i]
  calc √(∑ i, dist (x i) (y i) ^ 2) ≤ √(∑ _i : Fin d, L ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hi i)
    _ = √(d : ℝ) * L := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hL0]

/-- **Relative isoperimetric inequality in a box, `L¹` form.** For a box with sides of length at
most `L`: `min(|s ∩ R|, |R \ s|) ≤ 2ᵈ √d L P(s; R)`. -/
theorem min_volume_le_totalVariationOn_boxE_of_le {s : Set (E d)} (hs : MeasurableSet s)
    {a b : Fin d → ℝ} {L : ℝ} (hL : ∀ i, b i - a i ≤ L) :
    min (volume (s ∩ boxE a b)) (volume (boxE a b \ s)) ≤
      2 ^ d * ENNReal.ofReal (√(d : ℝ) * L) * totalVariationOn (boxE a b) (s.indicator 1) :=
  min_volume_le_totalVariationOn_of_convex hs (convex_boxE a b) (isOpen_boxE a b)
    fun _ hx _ hy ↦ dist_le_of_mem_boxE hL hx hy

/-- **Relative isoperimetric inequality in a box.** For `d ≥ 2` and a box with sides of length
in `[ℓ, L]`: `min(|s ∩ R|, |R \ s|)^{(d-1)/d} ℓ ≤ 2^{d+1} √d L P(s; R)`. -/
theorem min_volume_rpow_mul_le_totalVariationOn_boxE_of_le (hd : 2 ≤ d) {s : Set (E d)}
    (hs : MeasurableSet s) {a b : Fin d → ℝ} {ℓ L : ℝ} (hℓ : ∀ i, ℓ ≤ b i - a i)
    (hL : ∀ i, b i - a i ≤ L) :
    min (volume (s ∩ boxE a b)) (volume (boxE a b \ s)) ^ (((d : ℝ) - 1) / d) *
        ENNReal.ofReal ℓ ≤
      2 ^ (d + 1) * ENNReal.ofReal (√(d : ℝ) * L) *
        totalVariationOn (boxE a b) (s.indicator 1) := by
  refine le_trans (mul_le_mul_right ?_ _) (min_volume_rpow_mul_le_totalVariationOn_of_convex hd hs
    (convex_boxE a b) (isOpen_boxE a b) fun _ hx _ hy ↦ dist_le_of_mem_boxE hL hx hy)
  rw [← ENNReal.pow_rpow_inv_natCast (by omega : d ≠ 0) (ENNReal.ofReal ℓ)]
  exact ENNReal.rpow_le_rpow (ofReal_pow_le_volume_boxE hℓ) (by positivity)

/-- `2ᵏ (√d λℓ) = (2ᵏ √d λ) ℓ` in `ℝ≥0∞`. -/
private theorem pow_mul_ofReal_eq (k : ℕ) (lam ℓ : ℝ) :
    (2 : ℝ≥0∞) ^ k * ENNReal.ofReal (√(d : ℝ) * (lam * ℓ)) =
      ENNReal.ofReal (2 ^ k * √(d : ℝ) * lam * ℓ) := by
  rw [show (2 : ℝ) ^ k * √(d : ℝ) * lam * ℓ = 2 ^ k * (√(d : ℝ) * (lam * ℓ)) by ring,
    ENNReal.ofReal_mul (p := (2 : ℝ) ^ k) (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

/-- Cancel a positive length `ℓ`: `X ℓ ≤ 2ᵏ (√d λℓ) T` gives `X ≤ (2ᵏ √d λ) T`. -/
private theorem le_of_mul_ofReal_le {X T : ℝ≥0∞} {k : ℕ} {lam ℓ : ℝ} (hlam : 0 ≤ lam)
    (hℓ : 0 < ℓ) (h : X * ENNReal.ofReal ℓ ≤ 2 ^ k * ENNReal.ofReal (√(d : ℝ) * (lam * ℓ)) * T) :
    X ≤ ENNReal.ofReal (2 ^ k * √(d : ℝ) * lam) * T := by
  refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hℓ).ne' ENNReal.ofReal_ne_top).1 ?_
  refine h.trans_eq ?_
  rw [pow_mul_ofReal_eq, ENNReal.ofReal_mul (by positivity)]
  ring

/-- A box with a side of nonpositive length is empty. -/
private theorem boxE_eq_empty {a b : Fin d → ℝ} {i : Fin d} (hi : b i - a i ≤ 0) :
    boxE a b = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ by linarith [(hx i).1, (hx i).2]

/-- **Relative isoperimetric inequality in a cube, `L¹` form** (EG Thm 5.11 (ii) with the power
`1 - 1/d` replaced by `1`). For measurable `s`, `Q = cubeE c ℓ`:
`min(|s ∩ Q|, |Q \ s|) ≤ cubeIsoL1Const d · ℓ · P(s; Q)`. -/
theorem min_volume_le_totalVariationOn_cube {s : Set (E d)} (hs : MeasurableSet s) (c : E d)
    (ℓ : ℝ) :
    min (volume (s ∩ cubeE c ℓ)) (volume (cubeE c ℓ \ s)) ≤
      ENNReal.ofReal (cubeIsoL1Const d * ℓ) * totalVariationOn (cubeE c ℓ) (s.indicator 1) := by
  rw [cubeE_eq_boxE]
  refine (min_volume_le_totalVariationOn_boxE_of_le hs (L := 1 * ℓ)
    fun i ↦ by linarith).trans
    (le_of_eq ?_)
  rw [pow_mul_ofReal_eq, cubeIsoL1Const, mul_one]

/-- **Relative isoperimetric inequality in a cube** (EG Thm 5.11 (ii)). For `d ≥ 2`, measurable
`s` and `Q = cubeE c ℓ`: `min(|s ∩ Q|, |Q \ s|)^{(d-1)/d} ≤ cubeIsoConst d · P(s; Q)`. -/
theorem min_volume_rpow_le_totalVariationOn_cube (hd : 2 ≤ d) {s : Set (E d)}
    (hs : MeasurableSet s) (c : E d) (ℓ : ℝ) :
    min (volume (s ∩ cubeE c ℓ)) (volume (cubeE c ℓ \ s)) ^ (((d : ℝ) - 1) / d) ≤
      ENNReal.ofReal (cubeIsoConst d) * totalVariationOn (cubeE c ℓ) (s.indicator 1) := by
  rw [cubeE_eq_boxE]
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · have hp : 0 < ((d : ℝ) - 1) / d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact div_pos (by linarith) (by linarith)
    rw [boxE_eq_empty (i := ⟨0, by omega⟩) (by linarith)]
    simp [ENNReal.zero_rpow_of_pos hp]
  have h := min_volume_rpow_mul_le_totalVariationOn_boxE_of_le hd hs
    (a := fun i ↦ c i - ℓ / 2) (b := fun i ↦ c i + ℓ / 2) (ℓ := ℓ) (L := 1 * ℓ)
    (fun i ↦ by linarith) (fun i ↦ by linarith)
  have := le_of_mul_ofReal_le (k := d + 1) zero_le_one hℓ h
  rwa [mul_one, ← cubeIsoConst] at this

/-- **Relative isoperimetric inequality in a box with comparable sides, `L¹` form.** For
measurable `s` and a box `R` with side lengths at most `2ℓ`:
`min(|s ∩ R|, |R \ s|) ≤ boxIsoL1Const d · ℓ · P(s; R)`. -/
theorem min_volume_le_totalVariationOn_box {s : Set (E d)} (hs : MeasurableSet s)
    {a b : Fin d → ℝ} {ℓ : ℝ} (hL : ∀ i, b i - a i ≤ 2 * ℓ) :
    min (volume (s ∩ boxE a b)) (volume (boxE a b \ s)) ≤
      ENNReal.ofReal (boxIsoL1Const d * ℓ) * totalVariationOn (boxE a b) (s.indicator 1) := by
  refine (min_volume_le_totalVariationOn_boxE_of_le hs hL).trans (le_of_eq ?_)
  rw [pow_mul_ofReal_eq, boxIsoL1Const, pow_succ]
  ring_nf

/-- **Relative isoperimetric inequality in a box with comparable sides.** For `d ≥ 2`,
measurable `s` and a box `R` with side lengths in `[ℓ, 2ℓ]`:
`min(|s ∩ R|, |R \ s|)^{(d-1)/d} ≤ boxIsoConst d · P(s; R)`. -/
theorem min_volume_rpow_le_totalVariationOn_box (hd : 2 ≤ d) {s : Set (E d)}
    (hs : MeasurableSet s) {a b : Fin d → ℝ} {ℓ : ℝ} (hℓ : ∀ i, ℓ ≤ b i - a i)
    (hL : ∀ i, b i - a i ≤ 2 * ℓ) :
    min (volume (s ∩ boxE a b)) (volume (boxE a b \ s)) ^ (((d : ℝ) - 1) / d) ≤
      ENNReal.ofReal (boxIsoConst d) * totalVariationOn (boxE a b) (s.indicator 1) := by
  rcases le_or_gt ℓ 0 with hℓ0 | hℓ0
  · have hp : 0 < ((d : ℝ) - 1) / d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact div_pos (by linarith) (by linarith)
    rw [boxE_eq_empty (i := ⟨0, by omega⟩) (by linarith [hL ⟨0, by omega⟩])]
    simp [ENNReal.zero_rpow_of_pos hp]
  have h := min_volume_rpow_mul_le_totalVariationOn_boxE_of_le hd hs hℓ hL
  have := le_of_mul_ofReal_le (k := d + 1) zero_le_two hℓ0 h
  rw [boxIsoConst]
  convert this using 3
  rw [pow_succ 2 (d + 1)]
  ring

end GMTFoundations
