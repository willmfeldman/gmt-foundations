/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.Perimeter.SetOps
public import GMTFoundations.Perimeter.Mollify
public import GMTFoundations.BV.Coarea

/-!
# Submodularity of the perimeter

For measurable `A`, `B ⊆ ℝⁿ` and an open `V ⊆ ℝⁿ`,
`P(A ∪ B; V) + P(A ∩ B; V) ≤ P(A; V) + P(B; V)`, where `P(E; V) = totalVariationOn V χ_E`
(AFP Ch. 3; this is the set form of `TV(u ⊔ v) + TV(u ⊓ v) ≤ TV(u) + TV(v)`).
Both sides may be infinite; no finiteness of `P(A; V)` is needed.

The proof mollifies. For smooth `u`, `v` one has the pointwise inequality
`|D max(u,v)| + |D min(u,v)| ≤ |Du| + |Dv|` (`enorm_fderiv_max_add_enorm_fderiv_min_le`), the
maximum and minimum of smooth functions are locally Lipschitz, so `TV(·; W) ≤ ∫_W |D ·|`
(`totalVariationOn_le_setLIntegral_enorm_fderiv`), and `∫_W |D(χ_A ⋆ ρ)| ≤ P(A; V)` when the
mollification radius is smaller than `dist(W, Vᶜ)`
(`lintegral_norm_fderiv_mollify_indicator_le_totalVariationOn`). The mollifications of `χ_A`,
`χ_B` converge in `L¹_loc`, hence so do their max and min (the lattice operations are
`1`-Lipschitz in each variable), to `χ_{A ∪ B}` and `χ_{A ∩ B}`, and the total variation is lower
semicontinuous (`weightedTV_le_liminf`). The estimate on `W` is then exhausted over open sets
`W ⋐ V` increasing to `V`.

## Main results

* `totalVariationOn_union_add_inter_le`: the submodularity inequality.
* `totalVariationOn_union_le`, `totalVariationOn_inter_le`, `totalVariationOn_diff_le`.
* `totalVariationOn_biUnion_le`, `totalVariationOn_biUnion_inter_le`: for finite families,
  `P(⋃_{i∈s} (Eᵢ ∩ Fᵢ); V) ≤ Σ_{i∈s} (P(Eᵢ; V) + P(Fᵢ; V))`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, OUP 2000, Prop. 3.38.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Lemma 12.22.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Path: `TauCeti/Analysis/BoundedVariation/Lattice.lean`
  (`totalVariationOn_sup_add_totalVariationOn_inf_le`)
* Commit: f98bd9c3c208db35fc8f57a4d28b8c152fb83008
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Taken: the statement and the plan "submodularity of the lattice operations" for indicators.
* Changed: TauCeti derives it from the coarea formula and the submodularity of the perimeter for
  null-measurable sets (`Submodularity.lean`). Here neither is available, so the proof is new: the
  functional inequality is proved for mollified indicators (pointwise inequality of the
  derivatives) and passed to the limit by lower semicontinuity (no restriction on the
  dimension; the statement is for `totalVariationOn` on `Rn n`, Lebesgue measure).
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal ContDiff

@[expose] public section

namespace GMTFoundations

variable {n : ℕ}

/-! ### A liminf lemma -/

/-- If `a k + b k ≤ T` eventually, then `liminf a + liminf b ≤ T`. -/
theorem add_le_of_eventually_add_le {a b : ℕ → ℝ≥0∞} {T α β : ℝ≥0∞}
    (h : ∀ᶠ k in atTop, a k + b k ≤ T) (hα : α ≤ liminf a atTop) (hβ : β ≤ liminf b atTop) :
    α + β ≤ T := by
  by_contra hlt
  rw [not_le] at hlt
  by_cases h0 : α = 0
  · subst h0
    rw [zero_add] at hlt
    exact hlt.not_ge (hβ.trans (liminf_le_of_frequently_le'
      (h.mono fun k hk => le_add_self.trans hk).frequently))
  by_cases h1 : β = 0
  · subst h1
    rw [add_zero] at hlt
    exact hlt.not_ge (hα.trans (liminf_le_of_frequently_le'
      (h.mono fun k hk => le_self_add.trans hk).frequently))
  obtain ⟨c, hc, d, hd, hcd⟩ := ENNReal.exists_lt_add_of_lt_add hlt h0 h1
  obtain ⟨k, hk1, hk2, hk3⟩ := ((eventually_lt_of_lt_liminf (lt_of_lt_of_le hc hα)).and
    ((eventually_lt_of_lt_liminf (lt_of_lt_of_le hd hβ)).and h)).exists
  exact hcd.not_ge ((add_le_add hk1.le hk2.le).trans hk3)

/-! ### Derivatives of the maximum and minimum of two smooth functions -/

section MaxMin

variable {u v : Rn n → ℝ}

private theorem fderiv_max_eq_of_eq (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    {x : Rn n} (hx : u x = v x) (hm : DifferentiableAt ℝ (fun y => max (u y) (v y)) x) :
    fderiv ℝ (fun y => max (u y) (v y)) x = fderiv ℝ u x ∧
      fderiv ℝ (fun y => max (u y) (v y)) x = fderiv ℝ v x := by
  refine ⟨?_, ?_⟩
  · have h : IsLocalMin (fun y => max (u y) (v y) - u y) x :=
      Eventually.of_forall fun y => by simp [hx]
    have := h.fderiv_eq_zero
    rwa [fderiv_fun_sub hm (hu x), sub_eq_zero] at this
  · have h : IsLocalMin (fun y => max (u y) (v y) - v y) x :=
      Eventually.of_forall fun y => by simp [← hx]
    have := h.fderiv_eq_zero
    rwa [fderiv_fun_sub hm (hv x), sub_eq_zero] at this

private theorem fderiv_min_eq_of_eq (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    {x : Rn n} (hx : u x = v x) (hm : DifferentiableAt ℝ (fun y => min (u y) (v y)) x) :
    fderiv ℝ (fun y => min (u y) (v y)) x = fderiv ℝ u x ∧
      fderiv ℝ (fun y => min (u y) (v y)) x = fderiv ℝ v x := by
  refine ⟨?_, ?_⟩
  · have h : IsLocalMax (fun y => min (u y) (v y) - u y) x :=
      Eventually.of_forall fun y => by simp [hx]
    have := h.fderiv_eq_zero
    rwa [fderiv_fun_sub hm (hu x), sub_eq_zero] at this
  · have h : IsLocalMax (fun y => min (u y) (v y) - v y) x :=
      Eventually.of_forall fun y => by simp [← hx]
    have := h.fderiv_eq_zero
    rwa [fderiv_fun_sub hm (hv x), sub_eq_zero] at this

/-- **Pointwise lattice inequality.** For differentiable `u`, `v`,
`|D max(u,v)(x)| + |D min(u,v)(x)| ≤ |Du(x)| + |Dv(x)|` at every point (derivatives of
non-differentiable functions being `0`). -/
theorem enorm_fderiv_max_add_enorm_fderiv_min_le (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (x : Rn n) :
    ‖fderiv ℝ (fun y => max (u y) (v y)) x‖ₑ + ‖fderiv ℝ (fun y => min (u y) (v y)) x‖ₑ ≤
      ‖fderiv ℝ u x‖ₑ + ‖fderiv ℝ v x‖ₑ := by
  rcases lt_trichotomy (u x) (v x) with h | h | h
  · have hev : ∀ᶠ y in 𝓝 x, u y < v y :=
      hu.continuous.continuousAt.eventually_lt hv.continuous.continuousAt h
    have hmax : (fun y => max (u y) (v y)) =ᶠ[𝓝 x] v := by
      filter_upwards [hev] with y hy using max_eq_right hy.le
    have hmin : (fun y => min (u y) (v y)) =ᶠ[𝓝 x] u := by
      filter_upwards [hev] with y hy using min_eq_left hy.le
    rw [hmax.fderiv_eq, hmin.fderiv_eq, add_comm]
  · by_cases hM : DifferentiableAt ℝ (fun y => max (u y) (v y)) x <;>
      by_cases hL : DifferentiableAt ℝ (fun y => min (u y) (v y)) x
    · rw [(fderiv_max_eq_of_eq hu hv h hM).1, (fderiv_min_eq_of_eq hu hv h hL).2]
    · rw [fderiv_zero_of_not_differentiableAt hL, (fderiv_max_eq_of_eq hu hv h hM).1]
      simp
    · rw [fderiv_zero_of_not_differentiableAt hM, (fderiv_min_eq_of_eq hu hv h hL).2]
      simp
    · rw [fderiv_zero_of_not_differentiableAt hM, fderiv_zero_of_not_differentiableAt hL]
      simp
  · have hev : ∀ᶠ y in 𝓝 x, v y < u y :=
      hv.continuous.continuousAt.eventually_lt hu.continuous.continuousAt h
    have hmax : (fun y => max (u y) (v y)) =ᶠ[𝓝 x] u := by
      filter_upwards [hev] with y hy using max_eq_left hy.le
    have hmin : (fun y => min (u y) (v y)) =ᶠ[𝓝 x] v := by
      filter_upwards [hev] with y hy using min_eq_right hy.le
    rw [hmax.fderiv_eq, hmin.fderiv_eq]

end MaxMin

/-! ### `L¹_loc` convergence of lattice operations -/

/-- If `F` is `1`-Lipschitz in each variable (in the sense
`|F a b - F a' b'| ≤ |a - a'| + |b - b'|`),
`L¹_loc` convergence of `u k → a` and `v k → b` gives `L¹_loc` convergence of `F (u k) (v k)`. -/
theorem tendstoLpLoc_of_abs_le {W : Set (Rn n)} {F : ℝ → ℝ → ℝ}
    (hFc : Continuous (Function.uncurry F))
    (hF : ∀ a b a' b', |F a b - F a' b'| ≤ |a - a'| + |b - b'|)
    {u v : ℕ → Rn n → ℝ} {a b : Rn n → ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) volume) (hv : ∀ k, AEStronglyMeasurable (v k) volume)
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (h1 : TendstoLpLoc 1 volume W u a atTop) (h2 : TendstoLpLoc 1 volume W v b atTop) :
    TendstoLpLoc 1 volume W (fun k x => F (u k x) (v k x)) (fun x => F (a x) (b x)) atTop := by
  intro K hKW hK
  have t := (h1 K hKW hK).add (h2 K hKW hK)
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
  calc eLpNorm ((fun x => F (u k x) (v k x)) - fun x => F (a x) (b x)) 1 (volume.restrict K)
      ≤ eLpNorm (fun x => ‖u k x - a x‖ + ‖v k x - b x‖) 1 (volume.restrict K) := by
        refine eLpNorm_mono (((hFc.comp_aestronglyMeasurable ((hu k).prodMk (hv k))).sub
          (hFc.comp_aestronglyMeasurable (ha.prodMk hb))).restrict) fun x => ?_
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        exact (hF _ _ _ _).trans (le_abs_self _)
    _ ≤ eLpNorm (fun x => ‖u k x - a x‖) 1 (volume.restrict K) +
          eLpNorm (fun x => ‖v k x - b x‖) 1 (volume.restrict K) :=
        eLpNorm_add_le (f := fun x => ‖u k x - a x‖) (g := fun x => ‖v k x - b x‖) le_rfl
    _ = _ := by
        have e1 : eLpNorm (fun x => ‖u k x - a x‖) 1 (volume.restrict K) =
            eLpNorm (u k - a) 1 (volume.restrict K) :=
          eLpNorm_norm (u k - a) ((hu k).sub ha).restrict
        have e2 : eLpNorm (fun x => ‖v k x - b x‖) 1 (volume.restrict K) =
            eLpNorm (v k - b) 1 (volume.restrict K) :=
          eLpNorm_norm (v k - b) ((hv k).sub hb).restrict
        rw [e1, e2]

/-! ### An exhaustion of an open set by open sets -/

/-- Open sets `ball 0 m ∖ cthickening (1/(m+1)) Vᶜ` increasing to `V`. -/
private noncomputable def openExhaust (V : Set (Rn n)) (m : ℕ) : Set (Rn n) :=
  ball 0 m \ cthickening (1 / ((m : ℝ) + 1)) Vᶜ

private theorem isOpen_openExhaust (V : Set (Rn n)) (m : ℕ) : IsOpen (openExhaust V m) :=
  isOpen_ball.sdiff isClosed_cthickening

private theorem openExhaust_mono (V : Set (Rn n)) : Monotone (openExhaust V) := by
  intro i j hij x ⟨hx1, hx2⟩
  refine ⟨ball_subset_ball (by exact_mod_cast hij) hx1, fun hx => hx2 (cthickening_mono ?_ _ hx)⟩
  exact one_div_le_one_div_of_le (by positivity) (by
    simp only [add_le_add_iff_right, Nat.cast_le]; exact hij)

private theorem closedBall_subset_of_mem_openExhaust {V : Set (Rn n)} {m : ℕ} {x : Rn n}
    (hx : x ∈ openExhaust V m) {r : ℝ} (hr : r ≤ 1 / ((m : ℝ) + 1)) : closedBall x r ⊆ V := by
  intro y hy
  by_contra hyV
  exact hx.2 (mem_cthickening_of_dist_le x y _ _ hyV (by
    rw [dist_comm]; exact (mem_closedBall.1 hy).trans hr))

private theorem openExhaust_subset (V : Set (Rn n)) (m : ℕ) : openExhaust V m ⊆ V := fun x hx =>
  (closedBall_subset_of_mem_openExhaust hx le_rfl) (mem_closedBall_self (by positivity))

private theorem exists_subset_openExhaust {V K : Set (Rn n)} (hV : IsOpen V) (hK : IsCompact K)
    (hKV : K ⊆ V) : ∃ m, K ⊆ openExhaust V m := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Rn n)
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge R
  obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt hδ
  refine ⟨max m₁ m₂, fun x hx => ⟨?_, fun hxt => ?_⟩⟩
  · exact ball_subset_ball (hm₁.trans (by exact_mod_cast le_max_left m₁ m₂)) (hR hx)
  · rw [mem_cthickening_iff] at hxt
    have hle : 1 / ((max m₁ m₂ : ℕ) + 1 : ℝ) ≤ 1 / ((m₂ : ℝ) + 1) := by
      gcongr; exact_mod_cast le_max_right m₁ m₂
    have hlt : ENNReal.ofReal (1 / ((max m₁ m₂ : ℕ) + 1 : ℝ)) < ENNReal.ofReal δ :=
      (ENNReal.ofReal_lt_ofReal_iff hδ).2 (hle.trans_lt hm₂)
    obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.1 (hxt.trans_lt hlt)
    exact hy (hδV (mem_cthickening_of_edist_le y x δ K hx (by
      rw [edist_comm]; exact hxy.le)))

/-- **Exhaustion.** `TV(f; V) ≤ sup_m TV(f; Wₘ)` for the open sets `Wₘ ⋐ V` increasing to `V`
(test fields have compact support). -/
private theorem totalVariationOn_le_iSup_openExhaust {V : Set (Rn n)} (hV : IsOpen V)
    (f : Rn n → ℝ) :
    totalVariationOn V f ≤ ⨆ m, totalVariationOn (openExhaust V m) f := by
  refine iSup₂_le fun ψ hψ => ?_
  obtain ⟨hψ1, hψc, hψV, hψn⟩ := hψ
  obtain ⟨m, hm⟩ := exists_subset_openExhaust hV hψc hψV
  have hψ' : IsTVTestField (openExhaust V m) 1 ψ := ⟨hψ1, hψc, hm, hψn⟩
  rw [setIntegral_mul_divergence_eq_integral f hψV]
  refine le_trans ?_ (le_iSup _ m)
  rw [← setIntegral_mul_divergence_eq_integral f hψ'.2.2.1]
  exact le_iSup₂ (f := fun ψ (_ : IsTVTestField (openExhaust V m) 1 ψ) ↦
    ENNReal.ofReal (∫ x in openExhaust V m, f x * divergence ψ x)) ψ hψ'

/-! ### Submodularity of the perimeter -/

private theorem abs_max_sub_max_le_add (a b a' b' : ℝ) :
    |max a b - max a' b'| ≤ |a - a'| + |b - b'| :=
  (abs_max_sub_max_le_max a b a' b').trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem abs_min_sub_min_le_add (a b a' b' : ℝ) :
    |min a b - min a' b'| ≤ |a - a'| + |b - b'| :=
  (abs_min_sub_min_le_max a b a' b').trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem indicator_union_eq_max (A B : Set (Rn n)) :
    (A ∪ B).indicator (1 : Rn n → ℝ) = fun x => max (A.indicator 1 x) (B.indicator 1 x) := by
  funext x
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

private theorem indicator_inter_eq_min (A B : Set (Rn n)) :
    (A ∩ B).indicator (1 : Rn n → ℝ) = fun x => min (A.indicator 1 x) (B.indicator 1 x) := by
  funext x
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- **Local submodularity.** If `W` is open and every closed ball of radius `δ` around a point of
`W` lies in the open set `V`, then
`P(A ∪ B; W) + P(A ∩ B; W) ≤ P(A; V) + P(B; V)`. -/
private theorem totalVariationOn_union_add_inter_le_of_closedBall {A B V W : Set (Rn n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hV : IsOpen V) (hW : IsOpen W) {δ : ℝ}
    (hδ : 0 < δ) (hWV : ∀ x ∈ W, closedBall x δ ⊆ V) :
    totalVariationOn W ((A ∪ B).indicator 1) + totalVariationOn W ((A ∩ B).indicator 1) ≤
      totalVariationOn V (A.indicator 1) + totalVariationOn V (B.indicator 1) := by
  set u : ℕ → Rn n → ℝ := fun k => mollify (mollifierBump k) (A.indicator 1) with hu_def
  set v : ℕ → Rn n → ℝ := fun k => mollify (mollifierBump k) (B.indicator 1) with hv_def
  have hAli : LocallyIntegrable (A.indicator (1 : Rn n → ℝ)) :=
    (locallyIntegrable_const (1 : ℝ)).indicator hA
  have hBli : LocallyIntegrable (B.indicator (1 : Rn n → ℝ)) :=
    (locallyIntegrable_const (1 : ℝ)).indicator hB
  have hus : ∀ k, ContDiff ℝ ∞ (u k) := fun k => contDiff_mollify _ hAli
  have hvs : ∀ k, ContDiff ℝ ∞ (v k) := fun k => contDiff_mollify _ hBli
  have hu1 : ∀ k, ContDiff ℝ 1 (u k) := fun k => (hus k).of_le (by simp)
  have hv1 : ∀ k, ContDiff ℝ 1 (v k) := fun k => (hvs k).of_le (by simp)
  have hconvA : TendstoLpLoc 1 volume W u (A.indicator 1) atTop :=
    tendstoLpLoc_mollify tendsto_mollifierBump_rOut hAli W
  have hconvB : TendstoLpLoc 1 volume W v (B.indicator 1) atTop :=
    tendstoLpLoc_mollify tendsto_mollifierBump_rOut hBli W
  have hAm : AEStronglyMeasurable (A.indicator (1 : Rn n → ℝ)) volume :=
    (measurable_one.indicator hA).aestronglyMeasurable
  have hBm : AEStronglyMeasurable (B.indicator (1 : Rn n → ℝ)) volume :=
    (measurable_one.indicator hB).aestronglyMeasurable
  have hum : ∀ k, AEStronglyMeasurable (u k) volume := fun k =>
    (hus k).continuous.aestronglyMeasurable
  have hvm : ∀ k, AEStronglyMeasurable (v k) volume := fun k =>
    (hvs k).continuous.aestronglyMeasurable
  have hmaxc : TendstoLpLoc 1 volume W (fun k x => max (u k x) (v k x))
      (fun x => max (A.indicator 1 x) (B.indicator 1 x)) atTop :=
    tendstoLpLoc_of_abs_le (F := max) continuous_max abs_max_sub_max_le_add hum hvm hAm hBm
      hconvA hconvB
  have hminc : TendstoLpLoc 1 volume W (fun k x => min (u k x) (v k x))
      (fun x => min (A.indicator 1 x) (B.indicator 1 x)) atTop :=
    tendstoLpLoc_of_abs_le (F := min) continuous_min abs_min_sub_min_le_add hum hvm hAm hBm
      hconvA hconvB
  rw [← indicator_union_eq_max] at hmaxc
  rw [← indicator_inter_eq_min] at hminc
  have hlimU : totalVariationOn W ((A ∪ B).indicator 1) ≤
      liminf (fun k => totalVariationOn W (fun x => max (u k x) (v k x))) atTop :=
    weightedTV_le_liminf (U := W) 1 (fun k x => max (u k x) (v k x)) _
      (fun k => ((hus k).continuous.max (hvs k).continuous).locallyIntegrable.locallyIntegrableOn _)
      (((locallyIntegrable_const (1 : ℝ)).indicator (hA.union hB)).locallyIntegrableOn _) hmaxc
  have hlimI : totalVariationOn W ((A ∩ B).indicator 1) ≤
      liminf (fun k => totalVariationOn W (fun x => min (u k x) (v k x))) atTop :=
    weightedTV_le_liminf (U := W) 1 (fun k x => min (u k x) (v k x)) _
      (fun k => ((hus k).continuous.min (hvs k).continuous).locallyIntegrable.locallyIntegrableOn _)
      (((locallyIntegrable_const (1 : ℝ)).indicator (hA.inter hB)).locallyIntegrableOn _) hminc
  refine add_le_of_eventually_add_le
    (a := fun k => totalVariationOn W (fun x => max (u k x) (v k x)))
    (b := fun k => totalVariationOn W (fun x => min (u k x) (v k x))) ?_ hlimU hlimI
  filter_upwards [(tendsto_order.1 (tendsto_mollifierBump_rOut (n := n))).2 δ hδ] with k hk
  have hVk : ∀ x ∈ W, closedBall x (mollifierBump k : ContDiffBump (0 : Rn n)).rOut ⊆ V :=
    fun x hx => (closedBall_subset_closedBall hk.le).trans (hWV x hx)
  have hdu : Differentiable ℝ (u k) := (hu1 k).differentiable one_ne_zero
  have hdv : Differentiable ℝ (v k) := (hv1 k).differentiable one_ne_zero
  have hmaxL : LocallyLipschitz fun x => max (u k x) (v k x) :=
    (hu1 k).locallyLipschitz.max (hv1 k).locallyLipschitz
  have hminL : LocallyLipschitz fun x => min (u k x) (v k x) :=
    (hu1 k).locallyLipschitz.min (hv1 k).locallyLipschitz
  have hmeasu : Measurable fun x => ‖fderiv ℝ (u k) x‖ₑ :=
    ((hus k).continuous_fderiv (by simp)).eNorm.measurable
  calc totalVariationOn W (fun x => max (u k x) (v k x)) +
        totalVariationOn W (fun x => min (u k x) (v k x))
      ≤ (∫⁻ x in W, ‖fderiv ℝ (fun x => max (u k x) (v k x)) x‖ₑ) +
        ∫⁻ x in W, ‖fderiv ℝ (fun x => min (u k x) (v k x)) x‖ₑ :=
        add_le_add (totalVariationOn_le_setLIntegral_enorm_fderiv hW hmaxL.locallyLipschitzOn)
          (totalVariationOn_le_setLIntegral_enorm_fderiv hW hminL.locallyLipschitzOn)
    _ ≤ ∫⁻ x in W, (‖fderiv ℝ (fun x => max (u k x) (v k x)) x‖ₑ +
        ‖fderiv ℝ (fun x => min (u k x) (v k x)) x‖ₑ) := le_lintegral_add _ _
    _ ≤ ∫⁻ x in W, (‖fderiv ℝ (u k) x‖ₑ + ‖fderiv ℝ (v k) x‖ₑ) :=
        lintegral_mono fun x => enorm_fderiv_max_add_enorm_fderiv_min_le hdu hdv x
    _ = (∫⁻ x in W, ‖fderiv ℝ (u k) x‖ₑ) + ∫⁻ x in W, ‖fderiv ℝ (v k) x‖ₑ :=
        lintegral_add_left hmeasu _
    _ ≤ _ := add_le_add
        (lintegral_norm_fderiv_mollify_indicator_le_totalVariationOn hV hA _ hW.measurableSet hVk)
        (lintegral_norm_fderiv_mollify_indicator_le_totalVariationOn hV hB _ hW.measurableSet hVk)

/-- **Submodularity of the perimeter** (AFP Ch. 3): for measurable `A`, `B` and open `V`,
`P(A ∪ B; V) + P(A ∩ B; V) ≤ P(A; V) + P(B; V)` in `ℝ≥0∞`. -/
theorem totalVariationOn_union_add_inter_le {A B V : Set (Rn n)} (hV : IsOpen V)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    totalVariationOn V ((A ∪ B).indicator 1) + totalVariationOn V ((A ∩ B).indicator 1) ≤
      totalVariationOn V (A.indicator 1) + totalVariationOn V (B.indicator 1) :=
  calc _ ≤ (⨆ m, totalVariationOn (openExhaust V m) ((A ∪ B).indicator 1)) +
        ⨆ m, totalVariationOn (openExhaust V m) ((A ∩ B).indicator 1) :=
        add_le_add (totalVariationOn_le_iSup_openExhaust hV _)
          (totalVariationOn_le_iSup_openExhaust hV _)
    _ = ⨆ m, (totalVariationOn (openExhaust V m) ((A ∪ B).indicator 1) +
        totalVariationOn (openExhaust V m) ((A ∩ B).indicator 1)) :=
        ENNReal.iSup_add_iSup_of_monotone
          (fun _ _ h => totalVariationOn_mono (openExhaust_mono V h) _)
          (fun _ _ h => totalVariationOn_mono (openExhaust_mono V h) _)
    _ ≤ _ := iSup_le fun m => totalVariationOn_union_add_inter_le_of_closedBall hA hB hV
        (isOpen_openExhaust V m) (by positivity) fun _ hx =>
          closedBall_subset_of_mem_openExhaust hx le_rfl

/-- `P(A ∪ B; V) ≤ P(A; V) + P(B; V)`. -/
theorem totalVariationOn_union_le {A B V : Set (Rn n)} (hV : IsOpen V) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    totalVariationOn V ((A ∪ B).indicator 1) ≤
      totalVariationOn V (A.indicator 1) + totalVariationOn V (B.indicator 1) :=
  le_self_add.trans (totalVariationOn_union_add_inter_le hV hA hB)

/-- `P(A ∩ B; V) ≤ P(A; V) + P(B; V)`. -/
theorem totalVariationOn_inter_le {A B V : Set (Rn n)} (hV : IsOpen V) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    totalVariationOn V ((A ∩ B).indicator 1) ≤
      totalVariationOn V (A.indicator 1) + totalVariationOn V (B.indicator 1) :=
  le_add_self.trans (totalVariationOn_union_add_inter_le hV hA hB)

/-- `P(A \ B; V) ≤ P(A; V) + P(B; V)`. -/
theorem totalVariationOn_diff_le {A B V : Set (Rn n)} (hV : IsOpen V) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    totalVariationOn V ((A \ B).indicator 1) ≤
      totalVariationOn V (A.indicator 1) + totalVariationOn V (B.indicator 1) := by
  rw [sdiff_eq]
  calc _ ≤ totalVariationOn V (A.indicator 1) + totalVariationOn V (Bᶜ.indicator 1) :=
        totalVariationOn_inter_le hV hA hB.compl
    _ = _ := by rw [totalVariationOn_indicator_compl]

/-- **Finite unions.** `P(⋃_{i∈s} Eᵢ; V) ≤ Σ_{i∈s} P(Eᵢ; V)` for measurable `Eᵢ`, open `V`. -/
theorem totalVariationOn_biUnion_le {ι : Type*} (s : Finset ι) {E : ι → Set (Rn n)} {V : Set (Rn n)}
    (hV : IsOpen V) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    totalVariationOn V ((⋃ i ∈ s, E i).indicator 1) ≤
      ∑ i ∈ s, totalVariationOn V ((E i).indicator 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [totalVariationOn, weightedTV]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    refine (totalVariationOn_union_le hV (hE a (by simp)) (s.measurableSet_biUnion fun i hi =>
      hE i (by simp [hi]))).trans (add_le_add le_rfl (ih fun i hi => hE i (by simp [hi])))

/-- **Finite unions of intersections** (for the gluing of partitions):
`P(⋃_{i∈s} (Eᵢ ∩ Fᵢ); V) ≤ Σ_{i∈s} (P(Eᵢ; V) + P(Fᵢ; V))`. -/
theorem totalVariationOn_biUnion_inter_le {ι : Type*} (s : Finset ι) {E F : ι → Set (Rn n)}
    {V : Set (Rn n)} (hV : IsOpen V) (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hF : ∀ i ∈ s, MeasurableSet (F i)) :
    totalVariationOn V ((⋃ i ∈ s, (E i ∩ F i)).indicator 1) ≤
      ∑ i ∈ s, (totalVariationOn V ((E i).indicator 1) +
        totalVariationOn V ((F i).indicator 1)) :=
  (totalVariationOn_biUnion_le s hV fun i hi => (hE i hi).inter (hF i hi)).trans
    (Finset.sum_le_sum fun i hi => totalVariationOn_inter_le hV (hE i hi) (hF i hi))

end GMTFoundations
