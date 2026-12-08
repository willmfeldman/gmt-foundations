/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.JumpStructure

/-!
# Essential boundaries of bands

For `u : ℝⁿ → ℝ` and reals `s`, `t`, the *band* `{s ≤ u < t}` is the difference of the superlevel
sets `{u ≥ s}` and `{u ≥ t}`. This file locates its essential boundary, up to an
`ℋ^{n-1}`-null set, in terms of the superlevel sets off the jump set `S_u` and of the jump points
whose one-sided values lie in `[s, t]`; the inclusion holds only up to an `ℋ^{n-1}`-null set,
because it needs approximate jump points, which exist `ℋ^{n-1}`-a.e. on `S_u` (AFP Ch. 4) but
not everywhere. For bands with separated ranges the common essential boundary lies in `S_u`
everywhere.

## Main results

* `essentialBoundary_band_subset`: `∂ᵉ{s ≤ u < t} ⊆ ∂ᵉ{u ≥ s} ∪ ∂ᵉ{u ≥ t}` everywhere
  (a.e.-measurable `u`).
* `IsHalfSpaceLevelPoint.hasDensity_band_zero_of_notMem_Icc`: at a half-space level point of
  `S_u` (`FreeDiscontinuity/JumpStructure.lean`) where neither `u^∨(x)` nor `u^∧(x)` lies in
  `[s, t]`, the band has density `0`.
* `essentialBoundary_band_subset_ae` (**band inclusion**): if `u` has a good
  level set in `Ω`, then for `ℋ^{n-1}`-a.e. `x ∈ Ω ∩ ∂ᵉ{s ≤ u < t}`, either `x ∉ S_u` and
  `x ∈ ∂ᵉ{u ≥ s} ∪ ∂ᵉ{u ≥ t}`, or `x ∈ S_u` and `u^∨(x) ∈ [s, t]` or `u^∧(x) ∈ [s, t]`.
  Set forms: `hausdorffN_essentialBoundary_band_diff_eq_zero`,
  `hausdorffN_inter_essentialBoundary_band_le`.
* `essentialBoundary_band_inter_subset_jumpSet`: bands with separated
  ranges `[a, b)`, `[c, d)`, `b < c`, have `∂ᵉA ∩ ∂ᵉB ⊆ S_u` everywhere, with `u^∧ ≤ b`,
  `c ≤ u^∨` there.

The closed interval `[s, t]` cannot be replaced by `[s, t)`: if `u^∨(x) = t`, the values of `u`
on the side `H_ν` may approach `t` from below, inside the band.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.78, Thm 4.34.
-/

@[expose] public section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {u : Rn n → ℝ} {x : Rn n} {s t : ℝ}

/-! ### Pointwise statements -/

/-- The band `{s ≤ u < t}` is the difference `{u ≥ s} \ {u ≥ t}`. -/
theorem setOf_band_eq_diff (u : Rn n → ℝ) (s t : ℝ) :
    {y | s ≤ u y ∧ u y < t} = {y | s ≤ u y} \ {y | t ≤ u y} := by
  ext y
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]

/-- **Off the jump set** (everywhere): `∂ᵉ{s ≤ u < t} ⊆ ∂ᵉ{u ≥ s} ∪ ∂ᵉ{u ≥ t}` for a.e.-measurable
`u`. -/
theorem essentialBoundary_band_subset (hu : AEMeasurable u volume) (s t : ℝ) :
    essentialBoundary {y | s ≤ u y ∧ u y < t} ⊆
      essentialBoundary {y | s ≤ u y} ∪ essentialBoundary {y | t ≤ u y} := by
  rw [setOf_band_eq_diff]
  exact essentialBoundary_diff_subset (nullMeasurableSet_le aemeasurable_const hu)
    (nullMeasurableSet_le aemeasurable_const hu)

/-- If `t < u^∧(x)`, the band `{s ≤ u < t}` has density `0` at `x`. -/
theorem hasDensity_band_zero_of_lt_apLiminf (h : (t : EReal) < apLiminf u x) :
    HasDensity {y | s ≤ u y ∧ u y < t} x 0 :=
  (hasDensity_setOf_lt_of_lt_apLiminf h).zero_of_subset fun _ hy => hy.2

/-- If `u^∨(x) < s`, the band `{s ≤ u < t}` has density `0` at `x`. -/
theorem hasDensity_band_zero_of_apLimsup_lt (h : apLimsup u x < s) :
    HasDensity {y | s ≤ u y ∧ u y < t} x 0 := by
  obtain ⟨σ, hσs, hσ⟩ := apLimsup_lt_iff.1 h
  exact hσ.zero_of_subset fun y hy =>
    show σ < u y from (EReal.coe_lt_coe_iff.1 hσs).trans_le hy.1

namespace IsHalfSpaceLevelPoint

variable {ν : Rn n}

/-- At a half-space level point, a band whose range lies strictly inside `(u^∧(x), u^∨(x))` up to
its endpoints — `u^∧(x) < s` and `t < u^∨(x)` — has density `0`: it is squeezed between two
superlevel sets, both close to the same half-space. -/
theorem hasDensity_band_zero (h : IsHalfSpaceLevelPoint u x ν) (hs : apLiminf u x < s)
    (ht : (t : EReal) < apLimsup u x) : HasDensity {y | s ≤ u y ∧ u y < t} x 0 := by
  by_cases hst : s ≤ t
  · obtain ⟨t₁, h₁, h₁s⟩ := EReal.lt_iff_exists_real_btwn.1 hs
    have h₁s' : t₁ < s := EReal.coe_lt_coe_iff.1 h₁s
    have k₁ := h.2 t₁ h₁ (EReal.coe_lt_coe_iff.2 (h₁s'.trans_le hst) |>.trans ht)
    have k₂ := h.2 t (hs.trans_le (EReal.coe_le_coe_iff.2 hst)) ht
    refine (k₁.zero_union k₂).zero_of_subset fun y hy => ?_
    obtain ⟨hys, hyt⟩ := hy
    by_cases hyH : y ∈ {y | ⟪y - x, ν⟫ < 0}
    · exact Or.inr (Set.mem_symmDiff.2 (Or.inr ⟨hyH, fun (h' : t < u y) => by linarith⟩))
    · exact Or.inl (Set.mem_symmDiff.2 (Or.inl ⟨show t₁ < u y by linarith, hyH⟩))
  · exact hasDensity_empty.zero_of_subset fun y hy => by
      have := hy.1.trans_lt hy.2
      exact hst this.le

/-- **Bands at half-space level points.** At a half-space level point `x ∈ S_u` with
`u^∨(x) ∉ [s, t]` and `u^∧(x) ∉ [s, t]`, the band `{s ≤ u < t}` has density `0`; in particular
`x ∉ ∂ᵉ{s ≤ u < t}`. -/
theorem hasDensity_band_zero_of_notMem_Icc (h : IsHalfSpaceLevelPoint u x ν)
    (hsup : apLimsup u x ∉ Icc (s : EReal) t) (hinf : apLiminf u x ∉ Icc (s : EReal) t) :
    HasDensity {y | s ≤ u y ∧ u y < t} x 0 := by
  by_cases h₁ : (t : EReal) < apLiminf u x
  · exact hasDensity_band_zero_of_lt_apLiminf h₁
  by_cases h₂ : apLimsup u x < s
  · exact hasDensity_band_zero_of_apLimsup_lt h₂
  rw [not_lt] at h₁ h₂
  have hs : apLiminf u x < s := lt_of_not_ge fun h' => hinf ⟨h', h₁⟩
  have ht : (t : EReal) < apLimsup u x := lt_of_not_ge fun h' => hsup ⟨h₂, h'⟩
  exact h.hasDensity_band_zero hs ht

end IsHalfSpaceLevelPoint

/-! ### The band inclusion -/

/-- **Band inclusion** (up to an `ℋ^{n-1}`-null set). Let `n ≥ 2`, `Ω` open, `u` a.e.-measurable
with a good level set in `Ω`. For `ℋ^{n-1}`-a.e. `x ∈ Ω ∩ ∂ᵉ{s ≤ u < t}`:
either `x ∉ S_u` and `x ∈ ∂ᵉ{u ≥ s} ∪ ∂ᵉ{u ≥ t}`, or `x ∈ S_u` and `u^∨(x) ∈ [s, t]` or
`u^∧(x) ∈ [s, t]`. No finiteness of `u^∨`, `u^∧` and no order between `s` and `t` is assumed. -/
theorem essentialBoundary_band_subset_ae (hn : 2 ≤ n) {Ω : Set (Rn n)} {T : Set ℝ}
    (hΩ : IsOpen Ω) (hu : AEMeasurable u volume) (hT : GoodLevelSet Ω u T) (s t : ℝ) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ Ω → x ∈ essentialBoundary {y | s ≤ u y ∧ u y < t} →
      (x ∉ jumpSet u ∧ x ∈ essentialBoundary {y | s ≤ u y} ∪ essentialBoundary {y | t ≤ u y}) ∨
        (x ∈ jumpSet u ∧
          (apLimsup u x ∈ Icc (s : EReal) t ∨ apLiminf u x ∈ Icc (s : EReal) t)) := by
  filter_upwards [hT.ae_exists_isHalfSpaceLevelPoint hn hΩ] with x hx hxΩ hxG
  by_cases hS : x ∈ jumpSet u
  · refine Or.inr ⟨hS, ?_⟩
    by_contra hc
    rw [not_or] at hc
    obtain ⟨ν, hν⟩ := hx hxΩ hS
    exact hxG.1 (hν.hasDensity_band_zero_of_notMem_Icc hc.1 hc.2)
  · exact Or.inl ⟨hS, essentialBoundary_band_subset hu s t hxG⟩

/-- The exceptional set on the right-hand side of the band inclusion: the points of `Ω ∩ S_u`
where `u^∨` or `u^∧` lies in `[s, t]`. -/
def jumpSetBandPart (Ω : Set (Rn n)) (u : Rn n → ℝ) (s t : ℝ) : Set (Rn n) :=
  {x | x ∈ Ω ∧ x ∈ jumpSet u ∧
    (apLimsup u x ∈ Icc (s : EReal) t ∨ apLiminf u x ∈ Icc (s : EReal) t)}

/-- **Band inclusion, set form.** Up to an `ℋ^{n-1}`-null set,
`Ω ∩ ∂ᵉ{s ≤ u < t} ⊆ (Ω ∩ (∂ᵉ{u ≥ s} ∪ ∂ᵉ{u ≥ t}) \ S_u) ∪ {x ∈ Ω ∩ S_u | u^∨ or u^∧ ∈ [s, t]}`. -/
theorem hausdorffN_essentialBoundary_band_diff_eq_zero (hn : 2 ≤ n) {Ω : Set (Rn n)} {T : Set ℝ}
    (hΩ : IsOpen Ω) (hu : AEMeasurable u volume) (hT : GoodLevelSet Ω u T) (s t : ℝ) :
    hausdorffN n (n - 1) ((Ω ∩ essentialBoundary {y | s ≤ u y ∧ u y < t}) \
      (((Ω ∩ (essentialBoundary {y | s ≤ u y} ∪ essentialBoundary {y | t ≤ u y})) \ jumpSet u) ∪
        jumpSetBandPart Ω u s t)) = 0 := by
  have h := essentialBoundary_band_subset_ae hn hΩ hu hT s t
  rw [ae_iff] at h
  refine measure_mono_null (fun x hx => ?_) h
  obtain ⟨⟨hxΩ, hxG⟩, hxR⟩ := hx
  simp only [mem_ofPred_eq, not_imp]
  refine ⟨hxΩ, hxG, fun hc => hxR ?_⟩
  rcases hc with ⟨hS, hB⟩ | ⟨hS, hI⟩
  · exact Or.inl ⟨⟨hxΩ, hB⟩, hS⟩
  · exact Or.inr ⟨hxΩ, hS, hI⟩

/-- **Band inclusion, measure form** (a perimeter bound for bands):
`ℋ^{n-1}(Ω ∩ ∂ᵉ{s ≤ u < t}) ≤ ℋ^{n-1}(Ω ∩ (∂ᵉ{u ≥ s} ∪ ∂ᵉ{u ≥ t}) \ S_u)
  + ℋ^{n-1}({x ∈ Ω ∩ S_u | u^∨(x) ∈ [s, t] ∨ u^∧(x) ∈ [s, t]})`. -/
theorem hausdorffN_inter_essentialBoundary_band_le (hn : 2 ≤ n) {Ω : Set (Rn n)} {T : Set ℝ}
    (hΩ : IsOpen Ω) (hu : AEMeasurable u volume) (hT : GoodLevelSet Ω u T) (s t : ℝ) :
    hausdorffN n (n - 1) (Ω ∩ essentialBoundary {y | s ≤ u y ∧ u y < t}) ≤
      hausdorffN n (n - 1)
          ((Ω ∩ (essentialBoundary {y | s ≤ u y} ∪ essentialBoundary {y | t ≤ u y})) \ jumpSet u) +
        hausdorffN n (n - 1) (jumpSetBandPart Ω u s t) := by
  set A := Ω ∩ essentialBoundary {y | s ≤ u y ∧ u y < t}
  set R := ((Ω ∩ (essentialBoundary {y | s ≤ u y} ∪ essentialBoundary {y | t ≤ u y})) \
    jumpSet u) ∪ jumpSetBandPart Ω u s t
  calc hausdorffN n (n - 1) A ≤ hausdorffN n (n - 1) (A \ R) + hausdorffN n (n - 1) R :=
        (measure_mono (fun x hx => by
          by_cases hxR : x ∈ R
          · exact Or.inr hxR
          · exact Or.inl ⟨hx, hxR⟩)).trans (measure_union_le _ _)
    _ = hausdorffN n (n - 1) R := by
        rw [hausdorffN_essentialBoundary_band_diff_eq_zero hn hΩ hu hT s t, zero_add]
    _ ≤ _ := measure_union_le _ _

/-! ### Separated bands -/

/-- **Sets with separated ranges**: if `A ⊆ {u < b}` and
`B ⊆ {u ≥ c}` with `b < c`, then `∂ᵉA ∩ ∂ᵉB ⊆ S_u`, with `u^∧ ≤ b` and `c ≤ u^∨` there
(everywhere, not only a.e.). -/
theorem essentialBoundary_inter_subset_jumpSet_of_subset {A B : Set (Rn n)} {b c : ℝ}
    (hA : A ⊆ {y | u y < b}) (hB : B ⊆ {y | c ≤ u y}) (hbc : b < c) :
    essentialBoundary A ∩ essentialBoundary B ⊆
      jumpSet u ∩ {x | apLiminf u x ≤ b ∧ (c : EReal) ≤ apLimsup u x} := by
  rintro x ⟨hxA, hxB⟩
  obtain ⟨h1, h2, h3⟩ := mem_jumpSet_of_mem_essentialBoundary_sep (u := u)
    (ae_of_all _ fun y hy => hA hy) (ae_of_all _ fun y hy => hB hy) hbc hxA hxB
  exact ⟨h3, h1, h2⟩

/-- **Separated bands**: for bands
`{a ≤ u < b}` and `{c ≤ u < d}` with `b < c`, the common essential boundary lies in `S_u`, with
`u^∧ ≤ b` and `c ≤ u^∨` there. -/
theorem essentialBoundary_band_inter_subset_jumpSet {a b c d : ℝ} (hbc : b < c) :
    essentialBoundary {y | a ≤ u y ∧ u y < b} ∩ essentialBoundary {y | c ≤ u y ∧ u y < d} ⊆
      jumpSet u ∩ {x | apLiminf u x ≤ b ∧ (c : EReal) ≤ apLimsup u x} :=
  essentialBoundary_inter_subset_jumpSet_of_subset (fun _ hy => hy.2) (fun _ hy => hy.1) hbc

end GMTFoundations
