/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.ApproxLimitCalculus
public import GMTFoundations.Perimeter.SetOps
public import GMTFoundations.Perimeter.HalfSpace
public import GMTFoundations.BV.GoodLevels

/-!
# Jump structure from level sets

Let `n ≥ 2`, `Ω ⊆ ℝⁿ` open and `u : ℝⁿ → ℝ`. Write `E_t = {u > t}`. This file relates the
approximate discontinuity set `S_u = jumpSet u` to the essential boundaries of the
superlevel sets `E_t`, for functions whose superlevel sets have locally finite perimeter at a
countable dense set `T` of levels (`GoodLevelSet Ω u T`; for `u` of locally bounded variation this
holds by the coarea formula, `exists_goodLevelSet`).

## Main results

Pure statements (every `u`):

* `le_apLimsup_of_mem_essentialBoundary`, `apLiminf_le_of_mem_essentialBoundary`: if
  `x ∈ ∂ᵉE_t` then `u^∧(x) ≤ t ≤ u^∨(x)`; hence
  `apLimsup_eq_of_mem_essentialBoundary_of_notMem_jumpSet` (off `S_u`, `x ∈ ∂ᵉE_t` forces
  `ũ(x) = t`) and `notMem_essentialBoundary_of_apLimsup_lt`,
  `notMem_essentialBoundary_of_lt_apLiminf`.
* `mem_essentialBoundary_of_apLiminf_lt_lt_apLimsup`: if `u^∧(x) < t < u^∨(x)` (and `E_t` is
  null-measurable) then `x ∈ ∂ᵉE_t`.

With a good level set `T`:

* `GoodLevelSet.inter_jumpSet_subset`: `Ω ∩ S_u ⊆ ⋃_{τ ∈ T} Ω ∩ ∂ᵉE_τ`.
* `hausdorffN_inter_jumpSet_inter_le`: `ℋ^{n-1}(Ω ∩ S_u ∩ {u^∧ < t < u^∨}) ≤ ℋ^{n-1}(Ω ∩ ∂ᵉE_t)`.
* `GoodLevelSet.ae_mem_reducedBoundary_superlevel`: for `ℋ^{n-1}`-a.e. `x ∈ Ω`, `x ∈ ∂*E_τ` for
  every `τ ∈ T ∩ (u^∧(x), u^∨(x))`.
* `GoodLevelSet.ae_exists_isHalfSpaceLevelPoint`: for `ℋ^{n-1}`-a.e. `x ∈ Ω ∩ S_u` there is one
  unit `ν` with `{u > t}` close in density to `H_ν = {⟪y - x, ν⟫ < 0}` for **every** real `t`
  strictly between `u^∧(x)` and `u^∨(x)` (`IsHalfSpaceLevelPoint u x ν`; infinite limits allowed).
* `IsHalfSpaceLevelPoint.hasDensity_lt_inter_neg`, `.hasDensity_gt_inter_pos`: one-sided limits
  `u → u^∨` on `H_ν`, `u → u^∧` on the other side, in density (also for infinite values);
  `IsHalfSpaceLevelPoint.isApproxJumpPoint`, `GoodLevelSet.ae_isApproxJumpPoint`: `ℋ^{n-1}`-a.e.
  point of `Ω ∩ S_u` with finite approximate limits is an approximate jump point with values
  `u^∨(x) > u^∧(x)`.
* `IsApproxJumpPoint.apLimsup_eq`, `IsApproxJumpPoint.apLiminf_eq`: conversely, the values of an
  approximate jump point are `u^∨`, `u^∧`.
* `GoodLevelSet.isCountablyRectifiable_jumpSet`: `Ω ∩ S_u` is countably `ℋ^{n-1}`-rectifiable.
* `exists_countable_dense_goodLevels`, `exists_goodLevelSet`: countable dense sets of good levels.

Half-space comparison (pure density calculus):

* `volume_halfSpace_diff_inter_ball_comm`: two half-spaces through `x` differ by wedges of equal
  volume in every ball centred at `x`; hence `hasDensity_symmDiff_halfSpace_of_subset` (nested
  sets close to half-spaces are close to the same half-space) and
  `eq_normal_of_superlevel_nested` (their normals agree).

## Implementation notes

Instead of fixing one normal per level and then identifying them, the normal `ν` of one level
`τ₀ ∈ T` is used for all levels, because nested sets close to two half-spaces make the half-spaces
close to each other (equal wedge volumes), and every real level between `u^∧` and `u^∨` is
sandwiched between two levels of `T`. This yields the statement for all real levels at once.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.78, Thm 4.34.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, 2015, Thm 5.13, Lemma 5.5.
* H. Federer, *Geometric Measure Theory*, Springer, 1969, 4.5.9.
-/

@[expose] public section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {u : Rn n → ℝ} {x : Rn n}

/-! ### Densities of complements -/

/-- If the complement of `E` has density `0` at `x` then `E` has density `1` at `x`. No
measurability of `E` is needed (the converse needs it, `hasDensity_compl_zero_iff`). -/
theorem HasDensity.one_of_compl_zero {E : Set (Rn n)} (h : HasDensity Eᶜ x 0) :
    HasDensity E x 1 := by
  have hm : NullMeasurableSet (toMeasurable volume Eᶜ)ᶜ volume :=
    (measurableSet_toMeasurable _ _).compl.nullMeasurableSet
  have hF : HasDensity (toMeasurable volume Eᶜ)ᶜ x 1 := by
    rw [← hasDensity_compl_zero_iff hm, compl_compl]
    exact hasDensity_toMeasurable_iff.2 h
  refine hF.mono_one fun y hy => ?_
  by_contra hyE
  exact hy (subset_toMeasurable _ _ hyE)

/-! ### Level boundaries and the approximate limits (pure) -/

section Pure

variable {t : ℝ}

/-- If `x ∈ ∂ᵉ{u > t}` then `t ≤ u^∨(x)`. -/
theorem le_apLimsup_of_mem_essentialBoundary (hx : x ∈ essentialBoundary {y | t < u y}) :
    (t : EReal) ≤ apLimsup u x := by
  by_contra h
  obtain ⟨s, hst, hs⟩ := apLimsup_lt_iff.1 (not_le.1 h)
  exact hx.1 (hs.zero_of_subset fun y (hy : t < u y) =>
    show s < u y from (EReal.coe_lt_coe_iff.1 hst).trans hy)

/-- If `x ∈ ∂ᵉ{u > t}` then `u^∧(x) ≤ t`. -/
theorem apLiminf_le_of_mem_essentialBoundary (hx : x ∈ essentialBoundary {y | t < u y}) :
    apLiminf u x ≤ t := by
  by_contra h
  obtain ⟨s, hts, hs⟩ := lt_apLiminf_iff.1 (not_le.1 h)
  refine hx.2 (HasDensity.one_of_compl_zero (hs.zero_of_subset fun y hy => ?_))
  have hy : ¬ t < u y := hy
  exact show u y < s from (not_lt.1 hy).trans_lt (EReal.coe_lt_coe_iff.1 hts)

/-- Above the approximate upper limit, `x` is not in the essential boundary of `{u > t}`
(`{u > t}` has density `0` there). -/
theorem notMem_essentialBoundary_of_apLimsup_lt (h : apLimsup u x < t) :
    x ∉ essentialBoundary {y | t < u y} := fun hx =>
  (le_apLimsup_of_mem_essentialBoundary hx).not_gt h

/-- Below the approximate lower limit, `x` is not in the essential boundary of `{u > t}`
(`{u > t}` has density `1` there). -/
theorem notMem_essentialBoundary_of_lt_apLiminf (h : (t : EReal) < apLiminf u x) :
    x ∉ essentialBoundary {y | t < u y} := fun hx =>
  (apLiminf_le_of_mem_essentialBoundary hx).not_gt h

/-- **Off the jump set, level boundaries see the approximate limit.** If `x ∉ S_u` and
`x ∈ ∂ᵉ{u > t}` then `u^∨(x) = u^∧(x) = t`. -/
theorem apLimsup_eq_of_mem_essentialBoundary_of_notMem_jumpSet
    (hx : x ∈ essentialBoundary {y | t < u y}) (hS : x ∉ jumpSet u) :
    apLimsup u x = t ∧ apLiminf u x = t := by
  have h1 := le_apLimsup_of_mem_essentialBoundary hx
  have h2 := apLiminf_le_of_mem_essentialBoundary hx
  have h3 : apLimsup u x ≤ apLiminf u x := not_lt.1 hS
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩

/-- **Levels strictly between the approximate limits** (AFP Ch. 3, first step). If
`u^∧(x) < t < u^∨(x)` and `{u > t}` is null-measurable then `x ∈ ∂ᵉ{u > t}`. -/
theorem mem_essentialBoundary_of_apLiminf_lt_lt_apLimsup
    (hE : NullMeasurableSet {y | t < u y} volume) (h1 : apLiminf u x < t)
    (h2 : (t : EReal) < apLimsup u x) : x ∈ essentialBoundary {y | t < u y} := by
  obtain ⟨s, hts, hs⟩ := lt_apLimsup_iff.1 h2
  obtain ⟨s', hs't, hs'⟩ := apLiminf_lt_iff.1 h1
  refine ⟨fun h0 => hs (h0.zero_of_subset fun y (hy : s < u y) =>
    show t < u y from (EReal.coe_lt_coe_iff.1 hts).trans hy), fun h1' => hs' ?_⟩
  refine ((hasDensity_compl_zero_iff hE).2 h1').zero_of_subset fun y (hy : u y < s') => ?_
  exact lt_asymm (hy.trans (EReal.coe_lt_coe_iff.1 hs't))

/-- A dense set of reals meets every nonempty open interval of `EReal`. -/
theorem exists_mem_dense_between {T : Set ℝ} (hT : Dense T) {a b : EReal} (h : a < b) :
    ∃ τ ∈ T, a < τ ∧ (τ : EReal) < b := by
  obtain ⟨r₁, h₁, h₁'⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨r₂, h₂, h₂'⟩ := EReal.lt_iff_exists_real_btwn.1 h₁'
  obtain ⟨τ, hτT, hτ₁, hτ₂⟩ := hT.exists_between (EReal.coe_lt_coe_iff.1 h₂)
  exact ⟨τ, hτT, h₁.trans (EReal.coe_lt_coe_iff.2 hτ₁), (EReal.coe_lt_coe_iff.2 hτ₂).trans h₂'⟩

/-- **The jump set lies in the level boundaries.** If `T` is dense and every `{u > τ}`, `τ ∈ T`,
is null-measurable, then `S_u ⊆ ⋃_{τ ∈ T} ∂ᵉ{u > τ}`. -/
theorem jumpSet_subset_biUnion_essentialBoundary {T : Set ℝ} (hT : Dense T)
    (hTm : ∀ τ ∈ T, NullMeasurableSet {y | τ < u y} volume) :
    jumpSet u ⊆ ⋃ τ ∈ T, essentialBoundary {y | τ < u y} := by
  intro x hx
  obtain ⟨τ, hτT, h1, h2⟩ := exists_mem_dense_between hT hx
  exact mem_biUnion hτT (mem_essentialBoundary_of_apLiminf_lt_lt_apLimsup (hTm τ hτT) h1 h2)

/-- **Bound**: `ℋ^{n-1}(Ω ∩ S_u ∩ {u^∧ < t < u^∨}) ≤ ℋ^{n-1}(Ω ∩ ∂ᵉ{u > t})`. -/
theorem hausdorffN_inter_jumpSet_inter_le {Ω : Set (Rn n)}
    (hE : NullMeasurableSet {y | t < u y} volume) :
    hausdorffN n (n - 1) (Ω ∩ jumpSet u ∩ {x | apLiminf u x < t ∧ (t : EReal) < apLimsup u x}) ≤
      hausdorffN n (n - 1) (Ω ∩ essentialBoundary {y | t < u y}) :=
  measure_mono fun _ hx =>
    ⟨hx.1.1, mem_essentialBoundary_of_apLiminf_lt_lt_apLimsup hE hx.2.1 hx.2.2⟩

end Pure

/-! ### Good level sets -/

/-- A **good level set** for `u` in `Ω`: a countable dense set `T ⊆ ℝ` of levels `τ` at which the
superlevel set `{u > τ}` is measurable and has locally finite perimeter in `Ω`. For `u` with
locally finite variation in `Ω` such sets exist (`exists_goodLevelSet`); for `GSBV` functions the
truncations provide them (`IsGSBV.exists_goodLevelSet`). -/
structure GoodLevelSet (Ω : Set (Rn n)) (u : Rn n → ℝ) (T : Set ℝ) : Prop where
  /-- `T` is countable. -/
  countable : T.Countable
  /-- `T` is dense in `ℝ`. -/
  dense : Dense T
  /-- The superlevel sets at the levels of `T` are measurable. -/
  measurableSet : ∀ τ ∈ T, MeasurableSet {y | τ < u y}
  /-- The superlevel sets at the levels of `T` have locally finite perimeter in `Ω`. -/
  hasLocallyFinitePerimeter : ∀ τ ∈ T, HasLocallyFinitePerimeter Ω {y | τ < u y}

/-- **Countable dense sets of good levels.** If almost every level has a property `P`, some
countable dense set of levels has it. -/
theorem exists_countable_dense_goodLevels {P : ℝ → Prop} (h : ∀ᵐ t : ℝ, P t) :
    ∃ T : Set ℝ, T.Countable ∧ Dense T ∧ ∀ t ∈ T, P t := by
  obtain ⟨T, hTs, hTc, hTd⟩ := (Measure.dense_of_ae h).exists_countable_dense_subset
  exact ⟨T, hTc, hTd, hTs⟩

/-- **Good level sets for functions of locally bounded variation.** If `u` is measurable, locally
integrable on the open set `Ω` and `TV(u; V) < ∞` for every open `V ⋐ Ω`, then `u` has a good
level set `T` in `Ω`, which may moreover be chosen of good levels in the sense of `GoodLevel`
(`|Ω ∩ {u = τ}| = 0`). -/
theorem exists_goodLevelSet {Ω : Set (Rn n)} (hΩ : IsOpen Ω) (hum : Measurable u)
    (hu : LocallyIntegrableOn u Ω)
    (hBV : ∀ V : Set (Rn n), IsOpen V → CompactlyContained V Ω → totalVariationOn V u ≠ ⊤) :
    ∃ T : Set ℝ, GoodLevelSet Ω u T ∧ ∀ τ ∈ T, GoodLevel Ω u τ := by
  obtain ⟨T, hTc, hTd, hT⟩ := exists_countable_dense_goodLevels
    ((ae_goodLevel hΩ hum hu hBV).and (ae_hasLocallyFinitePerimeter_superlevel hΩ hum hu hBV))
  exact ⟨T, ⟨hTc, hTd, fun τ _ => measurableSet_lt measurable_const hum,
    fun τ hτ => (hT τ hτ).2⟩, fun τ hτ => (hT τ hτ).1⟩

namespace GoodLevelSet

variable {Ω : Set (Rn n)} {T : Set ℝ}

/-- **The jump set lies in the level boundaries**:
`Ω ∩ S_u ⊆ ⋃_{τ ∈ T} Ω ∩ ∂ᵉ{u > τ}`. -/
theorem inter_jumpSet_subset (hT : GoodLevelSet Ω u T) :
    Ω ∩ jumpSet u ⊆ ⋃ τ ∈ T, Ω ∩ essentialBoundary {y | τ < u y} := by
  rintro x ⟨hxΩ, hx⟩
  have := jumpSet_subset_biUnion_essentialBoundary hT.dense
    (fun τ hτ => (hT.measurableSet τ hτ).nullMeasurableSet) hx
  simp only [mem_iUnion] at this ⊢
  obtain ⟨τ, hτ, h⟩ := this
  exact ⟨τ, hτ, hxΩ, h⟩

/-- **Reduced boundaries a.e.**. For `ℋ^{n-1}`-a.e. `x ∈ Ω`, `x` lies in the
reduced boundary `∂*{u > τ}` for every `τ ∈ T` strictly between `u^∧(x)` and `u^∨(x)`. -/
theorem ae_mem_reducedBoundary_superlevel (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hT : GoodLevelSet Ω u T) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ Ω → ∀ τ ∈ T, apLiminf u x < τ → (τ : EReal) < apLimsup u x →
      x ∈ reducedBoundary Ω {y | τ < u y} := by
  have hnull : hausdorffN n (n - 1) (⋃ τ ∈ T,
      (Ω ∩ essentialBoundary {y | τ < u y}) \ reducedBoundary Ω {y | τ < u y}) = 0 :=
    (measure_biUnion_null_iff hT.countable).2 fun τ hτ =>
      (HasLocallyFinitePerimeter.rectifiable_essentialBoundary hn hΩ (hT.measurableSet τ hτ)
        (hT.hasLocallyFinitePerimeter τ hτ)).2.1
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hnull
  simp only [mem_ofPred_eq, not_imp, not_forall] at hx
  obtain ⟨hxΩ, τ, hτ, h1, h2, hxr⟩ := hx
  exact mem_biUnion hτ ⟨⟨hxΩ, mem_essentialBoundary_of_apLiminf_lt_lt_apLimsup
    (hT.measurableSet τ hτ).nullMeasurableSet h1 h2⟩, hxr⟩

end GoodLevelSet

/-! ### Half-space comparison -/

section HalfSpace

private theorem measurableSet_halfSpace_lt (x v : Rn n) :
    MeasurableSet {y : Rn n | ⟪y - x, v⟫ < 0} :=
  measurableSet_lt ((continuous_id.sub continuous_const).inner continuous_const).measurable
    measurable_const

/-- **Two half-spaces through `x` differ by wedges of equal volume** in every ball centred at `x`:
`|(H_v \ H_w) ∩ B_r(x)| = |(H_w \ H_v) ∩ B_r(x)|`, since both half-spaces have half the volume
of the ball. -/
theorem volume_halfSpace_diff_inter_ball_comm {v w : Rn n} (hv : v ≠ 0) (hw : w ≠ 0)
    (x : Rn n) (r : ℝ) :
    volume (({y | ⟪y - x, v⟫ < 0} \ {y | ⟪y - x, w⟫ < 0}) ∩ ball x r) =
      volume (({y | ⟪y - x, w⟫ < 0} \ {y | ⟪y - x, v⟫ < 0}) ∩ ball x r) := by
  set Hv := {y : Rn n | ⟪y - x, v⟫ < 0}
  set Hw := {y : Rn n | ⟪y - x, w⟫ < 0}
  have h1 : volume (Hv ∩ ball x r ∩ Hw) + volume ((Hv ∩ ball x r) \ Hw) =
      volume (ball x r) / 2 := by
    rw [measure_inter_add_sdiff _ (measurableSet_halfSpace_lt x w), volume_halfSpace_inter_ball hv]
  have h2 : volume (Hw ∩ ball x r ∩ Hv) + volume ((Hw ∩ ball x r) \ Hv) =
      volume (ball x r) / 2 := by
    rw [measure_inter_add_sdiff _ (measurableSet_halfSpace_lt x v), volume_halfSpace_inter_ball hw]
  have e1 : Hv ∩ ball x r ∩ Hw = Hw ∩ ball x r ∩ Hv := by
    ext y; simp only [mem_inter_iff]; tauto
  have e2 : (Hv ∩ ball x r) \ Hw = (Hv \ Hw) ∩ ball x r := by
    ext y; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
  have e3 : (Hw ∩ ball x r) \ Hv = (Hw \ Hv) ∩ ball x r := by
    ext y; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
  rw [e1, e2] at h1
  rw [e3] at h2
  have hfin : volume (Hw ∩ ball x r ∩ Hv) ≠ ∞ :=
    measure_ne_top_of_subset (inter_subset_left.trans inter_subset_right) measure_ball_lt_top.ne
  exact (ENNReal.add_right_inj hfin).1 (h1.trans h2.symm)

/-- If `H_w \ H_v` has density `0` at `x` then so does `H_v Δ H_w` (`v, w ≠ 0`). -/
theorem hasDensity_symmDiff_halfSpace_of_diff {v w : Rn n} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : HasDensity ({y | ⟪y - x, w⟫ < 0} \ {y | ⟪y - x, v⟫ < 0}) x 0) :
    HasDensity (symmDiff {y | ⟪y - x, v⟫ < 0} {y | ⟪y - x, w⟫ < 0}) x 0 := by
  have h' : HasDensity ({y | ⟪y - x, v⟫ < 0} \ {y | ⟪y - x, w⟫ < 0}) x 0 :=
    h.zero_mono (Eventually.of_forall fun r =>
      (volume_halfSpace_diff_inter_ball_comm hv hw x r).le)
  rw [Set.symmDiff_def]
  exact h'.zero_union h

/-- **Nested sets close to half-spaces have the same half-space.** If `E' ⊆ E`, and `E Δ H_v`,
`E' Δ H_w` have density `0` at `x`, then so does `H_v Δ H_w`. -/
theorem hasDensity_symmDiff_halfSpace_of_subset {E E' : Set (Rn n)} {v w : Rn n} (hv : v ≠ 0)
    (hw : w ≠ 0) (hEE : E' ⊆ E) (hE : HasDensity (symmDiff E {y | ⟪y - x, v⟫ < 0}) x 0)
    (hE' : HasDensity (symmDiff E' {y | ⟪y - x, w⟫ < 0}) x 0) :
    HasDensity (symmDiff {y | ⟪y - x, v⟫ < 0} {y | ⟪y - x, w⟫ < 0}) x 0 := by
  refine hasDensity_symmDiff_halfSpace_of_diff hv hw
    ((hE.zero_union hE').zero_of_subset fun y hy => ?_)
  obtain ⟨hyw, hyv⟩ := hy
  by_cases hyE : y ∈ E'
  · exact Or.inl (Set.mem_symmDiff.2 (Or.inl ⟨hEE hyE, hyv⟩))
  · exact Or.inr (Set.mem_symmDiff.2 (Or.inr ⟨hyw, hyE⟩))

/-- **Half-spaces with nearly equal intersections have equal normals.** If `‖v‖ = ‖w‖ = 1` and
`H_w \ H_v` has density `0` at `x`, then `v = w`: otherwise, with `a = 1 - ⟪v, w⟫ > 0` and
`d = v - w`, the ball `B(x + (r/4) d, a r / 8)` lies in `(H_w \ H_v) ∩ B_r(x)`. -/
theorem eq_of_hasDensity_halfSpace_diff {v w : Rn n} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : HasDensity ({y | ⟪y - x, w⟫ < 0} \ {y | ⟪y - x, v⟫ < 0}) x 0) : v = w := by
  by_contra hne
  set d := v - w with hd_def
  set a := 1 - ⟪v, w⟫ with ha_def
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hdsq : ‖d‖ ^ 2 = 2 * a := by
    rw [hd_def, norm_sub_sq_real, hv, hw, ha_def]; ring
  have ha : 0 < a := by nlinarith
  have hd2 : ‖d‖ ≤ 2 := by
    have := norm_sub_le v w
    rw [hv, hw] at this; linarith
  have ha2 : a ≤ 2 := by nlinarith [norm_nonneg d]
  have hdv : ⟪d, v⟫ = a := by
    rw [hd_def, inner_sub_left, real_inner_self_eq_norm_sq, hv, real_inner_comm, ha_def]; ring
  have hdw : ⟪d, w⟫ = -a := by
    rw [hd_def, inner_sub_left, real_inner_self_eq_norm_sq, hw, ha_def]; ring
  refine not_hasDensity_zero_of_ball_subset (κ := a / 8) (by positivity) ?_ h
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine ⟨x + (r / 4) • d, fun y hy => ?_⟩
  set e := y - (x + (r / 4) • d)
  have he : ‖e‖ < a / 8 * r := by rw [mem_ball, dist_eq_norm] at hy; exact hy
  have hyx : y - x = (r / 4) • d + e := by simp only [e]; abel
  have hev : |⟪e, v⟫| ≤ ‖e‖ := by
    have := abs_real_inner_le_norm e v; rwa [hv, mul_one] at this
  have hew : |⟪e, w⟫| ≤ ‖e‖ := by
    have := abs_real_inner_le_norm e w; rwa [hw, mul_one] at this
  have hiv : ⟪y - x, v⟫ = r / 4 * a + ⟪e, v⟫ := by
    rw [hyx, inner_add_left, inner_smul_left, hdv]; simp
  have hiw : ⟪y - x, w⟫ = -(r / 4 * a) + ⟪e, w⟫ := by
    rw [hyx, inner_add_left, inner_smul_left, hdw]; simp
  have hnorm : ‖y - x‖ ≤ r / 4 * ‖d‖ + ‖e‖ := by
    rw [hyx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hra : 0 < r * a := mul_pos hr ha
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ⟪y - x, w⟫ < 0
    rw [hiw]; linarith [(abs_le.1 hew).2]
  · change ¬ ⟪y - x, v⟫ < 0
    rw [hiv, not_lt]; linarith [(abs_le.1 hev).1]
  · rw [mem_ball, dist_eq_norm]
    nlinarith

/-- **Common normal of nested sets**. If `E' ⊆ E`, and `E Δ H_v`, `E' Δ H_w`
have density `0` at `x` for unit vectors `v`, `w`, then `v = w`. -/
theorem eq_normal_of_superlevel_nested {E E' : Set (Rn n)} {v w : Rn n} (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hEE : E' ⊆ E) (hE : HasDensity (symmDiff E {y | ⟪y - x, v⟫ < 0}) x 0)
    (hE' : HasDensity (symmDiff E' {y | ⟪y - x, w⟫ < 0}) x 0) : v = w := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  refine eq_of_hasDensity_halfSpace_diff hv hw
    ((hasDensity_symmDiff_halfSpace_of_subset hv0 hw0 hEE hE hE').zero_of_subset fun y hy => ?_)
  exact Set.mem_symmDiff.2 (Or.inr hy)

/-- At a point of the reduced boundary, a measurable set of locally finite perimeter is close in
density to a half-space (EG Thm 5.13, `hasDensity_symmDiff_halfSpace`). -/
theorem exists_hasDensity_symmDiff_halfSpace_of_mem_reducedBoundary (hn : 2 ≤ n)
    {Ω E : Set (Rn n)} (hΩ : IsOpen Ω) (hE : MeasurableSet E) (hx : x ∈ reducedBoundary Ω E) :
    ∃ v : Rn n, ‖v‖ = 1 ∧ HasDensity (symmDiff E {y | ⟪y - x, v⟫ < 0}) x 0 := by
  obtain ⟨hxΩ, μ, ν, h, hpos, v, hv, hlim⟩ := hx
  exact ⟨v, hv, hasDensity_symmDiff_halfSpace hn hΩ hE h hxΩ hpos hv hlim⟩

end HalfSpace

/-! ### Half-space level points and approximate jump points -/

section JumpPoints

/-- `x` is a **half-space level point** of `u` with unit normal `ν`: for every real level `t`
strictly between `u^∧(x)` and `u^∨(x)`, the superlevel set `{u > t}` is close in density to the
half-space `H_ν = {y | ⟪y - x, ν⟫ < 0}`. At such a point of `S_u`, `u → u^∨(x)` in density on
`H_ν` and `u → u^∧(x)` on the opposite side (`IsHalfSpaceLevelPoint.isApproxJumpPoint`); for good
level sets, `ℋ^{n-1}`-a.e. point of `S_u` is one
(`GoodLevelSet.ae_exists_isHalfSpaceLevelPoint`). -/
def IsHalfSpaceLevelPoint (u : Rn n → ℝ) (x ν : Rn n) : Prop :=
  ‖ν‖ = 1 ∧ ∀ t : ℝ, apLiminf u x < t → (t : EReal) < apLimsup u x →
    HasDensity (symmDiff {y | t < u y} {y | ⟪y - x, ν⟫ < 0}) x 0

/-- **Half-space level points a.e.**. For `ℋ^{n-1}`-a.e. `x ∈ Ω ∩ S_u`
there is a unit vector `ν` such that `{u > t}` is close in density to `H_ν` for every `t` strictly
between `u^∧(x)` and `u^∨(x)` (infinite values allowed). -/
theorem GoodLevelSet.ae_exists_isHalfSpaceLevelPoint (hn : 2 ≤ n) {Ω : Set (Rn n)} {T : Set ℝ}
    (hΩ : IsOpen Ω) (hT : GoodLevelSet Ω u T) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ Ω → x ∈ jumpSet u → ∃ ν, IsHalfSpaceLevelPoint u x ν := by
  filter_upwards [hT.ae_mem_reducedBoundary_superlevel hn hΩ] with x hx hxΩ hxS
  have hv : ∀ τ ∈ T, apLiminf u x < τ → (τ : EReal) < apLimsup u x → ∃ v : Rn n, ‖v‖ = 1 ∧
      HasDensity (symmDiff {y | τ < u y} {y | ⟪y - x, v⟫ < 0}) x 0 := fun τ hτ h1 h2 =>
    exists_hasDensity_symmDiff_halfSpace_of_mem_reducedBoundary hn hΩ (hT.measurableSet τ hτ)
      (hx hxΩ τ hτ h1 h2)
  obtain ⟨τ₀, hτ₀, h01, h02⟩ := exists_mem_dense_between hT.dense hxS
  obtain ⟨ν, hν, hν0⟩ := hv τ₀ hτ₀ h01 h02
  have hν0' : ν ≠ 0 := by rintro rfl; simp at hν
  have key : ∀ τ ∈ T, apLiminf u x < τ → (τ : EReal) < apLimsup u x →
      HasDensity (symmDiff {y | τ < u y} {y | ⟪y - x, ν⟫ < 0}) x 0 := by
    intro τ hτ h1 h2
    obtain ⟨w, hw, hw0⟩ := hv τ hτ h1 h2
    have hw0' : w ≠ 0 := by rintro rfl; simp at hw
    have hνw : HasDensity (symmDiff {y | ⟪y - x, w⟫ < 0} {y | ⟪y - x, ν⟫ < 0}) x 0 := by
      rcases le_total τ τ₀ with hle | hle
      · exact hasDensity_symmDiff_halfSpace_of_subset hw0' hν0'
          (show {y | τ₀ < u y} ⊆ {y | τ < u y} from fun y (hy : τ₀ < u y) =>
            show τ < u y from hle.trans_lt hy) hw0 hν0
      · rw [symmDiff_comm]
        exact hasDensity_symmDiff_halfSpace_of_subset hν0' hw0'
          (show {y | τ < u y} ⊆ {y | τ₀ < u y} from fun y (hy : τ < u y) =>
            show τ₀ < u y from hle.trans_lt hy) hν0 hw0
    exact (hw0.zero_union hνw).zero_of_subset (symmDiff_triangle _ _ _)
  refine ⟨ν, hν, fun t h1 h2 => ?_⟩
  obtain ⟨τ₁, hτ₁, h11, h12⟩ := exists_mem_dense_between hT.dense h1
  obtain ⟨τ₂, hτ₂, h21, h22⟩ := exists_mem_dense_between hT.dense h2
  have k1 := key τ₁ hτ₁ h11 (h12.trans h2)
  have k2 := key τ₂ hτ₂ (h1.trans h21) h22
  refine (k1.zero_union k2).zero_of_subset fun y hy => ?_
  rcases Set.mem_symmDiff.1 hy with ⟨hyt, hyH⟩ | ⟨hyH, hyt⟩
  · have hyt : t < u y := hyt
    exact Or.inl (Set.mem_symmDiff.2 (Or.inl
      ⟨show τ₁ < u y from (EReal.coe_lt_coe_iff.1 h12).trans hyt, hyH⟩))
  · have hyt : ¬ t < u y := hyt
    exact Or.inr (Set.mem_symmDiff.2 (Or.inr ⟨hyH, fun (h : τ₂ < u y) =>
      hyt ((EReal.coe_lt_coe_iff.1 h21).trans h)⟩))

/-- Above the approximate upper limit, `{u > M}` has density `0`. -/
theorem hasDensity_setOf_gt_of_apLimsup_lt {M : ℝ} (h : apLimsup u x < M) :
    HasDensity {y | M < u y} x 0 := by
  obtain ⟨s, hsM, hs⟩ := apLimsup_lt_iff.1 h
  exact hs.zero_of_subset fun y (hy : M < u y) =>
    show s < u y from (EReal.coe_lt_coe_iff.1 hsM).trans hy

/-- Below the approximate lower limit, `{u < M}` has density `0`. -/
theorem hasDensity_setOf_lt_of_lt_apLiminf {M : ℝ} (h : (M : EReal) < apLiminf u x) :
    HasDensity {y | u y < M} x 0 := by
  obtain ⟨s, hMs, hs⟩ := lt_apLiminf_iff.1 h
  exact hs.zero_of_subset fun y (hy : u y < M) =>
    show u y < s from hy.trans (EReal.coe_lt_coe_iff.1 hMs)

namespace IsHalfSpaceLevelPoint

variable {ν : Rn n}

/-- At a half-space level point of `S_u`, `u` is not below any `M < u^∨(x)` on `H_ν`, in density:
`{u < M} ∩ H_ν` has density `0` (`u → u^∨(x)` on `H_ν`, including `u^∨(x) = ⊤`). -/
theorem hasDensity_lt_inter_neg (h : IsHalfSpaceLevelPoint u x ν) (hx : x ∈ jumpSet u) {M : ℝ}
    (hM : (M : EReal) < apLimsup u x) :
    HasDensity ({y | u y < M} ∩ {y | ⟪y - x, ν⟫ < 0}) x 0 := by
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hM hx)
  have hMt : M < t := EReal.coe_lt_coe_iff.1 ((le_max_left _ _).trans_lt ht1)
  refine (h.2 t ((le_max_right _ _).trans_lt ht1) ht2).zero_of_subset fun y hy => ?_
  obtain ⟨hyM, hyH⟩ := hy
  have hyM : u y < M := hyM
  exact Set.mem_symmDiff.2 (Or.inr ⟨hyH, fun (hy : t < u y) => by linarith⟩)

/-- At a half-space level point of `S_u`, `{u > M} ∩ H_ν⁺` has density `0` for `M > u^∧(x)`
(`u → u^∧(x)` on the side `⟪y - x, ν⟫ > 0`, including `u^∧(x) = ⊥`). -/
theorem hasDensity_gt_inter_pos (h : IsHalfSpaceLevelPoint u x ν) (hx : x ∈ jumpSet u) {M : ℝ}
    (hM : apLiminf u x < M) :
    HasDensity ({y | M < u y} ∩ {y | 0 < ⟪y - x, ν⟫}) x 0 := by
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_min hM hx)
  have htM : t < M := EReal.coe_lt_coe_iff.1 (ht2.trans_le (min_le_left _ _))
  refine (h.2 t ht1 (ht2.trans_le (min_le_right _ _))).zero_of_subset fun y hy => ?_
  obtain ⟨hyM, hyH⟩ := hy
  have hyM : M < u y := hyM
  have hyH : 0 < ⟪y - x, ν⟫ := hyH
  exact Set.mem_symmDiff.2 (Or.inl ⟨show t < u y by linarith,
    show ¬ ⟪y - x, ν⟫ < 0 from not_lt.2 hyH.le⟩)

/-- **Approximate jump points**. At a half-space level point of `S_u` with
finite approximate limits `a = u^∨(x)`, `b = u^∧(x)`, `x` is an approximate jump point with
values `a > b` and normal `-ν` (`u → a` on `H_ν`, `u → b` on the other side). -/
theorem isApproxJumpPoint (h : IsHalfSpaceLevelPoint u x ν) (hx : x ∈ jumpSet u) {a b : ℝ}
    (ha : apLimsup u x = a) (hb : apLiminf u x = b) : IsApproxJumpPoint u x a b (-ν) := by
  have hab : b < a := by
    have := hx; simp only [jumpSet, mem_ofPred_eq, ha, hb] at this
    exact EReal.coe_lt_coe_iff.1 this
  refine ⟨hab, by rw [norm_neg, h.1], fun δ hδ => ⟨?_, ?_⟩⟩
  · have hset : {y | 0 < ⟪y - x, -ν⟫} = {y | ⟪y - x, ν⟫ < 0} := by
      ext y; simp only [mem_ofPred_eq, inner_neg_right, neg_pos]
    rw [hset]
    have h1 := hasDensity_setOf_gt_of_apLimsup_lt (u := u) (x := x) (M := a + δ)
      (by rw [ha]; exact EReal.coe_lt_coe_iff.2 (by linarith))
    have h2 := h.hasDensity_lt_inter_neg hx (M := a - δ)
      (by rw [ha]; exact EReal.coe_lt_coe_iff.2 (by linarith))
    refine (h1.zero_union h2).zero_of_subset fun y hy => ?_
    obtain ⟨hyδ, hyH⟩ := hy
    have hyδ : δ < |u y - a| := hyδ
    rcases lt_abs.1 hyδ with h' | h'
    · exact Or.inl (show a + δ < u y by linarith)
    · exact Or.inr ⟨show u y < a - δ by linarith, hyH⟩
  · have hset : {y | ⟪y - x, -ν⟫ < 0} = {y | 0 < ⟪y - x, ν⟫} := by
      ext y; simp only [mem_ofPred_eq, inner_neg_right, neg_lt_zero]
    rw [hset]
    have h1 := hasDensity_setOf_lt_of_lt_apLiminf (u := u) (x := x) (M := b - δ)
      (by rw [hb]; exact EReal.coe_lt_coe_iff.2 (by linarith))
    have h2 := h.hasDensity_gt_inter_pos hx (M := b + δ)
      (by rw [hb]; exact EReal.coe_lt_coe_iff.2 (by linarith))
    refine (h1.zero_union h2).zero_of_subset fun y hy => ?_
    obtain ⟨hyδ, hyH⟩ := hy
    have hyδ : δ < |u y - b| := hyδ
    rcases lt_abs.1 hyδ with h' | h'
    · exact Or.inr ⟨show b + δ < u y by linarith, hyH⟩
    · exact Or.inl (show u y < b - δ by linarith)

/-- The normal of a half-space level point of `S_u` is unique. -/
theorem unique (h : IsHalfSpaceLevelPoint u x ν) {ν' : Rn n} (h' : IsHalfSpaceLevelPoint u x ν')
    (hx : x ∈ jumpSet u) : ν = ν' := by
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hx
  exact eq_normal_of_superlevel_nested h.1 h'.1 subset_rfl (h.2 t ht1 ht2) (h'.2 t ht1 ht2)

end IsHalfSpaceLevelPoint

/-- **`ℋ^{n-1}`-a.e. point of `S_u` is an approximate jump point** (AFP
Thm 3.78, Thm 4.34, with Federer's `S_u` in place of `J_u`). For `ℋ^{n-1}`-a.e. `x ∈ Ω ∩ S_u` at
which `u^∨(x)`, `u^∧(x)` are finite, `x` is an approximate jump point with values `u^∨(x) > u^∧(x)`.
-/
theorem GoodLevelSet.ae_isApproxJumpPoint (hn : 2 ≤ n) {Ω : Set (Rn n)} {T : Set ℝ}
    (hΩ : IsOpen Ω) (hT : GoodLevelSet Ω u T) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ Ω → x ∈ jumpSet u → apLimsup u x ≠ ⊤ → apLiminf u x ≠ ⊥ →
      ∃ ν, IsApproxJumpPoint u x (apLimsup u x).toReal (apLiminf u x).toReal ν := by
  filter_upwards [hT.ae_exists_isHalfSpaceLevelPoint hn hΩ] with x hx hxΩ hxS htop hbot
  obtain ⟨ν, hν⟩ := hx hxΩ hxS
  have hS : apLiminf u x < apLimsup u x := hxS
  exact ⟨-ν, hν.isApproxJumpPoint hxS (EReal.coe_toReal htop (ne_bot_of_gt hS)).symm
    (EReal.coe_toReal (ne_top_of_lt hS) hbot).symm⟩

/-- **The values of an approximate jump point are the approximate limits**: if `x` is an
approximate jump point of `u` with values `a > b` then `u^∨(x) = a`. -/
theorem IsApproxJumpPoint.apLimsup_eq {a b : ℝ} {ν : Rn n} (h : IsApproxJumpPoint u x a b ν) :
    apLimsup u x = a := by
  refine le_antisymm (EReal.le_of_forall_lt_coe_imp_le fun t ht => ?_)
    (h.apLimsupWithin_pos.1 ▸ apLimsupWithin_le_apLimsup)
  have ht : a < t := EReal.coe_lt_coe_iff.1 ht
  have hν0 : ν ≠ 0 := by rintro rfl; simp [IsApproxJumpPoint] at h
  have hb : b < t := h.1.trans ht
  have hP : HasDensity {y | ⟪y - x, ν⟫ = 0} x 0 := by
    refine hasDensity_zero_of_measure_eq_zero ?_
    have : {y | ⟪y - x, ν⟫ = 0} = {y | ⟪y, ν⟫ = ⟪x, ν⟫} := by
      ext y; simp only [mem_ofPred_eq, inner_sub_left, sub_eq_zero]
    rw [this]
    exact volume_setOf_inner_eq hν0 _
  refine apLimsup_le_of_hasDensity ((((h.2.2 (t - a) (by linarith)).1.zero_union
    (h.2.2 (t - b) (by linarith)).2).zero_union hP).zero_of_subset fun y (hy : t < u y) => ?_)
  rcases lt_trichotomy ⟪y - x, ν⟫ 0 with hneg | hzero | hpos
  · exact Or.inl (Or.inr ⟨show t - b < |u y - b| from
      (by linarith : t - b < u y - b).trans_le (le_abs_self _), hneg⟩)
  · exact Or.inr hzero
  · exact Or.inl (Or.inl ⟨show t - a < |u y - a| from
      (by linarith : t - a < u y - a).trans_le (le_abs_self _), hpos⟩)

/-- **The values of an approximate jump point are the approximate limits**: if `x` is an
approximate jump point of `u` with values `a > b` then `u^∧(x) = b`. -/
theorem IsApproxJumpPoint.apLiminf_eq {a b : ℝ} {ν : Rn n} (h : IsApproxJumpPoint u x a b ν) :
    apLiminf u x = b := by
  refine le_antisymm (h.apLimsupWithin_neg.2 ▸ apLiminf_le_apLiminfWithin)
    (EReal.le_of_forall_coe_lt_imp_le fun t ht => ?_)
  have ht : t < b := EReal.coe_lt_coe_iff.1 ht
  have hν0 : ν ≠ 0 := by rintro rfl; simp [IsApproxJumpPoint] at h
  have ha : t < a := ht.trans h.1
  have hP : HasDensity {y | ⟪y - x, ν⟫ = 0} x 0 := by
    refine hasDensity_zero_of_measure_eq_zero ?_
    have : {y | ⟪y - x, ν⟫ = 0} = {y | ⟪y, ν⟫ = ⟪x, ν⟫} := by
      ext y; simp only [mem_ofPred_eq, inner_sub_left, sub_eq_zero]
    rw [this]
    exact volume_setOf_inner_eq hν0 _
  refine le_apLiminf_of_hasDensity ((((h.2.2 (a - t) (by linarith)).1.zero_union
    (h.2.2 (b - t) (by linarith)).2).zero_union hP).zero_of_subset fun y (hy : u y < t) => ?_)
  rcases lt_trichotomy ⟪y - x, ν⟫ 0 with hneg | hzero | hpos
  · exact Or.inl (Or.inr ⟨show b - t < |u y - b| by
      rw [abs_sub_comm]; exact (by linarith : b - t < b - u y).trans_le (le_abs_self _), hneg⟩)
  · exact Or.inr hzero
  · exact Or.inl (Or.inl ⟨show a - t < |u y - a| by
      rw [abs_sub_comm]; exact (by linarith : a - t < a - u y).trans_le (le_abs_self _), hpos⟩)

end JumpPoints

/-! ### Rectifiability of the jump set -/

/-- A countable union of countably `ℋ^k`-rectifiable sets is countably `ℋ^k`-rectifiable. -/
theorem IsCountablyRectifiable.biUnion {k : ℕ} {ι : Type*} {s : Set ι} (hs : s.Countable)
    {S : ι → Set (Rn n)} (h : ∀ i ∈ s, IsCountablyRectifiable n k (S i)) :
    IsCountablyRectifiable n k (⋃ i ∈ s, S i) := by
  choose! f hf hnull using h
  have := hs.to_subtype
  refine IsCountablyRectifiable.of_countable (ι := s × ℕ) (fun p => f p.1 p.2)
    (fun p => hf p.1 p.1.2 p.2) (measure_mono_null ?_
      ((measure_biUnion_null_iff hs).2 hnull))
  intro x ⟨hx, hxf⟩
  simp only [mem_iUnion] at hx hxf ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  refine ⟨i, hi, hxi, fun hx' => hxf ?_⟩
  simp only [mem_iUnion] at hx'
  obtain ⟨m, hm⟩ := hx'
  exact ⟨(⟨i, hi⟩, m), hm⟩

/-- **Rectifiability of the jump set** (AFP Ch. 3):
`Ω ∩ S_u` is countably `ℋ^{n-1}`-rectifiable. -/
theorem GoodLevelSet.isCountablyRectifiable_jumpSet (hn : 2 ≤ n) {Ω : Set (Rn n)} {T : Set ℝ}
    (hΩ : IsOpen Ω) (hT : GoodLevelSet Ω u T) :
    IsCountablyRectifiable n (n - 1) (Ω ∩ jumpSet u) :=
  (IsCountablyRectifiable.biUnion hT.countable fun τ hτ =>
    (HasLocallyFinitePerimeter.rectifiable_essentialBoundary hn hΩ (hT.measurableSet τ hτ)
      (hT.hasLocallyFinitePerimeter τ hτ)).1).mono hT.inter_jumpSet_subset

end GMTFoundations
