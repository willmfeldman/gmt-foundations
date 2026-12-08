/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.FreeDiscontinuity
public import GMTFoundations.FreeDiscontinuity.DensityCalculus

/-!
# Approximate limits: dictionary, measurability, approximate continuity, locality

The approximate upper and lower limits `apLimsup u x = u^∨(x)`, `apLiminf u x = u^∧(x)`
(`GMTFoundations/Defs/FreeDiscontinuity.lean`; AFP Ch. 4, Federer 2.9.12) are defined through
the sets of levels `t` at which `{u > t}` (resp. `{u < t}`) has density `0`. Everything here
follows from Lebesgue's density theorem; no regularity of `u` beyond measurability is used, and
most statements hold for arbitrary `u`.

## Main results

* `lt_apLimsup_iff`, `apLimsup_lt_iff`, `lt_apLimsup_iff_rat` (and the `apLiminf` versions, and
  the relative versions for `apLimsupWithin`): the level-set dictionary. Note that
  `t < u^∨(x)` is equivalent to `{u > s}` failing to have density `0` for some `s > t`, not for
  `s = t`.
* `apLiminf_le_apLimsup`.
* `apLimsup_eq_iInf_rat`, `measurable_apLimsup`, `measurable_apLiminf`, `measurableSet_jumpSet`:
  the approximate limits are Borel functions and `S_u` is a Borel set, for every `u`.
* `apLimsup_const`, `apLiminf_const`, `jumpSet_const`, `abs_truncate_le`, `truncate_of_abs_le`.
* `apLimsup_congr_of_hasDensity_ne` (locality): if `{u ≠ v}` has density `0` at `x` then `u` and
  `v` have the same approximate limits at `x`; `apLimsup_congr_of_hasDensity_one` (AFP Ch. 4):
  the same when `u = v` a.e. on a set of density `1` at `x`; `jumpSet_inter_eq_of_ae_eq_on`:
  functions that agree a.e. on an open set have the same jump set there; `jumpSet_congr_ae`.
* `ae_apLimsup_eq_and_apLiminf_eq` (a.e. approximate continuity, Federer 2.9.13):
  `u^∧(x) = u^∨(x) = u(x)` for a.e. `x ∈ U` when `u` is a.e.-measurable on a measurable `U`;
  `volume_jumpSet_inter_eq_zero`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Def 4.28, Rem 4.32.
* H. Federer, *Geometric Measure Theory*, Springer, 1969, 2.9.12–2.9.13.
-/

@[expose] public section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {u v : Rn n → ℝ} {x : Rn n} {A : Set (Rn n)}

/-! ### Order lemmas for infima and suprema of sets of reals in `EReal` -/

section Order

/-- To show `c ≤ z` in `EReal` it suffices to show `t ≤ z` for every real `t < c`. -/
theorem EReal.le_of_forall_coe_lt_imp_le {c z : EReal}
    (h : ∀ t : ℝ, (t : EReal) < c → (t : EReal) ≤ z) :
    c ≤ z := by
  by_contra hcz
  obtain ⟨t, hzt, htc⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hcz)
  exact (h t htc).not_gt hzt

/-- To show `z ≤ c` in `EReal` it suffices to show `z ≤ t` for every real `t > c`. -/
theorem EReal.le_of_forall_lt_coe_imp_le {c z : EReal} (h : ∀ t : ℝ, c < t → z ≤ t) : z ≤ c := by
  by_contra hcz
  obtain ⟨t, hct, htz⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hcz)
  exact (h t hct).not_gt htz

variable {S : Set ℝ}

private theorem sInf_coe_le {s : ℝ} (hs : s ∈ S) : sInf ((↑) '' S : Set EReal) ≤ s :=
  sInf_le (mem_image_of_mem _ hs)

private theorem le_sInf_coe (hS : ∀ s ∈ S, ∀ t, s ≤ t → t ∈ S) {t : ℝ} (ht : t ∉ S) :
    (t : EReal) ≤ sInf ((↑) '' S) := by
  refine le_sInf ?_
  rintro _ ⟨s, hs, rfl⟩
  by_contra h
  exact ht (hS s hs t (EReal.coe_le_coe_iff.1 (not_le.1 h).le))

private theorem lt_sInf_coe_iff (hS : ∀ s ∈ S, ∀ t, s ≤ t → t ∈ S) {t : EReal} :
    t < sInf ((↑) '' S) ↔ ∃ s : ℝ, t < s ∧ s ∉ S := by
  constructor
  · intro h
    obtain ⟨s, hts, hs⟩ := EReal.lt_iff_exists_real_btwn.1 h
    exact ⟨s, hts, fun hsS => (sInf_coe_le hsS).not_gt hs⟩
  · rintro ⟨s, hts, hs⟩
    exact hts.trans_le (le_sInf_coe hS hs)

private theorem sInf_coe_lt_iff {t : EReal} :
    sInf ((↑) '' S) < t ↔ ∃ s : ℝ, (s : EReal) < t ∧ s ∈ S := by
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hst⟩
    exact ⟨s, hst, hs⟩
  · rintro ⟨s, hst, hs⟩
    exact ⟨s, mem_image_of_mem _ hs, hst⟩

private theorem le_sSup_coe {s : ℝ} (hs : s ∈ S) : (s : EReal) ≤ sSup ((↑) '' S : Set EReal) :=
  le_sSup (mem_image_of_mem _ hs)

private theorem sSup_coe_le (hS : ∀ s ∈ S, ∀ t, t ≤ s → t ∈ S) {t : ℝ} (ht : t ∉ S) :
    sSup ((↑) '' S) ≤ (t : EReal) := by
  refine sSup_le ?_
  rintro _ ⟨s, hs, rfl⟩
  by_contra h
  exact ht (hS s hs t (EReal.coe_le_coe_iff.1 (not_le.1 h).le))

private theorem sSup_coe_lt_iff (hS : ∀ s ∈ S, ∀ t, t ≤ s → t ∈ S) {t : EReal} :
    sSup ((↑) '' S) < t ↔ ∃ s : ℝ, (s : EReal) < t ∧ s ∉ S := by
  constructor
  · intro h
    obtain ⟨s, hs, hst⟩ := EReal.lt_iff_exists_real_btwn.1 h
    exact ⟨s, hst, fun hsS => (le_sSup_coe hsS).not_gt hs⟩
  · rintro ⟨s, hst, hs⟩
    exact (sSup_coe_le hS hs).trans_lt hst

private theorem lt_sSup_coe_iff {t : EReal} :
    t < sSup ((↑) '' S) ↔ ∃ s : ℝ, t < s ∧ s ∈ S := by
  rw [lt_sSup_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hst⟩
    exact ⟨s, hst, hs⟩
  · rintro ⟨s, hst, hs⟩
    exact ⟨s, mem_image_of_mem _ hs, hst⟩

end Order

/-! ### The level-set dictionary -/

section Dictionary

private theorem upward_apLimsupWithin :
    ∀ s ∈ {t : ℝ | HasDensity ({y | t < u y} ∩ A) x 0}, ∀ t, s ≤ t →
      t ∈ {t : ℝ | HasDensity ({y | t < u y} ∩ A) x 0} := fun _ hs _ hst =>
  HasDensity.zero_of_subset hs (inter_subset_inter_left _ fun _ hy => hst.trans_lt hy)

private theorem downward_apLiminfWithin :
    ∀ s ∈ {t : ℝ | HasDensity ({y | u y < t} ∩ A) x 0}, ∀ t, t ≤ s →
      t ∈ {t : ℝ | HasDensity ({y | u y < t} ∩ A) x 0} := fun _ hs _ hst =>
  HasDensity.zero_of_subset hs
    (inter_subset_inter_left _ fun _ hy => (show _ < _ from hy).trans_le hst)

theorem apLimsupWithin_univ : apLimsupWithin univ u x = apLimsup u x := by
  simp only [apLimsupWithin, apLimsup, inter_univ]

theorem apLiminfWithin_univ : apLiminfWithin univ u x = apLiminf u x := by
  simp only [apLiminfWithin, apLiminf, inter_univ]

/-- If `{u > t} ∩ A` has density `0` at `x` then `apLimsupWithin A u x ≤ t`. -/
theorem apLimsupWithin_le_of_hasDensity {t : ℝ} (h : HasDensity ({y | t < u y} ∩ A) x 0) :
    apLimsupWithin A u x ≤ t :=
  sInf_coe_le h

/-- If `{u > t} ∩ A` does not have density `0` at `x` then `t ≤ apLimsupWithin A u x`. -/
theorem le_apLimsupWithin_of_not_hasDensity {t : ℝ}
    (h : ¬ HasDensity ({y | t < u y} ∩ A) x 0) : (t : EReal) ≤ apLimsupWithin A u x :=
  le_sInf_coe upward_apLimsupWithin h

/-- **Dictionary for the relative upper limit.** -/
theorem lt_apLimsupWithin_iff {t : EReal} :
    t < apLimsupWithin A u x ↔ ∃ s : ℝ, t < s ∧ ¬ HasDensity ({y | s < u y} ∩ A) x 0 :=
  lt_sInf_coe_iff upward_apLimsupWithin

theorem apLimsupWithin_lt_iff {t : EReal} :
    apLimsupWithin A u x < t ↔ ∃ s : ℝ, (s : EReal) < t ∧ HasDensity ({y | s < u y} ∩ A) x 0 :=
  sInf_coe_lt_iff

/-- If `{u < t} ∩ A` has density `0` at `x` then `t ≤ apLiminfWithin A u x`. -/
theorem le_apLiminfWithin_of_hasDensity {t : ℝ} (h : HasDensity ({y | u y < t} ∩ A) x 0) :
    (t : EReal) ≤ apLiminfWithin A u x :=
  le_sSup_coe h

/-- If `{u < t} ∩ A` does not have density `0` at `x` then `apLiminfWithin A u x ≤ t`. -/
theorem apLiminfWithin_le_of_not_hasDensity {t : ℝ}
    (h : ¬ HasDensity ({y | u y < t} ∩ A) x 0) : apLiminfWithin A u x ≤ t :=
  sSup_coe_le downward_apLiminfWithin h

/-- **Dictionary for the relative lower limit.** -/
theorem apLiminfWithin_lt_iff {t : EReal} :
    apLiminfWithin A u x < t ↔ ∃ s : ℝ, (s : EReal) < t ∧ ¬ HasDensity ({y | u y < s} ∩ A) x 0 :=
  sSup_coe_lt_iff downward_apLiminfWithin

theorem lt_apLiminfWithin_iff {t : EReal} :
    t < apLiminfWithin A u x ↔ ∃ s : ℝ, t < s ∧ HasDensity ({y | u y < s} ∩ A) x 0 :=
  lt_sSup_coe_iff

/-- If `{u > t}` has density `0` at `x` then `u^∨(x) ≤ t`. -/
theorem apLimsup_le_of_hasDensity {t : ℝ} (h : HasDensity {y | t < u y} x 0) :
    apLimsup u x ≤ t :=
  sInf_coe_le h

/-- If `{u > t}` does not have density `0` at `x` then `t ≤ u^∨(x)`. -/
theorem le_apLimsup_of_not_hasDensity {t : ℝ} (h : ¬ HasDensity {y | t < u y} x 0) :
    (t : EReal) ≤ apLimsup u x := by
  rw [← apLimsupWithin_univ]
  exact le_apLimsupWithin_of_not_hasDensity (by rwa [inter_univ])

/-- **Dictionary** (AFP Ch. 4): `t < u^∨(x)` iff `{u > s}` fails to have density `0` at `x` for
some `s > t`. (With `s = t` only the forward implication holds: `{|y| > 0}` has density `1` at `0`
although `|·|^∨(0) = 0`.) -/
theorem lt_apLimsup_iff {t : EReal} :
    t < apLimsup u x ↔ ∃ s : ℝ, t < s ∧ ¬ HasDensity {y | s < u y} x 0 := by
  rw [← apLimsupWithin_univ, lt_apLimsupWithin_iff]
  simp only [inter_univ]

/-- **Dictionary**: `u^∨(x) < t` iff `{u > s}` has density `0` at `x` for some `s < t`. -/
theorem apLimsup_lt_iff {t : EReal} :
    apLimsup u x < t ↔ ∃ s : ℝ, (s : EReal) < t ∧ HasDensity {y | s < u y} x 0 := by
  rw [← apLimsupWithin_univ, apLimsupWithin_lt_iff]
  simp only [inter_univ]

/-- If `t < u^∨(x)` then `{u > t}` does not have density `0` at `x`. -/
theorem not_hasDensity_of_lt_apLimsup {t : ℝ} (h : (t : EReal) < apLimsup u x) :
    ¬ HasDensity {y | t < u y} x 0 := fun h' =>
  (apLimsup_le_of_hasDensity h').not_gt h

/-- **Rational dictionary**: `t < u^∨(x)` iff `{u > q}` fails to have density `0` at `x` for some
rational `q > t`. -/
theorem lt_apLimsup_iff_rat {t : EReal} :
    t < apLimsup u x ↔ ∃ q : ℚ, t < (q : ℝ) ∧ ¬ HasDensity {y | (q : ℝ) < u y} x 0 := by
  rw [lt_apLimsup_iff]
  constructor
  · rintro ⟨s, hts, hs⟩
    obtain ⟨q, htq, hqs⟩ := EReal.lt_iff_exists_rat_btwn.1 hts
    exact ⟨q, htq, fun hq => hs (hq.zero_of_subset fun y hy =>
      (EReal.coe_lt_coe_iff.1 hqs).trans (show s < u y from hy))⟩
  · rintro ⟨q, htq, hq⟩
    exact ⟨q, htq, hq⟩

/-- If `{u < t}` has density `0` at `x` then `t ≤ u^∧(x)`. -/
theorem le_apLiminf_of_hasDensity {t : ℝ} (h : HasDensity {y | u y < t} x 0) :
    (t : EReal) ≤ apLiminf u x :=
  le_sSup_coe h

/-- If `{u < t}` does not have density `0` at `x` then `u^∧(x) ≤ t`. -/
theorem apLiminf_le_of_not_hasDensity {t : ℝ} (h : ¬ HasDensity {y | u y < t} x 0) :
    apLiminf u x ≤ t := by
  rw [← apLiminfWithin_univ]
  exact apLiminfWithin_le_of_not_hasDensity (by rwa [inter_univ])

/-- **Dictionary**: `u^∧(x) < t` iff `{u < s}` fails to have density `0` at `x` for some
`s < t`. -/
theorem apLiminf_lt_iff {t : EReal} :
    apLiminf u x < t ↔ ∃ s : ℝ, (s : EReal) < t ∧ ¬ HasDensity {y | u y < s} x 0 := by
  rw [← apLiminfWithin_univ, apLiminfWithin_lt_iff]
  simp only [inter_univ]

/-- **Dictionary**: `t < u^∧(x)` iff `{u < s}` has density `0` at `x` for some `s > t`. -/
theorem lt_apLiminf_iff {t : EReal} :
    t < apLiminf u x ↔ ∃ s : ℝ, t < s ∧ HasDensity {y | u y < s} x 0 := by
  rw [← apLiminfWithin_univ, lt_apLiminfWithin_iff]
  simp only [inter_univ]

/-- If `u^∧(x) < t` then `{u < t}` does not have density `0` at `x`. -/
theorem not_hasDensity_of_apLiminf_lt {t : ℝ} (h : apLiminf u x < t) :
    ¬ HasDensity {y | u y < t} x 0 := fun h' =>
  (le_apLiminf_of_hasDensity h').not_gt h

/-- **Rational dictionary** for the lower limit. -/
theorem apLiminf_lt_iff_rat {t : EReal} :
    apLiminf u x < t ↔ ∃ q : ℚ, ((q : ℝ) : EReal) < t ∧ ¬ HasDensity {y | u y < q} x 0 := by
  rw [apLiminf_lt_iff]
  constructor
  · rintro ⟨s, hst, hs⟩
    obtain ⟨q, hsq, hqt⟩ := EReal.lt_iff_exists_rat_btwn.1 hst
    exact ⟨q, hqt, fun hq => hs (hq.zero_of_subset fun y hy =>
      (show u y < s from hy).trans (EReal.coe_lt_coe_iff.1 hsq))⟩
  · rintro ⟨q, hqt, hq⟩
    exact ⟨q, hqt, hq⟩

/-- `u^∧(x) ≤ u^∨(x)`: otherwise `{u > a}` and `{u < b}`, `a < b`, would both have density `0`,
but they cover the whole space. -/
theorem apLiminf_le_apLimsup : apLiminf u x ≤ apLimsup u x := by
  by_contra h
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 h)
  obtain ⟨a, has, ha⟩ := apLimsup_lt_iff.1 hs1
  obtain ⟨b, hsb, hb⟩ := lt_apLiminf_iff.1 hs2
  have hab : a < b := EReal.coe_lt_coe_iff.1 (has.trans hsb)
  refine not_hasDensity_univ_zero ((ha.zero_union hb).zero_of_subset fun y _ => ?_)
  rcases lt_or_ge a (u y) with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans_lt hab)

/-- Relative version of `apLiminf_le_apLimsup`, when `A` does not have density `0` at `x`. -/
theorem apLiminfWithin_le_apLimsupWithin (hA : ¬ HasDensity A x 0) :
    apLiminfWithin A u x ≤ apLimsupWithin A u x := by
  by_contra h
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 h)
  obtain ⟨a, has, ha⟩ := apLimsupWithin_lt_iff.1 hs1
  obtain ⟨b, hsb, hb⟩ := lt_apLiminfWithin_iff.1 hs2
  have hab : a < b := EReal.coe_lt_coe_iff.1 (has.trans hsb)
  refine hA ((ha.zero_union hb).zero_of_subset fun y hy => ?_)
  rcases lt_or_ge a (u y) with h | h
  · exact Or.inl ⟨h, hy⟩
  · exact Or.inr ⟨h.trans_lt hab, hy⟩

/-- `x ∉ S_u` iff the approximate lower and upper limits agree. -/
theorem notMem_jumpSet_iff : x ∉ jumpSet u ↔ apLiminf u x = apLimsup u x := by
  simp only [jumpSet, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm apLiminf_le_apLimsup h, fun h => h.ge⟩

end Dictionary

/-! ### Measurability -/

section Measurability

open Classical in
/-- **Rational formula for the upper limit**:
`u^∨(x) = inf {q ∈ ℚ | {u > q} has density 0 at x}`. -/
theorem apLimsup_eq_iInf_rat (u : Rn n → ℝ) (x : Rn n) :
    apLimsup u x =
      ⨅ q : ℚ, if HasDensity {y | (q : ℝ) < u y} x 0 then ((q : ℝ) : EReal) else ⊤ := by
  refine le_antisymm (le_iInf fun q => ?_) ?_
  · split_ifs with h
    · exact apLimsup_le_of_hasDensity h
    · exact le_top
  · refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    by_contra hlt
    obtain ⟨q, hsq, hq⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
    have hqS : HasDensity {y | (q : ℝ) < u y} x 0 := HasDensity.zero_of_subset hs fun y hy =>
      (EReal.coe_lt_coe_iff.1 hsq).trans (show (q : ℝ) < u y from hy)
    exact (iInf_le_of_le q (by simp only [hqS, ite_true, le_refl])).not_gt hq

open Classical in
/-- **Rational formula for the lower limit**:
`u^∧(x) = sup {q ∈ ℚ | {u < q} has density 0 at x}`. -/
theorem apLiminf_eq_iSup_rat (u : Rn n → ℝ) (x : Rn n) :
    apLiminf u x =
      ⨆ q : ℚ, if HasDensity {y | u y < (q : ℝ)} x 0 then ((q : ℝ) : EReal) else ⊥ := by
  refine le_antisymm ?_ (iSup_le fun q => ?_)
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    by_contra hlt
    obtain ⟨q, hqs, hq⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
    have hqS : HasDensity {y | u y < (q : ℝ)} x 0 := HasDensity.zero_of_subset hs fun y hy =>
      (show u y < (q : ℝ) from hy).trans (EReal.coe_lt_coe_iff.1 hq)
    exact (le_iSup_of_le q (by simp only [hqS, ite_true, le_refl])).not_gt hqs
  · split_ifs with h
    · exact le_apLiminf_of_hasDensity h
    · exact bot_le

/-- **The approximate upper limit is Borel measurable**, for every `u` (no measurability of `u`
is needed: density-`0` sets are Borel for arbitrary sets, `measurableSet_setOf_hasDensity_zero`). -/
theorem measurable_apLimsup (u : Rn n → ℝ) : Measurable (apLimsup u) := by
  classical
  have : apLimsup u = fun x => ⨅ q : ℚ,
      if HasDensity {y | (q : ℝ) < u y} x 0 then ((q : ℝ) : EReal) else ⊤ :=
    funext (apLimsup_eq_iInf_rat u)
  rw [this]
  exact Measurable.iInf fun q =>
    Measurable.ite (measurableSet_setOf_hasDensity_zero _) measurable_const measurable_const

/-- **The approximate lower limit is Borel measurable**, for every `u`. -/
theorem measurable_apLiminf (u : Rn n → ℝ) : Measurable (apLiminf u) := by
  classical
  have : apLiminf u = fun x => ⨆ q : ℚ,
      if HasDensity {y | u y < (q : ℝ)} x 0 then ((q : ℝ) : EReal) else ⊥ :=
    funext (apLiminf_eq_iSup_rat u)
  rw [this]
  exact Measurable.iSup fun q =>
    Measurable.ite (measurableSet_setOf_hasDensity_zero _) measurable_const measurable_const

/-- **The approximate discontinuity set `S_u` is Borel**, for every `u`. -/
theorem measurableSet_jumpSet (u : Rn n → ℝ) : MeasurableSet (jumpSet u) :=
  measurableSet_lt (measurable_apLiminf u) (measurable_apLimsup u)

end Measurability

/-! ### Constants and truncation -/

section Trivial

/-- The approximate upper limit of a constant. -/
@[simp]
theorem apLimsup_const (c : ℝ) : apLimsup (fun _ : Rn n => c) x = c := by
  refine le_antisymm (apLimsup_le_of_hasDensity ?_)
    (EReal.le_of_forall_coe_lt_imp_le fun t ht => le_apLimsup_of_not_hasDensity ?_)
  · simpa using (hasDensity_empty (x := x))
  · have : {y : Rn n | t < c} = univ := eq_univ_of_forall fun _ => EReal.coe_lt_coe_iff.1 ht
    rw [this]
    exact not_hasDensity_univ_zero

/-- The approximate lower limit of a constant. -/
@[simp]
theorem apLiminf_const (c : ℝ) : apLiminf (fun _ : Rn n => c) x = c := by
  refine le_antisymm
    (EReal.le_of_forall_lt_coe_imp_le fun t ht => apLiminf_le_of_not_hasDensity ?_)
    (le_apLiminf_of_hasDensity ?_)
  · have : {y : Rn n | c < t} = univ := eq_univ_of_forall fun _ => EReal.coe_lt_coe_iff.1 ht
    rw [this]
    exact not_hasDensity_univ_zero
  · simpa using (hasDensity_empty (x := x))

/-- A constant function has no approximate discontinuities. -/
@[simp]
theorem jumpSet_const (c : ℝ) : jumpSet (fun _ : Rn n => c) = ∅ := by
  ext x
  simp [jumpSet]

/-- `|T_k u| ≤ k` for `k ≥ 0`. -/
theorem abs_truncate_le {k : ℝ} (hk : 0 ≤ k) (u : Rn n → ℝ) (x : Rn n) :
    |truncate k u x| ≤ k := by
  rw [truncate, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- `|T_k u| ≤ |u|` for `k ≥ 0`. -/
theorem abs_truncate_le_abs {k : ℝ} (hk : 0 ≤ k) (u : Rn n → ℝ) (x : Rn n) :
    |truncate k u x| ≤ |u x| := by
  rw [truncate, abs_le]
  exact ⟨le_max_of_le_right (le_min (neg_abs_le _) (by linarith [abs_nonneg (u x)])),
    max_le (by linarith [abs_nonneg (u x)]) ((min_le_left _ _).trans (le_abs_self _))⟩

/-- `T_k u = u` where `|u| ≤ k`. -/
theorem truncate_of_abs_le {k : ℝ} {u : Rn n → ℝ} {x : Rn n} (h : |u x| ≤ k) :
    truncate k u x = u x := by
  rw [abs_le] at h
  rw [truncate, min_eq_left h.2, max_eq_right h.1]

end Trivial

/-! ### Locality -/

section Locality

/-- `{u ≠ v}` has density `0` at `x` when `u = v` a.e. on a set `A` whose complement has density
`0` at `x`. -/
theorem hasDensity_setOf_ne_of_ae_eq_on (hA : HasDensity Aᶜ x 0)
    (h : ∀ᵐ y ∂volume, y ∈ A → u y = v y) : HasDensity {y | u y ≠ v y} x 0 :=
  hA.zero_of_ae_subset (eventuallySubset_iff.2 (h.mono fun _ hy hne hyA => hne (hy hyA)))

/-- `{u ≠ v}` has density `0` at `x` when `u = v` a.e. on a null-measurable set `A` of density `1`
at `x`. -/
theorem hasDensity_setOf_ne_of_hasDensity_one (hA : NullMeasurableSet A volume)
    (hx : HasDensity A x 1) (h : ∀ᵐ y ∂volume, y ∈ A → u y = v y) :
    HasDensity {y | u y ≠ v y} x 0 :=
  hasDensity_setOf_ne_of_ae_eq_on ((hasDensity_compl_zero_iff hA).2 hx) h

/-- `{u ≠ v}` has density `0` at every point when `u = v` a.e. -/
theorem hasDensity_setOf_ne_of_ae_eq (h : u =ᵐ[volume] v) (x : Rn n) :
    HasDensity {y | u y ≠ v y} x 0 :=
  hasDensity_zero_of_measure_eq_zero (ae_iff.1 h)

private theorem hasDensity_zero_iff_of_subset_union {E F D : Set (Rn n)} (hD : HasDensity D x 0)
    (hEF : E ⊆ F ∪ D) (hFE : F ⊆ E ∪ D) : HasDensity E x 0 ↔ HasDensity F x 0 :=
  ⟨fun h => (h.zero_union hD).zero_of_subset hFE, fun h => (h.zero_union hD).zero_of_subset hEF⟩

/-- **Locality of the relative upper limit.** -/
theorem apLimsupWithin_congr_of_hasDensity_ne (h : HasDensity {y | u y ≠ v y} x 0) :
    apLimsupWithin A u x = apLimsupWithin A v x := by
  have : ∀ t : ℝ, HasDensity ({y | t < u y} ∩ A) x 0 ↔ HasDensity ({y | t < v y} ∩ A) x 0 :=
    fun t => hasDensity_zero_iff_of_subset_union h
      (fun y hy => by
        by_cases huv : u y = v y
        · exact Or.inl ⟨show t < v y from huv ▸ hy.1, hy.2⟩
        · exact Or.inr huv)
      (fun y hy => by
        by_cases huv : u y = v y
        · exact Or.inl ⟨show t < u y from huv ▸ hy.1, hy.2⟩
        · exact Or.inr huv)
  simp only [apLimsupWithin, this]

/-- **Locality of the relative lower limit.** -/
theorem apLiminfWithin_congr_of_hasDensity_ne (h : HasDensity {y | u y ≠ v y} x 0) :
    apLiminfWithin A u x = apLiminfWithin A v x := by
  have : ∀ t : ℝ, HasDensity ({y | u y < t} ∩ A) x 0 ↔ HasDensity ({y | v y < t} ∩ A) x 0 :=
    fun t => hasDensity_zero_iff_of_subset_union h
      (fun y hy => by
        by_cases huv : u y = v y
        · exact Or.inl ⟨show v y < t from huv ▸ hy.1, hy.2⟩
        · exact Or.inr huv)
      (fun y hy => by
        by_cases huv : u y = v y
        · exact Or.inl ⟨show u y < t from huv ▸ hy.1, hy.2⟩
        · exact Or.inr huv)
  simp only [apLiminfWithin, this]

/-- **Locality of the upper limit**: if `{u ≠ v}` has density `0` at `x` then
`u^∨(x) = v^∨(x)`. -/
theorem apLimsup_congr_of_hasDensity_ne (h : HasDensity {y | u y ≠ v y} x 0) :
    apLimsup u x = apLimsup v x := by
  rw [← apLimsupWithin_univ, ← apLimsupWithin_univ, apLimsupWithin_congr_of_hasDensity_ne h]

/-- **Locality of the lower limit**: if `{u ≠ v}` has density `0` at `x` then
`u^∧(x) = v^∧(x)`. -/
theorem apLiminf_congr_of_hasDensity_ne (h : HasDensity {y | u y ≠ v y} x 0) :
    apLiminf u x = apLiminf v x := by
  rw [← apLiminfWithin_univ, ← apLiminfWithin_univ, apLiminfWithin_congr_of_hasDensity_ne h]

/-- **Locality of the jump set**: if `{u ≠ v}` has density `0` at `x` then `x ∈ S_u ↔ x ∈ S_v`. -/
theorem mem_jumpSet_congr_of_hasDensity_ne (h : HasDensity {y | u y ≠ v y} x 0) :
    x ∈ jumpSet u ↔ x ∈ jumpSet v := by
  simp only [jumpSet, mem_ofPred_eq, apLimsup_congr_of_hasDensity_ne h,
    apLiminf_congr_of_hasDensity_ne h]

/-- **Locality** (AFP Ch. 4): if `u = v` a.e. on a null-measurable set `A` of density `1` at
`x`, then `u^∨(x) = v^∨(x)`. Apply it to `A ∩ B_r(x)` for agreement near `x` only. -/
theorem apLimsup_congr_of_hasDensity_one (hA : NullMeasurableSet A volume)
    (hx : HasDensity A x 1) (h : ∀ᵐ y ∂volume, y ∈ A → u y = v y) :
    apLimsup u x = apLimsup v x :=
  apLimsup_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_hasDensity_one hA hx h)

/-- **Locality** (AFP Ch. 4), lower limit. -/
theorem apLiminf_congr_of_hasDensity_one (hA : NullMeasurableSet A volume)
    (hx : HasDensity A x 1) (h : ∀ᵐ y ∂volume, y ∈ A → u y = v y) :
    apLiminf u x = apLiminf v x :=
  apLiminf_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_hasDensity_one hA hx h)

/-- **Locality** (AFP Ch. 4), jump set. -/
theorem mem_jumpSet_congr_of_hasDensity_one (hA : NullMeasurableSet A volume)
    (hx : HasDensity A x 1) (h : ∀ᵐ y ∂volume, y ∈ A → u y = v y) :
    x ∈ jumpSet u ↔ x ∈ jumpSet v :=
  mem_jumpSet_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_hasDensity_one hA hx h)

/-- Functions that agree a.e. on an open set `V` have the same jump set in `V`. -/
theorem jumpSet_inter_eq_of_ae_eq_on {V : Set (Rn n)} (hV : IsOpen V)
    (h : ∀ᵐ y ∂volume, y ∈ V → u y = v y) : jumpSet u ∩ V = jumpSet v ∩ V := by
  ext x
  refine and_congr_left fun hx => mem_jumpSet_congr_of_hasDensity_ne ?_
  exact hasDensity_setOf_ne_of_ae_eq_on (hasDensity_compl_zero_of_isOpen hV hx) h

/-- A.e.-equal functions have the same approximate upper limits everywhere. -/
theorem apLimsup_congr_ae (h : u =ᵐ[volume] v) : apLimsup u = apLimsup v :=
  funext fun x => apLimsup_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_ae_eq h x)

/-- A.e.-equal functions have the same approximate lower limits everywhere. -/
theorem apLiminf_congr_ae (h : u =ᵐ[volume] v) : apLiminf u = apLiminf v :=
  funext fun x => apLiminf_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_ae_eq h x)

/-- A.e.-equal functions have the same jump set. -/
theorem jumpSet_congr_ae (h : u =ᵐ[volume] v) : jumpSet u = jumpSet v := by
  simp only [jumpSet, apLimsup_congr_ae h, apLiminf_congr_ae h]

end Locality

/-! ### Approximate continuity almost everywhere -/

section AeContinuity

/-- For measurable `u` and a.e. `x`, every rational level `q` is seen correctly by the densities
of `{u > q}` and `{u < q}` at `x` (Lebesgue's density theorem for each of these sets). -/
private theorem ae_levels (hu : Measurable u) :
    ∀ᵐ x ∂volume, ∀ q : ℚ,
      (u x < q → HasDensity {y | (q : ℝ) < u y} x 0) ∧
      ((q : ℝ) < u x → ¬ HasDensity {y | (q : ℝ) < u y} x 0) ∧
      ((q : ℝ) < u x → HasDensity {y | u y < q} x 0) ∧
      (u x < q → ¬ HasDensity {y | u y < q} x 0) := by
  rw [ae_all_iff]
  intro q
  have m1 : MeasurableSet {y | (q : ℝ) < u y} := measurableSet_lt measurable_const hu
  have m2 : MeasurableSet {y | u y < (q : ℝ)} := measurableSet_lt hu measurable_const
  filter_upwards [ae_hasDensity_one m1.nullMeasurableSet, ae_hasDensity_one m2.nullMeasurableSet,
    ae_hasDensity_compl_zero m1.nullMeasurableSet, ae_hasDensity_compl_zero m2.nullMeasurableSet]
    with x h1 h2 h1c h2c
  refine ⟨fun hx => (h2c hx).zero_of_subset fun y hy hy' => ?_, fun hx => (h1 hx).not_zero_of_one,
    fun hx => (h1c hx).zero_of_subset fun y hy hy' => ?_, fun hx => (h2 hx).not_zero_of_one⟩
  · exact lt_asymm (show (q : ℝ) < u y from hy) hy'
  · exact lt_asymm (show u y < q from hy) hy'

/-- **A.e. approximate continuity of measurable functions** (Federer 2.9.13):
`u^∨(x) = u^∧(x) = u(x)` for a.e. `x`. -/
theorem ae_apLimsup_eq_and_apLiminf_eq_of_measurable (hu : Measurable u) :
    ∀ᵐ x ∂volume, apLimsup u x = u x ∧ apLiminf u x = u x := by
  filter_upwards [ae_levels hu] with x hx
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine EReal.le_of_forall_lt_coe_imp_le fun t ht => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 ht)
    exact (apLimsup_le_of_hasDensity ((hx q).1 hq1)).trans (EReal.coe_le_coe_iff.2 hq2.le)
  · refine EReal.le_of_forall_coe_lt_imp_le fun t ht => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 ht)
    exact (EReal.coe_le_coe_iff.2 hq1.le).trans (le_apLimsup_of_not_hasDensity ((hx q).2.1 hq2))
  · refine EReal.le_of_forall_lt_coe_imp_le fun t ht => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 ht)
    exact (apLiminf_le_of_not_hasDensity ((hx q).2.2.2 hq1)).trans (EReal.coe_le_coe_iff.2 hq2.le)
  · refine EReal.le_of_forall_coe_lt_imp_le fun t ht => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 ht)
    exact (EReal.coe_le_coe_iff.2 hq1.le).trans (le_apLiminf_of_hasDensity ((hx q).2.2.1 hq2))

/-- **A.e. approximate continuity** (Federer 2.9.13): if `u` is a.e.-measurable on a measurable set
`U`, then `u^∨(x) = u^∧(x) = u(x)` for a.e. `x ∈ U`. Values of `u` off `U` do not matter. -/
theorem ae_apLimsup_eq_and_apLiminf_eq {U : Set (Rn n)} (hU : MeasurableSet U)
    (hu : AEMeasurable u (volume.restrict U)) :
    ∀ᵐ x ∂volume, x ∈ U → apLimsup u x = u x ∧ apLiminf u x = u x := by
  set w := hu.mk u
  have hw : ∀ᵐ y ∂volume, y ∈ U → u y = w y := (ae_restrict_iff' hU).1 hu.ae_eq_mk
  filter_upwards [ae_apLimsup_eq_and_apLiminf_eq_of_measurable hu.measurable_mk,
    ae_hasDensity_compl_zero hU.nullMeasurableSet, hw] with x hx hUx hwx hxU
  have hD := hasDensity_setOf_ne_of_ae_eq_on (hUx hxU) hw
  rw [apLimsup_congr_of_hasDensity_ne hD, apLiminf_congr_of_hasDensity_ne hD, hwx hxU]
  exact hx

/-- Almost every point of `U` is a point of approximate continuity: `x ∉ S_u`. -/
theorem ae_notMem_jumpSet {U : Set (Rn n)} (hU : MeasurableSet U)
    (hu : AEMeasurable u (volume.restrict U)) : ∀ᵐ x ∂volume, x ∈ U → x ∉ jumpSet u := by
  filter_upwards [ae_apLimsup_eq_and_apLiminf_eq hU hu] with x hx hxU
  rw [notMem_jumpSet_iff, (hx hxU).1, (hx hxU).2]

/-- **`S_u` is Lebesgue-null in `U`** for `u` a.e.-measurable on a measurable `U`. -/
theorem volume_jumpSet_inter_eq_zero {U : Set (Rn n)} (hU : MeasurableSet U)
    (hu : AEMeasurable u (volume.restrict U)) : volume (jumpSet u ∩ U) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_notMem_jumpSet hU hu] with x hx hx'
  exact hx hx'.2 hx'.1

/-- **`S_u` is Lebesgue-null** for a.e.-measurable `u`. -/
theorem volume_jumpSet_eq_zero (hu : AEMeasurable u volume) : volume (jumpSet u) = 0 := by
  simpa using volume_jumpSet_inter_eq_zero MeasurableSet.univ (u := u) (by simpa using hu)

end AeContinuity

end GMTFoundations
