/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.ApproxLimit

/-!
# Approximate limits: composition, truncation, separated sets, one-sided limits

Calculus for the approximate limits `apLimsup`, `apLiminf` and the jump set `S_u = jumpSet u`
(`GMTFoundations/Defs/FreeDiscontinuity.lean`), continuing
`FreeDiscontinuity/ApproxLimit.lean`. All arguments are pure density calculus.

## Main results

* `apLimsup_comp_le_of_lt`, `le_apLimsup_comp_of_lt` (and `apLiminf` versions): bounds for
  `(φ ∘ u)^∨`, `(φ ∘ u)^∧` for monotone `φ`; `apLimsup_comp_of_eq`, `apLiminf_comp_of_eq`:
  `(φ ∘ u)^∨(x) = φ(u^∨(x))` when `u^∨(x)` is finite and `φ` is monotone and continuous there;
  `apLimsup_comp_of_eq_top`, `apLimsup_comp_of_eq_bot` (and `apLiminf` versions): the infinite
  cases, with `φ(±∞) = sup φ`, `inf φ`.
* `jumpSet_comp_subset`: `S_{φ ∘ u} ⊆ S_u` for monotone continuous `φ`;
  `jumpSet_comp_of_strictMono`: equality for strictly monotone continuous `φ`.
* `apLimsup_neg`, `apLiminf_neg`, `jumpSet_neg`, `jumpSet_const_mul_add_subset`,
  `jumpSet_const_mul_add`.
* `jumpSet_clamp`, `jumpSet_truncate`: `S_{T_k u} = S_u ∩ {u^∧ < k} ∩ {u^∨ > -k}` for `k > 0`
  (and likewise for clamps to `[a, b]`);
  `iUnion_jumpSet_truncate`: `⋃_k S_{T_k u} = S_u`.
* `mem_jumpSet_of_mem_essentialBoundary_sep` (separated sets): if `A ⊆ {u < s}`
  and `B ⊆ {u ≥ t}` a.e., `s < t`, and `x ∈ ∂ᵉA ∩ ∂ᵉB`, then `u^∧(x) ≤ s < t ≤ u^∨(x)`.
* `apLimsupWithin_eq_apLimsup` (relative limits on a set of density `1`);
  `IsApproxJumpPoint.apLimsupWithin_pos` etc.: on each half-space side of an approximate jump
  point the relative limits are the one-sided values; `IsApproxJumpPoint.mem_jumpSet`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Def 3.67, Def 4.28.
* H. Federer, *Geometric Measure Theory*, Springer, 1969, 2.9.12.
-/

@[expose] public section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {u : Rn n → ℝ} {x : Rn n} {φ : ℝ → ℝ}

/-! ### Composition with monotone maps -/

section Comp

/-- If `u^∨(x) < t` and `φ` is monotone then `(φ ∘ u)^∨(x) ≤ φ t`. -/
theorem apLimsup_comp_le_of_lt (hφ : Monotone φ) {t : ℝ} (ht : apLimsup u x < t) :
    apLimsup (fun y => φ (u y)) x ≤ φ t := by
  obtain ⟨s, hst, hs⟩ := apLimsup_lt_iff.1 ht
  refine (apLimsup_le_of_hasDensity (t := φ s) (hs.zero_of_subset fun y hy =>
    hφ.reflect_lt hy)).trans ?_
  exact EReal.coe_le_coe_iff.2 (hφ (EReal.coe_lt_coe_iff.1 hst).le)

/-- If `t < u^∨(x)` and `φ` is monotone then `φ t ≤ (φ ∘ u)^∨(x)`. -/
theorem le_apLimsup_comp_of_lt (hφ : Monotone φ) {t : ℝ} (ht : (t : EReal) < apLimsup u x) :
    (φ t : EReal) ≤ apLimsup (fun y => φ (u y)) x := by
  obtain ⟨s, hts, hs⟩ := lt_apLimsup_iff.1 ht
  refine EReal.le_of_forall_coe_lt_imp_le fun r hr => le_apLimsup_of_not_hasDensity fun h => hs ?_
  refine h.zero_of_subset fun y hy => ?_
  have hy : s < u y := hy
  exact (EReal.coe_lt_coe_iff.1 hr).trans_le
    ((hφ (EReal.coe_lt_coe_iff.1 hts).le).trans (hφ hy.le))

/-- If `t < u^∧(x)` and `φ` is monotone then `φ t ≤ (φ ∘ u)^∧(x)`. -/
theorem le_apLiminf_comp_of_lt (hφ : Monotone φ) {t : ℝ} (ht : (t : EReal) < apLiminf u x) :
    (φ t : EReal) ≤ apLiminf (fun y => φ (u y)) x := by
  obtain ⟨s, hts, hs⟩ := lt_apLiminf_iff.1 ht
  refine le_apLiminf_of_hasDensity (hs.zero_of_subset fun y hy => ?_)
  exact (hφ.reflect_lt hy).trans (EReal.coe_lt_coe_iff.1 hts)

/-- If `u^∧(x) < t` and `φ` is monotone then `(φ ∘ u)^∧(x) ≤ φ t`. -/
theorem apLiminf_comp_le_of_lt (hφ : Monotone φ) {t : ℝ} (ht : apLiminf u x < t) :
    apLiminf (fun y => φ (u y)) x ≤ φ t := by
  obtain ⟨s, hst, hs⟩ := apLiminf_lt_iff.1 ht
  refine EReal.le_of_forall_lt_coe_imp_le fun r hr => apLiminf_le_of_not_hasDensity fun h => hs ?_
  refine h.zero_of_subset fun y hy => ?_
  have hy : u y < s := hy
  exact ((hφ hy.le).trans (hφ (EReal.coe_lt_coe_iff.1 hst).le)).trans_lt
    (EReal.coe_lt_coe_iff.1 hr)

/-- **Composition, finite upper limit**: if `u^∨(x) = a ∈ ℝ` and `φ` is monotone and continuous
at `a`, then `(φ ∘ u)^∨(x) = φ a`. -/
theorem apLimsup_comp_of_eq (hφ : Monotone φ) {a : ℝ} (hc : ContinuousAt φ a)
    (ha : apLimsup u x = a) : apLimsup (fun y => φ (u y)) x = φ a := by
  refine le_antisymm (EReal.le_of_forall_lt_coe_imp_le fun r hr => ?_)
    (EReal.le_of_forall_coe_lt_imp_le fun r hr => ?_)
  · have hr : φ a < r := EReal.coe_lt_coe_iff.1 hr
    obtain ⟨t, htr, hat⟩ := (((hc.eventually (gt_mem_nhds hr)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi a))).exists
    exact (apLimsup_comp_le_of_lt hφ (by rw [ha]; exact EReal.coe_lt_coe_iff.2 hat)).trans
      (EReal.coe_le_coe_iff.2 htr.le)
  · have hr : r < φ a := EReal.coe_lt_coe_iff.1 hr
    obtain ⟨t, hrt, hta⟩ := (((hc.eventually (lt_mem_nhds hr)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio a))).exists
    exact (EReal.coe_le_coe_iff.2 hrt.le).trans
      (le_apLimsup_comp_of_lt hφ (by rw [ha]; exact EReal.coe_lt_coe_iff.2 hta))

/-- **Composition, finite lower limit**: if `u^∧(x) = a ∈ ℝ` and `φ` is monotone and continuous
at `a`, then `(φ ∘ u)^∧(x) = φ a`. -/
theorem apLiminf_comp_of_eq (hφ : Monotone φ) {a : ℝ} (hc : ContinuousAt φ a)
    (ha : apLiminf u x = a) : apLiminf (fun y => φ (u y)) x = φ a := by
  refine le_antisymm (EReal.le_of_forall_lt_coe_imp_le fun r hr => ?_)
    (EReal.le_of_forall_coe_lt_imp_le fun r hr => ?_)
  · have hr : φ a < r := EReal.coe_lt_coe_iff.1 hr
    obtain ⟨t, htr, hat⟩ := (((hc.eventually (gt_mem_nhds hr)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi a))).exists
    exact (apLiminf_comp_le_of_lt hφ (by rw [ha]; exact EReal.coe_lt_coe_iff.2 hat)).trans
      (EReal.coe_le_coe_iff.2 htr.le)
  · have hr : r < φ a := EReal.coe_lt_coe_iff.1 hr
    obtain ⟨t, hrt, hta⟩ := (((hc.eventually (lt_mem_nhds hr)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio a))).exists
    exact (EReal.coe_le_coe_iff.2 hrt.le).trans
      (le_apLiminf_comp_of_lt hφ (by rw [ha]; exact EReal.coe_lt_coe_iff.2 hta))

/-- **Composition, upper limit `+∞`** (with the monotone extension `φ(+∞) = sup φ`): if
`u^∨(x) = ⊤` and `φ` is monotone then `(φ ∘ u)^∨(x) = sup_t φ t`. -/
theorem apLimsup_comp_of_eq_top (hφ : Monotone φ) (h : apLimsup u x = ⊤) :
    apLimsup (fun y => φ (u y)) x = ⨆ t : ℝ, (φ t : EReal) := by
  refine le_antisymm (EReal.le_of_forall_lt_coe_imp_le fun r hr => ?_)
    (iSup_le fun t => le_apLimsup_comp_of_lt hφ (by rw [h]; exact EReal.coe_lt_top t))
  refine apLimsup_le_of_hasDensity (hasDensity_empty.zero_of_subset fun y hy => ?_)
  exact ((le_iSup (fun t : ℝ => (φ t : EReal)) (u y)).trans_lt hr).not_gt
    (EReal.coe_lt_coe_iff.2 hy)

/-- **Composition, upper limit `-∞`** (with `φ(-∞) = inf φ`): if `u^∨(x) = ⊥` and `φ` is monotone
then `(φ ∘ u)^∨(x) = inf_t φ t`. -/
theorem apLimsup_comp_of_eq_bot (hφ : Monotone φ) (h : apLimsup u x = ⊥) :
    apLimsup (fun y => φ (u y)) x = ⨅ t : ℝ, (φ t : EReal) := by
  refine le_antisymm
    (le_iInf fun t => apLimsup_comp_le_of_lt hφ (by rw [h]; exact EReal.bot_lt_coe t))
    (EReal.le_of_forall_coe_lt_imp_le fun r hr => le_apLimsup_of_not_hasDensity fun h0 => ?_)
  refine not_hasDensity_univ_zero (h0.zero_of_subset fun y _ => ?_)
  exact EReal.coe_lt_coe_iff.1 (hr.trans_le (iInf_le (fun t : ℝ => (φ t : EReal)) (u y)))

/-- **Composition, lower limit `+∞`**: if `u^∧(x) = ⊤` and `φ` is monotone then
`(φ ∘ u)^∧(x) = sup_t φ t`. -/
theorem apLiminf_comp_of_eq_top (hφ : Monotone φ) (h : apLiminf u x = ⊤) :
    apLiminf (fun y => φ (u y)) x = ⨆ t : ℝ, (φ t : EReal) := by
  refine le_antisymm
    (EReal.le_of_forall_lt_coe_imp_le fun r hr => apLiminf_le_of_not_hasDensity fun h0 => ?_)
    (iSup_le fun t => le_apLiminf_comp_of_lt hφ (by rw [h]; exact EReal.coe_lt_top t))
  refine not_hasDensity_univ_zero (h0.zero_of_subset fun y _ => ?_)
  exact EReal.coe_lt_coe_iff.1 ((le_iSup (fun t : ℝ => (φ t : EReal)) (u y)).trans_lt hr)

/-- **Composition, lower limit `-∞`**: if `u^∧(x) = ⊥` and `φ` is monotone then
`(φ ∘ u)^∧(x) = inf_t φ t`. -/
theorem apLiminf_comp_of_eq_bot (hφ : Monotone φ) (h : apLiminf u x = ⊥) :
    apLiminf (fun y => φ (u y)) x = ⨅ t : ℝ, (φ t : EReal) := by
  refine le_antisymm
    (le_iInf fun t => apLiminf_comp_le_of_lt hφ (by rw [h]; exact EReal.bot_lt_coe t))
    (EReal.le_of_forall_coe_lt_imp_le fun r hr => le_apLiminf_of_hasDensity ?_)
  refine hasDensity_empty.zero_of_subset fun y hy => ?_
  exact (hr.trans_le (iInf_le (fun t : ℝ => (φ t : EReal)) (u y))).not_gt
    (EReal.coe_lt_coe_iff.2 hy)

/-- At a jump point of `φ ∘ u` (`φ` monotone and continuous) there are levels `a`, `b` with
`φ a < φ b`, `u^∧(x) ≤ a` and `b ≤ u^∨(x)`. -/
theorem exists_of_mem_jumpSet_comp (hφ : Monotone φ) (hc : Continuous φ)
    (hx : x ∈ jumpSet (fun y => φ (u y))) :
    ∃ a b : ℝ, φ a < φ b ∧ apLiminf u x ≤ a ∧ (b : EReal) ≤ apLimsup u x := by
  obtain ⟨s₁, hs₁, hs₁'⟩ := EReal.lt_iff_exists_real_btwn.1 (show _ < _ from hx)
  obtain ⟨s₂, hs₁₂, hs₂⟩ := EReal.lt_iff_exists_real_btwn.1 hs₁'
  have hs₁₂ : s₁ < s₂ := EReal.coe_lt_coe_iff.1 hs₁₂
  have h₁ := not_hasDensity_of_apLiminf_lt hs₁
  have h₂ := not_hasDensity_of_lt_apLimsup hs₂
  obtain ⟨y₁, hy₁, -⟩ := nonempty_inter_ball_of_not_hasDensity_zero h₁ one_pos
  obtain ⟨y₂, hy₂, -⟩ := nonempty_inter_ball_of_not_hasDensity_zero h₂ one_pos
  have hy₁ : φ (u y₁) < s₁ := hy₁
  have hy₂ : s₂ < φ (u y₂) := hy₂
  have hle : u y₁ ≤ u y₂ := (hφ.reflect_lt (hy₁.trans (hs₁₂.trans hy₂))).le
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hle hc.continuousOn
    ⟨hy₁.le, (hs₁₂.trans hy₂).le⟩
  obtain ⟨b, -, hb⟩ := intermediate_value_Icc hle hc.continuousOn
    ⟨(hy₁.trans hs₁₂).le, hy₂.le⟩
  refine ⟨a, b, by rw [ha, hb]; exact hs₁₂, apLiminf_le_of_not_hasDensity fun h => h₁ ?_,
    le_apLimsup_of_not_hasDensity fun h => h₂ ?_⟩
  · exact h.zero_of_subset fun y hy => hφ.reflect_lt (show φ (u y) < φ a by rw [ha]; exact hy)
  · exact h.zero_of_subset fun y hy => hφ.reflect_lt (show φ b < φ (u y) by rw [hb]; exact hy)

/-- **`S_{φ ∘ u} ⊆ S_u`** for monotone continuous `φ`. -/
theorem jumpSet_comp_subset (hφ : Monotone φ) (hc : Continuous φ) :
    jumpSet (fun y => φ (u y)) ⊆ jumpSet u := fun x hx => by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_of_mem_jumpSet_comp hφ hc hx
  exact ha.trans_lt ((EReal.coe_lt_coe_iff.2 (hφ.reflect_lt hab)).trans_le hb)

/-- A sufficient condition for `x ∈ S_{φ ∘ u}`: levels `u^∧(x) < a`, `b < u^∨(x)` at which `φ`
separates: `φ t < φ a` for `t < a`, `φ b < φ t` for `t > b`, and `φ a < φ b`. -/
theorem mem_jumpSet_comp_of_lt {a b : ℝ} (hab : φ a < φ b) (ha : apLiminf u x < a)
    (hb : (b : EReal) < apLimsup u x) (hφa : ∀ t, t < a → φ t < φ a)
    (hφb : ∀ t, b < t → φ b < φ t) : x ∈ jumpSet (fun y => φ (u y)) := by
  have h₁ : apLiminf (fun y => φ (u y)) x ≤ φ a := apLiminf_le_of_not_hasDensity fun h =>
    not_hasDensity_of_apLiminf_lt ha (h.zero_of_subset fun y hy => hφa _ hy)
  have h₂ : (φ b : EReal) ≤ apLimsup (fun y => φ (u y)) x := le_apLimsup_of_not_hasDensity fun h =>
    not_hasDensity_of_lt_apLimsup hb (h.zero_of_subset fun y hy => hφb _ hy)
  exact h₁.trans_lt ((EReal.coe_lt_coe_iff.2 hab).trans_le h₂)

/-- **`S_{φ ∘ u} = S_u`** for strictly monotone continuous `φ`. -/
theorem jumpSet_comp_of_strictMono (hφ : StrictMono φ) (hc : Continuous φ) :
    jumpSet (fun y => φ (u y)) = jumpSet u := by
  refine (jumpSet_comp_subset hφ.monotone hc).antisymm fun x hx => ?_
  obtain ⟨a, ha, ha'⟩ := EReal.lt_iff_exists_real_btwn.1 (show _ < _ from hx)
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 ha'
  exact mem_jumpSet_comp_of_lt (hφ (EReal.coe_lt_coe_iff.1 hab)) ha hb (fun _ h => hφ h)
    (fun _ h => hφ h)

end Comp

/-! ### Negation and affine maps -/

section Affine

/-- `(-u)^∨ = -u^∧`. -/
theorem apLimsup_neg : apLimsup (fun y => -u y) x = -apLiminf u x := by
  refine eq_of_forall_lt_iff fun t => ?_
  rw [lt_apLimsup_iff, EReal.lt_neg_comm, apLiminf_lt_iff]
  constructor
  · rintro ⟨s, hts, hs⟩
    refine ⟨-s, ?_, fun h => hs (h.zero_of_subset fun y hy => ?_)⟩
    · rw [EReal.coe_neg]
      exact EReal.neg_lt_neg_iff.2 hts
    · have hy : s < -u y := hy
      change u y < -s
      linarith
  · rintro ⟨s, hst, hs⟩
    refine ⟨-s, ?_, fun h => hs (h.zero_of_subset fun y hy => ?_)⟩
    · rw [EReal.coe_neg]
      exact EReal.lt_neg_comm.1 hst
    · have hy : u y < s := hy
      change -s < -u y
      linarith

/-- `(-u)^∧ = -u^∨`. -/
theorem apLiminf_neg : apLiminf (fun y => -u y) x = -apLimsup u x := by
  have := apLimsup_neg (u := fun y => -u y) (x := x)
  simp only [neg_neg] at this
  rw [this, neg_neg]

/-- `S_{-u} = S_u`. -/
@[simp]
theorem jumpSet_neg : jumpSet (fun y => -u y) = jumpSet u := by
  ext x
  simp only [jumpSet, mem_ofPred_eq, apLimsup_neg, apLiminf_neg, EReal.neg_lt_neg_iff]

/-- `S_{αu + β} = S_u` for `α ≠ 0`. -/
theorem jumpSet_const_mul_add {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    jumpSet (fun y => α * u y + β) = jumpSet u := by
  rcases hα.lt_or_gt with hα | hα
  · have hmono : StrictMono fun t : ℝ => -α * t + β := fun a b h => by
      have : 0 < -α := neg_pos.2 hα
      simp only
      nlinarith
    have := jumpSet_comp_of_strictMono (u := fun y => -u y) (φ := fun t => -α * t + β) hmono
      (by fun_prop)
    simp only [neg_mul_neg, jumpSet_neg] at this
    exact this
  · exact jumpSet_comp_of_strictMono (φ := fun t => α * t + β)
      (fun a b h => by simp only; nlinarith) (by fun_prop)

/-- `S_{αu + β} ⊆ S_u`. -/
theorem jumpSet_const_mul_add_subset (α β : ℝ) :
    jumpSet (fun y => α * u y + β) ⊆ jumpSet u := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · exact (jumpSet_const_mul_add hα β).subset

end Affine

/-! ### Truncation -/

section Truncation

private theorem clamp_monotone (a b : ℝ) : Monotone fun t : ℝ => max a (min t b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min_right b h)

private theorem clamp_continuous (a b : ℝ) : Continuous fun t : ℝ => max a (min t b) := by
  fun_prop

/-- **Jump set of a clamp** (`a < b`): the clamp `max a (min u b)` of `u` to `[a, b]` has
`S = S_u ∩ {u^∧ < b} ∩ {u^∨ > a}`. -/
theorem jumpSet_clamp {a b : ℝ} (hab : a < b) :
    jumpSet (fun y => max a (min (u y) b)) =
      jumpSet u ∩ {x | apLiminf u x < b} ∩ {x | (a : EReal) < apLimsup u x} := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, q, hpq, hp, hq⟩ :=
      exists_of_mem_jumpSet_comp (clamp_monotone a b) (clamp_continuous a b) hx
    have hpq' : p < q := (clamp_monotone a b).reflect_lt hpq
    refine ⟨⟨hp.trans_lt ((EReal.coe_lt_coe_iff.2 hpq').trans_le hq), ?_⟩, ?_⟩
    · refine hp.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
      by_contra hpb
      have : max a (min p b) = b := by
        rw [min_eq_right (not_lt.1 hpb), max_eq_right hab.le]
      have : max a (min q b) ≤ b := max_le hab.le (min_le_right _ _)
      linarith
    · refine (EReal.coe_lt_coe_iff.2 ?_).trans_le hq
      by_contra hqa
      have : max a (min q b) = a := by
        rw [min_eq_left (by linarith), max_eq_left (not_lt.1 hqa)]
      have : a ≤ max a (min p b) := le_max_left _ _
      linarith
  · rintro ⟨⟨hx, hxb⟩, hxa⟩
    have hlt : max (apLiminf u x) (a : EReal) < min (apLimsup u x) (b : EReal) :=
      max_lt (lt_min hx hxb) (lt_min hxa (EReal.coe_lt_coe_iff.2 hab))
    obtain ⟨p, hp, hp'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    obtain ⟨q, hpq, hq⟩ := EReal.lt_iff_exists_real_btwn.1 hp'
    have hpq : p < q := EReal.coe_lt_coe_iff.1 hpq
    have hap : a < p := EReal.coe_lt_coe_iff.1 ((le_max_right _ _).trans_lt hp)
    have hqb : q < b := EReal.coe_lt_coe_iff.1 (hq.trans_le (min_le_right _ _))
    have hφp : max a (min p b) = p := by
      rw [min_eq_left (by linarith), max_eq_right hap.le]
    have hφq : max a (min q b) = q := by
      rw [min_eq_left hqb.le, max_eq_right (by linarith)]
    refine mem_jumpSet_comp_of_lt (φ := fun t => max a (min t b)) ?_
      ((le_max_left _ _).trans_lt hp) (hq.trans_le (min_le_left _ _)) (fun t ht => ?_)
      (fun t ht => ?_)
    · simp only [hφp, hφq]
      exact hpq
    · simp only [hφp]
      exact max_lt hap (min_lt_of_left_lt ht)
    · simp only [hφq]
      exact lt_max_of_lt_right (lt_min ht hqb)

/-- **Jump set of a truncation** (`k > 0`):
`S_{T_k u} = S_u ∩ {u^∧ < k} ∩ {u^∨ > -k}`. -/
theorem jumpSet_truncate {k : ℝ} (hk : 0 < k) :
    jumpSet (truncate k u) =
      jumpSet u ∩ {x | apLiminf u x < k} ∩ {x | ((-k : ℝ) : EReal) < apLimsup u x} :=
  jumpSet_clamp (by linarith)

/-- **`⋃_k S_{T_k u} = S_u`.** -/
theorem iUnion_jumpSet_truncate : ⋃ k : ℕ, jumpSet (truncate k u) = jumpSet u := by
  refine subset_antisymm (iUnion_subset fun k =>
    jumpSet_comp_subset (clamp_monotone (-k) k) (clamp_continuous (-k) k)) fun x hx => ?_
  have hx' : apLiminf u x < apLimsup u x := hx
  obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.1 (hx'.trans_le le_top)
  obtain ⟨r', -, hr'⟩ := EReal.lt_iff_exists_real_btwn.1 ((bot_le (a := apLiminf u x)).trans_lt hx')
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max r (-r')) 0)
  have hk0 : (0 : ℝ) < k := (le_max_right _ _).trans_lt hk
  have hkr : r < k := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hk
  have hkr' : -r' < k := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hk
  refine mem_iUnion.2 ⟨k, ?_⟩
  rw [jumpSet_truncate hk0]
  exact ⟨⟨hx, hr.trans (EReal.coe_lt_coe_iff.2 hkr)⟩,
    (EReal.coe_lt_coe_iff.2 (by linarith)).trans hr'⟩

end Truncation

/-! ### Separated sets -/

section Separated

/-- If `A ⊆ {u < s}` a.e. and `A` does not have density `0` at `x`, then `u^∧(x) ≤ s`. -/
theorem apLiminf_le_of_ae_lt {A : Set (Rn n)} {s : ℝ} (hA : ∀ᵐ y ∂volume, y ∈ A → u y < s)
    (hxA : ¬ HasDensity A x 0) : apLiminf u x ≤ s :=
  apLiminf_le_of_not_hasDensity fun h => hxA (h.zero_of_ae_subset (eventuallySubset_iff.2 hA))

/-- If `B ⊆ {u ≥ t}` a.e. and `B` does not have density `0` at `x`, then `t ≤ u^∨(x)`. -/
theorem le_apLimsup_of_ae_le {B : Set (Rn n)} {t : ℝ} (hB : ∀ᵐ y ∂volume, y ∈ B → t ≤ u y)
    (hxB : ¬ HasDensity B x 0) : (t : EReal) ≤ apLimsup u x :=
  EReal.le_of_forall_coe_lt_imp_le fun _ ht' => le_apLimsup_of_not_hasDensity fun h =>
    hxB (h.zero_of_ae_subset (eventuallySubset_iff.2 (hB.mono fun _ hy hyB =>
      (EReal.coe_lt_coe_iff.1 ht').trans_le (hy hyB))))

/-- **Separated sets give jump points**: if `A ⊆ {u < s}` and `B ⊆ {u ≥ t}` a.e., `s < t`, and
neither `A` nor `B` has density `0` at `x`, then `u^∧(x) ≤ s < t ≤ u^∨(x)`; in particular
`x ∈ S_u`. -/
theorem mem_jumpSet_of_not_hasDensity_sep {A B : Set (Rn n)} {s t : ℝ}
    (hA : ∀ᵐ y ∂volume, y ∈ A → u y < s) (hB : ∀ᵐ y ∂volume, y ∈ B → t ≤ u y) (hst : s < t)
    (hxA : ¬ HasDensity A x 0) (hxB : ¬ HasDensity B x 0) :
    apLiminf u x ≤ s ∧ (t : EReal) ≤ apLimsup u x ∧ x ∈ jumpSet u :=
  ⟨apLiminf_le_of_ae_lt hA hxA, le_apLimsup_of_ae_le hB hxB,
    (apLiminf_le_of_ae_lt hA hxA).trans_lt
      ((EReal.coe_lt_coe_iff.2 hst).trans_le (le_apLimsup_of_ae_le hB hxB))⟩

/-- **Separated sets give jump points** (essential-boundary form). -/
theorem mem_jumpSet_of_mem_essentialBoundary_sep {A B : Set (Rn n)} {s t : ℝ}
    (hA : ∀ᵐ y ∂volume, y ∈ A → u y < s) (hB : ∀ᵐ y ∂volume, y ∈ B → t ≤ u y) (hst : s < t)
    (hxA : x ∈ essentialBoundary A) (hxB : x ∈ essentialBoundary B) :
    apLiminf u x ≤ s ∧ (t : EReal) ≤ apLimsup u x ∧ x ∈ jumpSet u :=
  mem_jumpSet_of_not_hasDensity_sep hA hB hst hxA.1 hxB.1

end Separated

/-! ### Relative limits -/

section Within

variable {A : Set (Rn n)}

/-- `apLimsupWithin A u x ≤ u^∨(x)`. -/
theorem apLimsupWithin_le_apLimsup : apLimsupWithin A u x ≤ apLimsup u x :=
  EReal.le_of_forall_lt_coe_imp_le fun _ ht => by
    obtain ⟨s, hst, hs⟩ := apLimsup_lt_iff.1 ht
    exact (apLimsupWithin_le_of_hasDensity (hs.zero_of_subset inter_subset_left)).trans hst.le

/-- `u^∧(x) ≤ apLiminfWithin A u x`. -/
theorem apLiminf_le_apLiminfWithin : apLiminf u x ≤ apLiminfWithin A u x :=
  EReal.le_of_forall_coe_lt_imp_le fun _ ht => by
    obtain ⟨s, hts, hs⟩ := lt_apLiminf_iff.1 ht
    exact hts.le.trans (le_apLiminfWithin_of_hasDensity (hs.zero_of_subset inter_subset_left))

private theorem hasDensity_inter_iff_of_compl {E : Set (Rn n)} (hA : HasDensity Aᶜ x 0) :
    HasDensity (E ∩ A) x 0 ↔ HasDensity E x 0 :=
  ⟨fun h => (h.zero_union hA).zero_of_subset fun y hy => by
    by_cases hyA : y ∈ A
    · exact Or.inl ⟨hy, hyA⟩
    · exact Or.inr hyA, fun h => h.zero_of_subset inter_subset_left⟩

/-- **Relative limits on a set of density `1`** agree with the limits. -/
theorem apLimsupWithin_eq_apLimsup (hA : NullMeasurableSet A volume) (hx : HasDensity A x 1) :
    apLimsupWithin A u x = apLimsup u x := by
  have hAc := (hasDensity_compl_zero_iff hA).2 hx
  simp only [apLimsupWithin, apLimsup, hasDensity_inter_iff_of_compl hAc]

/-- **Relative limits on a set of density `1`** agree with the limits. -/
theorem apLiminfWithin_eq_apLiminf (hA : NullMeasurableSet A volume) (hx : HasDensity A x 1) :
    apLiminfWithin A u x = apLiminf u x := by
  have hAc := (hasDensity_compl_zero_iff hA).2 hx
  simp only [apLiminfWithin, apLiminf, hasDensity_inter_iff_of_compl hAc]

/-- If `u → a` in density on `A` (`{|u - a| > δ} ∩ A` has density `0` for every `δ > 0`) and `A`
does not have density `0` at `x`, both relative limits on `A` equal `a`. -/
theorem apLimsupWithin_eq_and_apLiminfWithin_eq {a : ℝ} (hA : ¬ HasDensity A x 0)
    (h : ∀ δ > 0, HasDensity ({y | δ < |u y - a|} ∩ A) x 0) :
    apLimsupWithin A u x = a ∧ apLiminfWithin A u x = a := by
  -- for `t > a`, `{u > t} ∩ A ⊆ {|u - a| > t - a} ∩ A`
  have hsup : apLimsupWithin A u x ≤ a := EReal.le_of_forall_lt_coe_imp_le fun t ht => by
    have ht : a < t := EReal.coe_lt_coe_iff.1 ht
    refine apLimsupWithin_le_of_hasDensity ((h (t - a) (by linarith)).zero_of_subset ?_)
    rintro y ⟨hy, hyA⟩
    have hy : t < u y := hy
    exact ⟨show t - a < |u y - a| from (by linarith : t - a < u y - a).trans_le (le_abs_self _),
      hyA⟩
  have hinf : (a : EReal) ≤ apLiminfWithin A u x := EReal.le_of_forall_coe_lt_imp_le fun t ht => by
    have ht : t < a := EReal.coe_lt_coe_iff.1 ht
    refine le_apLiminfWithin_of_hasDensity ((h (a - t) (by linarith)).zero_of_subset ?_)
    rintro y ⟨hy, hyA⟩
    have hy : u y < t := hy
    exact ⟨show a - t < |u y - a| by rw [abs_sub_comm]; exact
      (by linarith : a - t < a - u y).trans_le (le_abs_self _), hyA⟩
  have hle := apLiminfWithin_le_apLimsupWithin (u := u) hA
  exact ⟨le_antisymm hsup (hinf.trans hle), le_antisymm (hle.trans hsup) hinf⟩

private theorem not_hasDensity_halfSpace {ν : Rn n} (hν : ν ≠ 0) :
    ¬ HasDensity {y | 0 < ⟪y - x, ν⟫} x 0 := fun h =>
  not_hasDensity_zero_cone (x := x) hν (h.zero_of_subset fun y hy => by
    have hy : ‖ν‖ / 2 * ‖y - x‖ < ⟪ν, y - x⟫ := hy
    change 0 < ⟪y - x, ν⟫
    rw [real_inner_comm]
    exact lt_of_le_of_lt (by positivity) hy)

/-- **One-sided limits at an approximate jump point**, side `⟪y - x, ν⟫ > 0`: both relative
limits equal `a`. -/
theorem IsApproxJumpPoint.apLimsupWithin_pos {a b : ℝ} {ν : Rn n}
    (h : IsApproxJumpPoint u x a b ν) :
    apLimsupWithin {y | 0 < ⟪y - x, ν⟫} u x = a ∧ apLiminfWithin {y | 0 < ⟪y - x, ν⟫} u x = a :=
  apLimsupWithin_eq_and_apLiminfWithin_eq
    (not_hasDensity_halfSpace
      (by rintro rfl; exact absurd h.2.1 (by simp))) fun δ hδ => (h.2.2 δ hδ).1

/-- **One-sided limits at an approximate jump point**, side `⟪y - x, ν⟫ < 0`: both relative
limits equal `b`. -/
theorem IsApproxJumpPoint.apLimsupWithin_neg {a b : ℝ} {ν : Rn n}
    (h : IsApproxJumpPoint u x a b ν) :
    apLimsupWithin {y | ⟪y - x, ν⟫ < 0} u x = b ∧ apLiminfWithin {y | ⟪y - x, ν⟫ < 0} u x = b := by
  have hν : -ν ≠ 0 := by
    rintro hν
    rw [neg_eq_zero] at hν
    subst hν
    exact absurd h.2.1 (by simp)
  have hset : {y | ⟪y - x, ν⟫ < 0} = {y | 0 < ⟪y - x, -ν⟫} := by
    ext y
    simp only [mem_ofPred_eq, inner_neg_right, neg_pos]
  refine apLimsupWithin_eq_and_apLiminfWithin_eq ?_ fun δ hδ => (h.2.2 δ hδ).2
  rw [hset]
  exact not_hasDensity_halfSpace hν

/-- **Approximate jump points are in `S_u`** (`J_u ⊆ S_u`), with
`u^∧(x) ≤ b < a ≤ u^∨(x)`. -/
theorem IsApproxJumpPoint.mem_jumpSet {a b : ℝ} {ν : Rn n} (h : IsApproxJumpPoint u x a b ν) :
    x ∈ jumpSet u := by
  have h1 : (a : EReal) ≤ apLimsup u x :=
    h.apLimsupWithin_pos.1 ▸ apLimsupWithin_le_apLimsup
  have h2 : apLiminf u x ≤ b := h.apLimsupWithin_neg.2 ▸ apLiminf_le_apLiminfWithin
  exact h2.trans_lt ((EReal.coe_lt_coe_iff.2 h.1).trans_le h1)

end Within

end GMTFoundations
