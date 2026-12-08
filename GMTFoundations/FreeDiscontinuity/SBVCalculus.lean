/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.SBVStructure
public import GMTFoundations.Statements.FreeDiscontinuity
import GMTFoundations.BV.MeasureCompare
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.ApproxLimitCalculus
import GMTFoundations.FreeDiscontinuity.DensityCalculus
import GMTFoundations.FreeDiscontinuity.DiffuseNull
import GMTFoundations.FreeDiscontinuity.GSBV
import GMTFoundations.FreeDiscontinuity.JumpPart
import GMTFoundations.FreeDiscontinuity.Zigzag

/-!
# SBV calculus: sums with absolutely continuous summands, and the Lipschitz chain rule

Let `V ⊆ ℝⁿ` be open, `n ≥ 2`, and write `μ_w = bvMeasure V w = |Dw|⌊V`, `S_w = jumpSet w`.
`v ∈ SBV(V)` means `v ∈ BV(V)` and `μ_v` vanishes on Lebesgue-null sets off `S_v`
(`isSBV_iff_bvMeasure_null`), that is `D^c v = 0` (AFP Ch. 4).

## Main results

* `hausdorffN_jumpSet_inter_eq_zero_of_bvMeasure_ac`: if `|Db| ≪ ℒⁿ` on `V` then
  `ℋ^{n-1}(S_b ∩ V) = 0` (the jump formula `|Db|⌊S_b = (b^∨ - b^∧) ℋ^{n-1}⌊S_b` has a positive
  density on `S_b` while `S_b` is Lebesgue-null).
* `IsSBV.add_of_bvMeasure_ac`: `a ∈ SBV(V)`, `b ∈ BV(V)` with `|Db| ≪ ℒⁿ` give `a + b ∈ SBV(V)`.
* `IsSBV.comp_lipschitz`, `IsSBVLoc.comp_lipschitz`, `sbvLipschitzComp`: the Lipschitz chain rule
  in SBV (`SBVLipschitzCompStatement`, AFP Ch. 3), proved as stated;
  `IsSBV.truncate`, `IsSBVLoc.truncate`, `IsSBVLoc.clamp`: truncations and clamps.
* `bvMeasure_null_of_hausdorffN_null_of_locallyIntegrableOn`,
  `bvMeasure_diff_jumpSet_eq_zero_of_sigmaFinite_of_locallyIntegrableOn`,
  `bvMeasure_null_of_apLimsup_mem_diff_jumpSet`: the null-set lemmas of `BV/CoareaMeasure.lean`,
  `FreeDiscontinuity/DiffuseNull.lean` and `FreeDiscontinuity/Zigzag.lean` without the measurability
  hypothesis.

## Proofs

The proofs differ from AFP's (which go through one-sided traces, AFP Ch. 3, and the chain rule
for the Cantor part, AFP Ch. 3).

*Sum.* For a Lebesgue-null `Z ⊆ V \ S_{a+b}`: `μ_{a+b} ≤ μ_a + μ_b` and `μ_b ≪ ℒⁿ`, so only `μ_a`
matters; `μ_a(Z \ S_a) = 0` since `a` is SBV; and `Z ∩ S_a ⊆ S_b` unless `(a+b)^∨ = ±∞` at the
point: where `a + b` and `b` are approximately continuous, so is `a = (a + b) - b`, provided the
limit of `a + b` is finite (`notMem_jumpSet_of_add`; with an infinite limit for `b` and a finite
one for `a + b` the function `a` tends to `∓∞`). The points where `(a + b)^∨ = ±∞` off `S_{a+b}`
are not charged by `μ_{a+b}` (coarea), and `ℋ^{n-1}(S_b ∩ V) = 0` kills the rest.

*Chain rule.* `μ_{φ∘v} ≤ L μ_v` (`BV/MeasureCompare.lean`) handles `Z \ S_v`; on
`Z ∩ S_v ⊆ (S_v ∩ V) \ S_{φ∘v}`, a set on which `ℋ^{n-1}` is σ-finite
(`FreeDiscontinuity/JumpPart.lean`), the diffuse part `μ_{φ∘v}⌊(ℝⁿ \ S_{φ∘v})` vanishes
(`FreeDiscontinuity/DiffuseNull.lean`, AFP Ch. 3).

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.84, 3.96, 3.99, Prop 3.92, Def 4.1.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ} {U V : Set (Rn n)} {u v w a b s : Rn n → ℝ} {x : Rn n}

/-! ### The null-set lemmas without measurability -/

section NullSets

/-- `|Du|` does not charge `ℋ^{n-1}`-null sets, for `u` locally integrable with locally finite
variation (no measurability hypothesis; cf. `bvMeasure_null_of_hausdorffN_null`). -/
theorem bvMeasure_null_of_hausdorffN_null_of_locallyIntegrableOn (hn : 2 ≤ n) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {N : Set (Rn n)}
    (hN : hausdorffN n (n - 1) N = 0) : bvMeasure U u N = 0 := by
  obtain ⟨w, hwm, -, hwi, hwv, hμ, -⟩ := exists_measurable_ae_eq_on_of_locallyIntegrableOn hU hu hv
  rw [← hμ]
  exact bvMeasure_null_of_hausdorffN_null hn hU hwm hwi hwv hN

/-- The diffuse part of `|Du|` does not charge `ℋ^{n-1}`-σ-finite Borel subsets `A ⊆ U`, for `u`
locally integrable with locally finite variation (no measurability hypothesis; cf.
`bvMeasure_diff_jumpSet_eq_zero_of_sigmaFinite`). -/
theorem bvMeasure_diff_jumpSet_eq_zero_of_sigmaFinite_of_locallyIntegrableOn (hn : 2 ≤ n)
    (hU : IsOpen U) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {A : Set (Rn n)} (hA : MeasurableSet A) (hAU : A ⊆ U)
    [SigmaFinite ((hausdorffN n (n - 1)).restrict A)] :
    bvMeasure U u (A \ jumpSet u) = 0 := by
  obtain ⟨w, hwm, -, hwi, hwv, hμ, hJ⟩ := exists_measurable_ae_eq_on_of_locallyIntegrableOn hU hu hv
  have : A \ jumpSet u = A \ jumpSet w := by
    ext x
    refine and_congr_right fun hxA => not_congr ?_
    have := Set.ext_iff.1 hJ x
    simp only [mem_inter_iff, hAU hxA, and_true] at this
    exact this.symm
  rw [this, ← hμ]
  exact bvMeasure_diff_jumpSet_eq_zero_of_sigmaFinite hn hU hwm hwi hwv hA

/-- A subset `A ⊆ U` of finite `ℋ^{n-1}` measure outside `S_u` is not charged by `|Du|`
(no measurability hypothesis). -/
theorem bvMeasure_diff_jumpSet_eq_zero_of_hausdorffN_ne_top_of_locallyIntegrableOn (hn : 2 ≤ n)
    (hU : IsOpen U) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {A : Set (Rn n)} (hAU : A ⊆ U) (hA : hausdorffN n (n - 1) A ≠ ∞) :
    bvMeasure U u (A \ jumpSet u) = 0 := by
  obtain ⟨w, hwm, -, hwi, hwv, hμ, hJ⟩ := exists_measurable_ae_eq_on_of_locallyIntegrableOn hU hu hv
  have : A \ jumpSet u = A \ jumpSet w := by
    ext x
    refine and_congr_right fun hxA => not_congr ?_
    have := Set.ext_iff.1 hJ x
    simp only [mem_inter_iff, hAU hxA, and_true] at this
    exact this.symm
  rw [this, ← hμ]
  exact bvMeasure_diff_jumpSet_eq_zero_of_hausdorffN_ne_top hn hU hwm hwi hwv hA

/-- `|Du|` does not charge a set `Z ⊆ U` off `S_u` on which `u^∨ = ±∞` (no measurability
hypothesis; cf. `bvMeasure_apLimsup_preimage_bot_top_diff_jumpSet`). -/
theorem bvMeasure_null_of_apLimsup_mem_diff_jumpSet (hn : 2 ≤ n) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {Z : Set (Rn n)}
    (hZU : Z ⊆ U) (hZ : ∀ x ∈ Z, x ∉ jumpSet u ∧ (apLimsup u x = ⊥ ∨ apLimsup u x = ⊤)) :
    bvMeasure U u Z = 0 := by
  obtain ⟨w, hwm, hw, hwi, hwv, hμ, -⟩ :=
    exists_measurable_ae_eq_on_of_locallyIntegrableOn hU hu hv
  rw [← hμ]
  refine measure_mono_null (fun x hx => ?_)
    (bvMeasure_apLimsup_preimage_bot_top_diff_jumpSet hn hU hwm hwi hwv)
  have hxU := hZU hx
  have hd := hasDensity_setOf_ne_of_ae_eq_on (hasDensity_compl_zero_of_isOpen hU hxU) hw
  obtain ⟨h1, h2⟩ := hZ x hx
  have hS : x ∉ jumpSet w := by
    rw [← mem_jumpSet_congr_of_hasDensity_ne hd]; exact h1
  refine ⟨?_, hS⟩
  rw [mem_preimage, ← apLimsup_congr_of_hasDensity_ne hd]
  simpa using h2

end NullSets

/-! ### `ℋ^{n-1}(S_b) = 0` when `|Db| ≪ ℒⁿ` -/

/-- The jump size is positive on the jump set. -/
theorem jumpSize_pos_of_mem_jumpSet (hx : x ∈ jumpSet u) : 0 < jumpSize u x := by
  rw [jumpSize, EReal.toENNReal_pos_iff, EReal.sub_pos]
  exact hx

/-- **`ℋ^{n-1}(S_b ∩ V) = 0` if `|Db| ≪ ℒⁿ`.** The jump formula gives
`|Db|(S_b ∩ V) = ∫_{S_b ∩ V} (b^∨ - b^∧) dℋ^{n-1}` with a positive integrand, while
`S_b ∩ V` is Lebesgue-null, hence `|Db|`-null. -/
theorem hausdorffN_jumpSet_inter_eq_zero_of_bvMeasure_ac (hn : 2 ≤ n) (hV : IsOpen V)
    (hb : LocallyIntegrableOn b V) (hbv : HasLocallyFiniteVariation V b)
    (hac : bvMeasure V b ≪ volume) : hausdorffN n (n - 1) (jumpSet b ∩ V) = 0 := by
  have hB : MeasurableSet (jumpSet b ∩ V) := (measurableSet_jumpSet b).inter hV.measurableSet
  have h0 : bvMeasure V b (jumpSet b ∩ V) = 0 :=
    hac (volume_jumpSet_inter_eq_zero hV.measurableSet hb.aestronglyMeasurable.aemeasurable)
  rw [bvMeasure_eq_setLIntegral_jumpSize hn hV hb hbv hB subset_rfl,
    lintegral_eq_zero_iff (measurable_jumpSize b)] at h0
  have h1 := (ae_restrict_iff' hB).1 h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1] with x hx hxB
  exact (jumpSize_pos_of_mem_jumpSet hxB.1).ne' (hx hxB)

/-! ### Total variation of a sum -/

/-- `TV(u + v; V) ≤ TV(u; V) + TV(v; V)` for `u, v ∈ L¹_loc(V)`. -/
theorem totalVariationOn_add_le (hu : LocallyIntegrableOn u V) (hv : LocallyIntegrableOn v V) :
    totalVariationOn V (u + v) ≤ totalVariationOn V u + totalVariationOn V v := by
  refine iSup₂_le fun ψ hψ => ?_
  obtain ⟨hψ1, hψc, hψV, hψn⟩ := hψ
  rw [setIntegral_mul_divergence_eq_integral _ hψV]
  have e : ∫ x, (u + v) x * divergence ψ x =
      (∫ x, u x * divergence ψ x) + ∫ x, v x * divergence ψ x := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add (integrable_mul_divergence hu hψ1 hψc hψV)
      (integrable_mul_divergence hv hψ1 hψc hψV)
  rw [e]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (ofReal_integral_mul_divergence_le_totalVariationOn ⟨hψ1, hψc, hψV, hψn⟩ u)
    (ofReal_integral_mul_divergence_le_totalVariationOn ⟨hψ1, hψc, hψV, hψn⟩ v))

/-! ### The Lipschitz chain rule -/

section Lipschitz

variable {φ : ℝ → ℝ} {L : ℝ≥0}

/-- **Lipschitz chain rule in `SBV(V)`** (AFP Ch. 3) on a bounded open set:
if `v ∈ SBV(V)` and `φ` is `L`-Lipschitz, then `φ ∘ v ∈ SBV(V)`. -/
theorem IsSBV.comp_lipschitz (hn : 2 ≤ n) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hv : IsSBV V v) (hφ : LipschitzWith L φ) : IsSBV V (φ ∘ v) := by
  have hvi : LocallyIntegrableOn v V := hv.1.1.locallyIntegrableOn
  have hvl := hv.1.hasLocallyFiniteVariation hV
  have hwi : LocallyIntegrableOn (φ ∘ v) V := LocallyIntegrableOn.comp_lipschitz' hvi hφ
  have hwl : HasLocallyFiniteVariation V (φ ∘ v) := hvl.comp_lipschitz hvi hφ
  -- integrability on the bounded set `V`
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hint : IntegrableOn (φ ∘ v) V :=
    ((hv.1.1.norm.const_mul (L : ℝ)).add (integrable_const ‖φ 0‖)).mono'
      (hφ.continuous.comp_aestronglyMeasurable hv.1.1.aestronglyMeasurable)
      (.of_forall fun x => by
        have := hφ.dist_le_mul (v x) 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
        simp only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (φ (v x)) (φ 0)])
  have hTV : totalVariationOn V (φ ∘ v) < ∞ :=
    (totalVariationOn_comp_le hV hvi hφ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv.1.2)
  have hmem : MemBV V (φ ∘ v) := ⟨hint, hTV⟩
  refine (isSBV_iff_bvMeasure_null hV).2 ⟨hmem, fun Z hZ hZ0 => ?_⟩
  have hsv := (isSBV_iff_bvMeasure_null hV).1 hv
  have h1 : bvMeasure V (φ ∘ v) (Z \ jumpSet v) = 0 := by
    have hle := Measure.le_iff'.1 (bvMeasure_comp_le hV hvi hvl hφ) (Z \ jumpSet v)
    rw [Measure.coe_nnreal_smul_apply,
      hsv.2 (Z \ jumpSet v) (sdiff_subset_sdiff_left (hZ.trans sdiff_subset))
        (measure_mono_null sdiff_subset hZ0), mul_zero] at hle
    exact nonpos_iff_eq_zero.1 hle
  have h2 : bvMeasure V (φ ∘ v) (Z ∩ jumpSet v) = 0 := by
    have := sigmaFinite_hausdorffN_restrict_jumpSet hn hV hvi hvl
    refine measure_mono_null (fun x hx => ?_)
      (bvMeasure_diff_jumpSet_eq_zero_of_sigmaFinite_of_locallyIntegrableOn hn hV hwi hwl
        ((measurableSet_jumpSet v).inter hV.measurableSet) inter_subset_right
        (A := jumpSet v ∩ V))
    exact ⟨⟨hx.2, (hZ hx.1).1⟩, (hZ hx.1).2⟩
  refine nonpos_iff_eq_zero.1 ?_
  calc bvMeasure V (φ ∘ v) Z ≤ bvMeasure V (φ ∘ v) (Z \ jumpSet v) +
        bvMeasure V (φ ∘ v) (Z ∩ jumpSet v) := by
        exact (measure_mono (sdiff_union_inter Z (jumpSet v)).symm.subset).trans
          (measure_union_le _ _)
    _ = 0 := by rw [h1, h2, add_zero]

/-- **The Lipschitz chain rule in `SBV_loc`** (`SBVLipschitzCompStatement`). -/
theorem IsSBVLoc.comp_lipschitz (hn : 2 ≤ n) (hv : IsSBVLoc U v)
    (hφ : LipschitzWith L φ) : IsSBVLoc U (φ ∘ v) :=
  fun _ hV hVU => (hv _ hV hVU).comp_lipschitz hn hV (hVU.1.isBounded.subset subset_closure) hφ

/-- Clamps `max a (min v b)` of `v ∈ SBV(V)` are in `SBV(V)` on a bounded open set. -/
theorem IsSBV.clamp (hn : 2 ≤ n) (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hv : IsSBV V v)
    (a b : ℝ) : IsSBV V (fun y => max a (min (v y) b)) :=
  hv.comp_lipschitz (φ := fun t => max a (min t b)) hn hV hVb (lipschitzWith_max_min a b)

/-- Truncations `T_k v` of `v ∈ SBV(V)` are in `SBV(V)` on a bounded open set. -/
theorem IsSBV.truncate (hn : 2 ≤ n) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hv : IsSBV V v) (k : ℝ) : IsSBV V (GMTFoundations.truncate k v) :=
  hv.clamp hn hV hVb (-k) k

/-- Clamps `max a (min v b)` of `v ∈ SBV_loc(U)` are in `SBV_loc(U)`. -/
theorem IsSBVLoc.clamp (hn : 2 ≤ n) (hv : IsSBVLoc U v) (a b : ℝ) :
    IsSBVLoc U (fun y => max a (min (v y) b)) :=
  hv.comp_lipschitz (φ := fun t => max a (min t b)) hn (lipschitzWith_max_min a b)

/-- Truncations `T_k v` of `v ∈ SBV_loc(U)` are in `SBV_loc(U)`. -/
theorem IsSBVLoc.truncate (hn : 2 ≤ n) (hv : IsSBVLoc U v) (k : ℝ) :
    IsSBVLoc U (GMTFoundations.truncate k v) :=
  hv.clamp hn (-k) k

/-- **The Lipschitz chain rule in SBV**, as stated in `SBVLipschitzCompStatement` (AFP
Thms 3.96, 3.99, Def 4.1). -/
theorem sbvLipschitzComp : SBVLipschitzCompStatement n := by
  intro hn U hU v φ L hφ hv
  exact hv.comp_lipschitz hn hφ

end Lipschitz

/-! ### Sums with absolutely continuous summands -/

section Sum

private theorem hasDensity_gt_of_apLimsup_lt {t : ℝ} (h : apLimsup u x < t) :
    HasDensity {y | t < u y} x 0 := by
  obtain ⟨r, hr, hd⟩ := apLimsup_lt_iff.1 h
  exact hd.zero_of_subset fun y hy => (EReal.coe_lt_coe_iff.1 hr).trans (show t < u y from hy)

private theorem hasDensity_lt_of_lt_apLiminf {t : ℝ} (h : (t : EReal) < apLiminf u x) :
    HasDensity {y | u y < t} x 0 := by
  obtain ⟨r, hr, hd⟩ := lt_apLiminf_iff.1 h
  exact hd.zero_of_subset fun y hy => (show u y < t from hy).trans (EReal.coe_lt_coe_iff.1 hr)

/-- If `s = a + b` has `s^∨ < ∞` at `x` and `b → +∞` in density, then `a → -∞`. -/
private theorem apLimsup_eq_bot_of_add (hsab : ∀ y, s y = a y + b y) (hs : apLimsup s x < ⊤)
    (hb : apLiminf b x = ⊤) : apLimsup a x = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro t
  obtain ⟨q, hq, -⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  have h1 := hasDensity_gt_of_apLimsup_lt hq
  have h2 : HasDensity {y | b y < q - (t - 1)} x 0 :=
    hasDensity_lt_of_lt_apLiminf (by rw [hb]; exact EReal.coe_lt_top _)
  refine apLimsup_lt_iff.2 ⟨t - 1, EReal.coe_lt_coe_iff.2 (by linarith),
    (h1.union_zero h2).mono_zero fun y hy => ?_⟩
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hy
  have := hsab y
  linarith [hcon.1, hcon.2]

/-- If `s = a + b` and `s`, `b` have finite approximate limits `d`, `c` at `x` then
`a^∨ ≤ d - c`. -/
private theorem apLimsup_le_of_add {d c : ℝ} (hsab : ∀ y, s y = a y + b y)
    (hs : apLimsup s x = d) (hb : apLiminf b x = c) : apLimsup a x ≤ ((d - c : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_coe_imp_le fun t ht => ?_
  have ht' : d - c < t := EReal.coe_lt_coe_iff.1 ht
  have hε : 0 < (t - (d - c)) / 3 := by linarith
  have h1 : HasDensity {y | d + (t - (d - c)) / 3 < s y} x 0 :=
    hasDensity_gt_of_apLimsup_lt (by rw [hs]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  have h2 : HasDensity {y | b y < c - (t - (d - c)) / 3} x 0 :=
    hasDensity_lt_of_lt_apLiminf (by rw [hb]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  refine apLimsup_le_of_hasDensity ((h1.union_zero h2).mono_zero fun y hy => ?_)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hy
  have := hsab y
  linarith [hcon.1, hcon.2]

/-- Companion of `apLimsup_le_of_add`: `d - c ≤ a^∧`. -/
private theorem le_apLiminf_of_add {d c : ℝ} (hsab : ∀ y, s y = a y + b y)
    (hs : apLiminf s x = d) (hb : apLimsup b x = c) : ((d - c : ℝ) : EReal) ≤ apLiminf a x := by
  refine EReal.le_of_forall_coe_lt_imp_le fun t ht => ?_
  have ht' : t < d - c := EReal.coe_lt_coe_iff.1 ht
  have hε : 0 < ((d - c) - t) / 3 := by linarith
  have h1 : HasDensity {y | s y < d - ((d - c) - t) / 3} x 0 :=
    hasDensity_lt_of_lt_apLiminf (by rw [hs]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  have h2 : HasDensity {y | c + ((d - c) - t) / 3 < b y} x 0 :=
    hasDensity_gt_of_apLimsup_lt (by rw [hb]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  refine le_apLiminf_of_hasDensity ((h1.union_zero h2).mono_zero fun y hy => ?_)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hy
  have := hsab y
  linarith [hcon.1, hcon.2]

/-- **Approximate continuity of a difference.** If `s = a + b`, `s` and `b` are approximately
continuous at `x` (`x ∉ S_s ∪ S_b`) and the approximate limit of `s` is finite, then `a` is
approximately continuous at `x`: `x ∉ S_a`. (If the limit of `b` is infinite, `a` tends to `∓∞`.
Without finiteness of the limit of `s` the statement is false: `a` is unconstrained where both
`s` and `b` tend to `+∞`.) -/
theorem notMem_jumpSet_of_add (hsab : ∀ y, s y = a y + b y) (hsS : x ∉ jumpSet s)
    (hbS : x ∉ jumpSet b) (hs₁ : apLimsup s x ≠ ⊥) (hs₂ : apLimsup s x ≠ ⊤) :
    x ∉ jumpSet a := by
  have hs1 : apLiminf s x = apLimsup s x := notMem_jumpSet_iff.1 hsS
  have hb1 : apLiminf b x = apLimsup b x := notMem_jumpSet_iff.1 hbS
  obtain ⟨d, hd⟩ : ∃ d : ℝ, apLimsup s x = d := ⟨_, (EReal.coe_toReal hs₂ hs₁).symm⟩
  rw [notMem_jumpSet_iff]
  by_cases hbT : apLimsup b x = ⊤
  · have hA := apLimsup_eq_bot_of_add hsab (lt_top_iff_ne_top.2 hs₂) (hb1.trans hbT)
    rw [hA]
    exact le_bot_iff.1 (apLiminf_le_apLimsup.trans hA.le)
  by_cases hbB : apLimsup b x = ⊥
  · have hA := apLimsup_eq_bot_of_add (s := fun y => -s y) (a := fun y => -a y)
      (b := fun y => -b y) (x := x) (fun y => by rw [hsab y]; ring)
      (by rw [apLimsup_neg, hs1, hd, ← EReal.coe_neg]; exact EReal.coe_lt_top _)
      (by rw [apLiminf_neg, hbB]; rfl)
    rw [apLimsup_neg, EReal.neg_eq_bot_iff] at hA
    have h := apLiminf_le_apLimsup (u := a) (x := x)
    rw [hA] at h ⊢
    exact (top_le_iff.1 h).symm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, apLimsup b x = c := ⟨_, (EReal.coe_toReal hbT hbB).symm⟩
  exact le_antisymm apLiminf_le_apLimsup
    ((apLimsup_le_of_add hsab hd (hb1.trans hc)).trans
      (le_apLiminf_of_add hsab (hs1.trans hd) hc))

/-- **SBV plus an absolutely continuous BV summand** (the sum lemma used for `gsbvSobolevShift`): if
`a ∈ SBV(V)`, `b ∈ BV(V)` and `|Db| ≪ ℒⁿ` on `V`, then `a + b ∈ SBV(V)`. -/
theorem IsSBV.add_of_bvMeasure_ac (hn : 2 ≤ n) (hV : IsOpen V) (ha : IsSBV V a) (hb : MemBV V b)
    (hac : bvMeasure V b ≪ volume) : IsSBV V (a + b) := by
  have hai := ha.1.1.locallyIntegrableOn
  have hbi := hb.1.locallyIntegrableOn
  have hal := ha.1.hasLocallyFiniteVariation hV
  have hbl := hb.hasLocallyFiniteVariation hV
  have hsmem : MemBV V (a + b) :=
    ⟨ha.1.1.add hb.1, (totalVariationOn_add_le hai hbi).trans_lt
      (ENNReal.add_lt_top.2 ⟨ha.1.2, hb.2⟩)⟩
  have hsi := hsmem.1.locallyIntegrableOn
  have hsl := hsmem.hasLocallyFiniteVariation hV
  refine (isSBV_iff_bvMeasure_null hV).2 ⟨hsmem, fun Z hZ hZ0 => ?_⟩
  have hsa := ((isSBV_iff_bvMeasure_null hV).1 ha).2
  have hle := Measure.le_iff'.1 (bvMeasure_add_le hV hai hbi hal hbl)
  -- the points where `(a + b)^∨ = ±∞`
  have h1 : bvMeasure V (a + b) (Z ∩ {x | apLimsup (a + b) x = ⊥ ∨ apLimsup (a + b) x = ⊤}) = 0 :=
    bvMeasure_null_of_apLimsup_mem_diff_jumpSet hn hV hsi hsl
      (inter_subset_left.trans (hZ.trans sdiff_subset)) fun x hx => ⟨(hZ hx.1).2, hx.2⟩
  have h2 : bvMeasure V (a + b) (jumpSet b ∩ V) = 0 :=
    bvMeasure_null_of_hausdorffN_null_of_locallyIntegrableOn hn hV hsi hsl
      (hausdorffN_jumpSet_inter_eq_zero_of_bvMeasure_ac hn hV hbi hbl hac)
  have hZ1 : volume (Z \ jumpSet a) = 0 := measure_mono_null sdiff_subset hZ0
  have h3 : bvMeasure V (a + b) (Z \ jumpSet a) = 0 := by
    refine nonpos_iff_eq_zero.1 ((hle _).trans ?_)
    rw [add_apply, hsa (Z \ jumpSet a) (sdiff_subset_sdiff_left (hZ.trans sdiff_subset))
      hZ1, hac hZ1, add_zero]
  refine measure_mono_null (fun x hx => ?_)
    (measure_union_null (measure_union_null h1 h2) h3)
  by_cases hN : apLimsup (a + b) x = ⊥ ∨ apLimsup (a + b) x = ⊤
  · exact Or.inl (Or.inl ⟨hx, hN⟩)
  by_cases haS : x ∈ jumpSet a
  · refine Or.inl (Or.inr ⟨?_, (hZ hx).1⟩)
    by_contra hbS
    exact notMem_jumpSet_of_add (s := a + b) (fun y => rfl) (hZ hx).2 hbS
      (fun h => hN (Or.inl h)) (fun h => hN (Or.inr h)) haS
  · exact Or.inr ⟨hx, haS⟩

end Sum

end GMTFoundations
