/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.CoareaMeasure
public import GMTFoundations.Defs.FreeDiscontinuity
import GMTFoundations.BV.MeasureCompare
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.ApproxLimitCalculus
import GMTFoundations.FreeDiscontinuity.DensityCalculus
import GMTFoundations.FreeDiscontinuity.DiffuseNull
import GMTFoundations.FreeDiscontinuity.JumpStructure
import GMTFoundations.Perimeter.ReducedBoundary
import GMTFoundations.Perimeter.SetOps

/-!
# The zigzag chain rule on the diffuse part

For `ε > 0` the zigzag `ζ_ε(t) = dist(t, 2εℤ)` is `1`-Lipschitz, takes values in `[0, ε]`, and is
affine of slope `±1` on each interval `(kε, (k+1)ε)`, `k ∈ ℤ`. For `u` measurable, locally
integrable with locally finite variation on an open `U ⊆ ℝⁿ` (`n ≥ 2`), it does not change the
derivative measure off the jump set:

  `|D(ζ_ε ∘ u)|(B) = |Du|(B)` for every Borel `B ⊆ U \ S_u`.

This is the special case of the chain rule (AFP Ch. 3) used in Ambrosio's closure theorem
(`FreeDiscontinuity/Closure/Ambrosio.lean`): there `|D(ζ_ε ∘ u)|` is bounded on Lebesgue-null sets
by `ε λ`, which shows that the limit has no Cantor part without the general chain rule.

## Proof

Write `w = ζ_ε ∘ u` and `ũ = apLimsup u`.

* `|Dw| ≤ |Du|` (`bvMeasure_comp_le`, `ζ_ε` is `1`-Lipschitz), so `|Dw|` vanishes on the
  `|Du|`-null set of points `x ∉ S_u` with `ũ(x) ∈ εℤ ∪ {±∞}`
  (`bvMeasure_preimage_countable_eq_zero`; the infinite values by the coarea formula). The rest
  of `B` splits into the Borel sets `B_k = B ∩ ũ⁻¹(kε, (k+1)ε)`.
* On `B_k` with `k = 2m` even, `ζ_ε(t) = t - 2mε` near `ũ(x)`, and `u` is approximately
  continuous at every `x ∈ B_k`. So for `s ∈ (0, ε)` the sets `{w > s}` and `{u > 2mε + s}`
  agree on a set whose complement has density `0` at `x`, and
  `x ∈ ∂ᵉ{w > s} ↔ x ∈ ∂ᵉ{u > 2mε + s}`. The coarea formula
  (`bvMeasure_eq_lintegral_hausdorffN_essentialBoundary`) for `w` and for `u` on `B_k`, and the
  translation `s ↦ 2mε + s` of `ℝ`, give `|Dw|(B_k) = |Du|(B_k)`.
* For `k` odd, apply the even case to `-u`: `ζ_ε` is even, `|D(-u)| = |Du|`, `S_{-u} = S_u` and
  `(-u)^∨ = -ũ` off `S_u`.

## Main results

* `GMTFoundations.zigzag`: `ζ_ε`, with `lipschitzWith_zigzag`, `zigzag_nonneg`, `zigzag_le`,
  `abs_zigzag_sub_half_le`, `zigzag_eq_abs_sub`, `zigzag_neg`.
* `GMTFoundations.hasDensity_compl_setOf_mem_Ioo_of_notMem_jumpSet`: approximate continuity off
  `S_u`.
* `GMTFoundations.mem_essentialBoundary_iff_of_inter_eq`: locality of the essential boundary.
* `GMTFoundations.bvMeasure_apLimsup_preimage_bot_top_diff_jumpSet`: `|Du|` does not charge the
  points off `S_u` where `u^∨ = ±∞`.
* `GMTFoundations.bvMeasure_zigzag_comp_eq`: the chain rule `|D(ζ_ε ∘ u)|(B) = |Du|(B)` for Borel
  `B ⊆ U \ S_u`; `bvMeasure_zigzag_comp_restrict_eq`: the same as an equality of measures restricted
  to `(S_u)ᶜ`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.99, Thm 4.7 (proof).
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace GMTFoundations

@[expose] public noncomputable section

/-! ### The zigzag -/

/-- The zigzag `ζ_ε(t) = dist(t, 2εℤ)`: for `ε > 0` it is `1`-Lipschitz with values in `[0, ε]`,
of slope `1` on `(2mε, (2m+1)ε)` and `-1` on `((2m-1)ε, 2mε)`. -/
def zigzag (ε t : ℝ) : ℝ :=
  Metric.infDist t (range fun k : ℤ ↦ 2 * ε * k)

end

public section

variable {ε : ℝ}

/-- `ζ_ε` is `1`-Lipschitz. -/
theorem lipschitzWith_zigzag (ε : ℝ) : LipschitzWith 1 (zigzag ε) :=
  Metric.lipschitz_infDist_pt _

theorem continuous_zigzag (ε : ℝ) : Continuous (zigzag ε) :=
  (lipschitzWith_zigzag ε).continuous

theorem measurable_zigzag (ε : ℝ) : Measurable (zigzag ε) :=
  (continuous_zigzag ε).measurable

theorem zigzag_nonneg (ε t : ℝ) : 0 ≤ zigzag ε t :=
  Metric.infDist_nonneg

/-- Every real is within `ε` of `2εℤ`. -/
theorem exists_abs_sub_two_mul_intCast_le (hε : 0 < ε) (t : ℝ) :
    ∃ m : ℤ, |t - 2 * ε * m| ≤ ε := by
  refine ⟨round (t / (2 * ε)), ?_⟩
  have h2 : t - 2 * ε * round (t / (2 * ε)) = 2 * ε * (t / (2 * ε) - round (t / (2 * ε))) := by
    field_simp
  rw [h2, abs_mul, abs_of_pos (by positivity)]
  calc 2 * ε * |t / (2 * ε) - round (t / (2 * ε))| ≤ 2 * ε * (1 / 2) := by
        gcongr; exact abs_sub_round _
    _ = ε := by ring

/-- **Explicit formula**: `ζ_ε(t) = |t - 2mε|` whenever `|t - 2mε| ≤ ε`. -/
theorem zigzag_eq_abs_sub (hε : 0 < ε) {t : ℝ} {m : ℤ} (ht : |t - 2 * ε * m| ≤ ε) :
    zigzag ε t = |t - 2 * ε * m| := by
  refine le_antisymm ((Metric.infDist_le_dist_of_mem
    (mem_range_self (f := fun k : ℤ ↦ 2 * ε * k) m)).trans_eq (Real.dist_eq _ _)) ?_
  have : Nonempty (range fun k : ℤ ↦ 2 * ε * k) := ⟨⟨_, m, rfl⟩⟩
  rw [zigzag, Metric.infDist_eq_iInf]
  refine le_ciInf fun ⟨_, k, hk⟩ ↦ ?_
  subst hk
  rw [Real.dist_eq]
  rcases eq_or_ne k m with rfl | hkm
  · exact le_rfl
  have h1 : (1 : ℝ) ≤ |(k : ℝ) - m| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hkm)
  have h2 : |2 * ε * k - 2 * ε * m| = 2 * ε * |(k : ℝ) - m| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have h3 : |2 * ε * k - 2 * ε * m| ≤ |t - 2 * ε * k| + |t - 2 * ε * m| := by
    rw [abs_sub_comm t]
    exact abs_sub_le _ _ _
  nlinarith

/-- `ζ_ε ≤ ε`. -/
theorem zigzag_le (hε : 0 < ε) (t : ℝ) : zigzag ε t ≤ ε := by
  obtain ⟨m, hm⟩ := exists_abs_sub_two_mul_intCast_le hε t
  rw [zigzag_eq_abs_sub hε hm]
  exact hm

/-- `|ζ_ε - ε/2| ≤ ε/2`, the sup-norm bound used for `ζ_ε - ε/2` in the closure theorem. -/
theorem abs_zigzag_sub_half_le (hε : 0 < ε) (t : ℝ) : |zigzag ε t - ε / 2| ≤ ε / 2 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [zigzag_nonneg ε t, zigzag_le hε t]

/-- `ζ_ε` is even. -/
theorem zigzag_neg (hε : 0 < ε) (t : ℝ) : zigzag ε (-t) = zigzag ε t := by
  obtain ⟨m, hm⟩ := exists_abs_sub_two_mul_intCast_le hε t
  have h : -t - 2 * ε * ((-m : ℤ) : ℝ) = -(t - 2 * ε * m) := by push_cast; ring
  rw [zigzag_eq_abs_sub hε hm, zigzag_eq_abs_sub (m := -m) hε (by rwa [h, abs_neg]), h, abs_neg]

/-- `ζ_ε(t) = t - 2mε` on `(2mε, 2mε + ε)`. -/
theorem zigzag_of_mem_Ioo (hε : 0 < ε) (m : ℤ) {t : ℝ}
    (ht : t ∈ Ioo (2 * ε * m) (2 * ε * m + ε)) : zigzag ε t = t - 2 * ε * m := by
  have hpos : 0 < t - 2 * ε * m := sub_pos.2 ht.1
  rw [zigzag_eq_abs_sub hε (m := m) (by rw [abs_of_pos hpos]; linarith [ht.2]), abs_of_pos hpos]

/-! ### Approximate continuity and locality of the essential boundary -/

variable {n : ℕ}

/-- **Approximate continuity off the jump set**: if `x ∉ S_u` and `u^∨(x) = τ ∈ (p, q)`, then
`{u ∉ (p, q)}` has density `0` at `x`. -/
theorem hasDensity_compl_setOf_mem_Ioo_of_notMem_jumpSet {u : Rn n → ℝ} {x : Rn n} {p q τ : ℝ}
    (hS : x ∉ jumpSet u) (hx : apLimsup u x = τ) (hτ : τ ∈ Ioo p q) :
    HasDensity {y | u y ∈ Ioo p q}ᶜ x 0 := by
  have hinf : apLiminf u x = τ := (notMem_jumpSet_iff.1 hS).trans hx
  obtain ⟨s, hsq, hs⟩ := apLimsup_lt_iff.1 (hx.trans_lt (EReal.coe_lt_coe_iff.2 hτ.2))
  obtain ⟨s', hps', hs'⟩ := lt_apLiminf_iff.1 (hinf ▸ EReal.coe_lt_coe_iff.2 hτ.1)
  have hsq : s < q := EReal.coe_lt_coe_iff.1 hsq
  have hps' : p < s' := EReal.coe_lt_coe_iff.1 hps'
  refine (hs'.union_zero hs).mono_zero fun y hy ↦ ?_
  simp only [mem_compl_iff, mem_ofPred_eq, mem_Ioo, not_and_or, not_lt] at hy
  rcases hy with hy | hy
  · exact Or.inl (show u y < s' by linarith)
  · exact Or.inr (show s < u y by linarith)

/-- **Locality of the essential boundary**: if `E` and `F` agree on `A` and `Aᶜ` has density `0`
at `x`, then `x ∈ ∂ᵉE ↔ x ∈ ∂ᵉF`. -/
theorem mem_essentialBoundary_iff_of_inter_eq {E F A : Set (Rn n)} {x : Rn n}
    (hE : NullMeasurableSet E volume) (hF : NullMeasurableSet F volume) (hA : HasDensity Aᶜ x 0)
    (h : E ∩ A = F ∩ A) : x ∈ essentialBoundary E ↔ x ∈ essentialBoundary F := by
  have key : ∀ {E F : Set (Rn n)}, E ∩ A = F ∩ A → HasDensity E x 0 → HasDensity F x 0 :=
    fun {E F} h hE0 ↦ (hE0.union_zero hA).mono_zero fun y hy ↦ by
      by_cases hyA : y ∈ A
      · have : y ∈ E ∩ A := by rw [h]; exact ⟨hy, hyA⟩
        exact Or.inl this.1
      · exact Or.inr hyA
  have hc : Eᶜ ∩ A = Fᶜ ∩ A := by
    ext y
    have := Set.ext_iff.1 h y
    simp only [mem_inter_iff, mem_compl_iff] at this ⊢
    tauto
  have h0 : HasDensity E x 0 ↔ HasDensity F x 0 := ⟨key h, key h.symm⟩
  have h1 : HasDensity Eᶜ x 0 ↔ HasDensity Fᶜ x 0 := ⟨key hc, key hc.symm⟩
  change (¬ HasDensity E x 0 ∧ ¬ HasDensity E x 1) ↔ (¬ HasDensity F x 0 ∧ ¬ HasDensity F x 1)
  rw [← hasDensity_compl_zero_iff hE, ← hasDensity_compl_zero_iff hF, h0, h1]

/-! ### The chain rule -/

variable {U : Set (Rn n)} {u : Rn n → ℝ}

/-- `|Du|` does not charge the points off `S_u` where `u^∨ = ±∞`. -/
theorem bvMeasure_apLimsup_preimage_bot_top_diff_jumpSet (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) :
    bvMeasure U u (apLimsup u ⁻¹' {⊥, ⊤} \ jumpSet u) = 0 := by
  have hm : MeasurableSet (apLimsup u ⁻¹' {⊥, ⊤} \ jumpSet u) :=
    (measurable_apLimsup u ((measurableSet_singleton _).insert _)).diff (measurableSet_jumpSet u)
  rw [bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary hn hU hum hu hv hm]
  refine (lintegral_congr fun t ↦ measure_mono_null (fun x hx ↦ ?_) measure_empty).trans
    lintegral_zero
  obtain ⟨⟨⟨hx1, hS⟩, -⟩, hxE⟩ := hx
  have hxt := (apLimsup_eq_of_mem_essentialBoundary_of_notMem_jumpSet hxE hS).1
  rcases hx1 with h | h <;> rw [h] at hxt
  · exact EReal.coe_ne_bot t hxt.symm
  · exact EReal.coe_ne_top t hxt.symm

/-- The even pieces: on Borel `B ⊆ U \ S_u` with `u^∨ ∈ (2mε, 2mε + ε)` on `B`,
`|D(ζ_ε ∘ u)|(B) = |Du|(B)`. -/
private theorem bvMeasure_zigzag_comp_eq_of_even (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    (hε : 0 < ε) (m : ℤ) {B : Set (Rn n)} (hB : MeasurableSet B) (hBU : B ⊆ U \ jumpSet u)
    (hBJ : ∀ x ∈ B, ∃ τ ∈ Ioo (2 * ε * m) (2 * ε * m + ε), apLimsup u x = τ) :
    bvMeasure U (zigzag ε ∘ u) B = bvMeasure U u B := by
  set c : ℝ := 2 * ε * m with hc_def
  set J : Set ℝ := Ioo c (c + ε) with hJ
  have hL := lipschitzWith_zigzag ε
  have hwm : Measurable (zigzag ε ∘ u) := (measurable_zigzag ε).comp hum
  rw [bvMeasure_eq_lintegral_hausdorffN_essentialBoundary hn hU hwm
      (GMTFoundations.LocallyIntegrableOn.comp_lipschitz' hu hL) (hv.comp_lipschitz hu hL) hB
      fun x hx ↦ (hBU hx).1,
    bvMeasure_eq_lintegral_hausdorffN_essentialBoundary hn hU hum hu hv hB fun x hx ↦ (hBU hx).1]
  set f : ℝ → ℝ≥0∞ := fun t ↦ hausdorffN n (n - 1) (B ∩ essentialBoundary {x | t < u x})
  -- `f` vanishes off `J`: on `B ∩ ∂ᵉ{u > t}`, `u^∨ = t`
  have hf : ∀ t ∉ J, f t = 0 := fun t ht ↦ measure_mono_null (fun x hx ↦ by
    obtain ⟨τ, hτ, hxτ⟩ := hBJ x hx.1
    have := (apLimsup_eq_of_mem_essentialBoundary_of_notMem_jumpSet hx.2 (hBU hx.1).2).1
    rw [hxτ, EReal.coe_eq_coe_iff] at this
    exact ht (this ▸ hτ)) measure_empty
  -- the integrand for `w` is `f (c + s)` on `(0, ε)` and `0` elsewhere (but at `s = 0`)
  have hg : ∀ s : ℝ, s ≠ 0 →
      hausdorffN n (n - 1) (B ∩ essentialBoundary {x | s < (zigzag ε ∘ u) x}) =
        (Ioo 0 ε).indicator (fun s ↦ f (c + s)) s := by
    intro s hs0
    rcases lt_or_gt_of_ne hs0 with hs | hs
    · have : {x | s < (zigzag ε ∘ u) x} = univ :=
        eq_univ_of_forall fun x ↦ hs.trans_le (zigzag_nonneg ε _)
      rw [this, essentialBoundary_univ, inter_empty, measure_empty,
        indicator_of_notMem fun h : s ∈ Ioo 0 ε ↦ hs.not_gt h.1]
    rcases lt_or_ge s ε with hsε | hsε
    swap
    · have : {x | s < (zigzag ε ∘ u) x} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ (zigzag_le hε (u x)).not_gt (hsε.trans_lt hx)
      rw [this, essentialBoundary_empty, inter_empty, measure_empty,
        indicator_of_notMem fun h : s ∈ Ioo 0 ε ↦ hsε.not_gt h.2]
    rw [indicator_of_mem (show s ∈ Ioo 0 ε from ⟨hs, hsε⟩)]
    congr 1
    ext x
    refine and_congr_right fun hxB ↦ ?_
    obtain ⟨τ, hτ, hxτ⟩ := hBJ x hxB
    refine mem_essentialBoundary_iff_of_inter_eq
      (measurableSet_lt measurable_const hwm).nullMeasurableSet
      (measurableSet_lt measurable_const hum).nullMeasurableSet
      (hasDensity_compl_setOf_mem_Ioo_of_notMem_jumpSet (hBU hxB).2 hxτ hτ) ?_
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, Function.comp_apply]
    refine and_congr_left fun hy ↦ ?_
    rw [zigzag_of_mem_Ioo hε m hy]
    constructor <;> intro h <;> linarith
  have hae : ∀ᵐ s : ℝ, s ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  have hpre : (fun s ↦ c + s) ⁻¹' J = Ioo 0 ε := by
    rw [hJ, preimage_const_add_Ioo, sub_self, add_sub_cancel_left]
  calc ∫⁻ s, hausdorffN n (n - 1) (B ∩ essentialBoundary {x | s < (zigzag ε ∘ u) x})
      = ∫⁻ s, (Ioo 0 ε).indicator (fun s ↦ f (c + s)) s := lintegral_congr_ae (by
        filter_upwards [hae] with s hs using hg s hs)
    _ = ∫⁻ s in Ioo 0 ε, f (c + s) := lintegral_indicator measurableSet_Ioo _
    _ = ∫⁻ t in J, f t := by
      rw [← hpre]
      exact (measurePreserving_add_left volume c).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addLeft c) f J
    _ = ∫⁻ t, f t := setLIntegral_eq_of_support_subset fun t ht ↦ by
      by_contra h
      exact ht (hf t h)

/-- Every real outside `εℤ` lies in some piece `(kε, kε + ε)`. -/
private theorem exists_mem_Ioo_mul_intCast (hε : 0 < ε) {τ : ℝ} (hτ : ∀ k : ℤ, τ ≠ ε * k) :
    ∃ k : ℤ, τ ∈ Ioo (ε * k) (ε * k + ε) := by
  refine ⟨⌊τ / ε⌋, ?_, ?_⟩
  · have h1 : ε * ⌊τ / ε⌋ ≤ τ := by
      have := Int.floor_le (τ / ε)
      rwa [le_div_iff₀ hε, mul_comm] at this
    exact lt_of_le_of_ne h1 (hτ _).symm
  · have := Int.lt_floor_add_one (τ / ε)
    rw [div_lt_iff₀ hε] at this
    linarith

/-- One piece: on Borel `B ⊆ U \ S_u` with `u^∨ ∈ (kε, kε + ε)` on `B`,
`|D(ζ_ε ∘ u)|(B) = |Du|(B)`. Odd `k` reduce to even ones through `-u`. -/
private theorem bvMeasure_zigzag_comp_eq_of_piece (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    (hε : 0 < ε) (k : ℤ) {B : Set (Rn n)} (hB : MeasurableSet B) (hBU : B ⊆ U \ jumpSet u)
    (hBk : ∀ x ∈ B, ∃ τ ∈ Ioo (ε * k) (ε * k + ε), apLimsup u x = τ) :
    bvMeasure U (zigzag ε ∘ u) B = bvMeasure U u B := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · refine bvMeasure_zigzag_comp_eq_of_even hn hU hum hu hv hε m hB hBU fun x hx ↦ ?_
    obtain ⟨τ, hτ, hxτ⟩ := hBk x hx
    refine ⟨τ, ?_, hxτ⟩
    push_cast at hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · have hS : jumpSet (-u) = jumpSet u := jumpSet_neg
    have hzz : zigzag ε ∘ u = zigzag ε ∘ (-u) := funext fun x ↦ by
      simp only [Function.comp_apply, Pi.neg_apply, zigzag_neg hε]
    rw [hzz, ← bvMeasure_neg hU (u := u)]
    refine bvMeasure_zigzag_comp_eq_of_even hn hU hum.neg hu.neg
      (HasLocallyFiniteVariation.neg hU hu hv) hε (-(m + 1)) hB (hS ▸ hBU) fun x hx ↦ ?_
    obtain ⟨τ, hτ, hxτ⟩ := hBk x hx
    have hinf : apLiminf u x = τ := (notMem_jumpSet_iff.1 (hBU hx).2).trans hxτ
    refine ⟨-τ, ?_, ?_⟩
    · push_cast at hτ ⊢
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    · change apLimsup (fun y ↦ -u y) x = _
      rw [apLimsup_neg, hinf, EReal.coe_neg]

/-- **The zigzag chain rule on the diffuse part** (the special case of AFP
Thm 3.99 used in the proof of AFP Ch. 4). For `u` measurable, locally integrable with locally
finite variation on an open `U ⊆ ℝⁿ`, `n ≥ 2`, and `ε > 0`:
`|D(ζ_ε ∘ u)|(B) = |Du|(B)` for every Borel `B ⊆ U \ S_u`. -/
theorem bvMeasure_zigzag_comp_eq (hn : 2 ≤ n) (hU : IsOpen U) (hum : Measurable u)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) (hε : 0 < ε)
    {B : Set (Rn n)} (hB : MeasurableSet B) (hBU : B ⊆ U \ jumpSet u) :
    bvMeasure U (zigzag ε ∘ u) B = bvMeasure U u B := by
  set Bk : ℤ → Set (Rn n) := fun k ↦
    B ∩ apLimsup u ⁻¹' ((↑) '' Ioo (ε * k) (ε * k + ε)) with hBk_def
  have hBkm : ∀ k, MeasurableSet (Bk k) := fun k ↦ hB.inter (measurable_apLimsup u
    (EReal.measurableEmbedding_coe.measurableSet_image.2 measurableSet_Ioo))
  have hdisj : Pairwise (Function.onFun Disjoint Bk) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun x hxk hxl ↦ ?_
    obtain ⟨τ, hτ, hxτ⟩ := hxk.2
    obtain ⟨τ', hτ', hxτ'⟩ := hxl.2
    obtain rfl : τ = τ' := EReal.coe_injective (hxτ.trans hxτ'.symm)
    have h1 : (k : ℝ) < l + 1 := by
      by_contra h
      rw [not_lt] at h
      nlinarith [hτ.1, hτ'.2]
    have h2 : (l : ℝ) < k + 1 := by
      by_contra h
      rw [not_lt] at h
      nlinarith [hτ'.1, hτ.2]
    have h1' : k < l + 1 := by exact_mod_cast h1
    have h2' : l < k + 1 := by exact_mod_cast h2
    exact hkl (by omega)
  -- the rest of `B` is `|Du|`-null: there `u^∨ ∈ εℤ ∪ {±∞}`
  have hN : bvMeasure U u (B \ ⋃ k, Bk k) = 0 := by
    refine measure_mono_null ?_ (measure_union_null
      (bvMeasure_preimage_countable_eq_zero hn hU hum hu hv (countable_range fun k : ℤ ↦ ε * k))
      (bvMeasure_apLimsup_preimage_bot_top_diff_jumpSet hn hU hum hu hv))
    rintro x ⟨hxB, hx⟩
    have hS := (hBU hxB).2
    simp only [mem_iUnion, not_exists] at hx
    rcases eq_or_ne (apLimsup u x) ⊥ with h | h
    · exact Or.inr ⟨Or.inl h, hS⟩
    rcases eq_or_ne (apLimsup u x) ⊤ with h' | h'
    · exact Or.inr ⟨Or.inr h', hS⟩
    refine Or.inl ⟨⟨(apLimsup u x).toReal, ?_, EReal.coe_toReal h' h⟩, hS⟩
    by_contra hτ
    obtain ⟨k, hk⟩ := exists_mem_Ioo_mul_intCast hε fun k hk ↦ hτ ⟨k, hk.symm⟩
    exact hx k ⟨hxB, _, hk, EReal.coe_toReal h' h⟩
  -- hence `|D(ζ_ε ∘ u)|`-null, since `|D(ζ_ε ∘ u)| ≤ |Du|`
  have hN' : bvMeasure U (zigzag ε ∘ u) (B \ ⋃ k, Bk k) = 0 := by
    refine le_antisymm ((Measure.le_iff'.1
      (bvMeasure_comp_le hU hu hv (lipschitzWith_zigzag ε)) _).trans ?_) zero_le
    rw [smul_apply, hN, smul_zero]
  have hdec : ∀ μ : Measure (Rn n), μ (B \ ⋃ k, Bk k) = 0 → μ B = ∑' k, μ (Bk k) := by
    intro μ hμ
    rw [← measure_inter_conull' hμ, inter_eq_right.2 (iUnion_subset fun k ↦ inter_subset_left),
      measure_iUnion hdisj hBkm]
  rw [hdec _ hN', hdec _ hN]
  refine tsum_congr fun k ↦ bvMeasure_zigzag_comp_eq_of_piece hn hU hum hu hv hε k (hBkm k)
    (inter_subset_left.trans hBU) fun x hx ↦ ?_
  obtain ⟨τ, hτ, hxτ⟩ := hx.2
  exact ⟨τ, hτ, hxτ.symm⟩

/-- **The zigzag chain rule, measure form**: `|D(ζ_ε ∘ u)|⌊(S_u)ᶜ = |Du|⌊(S_u)ᶜ`. -/
theorem bvMeasure_zigzag_comp_restrict_eq (hn : 2 ≤ n) (hU : IsOpen U) (hum : Measurable u)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) (hε : 0 < ε) :
    (bvMeasure U (zigzag ε ∘ u)).restrict (jumpSet u)ᶜ =
      (bvMeasure U u).restrict (jumpSet u)ᶜ := by
  ext B hB
  have h1 := measure_inter_conull (μ := bvMeasure U (zigzag ε ∘ u)) (s := B ∩ (jumpSet u)ᶜ)
    bvMeasure_compl
  have h2 := measure_inter_conull (μ := bvMeasure U u) (s := B ∩ (jumpSet u)ᶜ) bvMeasure_compl
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB, ← h1, ← h2]
  exact bvMeasure_zigzag_comp_eq hn hU hum hu hv hε
    ((hB.inter (measurableSet_jumpSet u).compl).inter hU.measurableSet)
    fun x hx ↦ ⟨hx.2, hx.1.2⟩

end

end GMTFoundations
