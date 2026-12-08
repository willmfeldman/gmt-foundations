/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.SobolevFine
public import GMTFoundations.Statements.FreeDiscontinuity
import GMTFoundations.BV.ApproxDiff
import GMTFoundations.BV.OuterRegular
import GMTFoundations.FreeDiscontinuity.ApproxGrad
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.GSBV
import GMTFoundations.FreeDiscontinuity.Closure.Prelim
import GMTFoundations.FreeDiscontinuity.Closure.Ambrosio
import GMTFoundations.Sobolev.Lattice
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Sobolev perturbations of `GSBV^p` functions

For an open `U ⊆ ℝⁿ`, `n ≥ 2`, `1 < p`, `u ∈ GSBV^p(U)` and `h ∈ W^{1,p}(U)` with weak gradient `G`:
`u - h ∈ GSBV^p(U)`, `ℋ^{n-1}((S_{u-h} Δ S_u) ∩ U) = 0` and `∇(u - h) = ∇u - G` a.e. on `U`
(Dal Maso–Francfort–Toader 2005: `GSBV^p` is a vector space; Evans–Gariepy §6.1 for the gradient of
`h`).

## Main results

* `IsGSBV.ae_apGrad_sub_eq`: `∇(u - h) = ∇u - G` a.e. on `U` (both are approximately
  differentiable a.e.: `IsGSBV.ae_hasApproxGrad`, `HasWeakGradient.ae_hasApproxGrad`).
* `isSBVLoc_truncate_sub_inter_ball`: `T_k(u - h) ∈ SBV_loc(U ∩ B(0, R))`, with
  `ℋ^{n-1}(S_{T_k(u-h)} ∩ A) ≤ ℋ^{n-1}(S_u ∩ A)` for every open `A ⊆ U ∩ B(0, R)`, by the SBV
  closure theorem (`FreeDiscontinuity/Closure/Ambrosio.lean`) applied to
  `w_m = T_k(T_{k+m} u - T_m h)`.
* `IsGSBVp.sub_memW1p`: `u - h ∈ GSBV^p(U)`.
* `IsGSBVp.hausdorffN_jumpSet_sub_diff_inter_eq_zero`: `ℋ^{n-1}((S_{u-h} \ S_u) ∩ U) = 0`;
  `IsGSBVp.hausdorffN_symmDiff_jumpSet_sub_inter_eq_zero`: the symmetric difference.
* `gsbvSobolevShift`: `GSBVSobolevShiftStatement n p`, exactly as stated.

## Proof

*Gradients.* At a.e. point of `U` both `u` and `h` are approximately differentiable, `h`
with gradient `G`; approximate gradients are linear.

*`u - h ∈ GSBV`.* Fix `k`, `R` and `V = U ∩ B(0, R)` (bounded, open). The approximants
`w_m = T_k(T_{k+m} u - T_m h)` are in `SBV_loc(U)` (`T_{k+m} u ∈ SBV_loc(U)`, `|D T_m h| ≪ ℒⁿ`,
`IsSBV.add_of_bvMeasure_ac`), `|w_m| ≤ k`, `‖∇w_m‖ ≤ ‖∇u‖ + ‖G‖` a.e., and
`S_{w_m} ⊆ S_u ∪ S_{T_m h}` (the summands are bounded, so their approximate limits are finite) with
`ℋ^{n-1}(S_{T_m h} ∩ U) = 0`. Where `|h| ≤ m`, `w_m = T_k(u - h)`, so `w_m → T_k(u - h)` in `L¹(V)`.
The closure theorem (`isSBVLoc_of_tendsto`, `hausdorffN_jumpSet_inter_le_liminf_of_tendsto`) gives
`T_k(u - h) ∈ SBV_loc(V)` and `ℋ^{n-1}(S_{T_k(u-h)} ∩ A) ≤ ℋ^{n-1}(S_u ∩ A)` for open `A ⊆ V`. Every
`W ⋐ U` lies in some `V`.

*Jump sets.* Letting `k → ∞`, `ℋ^{n-1}(S_{u-h} ∩ A) ≤ ℋ^{n-1}(S_u ∩ A)` for open `A ⊆ V`. As
`ℋ^{n-1}⌊(S_u ∩ V)` is finite, the comparison extends from open sets to all sets (outer regularity,
`measure_le_of_forall_isOpen_subset`); on `(S_u)ᶜ` it gives `ℋ^{n-1}((S_{u-h} \ S_u) ∩ V) = 0`. The
reverse inclusion is the same statement for `u - h ∈ GSBV^p(U)` and `-h ∈ W^{1,p}(U)`. The direct
route — `(u - h)^∨ = u^∨ - h̃` off `S_h`, so `S_{u-h} Δ S_u ⊆ S_h` — needs `h̃` finite
`ℋ^{n-1}`-a.e. (Federer–Ziemer fine properties of Sobolev functions; with Federer's `S_h` =
`jumpSet h` the points where `h → ±∞` in density are not in `S_h`), which this library does not
have; the lower-semicontinuity route avoids it.

## References

* G. Dal Maso, G. A. Francfort, R. Toader, Quasistatic crack growth in nonlinear elasticity,
  Arch. Ration. Mech. Anal. 176 (2005), 165–225.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, 2015, §6.1.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thms 4.7, 4.8.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ} {U : Set (Rn n)} {u h : Rn n → ℝ} {G : Rn n → Rn n} {p : ℝ}

/-! ### Pointwise facts -/

section Pointwise

/-- `T_k(T_l a - b) = T_k(a - b)` for real numbers with `|b| ≤ m` and `k + m ≤ l`. -/
theorem clamp_clamp_sub_eq {a b k l m : ℝ} (hk : 0 ≤ k) (hb : |b| ≤ m) (hl : k + m ≤ l) :
    max (-k) (min (max (-l) (min a l) - b) k) = max (-k) (min (a - b) k) := by
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  rcases le_total a l with h1 | h1
  · rcases le_total (-l) a with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
    · rw [min_eq_left h1, max_eq_left h2]
      have e1 : min (-l - b) k = -l - b := min_eq_left (by linarith)
      have e2 : min (a - b) k = a - b := min_eq_left (by linarith)
      rw [e1, e2, max_eq_left (by linarith), max_eq_left (by linarith)]
  · have e0 : min a l = l := min_eq_right h1
    rw [e0, max_eq_right (by linarith : -l ≤ l), min_eq_right (by linarith : k ≤ l - b),
      min_eq_right (by linarith : k ≤ a - b)]

/-- **The approximants agree with `T_k(u - h)` where `|h| ≤ m`**:
`T_k(T_l u - T_m h) = T_k(u - h)` at `x` if `|h x| ≤ m` and `k + m ≤ l`. -/
theorem truncate_truncate_sub_truncate_eq {k l m : ℝ} (hk : 0 ≤ k) (hl : k + m ≤ l) {x : Rn n}
    (hx : |h x| ≤ m) :
    truncate k (truncate l u - truncate m h) x = truncate k (u - h) x := by
  change max (-k) (min (truncate l u x - truncate m h x) k) = max (-k) (min (u x - h x) k)
  rw [truncate_of_abs_le hx]
  exact clamp_clamp_sub_eq hk hx hl

/-- **Jump set of a difference with a bounded function**: if `a` is bounded then
`S_{a - b} ⊆ S_a ∪ S_b` (the approximate limits of `a` are finite,
`notMem_jumpSet_of_add`). -/
theorem jumpSet_sub_subset_of_abs_le {a b : Rn n → ℝ} {M : ℝ} (ha : ∀ y, |a y| ≤ M) :
    jumpSet (a - b) ⊆ jumpSet a ∪ jumpSet b := by
  intro x hx
  by_contra hx'
  rw [mem_union, not_or] at hx'
  have h1 : apLimsup a x ≤ (M : EReal) := apLimsup_le_of_ae_le_on isOpen_univ (mem_univ x)
    (ae_of_all _ fun y _ => (abs_le.1 (ha y)).2)
  have h2 : ((-M : ℝ) : EReal) ≤ apLiminf a x := le_apLiminf_of_ae_le_on isOpen_univ (mem_univ x)
    (ae_of_all _ fun y _ => (abs_le.1 (ha y)).1)
  exact notMem_jumpSet_of_add (s := a) (a := a - b) (b := b) (fun y => by simp) hx'.1 hx'.2
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (h2.trans apLiminf_le_apLimsup))
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) h1) hx

/-- `‖f‖ᵖ + ‖g‖ᵖ` integrable gives `(‖f‖ + ‖g‖)ᵖ` integrable (`p ≥ 1`), for `g ∈ Lᵖ(U)`. -/
theorem lintegral_enorm_add_rpow_lt_top (hp : 1 ≤ p) {f g : Rn n → Rn n}
    (hf : ∫⁻ x in U, ‖f x‖ₑ ^ p < ∞) (hg : MemLp g (ENNReal.ofReal p) (volume.restrict U)) :
    ∫⁻ x in U, (‖f x‖ₑ + ‖g x‖ₑ) ^ p < ∞ := by
  have hp0 : 0 < p := by linarith
  have hg' : ∫⁻ x in U, ‖g x‖ₑ ^ p < ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hg.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  calc ∫⁻ x in U, (‖f x‖ₑ + ‖g x‖ₑ) ^ p
      ≤ ∫⁻ x in U, 2 ^ (p - 1) * (‖f x‖ₑ ^ p + ‖g x‖ₑ ^ p) :=
        lintegral_mono fun x => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = 2 ^ (p - 1) * ((∫⁻ x in U, ‖f x‖ₑ ^ p) + ∫⁻ x in U, ‖g x‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ h2,
          lintegral_add_right' _ (hg.aestronglyMeasurable.eNorm.pow_const p)]
    _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h2) (ENNReal.add_lt_top.2 ⟨hf, hg'⟩)

/-- `SBV_loc(U)` follows from `SBV_loc(U ∩ B(0, R))` for every `R ∈ ℕ`: each `W ⋐ U` is bounded. -/
theorem isSBVLoc_of_forall_inter_ball {v : Rn n → ℝ}
    (hv : ∀ R : ℕ, IsSBVLoc (U ∩ ball 0 R) v) : IsSBVLoc U v := by
  intro W hW hWU
  obtain ⟨r, hr⟩ := hWU.1.isBounded.subset_ball (0 : Rn n)
  obtain ⟨R, hR⟩ := exists_nat_ge r
  exact hv R W hW ⟨hWU.1, subset_inter hWU.2 (hr.trans (ball_subset_ball hR))⟩

end Pointwise

/-! ### Gradients -/

/-- **`∇(u - h) = ∇u - G` a.e. on `U`** for `u ∈ GSBV(U)` and a weak gradient `G` of `h`. -/
theorem IsGSBV.ae_apGrad_sub_eq (hU : IsOpen U) (hu : IsGSBV U u) (hh : HasWeakGradient U h G) :
    ∀ᵐ x ∂(volume.restrict U), apGrad (u - h) x = apGrad u x - G x := by
  filter_upwards [ae_restrict_of_ae (hu.ae_hasApproxGrad hU),
    ae_restrict_of_ae (hh.ae_hasApproxGrad hU), ae_restrict_mem hU.measurableSet] with x h1 h2 hxU
  exact ((h1 hxU).sub (h2 hxU)).apGrad_eq

/-- **The energy of `u - h` is finite**: `∫_U ‖∇(u - h)‖ᵖ < ∞`. -/
theorem IsGSBVp.lintegral_apGrad_sub_lt_top (hp : 1 ≤ p) (hU : IsOpen U) (hu : IsGSBVp U p u)
    (hh : MemW1p U p h G) : ∫⁻ x in U, ‖apGrad (u - h) x‖ₑ ^ p < ∞ := by
  refine lt_of_le_of_lt ?_ (lintegral_enorm_add_rpow_lt_top hp hu.2.1 hh.2.1)
  refine lintegral_mono_ae ((hu.1.ae_apGrad_sub_eq hU hh.2.2).mono fun x hx => ?_)
  rw [hx]
  exact ENNReal.rpow_le_rpow (eNorm_sub_le) (by linarith)

/-! ### `T_k(u - h) ∈ SBV_loc` by the closure theorem -/

/-- **Item 5.** For `u ∈ GSBV^p(U)`, `h ∈ W^{1,p}(U)`, `k ∈ ℕ` and `V = U ∩ B(0, R)`:
`T_k(u - h) ∈ SBV_loc(V)` and `ℋ^{n-1}(S_{T_k(u-h)} ∩ A) ≤ ℋ^{n-1}(S_u ∩ A)` for every open
`A ⊆ V`. The approximants `w_m = T_k(T_{k+m} u - T_m h)` satisfy the hypotheses of the SBV closure
theorem (`isSBVLoc_of_tendsto`) on the bounded open set `V` and converge to `T_k(u - h)` in `L¹(V)`.
-/
theorem isSBVLoc_truncate_sub_inter_ball (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hu : IsGSBVp U p u) (hh : MemW1p U p h G) (k : ℕ) (R : ℝ) :
    IsSBVLoc (U ∩ ball 0 R) (truncate k (u - h)) ∧
      ∀ A, IsOpen A → A ⊆ U ∩ ball 0 R →
        hausdorffN n (n - 1) (jumpSet (truncate k (u - h)) ∩ A) ≤
          hausdorffN n (n - 1) (jumpSet u ∩ A) := by
  set V := U ∩ ball (0 : Rn n) R with hV_def
  have hVo : IsOpen V := hU.inter isOpen_ball
  have hVb : Bornology.IsBounded V := isBounded_ball.subset inter_subset_right
  have hVU : V ⊆ U := inter_subset_left
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hW := hh.2.2
  have hlfv := hW.hasLocallyFiniteVariation hU
  have hhm : AEMeasurable h (volume.restrict U) := hh.1.aestronglyMeasurable.aemeasurable
  have hτ : ∀ m : ℝ, LipschitzWith 1 (fun t : ℝ => max (-m) (min t m)) := fun m =>
    lipschitzWith_max_min (-m) m
  -- the approximants `w m = T_k (T m - H m)`
  set T : ℕ → Rn n → ℝ := fun m => truncate ((k + m : ℕ) : ℝ) u with hT
  set H : ℕ → Rn n → ℝ := fun m => truncate (m : ℝ) h with hH
  set w : ℕ → Rn n → ℝ := fun m => truncate k (T m - H m) with hw
  have hTS : ∀ m, IsSBVLoc U (T m) := fun m => hu.1.2 (k + m)
  have hTH : ∀ m, IsSBVLoc U (T m - H m) := fun m => by
    have := (hTS m).add_comp_of_hasWeakGradient (φ := fun t : ℝ => -max (-(m : ℝ)) (min t m))
      hn hU hW (hτ (m : ℝ)).neg
    rw [sub_eq_add_neg]
    exact this
  have hwS : ∀ m, IsSBVLoc V (w m) := fun m => ((hTH m).truncate hn k).mono hVU
  have hM : ∀ m, ∀ᵐ x ∂(volume.restrict V), |w m x| ≤ k := fun m =>
    ae_of_all _ fun x => abs_truncate_le hk0 _ x
  -- the gradient bound
  have hHli : ∀ m : ℕ, LocallyIntegrableOn (H m) U := fun m =>
    LocallyIntegrableOn.comp_lipschitz' (φ := fun t : ℝ => max (-(m : ℝ)) (min t m)) hW.1 (hτ m)
  have hHlv : ∀ m : ℕ, HasLocallyFiniteVariation U (H m) := fun m =>
    hlfv.comp_lipschitz (φ := fun t : ℝ => max (-(m : ℝ)) (min t m)) hW.1 (hτ m)
  have hgradpt : ∀ m, ∀ᵐ x ∂(volume.restrict U), ‖apGrad (w m) x‖ ≤ ‖apGrad u x‖ + ‖G x‖ := by
    intro m
    have hs := hTH m
    filter_upwards [ae_norm_apGrad_comp_le hU (hs.locallyIntegrableOn hU)
        (hs.hasLocallyFiniteVariation hU) (hτ k),
      ae_restrict_of_ae (ae_hasApproxGrad_bvGrad hU ((hTS m).locallyIntegrableOn hU)
        ((hTS m).hasLocallyFiniteVariation hU)),
      ae_restrict_of_ae (ae_hasApproxGrad_bvGrad hU (hHli m) (hHlv m)),
      ae_restrict_of_ae (ae_norm_apGrad_truncate_le_on hU hu.1.1 (Nat.cast_nonneg (k + m))),
      ae_norm_apGrad_comp_le hU hW.1 hlfv (hτ m), hW.apGrad_ae_eq hU,
      ae_restrict_mem hU.measurableSet] with x h1 h2 h3 h4 h5 h6 hxU
    have e : apGrad (T m - H m) x = apGrad (T m) x - apGrad (H m) x := by
      rw [(h2 hxU).apGrad_eq, (h3 hxU).apGrad_eq]
      exact ((h2 hxU).sub (h3 hxU)).apGrad_eq
    have h1' : ‖apGrad (w m) x‖ ≤ ‖apGrad (T m - H m) x‖ := by
      have := h1
      rw [NNReal.coe_one, one_mul] at this
      exact this
    have h5' : ‖apGrad (H m) x‖ ≤ ‖G x‖ := by
      have := h5
      rw [NNReal.coe_one, one_mul, h6] at this
      exact this
    calc ‖apGrad (w m) x‖ ≤ ‖apGrad (T m - H m) x‖ := h1'
      _ = ‖apGrad (T m) x - apGrad (H m) x‖ := by rw [e]
      _ ≤ ‖apGrad (T m) x‖ + ‖apGrad (H m) x‖ := norm_sub_le _ _
      _ ≤ ‖apGrad u x‖ + ‖G x‖ := add_le_add (h4 hxU) h5'
  -- the constant `C`
  set E := ∫⁻ x in U, (‖apGrad u x‖ₑ + ‖G x‖ₑ) ^ p with hE_def
  have hE : E < ∞ := lintegral_enorm_add_rpow_lt_top hp.le hu.2.1 hh.2.1
  set J := hausdorffN n (n - 1) (jumpSet u ∩ U) with hJ_def
  set C := max E.toReal J.toReal with hC
  have hEC : E ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hE.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hJC : J ≤ ENNReal.ofReal C := by
    have hJ : J < ∞ := hu.2.2
    rw [← ENNReal.ofReal_toReal hJ.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hgrad : ∀ m, ∫⁻ x in V, ‖apGrad (w m) x‖ₑ ^ p ≤ ENNReal.ofReal C := fun m => by
    refine (lintegral_mono_set hVU).trans (le_trans ?_ hEC)
    refine lintegral_mono_ae ((hgradpt m).mono fun x hx => ?_)
    refine ENNReal.rpow_le_rpow ?_ (by linarith)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hx
  -- the jump bound
  have hHS : ∀ m : ℕ, hausdorffN n (n - 1) (jumpSet (H m) ∩ U) = 0 := fun m =>
    hW.hausdorffN_jumpSet_comp_inter_eq_zero (φ := fun t : ℝ => max (-(m : ℝ)) (min t m)) hn hU
      (hτ m)
  have hjumpA : ∀ m, ∀ A ⊆ U,
      hausdorffN n (n - 1) (jumpSet (w m) ∩ A) ≤ hausdorffN n (n - 1) (jumpSet u ∩ A) := by
    intro m A hAU
    have hsub : jumpSet (w m) ∩ A ⊆ (jumpSet u ∩ A) ∪ (jumpSet (H m) ∩ U) := by
      rintro x ⟨hx, hxA⟩
      rcases jumpSet_sub_subset_of_abs_le (fun y => abs_truncate_le (Nat.cast_nonneg (k + m)) u y)
          (jumpSet_truncate_subset _ _ hx) with h1 | h1
      · exact Or.inl ⟨jumpSet_truncate_subset _ _ h1, hxA⟩
      · exact Or.inr ⟨h1, hAU hxA⟩
    calc hausdorffN n (n - 1) (jumpSet (w m) ∩ A)
        ≤ hausdorffN n (n - 1) ((jumpSet u ∩ A) ∪ (jumpSet (H m) ∩ U)) := measure_mono hsub
      _ ≤ hausdorffN n (n - 1) (jumpSet u ∩ A) + hausdorffN n (n - 1) (jumpSet (H m) ∩ U) :=
          measure_union_le _ _
      _ = hausdorffN n (n - 1) (jumpSet u ∩ A) := by rw [hHS m, add_zero]
  have hjump : ∀ m, hausdorffN n (n - 1) (jumpSet (w m) ∩ V) ≤ ENNReal.ofReal C := fun m =>
    (hjumpA m V hVU).trans ((measure_mono (inter_subset_inter_right _ hVU)).trans hJC)
  -- measurability and `L¹` convergence
  have hlim : AEMeasurable (truncate k (u - h)) (volume.restrict V) :=
    (aemeasurable_truncate (hu.1.1.sub hhm) k).mono_measure (Measure.restrict_mono hVU le_rfl)
  have hwm : ∀ m, AEMeasurable (w m) (volume.restrict V) := fun m =>
    (aemeasurable_truncate ((aemeasurable_truncate hu.1.1 _).sub (aemeasurable_truncate hhm _))
      _).mono_measure (Measure.restrict_mono hVU le_rfl)
  have hL1 : Tendsto (fun m => ∫⁻ x in V, ‖w m x - truncate k (u - h) x‖ₑ) atTop (𝓝 0) := by
    have key := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict V)
      (F := fun m x => ‖w m x - truncate k (u - h) x‖ₑ) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (2 * k)) (fun m => ((hwm m).sub hlim).eNorm)
      (fun m => ae_of_all _ fun x => ?_) ?_ (ae_of_all _ fun x => ?_)
    · simpa only [lintegral_zero] using key
    · change ‖w m x - truncate k (u - h) x‖ₑ ≤ ENNReal.ofReal (2 * k)
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := abs_truncate_le hk0 (T m - H m) x
      have h2 := abs_truncate_le hk0 (u - h) x
      calc |w m x - truncate k (u - h) x| ≤ |w m x| + |truncate k (u - h) x| := abs_sub _ _
        _ ≤ 2 * k := by linarith
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVb.measure_lt_top.ne
    · obtain ⟨N, hN⟩ := exists_nat_ge |h x|
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun m hm => ?_)
      have hxm : |h x| ≤ (m : ℝ) := hN.trans (by exact_mod_cast hm)
      have e : w m x = truncate k (u - h) x :=
        truncate_truncate_sub_truncate_eq hk0 (by push_cast; rfl) hxm
      simp only [e, sub_self, eNorm_zero]
  refine ⟨isSBVLoc_of_tendsto hn hp hVo hVb hwS hM hgrad hjump hlim hL1, fun A hA hAV => ?_⟩
  refine (hausdorffN_jumpSet_inter_le_liminf_of_tendsto hn hp hVo hVb hwS hM hgrad hjump hlim hL1
    hA hAV).trans ?_
  exact liminf_le_of_frequently_le'
    (Eventually.frequently (Eventually.of_forall fun m => hjumpA m A (hAV.trans hVU)))

/-! ### Jump sets and assembly -/

namespace IsGSBVp

/-- **`ℋ^{n-1}((S_{u-h} \ S_u) ∩ U) = 0`** (by lower semicontinuity from the
closure theorem and outer regularity of `ℋ^{n-1}⌊S_u`, not by the identity `(u-h)^∨ = u^∨ - h̃`,
which needs `h̃` finite). -/
theorem hausdorffN_jumpSet_sub_diff_inter_eq_zero (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hu : IsGSBVp U p u) (hh : MemW1p U p h G) :
    hausdorffN n (n - 1) ((jumpSet (u - h) \ jumpSet u) ∩ U) = 0 := by
  have hR : ∀ R : ℕ,
      hausdorffN n (n - 1) ((jumpSet (u - h) \ jumpSet u) ∩ (U ∩ ball 0 R)) = 0 := by
    intro R
    set V := U ∩ ball (0 : Rn n) R with hV_def
    have hVo : IsOpen V := hU.inter isOpen_ball
    have hVU : V ⊆ U := inter_subset_left
    have hS₁ : MeasurableSet (jumpSet (u - h) ∩ V) :=
      (measurableSet_jumpSet _).inter hVo.measurableSet
    have hS₂ : MeasurableSet (jumpSet u ∩ V) := (measurableSet_jumpSet _).inter hVo.measurableSet
    have hle : (hausdorffN n (n - 1)).restrict (jumpSet (u - h) ∩ V) ≤
        (hausdorffN n (n - 1)).restrict (jumpSet u ∩ V) := by
      refine measure_le_of_forall_isOpen_subset hVo ?_ (fun K _ _ => ?_) fun A hA hAV => ?_
      · rw [Measure.restrict_apply' hS₁]
        exact measure_mono_null (fun x hx => hx.1 hx.2.2) measure_empty
      · rw [Measure.restrict_apply' hS₂]
        exact (measure_mono (inter_subset_right.trans (inter_subset_inter_right _ hVU))).trans_lt
          hu.2.2
      · have e : ∀ S : Set (Rn n), A ∩ (S ∩ V) = S ∩ A := fun S => by
          rw [inter_comm, inter_assoc, inter_eq_right.2 hAV]
        rw [Measure.restrict_apply' hS₁, Measure.restrict_apply' hS₂, e, e]
        exact le_of_tendsto' (tendsto_measure_jumpSet_truncate_inter _ A (u - h)) fun k =>
          (isSBVLoc_truncate_sub_inter_ball hn hp hU hu hh k R).2 A hA hAV
    have h0 := Measure.le_iff'.1 hle (jumpSet u)ᶜ
    have e0 : (jumpSet u)ᶜ ∩ (jumpSet u ∩ V) = ∅ := by
      rw [← inter_assoc, compl_inter_self, empty_inter]
    rw [Measure.restrict_apply' hS₁, Measure.restrict_apply' hS₂, e0, measure_empty,
      nonpos_iff_eq_zero] at h0
    refine measure_mono_null ?_ h0
    exact fun x hx => ⟨hx.1.2, hx.1.1, hx.2⟩
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hR)
  obtain ⟨R, hR'⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.2 ⟨R, hx.1, hx.2, mem_ball_zero_iff.2 hR'⟩

/-- **`u - h ∈ GSBV^p(U)`** for `u ∈ GSBV^p(U)` and `h ∈ W^{1,p}(U)`, `1 < p`. -/
theorem sub_memW1p (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U) (hu : IsGSBVp U p u)
    (hh : MemW1p U p h G) : IsGSBVp U p (u - h) := by
  refine ⟨⟨hu.1.1.sub hh.1.aestronglyMeasurable.aemeasurable, fun k =>
    isSBVLoc_of_forall_inter_ball fun R => (isSBVLoc_truncate_sub_inter_ball hn hp hU hu hh k R).1⟩,
    hu.lintegral_apGrad_sub_lt_top hp.le hU hh, ?_⟩
  refine (measure_mono (t := ((jumpSet (u - h) \ jumpSet u) ∩ U) ∪ (jumpSet u ∩ U))
    fun x hx => ?_).trans_lt ((measure_union_le _ _).trans_lt ?_)
  · by_cases hxu : x ∈ jumpSet u
    · exact Or.inr ⟨hxu, hx.2⟩
    · exact Or.inl ⟨⟨hx.1, hxu⟩, hx.2⟩
  · rw [hu.hausdorffN_jumpSet_sub_diff_inter_eq_zero hn hp hU hh, zero_add]
    exact hu.2.2

/-- **`ℋ^{n-1}((S_{u-h} Δ S_u) ∩ U) = 0`**: the half `S_u \ S_{u-h}` is the first half for
`u - h ∈ GSBV^p(U)` and `-h ∈ W^{1,p}(U)`. -/
theorem hausdorffN_symmDiff_jumpSet_sub_inter_eq_zero (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hu : IsGSBVp U p u) (hh : MemW1p U p h G) :
    hausdorffN n (n - 1) (symmDiff (jumpSet (u - h)) (jumpSet u) ∩ U) = 0 := by
  have hh' : MemW1p U p (-h) (-G) :=
    ⟨hh.1.neg, hh.2.1.neg, _root_.GMTFoundations.HasWeakGradient.neg hh.2.2⟩
  have h2 := (hu.sub_memW1p hn hp hU hh).hausdorffN_jumpSet_sub_diff_inter_eq_zero hn hp hU hh'
  rw [sub_neg_eq_add, sub_add_cancel] at h2
  rw [Set.symmDiff_def, union_inter_distrib_right]
  exact measure_union_null (hu.hausdorffN_jumpSet_sub_diff_inter_eq_zero hn hp hU hh) h2

end IsGSBVp

/-- **Sobolev perturbations of `GSBV^p` functions** (Dal Maso–Francfort–Toader 2005;
Evans–Gariepy §6.1), as stated in `GSBVSobolevShiftStatement`: for `1 < p`, `u ∈ GSBV^p(U)` and
`h ∈ W^{1,p}(U)` with weak gradient `G`, `u - h ∈ GSBV^p(U)`, `ℋ^{n-1}((S_{u-h} Δ S_u) ∩ U) = 0` and
`∇(u - h) = ∇u - G` a.e. on `U`. The jump-set clause is proved by lower semicontinuity, not
through finiteness of the approximate limits of `h` off an `ℋ^{n-1}`-null set. -/
theorem gsbvSobolevShift : GSBVSobolevShiftStatement n p := by
  intro hn hp U hU u h G hu hh
  exact ⟨hu.sub_memW1p hn hp hU hh, hu.hausdorffN_symmDiff_jumpSet_sub_inter_eq_zero hn hp hU hh,
    hu.1.ae_apGrad_sub_eq hU hh.2.2⟩

end GMTFoundations
