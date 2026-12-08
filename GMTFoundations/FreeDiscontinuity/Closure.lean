/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.ClosureTools

/-!
# Closure and lower semicontinuity for `GSBV`, conditional on SBV compactness

Consequences of Ambrosio's SBV compactness theorem with an `L^∞` bound
(`SBVCompactnessStatement`), taken as an explicit hypothesis `hR`, for sequences of `GSBV`
functions converging in measure on a bounded open set `U` with `sup_k ∫_U ‖∇u_k‖ᵖ < ∞`, `p > 1`.
Every theorem applies SBV compactness to the truncations `T_m u_k` (bounded by `m`, with no larger
energy and jump set) and identifies the `L¹` limit as `T_m u` (uniqueness of limits in measure).

## Main results

* `hausdorffN_jumpSet_inter_le_liminf_of_statements` (**lower semicontinuity of the jump set**,
  as in Ambrosio's `GSBV` compactness theorem, AFP Ch. 4):
  `ℋ^{n-1}(S_u ∩ A) ≤ liminf_k ℋ^{n-1}(S_{u_k} ∩ A)` for every open `A ⊆ U`. It follows from SBV
  compactness by truncation. The hypothesis is a uniform bound on the gradient energies.
* `isGSBVp_of_tendstoInMeasure_of_statements` (**closure**): if moreover
  `sup_k ℋ^{n-1}(S_{u_k} ∩ U) < ∞`, then `u ∈ GSBV^p(U)`, `∫_U ‖∇u‖ᵖ ≤ liminf_k ∫_U ‖∇u_k‖ᵖ`,
  the jump lower semicontinuity on `U`, and `∇u_k ⇀ ∇u` weakly in `Lᵖ(U)` (whole sequence).
* `exists_tendstoInMeasure_of_bounded_SBV_of_statements`: SBV compactness with convergence in
  measure, the `L^∞` bound of the limit and the energy lower semicontinuity added.
* `IsSBVLoc.memLp_apGrad_of_statements`, `IsGSBVp.memLp_apGrad_of_statements`: approximate
  gradients of the functions above lie in `Lᵖ(U)` (in particular they are a.e.-strongly
  measurable); obtained by applying SBV compactness to a constant sequence.
* `tendstoWeakLp_apGrad_truncate_of_statements`: for each `m`, `T_m u ∈ SBV_loc(U)` and
  `∇(T_m u_k) ⇀ ∇(T_m u)`.

## Proof of the weak convergence

Fix a subsequence. For each `j`, `∇(T_j u_k) ⇀ ∇(T_j u)` (SBV compactness on subsequences plus
the identification of the limit, then the subsequence principle), and
`∇(T_j u) = 1_{|u| < j} ∇u ⇀ ∇u`. A diagonal selection `k ↦ ν k`
(`exists_diagonal_tendstoWeakLp`) gives `∇(T_k u_{ν k}) ⇀ ∇u`; the error
`∇u_{ν k} - ∇(T_k u_{ν k}) = 1_{|u_{ν k}| ≥ k} ∇u_{ν k}` tends to `0` weakly
because `|{|u_{ν k}| ≥ k}| → 0` (convergence in measure to an a.e.-finite limit;
`tendstoWeakLp_indicator_of_volume_tendsto_zero`).

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thms 4.7, 4.8, 4.36.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {p : ℝ} {U : Set (Rn n)}

/-! ### Approximate gradients are in `Lᵖ` -/

/-- **Gradients of bounded `SBV_loc` functions with finite energy are in `Lᵖ(U)`**
(conditional on SBV compactness, applied to a constant sequence). -/
theorem IsSBVLoc.memLp_apGrad_of_statements (hR : SBVCompactnessStatement n p) (hn : 2 ≤ n)
    (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U) {v : Rn n → ℝ} (hv : IsSBVLoc U v)
    {M C : ℝ} (hM : ∀ᵐ x ∂(volume.restrict U), |v x| ≤ M)
    (hgrad : ∫⁻ x in U, ‖apGrad v x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : hausdorffN n (n - 1) (jumpSet v ∩ U) ≤ ENNReal.ofReal C) :
    MemLp (apGrad v) (ENNReal.ofReal p) (volume.restrict U) := by
  obtain ⟨_, _, _, _, _, hw, _⟩ := hR hn hp hU hUb (fun _ => v) M C (fun _ => hv) (fun _ => hM)
    (fun _ => hgrad) (fun _ => hjump)
  exact hw.1 0

/-- **Gradients of `GSBV^p` functions are in `Lᵖ(U)`** (conditional on SBV compactness): `∇u`
is the a.e. limit of the gradients `∇(T_k u)`, which are in `Lᵖ(U)`. -/
theorem IsGSBVp.memLp_apGrad_of_statements (hR : SBVCompactnessStatement n p) (hn : 2 ≤ n)
    (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U) {u : Rn n → ℝ}
    (hu : IsGSBVp U p u) : MemLp (apGrad u) (ENNReal.ofReal p) (volume.restrict U) := by
  obtain ⟨w, hwm, hw⟩ := exists_measurable_ae_eq_on hU.measurableSet hu.1.1
  set C : ℝ := max (∫⁻ x in U, ‖apGrad u x‖ₑ ^ p).toReal
    (hausdorffN n (n - 1) (jumpSet u ∩ U)).toReal
  have hk : ∀ k : ℕ, MemLp (apGrad (GMTFoundations.truncate k u)) (ENNReal.ofReal p)
      (volume.restrict U) :=
    fun k => (hu.1.2 k).memLp_apGrad_of_statements hR hn hp hU hUb (M := k) (C := C)
      (ae_of_all _ fun x => abs_truncate_le (Nat.cast_nonneg k) u x)
      ((lintegral_apGrad_truncate_le hU hu.1.1 (Nat.cast_nonneg k) (by linarith)).trans (by
        rw [← ENNReal.ofReal_toReal hu.2.1.ne]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      ((measure_mono (inter_subset_inter_left _ (jumpSet_truncate_subset _ _))).trans (by
        rw [← ENNReal.ofReal_toReal hu.2.2.ne]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have hlim : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun k : ℕ => apGrad (GMTFoundations.truncate k u) x) atTop (𝓝 (apGrad u x)) := by
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [ae_all_iff.2 fun k : ℕ =>
      ae_apGrad_truncate_eq_indicator hU hwm hw (Nat.cast_nonneg k)] with x hx hxU
    obtain ⟨N, hN⟩ := exists_nat_gt |w x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [hx k hxU, indicator_of_mem]
    exact show |w x| < k from hN.trans_le (by exact_mod_cast hk)
  exact memLp_of_lintegral_rpow_lt_top (by linarith)
    (aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hk k).aestronglyMeasurable) hlim) hu.2.1

/-! ### Lower semicontinuity of the jump set -/

/-- **Lower semicontinuity of the jump set** (AFP Ch. 4; conditional on SBV compactness). Let
`U ⊆ ℝⁿ` be bounded and open, `1 < p`, `u k ∈ GSBV(U)` with `∫_U ‖∇u_k‖ᵖ ≤ C`, and `u k → u₀` in
measure on `U`. Then for every open `A ⊆ U`, `ℋ^{n-1}(S_{u₀} ∩ A) ≤ liminf_k ℋ^{n-1}(S_{u_k} ∩ A)`.

Proof: SBV compactness is applied on `A` to the truncations `T_m u_k` along a subsequence
realizing the liminf, its `L¹` limit is identified as `T_m u₀`, and `m → ∞`
(`S_{T_m u₀} ↑ S_{u₀}`). The gradient bound is uniform in `k`. No
measurability or `GSBV` hypothesis on `u₀` is needed, and `U` need not be open (only `A` is). -/
theorem hausdorffN_jumpSet_inter_le_liminf_of_statements (hR : SBVCompactnessStatement n p)
    (hn : 2 ≤ n) (hp : 1 < p) (hUb : Bornology.IsBounded U)
    {u : ℕ → Rn n → ℝ} {u₀ : Rn n → ℝ} (hu : ∀ k, IsGSBV U (u k))
    (hconv : TendstoInMeasure (volume.restrict U) u atTop u₀) {C : ℝ}
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    {A : Set (Rn n)} (hA : IsOpen A) (hAU : A ⊆ U) :
    hausdorffN n (n - 1) (jumpSet u₀ ∩ A) ≤
      liminf (fun k => hausdorffN n (n - 1) (jumpSet (u k) ∩ A)) atTop := by
  set H := hausdorffN n (n - 1)
  set L := liminf (fun k => H (jumpSet (u k) ∩ A)) atTop with hLdef
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]
    exact le_top
  obtain ⟨x, hxL, hx⟩ := exists_seq_tendsto_liminf (f := atTop)
    (u := fun k => H (jumpSet (u k) ∩ A))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hxL.eventually (gt_mem_nhds (ENNReal.lt_add_right hL one_ne_zero)))
  set y : ℕ → ℕ := fun k => x (k + N)
  have hy : Tendsto y atTop atTop := hx.comp (tendsto_add_atTop_nat N)
  have hyL : Tendsto (fun k => H (jumpSet (u (y k)) ∩ A)) atTop (𝓝 L) :=
    hxL.comp (tendsto_add_atTop_nat N)
  have hL1 : L + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hL, ENNReal.one_ne_top⟩
  set C' : ℝ := max C (L + 1).toReal
  have key : ∀ m : ℕ, H (jumpSet (truncate m u₀) ∩ A) ≤ L := by
    intro m
    set v : ℕ → Rn n → ℝ := fun k => truncate m (u (y k))
    have hvg : ∀ k, ∫⁻ z in A, ‖apGrad (v k) z‖ₑ ^ p ≤ ENNReal.ofReal C' := fun k =>
      (lintegral_apGrad_truncate_le hA
        ((hu (y k)).1.mono_measure (Measure.restrict_mono_set _ hAU)) (Nat.cast_nonneg m)
        (by linarith)).trans ((lintegral_mono_set hAU).trans
          ((hgrad (y k)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    have hvj : ∀ k, H (jumpSet (v k) ∩ A) ≤ ENNReal.ofReal C' := fun k =>
      (measure_mono (inter_subset_inter_left _ (jumpSet_truncate_subset _ _))).trans
        ((hN (k + N) (by omega)).le.trans (by
          rw [← ENNReal.ofReal_toReal hL1]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    have hvS : ∀ k, IsSBVLoc A (v k) := fun k => ((hu (y k)).2 m).mono hAU
    obtain ⟨φ, v₀, hφ, hv₀, hL1v, -, hlsc⟩ := hR hn hp hA (hUb.subset hAU) v m C' hvS
      (fun k => ae_of_all _ fun z => abs_truncate_le (Nat.cast_nonneg m) _ z) hvg hvj
    have h1 : TendstoInMeasure (volume.restrict A) (fun k => v (φ k)) atTop v₀ :=
      tendstoInMeasure_of_tendsto_lintegral (fun k => (hvS _).aemeasurable hA)
        (hv₀.aemeasurable hA) hL1v
    have h2 : TendstoInMeasure (volume.restrict A) (fun k => v (φ k)) atTop (truncate m u₀) :=
      (tendstoInMeasure_truncate (tendstoInMeasure_restrict_of_subset hAU hconv) m).comp
        (hy.comp hφ.tendsto_atTop)
    have hJ : jumpSet v₀ ∩ A = jumpSet (truncate m u₀) ∩ A :=
      jumpSet_inter_eq_of_ae_eq_on hA
        ((ae_restrict_iff' hA.measurableSet).1 (tendstoInMeasure_ae_unique h1 h2))
    rw [← hJ]
    refine (hlsc A hA subset_rfl).trans ?_
    calc liminf (fun k => H (jumpSet (v (φ k)) ∩ A)) atTop
        ≤ liminf (fun k => H (jumpSet (u (y (φ k))) ∩ A)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k =>
            measure_mono (inter_subset_inter_left _ (jumpSet_truncate_subset _ _)))
      _ = L := (hyL.comp hφ.tendsto_atTop).liminf_eq
  exact le_of_tendsto' (tendsto_measure_jumpSet_truncate_inter H A u₀) key

/-! ### Closure -/

section Closure

variable {u : ℕ → Rn n → ℝ} {u₀ : Rn n → ℝ} {C : ℝ}

/-- One truncation level along a subsequence: SBV compactness applied to `T_m u_{ψ k}`, with the
limit identified as `T_m u₀`. -/
theorem exists_subseq_tendstoWeakLp_apGrad_truncate_of_statements
    (hR : SBVCompactnessStatement n p) (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ∀ k, IsGSBV U (u k))
    (hconv : TendstoInMeasure (volume.restrict U) u atTop u₀)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (u k) ∩ U) ≤ ENNReal.ofReal C) (m : ℕ)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ χ : ℕ → ℕ, Tendsto χ atTop atTop ∧ IsSBVLoc U (truncate m u₀) ∧
      TendstoWeakLp p U (fun k => apGrad (truncate m (u (ψ (χ k))))) (apGrad (truncate m u₀)) := by
  set v : ℕ → Rn n → ℝ := fun k => truncate m (u (ψ k))
  obtain ⟨φ, v₀, hφ, hv₀, hL1, hw, -⟩ := hR hn hp hU hUb v m C (fun k => (hu (ψ k)).2 m)
    (fun k => ae_of_all _ fun x => abs_truncate_le (Nat.cast_nonneg m) _ x)
    (fun k => (lintegral_apGrad_truncate_le hU (hu (ψ k)).1 (Nat.cast_nonneg m)
      (by linarith)).trans (hgrad _))
    (fun k => (measure_mono (inter_subset_inter_left _ (jumpSet_truncate_subset _ _))).trans
      (hjump _))
  have h1 : TendstoInMeasure (volume.restrict U) (fun k => v (φ k)) atTop v₀ :=
    tendstoInMeasure_of_tendsto_lintegral (fun k => ((hu _).2 m).aemeasurable hU)
      (hv₀.aemeasurable hU) hL1
  have h2 : TendstoInMeasure (volume.restrict U) (fun k => v (φ k)) atTop (truncate m u₀) :=
    (tendstoInMeasure_truncate hconv m).comp (hψ.comp hφ.tendsto_atTop)
  have heq : ∀ᵐ y ∂volume, y ∈ U → v₀ y = truncate m u₀ y :=
    (ae_restrict_iff' hU.measurableSet).1 (tendstoInMeasure_ae_unique h1 h2)
  refine ⟨φ, hφ.tendsto_atTop, hv₀.congr_ae heq, hw.congr_ae (fun k => EventuallyEq.rfl) ?_⟩
  exact (ae_restrict_iff' hU.measurableSet).2
    (Eventually.of_forall fun x hx => apGrad_eq_of_ae_eq_on hU heq hx)

/-- **Truncated limits** (conditional on SBV compactness): under the hypotheses of the closure
theorem, for each `m`, `T_m u₀ ∈ SBV_loc(U)` and `∇(T_m u_k) ⇀ ∇(T_m u₀)` weakly in `Lᵖ(U)`. -/
theorem tendstoWeakLp_apGrad_truncate_of_statements (hR : SBVCompactnessStatement n p)
    (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hu : ∀ k, IsGSBV U (u k)) (hconv : TendstoInMeasure (volume.restrict U) u atTop u₀)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (u k) ∩ U) ≤ ENNReal.ofReal C) (m : ℕ) :
    IsSBVLoc U (truncate m u₀) ∧
      TendstoWeakLp p U (fun k => apGrad (truncate m (u k))) (apGrad (truncate m u₀)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨_, _, hS, hW⟩ := exists_subseq_tendstoWeakLp_apGrad_truncate_of_statements hR hn hp hU
    hUb hu hconv hgrad hjump m (ψ := id) tendsto_id
  have hgk : ∀ k, ∫⁻ x in U, ‖apGrad (truncate m (u k)) x‖ₑ ^ p ≤ ENNReal.ofReal C := fun k =>
    (lintegral_apGrad_truncate_le hU (hu k).1 (Nat.cast_nonneg m) hp0.le).trans (hgrad k)
  have hmem : ∀ k, MemLp (apGrad (truncate m (u k))) (ENNReal.ofReal p) (volume.restrict U) :=
    fun k => ((hu k).2 m).memLp_apGrad_of_statements hR hn hp hU hUb (M := m)
      (ae_of_all _ fun x => abs_truncate_le (Nat.cast_nonneg m) _ x) (hgk k)
      ((measure_mono (inter_subset_inter_left _ (jumpSet_truncate_subset _ _))).trans (hjump k))
  refine ⟨hS, TendstoWeakLp.of_subseq hmem hW.2.1
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (fun k => eLpNorm_le_rpow_of_lintegral_le hp0 (hmem k).aestronglyMeasurable (hgk k))
    fun ψ hψ => ?_⟩
  obtain ⟨χ, -, -, h⟩ := exists_subseq_tendstoWeakLp_apGrad_truncate_of_statements hR hn hp hU
    hUb hu hconv hgrad hjump m hψ
  exact ⟨χ, h⟩

/-- **Closure of `GSBV^p` under convergence in measure** (conditional on SBV compactness). Let
`U ⊆ ℝⁿ` be bounded and open, `1 < p`, `u k ∈ GSBV(U)` with `∫_U ‖∇u_k‖ᵖ ≤ C` and
`ℋ^{n-1}(S_{u_k} ∩ U) ≤ C`, and `u k → u₀` in measure on `U` (`u₀` is real-valued, hence a.e.
finite). Then `u₀ ∈ GSBV^p(U)`, `∫_U ‖∇u₀‖ᵖ ≤ liminf_k ∫_U ‖∇u_k‖ᵖ`,
`ℋ^{n-1}(S_{u₀} ∩ U) ≤ liminf_k ℋ^{n-1}(S_{u_k} ∩ U)`, and `∇u_k ⇀ ∇u₀` weakly in `Lᵖ(U)`
(AFP Ch. 4 via truncation). -/
theorem isGSBVp_of_tendstoInMeasure_of_statements (hR : SBVCompactnessStatement n p)
    (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hu : ∀ k, IsGSBV U (u k)) (hconv : TendstoInMeasure (volume.restrict U) u atTop u₀)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (u k) ∩ U) ≤ ENNReal.ofReal C) :
    IsGSBVp U p u₀ ∧
      ∫⁻ x in U, ‖apGrad u₀ x‖ₑ ^ p ≤ liminf (fun k => ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p) atTop ∧
      hausdorffN n (n - 1) (jumpSet u₀ ∩ U) ≤
        liminf (fun k => hausdorffN n (n - 1) (jumpSet (u k) ∩ U)) atTop ∧
      TendstoWeakLp p U (fun k => apGrad (u k)) (apGrad u₀) := by
  have hp0 : 0 < p := by linarith
  have hT := fun m => tendstoWeakLp_apGrad_truncate_of_statements hR hn hp hU hUb hu hconv
    hgrad hjump m
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  have hu₀m : AEMeasurable u₀ (volume.restrict U) := hconv.aemeasurable fun k => (hu k).1
  have hE : ∫⁻ x in U, ‖apGrad u₀ x‖ₑ ^ p ≤
      liminf (fun k => ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p) atTop := by
    refine le_of_tendsto' (tendsto_lintegral_apGrad_truncate hU hu₀m hp0) fun m => ?_
    exact ((hT m).2.lintegral_rpow_le_liminf hp).trans (liminf_le_liminf (Eventually.of_forall
      fun k => lintegral_apGrad_truncate_le hU (hu k).1 (Nat.cast_nonneg m) hp0.le))
  have hJ := hausdorffN_jumpSet_inter_le_liminf_of_statements hR hn hp hUb hu hconv hgrad hU
    subset_rfl
  have hCE : liminf (fun k => ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p) atTop ≤ ENNReal.ofReal C :=
    (liminf_le_liminf (Eventually.of_forall hgrad)).trans_eq (liminf_const _)
  have hCJ : liminf (fun k => hausdorffN n (n - 1) (jumpSet (u k) ∩ U)) atTop ≤
      ENNReal.ofReal C := (liminf_le_liminf (Eventually.of_forall hjump)).trans_eq (liminf_const _)
  have hGp : IsGSBVp U p u₀ := ⟨⟨hu₀m, fun m => (hT m).1⟩,
    hE.trans_lt (hCE.trans_lt ENNReal.ofReal_lt_top),
    hJ.trans_lt (hCJ.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hGp, hE, hJ, ?_⟩
  -- weak convergence of the gradients
  have hmem : ∀ k, MemLp (apGrad (u k)) (ENNReal.ofReal p) (volume.restrict U) := fun k =>
    IsGSBVp.memLp_apGrad_of_statements hR hn hp hU hUb
      ⟨hu k, (hgrad k).trans_lt ENNReal.ofReal_lt_top, (hjump k).trans_lt ENNReal.ofReal_lt_top⟩
  have hmem₀ := hGp.memLp_apGrad_of_statements hR hn hp hU hUb
  set B : ℝ≥0∞ := ENNReal.ofReal C ^ (1 / p)
  have hB : B < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine TendstoWeakLp.of_subseq hmem hmem₀ hB
    (fun k => eLpNorm_le_rpow_of_lintegral_le hp0 (hmem k).aestronglyMeasurable (hgrad k))
    fun ψ hψ => ?_
  choose w hwm hw using fun k => exists_measurable_ae_eq_on hU.measurableSet (hu k).1
  obtain ⟨w₀, hw₀m, hw₀⟩ := exists_measurable_ae_eq_on hU.measurableSet hu₀m
  -- `∇(T_j u₀) = 1_{|u₀| < j} ∇u₀ ⇀ ∇u₀`
  have hy : TendstoWeakLp p U (fun j : ℕ => apGrad (truncate j u₀)) (apGrad u₀) := by
    refine (tendstoWeakLp_indicator_self hp hmem₀ (S := fun j : ℕ => {y | |w₀ y| < j})
      (fun j => measurableSet_lt (continuous_abs.measurable.comp hw₀m) measurable_const)
      (Eventually.of_forall fun x => ?_)).congr_ae (fun j => ?_) EventuallyEq.rfl
    · obtain ⟨N, hN⟩ := exists_nat_gt |w₀ x|
      filter_upwards [eventually_ge_atTop N] with j hj
      exact show |w₀ x| < j from hN.trans_le (by exact_mod_cast hj)
    · exact ((ae_restrict_iff' hU.measurableSet).2 (ae_apGrad_truncate_eq_indicator hU hw₀m hw₀
        (Nat.cast_nonneg j))).mono fun x hx => hx.symm
  -- diagonal selection
  have hx : ∀ j : ℕ, TendstoWeakLp p U (fun k => apGrad (truncate j (u (ψ k))))
      (apGrad (truncate j u₀)) := fun j => (hT j).2.comp_tendsto hψ
  have hxb : ∀ j k : ℕ, eLpNorm (apGrad (truncate j (u (ψ k)))) (ENNReal.ofReal p)
      (volume.restrict U) ≤ B := fun j k =>
    eLpNorm_le_rpow_of_lintegral_le hp0 ((hx j).1 k).aestronglyMeasurable
      ((lintegral_apGrad_truncate_le hU (hu _).1 (Nat.cast_nonneg j) hp0.le).trans (hgrad _))
  obtain ⟨ν, hν, hdiag⟩ := exists_diagonal_tendstoWeakLp hp hB hxb hx hy
  -- the error term `1_{|u_{ψ (ν k)}| ≥ k} ∇u_{ψ (ν k)}` tends to `0` weakly
  set V : ℕ → Set (Rn n) := fun k => {y | (k : ℝ) ≤ |w (ψ (ν k)) y|} with hV
  have hVm : ∀ k, MeasurableSet (V k) := fun k =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hwm _))
  have hvol : Tendsto (fun k => volume (V k ∩ U)) atTop (𝓝 0) := by
    refine (tendsto_measure_le_abs_of_tendstoInMeasure hu₀m hconv
      (hψ.comp hν.tendsto_atTop)).congr fun k => ?_
    rw [Measure.restrict_apply' hU.measurableSet]
    refine measure_congr ((hw (ψ (ν k))).mono fun y hy => ?_)
    by_cases hyU : y ∈ U
    · simp [V, hyU, hy hyU]
    · simp [hyU]
  have herr := tendstoWeakLp_indicator_of_volume_tendsto_zero hp (fun k => hmem (ψ (ν k))) hB
    (fun k => eLpNorm_le_rpow_of_lintegral_le hp0 (hmem _).aestronglyMeasurable (hgrad _)) hVm
    hvol
  refine ⟨ν, (hdiag.add hp herr).congr_ae (fun k => ?_)
    (Eventually.of_forall fun x => by simp)⟩
  refine (ae_restrict_iff' hU.measurableSet).2 ?_
  filter_upwards [ae_apGrad_truncate_eq_indicator hU (hwm (ψ (ν k))) (hw (ψ (ν k)))
    (Nat.cast_nonneg k)] with x hx hxU
  simp only [Pi.add_apply, hx hxU]
  by_cases h : |w (ψ (ν k)) x| < k
  · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ V k from not_le.2 h), add_zero]
  · rw [indicator_of_notMem h, indicator_of_mem (show x ∈ V k from not_lt.1 h), zero_add]

end Closure

/-! ### Compactness for bounded `SBV_loc` sequences -/

/-- **Compactness for bounded `SBV_loc` sequences** (conditional on SBV compactness, in the form
with convergence in measure). Let `U` be bounded and open, `1 < p`, and
`v k ∈ SBV_loc(U)` with `|v k| ≤ M` a.e. on `U`, `∫_U ‖∇v_k‖ᵖ ≤ C` and
`ℋ^{n-1}(S_{v_k} ∩ U) ≤ C`. Then a subsequence converges in `L¹(U)` and in measure on `U` to some
`v₀ ∈ SBV_loc(U)` with `|v₀| ≤ M` a.e. on `U`, `∇v_{φ k} ⇀ ∇v₀` weakly in `Lᵖ(U)`, the gradient
energy is lower semicontinuous, and `ℋ^{n-1}(S_{v₀} ∩ A) ≤ liminf ℋ^{n-1}(S_{v_{φ k}} ∩ A)` for
every open `A ⊆ U`. -/
theorem exists_tendstoInMeasure_of_bounded_SBV_of_statements (hR : SBVCompactnessStatement n p)
    (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {v : ℕ → Rn n → ℝ} {M C : ℝ} (hv : ∀ k, IsSBVLoc U (v k))
    (hM : ∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (v₀ : Rn n → ℝ), StrictMono φ ∧ IsSBVLoc U v₀ ∧
      (∀ᵐ x ∂(volume.restrict U), |v₀ x| ≤ M) ∧
      Tendsto (fun k => ∫⁻ x in U, ‖v (φ k) x - v₀ x‖ₑ) atTop (𝓝 0) ∧
      TendstoInMeasure (volume.restrict U) (fun k => v (φ k)) atTop v₀ ∧
      TendstoWeakLp p U (fun k => apGrad (v (φ k))) (apGrad v₀) ∧
      ∫⁻ x in U, ‖apGrad v₀ x‖ₑ ^ p ≤
        liminf (fun k => ∫⁻ x in U, ‖apGrad (v (φ k)) x‖ₑ ^ p) atTop ∧
      ∀ A : Set (Rn n), IsOpen A → A ⊆ U →
        hausdorffN n (n - 1) (jumpSet v₀ ∩ A) ≤
          liminf (fun k => hausdorffN n (n - 1) (jumpSet (v (φ k)) ∩ A)) atTop := by
  obtain ⟨φ, v₀, hφ, hv₀, hL1, hw, hlsc⟩ := hR hn hp hU hUb v M C hv hM hgrad hjump
  have hm : TendstoInMeasure (volume.restrict U) (fun k => v (φ k)) atTop v₀ :=
    tendstoInMeasure_of_tendsto_lintegral (fun k => (hv _).aemeasurable hU)
      (hv₀.aemeasurable hU) hL1
  refine ⟨φ, v₀, hφ, hv₀, ?_, hL1, hm, hw, hw.lintegral_rpow_le_liminf hp, hlsc⟩
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun i => hM (φ (ns i))] with x hx hxM
  exact le_of_tendsto' ((continuous_abs.tendsto _).comp hx) hxM

end GMTFoundations
