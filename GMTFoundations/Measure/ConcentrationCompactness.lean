/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Measure.ConcentrationCompactness.Construction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Multi-bubble concentration–compactness on `ℝ`

For a sequence `f n : ℝ → ℝ≥0∞` with `∫⁻ f n ≤ M < ∞`, a subsequence splits into countably many
bubbles that move apart, each concentrating a mass `m j` near its centre `a j n`, and a remainder
that is weakly vanishing once the first `J` bubbles are cut out. This is a multi-bubble form of
the concentration–compactness principle of P.-L. Lions (1984; full reference below), proved
directly by iterating the concentration function.

## Main definitions

* `GMTFoundations.levyConcentration g R`: Lévy's concentration function `sup_c ∫_{B(c,R)} g`.
* `GMTFoundations.bubbleRemainder g c r J`: `g` with the balls `B(c j, r j)`, `j < J`, cut out.
* `GMTFoundations.IsBubbleDecomposition f a m`: separation of the centres `a j n`, concentration
  of mass `m j` near `a j n` for every bubble and every large radius (two-sided), and weak
  vanishing of the remainder.

## Main results

* `GMTFoundations.exists_bubbleDecomposition`: every bounded sequence has a subsequence with a
  bubble decomposition whose masses add up to at most `M`. No measurability of `f n` is needed.
* `GMTFoundations.exists_bubbleDecomposition_anchor`: if every `f n` has mass `≥ κ > 0` on
  `(-1, 1)`, bubble `0` can be centred at `0` and has mass `≥ κ`.
* API: `IsBubbleDecomposition.comp` (further subsequences), `vanishing_of_le` (every `J' ≥ J` and
  variable cut radii), `eventually_annulus_le` and `exists_annulus_le` (annuli of small mass),
  `perm` (relabelling), `recentre` (moving a centre by a bounded amount).

## Implementation notes

The proof (`GMTFoundations/Measure/ConcentrationCompactness/Construction.lean`) iterates Lions'
concentration function on the measures `volume.withDensity (f n)`, each bubble carrying at least
half of the current concentration level, takes all limits along the hyperfilter on
`ℕ`, and extracts one subsequence at the end. The bubble masses are not claimed to be
nonincreasing in `j`. Masses may be `0` (dummy bubbles encode the case of finitely many
bubbles).

## References

* P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The
  locally compact case, part 1*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 109–145.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

/-- Lévy's concentration function `Q_g(R) = sup_c ∫_{B(c,R)} g` (as in Lions 1984). -/
def levyConcentration (g : ℝ → ℝ≥0∞) (R : ℝ) : ℝ≥0∞ :=
  ⨆ c : ℝ, ∫⁻ x in ball c R, g x

/-- `g` with the balls `B(c j, r j)`, `j < J`, cut out. -/
def bubbleRemainder (g : ℝ → ℝ≥0∞) (c r : ℕ → ℝ) (J : ℕ) : ℝ → ℝ≥0∞ :=
  (⋃ j < J, ball (c j) (r j))ᶜ.indicator g

/-- A bubble decomposition of the sequence `f`: centres `a j n` of the `j`-th bubble at time `n`,
bubble masses `m j`. Masses may be `0` (finitely many genuine bubbles: the bubbles beyond them
are "dummy" bubbles). -/
structure IsBubbleDecomposition (f : ℕ → ℝ → ℝ≥0∞) (a : ℕ → ℕ → ℝ) (m : ℕ → ℝ≥0∞) : Prop where
  mass_ne_top : ∀ j, m j ≠ ∞
  /-- Separation: `|a_i^n - a_j^n| → ∞` for `i ≠ j`. -/
  tendsto_abs_sub : ∀ i j, i ≠ j → Tendsto (fun n => |a i n - a j n|) atTop atTop
  /-- Concentration: for every bubble and every radius `R ≥ R₀`, the mass of `f n` in
  `B(a j n, R)` is eventually within `η` of `m j`. -/
  concentration : ∀ j, ∀ η : ℝ≥0∞, 0 < η → ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ n in atTop,
    (∫⁻ x in ball (a j n) R, f n x) ≤ m j + η ∧ m j ≤ (∫⁻ x in ball (a j n) R, f n x) + η
  /-- Weak vanishing of the remainder (canonical form: one cut radius `R₀` for
  all bubbles; `vanishing_of_le` gives every `J' ≥ J` and variable cut radii `≥ R₀`). -/
  vanishing : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (J : ℕ) (R₀ : ℝ), ∀ R : ℝ,
    limsup (fun n => levyConcentration (bubbleRemainder (f n) (a · n) (fun _ => R₀) J) R) atTop ≤ ε

/-! ### Monotonicity of the remainder -/

/-- Cutting out more removes more. -/
theorem bubbleRemainder_le_of_subset (g : ℝ → ℝ≥0∞) {c r c' r' : ℕ → ℝ} {J J' : ℕ}
    (h : (⋃ j < J, ball (c j) (r j)) ⊆ ⋃ j < J', ball (c' j) (r' j)) :
    bubbleRemainder g c' r' J' ≤ bubbleRemainder g c r J :=
  fun x => indicator_le_indicator_of_subset (compl_subset_compl.2 h) (fun _ => zero_le) x

theorem levyConcentration_mono {g g' : ℝ → ℝ≥0∞} (h : g ≤ g') (R : ℝ) :
    levyConcentration g R ≤ levyConcentration g' R :=
  iSup_mono fun _ => lintegral_mono fun x => h x

/-- Cutting out more lowers the `limsup` of the concentration functions. -/
theorem limsup_levyConcentration_le_of_subset (f : ℕ → ℝ → ℝ≥0∞) {c r c' r' : ℕ → ℕ → ℝ}
    {J J' : ℕ}
    (h : ∀ᶠ n in atTop, (⋃ j < J, ball (c j n) (r j n)) ⊆ ⋃ j < J', ball (c' j n) (r' j n))
    (R : ℝ) :
    limsup (fun n => levyConcentration (bubbleRemainder (f n) (c' · n) (r' · n) J') R) atTop ≤
      limsup (fun n => levyConcentration (bubbleRemainder (f n) (c · n) (r · n) J) R) atTop :=
  limsup_le_limsup (h.mono fun _ hn =>
    levyConcentration_mono (bubbleRemainder_le_of_subset _ hn) R)

namespace IsBubbleDecomposition

variable {f : ℕ → ℝ → ℝ≥0∞} {a : ℕ → ℕ → ℝ} {m : ℕ → ℝ≥0∞}

/-- Further subsequences. -/
theorem comp (h : IsBubbleDecomposition f a m) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsBubbleDecomposition (fun k => f (ψ k)) (fun j k => a j (ψ k)) m where
  mass_ne_top := h.mass_ne_top
  tendsto_abs_sub i j hij := (h.tendsto_abs_sub i j hij).comp hψ.tendsto_atTop
  concentration j η hη := by
    obtain ⟨R₀, hR₀⟩ := h.concentration j η hη
    exact ⟨R₀, fun R hR => hψ.tendsto_atTop.eventually (hR₀ R hR)⟩
  vanishing ε hε := by
    obtain ⟨J, R₀, hJ⟩ := h.vanishing ε hε
    refine ⟨J, R₀, fun R => le_trans ?_ (hJ R)⟩
    exact limsup_le_limsup_of_le (u := fun n =>
      levyConcentration (bubbleRemainder (f n) (a · n) (fun _ => R₀) J) R) hψ.tendsto_atTop

/-- Weak vanishing for every `J' ≥ J` and every family of cut radii `r j n ≥ R₀`. -/
theorem vanishing_of_le (h : IsBubbleDecomposition f a m) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (J : ℕ) (R₀ : ℝ), ∀ J' ≥ J, ∀ r : ℕ → ℕ → ℝ, (∀ j n, R₀ ≤ r j n) → ∀ R : ℝ,
      limsup (fun n => levyConcentration (bubbleRemainder (f n) (a · n) (r · n) J') R) atTop
        ≤ ε := by
  obtain ⟨J, R₀, hJ⟩ := h.vanishing ε hε
  refine ⟨J, R₀, fun J' hJ' r hr R => le_trans ?_ (hJ R)⟩
  refine limsup_levyConcentration_le_of_subset f (c := a) (r := fun _ _ => R₀)
    (Eventually.of_forall fun n => ?_) R
  refine iUnion₂_subset fun j hj => ?_
  exact (ball_subset_ball (hr j n)).trans
    (subset_iUnion₂ (s := fun j (_ : j < J') => ball (a j n) (r j n)) j (hj.trans_le hJ'))

/-- Annuli beyond `R₀` carry mass `≤ η` (any width). -/
theorem eventually_annulus_le (h : IsBubbleDecomposition f a m) (j : ℕ) {η : ℝ≥0∞}
    (hη : 0 < η) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ R' : ℝ, ∀ᶠ n in atTop,
      (∫⁻ x in ball (a j n) R' \ ball (a j n) R, f n x) ≤ η := by
  rcases eq_or_ne η ∞ with rfl | hηt
  · exact ⟨0, fun _ _ _ => Eventually.of_forall fun _ => le_top⟩
  obtain ⟨R₀, hR₀⟩ := h.concentration j (η / 2) (ENNReal.half_pos hη.ne')
  refine ⟨R₀, fun R hR R' => ?_⟩
  rcases le_or_gt R' R with hRR | hRR
  · refine Eventually.of_forall fun n => ?_
    rw [sdiff_eq_empty.2 (ball_subset_ball hRR), Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  filter_upwards [hR₀ R hR, hR₀ R' (hR.trans hRR.le)] with n h1 h2
  have hsplit : ∫⁻ x in ball (a j n) R', f n x =
      (∫⁻ x in ball (a j n) R, f n x) + ∫⁻ x in ball (a j n) R' \ ball (a j n) R, f n x := by
    rw [← lintegral_inter_add_sdiff (f n) (ball (a j n) R') measurableSet_ball,
      inter_eq_right.2 (ball_subset_ball hRR.le)]
  have hfin : ∫⁻ x in ball (a j n) R, f n x ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h.mass_ne_top j,
      (ENNReal.div_lt_top hηt two_ne_zero).ne⟩) h1.1
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  calc (∫⁻ x in ball (a j n) R, f n x) + ∫⁻ x in ball (a j n) R' \ ball (a j n) R, f n x
      = ∫⁻ x in ball (a j n) R', f n x := hsplit.symm
    _ ≤ m j + η / 2 := h2.1
    _ ≤ (∫⁻ x in ball (a j n) R, f n x) + η / 2 + η / 2 := add_le_add_left h1.2 _
    _ = (∫⁻ x in ball (a j n) R, f n x) + η := by rw [add_assoc, ENNReal.add_halves]

/-- Common radius for the first `J` bubbles. -/
theorem exists_annulus_le (h : IsBubbleDecomposition f a m) (J : ℕ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ R' : ℝ, ∀ j < J, ∀ᶠ n in atTop,
      (∫⁻ x in ball (a j n) R' \ ball (a j n) R, f n x) ≤ η := by
  induction J with
  | zero => exact ⟨0, fun _ _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ J ih =>
    obtain ⟨R₁, h₁⟩ := ih
    obtain ⟨R₂, h₂⟩ := h.eventually_annulus_le J hη
    refine ⟨max R₁ R₂, fun R hR R' j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact h₁ R ((le_max_left _ _).trans hR) R' j hj
    · exact h₂ R ((le_max_right _ _).trans hR) R'

/-- Relabel the bubbles. -/
theorem perm (h : IsBubbleDecomposition f a m) (σ : Equiv.Perm ℕ) :
    IsBubbleDecomposition f (fun j => a (σ j)) (fun j => m (σ j)) where
  mass_ne_top j := h.mass_ne_top (σ j)
  tendsto_abs_sub i j hij := h.tendsto_abs_sub (σ i) (σ j) (σ.injective.ne hij)
  concentration j := h.concentration (σ j)
  vanishing ε hε := by
    obtain ⟨J, R₀, hJ⟩ := h.vanishing ε hε
    refine ⟨(Finset.range J).sup (fun i => σ.symm i) + 1, R₀, fun R => le_trans ?_ (hJ R)⟩
    refine limsup_levyConcentration_le_of_subset f (c := a) (r := fun _ _ => R₀)
      (c' := fun j n => a (σ j) n) (r' := fun _ _ => R₀) (Eventually.of_forall fun n => ?_) R
    refine iUnion₂_subset fun i hi => ?_
    have hle : σ.symm i < (Finset.range J).sup (fun i => σ.symm i) + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i => σ.symm i) (Finset.mem_range.2 hi))
    have := subset_iUnion₂ (s := fun j (_ : j < (Finset.range J).sup (fun i => σ.symm i) + 1) =>
      ball (a (σ j) n) R₀) (σ.symm i) hle
    simpa using this

/-- Move one centre by a bounded amount. -/
theorem recentre (h : IsBubbleDecomposition f a m) (j₀ : ℕ) (c : ℕ → ℝ) {A : ℝ}
    (hA : ∀ n, |a j₀ n - c n| ≤ A) : IsBubbleDecomposition f (Function.update a j₀ c) m := by
  set a' := Function.update a j₀ c
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hdist : ∀ j n, dist (a' j n) (a j n) ≤ A := by
    intro j n
    rw [Real.dist_eq]
    by_cases hj : j = j₀
    · subst hj; simpa [a', abs_sub_comm] using hA n
    · simpa [a', Function.update_of_ne hj] using hA0
  refine ⟨h.mass_ne_top, fun i j hij => ?_, fun j η hη => ?_, fun ε hε => ?_⟩
  · refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right _ (-(2 * A)) (h.tendsto_abs_sub i j hij))
    have h1 := hdist i n
    have h2 := hdist j n
    rw [Real.dist_eq] at h1 h2
    have := abs_sub_le (a i n) (a' i n) (a j n)
    have := abs_sub_le (a' i n) (a' j n) (a j n)
    rw [abs_sub_comm (a i n) (a' i n)] at *
    linarith
  · obtain ⟨R₀, hR₀⟩ := h.concentration j η hη
    refine ⟨R₀ + A, fun R hR => ?_⟩
    filter_upwards [hR₀ (R + A) (by linarith), hR₀ (R - A) (by linarith)] with n h1 h2
    refine ⟨(lintegral_mono_set (ball_subset_ball' ?_)).trans h1.1,
      h2.2.trans (add_le_add_left (lintegral_mono_set (ball_subset_ball' ?_)) _)⟩
    · linarith [hdist j n]
    · rw [dist_comm]; linarith [hdist j n]
  · obtain ⟨J, R₀, hJ⟩ := h.vanishing ε hε
    refine ⟨J, R₀ + A, fun R => le_trans ?_ (hJ R)⟩
    refine limsup_levyConcentration_le_of_subset f (c := a) (r := fun _ _ => R₀)
      (c' := a') (r' := fun _ _ => R₀ + A) (Eventually.of_forall fun n => ?_) R
    refine iUnion₂_mono fun j _ => ball_subset_ball' ?_
    rw [dist_comm]; linarith [hdist j n]

end IsBubbleDecomposition

/-! ### The main theorem -/

open ConcentrationCompactness in
/-- **Multi-bubble concentration–compactness** (in the spirit of Lions 1984). Every sequence with
`∫⁻ f n ≤ M < ∞` has a subsequence with a bubble decomposition whose masses add up to at most `M`.
No measurability of `f n` is needed. -/
theorem exists_bubbleDecomposition {f : ℕ → ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ n, ∫⁻ x, f n x ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (a : ℕ → ℕ → ℝ) (m : ℕ → ℝ≥0∞),
      ∑' j, m j ≤ M ∧ IsBubbleDecomposition (fun k => f (φ k)) a m := by
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℕ → Measure ℝ, μ = fun n => volume.withDensity (f n) := ⟨_, rfl⟩
  -- W1–W3
  have hW : ∀ n s, μ n s = ∫⁻ x in s, f n x := fun n s => by
    rw [hμdef]; exact withDensity_apply' _ s
  have hμ : ∀ n, μ n univ ≤ M := fun n => by rw [hW, Measure.restrict_univ]; exact hfM n
  obtain ⟨φ, hφ, hE1, hE2, hE3⟩ := exists_extraction hμ hM
  refine ⟨φ, hφ, fun j k => centre μ j (φ k), bmass μ, tsum_bmass_le hμ hM,
    bmass_ne_top hμ hM, fun i j hij => ?_, fun j η hη => ?_, fun ε hε => ?_⟩
  · -- separation
    refine Filter.tendsto_atTop.2 fun A => ?_
    filter_upwards [hE1 i j hij ⌈A⌉₊] with k hk
    exact (Nat.le_ceil A).trans hk
  · -- concentration (2.3)
    have hlam := bmass_ne_top hμ hM j
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨K₀, hK₀⟩ :=
      (ENNReal.tendsto_nhds_zero.1 (tendsto_bmass_sub_prof hμ hM j) _ hη2).exists
    have hK₀' : bmass μ j ≤ prof μ j K₀ + η / 2 := tsub_le_iff_left.1 hK₀
    refine ⟨K₀, fun R hR => ?_⟩
    have hR0 : 0 ≤ R := le_trans (Nat.cast_nonneg _) hR
    have hK₁ : K₀ ≤ ⌊R⌋₊ := Nat.le_floor hR
    have hup : ∀ᶠ k in atTop, μ (φ k) (ball (centre μ j (φ k)) ⌈R⌉₊) < bmass μ j + η :=
      (hE2 j ⌈R⌉₊).eventually_lt_const
        ((prof_le_bmass μ j _).trans_lt (ENNReal.lt_add_right hlam hη.ne'))
    have hlow : ∀ᶠ k in atTop,
        prof μ j ⌊R⌋₊ < μ (φ k) (ball (centre μ j (φ k)) ⌊R⌋₊) + η / 2 :=
      ((hE2 j ⌊R⌋₊).add_const (η / 2)).eventually_const_lt
        (ENNReal.lt_add_right (ne_top_of_le_ne_top hlam (prof_le_bmass μ j _)) hη2.ne')
    filter_upwards [hup, hlow] with k h1 h2
    rw [← hW]
    refine ⟨(measure_mono (ball_subset_ball (Nat.le_ceil R))).trans h1.le, ?_⟩
    calc bmass μ j ≤ prof μ j K₀ + η / 2 := hK₀'
      _ ≤ prof μ j ⌊R⌋₊ + η / 2 := add_le_add_left (prof_mono μ j hK₁) _
      _ ≤ μ (φ k) (ball (centre μ j (φ k)) ⌊R⌋₊) + η / 2 + η / 2 := add_le_add_left h2.le _
      _ = μ (φ k) (ball (centre μ j (φ k)) ⌊R⌋₊) + η := by rw [add_assoc, ENNReal.add_halves]
      _ ≤ μ (φ k) (ball (centre μ j (φ k)) R) + η :=
        add_le_add_left (measure_mono (ball_subset_ball (Nat.floor_le hR0))) _
  · -- vanishing (2.2)
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have h2lam : Tendsto (fun J => 2 * bmass μ J) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (tendsto_bmass_zero hμ hM)
        (Or.inr ENNReal.ofNat_ne_top)
    obtain ⟨J, hJ⟩ := (ENNReal.tendsto_nhds_zero.1 h2lam _ hε2).exists
    have hsum : Tendsto (fun K => ∑ i ∈ Finset.range J, (bmass μ i - prof μ i K)) atTop
        (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range J) fun i _ => tendsto_bmass_sub_prof hμ hM i
    obtain ⟨K, hK⟩ := (ENNReal.tendsto_nhds_zero.1 hsum _ hε2).exists
    refine ⟨J, K, fun R => ?_⟩
    have hle : ∀ k, levyConcentration (bubbleRemainder (f (φ k))
        (fun j => centre μ j (φ k)) (fun _ => (K : ℝ)) J) R ≤ outerMass μ J K ⌈R⌉₊ (φ k) := by
      intro k
      refine iSup_le fun c => ?_
      have hS : (⋃ j < J, ball (centre μ j (φ k)) (K : ℝ)) = outerSet μ J K (φ k) := rfl
      rw [bubbleRemainder, hS, setLIntegral_indicator (measurableSet_outerSet μ J K (φ k)).compl,
        ← hW]
      exact le_iSup_of_le c (measure_mono (inter_subset_inter_right _
        (ball_subset_ball (Nat.le_ceil R))))
    calc limsup (fun k => levyConcentration (bubbleRemainder (f (φ k))
          (fun j => centre μ j (φ k)) (fun _ => (K : ℝ)) J) R) atTop
        ≤ limsup (fun k => outerMass μ J K ⌈R⌉₊ (φ k)) atTop :=
          limsup_le_limsup (Eventually.of_forall hle)
      _ = ulim (outerMass μ J K ⌈R⌉₊) := (hE3 J K ⌈R⌉₊).limsup_eq
      _ ≤ 2 * bmass μ J + ∑ i ∈ Finset.range J, (bmass μ i - prof μ i K) :=
          ulim_outerMass_le hμ hM J K ⌈R⌉₊
      _ ≤ ε / 2 + ε / 2 := add_le_add hJ hK
      _ = ε := ENNReal.add_halves ε

/-- Anchored version: with mass `≥ κ` on `(-1, 1)`, bubble `0` sits at `0`
and has mass `≥ κ`. -/
theorem exists_bubbleDecomposition_anchor {f : ℕ → ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ n, ∫⁻ x, f n x ≤ M) {κ : ℝ≥0∞} (hκ : 0 < κ)
    (hfκ : ∀ n, κ ≤ ∫⁻ x in ball (0 : ℝ) 1, f n x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (a : ℕ → ℕ → ℝ) (m : ℕ → ℝ≥0∞),
      ∑' j, m j ≤ M ∧ IsBubbleDecomposition (fun k => f (φ k)) a m ∧ (∀ k, a 0 k = 0) ∧
        κ ≤ m 0 := by
  obtain ⟨φ, hφ, a, m, hm, h⟩ := exists_bubbleDecomposition hM hfM
  have hκt : κ ≠ ∞ :=
    ne_top_of_le_ne_top hM ((hfκ 0).trans ((setLIntegral_le_lintegral _ _).trans (hfM 0)))
  obtain ⟨J, R₀, hJ⟩ := h.vanishing (κ / 2) (ENNReal.half_pos hκ.ne')
  -- some bubble among the first `J` does not escape to infinity
  have hclaim : ∃ j₀ < J, ¬ Tendsto (fun k => |a j₀ k|) atTop atTop := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ k in atTop, ∀ j ∈ Finset.range J, R₀ + 1 ≤ |a j k| :=
      (eventually_all_finset _).2 fun j hj =>
        Filter.tendsto_atTop.1 (hcon j (Finset.mem_range.1 hj)) (R₀ + 1)
    have hlow : ∀ᶠ k in atTop,
        κ ≤ levyConcentration (bubbleRemainder (f (φ k)) (a · k) (fun _ => R₀) J) 1 := by
      filter_upwards [hev] with k hk
      refine le_trans ?_ (le_iSup (fun c => ∫⁻ x in ball c 1,
        bubbleRemainder (f (φ k)) (a · k) (fun _ => R₀) J x) (0 : ℝ))
      refine (hfκ (φ k)).trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball
        fun x hx => ?_))
      rw [bubbleRemainder, indicator_of_mem]
      intro hxS
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxS
      have h1 := hk j (Finset.mem_range.2 hj)
      rw [mem_ball, Real.dist_eq] at hx hxj
      have h2 := abs_sub_abs_le_abs_sub (a j k) x
      rw [abs_sub_comm (a j k) x] at h2
      simp only [sub_zero] at hx
      linarith
    have := (le_limsup_of_frequently_le hlow.frequently).trans (hJ 1)
    exact absurd this (not_le.2 (ENNReal.half_lt_self hκ.ne' hκt))
  obtain ⟨j₀, -, hj₀⟩ := hclaim
  rw [Filter.tendsto_atTop] at hj₀
  push Not at hj₀
  obtain ⟨A, hA⟩ := hj₀
  obtain ⟨ψ, hψ, hψA⟩ := extraction_of_frequently_atTop hA
  have h' := ((h.comp hψ).recentre j₀ (fun _ => 0) (A := A)
    (fun k => by simpa using (hψA k).le)).perm (Equiv.swap 0 j₀)
  have ha0 : ∀ k, Function.update (fun j k => a j (ψ k)) j₀ (fun _ => 0)
      (Equiv.swap 0 j₀ 0) k = 0 := fun k => by simp [Equiv.swap_apply_left]
  refine ⟨φ ∘ ψ, hφ.comp hψ, _, _, ?_, h', ha0, ?_⟩
  · rw [Equiv.tsum_eq (Equiv.swap 0 j₀) m]; exact hm
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨R₁, hR₁⟩ := h'.concentration 0 η (by exact_mod_cast hη)
    obtain ⟨k, hk⟩ := (hR₁ (max R₁ 1) (le_max_left _ _)).exists
    have hk1 := hk.1
    rw [ha0] at hk1
    calc κ ≤ ∫⁻ x in ball (0 : ℝ) 1, f (φ (ψ k)) x := hfκ _
      _ ≤ ∫⁻ x in ball (0 : ℝ) (max R₁ 1), f (φ (ψ k)) x :=
          lintegral_mono_set (ball_subset_ball (le_max_right _ _))
      _ ≤ _ := hk1

end GMTFoundations
