/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Setup
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weak limits tested against smooth functions extend to continuous functions

* `tendsto_integral_mul_of_forall_contDiff`: let `w k ≥ 0` be continuous, supported in a compact
  set `K`, with `∫ w k` eventually bounded, and let `σ` be a finite measure supported in `K`.
  If `∫ w k * g → ∫ g dσ` for every smooth `g`, then the same holds for every continuous `f`.

The proof is a `3ε` argument using uniform smooth approximation of `f`
(`Continuous.exists_contDiff_approx`).
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- If `∫ w k * g → ∫ g dσ` for all smooth `g`, with `w k ≥ 0` continuous, supported in a
compact `K`, `∫ w k` eventually bounded and the finite measure `σ` supported in `K`, then
the same holds for every continuous `f`. -/
theorem tendsto_integral_mul_of_forall_contDiff {w : ℕ → Rn n → ℝ} {σ : Measure (Rn n)}
    [IsFiniteMeasure σ] {K : Set (Rn n)} (hK : IsCompact K) (hσK : σ Kᶜ = 0)
    (hw0 : ∀ k x, 0 ≤ w k x) (hwc : ∀ k, Continuous (w k))
    (hwK : ∀ k, ∀ x ∉ K, w k x = 0) (hM : ∃ M, ∀ᶠ k in atTop, ∫ x, w k x ≤ M)
    (hlim : ∀ g : Rn n → ℝ, ContDiff ℝ ∞ g →
      Tendsto (fun k ↦ ∫ x, w k x * g x) atTop (𝓝 (∫ x, g x ∂σ)))
    {f : Rn n → ℝ} (hf : Continuous f) :
    Tendsto (fun k ↦ ∫ x, w k x * f x) atTop (𝓝 (∫ x, f x ∂σ)) := by
  obtain ⟨M, hM⟩ := hM
  -- integrability facts
  have hσ : σ.restrict K = σ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; simpa [Set.compl_def] using hσK)
  have hint : ∀ h : Rn n → ℝ, Continuous h → Integrable h σ := fun h hh => by
    rw [← hσ]; exact hh.continuousOn.integrableOn_compact hK
  have hwi : ∀ k, Integrable (w k) := fun k =>
    (hwc k).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hwK k))
  have hwhi : ∀ (k) (h : Rn n → ℝ), Continuous h → Integrable (fun x => w k x * h x) :=
    fun k h hh => ((hwc k).mul hh).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => by simp [hwK k x hx])
  set C : ℝ := |M| + σ.real Set.univ + 1 with hC
  have hCpos : 0 < C := by positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hε : 0 < δ / (3 * C) := by positivity
  obtain ⟨g, hg, hgf, -⟩ :=
    Continuous.exists_contDiff_approx (E := Rn n) (F := ℝ) (⊤ : ℕ∞) hf
    (continuous_const (y := δ / (3 * C))) (fun _ => hε)
  have hgc : Continuous g := hg.continuous
  have h1 := Metric.tendsto_nhds.1 (hlim g hg) (δ / 3) (by positivity)
  filter_upwards [h1, hM] with k hk hkM
  have hεC : δ / (3 * C) * C = δ / 3 := by field_simp
  -- error between the `w k`-integrals
  have e1 : |(∫ x, w k x * f x) - ∫ x, w k x * g x| ≤ δ / 3 := by
    have e := integral_sub (hwhi k f hf) (hwhi k g hgc)
    rw [← e]
    have : ∀ x, ‖w k x * f x - w k x * g x‖ ≤ w k x * (δ / (3 * C)) := fun x => by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hw0 k x)]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_comm, Real.dist_eq] using (hgf x).le)
        (hw0 k x)
    calc |∫ x, (w k x * f x - w k x * g x)|
        ≤ ∫ x, w k x * (δ / (3 * C)) :=
          norm_integral_le_of_norm_le ((hwi k).mul_const _) (Eventually.of_forall this)
      _ = (∫ x, w k x) * (δ / (3 * C)) := integral_mul_const _ _
      _ ≤ C * (δ / (3 * C)) := by
          apply mul_le_mul_of_nonneg_right _ hε.le
          have := le_abs_self M
          linarith [measureReal_nonneg (μ := σ) (s := Set.univ)]
      _ = δ / 3 := by rw [mul_comm]; exact hεC
  -- error between the `σ`-integrals
  have e2 : |(∫ x, g x ∂σ) - ∫ x, f x ∂σ| ≤ δ / 3 := by
    have e := integral_sub (hint g hgc) (hint f hf)
    rw [← e]
    have : ∀ x, ‖g x - f x‖ ≤ δ / (3 * C) := fun x => by
      simpa [Real.dist_eq] using (hgf x).le
    calc |∫ x, (g x - f x) ∂σ| ≤ δ / (3 * C) * σ.real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall this)
      _ ≤ δ / (3 * C) * C := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          linarith [abs_nonneg M]
      _ = δ / 3 := hεC
  rw [Real.dist_eq] at hk ⊢
  obtain ⟨a1, a2⟩ := abs_sub_lt_iff.1 hk
  obtain ⟨b1, b2⟩ := abs_le.1 e1
  obtain ⟨c1, c2⟩ := abs_le.1 e2
  rw [abs_sub_lt_iff]
  constructor <;> linarith
end GMTFoundations
