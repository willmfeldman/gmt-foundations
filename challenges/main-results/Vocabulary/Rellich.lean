module

public import Vocabulary.Main

/-!
# Trusted statement: Rellich–Kondrachov compactness with compact boundary trace
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace GMTChallenge

/-- The surface measure `σ` on the unit sphere `S^{n-1} ⊆ ℝⁿ` (Mathlib's `Measure.toSphere`). -/
def sphereMeasure (n : ℕ) : Measure (sphere (0 : Rn n) 1) :=
  (volume : Measure (Rn n)).toSphere

/-- Rellich–Kondrachov compactness with compact trace on the unit ball of `ℝⁿ`, `n ≥ 1`.

If each `f k` is Lipschitz on `B̄₁` and `∫_{B₁} (f_k² + |∇f_k|²) ≤ C`, then along a subsequence
`φ`: `f_{φ k} → F` in `L²(B₁)`; `f_{φ k}|_{∂B₁} → F_tr` in `L²(∂B₁)`; `∇f_{φ k} ⇀ G` weakly in
`L²(B₁; ℝⁿ)`; and `G` is the weak gradient of `F` in `B₁`. -/
def RellichTraceClaim (n : ℕ) [NeZero n] : Prop :=
  ∀ (f : ℕ → Rn n → ℝ) (C : ℝ),
    (∀ k, ∃ L, LipschitzOnWith L (f k) (closedBall 0 1)) →
    (∀ k, ∫ y in ball (0 : Rn n) 1, (f k y ^ 2 + ‖gradient (f k) y‖ ^ 2) ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (F : Rn n → ℝ) (Ftr : sphere (0 : Rn n) 1 → ℝ)
      (G : Rn n → Rn n),
      MemLp F 2 (volume.restrict (ball 0 1)) ∧ MemLp Ftr 2 (sphereMeasure n) ∧
      MemLp G 2 (volume.restrict (ball 0 1)) ∧
      Tendsto (fun k => ∫ y in ball (0 : Rn n) 1, (f (φ k) y - F y) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ p, (f (φ k) (p : Rn n) - Ftr p) ^ 2 ∂sphereMeasure n) atTop (𝓝 0) ∧
      (∀ h : Rn n → Rn n, MemLp h 2 (volume.restrict (ball 0 1)) →
        Tendsto (fun k => ∫ y in ball (0 : Rn n) 1, ⟪gradient (f (φ k)) y, h y⟫) atTop
          (𝓝 (∫ y in ball (0 : Rn n) 1, ⟪G y, h y⟫))) ∧
      (∀ ψ : Rn n → Rn n, IsSmoothTestField (ball 0 1) ψ →
        ∫ y in ball (0 : Rn n) 1, F y * divergence ψ y =
          -∫ y in ball (0 : Rn n) 1, ⟪G y, ψ y⟫)

end GMTChallenge

end
