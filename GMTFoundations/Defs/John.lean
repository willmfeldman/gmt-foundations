/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Setup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# John domains and cubes

* `IsJohnDomain Ω L₀ x₀`: `Ω` is an `L₀`-John domain with base point `x₀` (distance-carrot form):
  every `x ∈ Ω` is joined to `x₀` by a curve `γ : [0,1] → Ω` with
  `L₀⁻¹ |γ(t) - x| ≤ dist(γ(t), ℝⁿ \ Ω)`.
* `closedCube x s = {y | ∀ i, |yᵢ - xᵢ| ≤ s/2}`: the closed cube with centre `x` and side `s`.

The distance carrot condition is the form used in R. Hurri-Syrjänen, *An improved Poincaré
inequality*, Proc. AMS 120 (1994) 213–222; it needs no rectifiability of the curves.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open Set Metric

variable {n : ℕ}

/-- `Ω` is an `L₀`-John domain with base point `x₀`: `x₀ ∈ Ω`, and every `x ∈ Ω` is joined to
`x₀` by a curve `γ : [0,1] → Ω` with `L₀⁻¹ |γ(t) - x| ≤ dist(γ(t), ℝⁿ \ Ω)`. -/
def IsJohnDomain (Ω : Set (Rn n)) (L₀ : ℝ) (x₀ : Rn n) : Prop :=
  x₀ ∈ Ω ∧ ∀ x ∈ Ω, ∃ γ : ℝ → Rn n, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = x₀ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω ∧ L₀⁻¹ * ‖γ t - x‖ ≤ infDist (γ t) Ωᶜ

/-- The closed cube `{y | ∀ i, |yᵢ - xᵢ| ≤ s/2}` with centre `x` and side `s`
(diameter `s √n`). -/
def closedCube (x : Rn n) (s : ℝ) : Set (Rn n) := {y | ∀ i, |y i - x i| ≤ s / 2}

end GMTFoundations
