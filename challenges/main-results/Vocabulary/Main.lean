module

public import Mathlib

/-!
# Trusted vocabulary: shared notions, Reifenberg and perimeter claims

The Euclidean space `ℝⁿ`, the normalized Hausdorff measure, the divergence, smooth compactly
supported test fields and countable rectifiability, and the claims for the Reifenberg theorems
and the structure theory of sets of locally finite perimeter. See `Vocabulary.lean` for the
complete trusted surface.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace GMTChallenge

/-- The Euclidean space `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `ω_n = |B₁|`, the Lebesgue measure of the unit ball of `ℝⁿ`. -/
def unitBallVolume (n : ℕ) : ℝ :=
  (volume (ball (0 : Rn n) 1)).toReal

/-- The normalized `d`-dimensional Hausdorff measure `ℋ^d = (ω_d / 2^d) μH[d]` on `ℝⁿ`. -/
def hausdorffN (n d : ℕ) : Measure (Rn n) :=
  ENNReal.ofReal (unitBallVolume d / 2 ^ d) • (Measure.hausdorffMeasure (d : ℝ))

/-- The divergence `div ξ(x) = tr Dξ(x)` of a vector field `ξ : ℝⁿ → ℝⁿ`. -/
def divergence {n : ℕ} (ξ : Rn n → Rn n) (x : Rn n) : ℝ :=
  LinearMap.trace ℝ (Rn n) (fderiv ℝ ξ x : Rn n →ₗ[ℝ] Rn n)

/-- `ξ ∈ C^∞_c(Ω; ℝⁿ)`: `ξ` is smooth and has compact support contained in `Ω`. -/
def IsSmoothTestField {n : ℕ} (Ω : Set (Rn n)) (ξ : Rn n → Rn n) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ Ω

/-- `S ⊆ ℝⁿ` is countably `ℋ^k`-rectifiable: up to an `ℋ^k`-null set, `S` is contained in a
countable union of Lipschitz images of `ℝ^k`. -/
def IsCountablyRectifiable (n k : ℕ) (S : Set (Rn n)) : Prop :=
  ∃ f : ℕ → Rn k → Rn n, (∀ i, ∃ C, LipschitzWith C (f i)) ∧
    hausdorffN n k (S \ ⋃ i, range (f i)) = 0

/-! ### Reifenberg theorems for hyperplanes -/

/-- The squared Jones number with respect to affine hyperplanes,
`β²_μ(x, r) = inf_{p, ‖ν‖ = 1} r^{-(n-1)} ∫_{B_r(x)} ⟪y − p, ν⟫² / r² dμ(y)`. -/
def jonesBetaSq {n : ℕ} (μ : Measure (Rn n)) (x : Rn n) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (p : Rn n) (ν : Rn n) (_ : ‖ν‖ = 1),
    (∫⁻ y in ball x r, ENNReal.ofReal (⟪y - p, ν⟫ ^ 2 / r ^ 2) ∂μ) / ENNReal.ofReal (r ^ (n - 1))

open scoped Classical in
/-- Discrete Reifenberg theorem for hyperplanes ([NV, Theorem 3.4], `k = n − 1`, `ε_n = 0`).

For `n ≥ 2` there are `δ > 0` and `D` such that: if `{B_{r_j}(x_j)}_{j ∈ J}` is a finite
collection of pairwise disjoint balls contained in `B₂`, `μ = Σ_j ω_{n-1} r_j^{n-1} δ_{x_j}`, and
`∫_{B_s(y)} ∫_0^s β²_μ(z, t) dt/t dμ(z) < δ² s^{n-1}` for every ball `B_s(y) ⊆ B₂`, then
`Σ_{x_j ∈ B₁} r_j^{n-1} < D`. -/
def DiscreteReifenbergClaim (n : ℕ) : Prop :=
  2 ≤ n →
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℝ, ∀ {ι : Type} (J : Finset ι) (x : ι → Rn n) (r : ι → ℝ),
      (∀ j ∈ J, 0 < r j) → (∀ j ∈ J, ball (x j) (r j) ⊆ ball 0 2) →
      (J : Set ι).Pairwise (fun i j => Disjoint (ball (x i) (r i)) (ball (x j) (r j))) →
      (∀ (y : Rn n) (s : ℝ), 0 < s → ball y s ⊆ ball 0 2 →
        ∫⁻ z in ball y s, (∫⁻ t in Ioo 0 s,
            jonesBetaSq (∑ j ∈ J, ENNReal.ofReal (unitBallVolume (n - 1) * r j ^ (n - 1)) •
              Measure.dirac (x j)) z t / ENNReal.ofReal t)
          ∂(∑ j ∈ J, ENNReal.ofReal (unitBallVolume (n - 1) * r j ^ (n - 1)) •
              Measure.dirac (x j)) <
          ENNReal.ofReal (δ ^ 2 * s ^ (n - 1))) →
      ∑ j ∈ J with x j ∈ ball 0 1, r j ^ (n - 1) < D

/-- Rectifiable-Reifenberg theorem for hyperplanes, rectifiability part ([NV, Theorem 3.3 (2)],
`k = n − 1`, `ε_n = 0`), under an upper density bound.

For `n ≥ 2` and every `C` there is `δ > 0` such that: if `S ⊆ B₂` is Borel with
`ℋ^{n-1}(S) < ∞`, `ℋ^{n-1}(S ∩ B_r(x)) ≤ C r^{n-1}` for every ball, and
`∫_{S ∩ B_s(y)} ∫_0^s β²_{ℋ^{n-1}⌊S}(z, t) dt/t dℋ^{n-1}(z) < δ² s^{n-1}` for every ball
`B_s(y) ⊆ B₂`, then `S ∩ B₁` is countably `ℋ^{n-1}`-rectifiable. -/
def RectifiableReifenbergClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ C : ℝ,
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set (Rn n), MeasurableSet S → S ⊆ ball 0 2 →
      hausdorffN n (n - 1) S < ∞ →
      (∀ (x : Rn n) (r : ℝ), 0 < r →
        hausdorffN n (n - 1) (S ∩ ball x r) ≤ ENNReal.ofReal (C * r ^ (n - 1))) →
      (∀ (y : Rn n) (s : ℝ), 0 < s → ball y s ⊆ ball 0 2 →
        ∫⁻ z in S ∩ ball y s, (∫⁻ t in Ioo 0 s,
            jonesBetaSq ((hausdorffN n (n - 1)).restrict S) z t / ENNReal.ofReal t)
          ∂hausdorffN n (n - 1) < ENNReal.ofReal (δ ^ 2 * s ^ (n - 1))) →
      IsCountablyRectifiable n (n - 1) (S ∩ ball 0 1)

/-! ### Structure theory of sets of locally finite perimeter -/

/-- `E` has locally finite perimeter in the open set `U`: each point of `U` has a ball
`B_r(x) ⊆ U` on which `|∫_E div φ| ≤ C sup|φ|` for all `φ ∈ C^∞_c(B_r(x); ℝⁿ)`. -/
def HasLocallyFinitePerimeter {n : ℕ} (U E : Set (Rn n)) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧ ∃ C : ℝ, ∀ φ : Rn n → Rn n,
    IsSmoothTestField (ball x r) φ → |∫ y in E, divergence φ y| ≤ C * ⨆ y, ‖φ y‖

/-- A Gauss–Green pair `(μ, ν)` for `E` in `Ω`: the perimeter measure and outer unit normal. -/
structure IsGaussGreenPair {n : ℕ} (Ω E : Set (Rn n)) (μ : Measure (Rn n)) (ν : Rn n → Rn n) :
    Prop where
  /-- `μ` is concentrated on `Ω`. -/
  measure_compl : μ Ωᶜ = 0
  /-- `μ` is finite on compact subsets of `Ω`. -/
  lt_top_of_isCompact : ∀ K, IsCompact K → K ⊆ Ω → μ K < ∞
  /-- `ν` is measurable. -/
  measurable_normal : Measurable ν
  /-- `ν` is a unit vector `μ`-a.e. -/
  norm_normal : ∀ᵐ x ∂μ, ‖ν x‖ = 1
  /-- The Gauss–Green formula `∫_E div φ = ∫ ⟪φ, ν⟫ dμ` for `φ ∈ C^∞_c(Ω; ℝⁿ)`. -/
  integral_divergence : ∀ φ : Rn n → Rn n, IsSmoothTestField Ω φ →
    ∫ x in E, divergence φ x = ∫ x, ⟪φ x, ν x⟫ ∂μ

/-- The reduced boundary `∂*E ∩ Ω`: points `x ∈ Ω` with `μ(B_r(x)) > 0` for all `r > 0` at which
the averages `⨍_{B_r(x)} ν dμ` converge to a unit vector, `(μ, ν)` a Gauss–Green pair. -/
def reducedBoundary {n : ℕ} (Ω E : Set (Rn n)) : Set (Rn n) :=
  {x | x ∈ Ω ∧ ∃ μ ν, IsGaussGreenPair Ω E μ ν ∧ (∀ r, 0 < r → 0 < μ (ball x r)) ∧
    ∃ v : Rn n, ‖v‖ = 1 ∧
      Tendsto (fun r => (μ (ball x r)).toReal⁻¹ • ∫ y in ball x r, ν y ∂μ) (𝓝[>] 0) (𝓝 v)}

/-- `E` has Lebesgue density `d` at `x`: `|E ∩ B_r(x)| / |B_r(x)| → d` as `r → 0⁺`. -/
def HasDensity {n : ℕ} (E : Set (Rn n)) (x : Rn n) (d : ℝ) : Prop :=
  Tendsto (fun r => (volume (E ∩ ball x r)).toReal / (volume (ball x r)).toReal) (𝓝[>] 0) (𝓝 d)

/-- The essential (measure-theoretic) boundary: the points at which `E` has neither density `0`
nor density `1`. -/
def essentialBoundary {n : ℕ} (E : Set (Rn n)) : Set (Rn n) :=
  {x | ¬ HasDensity E x 0 ∧ ¬ HasDensity E x 1}

/-- **Gauss–Green measure from a divergence bound** ([EG, Theorem 5.1]). If `U` is open, `E` is
measurable and `|∫_E div φ| ≤ C sup|φ|` for all `φ ∈ C^∞_c(U; ℝⁿ)`, then `E` has a Gauss–Green
pair `(μ, ν)` in `U` with `μ(U) ≤ C`. -/
def GaussGreenPairOfDivergenceBoundClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {U E : Set (Rn n)}, IsOpen U → MeasurableSet E → ∀ C : ℝ,
    (∀ φ : Rn n → Rn n, IsSmoothTestField U φ → |∫ x in E, divergence φ x| ≤ C * ⨆ x, ‖φ x‖) →
    ∃ μ ν, IsGaussGreenPair U E μ ν ∧ μ U ≤ ENNReal.ofReal C

/-- **Structure theorem for sets of locally finite perimeter** ([EG, Theorem 5.1], `BV_loc`
form). A measurable set of locally finite perimeter in the open set `U` has a Gauss–Green pair
in `U`. -/
def GaussGreenPairOfLocallyFinitePerimeterClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {U E : Set (Rn n)}, IsOpen U → MeasurableSet E → HasLocallyFinitePerimeter U E →
    ∃ μ ν, IsGaussGreenPair U E μ ν

/-- **De Giorgi's blow-up theorem** ([EG, Theorem 5.13]). Let `(μ, ν)` be a Gauss–Green pair for
the measurable set `E` in the open set `Ω`, and let `x ∈ ∂*E ∩ Ω`: `μ(B_r(x)) > 0` for all
`r > 0` and `⨍_{B_r(x)} ν dμ → v` with `‖v‖ = 1`. Then `E` is asymptotic to the half-space
`{y : ⟪y − x, v⟫ < 0}` at `x`: their symmetric difference has density `0` at `x`. -/
def HalfSpaceBlowUpClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {Ω E : Set (Rn n)}, IsOpen Ω → MeasurableSet E →
    ∀ {μ : Measure (Rn n)} {ν : Rn n → Rn n}, IsGaussGreenPair Ω E μ ν →
    ∀ {x : Rn n}, x ∈ Ω → (∀ r, 0 < r → 0 < μ (ball x r)) → ∀ {v : Rn n}, ‖v‖ = 1 →
    Tendsto (fun r => (μ (ball x r)).toReal⁻¹ • ∫ y in ball x r, ν y ∂μ) (𝓝[>] 0) (𝓝 v) →
    HasDensity (symmDiff E {y | ⟪y - x, v⟫ < 0}) x 0

/-- **Rectifiability of the essential boundary** ([EG, Theorem 5.15 (i) and Lemma 5.5]).
If `E` is measurable with locally finite perimeter in the open set `Ω`, then
`Ω ∩ ∂_*E` is countably `ℋ^{n-1}`-rectifiable, `ℋ^{n-1}((Ω ∩ ∂_*E) \ ∂*E) = 0`, and
`∂*E ∩ Ω ⊆ ∂_*E`. -/
def RectifiableEssentialBoundaryClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {Ω E : Set (Rn n)}, IsOpen Ω → MeasurableSet E → HasLocallyFinitePerimeter Ω E →
    IsCountablyRectifiable n (n - 1) (Ω ∩ essentialBoundary E) ∧
      hausdorffN n (n - 1) ((Ω ∩ essentialBoundary E) \ reducedBoundary Ω E) = 0 ∧
      reducedBoundary Ω E ⊆ essentialBoundary E

/-- **Perimeter measure equals `ℋ^{n-1}` on the essential boundary** ([EG, Theorem 5.15 (iii)
with Lemma 5.5]). If `(μ, ν)` is a Gauss–Green pair for the measurable set `E` in
the open set `Ω`, then `μ = ℋ^{n-1}⌊(Ω ∩ ∂_*E)`. -/
def GaussGreenMeasureEqHausdorffClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {Ω E : Set (Rn n)} {μ : Measure (Rn n)} {ν : Rn n → Rn n}, IsOpen Ω →
    MeasurableSet E → IsGaussGreenPair Ω E μ ν →
    μ = (hausdorffN n (n - 1)).restrict (Ω ∩ essentialBoundary E)

/-- **Federer's criterion, null case** ([EG, Theorem 5.23] localized to a ball, with the relative
isoperimetric inequality [EG, Theorem 5.11 (ii)]). If `E` is measurable and
`ℋ^{n-1}(∂_*E ∩ B_r(c)) = 0`, then `E ∩ B_r(c)` is Lebesgue-null or `B_r(c) \ E` is. -/
def TrivialOfNullEssentialBoundaryClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {E : Set (Rn n)}, MeasurableSet E → ∀ {c : Rn n} {r : ℝ},
    hausdorffN n (n - 1) (essentialBoundary E ∩ ball c r) = 0 →
    volume (E ∩ ball c r) = 0 ∨ volume (ball c r \ E) = 0

end GMTChallenge

end
