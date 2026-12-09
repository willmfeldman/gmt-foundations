module

public import Vocabulary.Main
public import Vocabulary.Rellich
public import Vocabulary.FreeDiscontinuity
public import Vocabulary.Domain
public import Vocabulary.John

/-!
# Trusted statements: the seventeen headline theorems of GMTFoundations

The modules `Vocabulary.*` import Mathlib only. With this re-export file they are the complete
trusted surface of the `main-results` challenge: `Challenge.lean` and `Solution.lean` both state
the seventeen claims below.

Sources: L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
edition, CRC Press, 2015, cited `[EG]` (theorem numbers of the revised edition); A. Naber and
D. Valtorta, *Rectifiable-Reifenberg and the regularity of stationary and minimizing harmonic
maps*, Ann. of Math. (2) 185 (2017), 131–227 (arXiv:1504.02043), cited `[NV]`; and
M. Miśkiewicz, *Discrete Reifenberg-type theorem*, Ann. Acad. Sci. Fenn. Math. 43 (2018)
(arXiv:1612.02461); L. Ambrosio, N. Fusco and D. Pallara, *Functions of Bounded Variation and
Free Discontinuity Problems*, Oxford University Press, 2000, cited `[AFP]`; H. Federer,
*Geometric Measure Theory*, Springer, 1969; and G. Dal Maso, G. A. Francfort and R. Toader,
Quasistatic crack growth in nonlinear elasticity, Arch. Ration. Mech. Anal. 176 (2005), 165–225,
cited `[DMFT]`; and R. Hurri-Syrjänen, An improved Poincaré inequality, Proc. Amer. Math.
Soc. 120 (1994), 213–222, cited `[HS]`.

## Claims

* `RellichTraceClaim n`: a sequence of functions that are Lipschitz on the closed unit ball
  `B̄₁ ⊆ ℝⁿ` and bounded in `H¹(B₁)` has a subsequence that converges strongly in `L²(B₁)`, whose
  boundary values converge strongly in `L²(∂B₁)`, and whose gradients converge weakly in
  `L²(B₁; ℝⁿ)` to the weak gradient of the `L²` limit. This combines Rellich–Kondrachov
  compactness [EG, Theorem 4.11] with compactness of the boundary trace (for traces see [EG,
  Theorem 4.6]), for Lipschitz functions on the unit ball.
* `DiscreteReifenbergClaim` and `RectifiableReifenbergClaim`: the codimension-one case
  `k = n − 1` of [NV, Theorems 3.4 and 3.3 (2)], with the lower mass threshold `ε_n` of
  [NV, Definition 3.1] set to `0`, which [NV, Remark 3.2] allows; so the hypotheses are imposed
  on every ball `B_s(y) ⊆ B₂`. `DiscreteReifenbergClaim` is [NV, Theorem 3.4] for finite
  collections of balls (also [Miśkiewicz, Theorem 1.1] with `q = 2`). `RectifiableReifenbergClaim`
  is the rectifiability conclusion (2) of [NV, Theorem 3.3] under the additional hypotheses that
  `S` is Borel with `ℋ^{n-1}(S) < ∞` and satisfies the upper density bound
  `ℋ^{n-1}(S ∩ B_r(x)) ≤ C r^{n-1}`; the constant `δ` may depend on `C`.
* Six claims on the structure theory of sets of locally finite perimeter ([EG, Chapter 5]); every
  one assumes `n ≥ 2`.
* Five claims on SBV and GSBV functions (`Vocabulary/FreeDiscontinuity.lean`), all for `n ≥ 2`:
  `SBVCompactnessClaim` (Ambrosio's compactness and closure theorem with an `L^∞` bound,
  [AFP, Ch. 4]), `SBVDiffuseCoareaClaim` (coarea inequality for the diffuse part,
  [AFP, Ch. 3]), `SBVGluingClaim` (gluing along a finite Caccioppoli partition,
  [AFP, Ch. 3]), `SBVLipschitzCompClaim` (Lipschitz chain rule, [AFP, Ch. 3 and
  3.99]) and `GSBVSobolevShiftClaim` (subtracting a `W^{1,p}` function preserves `GSBV^p`,
  [DMFT]).
* Two claims on bounded `C²` domains `Ω = {ρ < 0}` (`Vocabulary/Domain.lean`), for `n ≥ 2`:
  `C2DomainGaussGreenClaim` (`ℋ^{n-1}(∂Ω) < ∞`, and `(ℋ^{n-1}⌊∂Ω, ∇ρ/|∇ρ|)` is a Gauss–Green
  pair of `Ω` in `ℝⁿ`) and `C2DomainDivergenceClaim` (`∫_Ω div F = ∫_{∂Ω} ⟪F, ∇ρ/|∇ρ|⟫ dℋ^{n-1}`
  for fields `F` continuous on `Ω̄` and `C¹` in `Ω` with `div F ∈ L¹(Ω)`), [EG, Theorem 5.16]
  for a `C²` boundary.
* `HurriSyrjanenClaim n` (`Vocabulary/John.lean`), for `n ≥ 2`: Hurri-Syrjänen's improved
  Poincaré inequality [HS] with `p = 2` and weight `d^{1/2}`, `d = dist(·, ℝⁿ \ Ω)`, on open John
  domains, with the mean taken over a central cube `Q₀` comparable to its distance to `∂Ω`.

## Vocabulary

All notions are defined below from Mathlib's measure theory and calculus. The ambient space is
`ℝⁿ = EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`.

* `hausdorffN n d = (ω_d / 2^d) μH[d]`: the `d`-dimensional Hausdorff measure with the
  normalization of [EG, §2.1], where `ω_d = unitBallVolume d` is the volume of the unit ball of
  `ℝ^d` and `μH[d]` is Mathlib's (unnormalized) Hausdorff measure.
* `divergence ξ x = tr Dξ(x)`, and `IsSmoothTestField Ω ξ`: `ξ ∈ C^∞_c(Ω; ℝⁿ)`.
* `IsCountablyRectifiable n k S`: up to an `ℋ^k`-null set, `S` is covered by countably many
  Lipschitz images of `ℝ^k`.
* `gradient` is Mathlib's gradient (defined through `fderiv`, and `0` where `f` is not
  differentiable). A function Lipschitz on `B̄₁` is differentiable a.e. in `B₁` (Rademacher), so
  it is the a.e. gradient. In `RellichTraceClaim` the weak gradient is expressed by integration
  by parts against smooth compactly supported vector fields.
* `sphereMeasure n` is Mathlib's surface measure on the unit sphere, `volume.toSphere`
  (normalized so that its total mass is `n |B₁|`).
* `jonesBetaSq μ x r = inf_L r^{-(n+1)} ∫_{B_r(x)} dist(y, L)² dμ(y)`, the infimum over affine
  hyperplanes `L = {y : ⟪y − p, ν⟫ = 0}` with `‖ν‖ = 1` (so `dist(y, L) = |⟪y − p, ν⟫|`). This is
  [NV, Definition 3.1] `D^{n-1}_μ(x, r)` with `ε_n = 0`.
* `HasLocallyFinitePerimeter U E`: near each point of the open set `U`, the distributional
  perimeter of `E` is bounded: `|∫_E div φ| ≤ C sup|φ|` for `φ ∈ C^∞_c(B_r(x); ℝⁿ)`. This is
  implied by the definition of [EG, Definition 5.2] (`χ_E ∈ BV_loc(U)`).
* `IsGaussGreenPair U E μ ν`: `μ` is a Radon measure on `U` and `ν` a `μ`-measurable unit vector
  field with `∫_E div φ = ∫ ⟪φ, ν⟫ dμ` for all `φ ∈ C^∞_c(U; ℝⁿ)`. For `E` of locally finite
  perimeter these are `μ = ‖∂E‖` and `ν = ν_E` of [EG, Theorem 5.1] (applied to `χ_E`, with
  `ν_E = −σ`), and the pair is unique.
* `reducedBoundary U E`: the reduced boundary `∂*E ∩ U` of [EG, Definition 5.4], with open
  instead of closed balls.
* `HasDensity E x d` and `essentialBoundary E`: the Lebesgue density of `E` at `x` is `d`, and the
  measure-theoretic boundary `∂_*E` of [EG, Definition 5.7] (points where neither `E` nor its
  complement has density `0`).
* `apLimsup u x`, `apLiminf u x`: the approximate upper and lower limits `u^∨(x)`, `u^∧(x)` in
  `[-∞, ∞]` (Federer 2.9.12), and `jumpSet u = S_u = {u^∧ < u^∨}`, the approximate
  discontinuity set.
* `HasApproxGrad u x g`, `apGrad u x`: approximate differentiability in density form, and the
  approximate gradient `∇u(x)` (`0` where `u` is not approximately differentiable).
* `totalVariation V v = |Dv|(V)`, by duality with `C¹_c(V; ℝⁿ)` fields bounded by `1`;
  `outerVariation U v B`: `|Dv|(B)` for arbitrary `B ⊆ U`, by outer regularity.
* `MemBV`, `IsSBV`, `IsSBVLoc`: `BV(U)`; `SBV(U)`, as `BV(U)` with `|Dv|⌊(U \ S_v)` absolutely
  continuous with respect to Lebesgue measure (no Cantor part, [AFP, Ch. 4]); and
  `SBV_loc(U)`, as `SBV(V)` for every open `V` with compact closure in `U`.
* `truncate k u = max (-k) (min u k)`; `IsGSBV U u`: `u` is a.e.-measurable and every truncation
  `T_k u`, `k ∈ ℕ`, is in `SBV_loc(U)`; `IsGSBVp U p u`: moreover `∫_U |∇u|ᵖ < ∞` and
  `ℋ^{n-1}(S_u ∩ U) < ∞`.
* `HasWeakGradient U u G`, `MemW1p U p u G`: `G` is the weak gradient of `u` in `U` (tested with
  `C^∞_c(U)` functions), and `u ∈ W^{1,p}(U)` with weak gradient `G`.
* `TendstoWeakLp p U g g₀`: weak convergence in `Lᵖ(U; ℝⁿ)`, with uniformly bounded norms.
* `IsC2DefiningFunction Ω ρ`: `ρ ∈ C²(ℝⁿ)`, `Ω = {ρ < 0}` and `∇ρ ≠ 0` on `{ρ = 0}`; and
  `unitNormal ρ = ∇ρ/|∇ρ|` (`0` where `∇ρ = 0`), the outer unit normal on `∂Ω`.
* `IsJohnDomain Ω L₀ x₀`: `Ω` is an `L₀`-John domain with base point `x₀` (distance-carrot form);
  `closedCube x s`: the closed cube of side `s` centred at `x`.
-/

@[expose] public section
