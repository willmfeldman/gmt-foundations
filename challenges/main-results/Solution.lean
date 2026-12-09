module

public import Vocabulary
public import GMTFoundations

/-!
# Solution: the seventeen headline theorems of GMTFoundations

The trusted vocabulary of `Vocabulary.lean` agrees with the library's. For the Rellich and
Reifenberg claims it is definitionally the library's, so the claims are the library theorems
`GMTFoundations.rellich_trace_weak_compactness`, `GMTFoundations.discrete_reifenberg` and
`GMTFoundations.rectifiable_reifenberg`.

For the perimeter claims, `hausdorffN`, `divergence`, `IsSmoothTestField`,
`IsCountablyRectifiable`, `HasDensity` and `essentialBoundary` are definitionally equal to their
`GMTFoundations` counterparts; `IsGaussGreenPair` has the same fields (`isGaussGreenPair_iff`),
hence the two `reducedBoundary` sets agree; and `GMTChallenge.HasLocallyFinitePerimeter` is the
hypothesis of `GMTFoundations.hasLocallyFinitePerimeter_of_local`, whose conclusion is the
library's `HasLocallyFinitePerimeter` (existence of a Gauss–Green pair).
-/

@[expose] public section

theorem challenge_rellich_trace (n : ℕ) [NeZero n] : GMTChallenge.RellichTraceClaim n :=
  GMTFoundations.rellich_trace_weak_compactness

theorem challenge_discrete_reifenberg (n : ℕ) : GMTChallenge.DiscreteReifenbergClaim n :=
  fun hn => GMTFoundations.discrete_reifenberg hn

theorem challenge_rectifiable_reifenberg (n : ℕ) : GMTChallenge.RectifiableReifenbergClaim n :=
  fun hn C => GMTFoundations.rectifiable_reifenberg hn C

open MeasureTheory

namespace GMTChallenge.Bridge

variable {n : ℕ}

theorem isGaussGreenPair_iff {Ω E : Set (Rn n)} {μ : Measure (Rn n)} {ν : Rn n → Rn n} :
    IsGaussGreenPair Ω E μ ν ↔ GMTFoundations.IsGaussGreenPair Ω E μ ν :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem reducedBoundary_eq (Ω E : Set (Rn n)) :
    reducedBoundary Ω E = GMTFoundations.reducedBoundary Ω E := by
  ext x
  simp only [reducedBoundary, GMTFoundations.reducedBoundary, Set.mem_ofPred_eq,
    isGaussGreenPair_iff]

theorem exists_isGaussGreenPair_iff {Ω E : Set (Rn n)} :
    (∃ μ ν, IsGaussGreenPair Ω E μ ν) ↔ GMTFoundations.HasLocallyFinitePerimeter Ω E := by
  simp only [isGaussGreenPair_iff, GMTFoundations.HasLocallyFinitePerimeter]

end GMTChallenge.Bridge

open GMTChallenge GMTChallenge.Bridge

theorem challenge_gauss_green_pair_of_divergence_bound (n : ℕ) :
    GaussGreenPairOfDivergenceBoundClaim n := by
  intro hn U E hU hE C h
  obtain ⟨μ, ν, hp, hμ⟩ :=
    GMTFoundations.exists_isGaussGreenPair_of_integral_divergence_le hn hU hE C h
  exact ⟨μ, ν, isGaussGreenPair_iff.2 hp, hμ⟩

theorem challenge_gauss_green_pair_of_locally_finite_perimeter (n : ℕ) :
    GaussGreenPairOfLocallyFinitePerimeterClaim n := by
  intro hn U E hU hE h
  exact exists_isGaussGreenPair_iff.2 (GMTFoundations.hasLocallyFinitePerimeter_of_local hn hU hE h)

theorem challenge_half_space_blow_up (n : ℕ) : HalfSpaceBlowUpClaim n := by
  intro hn Ω E hΩ hE μ ν h x hx hpos v hv hlim
  exact GMTFoundations.hasDensity_symmDiff_halfSpace hn hΩ hE (isGaussGreenPair_iff.1 h) hx hpos
    hv hlim

theorem challenge_rectifiable_essential_boundary (n : ℕ) :
    RectifiableEssentialBoundaryClaim n := by
  intro hn Ω E hΩ hE h
  rw [reducedBoundary_eq]
  exact GMTFoundations.HasLocallyFinitePerimeter.rectifiable_essentialBoundary hn hΩ hE
    (GMTFoundations.hasLocallyFinitePerimeter_of_local hn hΩ hE h)

theorem challenge_perimeter_measure_eq_hausdorff (n : ℕ) :
    GaussGreenMeasureEqHausdorffClaim n := by
  intro hn Ω E μ ν hΩ hE h
  exact GMTFoundations.IsGaussGreenPair.eq_hausdorffN_restrict hn hΩ hE (isGaussGreenPair_iff.1 h)

theorem challenge_trivial_of_null_essential_boundary (n : ℕ) :
    TrivialOfNullEssentialBoundaryClaim n := by
  intro hn E hE c r h
  exact GMTFoundations.ae_trivial_of_hausdorffN_essentialBoundary_inter_ball hn hE h

/-! The SBV/GSBV vocabulary of `Vocabulary/FreeDiscontinuity.lean` is definitionally the library's
(`GMTFoundations/Defs/FreeDiscontinuity.lean`): the five claims below are the library theorems,
except that the gluing claim takes locally finite perimeter in the distributional form of
`Vocabulary/Main.lean`, converted by `GMTFoundations.hasLocallyFinitePerimeter_of_local`. -/

theorem challenge_sbv_compactness (n : ℕ) (p : ℝ) : SBVCompactnessClaim n p :=
  fun hn hp => GMTFoundations.sbvCompactness hn hp

theorem challenge_sbv_diffuse_coarea (n : ℕ) : SBVDiffuseCoareaClaim n :=
  fun hn => GMTFoundations.sbvDiffuseCoarea hn

theorem challenge_sbv_gluing (n : ℕ) : SBVGluingClaim n := by
  intro hn U hU m v E M hv hM hE hdisj hcover hper
  exact GMTFoundations.sbvGluing hn hU v E M hv hM hE hdisj hcover
    fun i => GMTFoundations.hasLocallyFinitePerimeter_of_local hn hU (hE i) (hper i)

theorem challenge_sbv_lipschitz_comp (n : ℕ) : SBVLipschitzCompClaim n :=
  fun hn => GMTFoundations.sbvLipschitzComp hn

theorem challenge_gsbv_sobolev_shift (n : ℕ) (p : ℝ) : GSBVSobolevShiftClaim n p :=
  fun hn hp => GMTFoundations.gsbvSobolevShift hn hp

/-! The `C²`-domain vocabulary of `Vocabulary/Domain.lean` agrees with the library's
(`GMTFoundations/Defs/Domain.lean`): `unitNormal` is definitionally the library's, and
`IsC2DefiningFunction` has the same fields (`isC2DefiningFunction_iff`). The two claims are the
library theorems `GMTFoundations.c2DomainGaussGreen` and `GMTFoundations.c2DomainDivergence`. -/

namespace GMTChallenge.Bridge

variable {n : ℕ}

theorem isC2DefiningFunction_iff {Ω : Set (Rn n)} {ρ : Rn n → ℝ} :
    IsC2DefiningFunction Ω ρ ↔ GMTFoundations.IsC2DefiningFunction Ω ρ :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

end GMTChallenge.Bridge

theorem challenge_c2_domain_gauss_green (n : ℕ) : C2DomainGaussGreenClaim n := by
  intro hn Ω ρ hρ hb
  obtain ⟨hfin, hp⟩ := GMTFoundations.c2DomainGaussGreen hn (isC2DefiningFunction_iff.1 hρ) hb
  exact ⟨hfin, isGaussGreenPair_iff.2 hp⟩

theorem challenge_c2_domain_divergence (n : ℕ) : C2DomainDivergenceClaim n := by
  intro hn Ω ρ hρ hb F hFc hF hdiv
  exact GMTFoundations.c2DomainDivergence hn (isC2DefiningFunction_iff.1 hρ) hb F hFc hF hdiv

/-! The John-domain vocabulary of `Vocabulary/John.lean` (`IsJohnDomain`, `closedCube`) is
definitionally the library's (`GMTFoundations/Defs/John.lean`), so the claim is the library
theorem `GMTFoundations.hurriSyrjanen`. -/

theorem challenge_hurri_syrjanen (n : ℕ) : HurriSyrjanenClaim n :=
  GMTFoundations.hurriSyrjanen
