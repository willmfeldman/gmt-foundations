module

-- challenge-prep: split vocabulary (one concatenated vocabulary file would reuse auxiliary proofs
-- across the Rellich and the other claims and change their values from release 0.4.0)
public import Vocabulary.Main
public import Vocabulary.Rellich
public import Vocabulary.FreeDiscontinuity
public import Vocabulary.Domain
public import Vocabulary.John

@[expose] public section

/-! # Challenge: the seventeen headline theorems of GMTFoundations

Vocabulary: `Vocabulary.lean`. -/

theorem challenge_rellich_trace (n : ℕ) [NeZero n] : GMTChallenge.RellichTraceClaim n := by
  sorry

theorem challenge_discrete_reifenberg (n : ℕ) : GMTChallenge.DiscreteReifenbergClaim n := by
  sorry

theorem challenge_rectifiable_reifenberg (n : ℕ) : GMTChallenge.RectifiableReifenbergClaim n := by
  sorry

open GMTChallenge

theorem challenge_gauss_green_pair_of_divergence_bound (n : ℕ) :
    GaussGreenPairOfDivergenceBoundClaim n := by
  sorry

theorem challenge_gauss_green_pair_of_locally_finite_perimeter (n : ℕ) :
    GaussGreenPairOfLocallyFinitePerimeterClaim n := by
  sorry

theorem challenge_half_space_blow_up (n : ℕ) : HalfSpaceBlowUpClaim n := by
  sorry

theorem challenge_rectifiable_essential_boundary (n : ℕ) :
    RectifiableEssentialBoundaryClaim n := by
  sorry

theorem challenge_perimeter_measure_eq_hausdorff (n : ℕ) :
    GaussGreenMeasureEqHausdorffClaim n := by
  sorry

theorem challenge_trivial_of_null_essential_boundary (n : ℕ) :
    TrivialOfNullEssentialBoundaryClaim n := by
  sorry

theorem challenge_sbv_compactness (n : ℕ) (p : ℝ) : SBVCompactnessClaim n p := by
  sorry

theorem challenge_sbv_diffuse_coarea (n : ℕ) : SBVDiffuseCoareaClaim n := by
  sorry

theorem challenge_sbv_gluing (n : ℕ) : SBVGluingClaim n := by
  sorry

theorem challenge_sbv_lipschitz_comp (n : ℕ) : SBVLipschitzCompClaim n := by
  sorry

theorem challenge_gsbv_sobolev_shift (n : ℕ) (p : ℝ) : GSBVSobolevShiftClaim n p := by
  sorry

theorem challenge_c2_domain_gauss_green (n : ℕ) : C2DomainGaussGreenClaim n := by
  sorry

theorem challenge_c2_domain_divergence (n : ℕ) : C2DomainDivergenceClaim n := by
  sorry

theorem challenge_hurri_syrjanen (n : ℕ) : HurriSyrjanenClaim n := by
  sorry
