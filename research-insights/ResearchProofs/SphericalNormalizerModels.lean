import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ResearchProofs.NormalizerQuotients
import ResearchProofs.RelativeProductConeComplement
import ResearchProofs.AlgebraicNormalizerExactSequence

set_option maxHeartbeats 2000000

theorem SphericalNormalizerModels : (∀ (I : Type) (M : CoxeterMatrix I) [Finite (CoxeterMatrix.Group M)]
  (J : Set I) (x : ArtinNormalisers.Theorem18.Complement M J),
  ArtinNormalisers.Deligne5.positiveNormalizerDiagram M J x ∧
  TauCeti.IsEilenbergMacLaneSpaceOne
    (ArtinNormalisers.Artin.pureNormalizerImage M J)
    (ArtinNormalisers.Theorem18.Complement M J) x ∧
  TauCeti.IsEilenbergMacLaneSpaceOne
    (ArtinNormalisers.Artin.normalizerQuotient M J)
    (ArtinNormalisers.Theorem18.OrbitSpace M J)
    (ArtinNormalisers.Theorem18.orbitProjection M J x)) :=
(by
  intro I M _ J x
  -- Alphabeta, item-thm-main-kpi-summary-artin-tits-normalisers, steps 1.1
  -- and 2.1: reuse the compiled spherical Theorem 1.8 at the given basepoint.
  -- Its hypotheses are exactly M, [Finite M.Group], J and x here.
  have h := ArtinNormalisers.Deligne5.theorem_1_8 M J x
  -- Step 1.1 uses first-path-first multiplication. Select the positive
  -- diagram from the existing bundle, whose opposite fundamental groups
  -- already implement this convention; no new comparison is required.
  have hdiagram : ArtinNormalisers.Deligne5.positiveNormalizerDiagram M J x :=
    h.1.2.1
  -- Step 2.1: the two literal K(G,1) conclusions are the remaining conjuncts.
  -- Departure: both numbered steps come from the one proved bundle instead
  -- of separate applications of its underlying comparison/asphericity lemmas.
  exact ⟨hdiagram, h.2⟩)
