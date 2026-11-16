import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ResearchProofs.NormalizerQuotients

set_option maxHeartbeats 2000000

theorem AlgebraicNormalizerExactSequence : (∀ (I : Type) (M : CoxeterMatrix I) (J : Set I), Function.Injective (ArtinNormalisers.Artin.pureNormalizerInclusion M J) ∧ MonoidHom.range (ArtinNormalisers.Artin.pureNormalizerInclusion M J) = MonoidHom.ker (ArtinNormalisers.Artin.normalizerQuotientMap M J) ∧ Function.Surjective (ArtinNormalisers.Artin.normalizerQuotientMap M J)) :=
(by
  intro I M J
  /- Alphabeta Math, item-lem-normaliser-exact-artin-tits-normalisers,
     steps 1.1 and 3.1: inclusion injectivity and image = kernel are the
     first two conjuncts of the existing algebraic exact-sequence theorem.
     Steps 1.2 and 2.1 supply the normalizer lift needed for its third
     conjunct, terminal surjectivity. We reuse that proved theorem rather
     than reconstruct its lift here. Its hypotheses are precisely M and J;
     no finite-rank or spherical instance is required.

     Literature defect: https://arxiv.org/pdf/2509.21915v3, p. 6,
     Lemma 2.8 proof, omits the terminal surjectivity argument: the printed
     proof ends after the kernel calculation. Exact report:
     https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects
     entry pdf-normaliser-surjectivity-proof. Disposition: use the existing
     proved lemma_2_8, whose normalizerQuotientMap_surjective uses
     exists_normalizer_lift, implementing the minimal-representative and
     positive-lift correction. For arbitrary I and J, that lift proves
     generator transport in both directions, avoiding the finite-set
     permutation argument of portal step 1.2.
     Surjectivity of the ambient projection alone is not used to infer
     surjectivity on normalizers. -/
  exact ArtinNormalisers.Artin.lemma_2_8 M J)
