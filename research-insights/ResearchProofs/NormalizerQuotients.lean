import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence


set_option maxHeartbeats 2000000

noncomputable def NormalizerQuotients : ((I : Type) → (M : CoxeterMatrix I) → (J : Set I) → Prod Type (Prod Type (Subgroup (ArtinNormalisers.Artin.normalizerQuotient M J)))) :=
(fun (I : Type) (M : CoxeterMatrix I) (J : Set I) => (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J, ArtinNormalisers.Artin.normalizerQuotient M J, ArtinNormalisers.Artin.pureNormalizerImage M J))
