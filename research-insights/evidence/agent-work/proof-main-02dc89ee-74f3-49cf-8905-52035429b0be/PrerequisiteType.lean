import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
#check (∀ (S : Type) [Finite S] (M : CoxeterMatrix S) (T : Set S),
  (∀ v : S →₀ ℝ, v ≠ 0 → (∀ s, s ∉ T → v s = 0) →
    0 < M.geometricForm v v) →
  Finite (ArtinNormalisers.Artin.coxeterParabolic M T))
