import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false

def acceptedWrittenLT (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] : A → A → Prop :=
  fun H K : A => H < K

example (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] :
    acceptedWrittenLT V A =
      (fun H K : A => @LT.lt (Submodule Complex V)
        (Submodule.instPartialOrder.toLT) H.val K.val) := by
  rfl
