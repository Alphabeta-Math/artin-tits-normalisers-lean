import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option autoImplicit false
def SimplexClosedBallEndpoint : Prop :=
∀ (n : Nat) (I : Type) [Fintype I], Fintype.card I = n + 1 →
  let S := {a : I → Real // (∀ i : I, 0 ≤ a i) ∧ Finset.sum Finset.univ a = 1};
  ∃ e : Homeomorph {x : Fin n → Real // x ∈ Metric.closedBall 0 1} S,
    (∀ x, (∀ i : I, 0 < (e x).val i) ↔ x.val ∈ Metric.ball 0 1) ∧
    (∀ x, (∃ i : I, (e x).val i = 0) ↔ x.val ∈ Metric.sphere 0 1)
