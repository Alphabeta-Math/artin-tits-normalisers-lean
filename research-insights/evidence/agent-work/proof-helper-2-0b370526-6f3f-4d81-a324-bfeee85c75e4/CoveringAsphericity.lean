import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false

-- This test checks exactly conjuncts two and three of the accepted endpoint.
theorem coveringAsphericityConjuncts :
(∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E),
  IsCoveringMap p → PathConnectedSpace E →
  TauCeti.IsAspherical B (p e) → TauCeti.IsAspherical E e) ∧
(∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E),
  IsCoveringMap p → Function.Surjective p →
  TauCeti.IsAspherical E e → TauCeti.IsAspherical B (p e)) := by
  have hUp : (∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
      (p : E → B) (e : E),
    IsCoveringMap p → PathConnectedSpace E →
    TauCeti.IsAspherical B (p e) → TauCeti.IsAspherical E e) := by
    intro E B _ _ p e hp hE hB
    -- Alphabeta Math, Potential solution 01, steps 5 and 10:
    -- reuse the covering transfer at the supplied base point e.
    let : PathConnectedSpace E := hE
    exact hp.isAspherical_totalSpace (e := e) rfl hB
  have hDown : (∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
      (p : E → B) (e : E),
    IsCoveringMap p → Function.Surjective p →
    TauCeti.IsAspherical E e → TauCeti.IsAspherical B (p e)) := by
    intro E B _ _ p e hp hpSurj hE
    -- Potential solution 01, steps 5 and 10 motivate covering transfer.
    -- The downward clause is an additional accepted assertion.
    exact hp.isAspherical (e := e) hpSurj rfl hE
  exact ⟨hUp, hDown⟩

#check @IsCoveringMap.isAspherical_totalSpace
#check @IsCoveringMap.isAspherical
#print axioms coveringAsphericityConjuncts
#print axioms IsCoveringMap.isAspherical_totalSpace
#print axioms IsCoveringMap.isAspherical
