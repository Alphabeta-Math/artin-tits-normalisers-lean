import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import FiniteDual

noncomputable section
open TensorProduct

namespace ScalarExtension

/-- Output contract for the finite-model helper, expressed by evaluation on finite
    rational homology. Construction of this structure from a CW witness is a
    separate, currently missing topological proof. -/
structure FinitePairingModel (S : SSet.{0}) where
  V : ℕ → ModuleCat.{0} ℚ
  finite : ∀ n, FiniteDimensional ℚ (V n)
  rational : ∀ n, cohomology ℚ S n ≃ₗ[ℚ] Module.Dual ℚ (V n)
  complex : ∀ n, cohomology ℂ S n ≃ₗ[ℂ] (V n →ₗ[ℚ] ℂ)
  coefficient : ∀ (n : ℕ) (a : cycles ℚ S n) (v : V n),
    complex n (classOf ℂ S n (castCycle S n a)) v =
      ((rational n (classOf ℚ S n a)) v : ℂ)

theorem extension_bijective_of_finitePairingModel (S : SSet.{0})
    (m : FinitePairingModel S) (n : ℕ) :
    Function.Bijective (extensionMap S n) := by
  letI := m.finite n
  exact extension_bijective_of_pairings (m.V n) S n
    (m.rational n) (m.complex n) (m.coefficient n)

abbrev HasFiniteCWHomotopyModel (X : TopCat.{0}) : Prop :=
  ∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
    letI := cw
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv K X)

/-- Concrete theorem type to send to the finite-CW helper. This is a type,
    not a declaration asserting that a supplier has been proved. -/
abbrev FiniteCWPairingSupplier : Prop :=
  ∀ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
    letI := cw
    Topology.CWComplex.Finite (Set.univ : Set K) →
      ∀ X : TopCat.{0}, ContinuousMap.HomotopyEquiv K X →
        Nonempty (FinitePairingModel (TopCat.toSSet.obj X))

theorem finiteCW_scalarExtension_of_supplier (supplier : FiniteCWPairingSupplier)
    (X : TopCat.{0}) (hX : HasFiniteCWHomotopyModel X) :
    ∃ extension : ∀ n : ℕ,
        ℂ ⊗[ℚ] cohomology ℚ (TopCat.toSSet.obj X) n ≃ₗ[ℂ]
          cohomology ℂ (TopCat.toSSet.obj X) n,
      ∀ (n : ℕ) (a : cycles ℚ (TopCat.toSSet.obj X) n),
        ∃ b : cycles ℂ (TopCat.toSSet.obj X) n,
          b.val = (fun s => (a.val s : ℂ)) ∧
          ∀ z : ℂ,
            extension n (z ⊗ₜ[ℚ] classOf ℚ (TopCat.toSSet.obj X) n a) =
              z • classOf ℂ (TopCat.toSSet.obj X) n b := by
  obtain ⟨K, cw, hfin, ⟨e⟩⟩ := hX
  obtain ⟨m⟩ := supplier K cw hfin X e
  exact representative_identity _ (extension_bijective_of_finitePairingModel _ m)

#print axioms finiteCW_scalarExtension_of_supplier
#print axioms extension_bijective_of_finitePairingModel
#print axioms representative_identity

end ScalarExtension
