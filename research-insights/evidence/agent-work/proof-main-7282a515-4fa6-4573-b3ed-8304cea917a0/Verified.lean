import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option autoImplicit false

-- Accepted endpoint, preserved verbatim; this is only a named proposition.
def AcceptedEndpoint : Prop :=
∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  (∀ i j : S,
    Relation.ReflTransGen (fun a b : S => a ≠ b ∧ M a b ≠ 2) i j) →
  (∀ v : ArtinNormalisers.Theorem18.Vector S,
    0 ≤ CoxeterMatrix.geometricForm M v v) →
  Module.finrank Real (LinearMap.ker (CoxeterMatrix.geometricForm M)) = 1 →
  let J : Set S := ∅;
  let U : Set (ArtinNormalisers.Theorem18.Dual S) :=
    {f | ∃ (w : CoxeterMatrix.Group M)
        (g : ArtinNormalisers.Theorem18.Dual S),
      ArtinNormalisers.Landmark1.IsDominant g ∧
      ArtinNormalisers.Theorem18.dualAction M w g = f};
  let I : Set (ArtinNormalisers.Theorem18.Dual S) := interior U;
  let X := {p : ArtinNormalisers.Theorem18.Complement M J //
    p.val.1.val ∈ I ∧ p.val.2.val ∈ I};
  let R : Setoid X := Setoid.comap
    (fun p : X => p.val)
    (MulAction.orbitRel
      (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J)
      (ArtinNormalisers.Theorem18.Complement M J));
  let Y := Quotient R;
  (∃ y : Y,
    TauCeti.IsAspherical Y y ∧
    Nonempty (MulEquiv (MulOpposite (FundamentalGroup Y y))
      (ArtinNormalisers.Artin.Group M))) ∧
  (∃ (K : TopCat.{0}) (_ : Topology.CWComplex (Set.univ : Set K)),
    Nonempty (ContinuousMap.HomotopyEquiv Y K))

namespace ClassicalAffineLocal
open ArtinNormalisers.Theorem18

/- Alphabeta, Research question 01, numbered step 2 uses a positive radical
vector. Before applying AffinePositiveRadical one must obtain its Nonempty S
hypothesis from the supplied one-dimensional kernel. This is a local adapter,
not a new prerequisite or an assumption of finite W. -/
theorem nonempty_of_corank_one {S : Type} (M : CoxeterMatrix S)
    (h : Module.finrank Real (LinearMap.ker (CoxeterMatrix.geometricForm M)) = 1) :
    Nonempty S := by
  classical
  by_contra hn
  have : IsEmpty S := not_nonempty_iff.mp hn
  have hz : Module.finrank Real (LinearMap.ker (CoxeterMatrix.geometricForm M)) = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

/- Potential solution 01, numbered step 5 calls the classical complement
comparison. Its root-coordinate complement and the accepted endpoint's
nested Complement subtype are identified explicitly here. This uses no
affine or finite-group theorem: retainedRoots_empty proves that no root has
been discarded when J is empty. Both specified interior conditions survive
in this homeomorphism. -/
noncomputable def emptyComplementHomeomorph {S : Type} (M : CoxeterMatrix S)
    (I : Set (Dual S)) :
    {p : Complement M (∅ : Set S) // p.val.1.val ∈ I ∧ p.val.2.val ∈ I} ≃ₜ
    {p : Dual S × Dual S // p.1 ∈ I ∧ p.2 ∈ I ∧
      ∀ r ∈ roots M, ¬ (p.1 r = 0 ∧ p.2 r = 0)} where
  toFun p := ⟨(p.val.val.1.val, p.val.val.2.val), p.property.1, p.property.2,
    by simpa only [complementSet, retainedRoots_empty, Set.mem_ofPred_eq]
      using p.val.property⟩
  invFun p := ⟨⟨(⟨p.val.1, by simp⟩, ⟨p.val.2, by simp⟩),
    by simpa only [complementSet, retainedRoots_empty, Set.mem_ofPred_eq]
      using p.property.2.2⟩, p.property.1, p.property.2.1⟩
  left_inv p := by rfl
  right_inv p := by rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/- Literature scope, not a new axiom: Potential solution 01, step 5 requires
the published Paolini--Salvetti Theorems 8.14--8.15 on the ordinary affine
orbit space. None of the compiled local lemmas above asserts that theorem.
The imported theorem_1_8 needs [Finite M.Group], which is unavailable here.
The new prerequisite request isolates the genuinely missing affine topology;
ClassicalArtinCoverComparison and AffineSliceRealization remain existing
planned dependencies and must be proved before use.

Defect disposition: the report
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects
entry pdf-unrestricted-finite-cw concerns Remark 3.27 (PDF p.13), whose
text says "has a finite CW-model". Evidence there is the infinite-dihedral
empty-J complement Q × (Complex \ Int), with infinitely many independent
meridian classes in H_1; finite CW complexes have finitely generated H_1.
Thus local finiteness does not imply finite CW type. Its prescribed correction is
"Keep the Salvetti homotopy model in general; assert its finiteness for a
finite relative arrangement, in particular in spherical type." Our parent
endpoint asks only for a CW homotopy model. No finiteness conclusion or
nonempty-J normaliser assertion is being inferred. -/

end ClassicalAffineLocal

#print axioms ClassicalAffineLocal.nonempty_of_corank_one
#print axioms ClassicalAffineLocal.emptyComplementHomeomorph

