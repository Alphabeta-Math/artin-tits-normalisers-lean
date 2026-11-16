import Integration

theorem acceptedEndpoint : (S : Type) → [Finite S] → (M : CoxeterMatrix S) →
let V := Finsupp S Real;
let B := CoxeterMatrix.geometricForm M;
let R : Submodule Real V := LinearMap.ker B;
(Nonempty S ∧ ∀ s t : S,
  Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t) →
(∀ s t : S, s ≠ t → B (Finsupp.single s 1) (Finsupp.single t 1) ≤ 0) →
(∀ v : V, 0 ≤ B v v) →
R ≠ ⊥ →
(∀ x : V, x ∈ R → x ≠ 0 → ∀ s : S, x s ≠ 0) ∧
(∃ δ : V,
  (∀ s : S, 0 < δ s) ∧
  δ ∈ R ∧
  R = Submodule.span Real ({δ} : Set V) ∧
  Module.finrank Real R = 1 ∧
  (∀ x : V,
    (x ∈ R ∧ ∀ s : S, 0 < x s) ↔
    ∃ a : Real, 0 < a ∧ x = a • δ)) ∧
(∀ T : Set S, T ⊂ (Set.univ : Set S) →
  (∀ v : V, v ≠ 0 → (∀ s : S, s ∉ T → v s = 0) → 0 < B v v) ∧
  Finite (ArtinNormalisers.Artin.coxeterParabolic M T)) := integratedProof

#print axioms acceptedEndpoint

theorem acceptedPrerequisite : (S : Type) → [Finite S] → (M : CoxeterMatrix S) → (T : Set S) →
let V := Finsupp S Real;
let B := CoxeterMatrix.geometricForm M;
(∀ v : V, v ≠ 0 → (∀ s : S, s ∉ T → v s = 0) → 0 < B v v) →
Finite (ArtinNormalisers.Artin.coxeterParabolic M T) := @PositiveDefiniteCoxeterParabolicFinite

#print axioms acceptedPrerequisite
