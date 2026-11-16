import Support
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem whitehead_parameterized
  (SecondCountableWhiteheadSmoothTriangulation : (∀ (n : Nat) (M : Type) [TopologicalSpace M]
  [ChartedSpace (Fin n → Real) M]
  [IsManifold (modelWithCornersSelf Real (Fin n → Real))
    ((⊤ : ENat) : WithTop ENat) M]
  [T2Space M] [ParacompactSpace M] [SecondCountableTopology M],
∃ V : Type,
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∃ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) ∧
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    let T := fun σ : Finset V => LinearMap.ker
      (Finset.sum Finset.univ (fun v : σ =>
        (LinearMap.proj v : (σ → Real) →ₗ[Real] Real)));
    let bary := fun (σ : Finset V) (x : T σ) (v : σ) =>
      (1 / (σ.card : Real)) + x.val v;
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) ∧
      ∃ e : Homeomorph K M,
        (∀ (σ : Finset V), σ ∈ A.faces →
          ∀ x : T σ, (∀ v : σ, 0 ≤ bary σ x v) →
          ∃ (F : T σ → M) (U : Set (T σ)),
            IsOpen U ∧ x ∈ U ∧
            ContMDiffOn (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real))
              ((⊤ : ENat) : WithTop ENat) F U ∧
            Function.Injective (mfderiv
              (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
            ∀ y : T σ, y ∈ U → ∀ k : K,
              k.val = extend σ (bary σ y) → e k = F y))) : (∀ (n : Nat) (M : Type) [TopologicalSpace M]
  [ChartedSpace (Fin n → Real) M]
  [IsManifold (modelWithCornersSelf Real (Fin n → Real))
    ((⊤ : ENat) : WithTop ENat) M]
  [T2Space M] [ParacompactSpace M],
∃ V : Type,
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∃ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) ∧
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    let T := fun σ : Finset V => LinearMap.ker
      (Finset.sum Finset.univ (fun v : σ =>
        (LinearMap.proj v : (σ → Real) →ₗ[Real] Real)));
    let bary := fun (σ : Finset V) (x : T σ) (v : σ) =>
      (1 / (σ.card : Real)) + x.val v;
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) ∧
      ∃ e : Homeomorph K M,
        (∀ (σ : Finset V), σ ∈ A.faces →
          ∀ x : T σ, (∀ v : σ, 0 ≤ bary σ x v) →
          ∃ (F : T σ → M) (U : Set (T σ)),
            IsOpen U ∧ x ∈ U ∧
            ContMDiffOn (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real))
              ((⊤ : ENat) : WithTop ENat) F U ∧
            Function.Injective (mfderiv
              (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
            ∀ y : T σ, y ∈ U → ∀ k : K,
              k.val = extend σ (bary σ y) → e k = F y)) :=
by
  /- Potential solution 01, step 11 and D-triangulation: the driver must
     first prove the separately requested, substantial second-countable
     Whitehead construction. The support proves the component reduction
     and assembly without assuming that construction as an axiom.
     The parameterized integration compiled with --trust=0 and depends
     only on propext, Classical.choice, and Quot.sound. -/
  exact WhiteheadParent.WhiteheadIntegration.of_secondCountable
    SecondCountableWhiteheadSmoothTriangulation

#print axioms whitehead_parameterized
#print axioms WhiteheadParent.WhiteheadIntegration.of_secondCountable
#print axioms WhiteheadParent.WhiteheadAssembly.assembly_endpoint
#print axioms WhiteheadParent.WhiteheadReduction.smooth_euclidean_disjoint_secondCountable_open_cover
