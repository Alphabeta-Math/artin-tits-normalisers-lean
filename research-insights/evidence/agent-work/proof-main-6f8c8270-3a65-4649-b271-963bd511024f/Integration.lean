import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

example (hWhitehead :
∀ (n : Nat) (M : Type) [TopologicalSpace M]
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
              k.val = extend σ (bary σ y) → e k = F y))
(hRealizationCW :
∀ (V : Type),
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∀ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) →
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    ∀ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) →
      Nonempty (Topology.CWComplex (Set.univ : Set K))) :
∀ (n : Nat) (M : Type) [TopologicalSpace M]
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
              k.val = extend σ (bary σ y) → e k = F y) ∧
        (∃ _ : Topology.CWComplex (Set.univ : Set K),
          Nonempty (ContinuousMap.HomotopyEquiv M K)) :=
by
  classical
  intro n M _ _ _ _ _
  -- Potential solution 01, step 11 and D-triangulation: use the full
  -- Whitehead existence theorem, including smoothness at simplex boundaries.
  obtain ⟨V, A, hfinite, tK, hweak, e, hPD⟩ := hWhitehead n M
  -- Step 11's CW conclusion needs the general realization theorem; no
  -- compactness or finite number of cells is inferred.
  have hCW := hRealizationCW V A hfinite tK hweak
  refine ⟨V, A, hfinite, tK, hweak, e, hPD, ?_⟩
  exact ⟨Classical.choice hCW, ⟨e.symm.toHomotopyEquiv⟩⟩
