import Finishing
noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
@[reducible] local instance (priority := 100000) (α : Type) : DecidableEq α := Classical.decEq α

-- Normalize the finite-membership decision to the literal endpoint's Prop decision.
def endpointExtend {W : Type} (s : Finset W) (a : s → Real) (v : W) : Real :=
  @dite Real (v ∈ s) (Classical.propDecidable _) (fun h => a ⟨v,h⟩) (fun _ => 0)
lemma extend_endpoint {W : Type} (s : Finset W) (a : s → Real) :
    extend s a = endpointExtend s a := by
  funext v
  by_cases h : v ∈ s <;> simp [extend, endpointExtend, h]

-- Literal accepted existential conclusion; no endpoint changes.
def WhiteheadConclusion (n : Nat) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M] : Prop :=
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
              k.val = extend σ (bary σ y) → e k = F y)

theorem assembly_endpoint {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M] {ι : Type} {V : ι → Type}
    (A : ∀ i, PreAbstractSimplicialComplex (V i))
    [∀ i, TopologicalSpace (realization (V i) (A i))]
    (hfinite : ∀ i v, {s : Finset (V i) | s ∈ (A i).faces ∧ v ∈ s}.Finite)
    (hweak : ∀ i (U : Set (realization (V i) (A i))), IsOpen U ↔
      ∀ s, s ∈ (A i).faces → IsOpen {a : simplex s | ∃ k : realization (V i) (A i),
        k.val = extend s a.val ∧ k ∈ U})
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i)
    (e : ∀ i, realization (V i) (A i) ≃ₜ O i)
    (hsmooth : ∀ i, SmoothFaces (n := n) (A i) (e i)) : WhiteheadConclusion n M := by
  obtain ⟨hf,tK,hw,eK,hs⟩ := assembly A hfinite hweak O hdis hcov e hsmooth
  refine ⟨Sigma V, sumComplex A, hf, tK, ?_, eK, ?_⟩
  · simp only [extend_endpoint] at hw
    unfold endpointExtend at hw
    exact hw
  · unfold SmoothFaces at hs
    simp only [extend_endpoint] at hs
    unfold endpointExtend at hs
    exact hs

#print axioms WhiteheadAssembly.assembly_endpoint
#print axioms WhiteheadAssembly.face_component
#print axioms WhiteheadAssembly.sum_isOpen_iff
#print axioms WhiteheadAssembly.compose_open_inclusion
end WhiteheadAssembly
