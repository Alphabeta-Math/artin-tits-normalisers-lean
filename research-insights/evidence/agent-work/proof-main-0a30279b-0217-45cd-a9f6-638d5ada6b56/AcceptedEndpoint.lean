import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

-- Exact accepted endpoint, copied without alteration. No proof claimed.
def acceptedEndpoint : Prop :=
∀ (E : Type) [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] (G : Type) [Group G] [Finite G]
  [MulAction G E],
  (∀ g : G, IsLinearMap Real (fun x : E => g • x)) →
  ∀ (A : Finset (Submodule Real E)),
    (∀ (g : G) (H : {H : Submodule Real E // H ∈ A}),
      ∃ H' : {H : Submodule Real E // H ∈ A},
        (H'.val : Set E) = (fun x : E => g • x) '' (H.val : Set E)) →
    ∀ (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real),
      (∀ H, l H ≠ 0 ∧ LinearMap.ker (l H) = H.val) →
let M : Type := {z : E × E //
  ∀ H : {H : Submodule Real E // H ∈ A},
    z.1 ∉ H.val ∨ z.2 ∉ H.val};
(∀ (g : G) (z : M),
  g • z.val.1 = z.val.1 → g • z.val.2 = z.val.2 → g = 1) →
let sign : Real → Int := fun t => if t < 0 then -1 else if t = 0 then 0 else 1;
let facet : Set E → Prop := fun F =>
  ∃ x : E, F = {y : E | ∀ H, sign (l H y) = sign (l H x)};
let chamber : Set E → Prop := fun C =>
  facet C ∧ ∀ x ∈ C, ∀ H, l H x ≠ 0;
let localized : Set E → Set E → Set E := fun F C =>
  {x : E | ∀ H, (∀ y ∈ F, l H y = 0) →
    ∀ y ∈ C, sign (l H x) = sign (l H y)};
let P : Type := {p : Set E × Set E //
  facet p.1 ∧ chamber p.2 ∧ p.1 ⊆ closure p.2};
let order : P → P → Prop := fun p q =>
  p.val.1 ⊆ closure q.val.1 ∧
  localized p.val.1 p.val.2 ⊆ localized q.val.1 q.val.2;
let chain : Finset P → Prop := fun σ =>
  ∀ p ∈ σ, ∀ q ∈ σ, order p q ∨ order q p;
let K : Type := {a : P → Real //
  (Function.support a).Finite ∧ (∀ p : P, 0 ≤ a p) ∧ finsum a = 1 ∧
  ∀ p q : P, a p ≠ 0 → a q ≠ 0 → order p q ∨ order q p};
let simplex : Finset P → Type := fun σ =>
  {a : P → Real // (∀ p : P, p ∉ σ → a p = 0) ∧
    (∀ p : P, 0 ≤ a p) ∧ finsum a = 1};
letI : TopologicalSpace G := ⊥;
∃ actionM : MulAction G M,
  letI : MulAction G M := actionM;
  (∀ (g : G) (z : M),
    (g • z).val = (g • z.val.1, g • z.val.2)) ∧
  ContinuousSMul G M ∧
  ∃ actionP : MulAction G P,
    letI : MulAction G P := actionP;
    (∀ (g : G) (p : P),
      (g • p).val.1 = (fun x : E => g • x) '' p.val.1 ∧
      (g • p).val.2 = (fun x : E => g • x) '' p.val.2) ∧
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔
        ∀ σ : Finset P, chain σ →
          IsOpen {a : simplex σ | ∃ k : K, k.val = a.val ∧ k ∈ U}) ∧
      ∃ actionK : MulAction G K,
        letI : MulAction G K := actionK;
        (∀ (g : G) (a : K) (p : P), (g • a).val (g • p) = a.val p) ∧
        ContinuousSMul G K ∧
        ∃ cK : Topology.CWComplex (Set.univ : Set K),
          letI : Topology.CWComplex (Set.univ : Set K) := cK;
          Topology.CWComplex.Finite (Set.univ : Set K) ∧
          ∃ f : ContinuousMap.HomotopyEquiv K M,
            (∀ (g : G) (k : K), f (g • k) = g • f k) ∧
            let QK := Quotient (MulAction.orbitRel G K);
            let QM := Quotient (MulAction.orbitRel G M);
            ∃ cQK : Topology.CWComplex (Set.univ : Set QK),
              letI : Topology.CWComplex (Set.univ : Set QK) := cQK;
              Topology.CWComplex.Finite (Set.univ : Set QK) ∧
              ∃ fbar : ContinuousMap.HomotopyEquiv QK QM,
                ∀ k : K,
                  fbar (Quotient.mk (MulAction.orbitRel G K) k) =
                    Quotient.mk (MulAction.orbitRel G M) (f k)
