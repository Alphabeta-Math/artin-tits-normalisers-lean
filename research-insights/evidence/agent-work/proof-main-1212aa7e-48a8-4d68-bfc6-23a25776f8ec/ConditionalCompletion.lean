import GeometryFragment
import Integration

/- Alphabeta Math, Potential solution 01, numbered argument step 5,
Immediate dependencies D-classical and D-geometry.
The already proved action, freeness and algebraic integration are reused.
Departures needed for finite rank: compact chamber control and connectivity
are separate genuine inputs, and the classical presentation comparison must
preserve the raw endpoint label. No affine or relative normalizer conjecture
supplies any premise. These hypotheses are not claimed to have been proved.
No literature defect is used to alter the accepted endpoint. -/

open ArtinNormalisers.Theorem18
open ClassicalGeometryFragment

-- Exact hypotheses isolated for prerequisite proofs, not fresh axioms.
theorem complete_from_missing
  (hcompact : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S), CompactChambers M)
  (hpath : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S), PathConnectedSpace (X M))
  (hmiddle : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
    letI := action M
    PathConnectedSpace (X M) →
    ∀ hp : IsQuotientCoveringMap
      (Quotient.mk (MulAction.orbitRel M.Group (X M))) M.Group,
    ∃ (x₀ : X M) (eA₀ : ArtinNormalisers.Artin.Group M ≃*
      MulOpposite (FundamentalGroup
        (Quotient (MulAction.orbitRel M.Group (X M)))
        (Quotient.mk (MulAction.orbitRel M.Group (X M)) x₀))),
      ∀ a : ArtinNormalisers.Artin.Group M,
        hp.fundamentalGroupToMulOpposite ⟨x₀, rfl⟩ (eA₀ a).unop =
          MulOpposite.op (ArtinNormalisers.Artin.projection M a)) :
∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let W := CoxeterMatrix.Group M;
  let A := ArtinNormalisers.Artin.Group M;
  let P := ArtinNormalisers.Artin.pure M;
  let E := ArtinNormalisers.Theorem18.Dual S;
  let C : Set E := {f | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)};
  let U : Set E := {f | ∃ (w : W) (g : E), g ∈ C ∧
    ArtinNormalisers.Theorem18.dualAction M w g = f};
  let I : Set E := interior U;
  let X := {p : E × E // p.1 ∈ I ∧ p.2 ∈ I ∧
    ∀ r ∈ ArtinNormalisers.Theorem18.roots M, ¬(p.1 r = 0 ∧ p.2 r = 0)};
  ∃ action : MulAction W X,
    letI : MulAction W X := action;
    (∀ (w : W) (x : X),
      (w • x).val =
        (ArtinNormalisers.Theorem18.dualAction M w x.val.1,
         ArtinNormalisers.Theorem18.dualAction M w x.val.2)) ∧
    (∀ (w : W) (x : X), w • x = x → w = 1) ∧
    ProperlyDiscontinuousSMul W X ∧
    PathConnectedSpace X ∧
    let Q := Quotient (MulAction.orbitRel W X);
    let q : X → Q := Quotient.mk (MulAction.orbitRel W X);
    ∃ hp : IsQuotientCoveringMap q W,
      ∀ x : X,
        let inclusion : MulOpposite (FundamentalGroup X x) →*
            MulOpposite (FundamentalGroup Q (q x)) :=
          MonoidHom.op (FundamentalGroup.map ⟨q, Topology.IsQuotientMap.continuous (IsQuotientCoveringMap.toIsQuotientMap hp)⟩ x);
        let monodromy : MulOpposite (FundamentalGroup Q (q x)) →* W :=
          MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (MulEquiv.opOp W)))
            (MonoidHom.op
              (IsQuotientCoveringMap.fundamentalGroupToMulOpposite hp ⟨x, rfl⟩));
        (Function.Injective (Subgroup.subtype P) ∧
          MonoidHom.range (Subgroup.subtype P) =
            MonoidHom.ker (ArtinNormalisers.Artin.projection M) ∧
          Function.Surjective (ArtinNormalisers.Artin.projection M)) ∧
        (Function.Injective inclusion ∧
          MonoidHom.range inclusion = MonoidHom.ker monodromy ∧
          Function.Surjective monodromy) ∧
        ∃ (eP : P ≃* MulOpposite (FundamentalGroup X x))
          (eA : A ≃* MulOpposite (FundamentalGroup Q (q x))),
          (∀ p : P, inclusion (eP p) = eA p.val) ∧
          (∀ a : A, monodromy (eA a) = ArtinNormalisers.Artin.projection M a) := by
  classical
  intro S inst M
  dsimp only
  letI := action M
  have hgeometry : RemainingGeometry M := ⟨hcompact S M, hpath S M⟩
  have hgeom := geometry_of_remaining M hgeometry
  letI : PathConnectedSpace (X M) := hgeometry.2
  refine ⟨action M, smul_val M, hgeom.1, hgeom.2.1, hgeometry.2, ?_⟩
  let hp := hgeom.2.2.2
  obtain ⟨x₀, eA₀, hraw₀⟩ := hmiddle S M hgeometry.2 hp
  refine ⟨hp, ?_⟩
  exact LocalClassicalIntegration.conditionalIntegration S M hp x₀ eA₀ hraw₀

#print axioms complete_from_missing
