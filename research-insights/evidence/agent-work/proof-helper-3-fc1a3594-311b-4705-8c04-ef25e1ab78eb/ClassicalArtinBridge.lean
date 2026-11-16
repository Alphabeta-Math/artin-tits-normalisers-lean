import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

namespace ClassicalArtinBridge

/- Alphabeta Math, Potential solution 01, numbered argument step 5
   (D-classical): exactness follows from the actual covering, independently
   of the missing finite-rank Artin comparison. We take opposites on both
   fundamental groups and remove only double opposite on W, retaining
   the lifted endpoint label without inversion. -/
theorem coveringRow {X Q W : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [Group W] [MulAction W X] [PathConnectedSpace X]
    {q : X → Q} (hp : IsQuotientCoveringMap q W) (x : X) :
    let j := MonoidHom.op (FundamentalGroup.map ⟨q, hp.toIsQuotientMap.continuous⟩ x)
    let m := (MulEquiv.opOp W).symm.toMonoidHom.comp
      (MonoidHom.op (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩))
    Function.Injective j ∧ j.range = m.ker ∧ Function.Surjective m := by
  dsimp only
  let f := FundamentalGroup.map ⟨q, hp.toIsQuotientMap.continuous⟩ x
  let r := hp.fundamentalGroupToMulOpposite (⟨x, rfl⟩ : q ⁻¹' {q x})
  have hf : Function.Injective f :=
    ArtinNormalisers.Theorem18.covering_fundamentalGroup_map_injective hp.isCoveringMap x
  have hr : f.range = r.ker := by
    simpa only [FundamentalGroup.mapOfEq_rfl] using
      ArtinNormalisers.Theorem18.quotientCovering_fundamentalGroup_range_eq_ker hp
        (⟨x, rfl⟩ : q ⁻¹' {q x})
  have hs : Function.Surjective r := hp.fundamentalGroupToMulOpposite_surjective ⟨x, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply MulOpposite.unop_injective
    exact hf (congrArg MulOpposite.unop h)
  · apply Subgroup.ext
    intro a
    change (∃ b, f.op b = a) ↔ (r a.unop).unop = 1
    constructor
    · rintro ⟨b, rfl⟩
      have h : f b.unop ∈ r.ker := hr ▸ (show f b.unop ∈ f.range from ⟨b.unop, rfl⟩)
      change r (f b.unop) = 1 at h
      exact congrArg MulOpposite.unop h
    · intro h
      have h' : a.unop ∈ r.ker := by
        change r a.unop = 1
        exact MulOpposite.unop_injective h
      obtain ⟨b, hb⟩ := (hr ▸ h' : a.unop ∈ f.range)
      exact ⟨MulOpposite.op b, congrArg MulOpposite.op hb⟩
  · intro w
    obtain ⟨a, ha⟩ := hs (MulOpposite.op w)
    exact ⟨MulOpposite.op a, congrArg MulOpposite.unop ha⟩

/- The ordinary Artin row uses only P = ker π; no nonempty parabolic
   normalizer assertion is involved. -/
theorem algebraicRow (S : Type) (M : CoxeterMatrix S) :
    Function.Injective (Subgroup.subtype (ArtinNormalisers.Artin.pure M)) ∧
    (Subgroup.subtype (ArtinNormalisers.Artin.pure M)).range =
      (ArtinNormalisers.Artin.projection M).ker ∧
    Function.Surjective (ArtinNormalisers.Artin.projection M) := by
  exact ⟨Subtype.val_injective, Subgroup.range_subtype _,
    ArtinNormalisers.Artin.projection_surjective M⟩


section Bridge

open CategoryTheory

variable {X Q W : Type*} [TopologicalSpace X] [TopologicalSpace Q]
  [Group W] [MulAction W X] {q : X → Q}

noncomputable def inclusion (hp : IsQuotientCoveringMap q W) (x : X) :
    MulOpposite (FundamentalGroup X x) →*
      MulOpposite (FundamentalGroup Q (q x)) :=
  MonoidHom.op (FundamentalGroup.map ⟨q, hp.toIsQuotientMap.continuous⟩ x)

noncomputable def monodromy (hp : IsQuotientCoveringMap q W) (x : X) :
    MulOpposite (FundamentalGroup Q (q x)) →* W :=
  (MulEquiv.opOp W).symm.toMonoidHom.comp
    (MonoidHom.op (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩))

@[simp] theorem monodromy_apply (hp : IsQuotientCoveringMap q W) (x : X)
    (a : MulOpposite (FundamentalGroup Q (q x))) :
    monodromy hp x a = (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ a.unop).unop := rfl

-- This uses an actual path class with the stated lifted endpoint.
-- No inversion of the Coxeter label is introduced.
theorem monodromy_of_lift (hp : IsQuotientCoveringMap q W) (x : X) (w : W)
    (γ : Path.Homotopic.Quotient x (w • x))
    (a : MulOpposite (FundamentalGroup Q (q x)))
    (hmap : HEq
      ((FundamentalGroupoid.map ⟨q, hp.continuous⟩).map
        (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk (w • x) from γ))
      a.unop.asHom) :
    monodromy hp x a = w := by
  rw [monodromy_apply,
    ArtinNormalisers.Sequence4.endpointMonodromy_eq_of_path_map_heq hp x w γ a.unop hmap]
  rfl

end Bridge

section ArtinBridge

open CategoryTheory ArtinNormalisers

variable {S X Q : Type*} (M : CoxeterMatrix S)
    [TopologicalSpace X] [TopologicalSpace Q]
    [MulAction M.Group X] {q : X → Q}

-- Compatibility over the identity on W reduces to its actual generators.
theorem projection_square_of_generators (hp : IsQuotientCoveringMap q M.Group) (x : X)
    (f : Artin.Group M →* MulOpposite (FundamentalGroup Q (q x)))
    (hgen : ∀ s, monodromy hp x (f (Artin.generator M s)) = M.simple s) :
    (monodromy hp x).comp f = Artin.projection M := by
  apply TauCeti.ArtinGroup.hom_ext
  intro s
  exact (hgen s).trans (Artin.projection_generator M s).symm

-- Given the compatible middle equivalence, the existing generic kernel
-- comparison constructs the pure equivalence and the literal inclusion square.
theorem pure_square_from_middle [PathConnectedSpace X]
    (hp : IsQuotientCoveringMap q M.Group) (x : X)
    (eA : Artin.Group M ≃* MulOpposite (FundamentalGroup Q (q x)))
    (hcomm : (monodromy hp x).comp eA.toMonoidHom = Artin.projection M) :
    ∃ eP : Artin.pure M ≃* MulOpposite (FundamentalGroup X x),
      ∀ p : Artin.pure M, inclusion hp x (eP p) = eA p.val := by
  have hrow := coveringRow hp x
  exact ⟨Sequence4.kernelComparison eA (Artin.projection M) (monodromy hp x)
    hcomm (inclusion hp x) hrow.1 hrow.2.1,
    Sequence4.kernelComparison_apply eA (Artin.projection M) (monodromy hp x)
      hcomm (inclusion hp x) hrow.1 hrow.2.1⟩

-- Conditional integration theorem, not a supplier for its own hypotheses.
-- The missing geometric work is to construct these loops, prove the
-- braid equalities, and prove bijectivity of the induced presentation map.
theorem comparison_from_generator_lifts [PathConnectedSpace X]
    (hp : IsQuotientCoveringMap q M.Group) (x : X)
    (loops : S → MulOpposite (FundamentalGroup Q (q x)))
    (braid : ∀ s t,
      ((CoxeterSystem.braidWord M s t).map loops).prod =
      ((CoxeterSystem.braidWord M t s).map loops).prod)
    (lifted : ∀ s, ∃ γ : Path.Homotopic.Quotient x (M.simple s • x), HEq
      ((FundamentalGroupoid.map ⟨q, hp.continuous⟩).map
        (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk (M.simple s • x) from γ))
      (loops s).unop.asHom)
    (bijective : Function.Bijective (TauCeti.ArtinGroup.lift M loops braid)) :
    ∃ (eP : Artin.pure M ≃* MulOpposite (FundamentalGroup X x))
      (eA : Artin.Group M ≃* MulOpposite (FundamentalGroup Q (q x))),
      (∀ p : Artin.pure M, inclusion hp x (eP p) = eA p.val) ∧
      (∀ a : Artin.Group M, monodromy hp x (eA a) = Artin.projection M a) := by
  let f := TauCeti.ArtinGroup.lift M loops braid
  let eA := MulEquiv.ofBijective f bijective
  have hg (s : S) : monodromy hp x (f (Artin.generator M s)) = M.simple s := by
    rw [show f (Artin.generator M s) = loops s from TauCeti.ArtinGroup.lift_gen M loops braid s]
    obtain ⟨γ, hγ⟩ := lifted s
    exact monodromy_of_lift hp x (M.simple s) γ (loops s) hγ
  have hc : (monodromy hp x).comp eA.toMonoidHom = Artin.projection M :=
    projection_square_of_generators M hp x f hg
  obtain ⟨eP, heP⟩ := pure_square_from_middle M hp x eA hc
  exact ⟨eP, eA, heP, fun a => DFunLike.congr_fun hc a⟩

end ArtinBridge

end ClassicalArtinBridge

#print axioms ClassicalArtinBridge.coveringRow
#print axioms ClassicalArtinBridge.algebraicRow
#print axioms ClassicalArtinBridge.monodromy_of_lift
#print axioms ClassicalArtinBridge.projection_square_of_generators
#print axioms ClassicalArtinBridge.pure_square_from_middle
#print axioms ClassicalArtinBridge.comparison_from_generator_lifts

#print axioms UniversalBrinkHowlettCover
#print axioms AtomicMatsumoto
#print axioms StandardGeodesicCorrespondence
