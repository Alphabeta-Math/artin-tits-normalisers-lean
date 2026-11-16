import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

/- Conditional LOCAL integration only. Alphabeta Math, Potential solution 01,
numbered argument step 5, D-classical. No geometric or Artin comparison is
asserted here: hp, connectivity and the one-basepoint middle comparison are
explicit hypotheses. Both fundamental groups use MulOpposite, so monodromy
removes only double opposite and does not invert the endpoint label. -/
namespace LocalClassicalIntegration

theorem conditionalIntegration (S : Type) (M : CoxeterMatrix S)
    {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [MulAction (CoxeterMatrix.Group M) X] [PathConnectedSpace X]
    {q : X → Q} (hp : IsQuotientCoveringMap q (CoxeterMatrix.Group M))
    (x₀ : X)
    (eA₀ : ArtinNormalisers.Artin.Group M ≃*
      MulOpposite (FundamentalGroup Q (q x₀)))
    (hraw₀ : ∀ a : ArtinNormalisers.Artin.Group M,
      hp.fundamentalGroupToMulOpposite ⟨x₀, rfl⟩ (eA₀ a).unop =
        MulOpposite.op (ArtinNormalisers.Artin.projection M a)) :
    ∀ x : X,
      let inclusion := MonoidHom.op
        (FundamentalGroup.map ⟨q, hp.toIsQuotientMap.continuous⟩ x)
      let monodromy := (MulEquiv.opOp (CoxeterMatrix.Group M)).symm.toMonoidHom.comp
        (MonoidHom.op (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩))
      (Function.Injective (Subgroup.subtype (ArtinNormalisers.Artin.pure M)) ∧
        (Subgroup.subtype (ArtinNormalisers.Artin.pure M)).range =
          (ArtinNormalisers.Artin.projection M).ker ∧
        Function.Surjective (ArtinNormalisers.Artin.projection M)) ∧
      (Function.Injective inclusion ∧ inclusion.range = monodromy.ker ∧
        Function.Surjective monodromy) ∧
      ∃ (eP : ArtinNormalisers.Artin.pure M ≃*
          MulOpposite (FundamentalGroup X x))
        (eA : ArtinNormalisers.Artin.Group M ≃*
          MulOpposite (FundamentalGroup Q (q x))),
        (∀ p : ArtinNormalisers.Artin.pure M, inclusion (eP p) = eA p.val) ∧
        (∀ a : ArtinNormalisers.Artin.Group M,
          monodromy (eA a) = ArtinNormalisers.Artin.projection M a) := by
  classical
  have hArtinRow :
      Function.Injective (Subgroup.subtype (ArtinNormalisers.Artin.pure M)) ∧
      (Subgroup.subtype (ArtinNormalisers.Artin.pure M)).range =
        (ArtinNormalisers.Artin.projection M).ker ∧
      Function.Surjective (ArtinNormalisers.Artin.projection M) := by
    exact ⟨Subtype.val_injective, Subgroup.range_subtype _,
      ArtinNormalisers.Artin.projection_surjective M⟩
  have hCoverRow : ∀ x : X,
      let j := MonoidHom.op (FundamentalGroup.map ⟨q, hp.toIsQuotientMap.continuous⟩ x)
      let m := (MulEquiv.opOp (CoxeterMatrix.Group M)).symm.toMonoidHom.comp
        (MonoidHom.op (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩))
      Function.Injective j ∧ j.range = m.ker ∧ Function.Surjective m := by
    intro x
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
  intro x
  dsimp only
  let θ : Path x₀ x := PathConnectedSpace.somePath x₀ x
  let transport := MulEquiv.op
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (θ.map hp.continuous))
  let eA := eA₀.trans transport
  let inclusion := MonoidHom.op
    (FundamentalGroup.map ⟨q, hp.toIsQuotientMap.continuous⟩ x)
  let monodromy := (MulEquiv.opOp (CoxeterMatrix.Group M)).symm.toMonoidHom.comp
    (MonoidHom.op (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩))
  have hraw : ∀ a : ArtinNormalisers.Artin.Group M,
      hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (eA a).unop =
        MulOpposite.op (ArtinNormalisers.Artin.projection M a) := by
    intro a
    change hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (θ.map hp.continuous)
        (eA₀ a).unop) = _
    exact (ArtinNormalisers.Sequence4.rawMonodromy_basepointTransport hp θ
      (eA₀ a).unop).trans (hraw₀ a)
  have hcomm : monodromy.comp eA.toMonoidHom =
      ArtinNormalisers.Artin.projection M := by
    apply MonoidHom.ext
    intro a
    change (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (eA a).unop).unop = _
    exact congrArg MulOpposite.unop (hraw a)
  have hcover : Function.Injective inclusion ∧
      inclusion.range = monodromy.ker ∧ Function.Surjective monodromy := hCoverRow x
  let eP : ArtinNormalisers.Artin.pure M ≃*
      MulOpposite (FundamentalGroup X x) :=
    ArtinNormalisers.Sequence4.kernelComparison eA
      (ArtinNormalisers.Artin.projection M) monodromy hcomm
      inclusion hcover.1 hcover.2.1
  have hinclusion : ∀ p : ArtinNormalisers.Artin.pure M,
      inclusion (eP p) = eA p.val := by
    intro p
    exact ArtinNormalisers.Sequence4.kernelComparison_apply eA
      (ArtinNormalisers.Artin.projection M) monodromy hcomm
      inclusion hcover.1 hcover.2.1 p
  have hmonodromy : ∀ a : ArtinNormalisers.Artin.Group M,
      monodromy (eA a) = ArtinNormalisers.Artin.projection M a := by
    intro a
    exact DFunLike.congr_fun hcomm a
  exact ⟨hArtinRow, hcover, eP, eA, hinclusion, hmonodromy⟩

end LocalClassicalIntegration

#print axioms LocalClassicalIntegration.conditionalIntegration
