import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

/- Alphabeta Math, Potential solution 01, numbered argument step 5
   (D-classical): exactness follows from the actual covering, independently
   of the missing finite-rank Artin comparison. We take opposites on both
   fundamental groups and remove only double opposite on W, retaining
   the lifted endpoint label without inversion. -/
example {X Q W : Type*} [TopologicalSpace X] [TopologicalSpace Q]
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
example (S : Type) (M : CoxeterMatrix S) :
    Function.Injective (Subgroup.subtype (ArtinNormalisers.Artin.pure M)) ∧
    (Subgroup.subtype (ArtinNormalisers.Artin.pure M)).range =
      (ArtinNormalisers.Artin.projection M).ker ∧
    Function.Surjective (ArtinNormalisers.Artin.projection M) := by
  exact ⟨Subtype.val_injective, Subgroup.range_subtype _,
    ArtinNormalisers.Artin.projection_surjective M⟩
