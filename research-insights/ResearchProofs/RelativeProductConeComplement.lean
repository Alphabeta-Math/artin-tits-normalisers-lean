import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ResearchProofs.NormalizerQuotients

set_option maxHeartbeats 2000000

noncomputable def RelativeProductConeComplement : ((S : Type) → [Finite S] → (M : CoxeterMatrix S) → (J : Set S) →
    let E := ArtinNormalisers.Theorem18.relativeSubspace J
    let C : Set E := (RelativeCone M J).1
    let I : Set E := interior C
    let A := ArtinNormalisers.Theorem18.restrictedArrangement M J
    let Xset : Set (E × E) := {p | p.1 ∈ I ∧ p.2 ∈ I ∧ ∀ H ∈ A, ¬(p.1 ∈ H ∧ p.2 ∈ H)}
    Sigma fun X : Type =>
    PProd (TopologicalSpace X) (PProd (MulAction (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J) X)
      (Finite (CoxeterMatrix.Group M) → I = Set.univ ∧ Xset = ArtinNormalisers.Theorem18.complementSet M J))) :=
(fun S _ M J => by
  classical
  let E := ArtinNormalisers.Theorem18.relativeSubspace J
  let C : Set E := (RelativeCone M J).1
  let I : Set E := interior C
  let A := ArtinNormalisers.Theorem18.restrictedArrangement M J
  let Xset : Set (E × E) := {p | p.1 ∈ I ∧ p.2 ∈ I ∧ ∀ H ∈ A, ¬(p.1 ∈ H ∧ p.2 ∈ H)}
  let X := {p : E × E // p ∈ Xset}
  let rho := ArtinNormalisers.Theorem18.normalizerRepresentation M J
  have hC (w : ArtinNormalisers.Theorem18.CoxeterNormalizer M J) (f : E)
      (hf : f ∈ C) : rho w f ∈ C := by
    rcases hf with ⟨u, g, hg, he⟩
    refine ⟨w.val * u, g, hg, ?_⟩
    change ArtinNormalisers.Theorem18.dualAction M (w.val * u) g =
      ArtinNormalisers.Theorem18.dualAction M w.val f.val
    rw [map_mul, mul_apply_eq_comp, he]
  have hI (w : ArtinNormalisers.Theorem18.CoxeterNormalizer M J) (f : E)
      (hf : f ∈ I) : rho w f ∈ I := by
    let e : Homeomorph E E :=
      { toFun := rho w
        invFun := rho w⁻¹
        left_inv := fun x => by simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        right_inv := fun x => by simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
        continuous_toFun := ArtinNormalisers.Theorem18.continuous_normalizerRepresentation M J w
        continuous_invFun := ArtinNormalisers.Theorem18.continuous_normalizerRepresentation M J w⁻¹ }
    have hp : e ⁻¹' C = C := by
      ext x
      constructor
      · intro hx
        have h := hC w⁻¹ (rho w x) hx
        simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] using h
      · exact hC w x
    change f ∈ e ⁻¹' interior C
    rw [Homeomorph.preimage_interior, hp]
    exact hf
  have hX (q : ArtinNormalisers.Artin.coxeterNormalizerQuotient M J) (p : X) :
      (ArtinNormalisers.Theorem18.quotientRepresentation M J q p.val.1,
       ArtinNormalisers.Theorem18.quotientRepresentation M J q p.val.2) ∈ Xset := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective
      ((ArtinNormalisers.Artin.coxeterParabolic M J).subgroupOf
        (ArtinNormalisers.Theorem18.CoxeterNormalizer M J)) q
    change (rho w p.val.1, rho w p.val.2) ∈ Xset
    refine ⟨hI w p.val.1 p.property.1, hI w p.val.2 p.property.2.1, ?_⟩
    apply (ArtinNormalisers.Theorem18.mem_complementSet_iff_arrangement M J _).mp
    exact ArtinNormalisers.Theorem18.normalizer_preserves_complement M J w
      ((ArtinNormalisers.Theorem18.mem_complementSet_iff_arrangement M J p.val).mpr p.property.2.2)
  let action : MulAction (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J) X :=
    { smul := fun q p => ⟨_, hX q p⟩
      one_smul := fun p => by
        apply Subtype.ext
        change (ArtinNormalisers.Theorem18.quotientRepresentation M J 1 p.val.1,
          ArtinNormalisers.Theorem18.quotientRepresentation M J 1 p.val.2) = p.val
        simp only [map_one, one_apply_eq_self]
        cases p with
        | mk p hp => cases p; rfl
      mul_smul := fun q r p => by
        apply Subtype.ext
        change (ArtinNormalisers.Theorem18.quotientRepresentation M J (q * r) p.val.1,
          ArtinNormalisers.Theorem18.quotientRepresentation M J (q * r) p.val.2) =
          (ArtinNormalisers.Theorem18.quotientRepresentation M J q
            (ArtinNormalisers.Theorem18.quotientRepresentation M J r p.val.1),
           ArtinNormalisers.Theorem18.quotientRepresentation M J q
            (ArtinNormalisers.Theorem18.quotientRepresentation M J r p.val.2))
        simp only [map_mul, mul_apply_eq_comp] }
  refine ⟨X, inferInstance, action, ?_⟩
  intro hfinite
  letI := hfinite
  have hc : C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    obtain ⟨u, hu⟩ := ArtinNormalisers.Landmark1.exists_dominant_dualAction M f.val
    refine ⟨u⁻¹, ArtinNormalisers.Theorem18.dualAction M u f.val, hu, ?_⟩
    simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hi : I = Set.univ := by simp only [I, hc, interior_univ]
  refine ⟨hi, ?_⟩
  ext p
  change (p.1 ∈ I ∧ p.2 ∈ I ∧ ∀ H ∈ A, ¬(p.1 ∈ H ∧ p.2 ∈ H)) ↔
    p ∈ ArtinNormalisers.Theorem18.complementSet M J
  rw [hi]
  simp only [Set.mem_univ, true_and]
  exact (ArtinNormalisers.Theorem18.mem_complementSet_iff_arrangement M J p).symm)
