import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence


set_option maxHeartbeats 2000000

theorem ReducedWordNormalForms : (∀ (X : Type),
  letI : DecidableEq X := Classical.decEq X;
  let R : Type := {w : List (X × Bool) // FreeGroup.IsReduced w};
  let of : X → R := fun x => ⟨[(x, true)], FreeGroup.IsReduced.singleton⟩;
  ∃ groupStructure : Group R,
    letI : Group R := groupStructure;
    (∀ r s : R, (r * s).val = FreeGroup.reduce (List.append r.val s.val)) ∧
    (1 : R).val = [] ∧
    (∀ r : R, r⁻¹.val = FreeGroup.invRev r.val) ∧
    (∀ (G : Type) [Group G] (u : X → G),
      ∃! h : R →* G, ∀ x : X, h (of x) = u x)) :=
(by
  intro X
  let : DecidableEq X := Classical.decEq X
  let R : Type := {w : List (X × Bool) // FreeGroup.IsReduced w}
  let gen : X → R := fun x => ⟨[(x, true)], FreeGroup.IsReduced.singleton⟩
  -- Steps 1.1 and 2.1: use the pinned normal-form theorem instead of repeating
  -- the cancellation induction. Reduced words are fixed by reduce, and toWord
  -- is the inverse of the quotient map on these words.
  let e : R ≃ FreeGroup X :=
    { toFun := fun r => FreeGroup.mk r.val
      invFun := fun g => ⟨g.toWord, FreeGroup.isReduced_toWord⟩
      left_inv := by
        intro r
        apply Subtype.ext
        exact r.property.reduce_eq
      right_inv := fun _ => FreeGroup.mk_toWord }
  -- Steps 3.1 and 4.1: transfer the proved free-group structure along e.
  -- The three equations below verify the required concrete operations.
  refine ⟨e.group, ?_⟩
  let : Group R := e.group
  have hmul (r s : R) :
      (r * s).val = FreeGroup.reduce (r.val ++ s.val) := by
    change (FreeGroup.mk r.val * FreeGroup.mk s.val).toWord = _
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.toWord_mk,
      r.property.reduce_eq, s.property.reduce_eq]
  have hone : (1 : R).val = [] := by
    change (1 : FreeGroup X).toWord = []
    exact FreeGroup.toWord_one
  have hinv (r : R) : r⁻¹.val = FreeGroup.invRev r.val := by
    change (FreeGroup.mk r.val)⁻¹.toWord = _
    rw [FreeGroup.toWord_inv, FreeGroup.toWord_mk, r.property.reduce_eq]
  refine ⟨hmul, hone, hinv, ?_⟩
  intro G instG u
  -- Step 4.2: lift evaluates signed letters, and already respects cancellation.
  let em : R ≃* FreeGroup X := e.mulEquiv
  have hgen (x : X) : em (gen x) = FreeGroup.of x := rfl
  have hsymmgen (x : X) : em.symm (FreeGroup.of x) = gen x := by
    apply em.injective
    rw [em.apply_symm_apply, hgen]
  let h : R →* G := (FreeGroup.lift u).comp em.toMonoidHom
  have hext (x : X) : h (gen x) = u x := by
    change FreeGroup.lift u (em (gen x)) = u x
    rw [hgen, FreeGroup.lift_apply_of]
  refine ⟨h, hext, ?_⟩
  -- Step 5.1: precompose with the inverse normal-form equivalence; equality
  -- on generators implies equality of homomorphisms from the free group.
  intro k hk
  have hk' : k.comp em.symm.toMonoidHom = FreeGroup.lift u := by
    apply FreeGroup.ext_hom
    intro x
    change k (em.symm (FreeGroup.of x)) = FreeGroup.lift u (FreeGroup.of x)
    rw [hsymmgen, hk, FreeGroup.lift_apply_of]
  -- Step 6.1: transport this uniqueness back to reduced words.
  apply MonoidHom.ext
  intro r
  have hr := DFunLike.congr_fun hk' (em r)
  change k (em.symm (em r)) = FreeGroup.lift u (em r) at hr
  rw [em.symm_apply_apply] at hr
  exact hr)
