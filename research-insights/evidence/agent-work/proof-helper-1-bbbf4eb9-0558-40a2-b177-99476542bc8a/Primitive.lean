import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
theorem complexPrimitive :
    let Simp := fun n : Nat =>
      (TopCat.toSSet.obj (TopCat.of Complex)).obj (Opposite.op (SimplexCategory.mk n))
    let dif := fun (n : Nat) (c : Simp n → Rat) (s : Simp (n+1)) =>
      ∑ i : Fin (n+2), (-1 : Rat)^i.val *
        c ((TopCat.toSSet.obj (TopCat.of Complex)).map (Opposite.op (SimplexCategory.δ i)) s)
    ∀ (c : Simp 1 → Rat), (∀ s, dif 1 c s = 0) →
      ∃ B : Simp 0 → Rat, ∀ s, dif 0 B s = c s := by
  classical
  let Simp := fun n : Nat =>
    (TopCat.toSSet.obj (TopCat.of Complex)).obj (Opposite.op (SimplexCategory.mk n))
  let dif := fun (n : Nat) (c : Simp n → Rat) (s : Simp (n+1)) =>
    ∑ i : Fin (n+2), (-1 : Rat)^i.val *
      c ((TopCat.toSSet.obj (TopCat.of Complex)).map (Opposite.op (SimplexCategory.δ i)) s)
  -- Step 2: pullbacks to the contractible exponential cover have primitives.
  -- Dualize the chain homotopy only after proving the alternating-face formula
  -- agrees with the accepted cochain differential on the full function space.
  have primitive (c : Simp 1 → Rat) (hc : ∀ s, dif 1 c s = 0) :
      ∃ b : Simp 0 → Rat, ∀ s, dif 0 b s = c s := by
    let T := TopCat.toSSet.obj (TopCat.of Complex)
    let R := ModuleCat.of Rat Rat
    let C := T.chainComplex R
    let ev : (n : Nat) → (C.X n ⟶ R) → (Simp n → Rat) :=
      fun n a s => ((T.ιChainComplex s) ≫ a).hom 1
    let liftC : (n : Nat) → (Simp n → Rat) → (C.X n ⟶ R) :=
      fun n a => Sigma.desc (fun s => ModuleCat.ofHom (a s • (LinearMap.id : Rat →ₗ[Rat] Rat)))
    have hev (n : Nat) (a : Simp n → Rat) : ev n (liftC n a) = a := by
      funext s
      simp [ev, liftC, SSet.ιChainComplex]
    have hinj (n : Nat) : Function.Injective (ev n) := by
      intro a b hab
      apply SSet.chainComplex_hom_ext
      intro s
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      change Rat at q
      have h := congrFun hab s
      have hq := congrArg (fun r : Rat => q * r) h
      simpa [ev, R, ← smul_eq_mul, ← map_smul, Rat.cast_id] using hq
    have hd (n : Nat) (a : C.X n ⟶ R) :
        ev (n+1) (C.d (n+1) n ≫ a) = dif n (ev n a) := by
      funext s
      change ((T.ιChainComplex s) ≫ C.d (n+1) n ≫ a).hom 1 = _
      rw [← Category.assoc, SSet.ιChainComplex_d]
      simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum,
        LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      change (∑ i : Fin (n+2), ((-1 : Int)^i.val) •
        ((T.ιChainComplex (T.map (Opposite.op (SimplexCategory.δ i)) s)) ≫ a).hom 1) = _
      simp [ev, dif, T, zsmul_eq_mul]
    let idf : TopCat.of Complex ⟶ TopCat.of Complex := 𝟙 _
    let constf : TopCat.of Complex ⟶ TopCat.of Complex := TopCat.ofHom (.const _ 0)
    -- The explicit contraction has source id and target the constant map at zero.
    let H : TopCat.Homotopy idf constf :=
      { toFun := fun p => (1 - (p.1 : Real)) • p.2
        continuous_toFun := by fun_prop
        map_zero_left := by intro z; simp [idf]
        map_one_left := by intro z; simp [constf] }
    let f := SSet.chainComplexMap (TopCat.toSSet.map idf) R
    let g := SSet.chainComplexMap (TopCat.toSSet.map constf) R
    let h : _root_.Homotopy f g := H.singularChainComplexFunctorObjMap R
    let a := liftC 1 c
    have ha : C.d 2 1 ≫ a = 0 := by
      apply hinj 2
      rw [hd]
      change dif 1 (ev 1 (liftC 1 c)) = _
      rw [hev]
      funext s
      exact hc s
    -- The cocycle equation on a constant triangle kills the constant edge.
    have hcst : ∀ s : Simp 1,
        c ((TopCat.toSSet.map constf).app _ s) = 0 := by
      intro s
      let k : Simp 2 := (TopCat.toSSetObjEquiv (TopCat.of Complex) _).symm (.const _ 0)
      have hk := hc k
      have he (i : Fin 3) : T.map (Opposite.op (SimplexCategory.δ i)) k =
          (TopCat.toSSet.map constf).app _ s := by
        apply (TopCat.toSSetObjEquiv (TopCat.of Complex) _).injective
        rfl
      change (∑ i : Fin 3, (-1 : Rat)^i.val * c (T.map (Opposite.op (SimplexCategory.δ i)) k)) = 0 at hk
      simpa [he, Fin.sum_univ_succ] using hk
    have hg : g.f 1 ≫ a = 0 := by
      apply hinj 1
      funext s
      change ((T.ιChainComplex s) ≫ g.f 1 ≫ a).hom 1 = 0
      rw [← Category.assoc, SSet.ι_chainComplexMap_f]
      change ev 1 (liftC 1 c) ((TopCat.toSSet.map constf).app _ s) = 0
      rw [hev]
      exact hcst s
    have hf : f = 𝟙 C := by
      change ((AlgebraicTopology.singularChainComplexFunctor.{0,0,1}
        (ModuleCat.{0} Rat)).obj R).map (𝟙 (TopCat.of Complex)) = _
      exact CategoryTheory.Functor.map_id _ _
    -- The chain-homotopy identity gives the primitive itself, not just a
    -- vanishing abstract cohomology group. No finiteness of singular chains is used.
    have hh := congrArg (fun t : C.X 1 ⟶ C.X 1 => t ≫ a) (h.comm 1)
    rw [dNext_nat, prevD_eq _ (show (ComplexShape.down Nat).Rel 2 1 from rfl)] at hh
    have hh' : a = C.d 1 0 ≫ h.hom 0 1 ≫ a := by
      have hh2 : f.f 1 ≫ a = (C.d 1 0 ≫ h.hom 0 1 ≫ a +
          h.hom 1 2 ≫ C.d 2 1 ≫ a) + g.f 1 ≫ a := by
        simpa only [Preadditive.add_comp, Category.assoc] using hh
      rw [ha, hg] at hh2
      simpa [hf, C, T] using hh2
    refine ⟨ev 0 (h.hom 0 1 ≫ a), ?_⟩
    intro s
    rw [← hd, ← hh']
    exact congrFun (hev 1 c) s
  exact primitive

#print axioms complexPrimitive
