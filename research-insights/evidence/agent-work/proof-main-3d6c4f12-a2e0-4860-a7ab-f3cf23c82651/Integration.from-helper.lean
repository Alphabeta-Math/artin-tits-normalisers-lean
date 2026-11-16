import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option autoImplicit false
/-
Research insight 02, numbered argument 4, and its immediate dependency
mayer-vietoris:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions

The report uses classical open-cover Mayer--Vietoris.  This implementation
supplies its chain-level small-simplices input by subdivision, then identifies
the signed cokernel using a simplicial pushout.  Openness is used by the
Lebesgue-number/subdivision comparison.  The pushout identification itself
works for arbitrary subsets.  These steps preserve ordinary degree zero.

External proof port: Joël Riou's excision repository, revision
582239cb501207d0bfb089935a7c2d2068f753d1, Apache-2.0 as stated in every reused
source header.  Upstream's tree has no top-level LICENSE; this license record
uses those explicit source notices.  The 23 transitive source modules used by
Excision.SmallSimplices are included below, with their original copyright
headers and source URLs.  This is external code, not an authored internal proof.

Port adaptations for concatenation under the prescribed imports:
* module/import/public-section directives are replaced by local sections;
* each source section enables its original implicit-binder convention;
* Limits.Sigma.desc, root chain Homotopy, and Equiv.Perm.sign_one are qualified
  to resolve collisions introduced by the wider pinned import environment;
* affine hSd uses an explicit Nat argument and match, preserving its two
  defining equations.
The helper proofs and the final endpoint are kernel checked at the task's
mathlib revision, rather than upstream's different mathlib dependency.
These are elaboration adaptations; no mathematical literature correction is
invoked.  In particular, the final comparison includes n = 0 and empty
intersections without additional hypotheses.
-/
set_option maxHeartbeats 0

section
set_option autoImplicit true
-- Excision.Fin.Prod
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/Fin/Prod.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/

@[to_additive]
public lemma Fin.prod_univ_eq_prod_of_le
    {α : Type*} [CommMonoid α] {n : ℕ} (f : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    ∏ i, f i = (∏ (i : Fin k), f (i.castLE hk)) *
      ∏ (i : Fin n) with k ≤ i.val, f i := by
  let s : Finset (Fin n) := { i | k ≤ i.val }
  have : sᶜ = ({ i | i.val < k } : Finset (Fin n)) := by aesop
  rw [← s.prod_compl_mul_prod, this]
  congr 1
  apply Finset.prod_bij' (fun i hi ↦ ⟨i.val, by simpa using hi⟩)
    (fun i hi ↦ i.castLE hk)
  all_goals simp

end -- Excision.Fin.Prod

section
set_option autoImplicit true
-- Excision.Perm.EquivSucc
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/Perm/EquivSucc.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# Permutations

-/

-- #43168 (merged)



/-
@[simp]
lemma Fin.succAbove_le_iff {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    p.succAbove i ≤ p ↔ i.castSucc < p := by
  by_cases! hp : i.castSucc < p
  · rw [succAbove_of_castSucc_lt _ _ hp]
    have := hp.le
    tauto
  · rw [succAbove_of_le_castSucc _ _ hp, castSucc_lt_iff_succ_le]

namespace Equiv.Perm

variable {n : ℕ}

/-- Given `i : Fin (n + 2)` and `σ : Perm (Fin (n + 1)`, this is the permutation
of `Fin (n + 2)` which sends `0` to `i` and `j.succ` to `i.succAbove (σ j)`. -/
noncomputable def decomposeFin'Symm (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    Perm (Fin (n + 2)) :=
  Equiv.ofBijective
    (Fin.cases i (Fin.succAbove i ∘ σ)) (by
      rw [Nat.bijective_iff_injective_and_card]
      refine ⟨fun j k h ↦ ?_, rfl⟩
      obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ <;>
        obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_eq_succ <;> aesop)

@[simp]
lemma decomposeFin'Symm_zero (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    decomposeFin'Symm i σ 0 = i := rfl

@[simp]
lemma decomposeFin'Symm_succ (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    decomposeFin'Symm i σ j.succ = i.succAbove (σ j) := rfl

@[simp]
lemma decomposeFin'Symm_symm_eq_zero (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    (decomposeFin'Symm i σ).symm i = 0 :=
  (decomposeFin'Symm i σ).injective (by simp)

@[simp]
lemma decomposeFin'Symm_symm_succAbove
    (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (decomposeFin'Symm i σ).symm (i.succAbove (σ j)) = j.succ :=
  (decomposeFin'Symm i σ).injective (by simp)

variable (n) in
lemma decomposeFin'Symm_uncurry_bijective :
    Function.Bijective (decomposeFin'Symm (n := n)).uncurry := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun ⟨i, σ⟩ ⟨i', σ'⟩ h ↦ ?_, ?_⟩
  · obtain rfl : i = i' := by simpa using DFunLike.congr_fun h 0
    obtain rfl : σ = σ' := by
      ext j : 1
      simpa using DFunLike.congr_fun h j.succ
    rfl
  · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      Nat.factorial_succ (n + 1)]

/-- A bijection between `Perm (Fin (n + 2))` and `Fin (n + 2) × Perm (Fin (n + 1))`.
See `decomposeFin'Symm` for the definition of the inverse map. -/
noncomputable def decomposeFin' : Perm (Fin (n + 2)) ≃ Fin (n + 2) × Perm (Fin (n + 1)) :=
  (Equiv.ofBijective _ (decomposeFin'Symm_uncurry_bijective n)).symm

@[simp]
lemma decomposeFin'_symm (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    decomposeFin'.symm ⟨i, σ⟩ = decomposeFin'Symm i σ := rfl

@[simp]
lemma sign_decomposeFin'Symm (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    (decomposeFin'Symm i σ).sign = (-1) ^ i.val * σ.sign := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Fin.prod_univ_succ]
  congr
  · let S : Finset (Fin (n + 1)) := { x | i.succAbove (σ x) ≤ i }
    have : S = Finset.image σ.symm { x | x.castSucc < i } := by aesop
    have hS : S.card = i.val := by
      simp only [this, Finset.card_image_of_injective _ (Equiv.injective _)]
      exact Finset.card_eq_of_bijective (fun j hj ↦ ⟨j, by grind⟩) (by grind) (by grind) (by simp)
    trans ∏ j ∈ S, -1
    · simp only [Fin.Ioi_zero_eq_map, decomposeFin'Symm_zero, Finset.prod_map, Fin.coe_succEmb,
        decomposeFin'Symm_succ, ← S.prod_mul_prod_compl, Finset.prod_const]
      trans ((-1 : ℤˣ) ^ S.card) * 1
      · congr 1
        · trans ∏ i ∈ S, -1
          · refine Finset.prod_congr rfl (by grind [Fin.succAbove])
          · simp
        · rw [Finset.prod_eq_one]
          simp [S]
          grind [Fin.succAbove]
      · exact mul_one _
    · simp [hS]
  · simp [Equiv.Perm.sign_eq_prod_prod_Ioi]

end Equiv.Perm

-/

end -- Excision.Perm.EquivSucc

section
set_option autoImplicit true
-- Excision.ConvexSpace.AffineMap
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/ConvexSpace/AffineMap.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# Bundled affine maps between convex spaces

If `X` and `Y` are convex spaces (over `R`), we introduce the type
`ConvexSpace.AffineMap` of bundled affine maps from `X` to `Y`.

-/

-- #42126 (merged)



namespace Convexity

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

namespace ConvexSpace

@[fun_prop]
lemma isAffineMap_const {X Y : Type*} [ConvexSpace R X] [ConvexSpace R Y] (y : Y) :
    IsAffineMap R (fun (_ : X) ↦ y) where
  map_sConvexComb _ := by simp

/-
variable (R) in
/-- The type of (bundled) affine maps between two convex spaces. -/
protected structure AffineMap
    (X Y : Type*) [ConvexSpace R X] [ConvexSpace R Y] where
  /-- The underlying map of an affine map between convex spaces. -/
  toFun : X → Y
  isAffineMap_toFun : IsAffineMap R toFun := by fun_prop

namespace AffineMap

instance {X Y : Type*} [ConvexSpace R X] [ConvexSpace R Y] :
    FunLike (ConvexSpace.AffineMap R X Y) X Y where
  coe := ConvexSpace.AffineMap.toFun
  coe_injective := fun ⟨f, _⟩ ⟨g, _⟩ h ↦ by simpa

initialize_simps_projections ConvexSpace.AffineMap (toFun → apply)

@[ext]
lemma ext {X Y : Type*} [ConvexSpace R X] [ConvexSpace R Y]
    {f g : ConvexSpace.AffineMap R X Y} (h : (f : X → Y) = g) : f = g :=
  DFunLike.coe_injective h

@[fun_prop]
lemma isAffineMap
    {X Y : Type*} [ConvexSpace R X] [ConvexSpace R Y]
    (f : ConvexSpace.AffineMap R X Y) :
    IsAffineMap R f :=
  f.isAffineMap_toFun

/-- The identity map, as a bundled affine map of convex spaces. -/
@[simps, implicit_reducible]
def id (X : Type*) [ConvexSpace R X] :
    ConvexSpace.AffineMap R X X where
  toFun := _root_.id

/-- The composition of bundled affine maps between convex spaces. -/
@[simps, implicit_reducible]
def comp
    {X Y Z : Type*} [ConvexSpace R X] [ConvexSpace R Y] [ConvexSpace R Z]
    (g : ConvexSpace.AffineMap R Y Z) (f : ConvexSpace.AffineMap R X Y) :
    ConvexSpace.AffineMap R X Z where
  toFun := g ∘ f

@[simp]
lemma coe_comp
    {X Y Z : Type*} [ConvexSpace R X] [ConvexSpace R Y] [ConvexSpace R Z]
    (g : ConvexSpace.AffineMap R Y Z) (f : ConvexSpace.AffineMap R X Y) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp]
lemma id_comp
    {X Y : Type*} [ConvexSpace R X] [ConvexSpace R Y]
    (f : ConvexSpace.AffineMap R X Y) :
    (AffineMap.id _).comp f = f := rfl

@[simp]
lemma comp_id
    {X Y : Type*} [ConvexSpace R X] [ConvexSpace R Y]
    (f : ConvexSpace.AffineMap R X Y) :
    f.comp (.id _) = f := rfl

lemma assoc {X Y Z T : Type*}
    [ConvexSpace R X] [ConvexSpace R Y] [ConvexSpace R Z] [ConvexSpace R T]
    (f₁ : ConvexSpace.AffineMap R Z T) (f₂ : ConvexSpace.AffineMap R Y Z)
    (f₃ : ConvexSpace.AffineMap R X Y) :
    (f₁.comp f₂).comp f₃ = f₁.comp (f₂.comp f₃) :=
  rfl

/-- A constant map between convex spaces, as a bundled affine map. -/
@[simps, implicit_reducible]
def const {X Y : Type*} [ConvexSpace R X] [ConvexSpace R Y] (y : Y) :
    ConvexSpace.AffineMap R X Y where
  toFun _ := y

end AffineMap

-/

end ConvexSpace

end Convexity

end -- Excision.ConvexSpace.AffineMap

section
set_option autoImplicit true
-- Excision.Finsupp.Basic
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/Finsupp/Basic.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/



/-lemma Finsupp.sum_finsetSum
    {ι α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : ι → (α →₀ M)) (s : Finset ι) (g : α → M → N)
    (h₁ : ∀ a, g a 0 = 0)
    (h₂ : ∀ a m₁ m₂, g a (m₁ + m₂) = g a m₁ + g a m₂) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g :=
  map_sum (liftAddHom (fun a ↦ { toFun := g a, map_zero' := h₁ a, map_add' := h₂ a })) f s-/

lemma Finsupp.rec' {α M : Type*} [AddCommMonoid M]
    {motive : (α →₀ M) → Prop}
    (sum : ∀ (n : ℕ) (a : Fin n → α) (m : Fin n → M) (_ : Function.Injective a)
      (_ : ∀ a, m a ≠ 0),
      motive (∑ (i : Fin n), .single (a i) (m i)))
    (f : α →₀ M) :
    motive f := by
  convert sum f.support.card (fun i ↦ f.support.equivFin.symm i)
    (fun i ↦ f (f.support.equivFin.symm i))
      (Subtype.val_injective.comp f.support.equivFin.symm.injective) (by grind)
  ext j
  simp only [coe_finsetSum, Finset.sum_apply]
  by_cases hj : j ∈ f.support
  · rw [Finset.sum_eq_single (f.support.equivFin ⟨j, hj⟩) (fun k _ hk ↦ ?_) (by simp),
      Equiv.symm_apply_apply, single_eq_same]
    rw [single_apply_eq_zero]
    rintro rfl
    simp at hk
  · rw [notMem_support_iff] at hj
    rw [hj]
    refine (Finset.sum_eq_zero (fun i _ ↦ ?_)).symm
    rw [single_apply_eq_zero]
    intro hj'
    rwa [← hj']

end -- Excision.Finsupp.Basic

section
set_option autoImplicit true
-- Excision.Fin.Vec
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/Fin/Vec.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/





namespace Fin

variable {T : Type*}

lemma exists_vecCons₁ (f : Fin 1 → T) : ∃ (t : T), f = ![t] :=
  ⟨f 0, by ext i; fin_cases i; rfl⟩

lemma exists_vecCons₂ (f : Fin 2 → T) : ∃ (t₀ t₁ : T), f = ![t₀, t₁] :=
  ⟨f 0, f 1, by ext i; fin_cases i <;> rfl⟩

lemma exists_vecCons₃ (f : Fin 3 → T) : ∃ (t₀ t₁ t₂ : T), f = ![t₀, t₁, t₂] :=
  ⟨f 0, f 1, f 2, by ext i; fin_cases i <;> rfl⟩

end Fin

end -- Excision.Fin.Vec

section
set_option autoImplicit true
-- Excision.ConvexSpace.StdSimplex
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/ConvexSpace/StdSimplex.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# API for the standard simplex

-/



namespace Convexity

namespace StdSimplex

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

instance {M : Type*} [IsEmpty M] : IsEmpty (StdSimplex R M) where
  false x := by
    have hx : x.weights = 0 := by ext m; exfalso; exact IsEmpty.false m
    simpa [hx] using x.total

lemma eq_single_of_subsingleton
    {M : Type*} [Subsingleton M] (x : StdSimplex R M) (m : M) :
    x = .single m := by
  ext i
  obtain rfl := Subsingleton.elim m i
  simp only [weights_single, Finsupp.single_eq_same, ← x.total]
  rw [Finsupp.sum_eq_single _ ?_ (by simp)]
  intro i
  obtain rfl := Subsingleton.elim m i
  simp

instance {M : Type*} [Subsingleton M] :
    Subsingleton (StdSimplex R M) where
  allEq x y := by
    by_cases h : IsEmpty M
    · exfalso
      exact IsEmpty.false x
    · simp only [not_isEmpty_iff] at h
      simp [eq_single_of_subsingleton _ (Classical.arbitrary _)]

instance {M : Type*} [Nonempty M] :
    Nonempty (StdSimplex R M) :=
  ⟨.single (Classical.arbitrary _)⟩

@[elab_as_elim, induction_eliminator]
lemma rec' {M : Type*} {motive : StdSimplex R M → Prop}
    (sum : ∀ (n : ℕ) (w : Fin n → R) (m : Fin n → M) (_ : Function.Injective m)
      (hw₀ : ∀ i, 0 < w i) (hw : ∑ i, w i = 1),
      motive
        { weights := ∑ i, .single (m i) (w i)
          nonneg := Finset.sum_nonneg (fun i _ ↦ by simpa using (hw₀ i).le)
          total := by
            rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp)]
            simpa })
    (s : StdSimplex R M) : motive s := by
  induction s with
  | mk w hw₀ hw =>
    induction w using Finsupp.rec' with
    | sum n m a ha ha' =>
      refine sum n a m ha (fun i ↦ ?_) ?_
      · rw [lt_iff_le_and_ne']
        refine ⟨?_, ha' _⟩
        rw [Finsupp.le_def] at hw₀
        specialize hw₀ (m i)
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finsetSum,
          Finset.sum_apply] at hw₀
        rw [Finset.sum_eq_single i (fun j _ hj ↦ Finsupp.single_eq_of_ne' (ha.ne hj))
          (by simp)] at hw₀
        simpa using hw₀
      · rw [← hw, Finsupp.sum_finsetSum _ _ _ (by simp) (by simp)]
        simp

/-
@[simp]
lemma iConvexComb_single {M : Type*} (x : StdSimplex R M) :
    x.iConvexComb single = x := by
  aesop

@[ext]
lemma affineMap_ext {M : Type*} {Y : Type*} [ConvexSpace R Y]
    {f g : ConvexSpace.AffineMap R (StdSimplex R M) Y}
    (h : ∀ (i : M), f (.single i) = g (.single i)) : f = g := by
  ext x
  conv_lhs => rw [← iConvexComb_single x]
  conv_rhs => rw [← iConvexComb_single x]
  rw [f.isAffineMap.map_iConvexComb, g.isAffineMap.map_iConvexComb]
  aesop

/-- The (bundled) affine map `StdSimplex R M → StdSimplex R N` induced
by a map `f : M → N`. -/
noncomputable def affineMap {M N : Type*} (f : M → N) :
    ConvexSpace.AffineMap R (StdSimplex R M) (StdSimplex R N) where
  toFun := map f

@[simp]
lemma coe_affineMap {M N : Type*} (f : M → N) :
    ⇑(affineMap (R := R) f) = map f := rfl

@[simp]
lemma affineMap_id (M : Type*) :
    affineMap (R := R) (id : M → M) = .id _ := by
  aesop -/

lemma mem_range_affineMap {M N : Type*} (s : StdSimplex R N) (f : M → N)
    (hf : ∀ (n : N), s.weights n ≠ 0 → n ∈ Set.range f) :
    s ∈ Set.range (StdSimplex.affineMap f) := by
  induction s using rec' with
  | sum n w p hp hw₀ hw =>
    have (i : Fin n) : ∃ (m : M), f m = p i :=
      hf _ (by
        dsimp
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by
          rw [Finsupp.single_apply_eq_zero]
          exact fun h ↦ (hj (hp h.symm)).elim) (by simp), Finsupp.single_eq_same]
        exact (hw₀ i).ne')
    choose m hm using this
    refine ⟨{
      weights := ∑ (i : Fin n), .single (m i) (w i)
      nonneg := Finset.sum_nonneg (fun i ↦ by simpa using (hw₀ i).le)
      total := by
        rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp)]
        simpa}, ?_⟩
    ext x
    simp only [coe_affineMap, weights_map, Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hx : x ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hx
      nth_rw 2 [Finset.sum_eq_single i]
      · simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_eq_same]
        rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp)]
        simp only [hm, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply,
          Finsupp.sum_single_index]
        rw [Finset.sum_eq_single i
          (fun j _ hj ↦ Finsupp.single_eq_of_ne (hp.ne hj.symm)) (by simp), Finsupp.single_eq_same]
      · intro j _ hj
        exact Finsupp.single_eq_of_ne (fun h ↦ hj (hp h.symm))
      · simp
    · rw [Finsupp.mapDomain_of_notMem_image_support,
        Finset.sum_eq_zero (fun _ _ ↦ Finsupp.single_eq_of_ne (by grind))]
      simp only [Set.mem_image, SetLike.mem_coe, Finsupp.mem_support_iff, Finsupp.coe_finsetSum,
        Finset.sum_apply, ne_eq, not_exists, not_and]
      intro x hx' rfl
      apply hx'
      rw [Finset.sum_eq_zero]
      intro i _
      apply Finsupp.single_eq_of_ne
      rintro rfl
      simp [← hm] at hx

@[simp]
lemma sConvexComb_map_iConvexComb {M : Type*} {Y : Type*} [ConvexSpace R Y] (f : M → Y)
    (s : StdSimplex R (StdSimplex R M)) :
    sConvexComb (map (fun s ↦ iConvexComb s f) s) = iConvexComb (sConvexComb s) f :=
  calc
    _ = iConvexComb s fun s ↦ sConvexComb (map f s) := sConvexComb_map _ _
    _ = sConvexComb (map f (sConvexComb s)) := by
        rw [StdSimplex.map_sConvexComb, sConvexComb_sConvexComb, sConvexComb_map,
          iConvexComb_map]

/-
/-- Constructor for (bundled) affine maps from a standard simplex to a convex space. -/
noncomputable def affineMapMk {M : Type*} {Y : Type*} [ConvexSpace R Y] (f : M → Y) :
    ConvexSpace.AffineMap R (StdSimplex R M) Y where
  toFun s := iConvexComb s f
  isAffineMap_toFun.map_sConvexComb s := by simp

lemma affineMapMk_apply {M : Type*} {Y : Type*} [ConvexSpace R Y] (f : M → Y)
    (s : StdSimplex R M) :
    affineMapMk (R := R) f s = iConvexComb s f := rfl

@[simp]
lemma affineMapMk_single {M : Type*} {Y : Type*} [ConvexSpace R Y] (f : M → Y) (m : M) :
    affineMapMk (R := R) f (.single m) = f m := by
  simp [affineMapMk_apply]

lemma affineMapMk_surjective {M : Type*} {Y : Type*} [ConvexSpace R Y]
    (s : ConvexSpace.AffineMap R (StdSimplex R M) Y) :
    ∃ (f : M → Y), affineMapMk f = s :=
  ⟨fun i ↦ s (single i), by ext; simp [affineMapMk_apply]⟩

lemma comp_affineMapMk {M : Type*} {Y Z : Type*} [ConvexSpace R Y] [ConvexSpace R Z]
    (f : ConvexSpace.AffineMap R Y Z) (g : M → Y) :
    f.comp (affineMapMk g) = affineMapMk (f ∘ g) := by
  aesop

lemma affineMapMk_apply_eq_sum
    {M : Type*} [Fintype M] {E : Type*} [AddCommMonoid E] [Module R E] [ConvexSpace R E]
    [IsModuleConvexSpace R E]
    (f : M → E) (s : StdSimplex R M) :
    affineMapMk (R := R) f s = ∑ (m : M), s.weights m • f m := by
  rw [affineMapMk_apply, iConvexComb_eq_sum,
    Finsupp.sum_fintype _ _ (by simp)]-/

/-
/-- In the standard simplex with vertices `M`, this is the isobarycenter of
a nonempty finite subset `S` of `M`. -/
@[simps]
noncomputable def subIsobarycenter
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Type*} (S : Finset M) (hS : S.Nonempty) : StdSimplex K M where
  weights := S.sum (fun m ↦ .single m S.card⁻¹)
  nonneg := Finset.sum_nonneg (by simp)
  total := by
    rw [← Finsupp.sum_finsetSum_index (by simp) (by simp)]
    simpa using IsUnit.mul_inv_cancel (Ne.isUnit (by simpa [← Finset.nonempty_iff_ne_empty]))

lemma subIsobarycenter_weights_apply_eq_zero
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Type*} (S : Finset M) (hS : S.Nonempty) (m : M) (hm : m ∉ S) :
    (subIsobarycenter (K := K) S hS).weights m = 0 := by
  simp only [weights_subIsobarycenter, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_zero]
  intro x hx
  rw [Finsupp.single_apply_eq_zero]
  rintro rfl
  exact (hm hx).elim

@[simp]
lemma subIsobarycenter_singleton
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Type*} (m : M) :
    subIsobarycenter (K := K) {m} (by simp) = .single m := by
  aesop-/

lemma map_subBarycenter_of_injective
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
    {M N : Type*} [DecidableEq N] (S : Finset M) (hS : S.Nonempty)
    (f : M → N) (hf : Function.Injective f) :
    map f (subBarycenter (K := K) S hS) =
      subBarycenter (Finset.image f S) (by simpa) := by
  -- there must be a better proof
  ext n
  simp only [weights_map, weights_subBarycenter, Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases! hn : ∃ (m : M) (hm : m ∈ S), f m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [Finsupp.mapDomain_apply_of_injective hf, Finset.sum_image hf.injOn,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    congr
    ext x
    by_cases hx : m = x
    · subst hx
      simp [Finset.card_image_of_injective S hf]
    · rw [Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne
        (fun h ↦ hx (hf h))]
  · rw [Finsupp.mapDomain_of_notMem_image_support,
      Finset.sum_eq_zero]
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      rw [Finsupp.single_apply_eq_zero]
      intro h
      exact (hn x hx h.symm).elim
    · simp only [Set.mem_image, SetLike.mem_coe, Finsupp.mem_support_iff, Finsupp.coe_finsetSum,
        Finset.sum_apply, ne_eq, not_exists, not_and]
      by_contra!
      obtain ⟨m, hm, rfl⟩ := this
      replace hn : m ∉ S := fun h ↦ by simpa using hn _ h
      apply hm
      rw [Finset.sum_eq_zero]
      intro x hx
      rw [Finsupp.single_apply_eq_zero]
      rintro rfl
      tauto

/-
/-- The isobarycenter of the standard simplex. -/
noncomputable abbrev isobarycenter
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Type*} [Nonempty M] [Fintype M] : StdSimplex K M :=
  subIsobarycenter .univ (by simp)

lemma isobarycenter_of_unique
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Type*} [Unique M] :
    isobarycenter (K := K) (M := M) = .single default := by
  subsingleton

@[simp]
lemma isobarycenter_fin_one
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K] :
    isobarycenter (K := K) (M := Fin 1) = .single 0 :=
  isobarycenter_of_unique
-/

end StdSimplex

namespace ConvexSpace.AffineMap

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {Y : Type*} [ConvexSpace K Y] {Z : Type*} [ConvexSpace K Z]

section

variable {M : Type*} (f : ConvexSpace.AffineMap K (StdSimplex K M) Y)

/-- Given an affine map from the standard simplex with vertices `M` and
a nonempty finite subset `S` of `M`, this is the image of the isobarycenter
of the face of the standard simplex corresponding to `S`. -/
noncomputable def subBarycenter (S : Finset M) (hS : S.Nonempty) : Y :=
  f (.subBarycenter S hS)

@[simp]
lemma subBarycenter_single (m : M) :
    f.subBarycenter {m} (by simp) = f (.single m) := by
  simp [subBarycenter]

lemma subBarycenter_comp_of_injective
    [DecidableEq M] {N : Type*} (S : Finset N) (hS : S.Nonempty)
    (g : N → M) (hg : Function.Injective g) :
    (f.comp (StdSimplex.affineMap (R := K) g)).subBarycenter S hS =
      f.subBarycenter (Finset.image g S) (by simpa) := by
  simp [subBarycenter, StdSimplex.map_subBarycenter_of_injective _ _ _ hg]

/-- The image of the isobarycenter of the standard simplex by an affine map. -/
noncomputable abbrev barycenter [Nonempty M] [Fintype M] : Y := f .barycenter

end

@[simp]
lemma barycenter_fin_one (f : ConvexSpace.AffineMap K (StdSimplex K (Fin 1)) Y) :
    f.barycenter = f (.single 0) := by
  simp [barycenter]

lemma subBarycenter_mk_comp_of_injective {M N : Type*} [DecidableEq N]
    (f : N → Y) (S : Finset M) (hS : S.Nonempty) (g : M → N)
    (hg : Function.Injective g) :
    (StdSimplex.affineMapMk (R := K) (f ∘ g)).subBarycenter S hS =
      (StdSimplex.affineMapMk (R := K) f).subBarycenter (Finset.image g S)
        (by simpa) := by
  rw [← subBarycenter_comp_of_injective _ _ hS _ hg]
  congr
  aesop

section

variable {n : ℕ}

/-- Given an affine map `f` from the standard simplex of dimension `n - 1`,
a permutation `σ` of `Fin n` and `i : Fin n`, this is the image by `f`
of the isobarycenter of the face of the standard simplex corresponding
to `{ x : Fin n | i ≤ σ⁻¹ x}` (i.e. `{σ i, σ (i + 1), ..., σ (n - 1)}`). -/
noncomputable def sdVertex
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : Y :=
  f.subBarycenter { x : Fin n | i ≤ σ⁻¹ x} ⟨σ i, by simp⟩

lemma sdVertex_def (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    f.sdVertex σ i = f.subBarycenter { x : Fin n | i ≤ σ⁻¹ x } ⟨σ i, by simp⟩ :=
  rfl

@[simp]
lemma sdVertex_zero
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin (n + 1))) Y)
    (σ : Equiv.Perm (Fin (n + 1))) :
    f.sdVertex σ 0 = f.barycenter := by
  simp [sdVertex_def, subBarycenter]

@[simp]
lemma sdVertex_last
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin (n + 1))) Y)
    (σ : Equiv.Perm (Fin (n + 1))) :
    f.sdVertex σ (Fin.last n) = f (.single (σ (Fin.last n))) := by
  have : ({ x | σ.symm x = Fin.last n } : Finset _) = {σ (Fin.last n)} := by
    ext
    simp [Equiv.symm_apply_eq]
  simp [sdVertex_def, this]

@[simp]
lemma sdVertex_mk_one (y : Y) (σ : Equiv.Perm (Fin 1)) :
    (StdSimplex.affineMapMk (R := K) ![y]).sdVertex σ = ![y] := by
  ext
  simp [sdVertex_def]

/-- Given an affine map `f` from the standard simplex of dimension `n` to `Y` and
a permutation `σ` of `Fin n`, this is the subdivision of `f` corresponding to `σ`:
this is again an affine map from the standard simplex of dimension `n`, and the
images of the vertices are given by `f.sdVertex σ : Fin n → Y` -/
noncomputable abbrev sd
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y) (σ : Equiv.Perm (Fin n)) :
    ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y :=
  StdSimplex.affineMapMk (f.sdVertex σ)

@[simp]
lemma sd_eq_self
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin 1)) Y) (σ : Equiv.Perm (Fin 1)) :
    f.sd σ = f := by
  obtain ⟨f, rfl⟩ := StdSimplex.affineMapMk_surjective f
  obtain ⟨s, rfl⟩ := Fin.exists_vecCons₁ f
  simp [sd]

/-- The composition `sd (σ 0) ∘ ... ∘ sd (σ (k - 1))` of `k` subdivision
operators `sd` on affine maps from the standard simplex to
a convex space `Y`, where `σ : Fin k → Equiv.Perm (Fin n)` is
a family of permutations. -/
@[no_expose]
noncomputable def sdIter (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y) {k : ℕ}
    (σ : Fin k → Equiv.Perm (Fin n)) :
    ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y := by
  induction k generalizing f with
  | zero => exact f
  | succ k hk => exact (hk f (σ ∘ Fin.succ)).sd (σ 0)

@[simp]
lemma sdIter_zero
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Fin 0 → Equiv.Perm (Fin n)) :
    f.sdIter σ = f := by
  rfl

lemma sdIter_succ
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y) {k : ℕ}
    (σ : Fin (k + 1) → Equiv.Perm (Fin n)) :
    f.sdIter σ = (f.sdIter (σ ∘ Fin.succ)).sd (σ 0) := by
  rfl

lemma sdIter_succ'
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y) {k : ℕ}
    (σ : Fin (k + 1) → Equiv.Perm (Fin n)) :
    f.sdIter σ = (f.sd (σ (Fin.last _))).sdIter (σ ∘ Fin.castSucc) := by
  induction k generalizing f with
  | zero => simp [sdIter_succ]
  | succ k hk =>
    rw [sdIter_succ]
    nth_rw 2 [sdIter_succ]
    congr 1
    rw [hk]
    rfl

@[simp]
lemma sdIter_one
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Fin 1 → Equiv.Perm (Fin n)) :
    f.sdIter σ = f.sd (σ 0) := by
  rfl

variable (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
  (σ : Equiv.Perm (Fin n))
  (g : ConvexSpace.AffineMap K Y Z)

lemma comp_sd (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Equiv.Perm (Fin n)) (g : ConvexSpace.AffineMap K Y Z) :
    g.comp (f.sd σ) = (g.comp f).sd σ := by
  rw [StdSimplex.comp_affineMapMk]
  rfl

lemma comp_sdIter (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    {k : ℕ} (σ : Fin k → Equiv.Perm (Fin n))
    (g : ConvexSpace.AffineMap K Y Z) :
    g.comp (f.sdIter σ) = (g.comp f).sdIter σ := by
  induction k with
  | zero => simp
  | succ k hk => simp [sdIter_succ, comp_sd, hk]

section

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] [ConvexSpace R Y]
  (f : ConvexSpace.AffineMap R (StdSimplex R (Fin (n + 2))) Y) (i : Fin (n + 2))

/-- A face of an affine map from the standard simplex. -/
noncomputable def δ : ConvexSpace.AffineMap R (StdSimplex R (Fin (n + 1))) Y :=
  f.comp (StdSimplex.affineMap i.succAbove)

lemma δ_def : f.δ i = f.comp (StdSimplex.affineMap i.succAbove) := rfl

@[simp]
lemma δ_single (j : Fin (n + 1)) :
    (f.δ i) (.single j) = f (.single (i.succAbove j)) := by
  simp [δ_def]

end

open Equiv.Perm in
lemma sd_δ
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin (n + 2))) Y)
    (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 1))) :
    (f.δ i).sd σ = (f.sd (decomposeFin'Symm i σ)).δ 0 := by
  ext j
  simp only [δ_single, Fin.zero_succAbove, StdSimplex.affineMapMk_single,
    sdVertex_def, f.δ_def]
  rw [f.subBarycenter_comp_of_injective _ ⟨σ j, by simp⟩ _
    Fin.succAbove_right_injective]
  congr
  ext k
  simp only [coe_inv, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨k, rfl⟩ := σ.surjective k
    simpa using hk
  · obtain ⟨k, rfl⟩ := (decomposeFin'Symm i σ).surjective k
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (by grind)
    simpa using h

open Equiv.Perm in
lemma exists_sdIter_δ_eq
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin (n + 2))) Y)
    (i : Fin (n + 2)) {k : ℕ} (σ : Fin k → Equiv.Perm (Fin (n + 1))) :
    ∃ (σ' : Fin k → Equiv.Perm (Fin (n + 2))) (i' : Fin (n + 2)), (f.δ i).sdIter σ =
      (f.sdIter σ').δ i' := by
  induction k generalizing n with
  | zero => simp
  | succ k hk =>
    obtain ⟨σ', i', h⟩ := hk (f.sd (decomposeFin'Symm i (σ (Fin.last k)))) 0 (σ ∘ Fin.castSucc)
    refine ⟨Fin.lastCases (decomposeFin'Symm i (σ (Fin.last k))) σ', i', ?_⟩
    rw [sdIter_succ', sd_δ, h, sdIter_succ', Fin.lastCases_last]
    congr
    aesop

end

end ConvexSpace.AffineMap

end Convexity

end -- Excision.ConvexSpace.StdSimplex

section
set_option autoImplicit true
-- Excision.SimplexCategory.Basic
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SimplexCategory/Basic.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# Lemmas about the simplex category

-/

/-


namespace SimplexCategory

lemma δ_apply {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    SimplexCategory.δ i j = Fin.succAbove i j := rfl

lemma σ_apply {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    SimplexCategory.σ i j = Fin.predAbove i j := rfl

end SimplexCategory
-/

end -- Excision.SimplexCategory.Basic

section
set_option autoImplicit true
-- Excision.Preadditive.HasZeroObject
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/Preadditive/HasZeroObject.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/



open CategoryTheory Limits

-- #43173 (merged)

/-
lemma CategoryTheory.Preadditive.hasZeroObject_of_hasCoproduct (C : Type*) [Category* C]
    [Preadditive C]
    [HasCoproduct (PEmpty.elim : PEmpty.{w + 1} → C)] :
    HasZeroObject C :=
  ⟨∐ (PEmpty.elim : PEmpty.{w + 1} → C), by
    rw [IsZero.iff_id_eq_zero]
    cat_disch⟩
-/

end -- Excision.Preadditive.HasZeroObject

section
set_option autoImplicit true
-- Excision.ConvexSpace.ToSSet
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/ConvexSpace/ToSSet.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# Affine simplices in the singular simplicial set of a convex space

-/

-- #43528, #43524

universe w u



open CategoryTheory Limits Simplicial

namespace Convexity

variable {R : Type u} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

namespace ConvexSpace

variable (Y Z : Type w) [ConvexSpace R Y] [ConvexSpace R Z]

/-variable {Y} in
/-- The cone of an affine map from the standard simplex. -/
noncomputable def AffineMap.cone
    {n : ℕ} (s : ConvexSpace.AffineMap R (StdSimplex R (Fin n)) Y) (y : Y) :
    ConvexSpace.AffineMap R (StdSimplex R (Fin (n + 1))) Y :=
  StdSimplex.affineMapMk (Fin.cases y (fun i ↦ s (.single i)))

variable {Y} in
lemma AffineMap.cone_def
    {n : ℕ} (s : ConvexSpace.AffineMap R (StdSimplex R (Fin n)) Y) (y : Y) :
    s.cone y = StdSimplex.affineMapMk (Fin.cases y (fun i ↦ s (.single i))) := rfl

variable {Y} in
@[simp]
lemma AffineMap.cone_single_zero
    {n : ℕ} (s : ConvexSpace.AffineMap R (StdSimplex R (Fin n)) Y) (y : Y) :
    s.cone y (.single 0) = y := by
  simp [cone_def]

variable {Y} in
@[simp]
lemma AffineMap.cone_single_succ
    {n : ℕ} (s : ConvexSpace.AffineMap R (StdSimplex R (Fin n)) Y) (y : Y)
    (j : Fin n) :
    s.cone y (.single j.succ) = s (.single j) := by
  simp [cone_def]

@[simp]
lemma AffineMap.cone_mk₁ (y y₀ : Y) :
    (StdSimplex.affineMapMk (R := R) ![y₀]).cone y =
      StdSimplex.affineMapMk ![y, y₀] := by
  rw [cone_def]
  congr
  ext i
  fin_cases i <;> aesop

@[simp]
lemma AffineMap.cone_mk₂ (y y₀ y₁ : Y) :
    (StdSimplex.affineMapMk (R := R) ![y₀, y₁]).cone y =
      StdSimplex.affineMapMk ![y, y₀, y₁] := by
  rw [cone_def]
  congr
  ext i
  fin_cases i <;> aesop-/

lemma AffineMap.comp_cone {n : ℕ} (φ : ConvexSpace.AffineMap R Y Z)
    (ψ : ConvexSpace.AffineMap R (StdSimplex R (Fin (n + 1))) Y) (y : Y) :
    (φ.comp ψ).cone (φ y) = φ.comp (ψ.cone y) := by
  ext i
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp

/-variable (R) in
/-- Given a convex space `Y`, this is the simplicial set whose `n`-simplices are
affine maps from the `n`-dimensional standard simplex to `Y`. -/
@[simps -isSimp]
noncomputable abbrev toSSet : SSet where
  obj n := ConvexSpace.AffineMap R (StdSimplex R (Fin (n.unop.len + 1))) Y
  map f := ↾fun g ↦ g.comp (StdSimplex.affineMap f.unop)
  map_comp _ _ := by
    ext
    dsimp
    rw [← StdSimplex.map_comp]
    rfl

variable {Y Z} in
/-- The morphism `toSSet R Y ⟶ toSSet R Z` of simplicial sets of
affine simplices that is induced by an affine map from `Y` to `Z`. -/
@[simps]
noncomputable def AffineMap.toSSetMap (φ : ConvexSpace.AffineMap R Y Z) :
    toSSet R Y ⟶ toSSet R Z where
  app n := ↾fun g ↦ φ.comp g-/

section

variable {Y}

attribute [local simp] SimplicialObject.δ_def SimplexCategory.δ_apply

/-@[simp]
lemma toSSet.δ_zero_affineMapMk₂ (y₀ y₁ : Y) :
    (toSSet R Y).δ 0 (StdSimplex.affineMapMk ![y₀, y₁]) =
      StdSimplex.affineMapMk ![y₁] := by
  ext i; fin_cases i; simp

@[simp high]
lemma toSSet.δ_one_affineMapMk₂ (y₀ y₁ : Y) :
    (toSSet R Y).δ 1 (StdSimplex.affineMapMk ![y₀, y₁]) =
      StdSimplex.affineMapMk ![y₀] := by
  ext i; fin_cases i; simp

@[simp]
lemma toSSet.δ_zero_affineMapMk₃ (y₀ y₁ y₂ : Y) :
    (toSSet R Y).δ 0 (StdSimplex.affineMapMk ![y₀, y₁, y₂]) =
      StdSimplex.affineMapMk ![y₁, y₂] := by
  ext i; fin_cases i <;> simp

@[simp]
lemma toSSet.δ_one_affineMapMk₃ (y₀ y₁ y₂ : Y) :
    (toSSet R Y).δ 1 (StdSimplex.affineMapMk ![y₀, y₁, y₂]) =
      StdSimplex.affineMapMk ![y₀, y₂] := by
  ext i; fin_cases i <;> simp

@[simp]
lemma toSSet.δ_two_affineMapMk₃ (y₀ y₁ y₂ : Y) :
    (toSSet R Y).δ 2 (StdSimplex.affineMapMk ![y₀, y₁, y₂]) =
      StdSimplex.affineMapMk ![y₀, y₁] := by
  ext i; fin_cases i <;> simp [Fin.succAbove]-/

/-@[simp]
lemma toSSet.δ_zero (y : Y) {n : ℕ} (s : ConvexSpace.AffineMap R (StdSimplex R (Fin (n + 1))) Y) :
    (toSSet R Y).δ 0 (s.cone y) = s := by
  ext
  simp [SimplicialObject.δ_def, SimplexCategory.δ_apply,
    AffineMap.cone_def, StdSimplex.affineMapMk_apply]

lemma toSSet.δ_affineMapMk {n : ℕ} (s : Fin (n + 2) → Y)
    (i : Fin (n + 2)) :
    (toSSet R Y).δ i (StdSimplex.affineMapMk s) = StdSimplex.affineMapMk (s ∘ i.succAbove) := by
  aesop-/

end

/-variable (R) in
/-- Given a convex space `Y`, this is the augmented simplicial set
whose `n`-simplices are affine maps from the `n`-dimensional standard simplex to `Y`. -/
noncomputable abbrev toSSetAugmented : SSet.Augmented where
  left := toSSet R Y
  right := PUnit
  hom.app _ := ↾fun _ ↦ .unit-/

/-attribute [local simp] SimplicialObject.δ_def SimplexCategory.δ_apply
  SimplicialObject.σ_def SimplexCategory.σ_apply AffineMap.cone_def
  StdSimplex.affineMapMk_apply in
variable {Y} in
/-- Given a convex space `Y` (over a semiring `R`) and `y : Y`, this is an extra degeneracy
for `ConvexSpace.toSSetAugmented R Y`. In degree `0`, it is given by `[y]`, and otherwise
it sends a `n`-simplex `[y₀, ..., yₙ]` to `[y, y₀, ..., yₙ]`, where affine maps
from the standard `n`-simplex to `Y` are identified to tuples `[y₀, ..., yₙ]` given
by the images of the vertices. -/
@[simps]
noncomputable def toSSet.extraDegeneracy (y : Y) :
    (toSSetAugmented R Y).ExtraDegeneracy where
  s' := ↾fun _ ↦ .const y
  s n := ↾fun f ↦ f.cone y
  s₀_comp_δ₁ := by ext _ i; fin_cases i; simp
  s_comp_δ _ _ := by ext _ j; obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ <;> simp
  s_comp_σ _ _ := by ext _ j; obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ <;> simp

variable {Y Z} {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{max u w} C]

/-- Given a convex space `Y`, `y : Y` and `n : ℕ`, this is the morphism from
affine `n`-chains (with coefficients in `M`) to affine `n + 1`-chains which
sends a simplex `[y₀, ..., yₙ]` to `[y, y₀, ..., yₙ]`. -/
noncomputable def toSSet.cone (y : Y) (M : C) (n : ℕ) :
    ((toSSet R Y).chainComplex M).X n ⟶
      ((toSSet R Y).chainComplex M).X (n + 1) :=
  ((extraDegeneracy y).map (sigmaConst.obj M)).s n

@[simp]
lemma toSSet.d_comp_cone_add_cone_comp_d (y : Y) (M : C) {n : ℕ} :
    ((toSSet R Y).chainComplex M).d (n + 1) n ≫ toSSet.cone y M n +
    toSSet.cone y M (n + 1) ≫ ((toSSet R Y).chainComplex M).d (n + 2) (n + 1) = 𝟙 _ := by
  have := Preadditive.hasZeroObject_of_hasCoproduct C
  have := (((extraDegeneracy (R := R) y).map
    (sigmaConst.obj M)).homotopyEquiv.homotopyHomInvId.symm.comm (n + 1)).symm
  rw [_root_.Homotopy.prevD_chainComplex, _root_.Homotopy.dNext_succ_chainComplex] at this
  simpa [-AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq,
    SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv] using! this

lemma toSSet.d_comp_cone_eq_sub (y : Y) (M : C) {n : ℕ} :
    ((toSSet R Y).chainComplex M).d (n + 1) n ≫ toSSet.cone y M n =
    𝟙 _ - toSSet.cone y M (n + 1) ≫ ((toSSet R Y).chainComplex M).d (n + 2) (n + 1) := by
  rw [← d_comp_cone_add_cone_comp_d y]
  abel

lemma toSSet.cone_comp_d_eq_sub (y : Y) (M : C) {n : ℕ} :
    toSSet.cone y M (n + 1) ≫ ((toSSet R Y).chainComplex M).d (n + 2) (n + 1) =
    𝟙 _ - ((toSSet R Y).chainComplex M).d (n + 1) n ≫ toSSet.cone y M n := by
  rw [← d_comp_cone_add_cone_comp_d y]
  abel

@[reassoc (attr := simp)]
lemma toSSet.ι_cone
    (y : Y) (M : C) {n : ℕ} (s : ConvexSpace.AffineMap R (StdSimplex R (Fin (n + 1))) Y) :
    SSet.ιChainComplex _ s ≫ toSSet.cone (R := R) y M n =
      SSet.ιChainComplex _ (s.cone y) := by
  simp [cone, SimplicialObject.Augmented.ExtraDegeneracy.map, SSet.ιChainComplex]

@[reassoc]
lemma AffineMap.cone_naturality
    (φ : ConvexSpace.AffineMap R Y Z) (y : Y) (M : C) (n : ℕ) :
    (SSet.chainComplexMap φ.toSSetMap M).f n ≫ toSSet.cone (φ y) M n =
    toSSet.cone y M n ≫ (SSet.chainComplexMap φ.toSSetMap M).f (n + 1) := by
  ext x
  simp [AffineMap.comp_cone]-/

end ConvexSpace

end Convexity

end -- Excision.ConvexSpace.ToSSet

section
set_option autoImplicit true
-- Excision.ConvexSpace.Top
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/ConvexSpace/Top.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/



open CategoryTheory Convexity Opposite Simplicial

lemma TopCat.toSSet_map_app_toSSetObjEquiv_symm
    {Y Z : TopCat.{w}} (f : Y ⟶ Z) {n : ℕ}
    (x : C(StdSimplex ℝ (Fin (n + 1)), Y)) :
    (toSSet.map f).app (op ⦋n⦌) ((toSSetObjEquiv _ _).symm x) =
    (toSSetObjEquiv _ _).symm (f.hom.comp x) := rfl

/-namespace stdSimplex

@[fun_prop]
lemma continuous_apply {ι : Type*} [Fintype ι] (i : ι) :
    Continuous (fun (s : stdSimplex ℝ ι) ↦ s i) :=
  (_root_.continuous_apply i).comp continuous_subtype_val

lemma total {ι : Type*} [Fintype ι] (s : stdSimplex ℝ ι) :
    ∑ (i : ι), s i = 1 := s.2.2

lemma apply_nonneg {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) (i : ι) :
    0 ≤ x i :=
  x.2.1 i

@[simp]
lemma map_id {ι : Type*} [Fintype ι] :
    stdSimplex.map (S := ℝ) (id : ι → ι) = id := by
  aesop

end stdSimplex-/

namespace Convexity

/-- The inclusion of `StdSimplex ℝ α` to `α → ℝ`, as an affine map. -/
@[simps]
def StdSimplex.ι {α : Type*} :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ α) (α → ℝ) where
  toFun s := s.weights
  isAffineMap_toFun.map_sConvexComb s := by
    ext i
    induction s using StdSimplex.rec' with
    | sum n w m hw₀ hw =>
      dsimp
      simp only [weights_sConvexComb, Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, iConvexComb_eq_sum, weights_map, Finsupp.mapDomain_finsetSum,
        Finsupp.mapDomain_single]
      rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp [add_mul]),
        Finsupp.sum_finsetSum _ _ _ (by simp) (by simp [add_mul])]
      congr
      simp

@[fun_prop]
lemma StdSimplex.continuous_of_affineMap' {ι₁ ι₂ : Type*} [Finite ι₂]
    (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι₁) (StdSimplex ℝ ι₂)) :
    Continuous s := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι₂).continuous_iff]
  change Continuous (StdSimplex.ι.comp s)
  fun_prop

/-- The continuous map in `C(stdSimplex ℝ ι₁, stdSimplex ℝ ι₂)` that is given
by an affine map from `StdSimplex ℝ ι₁` to `StdSimplex ℝ ι₂`. -/
noncomputable def ConvexSpace.AffineMap.toContinuousMap
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι₁) (StdSimplex ℝ ι₂)) :
    C(StdSimplex ℝ ι₁, StdSimplex ℝ ι₂) where
  toFun := s


lemma ConvexSpace.AffineMap.toContinuousMap_comp
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι₂) (StdSimplex ℝ ι₃))
    (t : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι₁) (StdSimplex ℝ ι₂)) :
    (s.comp t).toContinuousMap = s.toContinuousMap.comp t.toContinuousMap := by
  ext
  simp [toContinuousMap]

@[simp]
lemma ConvexSpace.AffineMap.toContinuousMap_id
    (ι : Type*) [Fintype ι] :
    (ConvexSpace.AffineMap.id (StdSimplex ℝ ι)).toContinuousMap = .id _ := rfl

/-- The inclusion of affine maps into continuous maps between standard simplices,
as a morphism of simplicial sets. -/
noncomputable def StdSimplex.toSSetNatTrans (ι : Type*) [Fintype ι] :
    ConvexSpace.toSSet ℝ (StdSimplex ℝ ι) ⟶
      TopCat.toSSet.obj (.of (StdSimplex ℝ ι)) where
  app _ := ↾((TopCat.toSSetObjEquiv _ _).symm ∘ ConvexSpace.AffineMap.toContinuousMap)

@[simp]
lemma StdSimplex.toSSetNatTrans_app_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 1))) (StdSimplex ℝ ι)) :
    (StdSimplex.toSSetNatTrans ι).app (op ⦋n⦌) x =
      (TopCat.toSSetObjEquiv _ _).symm x.toContinuousMap := rfl

@[reassoc]
lemma StdSimplex.toSSetNatTrans_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    (StdSimplex.affineMap f).toSSetMap ≫ StdSimplex.toSSetNatTrans _ =
    StdSimplex.toSSetNatTrans _ ≫
      TopCat.toSSet.map (SimplexCategory.toTop₀.map f) := rfl

end Convexity

open Convexity

namespace TopCat

lemma δ_toSSetObjEquiv_symm {X : TopCat} {n : ℕ}
    (x : C(StdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    (toSSet.obj X).δ i ((toSSetObjEquiv _ _).symm x) =
    (toSSetObjEquiv _ _).symm (x.comp
      (Convexity.StdSimplex.affineMap i.succAbove).toContinuousMap) :=
  rfl

end TopCat

end -- Excision.ConvexSpace.Top

section
set_option autoImplicit true
-- Excision.ConvexSpace.Diameter
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/ConvexSpace/Diameter.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# Diameter of the subdivision of affine

-/



-- to be moved
lemma monotone_self_div_succ (a b : ℝ) (h : a ≤ b) (ha : 0 ≤ a := by positivity) :
    a / (a + 1) ≤ b / (b + 1) := by
  have (t : ℝ) (ht : t ≠ -1) : t / (t + 1) = 1 - 1 / (t + 1) := by
    grind
  rw [this a (by grind), this b (by grind), sub_le_sub_iff_left]
  exact one_div_le_one_div_of_le (by grind) (by simpa)

-- to be moved
lemma Finset.nonempty_compl_singleton {α : Type*} [Nontrivial α] [Fintype α]
    [DecidableEq α] (x : α) :
    Finset.Nonempty {x}ᶜ := by
  obtain ⟨y, h⟩ := exists_ne x
  exact ⟨y, by simpa⟩

namespace Convexity

variable {n : ℕ} {X E : Type*} [ConvexSpace ℝ X] [NormedAddCommGroup E]
  [ConvexSpace ℝ E]

lemma dist_convexComboPair [NormedSpace ℝ E] [IsModuleConvexSpace ℝ E]
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (a b : E) :
    dist a (convexCombPair s t hs ht hst a b) = t * dist a b := by
  have : convexCombPair s t hs ht hst a b - a = t • (b - a) := by
    obtain rfl : s = 1 - t := by grind
    simp [smul_sub, sub_smul]
    abel
  simp only [dist_eq_norm', this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

namespace ConvexSpace

namespace AffineMap

/-- The diameter of the range of an affine map to a normed real vector space. -/
noncomputable def diam (f : ConvexSpace.AffineMap ℝ X E) : ℝ :=
  Metric.diam (Set.range f)

lemma diam_nonneg (f : ConvexSpace.AffineMap ℝ X E) :
    0 ≤ f.diam :=
  Metric.diam_nonneg

variable [NormedSpace ℝ E] [IsModuleConvexSpace ℝ E]

/-lemma convex_range (f : ConvexSpace.AffineMap ℝ X E) :
    Convex ℝ (Set.range f) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb h
  exact ⟨convexCombPair a b ha hb h x y,
    by simp [f.isAffineMap.map_convexCombPair]⟩-/

variable (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 1))) E)

lemma range_subset_iff_of_convex {F : Set E} (hF : Convex ℝ F) :
    Set.range s ⊆ F ↔ ∀ i, s (.single i) ∈ F := by
  refine ⟨fun h i ↦ h (by simp), fun h ↦ ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨p, rfl⟩ := StdSimplex.affineMapMk_surjective s
  rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
  refine hF.sum_mem (by simp) ?_ (by simpa using h)
  have := x.total
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

lemma range_eq_convexHull :
    Set.range s = _root_.convexHull ℝ (Set.range (s ∘ StdSimplex.single)) := by
  refine subset_antisymm ?_ ?_
  · rw [s.range_subset_iff_of_convex (convex_convexHull ..)]
    exact fun _ ↦ subset_convexHull _ _ (by simp)
  · rw [s.convex_range.convexHull_subset_iff]
    apply Set.range_comp_subset_range

lemma isBounded_range : Bornology.IsBounded (Set.range s) := by
  rw [range_eq_convexHull, isBounded_convexHull, ← boundedSpace_induced_iff]
  infer_instance

lemma dist_le_diam {x y : E} (hx : x ∈ Set.range s) (hy : y ∈ Set.range s) :
    dist x y ≤ s.diam :=
  Metric.dist_le_diam_of_mem s.isBounded_range hx hy

lemma exists_diam_eq :
    ∃ i j, s.diam = dist (s (.single i)) (s (.single j)) := by
  have : s.diam = Metric.diam (Set.range (s ∘ StdSimplex.single)) := by
    simp [diam, range_eq_convexHull]
  simp only [this]
  let φ (i j : Fin (n + 1)) : ℝ := dist (s (.single i)) (s (.single j))
  have := φ.uncurry
  let μ := (Finset.univ.image φ.uncurry).max' (by simp)
  have hμ : μ ∈ _ := (Finset.univ.image φ.uncurry).max'_mem (by simp)
  have hμ' (i j : Fin (n + 1)) : φ i j ≤ μ :=
    (Finset.univ.image φ.uncurry).le_max' _ (by simp)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
    Function.uncurry_apply_pair] at hμ
  obtain ⟨i, j, h⟩ := hμ
  refine ⟨i, j, le_antisymm ?_ ?_⟩
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨i', rfl⟩ _ ⟨j', rfl⟩
    exact le_of_le_of_eq (hμ' i' j') h.symm
  · exact Metric.dist_le_diam_of_mem
      (Metric.isBounded_range_iff.2 ⟨μ, hμ'⟩) (by simp) (by simp)

lemma diam_comp_le {d : ℕ}
    (t : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (d + 1))) (StdSimplex ℝ (Fin (n + 1)))) :
    (s.comp t).diam ≤ s.diam :=
  Metric.diam_mono (Set.range_comp_subset_range t s) s.isBounded_range

lemma dist_barycenter_single_eq
    (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 2))) E) (i : Fin (n + 2)) :
    dist s.barycenter (s (.single i)) = (n + 1) / (n + 2) *
      dist (s.subBarycenter {i}ᶜ (Finset.nonempty_compl_singleton i)) (s (.single i)) := by
  have : s.barycenter =
      convexCombPair (R := ℝ) (1 / (n + 2)) ((n + 1) / (n + 2)) (by positivity) (by positivity)
        (by grind) (s (.single i)) (s.subBarycenter {i}ᶜ
        (Finset.nonempty_compl_singleton i)) := by
    dsimp [subBarycenter, barycenter]
    rw [← s.isAffineMap.map_convexCombPair]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj
      have : ∑ c ∈ {j}ᶜ, Finsupp.single c (n + 1 : ℝ)⁻¹ j = 0 :=
        Finset.sum_eq_zero (fun k hk ↦ Finsupp.single_eq_of_ne' (by simpa using hk))
      simp [StdSimplex.weights_barycenter_apply,
        StdSimplex.subBarycenter_weights_apply_eq_zero]
    · have h₁ : ∑ c ∈ {i}ᶜ, (Finsupp.single c (n + 1 : ℝ)⁻¹) j = (n + 1 : ℝ)⁻¹ := by
        rw [Finset.sum_eq_single j (by aesop) (by aesop), Finsupp.single_eq_same]
      have h₂ : (n + 1 : ℝ) / (n + 2) * (n + 1 : ℝ)⁻¹ = (n + 2 : ℝ)⁻¹ := by grind
      simp [Finsupp.single_eq_of_ne hj, StdSimplex.weights_subBarycenter, Finset.card_compl, h₁, h₂]
  rw [dist_comm, this, dist_convexComboPair, dist_comm]

lemma dist_barycenter_single_le (i : Fin (n + 1)) :
    dist s.barycenter (s (.single i)) ≤ n / (n + 1) * s.diam := by
  obtain _ | n := n
  · fin_cases i
    simp
  · rw [s.dist_barycenter_single_eq i]
    exact mul_le_mul (by grind) (s.dist_le_diam ⟨_, rfl⟩ (by simp))
      (by simp) (by positivity)

lemma dist_barycenter_le (e : E) (he : e ∈ Set.range s) :
    dist s.barycenter e ≤ n / (n + 1) * s.diam := by
  rw [range_eq_convexHull] at he
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := convexHull_exists_dist_ge he s.barycenter
  rw [dist_comm]
  refine h.trans ?_
  rw [dist_comm]
  simpa using s.dist_barycenter_single_le i

lemma dist_subBarycenter_le
    (t : Finset (Fin (n + 1))) (ht : t.Nonempty) (y : StdSimplex ℝ (Fin (n + 1)))
    (hy : ∀ (i : Fin (n + 1)), i ∉ t → y.weights i = 0) :
    dist (s.subBarycenter t ht) (s y) ≤ n / (n + 1) * s.diam := by
  obtain ⟨d, hdn, ⟨e⟩⟩ : ∃ (d : ℕ) (_ : d ≤ n), Nonempty (t ≃ Fin (d + 1)) := by
    generalize hd : t.card = d
    obtain _ | d := d
    · grind
    · refine ⟨d, ?_, ?_⟩
      · simpa [hd] using Finset.card_le_card t.subset_univ
      · rw [← hd]
        exact ⟨Finset.equivFin _⟩
  let φ : Fin (d + 1) → Fin (n + 1) := Subtype.val ∘ e.symm
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.symm.injective
  have hφ' : Finset.image φ .univ = t := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and, φ]
    exact ⟨by grind, fun ha ↦ ⟨e ⟨a, ha⟩, by simp⟩⟩
  have := s.subBarycenter_comp_of_injective .univ (by simp) φ hφ
  simp only [hφ'] at this
  rw [← this]
  refine ((s.comp (StdSimplex.affineMap φ)).dist_barycenter_le (s y) ?_).trans
    (mul_le_mul (monotone_self_div_succ d n (by simpa)) (diam_comp_le _ _)
      (diam_nonneg _) (by positivity))
  obtain ⟨x, rfl⟩ := StdSimplex.mem_range_affineMap y φ (by grind)
  exact Set.mem_range_self x

section

lemma diam_sd_le (σ : Equiv.Perm (Fin (n + 1))) :
    (s.sd σ).diam ≤ n / (n + 1) * s.diam := by
  suffices ∀ (i j : Fin (n + 1)) (hij : i ≤ j),
      dist (s.sdVertex σ i) (s.sdVertex σ j) ≤ (n / (n + 1)) * s.diam by
    obtain ⟨i, j, h⟩ := (s.sd σ).exists_diam_eq
    simp only [h, StdSimplex.affineMapMk_single]
    obtain hij | hij := le_total i j
    · exact this _ _ hij
    · rw [dist_comm]
      exact this _ _ hij
  refine fun i j hij ↦ s.dist_subBarycenter_le _ _ _
    (fun k hk ↦ StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ ?_)
  simp only [Equiv.Perm.coe_inv, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk ⊢
  exact lt_of_lt_of_le hk hij

lemma diam_sdIter_le
    {k : ℕ} (σ : Fin k → Equiv.Perm (Fin (n + 1))) :
    (s.sdIter σ).diam ≤ (n / (n + 1)) ^ k * s.diam := by
  induction k with
  | zero => simp
  | succ k hk =>
    nth_rw 2 [add_comm k 1]
    rw [sdIter_succ, pow_add, pow_one, mul_assoc]
    exact (diam_sd_le _ _).trans (mul_le_mul_of_nonneg_left (hk _) (by positivity))

end

end AffineMap

end ConvexSpace

/-@[simp]
lemma StdSimplex.diam_equiv_image_range_affineMap
    {α β : Type*} [Fintype β] (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ α) (StdSimplex ℝ β)) :
    Metric.diam (StdSimplex.equiv '' (Set.range s)) = (StdSimplex.ι.comp s).diam := by
  rw [← isometry_subtype_coe.diam_image]
  dsimp [ConvexSpace.AffineMap.diam]
  rw [Set.range_comp, ← Set.image_comp]
  rfl-/

end Convexity

end -- Excision.ConvexSpace.Diameter

section
set_option autoImplicit true
-- Excision.Limits.SigmaConst
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/Limits/SigmaConst.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/

universe v u



open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C]

section

variable [HasCoproducts.{max u v} C]

/-- The isomorphism `(sigmaConst.obj X).obj (ULift.{v} T) ≅ (sigmaConst.obj X).obj T`
when `T : Type u`. -/
@[no_expose]
noncomputable def sigmaConstObjObjULiftIso (X : C) (T : Type u) :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    (sigmaConst.obj X).obj (ULift.{v} T) ≅ (sigmaConst.obj X).obj T :=
  haveI : HasCoproducts.{u} C := hasCoproducts_shrink
  Sigma.reindex Equiv.ulift.{v, u} (fun (_ : T) ↦ X)

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma ι_sigmaConstObjObjULiftIso_hom (X : C) {T : Type u} (t : ULift.{v} T) :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    dsimp% Sigma.ι _ t ≫ (sigmaConstObjObjULiftIso.{v} X T).hom =
      Sigma.ι (fun _ ↦ X) t.down := by
  have : HasCoproducts.{u} C := hasCoproducts_shrink
  exact Sigma.ι_reindex_hom Equiv.ulift.{v, u} (fun (_ : T) ↦ X) t

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma ι_sigmaConstObjObjULiftIso_inv (X : C) {T : Type u} (t : T) :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    dsimp% Sigma.ι _ t ≫ (sigmaConstObjObjULiftIso.{v} X T).inv =
      Sigma.ι (fun _ ↦ X) (ULift.up.{v} t) := by
  rw [← ι_sigmaConstObjObjULiftIso_hom_assoc.{v}, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The isomorphism `(sigmaConst.obj X).obj (ULift.{v} T) ≅ (sigmaConst.obj X).obj T`
for `X : C` and `T : Type u`, as an isomorphism of functors `C ⥤ Type u ⥤ C`. -/
@[simps!]
noncomputable def sigmaConstULiftIso :
  haveI : HasCoproducts.{u} C := hasCoproducts_shrink
  sigmaConst.{max u v} ⋙
    (Functor.whiskeringLeft _ _ C).obj uliftFunctor.{v, u} ≅
  sigmaConst.{u} :=
  haveI : HasCoproducts.{u} C := hasCoproducts_shrink
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (sigmaConstObjObjULiftIso _))

end

open Classical in
set_option backward.defeqAttrib.useBackward true in
instance [HasCoproducts.{u} C] {T₁ T₂ : Type u} (f : T₁ ⟶ T₂) [Mono f] [Preadditive C] (X : C) :
    IsSplitMono ((sigmaConst.obj X).map f) := by
  have (t₂ : T₂) (ht₂ : t₂ ∈ Set.range f) : ∃ t₁, f t₁ = t₂ := ht₂
  choose t₁ ht₁ using this
  have (t : T₁) : t₁ (f t) (by simp) = t := injective_of_mono f (ht₁ _ _)
  exact ⟨⟨{
    retraction :=
      CategoryTheory.Limits.Sigma.desc (fun t₂ ↦
        if ht₂ : t₂ ∈ Set.range f then Sigma.ι (fun _ ↦ X) (t₁ t₂ ht₂) else 0)
  }⟩⟩

namespace Limits

variable [Preadditive C] (R : C)

section

variable {α β : Type*} (f : α → β) (hf : Function.Injective f)
  [HasCoproduct (fun (_ : α) ↦ R)] [HasCoproduct (fun (_ : β) ↦ R)]
  [HasCoproduct (fun (_ : ((Set.range f)ᶜ : Set _)) ↦ R)]

/-- The short complex corresponding to the colimit cofork
`sigmaConstCokernelCofork R f` for `f : α → β`. -/
noncomputable abbrev sigmaConstCokernelShortComplex : ShortComplex C :=
    .mk _ _ (sigmaConstCokernelCofork R f).condition

/-- When `f : α → β` is injective, the short complex
`sigmaConstCokernelShortComplex R f` admits a splitting. -/
noncomputable def splittingSigmaConstCokernelShortComplex :
    (sigmaConstCokernelShortComplex R f).Splitting := by
  classical
  have (b : β) (hb : b ∈ Set.range f) : ∃ a, f a = b := hb
  choose ρ hρ using this
  have hρ' (a : α) : ρ (f a) (by simp) = a := hf (hρ _ _)
  exact
  { r := CategoryTheory.Limits.Sigma.desc (fun b ↦
      if hb : b ∈ Set.range f then Sigma.ι (fun _ ↦ R) (ρ b hb) else 0)
    s := CategoryTheory.Limits.Sigma.desc (fun ⟨c, _⟩ ↦ Sigma.ι (fun _ ↦ R) c)
    s_g := by
      dsimp
      ext ⟨c, hc⟩
      simp only [Set.mem_compl_iff, Set.mem_range, not_exists] at hc
      dsimp [sigmaConstCokernelCofork]
      aesop
    id := by
      dsimp
      ext b
      by_cases hb : b ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hb
        aesop
      · dsimp [sigmaConstCokernelCofork]
        rw [Preadditive.comp_add, Sigma.ι_comp_desc_assoc, dite_eq_right hb,
          Sigma.ι_comp_desc_assoc, dite_eq_left (by simpa using hb)]
        simp }

/-- If `c` is a colimit cokernel cofork for a map `∐ fun (_ : α) ↦ R ⟶ ∐ fun (_ : β) ↦ R`
induced by an injective map `f : α → β`, this is a splitting of the short complex
given by the vanishing `c.condition`. -/
noncomputable def splittingSigmaConstCokernelShortComplex'
    {c : CokernelCofork (Sigma.map' (g := fun (_ : α) ↦ R) (f := fun (_ : β) ↦ R) f (fun _ ↦ 𝟙 R))}
    (hc : IsColimit c) :
    (ShortComplex.mk _ _ c.condition).Splitting :=
  (splittingSigmaConstCokernelShortComplex R f hf).ofIso
    ((ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (IsColimit.coconePointUniqueUpToIso (isColimitSigmaConstCokernelCofork R f) hc)
      (by cat_disch) (by
      simp [dsimp% (IsColimit.comp_coconePointUniqueUpToIso_hom
        (isColimitSigmaConstCokernelCofork R f) hc) .one])))

/-- Let `f : α → β` be an injective map and `R : C` an object in a category
with suitable coproducts. Then, the map `∐ fun (a : α) ↦ R) ⟶ ∐ fun (b : β) ↦ R`
is the kernel of the projection to its cokernel. -/
@[no_expose]
noncomputable def isLimitKernelForkOfIsColimitCokernelCoforkSigmaConst
    [HasZeroObject C]
    {c : CokernelCofork (Sigma.map' (g := fun (_ : α) ↦ R) (f := fun (_ : β) ↦ R) f (fun _ ↦ 𝟙 R))}
    (hc : IsColimit c) :
    IsLimit (KernelFork.ofι _ c.condition) := by
  let iso := IsColimit.coconePointUniqueUpToIso (isColimitSigmaConstCokernelCofork R f) hc
  have hiso : (sigmaConstCokernelCofork R f).π ≫ iso.hom = c.π :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitSigmaConstCokernelCofork R f) hc (.one)
  let e : parallelPair (sigmaConstCokernelCofork R f).π 0 ≅
      parallelPair c.π 0 :=
    parallelPair.ext (Iso.refl _) iso (by simpa) (by simp)
  refine IsLimit.ofIsoLimit
    ((IsLimit.postcomposeHomEquiv e _).2
    ((splittingSigmaConstCokernelShortComplex R f hf).fIsKernel))
    (Fork.ext (Iso.refl _) ?_)
  dsimp [Cone.postcompose, Fork.ι, parallelPair.ext, e]
  cat_disch

end

end Limits

end CategoryTheory

end -- Excision.Limits.SigmaConst

section
set_option autoImplicit true
-- Excision.SimplicialSet.Homology
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SimplicialSet/Homology.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/

universe w



open CategoryTheory Limits

namespace SSet

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{w} C]

set_option backward.defeqAttrib.useBackward true in
instance {X Y : SSet.{w}} (f : X ⟶ Y) [Mono f] (R : C) (n : ℕ) :
    Mono ((chainComplexMap f R).f n) := by
  dsimp [chainComplexMap, chainComplexFunctor, -sigmaConst_obj_map]
  infer_instance

instance {X Y : SSet.{w}} (f : X ⟶ Y) [Mono f] (R : C) :
    Mono (chainComplexMap f R) :=
  HomologicalComplex.mono_of_mono_f _ inferInstance

/-- The isomorphism of chain complexes that is induced by an isomorphism of simplicial sets. -/
noncomputable abbrev chainComplexMapIso {X Y : SSet.{w}} (e : X ≅ Y) (R : C) :
    X.chainComplex R ≅ Y.chainComplex R where
  hom := chainComplexMap e.hom R
  inv := chainComplexMap e.inv R

end SSet

end -- Excision.SimplicialSet.Homology

section
set_option autoImplicit true
-- Excision.SimplicialSet.RelativeHomology
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SimplicialSet/RelativeHomology.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/

universe w



open CategoryTheory Limits Simplicial Opposite

namespace SSetPair

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{w} C]

section

/-- The isomorphism of chain complexes that is induced by an isomorphism of
pairs of simplicial sets. -/
noncomputable abbrev chainComplexMapIso {X Y : SSetPair.{w}} (e : X ≅ Y) (R : C) :
    X.chainComplex R ≅ Y.chainComplex R where
  hom := chainComplexMap e.hom R
  inv := chainComplexMap e.inv R

end

section

variable (X : SSetPair.{w})

/-- If `X : SSetPair` and `n : ℕ`, this is the kernel fork with point `(X.left.chainComplex R).X n`
for the map `(X.chainComplexπ R).f n : (X.right.chainComplex R).X n ⟶ (X.chainComplex R).X n`. -/
noncomputable def kernelForkChainComplexX (R : C) (n : ℕ) :
    KernelFork ((X.chainComplexπ R).f n) :=
  KernelFork.ofι _ (X.chainComplex_condition_f R n)

variable (R : C) (n : ℕ)

attribute [local instance] Preadditive.hasZeroObject_of_hasCoproduct in
/-- If `X : SSetPair` and `n : ℕ`, the kernel of the morphism
`(X.chainComplexπ R).f n : (X.right.chainComplex R).X n ⟶ (X.chainComplex R).X n`
identifies to `(X.left.chainComplex R).X n`. -/
@[no_expose]
noncomputable def isLimitKernelForkChainComplexX (R : C) (n : ℕ) :
    IsLimit (X.kernelForkChainComplexX R n) :=
  isLimitKernelForkOfIsColimitCokernelCoforkSigmaConst _ _ (injective_of_mono _)
    (X.isColimitCokernelCoforkChainComplexX R n)

/-- If `X : SSetPair`, this is the kernel fork with point `X.left.chainComplex R`
for the map `X.chainComplexπ R : X.right.chainComplex R ⟶ X.chainComplex R`. -/
noncomputable def kernelForkChainComplex (R : C) :
    KernelFork (X.chainComplexπ R) :=
  KernelFork.ofι _ (X.chainComplex_condition R)

/-- If `X : SSetPair`, the kernel of `X.chainComplexπ R : X.right.chainComplex R ⟶ X.chainComplex R`
identifies to `X.left.chainComplex R`. -/
@[no_expose]
noncomputable def isLimitKernelForkChainComplex (R : C) :
    IsLimit (X.kernelForkChainComplex R) :=
  HomologicalComplex.isLimitOfEval _ _
    (fun n ↦ (KernelFork.isLimitMapConeEquiv _ _).2
      (X.isLimitKernelForkChainComplexX R n))

end

@[reassoc (attr := simp)]
lemma ιChainComplex_π_f_eq_zero
    (X : SSetPair.{w}) (R : C) {n : ℕ} (x : X.left _⦋n⦌) :
    dsimp% X.right.ιChainComplex (X.hom.app _ x) ≫ (X.chainComplexπ R).f n = 0 := by
  simpa only [comp_zero, SSet.ι_chainComplexMap_f_assoc] using!
    X.left.ιChainComplex x ≫= X.chainComplex_condition_f R n

@[reassoc]
lemma ιChainComplex_π_f_eq_zero_of_mem_range
    (X : SSetPair.{w}) (R : C) {n : ℕ} (x : X.right _⦋n⦌) (hx : x ∈ Set.range (X.hom.app _)) :
    X.right.ιChainComplex x ≫ (X.chainComplexπ R).f n = 0 := by
  obtain ⟨x, rfl⟩ := hx
  rw [X.ιChainComplex_π_f_eq_zero]

@[reassoc]
lemma ιChainComplex_π_f_eq_zero_of_subcomplex {X : SSet.{w}} (A : X.Subcomplex) (R : C) {n : ℕ}
    (x : X _⦋n⦌) (hx : x ∈ A.obj _) :
    X.ιChainComplex x ≫ (A.pair.chainComplexπ R).f n = 0 :=
  A.pair.ιChainComplex_π_f_eq_zero_of_mem_range _ _ ⟨⟨x, hx⟩, rfl⟩

lemma chainComplexX_hom_ext {X : SSetPair.{w}} {R T : C} {n : ℕ}
    {f g : (X.chainComplex R).X n ⟶ T}
    (h : ∀ (x : X.right _⦋n⦌) (_ : x ∉ Set.range (X.hom.app (op ⦋n⦌))),
      X.right.ιChainComplex x ≫ (X.chainComplexπ R).f n ≫ f =
      X.right.ιChainComplex x ≫ (X.chainComplexπ R).f n ≫ g) : f = g := by
  rw [← cancel_epi ((X.chainComplexπ R).f n)]
  ext x
  by_cases hx : x ∈ Set.range (X.hom.app (op ⦋n⦌))
  · simp [X.ιChainComplex_π_f_eq_zero_of_mem_range_assoc _ x hx]
  · exact h _ hx

section

variable {X : SSetPair.{w}} {R T : C} {n : ℕ}
  (f : X.right _⦋n⦌ → (R ⟶ T))
  (hf : ∀ (x : X.left _⦋n⦌), f (X.hom.app _ x) = 0)

/-- Constructor for morphisms from the `n`-chains of a pair of simplicial sets. -/
noncomputable def chainComplexXDesc :
    (X.chainComplex R).X n ⟶ T :=
  (CokernelCofork.IsColimit.desc' (X.isColimitCokernelCoforkChainComplexX R n)
    (CategoryTheory.Limits.Sigma.desc f) (by
      ext x
      simp only [Functor.id_obj, SSet.ι_chainComplexMap_f_assoc, comp_zero]
      exact (Sigma.ι_comp_desc ..).trans (hf x))).1

@[reassoc]
lemma ι_chainComplexXDesc (x : X.right _⦋n⦌) :
    X.right.ιChainComplex x ≫ (X.chainComplexπ R).f n ≫
      chainComplexXDesc f hf = f x := by
  have : (X.chainComplexπ R).f n ≫ chainComplexXDesc f hf = CategoryTheory.Limits.Sigma.desc f :=
    (CokernelCofork.IsColimit.desc' (X.isColimitCokernelCoforkChainComplexX R n)
      (CategoryTheory.Limits.Sigma.desc f) _).2
  rw [this]
  apply Sigma.ι_comp_desc

end

@[reassoc]
lemma chainComplexπ_naturality {X Y : SSetPair.{w}} (f : X ⟶ Y) (R : C) :
    X.chainComplexπ R ≫ chainComplexMap f _ =
      SSet.chainComplexMap f.right _ ≫ Y.chainComplexπ R :=
  (((chainComplexFunctorπ C).app R).naturality f).symm

@[reassoc]
lemma chainComplexπ_f_naturality {X Y : SSetPair.{w}} (f : X ⟶ Y) (R : C) (n : ℕ) :
    (X.chainComplexπ R).f n ≫ (chainComplexMap f _).f n =
      (SSet.chainComplexMap f.right _).f n ≫ (Y.chainComplexπ R).f n := by
  simp only [← HomologicalComplex.comp_f, chainComplexπ_naturality]

@[reassoc (attr := simp)]
lemma ι_chainComplexMap_f {X Y : SSetPair.{w}} (f : X ⟶ Y) (R : C) {n : ℕ} (x : X.right _⦋n⦌) :
    X.right.ιChainComplex x ≫ (X.chainComplexπ R).f n ≫ (chainComplexMap f R).f n =
      Y.right.ιChainComplex (f.right.app _ x) ≫ (Y.chainComplexπ R).f n := by
  simp [chainComplexπ_f_naturality]

end SSetPair

end -- Excision.SimplicialSet.RelativeHomology

section
set_option autoImplicit true
-- Excision.ConvexSpace.AffineChains
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/ConvexSpace/AffineChains.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
--public import Excision.ConvexSpace.ToSSet

/-!
# Affine chains and subdivision

-/



open CategoryTheory Limits Simplicial

namespace Convexity

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{w} C]
  (Y : Type w) [ConvexSpace ℝ Y] {Z : Type w} [ConvexSpace ℝ Z]
  (φ : ConvexSpace.AffineMap ℝ Y Z) (R : C)

namespace ConvexSpace.toSSet

/-- The data that is part of the homotopy between the identity and
the subdivision endomorphism `sd Y R` of the complex of affine
chains with coefficients in `R` in the convex space `Y`.
(We mostly follow the proof in Proposition 2.21 in Hatcher's book.
It seems that this can be zero for `n = 0` though, which is different
from the definition in the book.) -/
noncomputable def hSd (n : ℕ) :
    ((toSSet ℝ Y).chainComplex R).X n ⟶
      ((toSSet ℝ Y).chainComplex R).X (n + 1) := match n with
  | 0 => 0
  | n + 1 =>
      CategoryTheory.Limits.Sigma.desc (fun s ↦
        (SSet.ιChainComplex _ s - SSet.ιChainComplex _ s ≫
          ((toSSet ℝ Y).chainComplex R).d (n + 1) n ≫ hSd n) ≫
            toSSet.cone s.barycenter _ (n + 1))

@[simp]
lemma hSd_zero : hSd Y R 0 = 0 := rfl

variable {Y} in
@[reassoc (attr := simp)]
lemma ι_hSd_succ {n : ℕ}
    (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 2))) Y) :
    SSet.ιChainComplex _ s ≫ hSd Y R (n + 1) =
      (SSet.ιChainComplex (toSSet ℝ Y) s - SSet.ιChainComplex _ s ≫
        ((toSSet ℝ Y).chainComplex R).d (n + 1) n ≫ hSd Y R n) ≫
          toSSet.cone s.barycenter _ (n + 1) :=
  Sigma.ι_comp_desc ..

variable {Y} in
@[reassoc]
lemma hSd_naturality (n : ℕ) :
    (SSet.chainComplexMap φ.toSSetMap R).f n ≫ hSd Z R n =
    hSd Y R n ≫ (SSet.chainComplexMap φ.toSSetMap R).f (n + 1) := by
  induction n with
  | zero => simp
  | succ n hn =>
    ext x
    simp only [ι_hSd_succ_assoc, ← AffineMap.cone_naturality, Preadditive.sub_comp,
      Category.assoc, ← reassoc_of% hn, SSet.ι_chainComplexMap_f_assoc,
      ι_hSd_succ, AffineMap.toSSetMap_app, ← (SSet.chainComplexMap φ.toSSetMap R).comm_assoc]
    dsimp

@[inherit_doc hSd]
noncomputable def hSd' (n m : ℕ) :
    ((toSSet ℝ Y).chainComplex R).X n ⟶ ((toSSet ℝ Y).chainComplex R).X m :=
  if h : n + 1 = m then hSd Y R n ≫ eqToHom (by simp [h]) else 0

@[simp]
lemma hSd'_eq (n : ℕ) : hSd' Y R n (n + 1) = hSd Y R n := by simp [hSd']

lemma hSd'_zero (n m : ℕ) (h : n + 1 ≠ m) : hSd' Y R n m = 0 := by grind [hSd']

/-- The subdivision operator on the complex of affine chains with coefficients
in `R` of a convex space `Y`. By definition, it is homotopic to the identity
(see `homotopyIdSd`). -/
noncomputable def sd :
    (toSSet ℝ Y).chainComplex R ⟶ (toSSet ℝ Y).chainComplex R :=
  𝟙 _ - _root_.Homotopy.nullHomotopicMap (hSd' Y R)

/-- The homotopy from the identity to the subdivision endomorphism `sd Y R`
of the complex of affine chains with coefficients in `R` in the convex space `Y`. -/
noncomputable def homotopyIdSd : Homotopy (𝟙 _) (sd Y R) :=
  _root_.Homotopy.equivSubZero.symm
    (.trans (.ofEq (by simp [sd])) (.nullHomotopy (hSd' Y R) (hSd'_zero Y R)))

lemma homotopyIdSd_hom_eq_hSd' (n m : ℕ) :
    (homotopyIdSd Y R).hom n m = hSd' Y R n m := by
  simp only [homotopyIdSd, _root_.Homotopy.equivSubZero, Equiv.symm_mk, Equiv.coe_fn_mk,
    _root_.Homotopy.trans_hom, _root_.Homotopy.ofEq_hom, Pi.zero_apply, zero_add]
  apply _root_.Homotopy.nullHomotopy_hom

variable {Y} in
@[reassoc]
lemma homotopyIdSd_hom_naturality (n m : ℕ) :
    (SSet.chainComplexMap φ.toSSetMap R).f n ≫ (homotopyIdSd Z R).hom n m =
    (homotopyIdSd Y R).hom n m ≫ (SSet.chainComplexMap φ.toSSetMap R).f m := by
  by_cases hm : n + 1 = m
  · subst hm
    simp only [homotopyIdSd_hom_eq_hSd', hSd'_eq, hSd_naturality]
  · rw [_root_.Homotopy.zero _ _ _ (by simpa), _root_.Homotopy.zero _ _ _ (by simpa),
      comp_zero, zero_comp]

variable {Y} in
@[reassoc]
lemma ι_toSSetMap_app_homotopyIdSd_hom {n : ℕ} (x : toSSet ℝ Y _⦋n⦌) (m : ℕ) :
    SSet.ιChainComplex _ (φ.toSSetMap.app _ x) ≫ (homotopyIdSd Z R).hom n m =
    SSet.ιChainComplex _ x ≫ (homotopyIdSd Y R).hom n m ≫
      (SSet.chainComplexMap φ.toSSetMap R).f m := by
  simpa using SSet.ιChainComplex _ x ≫= homotopyIdSd_hom_naturality φ R n m

@[simp]
lemma sd_f_0 : (sd Y R).f 0 = 𝟙 _ := by
  simp [sd, _root_.Homotopy.nullHomotopicMap_f_of_not_rel_left (ComplexShape.down_mk 1 0 rfl) (by simp)]

lemma sd_f_succ (n : ℕ) :
    (sd Y R).f (n + 1) = 𝟙 _
      - ((toSSet ℝ Y).chainComplex R).d (n + 1) n ≫ hSd Y R n
      - hSd Y R (n + 1) ≫ ((toSSet ℝ Y).chainComplex R).d (n + 2) (n + 1) := by
  simp [sd, _root_.Homotopy.nullHomotopicMap_f (ComplexShape.down_mk (n + 2) (n + 1) rfl)
    (ComplexShape.down_mk (n + 1) n rfl), sub_sub]

variable {Y} in
@[reassoc]
lemma ι_sd_f_succ {n : ℕ} (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 2))) Y) :
    SSet.ιChainComplex _ s ≫ (sd Y R).f (n + 1) =
      SSet.ιChainComplex _ s ≫ ((toSSet ℝ Y).chainComplex R).d (n + 1) n ≫
        (sd Y R).f n ≫ toSSet.cone (R := ℝ) s.barycenter R n := by
  obtain _ | n := n
  · simp [sd_f_succ, cone_comp_d_eq_sub]
  · simp [sd_f_succ, ι_hSd_succ_assoc, cone_comp_d_eq_sub]

variable {n : ℕ}

open Equiv.Perm in
variable {Y} in
@[reassoc]
lemma ι_sd_f_eq_sum {n : ℕ} (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 1))) Y) :
    SSet.ιChainComplex _ s ≫ (sd Y R).f n =
      ∑ (σ : Equiv.Perm (Fin (n + 1))),
        σ.sign • (SSet.ιChainComplex _ (ConvexSpace.AffineMap.sd s σ)) := by
  induction n with
  | zero => simp only [sd_f_0, Category.comp_id, Nat.reduceAdd, Finset.univ_unique, default_eq,
    AffineMap.sd_eq_self, Finset.sum_singleton, Equiv.Perm.sign_one, one_smul]
  | succ n hn =>
    rw [ι_sd_f_succ]
    obtain ⟨s, rfl⟩ := StdSimplex.affineMapMk_surjective s
    simp only [SSet.ιChainComplex_d_assoc, δ_affineMapMk.{w}, Preadditive.sum_comp,
      Linear.smul_comp, reassoc_of% hn, ι_cone,
      ← decomposeFin'.symm.sum_comp,
      Finset.sum_finset_product .univ .univ (fun _ ↦ .univ) (by simp),
      Equiv.Perm.decomposeFin'_symm, Finset.smul_sum, Units.smul_def,
      smul_smul, sign_decomposeFin'Symm]
    congr 1
    ext i
    congr 1
    ext σ
    congr 2
    ext j
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · simp
    · simp only [AffineMap.cone_single_succ, StdSimplex.affineMapMk_single,
        AffineMap.sdVertex_def, Equiv.Perm.coe_inv,
        AffineMap.subBarycenter_mk_comp_of_injective _ _ _ _ Fin.succAbove_right_injective]
      congr 1
      ext k
      obtain ⟨k, rfl⟩ := (decomposeFin'Symm i σ).surjective k
      obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_eq_succ <;> simp

/- This is not necessary

/-- The `k`th iteration of the subdivision operator `ConvexSpace.toSSet.sd`. -/
@[no_expose]
noncomputable def sdIter (k : ℕ) :
    (toSSet ℝ Y).chainComplex R ⟶ (toSSet ℝ Y).chainComplex R :=
  letI x : End _ := .of (sd Y R)
  (x ^ k).asHom

@[simp]
lemma sdIter_zero :
    sdIter Y R 0 = 𝟙 _ := by
  simp [sdIter]

@[simp]
lemma sdIter_one :
    sdIter Y R 1 = sd Y R := by
  simp [sdIter]

@[reassoc]
lemma sdIter_add (k l : ℕ) :
    sdIter Y R (k + l) = sdIter Y R k ≫ sdIter Y R l := by
  simp [add_comm k l, sdIter, pow_add]

@[reassoc]
lemma sdIter_succ (k : ℕ) :
    sdIter Y R (k + 1) = sdIter Y R k ≫ sd Y R := by
  simp [sdIter_add]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ι_sdIter_f {n : ℕ} (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 1))) Y) (k : ℕ) :
    SSet.ιChainComplex _ s ≫ (sdIter Y R k).f n =
      ∑ (σ : Fin k → Equiv.Perm (Fin (n + 1))),
        (∏ (i : Fin k), (σ i).sign) •
          (SSet.ιChainComplex _ (ConvexSpace.AffineMap.sdIter s σ)) := by
  induction k with
  | zero => simp
  | succ k hk =>
    let α : (Fin (k + 1) → Equiv.Perm (Fin (n + 1))) ≃
        (Fin k → Equiv.Perm (Fin (n + 1))) × Equiv.Perm (Fin (n + 1)) :=
      { toFun σ := ⟨σ ∘ Fin.succ, σ 0⟩
        invFun := fun ⟨σ, σ'⟩ ↦ Fin.cases σ' σ
        left_inv σ := by
          ext l : 1
          obtain rfl | ⟨l, rfl⟩ := l.eq_zero_or_eq_succ <;> rfl }
    simp only [sdIter_succ, HomologicalComplex.comp_f, reassoc_of% hk, Preadditive.sum_comp,
      Linear.units_smul_comp, ι_sd_f_eq_sum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_bijective
      (g := fun ⟨σ, σ₀⟩ ↦ ((∏ i, Equiv.Perm.sign (σ i)) * Equiv.Perm.sign σ₀) •
        (toSSet ℝ Y).ιChainComplex ((s.sdIter σ).sd σ₀)) (t := .univ) _ α.bijective (by simp) ?_,
      Finset.sum_finset_product .univ .univ (fun _ ↦ .univ) (by simp)]
    simp only [Finset.mem_univ, forall_const]
    intro σ
    congr
    · rw [mul_comm]
      simp [α, Fin.prod_univ_succ]
    · simp [α, AffineMap.sdIter_succ]-/

end ConvexSpace.toSSet

end Convexity

end -- Excision.ConvexSpace.AffineChains

section
set_option autoImplicit true
-- Excision.SingularHomology.Basic
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SingularHomology/Basic.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/


/-!
# Constructor for natural transformations on singular chains

-/



universe w v u

open AlgebraicTopology CategoryTheory Limits Simplicial

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

/-- The singular chain complex of a topological space with coefficients in `R`. -/
noncomputable abbrev singularChainComplex (X : TopCat.{w}) (R : C) :
    ChainComplex C ℕ :=
  ((singularChainComplexFunctor C).obj R).obj X

/-- The morphism of singular chain complexes that is induced by a morphism in `TopCat`. -/
noncomputable abbrev singularChainComplexMap {X Y : TopCat.{w}} (f : X ⟶ Y) (R : C) :
    X.singularChainComplex R ⟶ Y.singularChainComplex R :=
  ((singularChainComplexFunctor C).obj R).map f

/-- Inclusion of a summand of an object in the singular chain complex of
a topological space. -/
noncomputable abbrev ιSingularChainComplex
    (X : TopCat.{w}) {R : C} {n : ℕ} (x : (toSSet.obj X) _⦋n⦌) :
    R ⟶ (X.singularChainComplex R).X n :=
  Sigma.ι (fun _ ↦ R) x

lemma singularChainComplexX_hom_ext {X : TopCat.{w}} {R : C} {n : ℕ} {T : C}
    {f g : (X.singularChainComplex R).X n ⟶ T}
    (h : ∀ (x : (toSSet.obj X) _⦋n⦌),
      X.ιSingularChainComplex x ≫ f = X.ιSingularChainComplex x ≫ g) :
    f = g :=
  Sigma.hom_ext _ _ h

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ι_singularChainComplex_d
    (X : TopCat.{w}) {R : C} {n : ℕ} (x : (toSSet.obj X) _⦋n + 1⦌) :
    X.ιSingularChainComplex (R := R) x ≫ (X.singularChainComplex R).d (n + 1) n =
      ∑ (i : Fin (n + 2)), (-1 : ℤ) ^ (i : ℕ) • X.ιSingularChainComplex ((toSSet.obj X).δ i x) := by
  simp [singularChainComplex, singularChainComplexFunctor, SSet.chainComplexFunctor,
    Preadditive.comp_sum]

/-- The universal element in `(toSSet.obj (SimplexCategory.toTop ^⦋n⦌)) _⦋n⦌`. -/
noncomputable def toSSet.univObj (n : ℕ) :
    (toSSet.{w}.obj (SimplexCategory.toTop ^⦋n⦌)) _⦋n⦌ := ⟨𝟙 _⟩

lemma toSSet.δ_univObj {n : ℕ} (i : Fin (n + 2)) :
    (toSSet.{w}.obj (SimplexCategory.toTop ^⦋n + 1⦌)).δ i (univObj.{w} (n + 1)) =
      (toSSet.map (SimplexCategory.toTop.{w}.map (SimplexCategory.δ i))).app _ (univObj.{w} n) :=
  rfl

lemma toSSet.exists_map_app_univObj_eq
    {X : TopCat.{w}} {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    ∃ (f : SimplexCategory.toTop ^⦋n⦌ ⟶ X),
      (toSSet.map f).app _ (univObj n) = s := by
  obtain ⟨s, rfl⟩ := (toSSetObjEquiv _ _).symm.surjective s
  exact ⟨ofHom (s.comp ⟨ULift.down, by fun_prop⟩), rfl⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma ι_singularChainComplexMap
    {X Y : TopCat.{w}} (f : X ⟶ Y) {R : C} {n : ℕ} (x : (toSSet.obj X) _⦋n⦌) :
    X.ιSingularChainComplex (R := R) x ≫ (singularChainComplexMap f R).f n =
        Y.ιSingularChainComplex ((toSSet.map f).app _ x) := by
  simp [singularChainComplexFunctor, singularChainComplexMap, ιSingularChainComplex,
    SSet.chainComplexFunctor]

end TopCat

end -- Excision.SingularHomology.Basic

section
set_option autoImplicit true
-- Excision.SingularHomology.NatTrans
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SingularHomology/NatTrans.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/


/-!
# Constructor for natural transformations on singular chains

-/



universe w v u

open CategoryTheory Limits Simplicial

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
  [Preadditive C]

namespace singularChainComplexFunctor

variable {R : C} {n : ℕ} {F : TopCat.{w} ⥤ C}

/-- Constructor for natural transformations from the functor of `n`-singular chains. -/
noncomputable def natTransMk (f : R ⟶ F.obj (SimplexCategory.toTop.{w} ^⦋n⦌)) :
    (singularChainComplexFunctor C).obj R ⋙ HomologicalComplex.eval _ _ n ⟶ F where
  app X := CategoryTheory.Limits.Sigma.desc (fun s ↦ f ≫ F.map s.down)
  naturality {X Y} g := Sigma.hom_ext _ _ (fun s ↦ by
    simp [singularChainComplexFunctor, SSet.chainComplexFunctor, ← Functor.map_comp]
    rfl)

@[reassoc (attr := simp)]
lemma ι_natTransMk (f : R ⟶ F.obj (SimplexCategory.toTop.{w} ^⦋n⦌))
    (X : TopCat.{w}) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    dsimp% X.ιSingularChainComplex s ≫ (natTransMk f).app X =
      f ≫ F.map s.down :=
  Sigma.ι_comp_desc ..

lemma natTrans_ext
    {f g : (singularChainComplexFunctor C).obj R ⋙ HomologicalComplex.eval _ _ n ⟶ F}
    (h : TopCat.ιSingularChainComplex _ (TopCat.toSSet.univObj n) ≫ f.app _ =
      TopCat.ιSingularChainComplex _ (TopCat.toSSet.univObj n) ≫ g.app _) :
    f = g := by
  ext X
  refine Sigma.hom_ext _ _ (fun s ↦ ?_)
  simpa [← NatTrans.naturality] using! h =≫ F.map s.down

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma natTransMk_zero :
    natTransMk (0 : R ⟶ F.obj (SimplexCategory.toTop.{w} ^⦋n⦌)) = 0 :=
  natTrans_ext (by simp)

end singularChainComplexFunctor

end AlgebraicTopology

end -- Excision.SingularHomology.NatTrans

section
set_option autoImplicit true
-- Excision.SimplicialSet.ULift
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SimplicialSet/ULift.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/

universe v u



open CategoryTheory Limits

namespace SSet

variable {C : Type*} [Category* C] [HasCoproducts.{max u v} C] [Preadditive C]

/-- The isomorphism `(uliftFunctor.{v}.obj X).chainComplex R ≅ X.chainComplex R`
for `X : SSet.{u}` and `R : C`, as a natural isomorphism of
bifunctors `C ⥤ SSet.{u} ⥤ ChainComplex C ℕ`. -/
noncomputable def chainComplexFunctorULiftIso :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    (chainComplexFunctor.{max u v} C) ⋙
      (Functor.whiskeringLeft _ _ _).obj uliftFunctor.{v, u} ≅
    (chainComplexFunctor.{u} C) :=
  (Functor.postcompose₂.obj (AlgebraicTopology.alternatingFaceMapComplex C)).mapIso
    (Functor.isoWhiskerRight sigmaConstULiftIso.{v, u} (SimplicialObject.whiskering (Type u) C))

/-- The isomorphism `(uliftFunctor.{v}.obj X).chainComplex R ≅ X.chainComplex R`
for `X : SSet.{u}` and a fixed `R : C`, as a natural isomorphism of
functors `SSet.{u} ⥤ ChainComplex C ℕ`. -/
noncomputable abbrev uliftFunctorCompChainComplexFunctorIso (R : C) :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    uliftFunctor.{v, u} ⋙ (chainComplexFunctor.{max u v} C).obj R ≅
      (chainComplexFunctor.{u} C).obj R :=
  chainComplexFunctorULiftIso.app _

/-- Given `X : SSet.{u}` and `R : C`, the chain complex of `uliftFunctor.{v}.obj X`
with coefficients is `R` is isomorphic to the chain complex of `X`. -/
noncomputable abbrev chainComplexULiftIso (X : SSet.{u}) (R : C) :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    (uliftFunctor.{v}.obj X).chainComplex R ≅ X.chainComplex R :=
  (uliftFunctorCompChainComplexFunctorIso R).app X

end SSet

end -- Excision.SimplicialSet.ULift

section
set_option autoImplicit true
-- Excision.SingularHomology.ULift
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SingularHomology/ULift.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# The singular chain complex of `Ulift X`

-/

universe v u



open CategoryTheory Limits Simplicial

namespace TopCat

/-- The bijection between the singular simplices of `uliftFunctor.{v}.obj X` and
the singular simplices of `X`. -/
noncomputable def toSSetULiftEquiv {X : TopCat.{u}} {n : ℕ} :
    toSSet.obj (uliftFunctor.{v}.obj X) _⦋n⦌ ≃ toSSet.obj X _⦋n⦌ :=
  (TopCat.toSSetObjEquiv ..).trans
    ((Homeomorph.continuousMapCongr (.refl _) X.uliftFunctorObjHomeo.symm).trans
      ((TopCat.toSSetObjEquiv ..).symm))

/-- If `X : TopCat.{u}`, the singular simplicial set of `uliftFunctor.{v}.obj X`
identifies to the simplicial set obtained by applying `SSet.uliftFunctor`
to the singular simplicial set of `X`. -/
noncomputable def toSSetObjULiftFunctorObjIso (X : TopCat.{u}) :
    toSSet.obj (uliftFunctor.{v}.obj X) ≅ SSet.uliftFunctor.obj (toSSet.obj X) :=
  NatIso.ofComponents
    (fun n ↦ (Equiv.toIso (toSSetULiftEquiv.trans Equiv.ulift.symm)))

/-- The functor `TopCat.toSSet : TopCat ⥤ SSet` commute with the application
of the `ULift`-functors on topological spaces and simplicial sets. -/
noncomputable def uliftFunctorCompToSSetIso :
    TopCat.uliftFunctor.{v, u} ⋙ TopCat.toSSet ≅
      TopCat.toSSet ⋙ SSet.uliftFunctor :=
  NatIso.ofComponents toSSetObjULiftFunctorObjIso

end TopCat

variable {C : Type*} [Category* C] [HasCoproducts.{max u v} C] [Preadditive C]

namespace AlgebraicTopology

/-- The isomorphism `(uliftFunctor.{v}.obj X).singularChainComplex R ≅ X.singularChainComplex R`
for `X : TopCat.{u}` and `R : C`, as a natural isomorphism of
bifunctors `C ⥤ TopCat.{u} ⥤ ChainComplex C ℕ`. -/
noncomputable def singularChainComplexFunctorULiftIso :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    (singularChainComplexFunctor.{max u v} C) ⋙
      (Functor.whiskeringLeft _ _ _).obj TopCat.uliftFunctor.{v, u} ≅
    (singularChainComplexFunctor.{u} C) :=
  Functor.isoWhiskerLeft (SSet.chainComplexFunctor C)
    ((Functor.whiskeringLeft _ _ _).mapIso
      TopCat.uliftFunctorCompToSSetIso.{v, u}) ≪≫
  Functor.isoWhiskerRight SSet.chainComplexFunctorULiftIso.{v, u}
    ((Functor.whiskeringLeft _ _ _).obj TopCat.toSSet.{u})

/-- The isomorphism `(uliftFunctor.{v}.obj X).singularChainComplex R ≅ X.singularChainComplex R`
for `X : TopCat.{u}` and a fixed `R : C`, as a natural isomorphism of
functors `TopCat.{u} ⥤ ChainComplex C ℕ`. -/
noncomputable abbrev uliftFunctorCompSingularChainComplexFunctorIso (R : C) :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    TopCat.uliftFunctor.{v, u} ⋙ (singularChainComplexFunctor.{max u v} C).obj R ≅
      (singularChainComplexFunctor.{u} C).obj R :=
  singularChainComplexFunctorULiftIso.app _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ι_uliftFunctorCompSingularChainComplexFunctorIso_inv_app (X : TopCat.{u}) (R : C)
    {n : ℕ} (x : TopCat.toSSet.obj X _⦋n⦌) :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    X.ιSingularChainComplex x ≫
      ((uliftFunctorCompSingularChainComplexFunctorIso.{v, u} R).inv.app X).f n =
        TopCat.ιSingularChainComplex _ ((TopCat.toSSetULiftEquiv).symm x) := by
  have : HasCoproducts.{u} C := hasCoproducts_shrink
  -- simp? [uliftFunctorCompSingularChainComplexFunctorIso,
  --   singularChainComplexFunctorULiftIso, SSet.chainComplexFunctorULiftIso]
  simp only [Functor.comp_obj, uliftFunctorCompSingularChainComplexFunctorIso,
    singularChainComplexFunctorULiftIso, SSet.chainComplexFunctorULiftIso, NatIso.trans_app,
    Functor.whiskeringLeft_obj_obj, Iso.trans_inv, Iso.app_inv, Functor.isoWhiskerRight_inv,
    Functor.mapIso_inv, Functor.whiskerRight_app, Functor.whiskeringLeft_obj_map,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, NatTrans.comp_app,
    Functor.postcompose₂_obj_map_app_app, Functor.whiskeringRight_obj_obj,
    Functor.whiskeringLeft_map_app_app, HomologicalComplex.comp_f, alternatingFaceMapComplex_map_f,
    Functor.whiskeringRight_map_app_app, sigmaConstULiftIso_inv_app_app,
    ι_sigmaConstObjObjULiftIso_inv_assoc]
  -- needs cleanup
  erw [Sigma.ι_comp_desc]
  simp
  rfl

end AlgebraicTopology

open AlgebraicTopology

/-- Given `X : TopCat.{u}` and `R : C`, the singular chain complex
of `uliftFunctor.{v}.obj X` with coefficients is `R` is isomorphic to the
singular chain complex of `X`. -/
noncomputable abbrev TopCat.singularChainComplexULiftIso (X : TopCat.{u}) (R : C) :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    (uliftFunctor.{v}.obj X).singularChainComplex R ≅ X.singularChainComplex R :=
  (uliftFunctorCompSingularChainComplexFunctorIso R).app X

end -- Excision.SingularHomology.ULift

section
set_option autoImplicit true
-- Excision.HomologicalComplex.NullHomotopy
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/HomologicalComplex/NullHomotopy.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/

-- #42791 (merged)



/-
open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C]

namespace Homotopy

section

variable {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  {f g : K ⟶ L}

lemma sub_eq_nullHomotopicMap (h : Homotopy f g) :
    f - g = nullHomotopicMap h.hom := by
  ext n
  simp [nullHomotopicMap, HomologicalComplex.sub_f_apply, h.comm]

lemma eq_add_nullHomotopicMap (h : Homotopy f g) :
    f = g + nullHomotopicMap h.hom := by
  simp [← h.sub_eq_nullHomotopicMap]

lemma eq_sub_nullHomotopicMap (h : Homotopy f g) :
    g = f - nullHomotopicMap h.hom := by
  simp [← h.sub_eq_nullHomotopicMap]

@[simp]
lemma nullHomotopicMap_add (h₁ : ∀ i j, K.X i ⟶ L.X j) (h₂ : ∀ i j, K.X i ⟶ L.X j) :
    nullHomotopicMap (h₁ + h₂) = nullHomotopicMap h₁ + nullHomotopicMap h₂ := by
  ext
  simp [nullHomotopicMap]
  abel

@[simp]
lemma nullHomotopicMap_neg (h₁ : ∀ i j, K.X i ⟶ L.X j) :
    nullHomotopicMap (-h₁) = -nullHomotopicMap h₁ := by
  ext
  simp [nullHomotopicMap]
  abel

@[simp]
lemma nullHomotopicMap_sub (h₁ : ∀ i j, K.X i ⟶ L.X j) (h₂ : ∀ i j, K.X i ⟶ L.X j) :
    nullHomotopicMap (h₁ - h₂) = nullHomotopicMap h₁ - nullHomotopicMap h₂ := by
  ext
  simp [nullHomotopicMap]
  abel

end

end Homotopy

namespace ChainComplex

variable {K L : ChainComplex C ℕ} (h : ∀ i j, K.X i ⟶ L.X j)

@[reassoc]
lemma nullHomotopicMap_f_zero :
    (_root_.Homotopy.nullHomotopicMap h).f 0 = h 0 1 ≫ L.d 1 0 :=
  _root_.Homotopy.nullHomotopicMap_f_of_not_rel_left (by simp) (by simp) _

lemma nullHomotopicMap_f_succ (n : ℕ) :
    (_root_.Homotopy.nullHomotopicMap h).f (n + 1) =
        K.d (n + 1) n ≫ h n (n + 1) + h (n + 1) (n + 2) ≫ L.d (n + 2) (n + 1) :=
  _root_.Homotopy.nullHomotopicMap_f (by simp) (by simp) _

end ChainComplex

-/

end -- Excision.HomologicalComplex.NullHomotopy

section
set_option autoImplicit true
-- Excision.SingularHomology.Subdivision
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SingularHomology/Subdivision.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# The subdivision endomorphism of the singular chain complex

-/

universe w



open CategoryTheory Limits AlgebraicTopology HomologicalComplex Convexity Simplicial
  Opposite

namespace TopCat

open ConvexSpace

-- to be moved
lemma toSSetULiftEquiv_symm_toSSetNatTrans_affineMapId (n : ℕ) :
    dsimp% toSSetULiftEquiv.symm ((StdSimplex.toSSetNatTrans _).app _  (.id _)) =
    toSSet.univObj.{w} n := by
  simp [StdSimplex.toSSetNatTrans]
  rfl

end TopCat

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{w} C]

namespace AlgebraicTopology

namespace singularChainComplexFunctor

/-- The natural transformations that are part of the homotopy between
the identity of the singular chain complex of a topological space and
the subdivision endomorphism. -/
noncomputable def hSd (R : C) (n : ℕ) :
    (singularChainComplexFunctor.{w} C).obj R ⋙ eval _ _ n ⟶
      (singularChainComplexFunctor C).obj R ⋙ eval _ _ (n + 1) :=
  haveI : HasCoproducts.{0} C := hasCoproducts_shrink
  natTransMk (SSet.ιChainComplex _ (ConvexSpace.AffineMap.id _) ≫
    ConvexSpace.toSSet.hSd (R := R) (Y := StdSimplex ℝ (Fin (n + 1))) n ≫
      (SSet.chainComplexMap (StdSimplex.toSSetNatTrans _) R).f (n + 1) ≫
        (TopCat.singularChainComplexULiftIso.{w} _ R).inv.f (n + 1))

@[inherit_doc hSd]
noncomputable def hSd' (R : C) (n m : ℕ) :
    (singularChainComplexFunctor.{w} C).obj R ⋙ eval _ _ n ⟶
      (singularChainComplexFunctor.{w} C).obj R ⋙ eval _ _ m :=
  if h : n + 1 = m then hSd R n ≫ eqToHom (by simp [h]) else 0

@[simp]
lemma hSd'_eq (R : C) (n : ℕ) : hSd'.{w} R n (n + 1) = hSd R n := by simp [hSd']

lemma hSd'_eq_zero (R : C) (n m : ℕ) (h : n + 1 ≠ m) : hSd' R n m = 0 := by grind [hSd']

@[simp]
lemma hSd_zero (R : C) : hSd.{w} R 0 = 0 := by simp [hSd]

end singularChainComplexFunctor

open singularChainComplexFunctor in
/-- The subdivision operator on the singular chain complexes of
topological spaces as an endomorphism of the functor
`(singularChainComplexFunctor.{w} C).obj R : TopCat.{w} ⥤ ChainComplex C ℕ`. -/
noncomputable def singularChainComplexFunctorSd (R : C) :
    (singularChainComplexFunctor.{w} C).obj R ⟶
      (singularChainComplexFunctor.{w} C).obj R where
  app X := 𝟙 _ - _root_.Homotopy.nullHomotopicMap (fun n m ↦ (hSd' R n m).app X)
  naturality {X Y} f := by
    simp only [Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp, Category.id_comp,
      sub_right_inj]
    rw [_root_.Homotopy.nullHomotopicMap_comp, _root_.Homotopy.comp_nullHomotopicMap]
    congr
    ext n m
    exact (hSd' R n m).naturality f

end AlgebraicTopology

namespace TopCat

variable (X Y : TopCat.{w}) (f : X ⟶ Y) {R : C}

/-- The subdivision endomorphism of the singular chain complex of a topological space `X`
with coefficients in `R`. -/
noncomputable abbrev singularChainComplexSd :
    X.singularChainComplex R ⟶ X.singularChainComplex R :=
  (singularChainComplexFunctorSd R).app X

@[reassoc]
lemma ι_map_app_singularChainComplexSd_f {n : ℕ} (x : toSSet.obj X _⦋n⦌) :
    Y.ιSingularChainComplex (R := R) ((toSSet.map f).app _ x) ≫
        Y.singularChainComplexSd.f n =
    X.ιSingularChainComplex x ≫ X.singularChainComplexSd.f n ≫
      (singularChainComplexMap f R).f n := by
  rw [← comp_f, ← (singularChainComplexFunctorSd R).naturality f,
    ← ι_singularChainComplexMap_assoc]
  rfl

@[simp]
lemma singularChainComplexSd_f_zero :
    X.singularChainComplexSd.f 0 = 𝟙 ((X.singularChainComplex R).X 0) := by
  simp [singularChainComplexSd, singularChainComplexFunctorSd,
    ChainComplex.nullHomotopicMap_f_zero]

open singularChainComplexFunctor in
/-- The homotopy from the identity to the subdivision endomorphism
`X.singularChainComplexSd` of the singular chain complex of a topological
space `X` with coefficients in `R`. -/
noncomputable def singularChainComplexHomotopyIdSd :
    _root_.Homotopy (𝟙 (X.singularChainComplex R)) X.singularChainComplexSd :=
  _root_.Homotopy.equivSubZero.symm
    (.trans (.ofEq (by simp [singularChainComplexSd, singularChainComplexFunctorSd]))
      (_root_.Homotopy.nullHomotopy (fun n m ↦ (hSd' R n m).app X)
        (fun n m h ↦ by simp [hSd'_eq_zero _ _ _ h])))

private lemma singularChainComplexHomotopyIdSd_hom_eq_hSd' (n m : ℕ) :
    (X.singularChainComplexHomotopyIdSd (R := R)).hom n m =
      (singularChainComplexFunctor.hSd' R n m).app X := by
  dsimp [singularChainComplexHomotopyIdSd, _root_.Homotopy.equivSubZero]
  simp only [_root_.Homotopy.trans_hom, _root_.Homotopy.ofEq_hom, Pi.zero_apply, zero_add]
  apply _root_.Homotopy.nullHomotopy_hom

variable {X Y} in
@[reassoc]
lemma singularChainComplexHomotopyIdSd_hom_naturality (n m : ℕ) :
    (singularChainComplexMap f R).f n ≫ Y.singularChainComplexHomotopyIdSd.hom n m =
      X.singularChainComplexHomotopyIdSd.hom n m ≫ (singularChainComplexMap f R).f m := by
  simp only [singularChainComplexHomotopyIdSd_hom_eq_hSd']
  exact (singularChainComplexFunctor.hSd' R n m).naturality f

variable {X Y} in
@[reassoc]
lemma ι_map_app_singularChainComplexHomotopyIdSd_hom
    {n : ℕ} (x : toSSet.obj X _⦋n⦌) (m : ℕ) :
    Y.ιSingularChainComplex (R := R) ((toSSet.map f).app _ x) ≫
      Y.singularChainComplexHomotopyIdSd.hom n m =
    X.ιSingularChainComplex x ≫ X.singularChainComplexHomotopyIdSd.hom n m ≫
      (singularChainComplexMap f R).f m := by
  simpa using X.ιSingularChainComplex (R := R) x ≫=
    singularChainComplexHomotopyIdSd_hom_naturality f n m

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open singularChainComplexFunctor in
@[reassoc]
lemma ι_univObj_singularChainComplexHomotopyIdSd_hom (n : ℕ) :
    haveI : HasCoproducts.{0} C := hasCoproducts_shrink
    ιSingularChainComplex (SimplexCategory.toTop.{w} ^⦋n⦌) (R := R) (toSSet.univObj.{w} n) ≫
      (singularChainComplexHomotopyIdSd _).hom n (n + 1) =
    SSet.ιChainComplex (ConvexSpace.toSSet ℝ _) (.id _) ≫
      (ConvexSpace.toSSet.homotopyIdSd (StdSimplex ℝ (Fin (n + 1))) R).hom n (n + 1) ≫
      (SSet.chainComplexMap (StdSimplex.toSSetNatTrans (Fin (n + 1))) R).f (n + 1) ≫
      ((singularChainComplexFunctorULiftIso.{w}.inv.app R).app _).f (n + 1) := by
  simp [singularChainComplexHomotopyIdSd_hom_eq_hSd', hSd'_eq, hSd,
    ι_natTransMk, toSSet.univObj, ConvexSpace.toSSet.homotopyIdSd_hom_eq_hSd']

namespace toSSet

variable {X}

/-- The subdivisions of a singular `n`-simplex of a topological space. It takes
a permutation of `Fin (n + 1)` as an input. -/
noncomputable def sd {n : ℕ} (s : (toSSet.obj X) _⦋n⦌) (σ : Equiv.Perm (Fin (n + 1))) :
    (toSSet.obj X) _⦋n⦌ :=
  (toSSetObjEquiv _ _).symm
    ((toSSetObjEquiv _ _ s).comp
      ((ConvexSpace.AffineMap.id (StdSimplex ℝ (Fin (n + 1)))).sd σ).toContinuousMap)

lemma sd_toSSetObjEquiv_symm {n : ℕ} (s : C(StdSimplex ℝ (Fin (n + 1)), X))
    (σ : Equiv.Perm (Fin (n + 1))) :
    sd ((toSSetObjEquiv _ (op ⦋n⦌)).symm s) σ =
      (toSSetObjEquiv _ (op ⦋n⦌)).symm
        (s.comp ((ConvexSpace.AffineMap.id (StdSimplex ℝ (Fin (n + 1)))).sd σ).toContinuousMap) :=
  rfl

@[simp]
lemma sd_zero (s : (toSSet.obj X) _⦋0⦌)
    (σ : Equiv.Perm (Fin 1)) :
    sd s σ = s := by
  obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
  rfl

lemma range_toSSetObjEquiv_sd_subset
    {n : ℕ} (s : (toSSet.obj X) _⦋n⦌) (σ : Equiv.Perm (Fin (n + 1))) :
    Set.range (toSSetObjEquiv _ _ (sd s σ)) ⊆ Set.range (toSSetObjEquiv _ _ s) := by
  obtain ⟨s, rfl⟩ := (toSSetObjEquiv  _ _).symm.surjective s
  simp only [sd_toSSetObjEquiv_symm, Equiv.apply_symm_apply, ContinuousMap.coe_comp]
  apply Set.range_comp_subset_range

/-- The `k`-iterated subdivisions of a singular `n`-simplex of a topological space.
It takes a family of `k` permutations of `Fin (n + 1)` as an input. -/
@[no_expose]
noncomputable def sdIter
    {n : ℕ} (s : (toSSet.obj X) _⦋n⦌) {k : ℕ} (σ : Fin k → Equiv.Perm (Fin (n + 1))) :
    (toSSet.obj X) _⦋n⦌ := by
  induction k generalizing s with
  | zero => exact s
  | succ k hk => exact sd (hk s (σ ∘ Fin.succ)) (σ 0)

@[simp]
lemma sdIter_zero
    {n : ℕ} (s : (toSSet.obj X) _⦋n⦌) (σ : Fin 0 → Equiv.Perm (Fin (n + 1))) :
    sdIter s σ = s := by
  rfl

lemma sdIter_succ
    {n : ℕ} (s : (toSSet.obj X) _⦋n⦌) {k : ℕ} (σ : Fin (k + 1) → Equiv.Perm (Fin (n + 1))) :
    sdIter s σ = sd (sdIter s (σ ∘ Fin.succ)) (σ 0) := by
  rfl

@[simp]
lemma sdIter_one
    {n : ℕ} (s : (toSSet.obj X) _⦋n⦌) (σ : Fin 1 → Equiv.Perm (Fin (n + 1))) :
    sdIter s σ = sd s (σ 0) := by
  rfl

lemma sdIter_toSSetObjEquiv_symm {n : ℕ} (s : C(StdSimplex ℝ (Fin (n + 1)), X))
    {k : ℕ} (σ : Fin k → Equiv.Perm (Fin (n + 1))) :
    sdIter ((toSSetObjEquiv _ (op ⦋n⦌)).symm s) σ =
      (toSSetObjEquiv _ (op ⦋n⦌)).symm
        (s.comp ((ConvexSpace.AffineMap.id _).sdIter σ).toContinuousMap) := by
  induction k generalizing s with
  | zero => simp
  | succ k hk =>
    simp [sdIter_succ, hk, sd_toSSetObjEquiv_symm,
      ← ConvexSpace.AffineMap.toContinuousMap_comp,
      ConvexSpace.AffineMap.comp_sd, ConvexSpace.AffineMap.sdIter_succ]

lemma exists_sdIter_δ_eq
    {n : ℕ} (s : (toSSet.obj X) _⦋n + 1⦌)
    (i : Fin (n + 2)) {k : ℕ} (σ : Fin k → Equiv.Perm (Fin (n + 1))) :
    ∃ (σ' : Fin k → Equiv.Perm (Fin (n + 2))) (i' : Fin (n + 2)),
      sdIter ((toSSet.obj X).δ i s) σ =
        (toSSet.obj X).δ i' (sdIter s σ') := by
  obtain ⟨s, rfl⟩ := (toSSetObjEquiv _ (op ⦋n + 1⦌)).symm.surjective s
  obtain ⟨σ', i', h⟩ := ConvexSpace.AffineMap.exists_sdIter_δ_eq (K := ℝ) (.id _) i σ
  refine ⟨σ', i', ?_⟩
  simp only [sdIter_toSSetObjEquiv_symm, TopCat.δ_toSSetObjEquiv_symm,
    ContinuousMap.comp_assoc, ← ConvexSpace.AffineMap.toContinuousMap_comp,
    ConvexSpace.AffineMap.comp_sdIter]
  congr

end toSSet

/-- The `k`th iteration of the subdivision operator `TopCat.singularChainComplexSd`. -/
@[no_expose]
noncomputable def singularChainComplexSdIter (k : ℕ) :
    X.singularChainComplex R ⟶ X.singularChainComplex R :=
  letI x : End _ := .of (singularChainComplexSd (R := R) X)
  (x ^ k).asHom

@[simp]
lemma singularChainComplexSdIter_zero :
    singularChainComplexSdIter (R := R) X 0 = 𝟙 _ := by
  simp [singularChainComplexSdIter]

@[simp high]
lemma singularChainComplexSdIter_one :
    singularChainComplexSdIter (R := R) X 1 = singularChainComplexSd X := by
  simp [singularChainComplexSdIter]

@[simp]
lemma singularChainComplexSdIter_add (k l : ℕ) :
    singularChainComplexSdIter (R := R) X (k + l) =
      singularChainComplexSdIter X k ≫ singularChainComplexSdIter X l := by
  simp [add_comm k l, singularChainComplexSdIter, pow_add]

@[simp]
lemma singularChainComplexSdIter_succ (k : ℕ) :
    singularChainComplexSdIter (R := R) X (k + 1) =
      singularChainComplexSdIter X k ≫ singularChainComplexSd X := by
  simp [singularChainComplexSdIter_add]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ι_univObj_singularChainComplexSd_f (n : ℕ) :
    ιSingularChainComplex _ (TopCat.toSSet.univObj n) ≫
      (singularChainComplexSd _ (R := R)).f n =
    ∑ (σ : Equiv.Perm (Fin (n + 1))),
      σ.sign • ιSingularChainComplex _
        ((toSSetObjEquiv _ _).symm
          (ContinuousMap.comp ⟨ULift.up, by fun_prop⟩
            ((ConvexSpace.AffineMap.id  _).sd σ).toContinuousMap)) := by
  obtain _ | n := n
  · simp
    rfl
  · have : HasCoproducts.{0} C := hasCoproducts_shrink
    convert! ConvexSpace.toSSet.ι_sd_f_eq_sum R (n := n + 1) (s := .id _) =≫
      ((SSet.chainComplexMap (StdSimplex.toSSetNatTrans _) R).f (n + 1) ≫
      (TopCat.singularChainComplexULiftIso.{w} _ R).inv.f (n + 1)) using 1
    · rw [(singularChainComplexHomotopyIdSd _).eq_sub_nullHomotopicMap,
        (ConvexSpace.toSSet.homotopyIdSd ..).eq_sub_nullHomotopicMap]
      dsimp
      simp only [Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp,
        SSet.ι_chainComplexMap_f_assoc, Category.assoc]
      congr 1
      · erw [ι_uliftFunctorCompSingularChainComplexFunctorIso_inv_app]
        rw [toSSetULiftEquiv_symm_toSSetNatTrans_affineMapId]
      · simp only [ChainComplex.nullHomotopicMap_f_succ,
          Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
          SSet.ιChainComplex_d_assoc, ι_singularChainComplex_d_assoc,
          Preadditive.sum_comp, Linear.smul_comp]
        congr 1
        · congr 1
          ext i
          congr 1
          erw [toSSet.δ_univObj, ι_map_app_singularChainComplexHomotopyIdSd_hom]
          rw [ι_univObj_singularChainComplexHomotopyIdSd_hom_assoc,
            SimplicialObject.δ_def, ConvexSpace.toSSet_map]
          dsimp only [TypeCat.Fun.coe_mk, TypeCat.hom_ofHom, Quiver.Hom.unop_op]
          rw [ConvexSpace.AffineMap.id_comp,
            dsimp% reassoc_of% ConvexSpace.toSSet.ι_toSSetMap_app_homotopyIdSd_hom
            (φ := StdSimplex.affineMap (R := ℝ) (SimplexCategory.δ i)) (x := .id _) (m := n + 1)]
          congr 2
          simp only [← HomologicalComplex.comp_f]
          congr 1
          erw [← NatTrans.naturality]
          simp only [← Category.assoc]
          congr 1
          erw [← Functor.map_comp, ← Functor.map_comp]
          rw [StdSimplex.toSSetNatTrans_naturality]
        · erw [ι_univObj_singularChainComplexHomotopyIdSd_hom_assoc,
            ← HomologicalComplex.Hom.comm_assoc, HomologicalComplex.Hom.comm]
          rfl
    · simp only [Preadditive.sum_comp]
      congr 1
      ext σ
      simp only [Iso.app_inv, Linear.units_smul_comp]
      congr 1
      rw [SSet.ι_chainComplexMap_f_assoc]
      dsimp
      erw [ι_uliftFunctorCompSingularChainComplexFunctorIso_inv_app]
      rfl

@[reassoc]
lemma ι_singularChainComplexSd_f {n : ℕ} (s : (toSSet.obj X) _⦋n⦌) :
    ιSingularChainComplex _ s ≫ (singularChainComplexSd X (R := R)).f n =
      ∑ (σ : Equiv.Perm (Fin (n + 1))),
        σ.sign • X.ιSingularChainComplex (toSSet.sd s σ) := by
  obtain ⟨f, rfl⟩ := toSSet.exists_map_app_univObj_eq s
  rw [ι_map_app_singularChainComplexSd_f,
    ι_univObj_singularChainComplexSd_f_assoc, Preadditive.sum_comp]
  congr 1
  ext σ
  simp only [Linear.units_smul_comp, ι_singularChainComplexMap, smul_left_cancel_iff]
  rfl

@[reassoc]
lemma ι_singularChainComplexSdIter_f {n : ℕ} (s : (toSSet.obj X) _⦋n⦌) (k : ℕ) :
    ιSingularChainComplex _ s ≫ (singularChainComplexSdIter X (R := R) k).f n =
      ∑ (σ : Fin k → Equiv.Perm (Fin (n + 1))),
        (∏ (i : Fin k), (σ i).sign) •
          ιSingularChainComplex _ (toSSet.sdIter s σ) := by
  induction k with
  | zero => simp
  | succ k hk =>
    let α : (Fin (k + 1) → Equiv.Perm (Fin (n + 1))) ≃
        (Fin k → Equiv.Perm (Fin (n + 1))) × Equiv.Perm (Fin (n + 1)) :=
      { toFun σ := ⟨σ ∘ Fin.succ, σ 0⟩
        invFun := fun ⟨σ, σ'⟩ ↦ Fin.cases σ' σ
        left_inv σ := by
          ext l : 1
          obtain rfl | ⟨l, rfl⟩ := l.eq_zero_or_eq_succ <;> rfl }
    simp only [singularChainComplexSdIter_succ, HomologicalComplex.comp_f, reassoc_of% hk,
      Preadditive.sum_comp, Linear.units_smul_comp, ι_singularChainComplexSd_f,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_bijective
      (g := fun ⟨σ, σ₀⟩ ↦ ((∏ i, Equiv.Perm.sign (σ i)) * Equiv.Perm.sign σ₀) •
        ιSingularChainComplex _ (toSSet.sd (toSSet.sdIter s σ) σ₀))
        (t := .univ) _ α.bijective (by simp) ?_,
      Finset.sum_finset_product .univ .univ (fun _ ↦ .univ) (by simp)]
    simp only [Finset.mem_univ, forall_const]
    intro σ
    congr
    rw [mul_comm]
    simp [α, Fin.prod_univ_succ]
    rfl

@[simp]
lemma singularChainComplexSdIter_f_zero (k : ℕ) :
    (singularChainComplexSdIter X (R := R) k).f 0 = 𝟙 _ := by
  induction k with
  | zero => simp
  | succ k hk => simp [hk]

/-- The homotopy from the identity to the `k`th iteration
`X.singularChainComplexSdIter` of subdivision endomorphism of the singular
chain complex of a topological space `X` with coefficients in `R`. -/
noncomputable def singularChainComplexHomotopyIdSdIter (k : ℕ) :
    _root_.Homotopy (𝟙 (X.singularChainComplex R)) (X.singularChainComplexSdIter k) :=
  match k with
  | .zero => .ofEq (by simp)
  | .succ k => (singularChainComplexHomotopyIdSdIter k).trans
    ((_root_.Homotopy.ofEq (by simp)).trans
      (((_root_.Homotopy.refl (X.singularChainComplexSdIter k)).comp
        X.singularChainComplexHomotopyIdSd).trans (.ofEq (by simp))))

lemma singularChainComplexHomotopyIdSdIter_hom (k n m : ℕ) :
    (X.singularChainComplexHomotopyIdSdIter (R := R) k).hom n m =
      ∑ (i : Fin k), (X.singularChainComplexSdIter i.val).f n ≫
          X.singularChainComplexHomotopyIdSd.hom n m := by
  induction k with
  | zero => simp [singularChainComplexHomotopyIdSdIter]
  | succ k hk => simp [singularChainComplexHomotopyIdSdIter, hk, Fin.sum_univ_castSucc]

end TopCat

end -- Excision.SingularHomology.Subdivision

section
set_option autoImplicit true
-- Excision.Topology.LebesgueNumber
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/Topology/LebesgueNumber.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# ...

-/

-- #43171 (merged)



/-
-- From https://github.com/joelriou/topcat-model-category
/-- If `U : ι → Set X` is an open covering of a compact metric space `X`,
there exists `ε > 0` such that any subset of `X` of diameter `≤ ε`
is containted in some `U i`. -/
lemma CompactSpace.lebesgue_number_lemma {X : Type u} [MetricSpace X] [CompactSpace X]
    {ι : Type v} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hU' : ⋃ i, U i = Set.univ) :
    ∃ ε > 0, ∀ (S : Set X) (_ : S.Nonempty) (_ : Metric.diam S ≤ ε), ∃ (i : ι), S ⊆ U i := by
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU (by simp [hU'])
  refine ⟨δ/2, by simpa, fun S ⟨x, hx⟩ hS₂ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hδ' x (by simp)
  refine ⟨i, fun s hs ↦ hi ?_⟩
  simp only [Metric.mem_ball]
  refine lt_of_le_of_lt (Metric.dist_le_diam_of_mem' ?_ hs hx)
    (lt_of_le_of_lt hS₂ (by simpa))
  simpa only [← Metric.isBounded_iff_ediam_ne_top] using
    Metric.isBounded_of_compactSpace

-/

end -- Excision.Topology.LebesgueNumber

section
set_option autoImplicit true
-- Excision.SmallSimplices
-- https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SmallSimplices.lean
/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

/-!
# Small simplices lemma

-/

universe w



open AlgebraicTopology CategoryTheory Limits HomologicalComplex Simplicial Opposite

namespace TopCat

variable {X : TopCat.{w}} {ι : Type*} {U : ι → Set X}

namespace toSSet

/-- Let `V : Set X` be a subset of a topological space `X : TopCat`.
This is the subcomplex of the singular simplicial set `toSSet.obj X` of `X`
consisting of simplices that are contained in `V`. -/
noncomputable abbrev subcomplexOfSet (V : Set X) : (toSSet.obj X).Subcomplex :=
  SSet.Subcomplex.range (toSSet.map (ofHom (X := V) ⟨Subtype.val, by fun_prop⟩))

lemma mem_subcomplexOfSet_iff (V : Set X) {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    s ∈ (subcomplexOfSet V).obj _ ↔
      Set.range (toSSetObjEquiv _ _ s) ⊆ V := by
  simp only [subcomplexOfSet, Subfunctor.range_obj, Set.mem_range]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨f, rfl⟩ := (toSSetObjEquiv _ _).symm.surjective s
    change Set.range (Subtype.val ∘ f) ⊆ V
    rintro _ ⟨u, rfl⟩
    simp
  · obtain ⟨f, rfl⟩ := (toSSetObjEquiv _ _).symm.surjective s
    exact ⟨(toSSetObjEquiv _ _).symm ⟨fun x ↦ ⟨f x, h (by simp)⟩, by fun_prop⟩, rfl⟩

lemma subcomplexOfSet_inter (V₁ V₂ : Set X) :
    subcomplexOfSet (V₁ ∩ V₂) = subcomplexOfSet V₁ ⊓ subcomplexOfSet V₂ := by
  ext ⟨⟨n⟩⟩
  simp only [mem_subcomplexOfSet_iff, Set.subset_inter_iff, Subfunctor.min_obj, Set.mem_inter_iff]

variable (U) in
/-- Let `U : ι → Set X` be a family of subsets of a topological space `X : TopCat`.
This is the subcomplex of the singular simplicial set `toSSet.obj X` of `X`
consisting of simplices that are contained in some `U i`. -/
noncomputable def subcomplexOfSets : (toSSet.obj X).Subcomplex :=
  ⨆ (i : ι), subcomplexOfSet (U i)

lemma subcomplexOfSets_bool (U : Bool → Set X) :
    subcomplexOfSets U = subcomplexOfSet (U false) ⊔ subcomplexOfSet (U true) := by
  dsimp [subcomplexOfSets]
  refine le_antisymm ?_ ?_
  · simp
  · simp only [sup_le_iff]
    exact ⟨le_iSup (fun i ↦ subcomplexOfSet (U i)) false,
      le_iSup (fun i ↦ subcomplexOfSet (U i)) true⟩

lemma mem_subcomplexOfSets_iff {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    s ∈ (subcomplexOfSets U).obj _ ↔
      ∃ (i : ι), Set.range (toSSetObjEquiv _ _ s) ⊆ U i := by
  simp only [subcomplexOfSets, Subfunctor.iSup_obj, Set.mem_iUnion,
    mem_subcomplexOfSet_iff]

lemma mem_subcomplexOfSets_iff' {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    s ∈ (subcomplexOfSets U).obj _ ↔
      ∃ (i : ι) (t : toSSet.obj (of (U i)) _⦋n⦌),
        (toSSet.map (ofHom ⟨Subtype.val, by fun_prop⟩)).app _ t = s := by
  rw [mem_subcomplexOfSets_iff]
  refine exists_congr (fun i ↦ ⟨fun h ↦ ?_, ?_⟩)
  · obtain ⟨s, rfl⟩ := (toSSetObjEquiv _ _).symm.surjective s
    exact ⟨(toSSetObjEquiv _ _).symm ⟨fun x ↦ ⟨s x, h (by simp)⟩, by fun_prop⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := (toSSetObjEquiv _ _).symm.surjective t
    rintro _ ⟨x, rfl⟩
    exact (t x).prop

lemma sd_mem_subcomplexOfSets {n : ℕ} (s : toSSet.obj X _⦋n⦌)
    (hs : s ∈ (subcomplexOfSets U).obj _) (σ : Equiv.Perm (Fin (n + 1))) :
    sd s σ ∈ (subcomplexOfSets U).obj _ := by
  rw [mem_subcomplexOfSets_iff] at hs ⊢
  obtain ⟨i, hi⟩ := hs
  exact ⟨i, le_trans (range_toSSetObjEquiv_sd_subset _ _) hi⟩

end toSSet

variable (U) in
/-- Given a family of subsets `U : ι → Set X` of a topological space `X`,
this is the pair of simplicial sets corresponding to the inclusion
of the subcomplex `toSSet.subcomplexOfSets U` of `toSSet.obj X` consisting
of simplices contained in some `U i`. -/
noncomputable abbrev sSetPairOfSets : SSetPair.{w} :=
  SSetPair.of (toSSet.subcomplexOfSets U).ι

variable (U) in
/-- Given a family `U : ι → Set X` of subsets of a topological spaces `X`,
this is the condition that the union of the interiors of the `U i` covers `X`. -/
structure SmallSimplicesCondition : Prop where
  iUnion_interior : ⋃ (i : ι), interior (U i) = Set.univ

namespace SmallSimplicesCondition

lemma of_isOpen (h₁ : ∀ (i : ι), IsOpen (U i)) (h₂ : ⋃ (i : ι), U i = Set.univ) :
    SmallSimplicesCondition U where
  iUnion_interior :=
    subset_antisymm (by simp) (subset_trans h₂.symm.le
      (Set.iUnion_mono'' (fun i ↦ by simpa [subset_interior_iff_isOpen] using h₁ i)))

variable (hU : SmallSimplicesCondition U)

include hU in
protected lemma iUnion : ⋃ (i : ι), U i = Set.univ := by
  rw [← Set.univ_subset_iff, ← hU.iUnion_interior]
  exact Set.iUnion_subset (fun i ↦ interior_subset.trans (Set.subset_iUnion _ _))

include hU in
lemma subcomplexOfSets_obj_zero :
    (toSSet.subcomplexOfSets U).obj (op ⦋0⦌) = Set.univ := by
  ext x
  obtain ⟨x, rfl⟩ := X.toSSetObj₀Equiv.symm.surjective x
  have := Set.mem_univ x
  rw [← hU.iUnion, Set.mem_iUnion] at this
  obtain ⟨i, hi⟩ := this
  simp only [toSSet.mem_subcomplexOfSets_iff, Set.mem_univ, iff_true]
  refine ⟨i, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact hi

variable (U) in
/-- Let `U : ι → Set X` be a family of subsets of a topological sapce `X`.
Let `s` be a singular `n`-simplex of `X`. For any `k : ℕ`, this is
the condition that after subdividing `k` times `s`, we obtain
simplices that are contained in some of the `U i`. -/
def SdIterIsSmall {n : ℕ} (s : toSSet.obj X _⦋n⦌) (k : ℕ) : Prop :=
  ∀ (σ : Fin k → Equiv.Perm (Fin (n + 1))),
    toSSet.sdIter s σ ∈ (toSSet.subcomplexOfSets U).obj _

lemma SdIterIsSmall.succ {n : ℕ} {s : toSSet.obj X _⦋n⦌} {k : ℕ}
    (hs : SdIterIsSmall U s k) :
    SdIterIsSmall U s (k + 1) :=
  fun σ ↦ by
    rw [toSSet.sdIter_succ]
    exact toSSet.sd_mem_subcomplexOfSets _ (hs _) _

lemma SdIterIsSmall.δ {n : ℕ} {s : toSSet.obj X _⦋n + 1⦌} {k : ℕ}
    (hs : SdIterIsSmall U s k) (i : Fin (n + 2)) :
    SdIterIsSmall U ((toSSet.obj X).δ i s) k := by
  intro σ
  obtain ⟨σ', i', h⟩ := toSSet.exists_sdIter_δ_eq s i σ
  rw [h]
  exact (toSSet.subcomplexOfSets U).map _ (hs _)

lemma SdIterIsSmall.of_le {n : ℕ} {s : toSSet.obj X _⦋n⦌} {k k' : ℕ}
    (hs : SdIterIsSmall U s k) (h : k ≤ k') :
    SdIterIsSmall U s k' := by
  obtain ⟨i, h⟩ := Nat.le.dest h
  induction i generalizing k k' with
  | zero =>
    obtain rfl : k = k' := by lia
    exact hs
  | succ i hi =>
    obtain rfl : k + i + 1 = k' := by lia
    exact (hi hs (by lia) rfl).succ

lemma sdIterIsSmall_zero_iff {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    SdIterIsSmall U s 0 ↔ s ∈ (toSSet.subcomplexOfSets U).obj _ := by
  simp [SdIterIsSmall]

include hU in
attribute [local instance] Convexity.ConvexSpace.ofModule in
open Convexity in
lemma exists_sdIterIsSmall {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    ∃ (k : ℕ), SdIterIsSmall U s k := by
  obtain ⟨f, rfl⟩ := (toSSetObjEquiv _ _).symm.surjective s
  let V (i : ι) : Set (StdSimplex ℝ (Fin (n + 1))) := f ⁻¹' (interior (U i))
  let α : StdSimplex ℝ (Fin (n + 1)) ≃ₜ (Set.range (StdSimplex.ι (α := Fin (n + 1)))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph
  have : CompactSpace (Set.range (StdSimplex.ι (α := Fin (n + 1)))) :=
    isCompact_iff_compactSpace.mp (isCompact_range (by fun_prop))
  let V' (i : ι) := α '' (V i)
  obtain ⟨ε, hε₀, hε⟩ := CompactSpace.lebesgue_number_lemma V'
    (fun i ↦ by simpa [V', V] using f.continuous.isOpen_preimage _ isOpen_interior)
    (by simp [V', V, ← Set.image_iUnion, ← Set.preimage_iUnion, hU.iUnion_interior])
  let s₀ := ConvexSpace.AffineMap.id (R := ℝ) (StdSimplex ℝ (Fin (n + 1)))
  suffices ∃ (k : ℕ), ∀ (σ : Fin k → Equiv.Perm (Fin (n + 1))),
    (StdSimplex.ι.comp (s₀.sdIter σ)).diam ≤ ε by
      obtain ⟨k, hk⟩ := this
      refine ⟨k, fun σ ↦ ?_⟩
      rw [toSSet.mem_subcomplexOfSets_iff]
      obtain ⟨i, hi⟩ := hε (Set.range (α ∘ s₀.sdIter σ))
        (Set.range_nonempty _) (by
          have := hk σ
          dsimp [ConvexSpace.AffineMap.diam, Metric.diam] at this ⊢
          rw [Set.range_comp, ← isometry_subtype_coe.ediam_image]
          convert this
          aesop)
      refine ⟨i, ?_⟩
      rintro _ ⟨x, rfl⟩
      refine interior_subset ?_
      simpa [V', V, toSSet.sdIter_toSSetObjEquiv_symm] using! hi (Set.mem_range_self x)
  let δ := (StdSimplex.ι.comp s₀).diam
  have hδ : 0 ≤ δ := (StdSimplex.ι.comp s₀).diam_nonneg
  obtain h | h := hδ.lt_or_eq'
  · have hε' : 0 < ε / δ := by positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε' (y := (n / (n + 1) : ℝ)) (by
      rw [div_lt_one (by positivity)]
      simp)
    refine ⟨k, fun σ ↦ ?_⟩
    rw [ConvexSpace.AffineMap.comp_sdIter]
    refine ((StdSimplex.ι.comp s₀).diam_sdIter_le σ).trans
      (le_of_le_of_eq (mul_le_mul_of_nonneg_right hk.le (ConvexSpace.AffineMap.diam_nonneg _))
      (div_mul_cancel₀ ε h.ne'))
  · exact ⟨0, by simp [δ, h, hε₀.le]⟩

include hU in
lemma nonempty_ofPred_sdIterIsSmall {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    (Set.ofPred (SdIterIsSmall U s)).Nonempty :=
  hU.exists_sdIterIsSmall s

/-- Given a family `U : ι → Set X` of subsets of a topological space `X` which
satisfy the condition `SmallSimplicesCondition U`, and `s` a singular
`n`-simplex of `X`, this is the smallest `k : ℕ` such that
the condition `SdIterIsSmall U s k` is satisfied, i.e. that the
`k`th iterated subdivisions of `s` all belong to some of the `U i`. -/
noncomputable def m {n : ℕ} (s : toSSet.obj X _⦋n⦌) : ℕ :=
  Nat.lt_wfRel.wf.min _ (hU.nonempty_ofPred_sdIterIsSmall s)

lemma sdIterIsSmall_m {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    SdIterIsSmall U s (hU.m s) :=
  Nat.lt_wfRel.wf.min_mem _ (hU.nonempty_ofPred_sdIterIsSmall s)

lemma sdIterIsSmall_iff_m_le {n : ℕ} (s : toSSet.obj X _⦋n⦌) (k : ℕ) :
    SdIterIsSmall U s k ↔ hU.m s ≤ k :=
  ⟨fun h ↦ WellFoundedLT.min_le h,
    fun h ↦ (hU.sdIterIsSmall_m s).of_le h⟩

lemma m_eq_zero_iff {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    hU.m s = 0 ↔ s ∈ (toSSet.subcomplexOfSets U).obj _ := by
  rw [← sdIterIsSmall_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ (by simp)⟩
  · simpa only [← h] using hU.sdIterIsSmall_m s
  · rwa [← sdIterIsSmall_iff_m_le]

lemma m_δ_le {n : ℕ} (s : toSSet.obj X _⦋n + 1⦌) (i : Fin (n + 2)) :
    hU.m ((toSSet.obj X).δ i s) ≤ hU.m s := by
  rw [← sdIterIsSmall_iff_m_le]
  exact (hU.sdIterIsSmall_m s).δ i

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{w} C] {R : C}

include hU

/-- Given a family `U : ι → Set X` of subsets of a topological space `X` which
satisfies the condition `SmallSimplicesCondition U`, this is the data
that is part of the homotopy involved in the definition of a retraction
`ρ' : X.singularChainComplex R ⟶ (toSSet.subcomplexOfSets U).toSSet.chainComplex R`
of the inclusion. -/
noncomputable def hρ (n : ℕ) :
    (X.singularChainComplex R).X n ⟶ (X.singularChainComplex R).X (n + 1) :=
  CategoryTheory.Limits.Sigma.desc (fun x ↦
    X.ιSingularChainComplex x ≫ (X.singularChainComplexHomotopyIdSdIter (hU.m x)).hom n (n + 1))

@[reassoc]
lemma ι_hρ {n : ℕ} (x : toSSet.obj X _⦋n⦌) :
    X.ιSingularChainComplex x ≫ hU.hρ (R := R) n =
      X.ιSingularChainComplex x ≫
        (X.singularChainComplexHomotopyIdSdIter (hU.m x)).hom n (n + 1) :=
  Sigma.ι_comp_desc ..

@[inherit_doc hρ]
noncomputable def hρ' (n m : ℕ) :
    (X.singularChainComplex R).X n ⟶ (X.singularChainComplex R).X m :=
  if h : n + 1 = m then hU.hρ n ≫ eqToHom (by simp [h]) else 0

@[simp]
lemma hρ'_eq (n : ℕ) : hU.hρ' (R := R) n (n + 1) = hU.hρ n := by simp [hρ']

lemma hρ'_zero (n m : ℕ) (h : n + 1 ≠ m) : hU.hρ' (R := R) n m = 0 := by grind [hρ']

/-- Auxiliary definition for
`ρ : X.singularChainComplex R ⟶ (toSSet.subcomplexOfSets U).toSSet.chainComplex R`. -/
noncomputable def ρ' :
    X.singularChainComplex R ⟶ X.singularChainComplex R :=
  𝟙 _ - _root_.Homotopy.nullHomotopicMap hU.hρ'

lemma ρ'_eq_sub :
    hU.ρ' = 𝟙 (X.singularChainComplex R) - _root_.Homotopy.nullHomotopicMap hU.hρ' := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The morphism `ρ'` is homotopic to the identity. -/
noncomputable def homotopyρ'Id :
    _root_.Homotopy hU.ρ' (𝟙 (X.singularChainComplex R)) :=
  (_root_.Homotopy.equivSubZero.symm
    (.trans (.ofEq (by simp [ρ'_eq_sub])) (.nullHomotopy hU.hρ' hU.hρ'_zero))).symm

@[reassoc]
lemma ι_ρ'_f {n : ℕ} (x : (toSSet.obj X) _⦋n⦌)
    (hx : x ∈ (toSSet.subcomplexOfSets U).obj _) :
    X.ιSingularChainComplex (R := R) x ≫ hU.ρ'.f n = X.ιSingularChainComplex x := by
  dsimp [ρ'_eq_sub]
  simp only [Preadditive.comp_sub, Category.comp_id, sub_eq_self]
  replace hx := (hU.m_eq_zero_iff x).2 hx
  obtain _ | n := n
  · simp [ChainComplex.nullHomotopicMap_f_zero, ι_hρ_assoc,
      hx, singularChainComplexHomotopyIdSdIter_hom]
  · rw [ChainComplex.nullHomotopicMap_f_succ]
    simp only [hρ'_eq, Preadditive.comp_add, ι_singularChainComplex_d_assoc, Int.reduceNeg,
      Preadditive.sum_comp, Linear.smul_comp, ι_hρ_assoc]
    rw [Finset.sum_eq_zero (fun i hi ↦ ?_), hx]
    · simp [singularChainComplexHomotopyIdSdIter_hom]
    · rw [ι_hρ, singularChainComplexHomotopyIdSdIter_hom,
        Finset.sum_eq_zero (fun ⟨j, hj⟩ _ ↦ by have := hU.m_δ_le x i; lia), comp_zero, smul_zero]

@[simp]
lemma ρ'_zero : hU.ρ'.f 0 = 𝟙 ((X.singularChainComplex R).X 0) :=
  singularChainComplexX_hom_ext (fun x ↦ by
    rw [Category.comp_id, ι_ρ'_f]
    simp [hU.subcomplexOfSets_obj_zero])

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma chainComplexMap_ι_ρ' :
    SSet.chainComplexMap
      (TopCat.toSSet.subcomplexOfSets U).ι R ≫ hU.ρ' =
        SSet.chainComplexMap (toSSet.subcomplexOfSets U).ι R := by
  ext n ⟨x, hx⟩
  simpa using! hU.ι_ρ'_f x hx

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ι_singularChainComplexSdIter_π_eq_zero
    {n : ℕ} (x : (toSSet.obj X) _⦋n⦌) (k : ℕ) (hk : hU.m x ≤ k) :
    X.ιSingularChainComplex x ≫ (X.singularChainComplexSdIter k).f n ≫
      ((sSetPairOfSets U).chainComplexπ R).f n = 0 := by
  simp only [ι_singularChainComplexSdIter_f_assoc,
    Preadditive.sum_comp, Linear.units_smul_comp]
  rw [Finset.sum_eq_zero]
  intro σ _
  erw [SSetPair.ιChainComplex_π_f_eq_zero_of_subcomplex _ _ _
    ((hU.sdIterIsSmall_m x).of_le hk σ)]
  rw [smul_zero]

-- to be moved, as it does not depend on `hU`
variable (U) in
omit hU in
set_option backward.isDefEq.respectTransparency false in -- necessary for `reassoc`
@[reassoc (attr := simp)]
lemma map_subtypeVal_chainComplexπ (i : ι) (n : ℕ) :
    (singularChainComplexMap (ofHom (X := U i) (Y := X)
      ⟨Subtype.val, by fun_prop⟩) R).f n ≫
    ((sSetPairOfSets U).chainComplexπ R).f n = 0 :=
  singularChainComplexX_hom_ext (fun x ↦ by
    simp only [ι_singularChainComplexMap_assoc, comp_zero]
    apply SSetPair.ιChainComplex_π_f_eq_zero_of_subcomplex
    rw [toSSet.mem_subcomplexOfSets_iff']
    exact ⟨i, _, rfl⟩)

-- to be moved, as it does not depend on `hU`
variable (U) in
omit hU in
set_option backward.isDefEq.respectTransparency false in -- necessary for `reassoc`
@[reassoc]
lemma ι_singularChainComplexHomotopyIdSd_hom_π_eq_zero
    {n : ℕ} (x : (toSSet.obj X) _⦋n⦌) (hx : x ∈ (toSSet.subcomplexOfSets U).obj _) :
    X.ιSingularChainComplex x ≫
      X.singularChainComplexHomotopyIdSd.hom n (n + 1) ≫
        ((sSetPairOfSets U).chainComplexπ R).f (n + 1) = 0 := by
  rw [toSSet.mem_subcomplexOfSets_iff'] at hx
  obtain ⟨i, f, rfl⟩ := hx
  simp [ι_map_app_singularChainComplexHomotopyIdSd_hom_assoc]

set_option backward.isDefEq.respectTransparency false in -- necessary for `reassoc`
@[reassoc]
lemma ι_singularChainComplexSdIter_homotopyIdSd_hom_π_eq_zero
    {n : ℕ} (x : (toSSet.obj X) _⦋n⦌) (k : ℕ) (hk : hU.m x ≤ k) :
    X.ιSingularChainComplex x ≫ (X.singularChainComplexSdIter k).f n ≫
      X.singularChainComplexHomotopyIdSd.hom n (n + 1) ≫
      ((sSetPairOfSets U).chainComplexπ R).f (n + 1) = 0 := by
  simp only [ι_singularChainComplexSdIter_f_assoc,
    Preadditive.sum_comp, Linear.units_smul_comp]
  rw [Finset.sum_eq_zero]
  intro σ _
  rw [ι_singularChainComplexHomotopyIdSd_hom_π_eq_zero _ _
    ((hU.sdIterIsSmall_m x).of_le hk σ), smul_zero]

set_option backward.isDefEq.respectTransparency false in -- necessary for `reassoc`
@[reassoc]
lemma ι_comp_sdIter_f_sub_ρ' {n : ℕ} (x : toSSet.obj X _⦋n + 1⦌) :
    X.ιSingularChainComplex (R := R) x ≫
        ((X.singularChainComplexSdIter (hU.m x)).f (n + 1) - hU.ρ'.f (n + 1)) =
    ∑ (i : Fin (n + 2)),
      ∑ (j : Fin (hU.m x)) with hU.m ((toSSet.obj X).δ i x) ≤ j.val,
        (-1) ^ (i.val + 1) • X.ιSingularChainComplex ((toSSet.obj X).δ i x) ≫
          (X.singularChainComplexSdIter j.val).f n ≫
            X.singularChainComplexHomotopyIdSd.hom _ _ := by
  calc
    _ = X.ιSingularChainComplex x ≫ (_root_.Homotopy.nullHomotopicMap (hU.hρ' -
        (X.singularChainComplexHomotopyIdSdIter (hU.m x)).hom)).f (n + 1) := by
      simp [ρ'_eq_sub,
        (X.singularChainComplexHomotopyIdSdIter (hU.m x)).eq_sub_nullHomotopicMap]
    _ = X.ιSingularChainComplex x ≫
          (X.singularChainComplex R).d (n + 1) n ≫
            (hU.hρ n - (X.singularChainComplexHomotopyIdSdIter (hU.m x)).hom n (n + 1)) := by
        simp [ChainComplex.nullHomotopicMap_f_succ, hρ]
    _ = _ := by
      rw [ι_singularChainComplex_d_assoc, Preadditive.sum_comp]
      congr
      ext i
      rw [Linear.smul_comp, ← Finset.smul_sum, pow_succ, ← smul_smul, neg_smul, one_smul]
      congr 1
      generalize hy : (toSSet.obj X).δ i x = y
      have hy' : hU.m y ≤ hU.m x := by simpa [← hy] using hU.m_δ_le x i
      let t (j : Fin (hU.m x)) :=
        X.ιSingularChainComplex y ≫ (X.singularChainComplexSdIter (R := R) j.val).f n ≫
          X.singularChainComplexHomotopyIdSd.hom _ (n + 1)
      calc
        _ = ∑ (j : Fin (hU.m y)), t (j.castLE hy') - ∑ j, t j  := by
          rw [Preadditive.comp_sub, singularChainComplexHomotopyIdSdIter_hom,
            Preadditive.comp_sum, ι_hρ, singularChainComplexHomotopyIdSdIter_hom,
            Preadditive.comp_sum]
          dsimp [t]
        _ = - ∑ (j : Fin (hU.m x)) with hU.m y ≤ j.val, t j := by
          rw [Fin.sum_univ_eq_sum_of_le _ _ hy']
          abel

set_option backward.isDefEq.respectTransparency false in -- necessary for `reassoc`
@[reassoc]
lemma ι_ρ'_f_π_f {n : ℕ} (x : toSSet.obj X _⦋n⦌) :
  X.ιSingularChainComplex x ≫ hU.ρ'.f n ≫ ((sSetPairOfSets U).chainComplexπ R).f n =
    X.ιSingularChainComplex x ≫
      (X.singularChainComplexSdIter (hU.m x)).f n ≫
        ((sSetPairOfSets U).chainComplexπ R).f n := by
  obtain _ | n := n
  · simp
  · symm
    rw [← sub_eq_zero, ← Preadditive.comp_sub, ← Preadditive.sub_comp,
      hU.ι_comp_sdIter_f_sub_ρ'_assoc]
    simp only [Preadditive.sum_comp]
    refine Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun ⟨j, hj⟩ hj' ↦ ?_))
    rw [Linear.smul_comp, Category.assoc, Category.assoc,
      hU.ι_singularChainComplexSdIter_homotopyIdSd_hom_π_eq_zero, smul_zero]
    simpa using hj'

set_option backward.isDefEq.respectTransparency false in -- necessary for `reassoc`
@[reassoc (attr := simp)]
lemma ρ'_f_chainComplexπ_f (n : ℕ) :
    hU.ρ'.f n ≫ ((sSetPairOfSets U).chainComplexπ R).f n = 0 := by
  refine singularChainComplexX_hom_ext (fun x ↦ ?_)
  rw [ι_ρ'_f_π_f, comp_zero,
    hU.ι_singularChainComplexSdIter_π_eq_zero _ _ (by simp)]

set_option backward.isDefEq.respectTransparency false in -- necessary for `reassoc`
@[reassoc (attr := simp)]
lemma ρ'_chainComplexπ :
    hU.ρ' ≫ (sSetPairOfSets U).chainComplexπ R = 0 := by
  cat_disch

/-- Given a family `U : ι → Set X` of subsets of a topological space `X` which
satisfies the condition `SmallSimplicesCondition U`, this is the retraction
`X.singularChainComplex R ⟶ (toSSet.subcomplexOfSets U).toSSet.chainComplex R`
to the inclusion that is part of the definition of the homotopy equivalence
`homotopyEquiv` (see below) between `(toSSet.subcomplexOfSets U).toSSet.chainComplex R`
and the singular chain complex of `X`. -/
@[no_expose]
noncomputable def ρ :
    X.singularChainComplex R ⟶
      (toSSet.subcomplexOfSets U).toSSet.chainComplex R :=
  (KernelFork.IsLimit.lift'
    ((sSetPairOfSets U).isLimitKernelForkChainComplex R) _ hU.ρ'_chainComplexπ).1

@[reassoc (attr := simp)]
lemma ρ'_ι :
    hU.ρ ≫ SSet.chainComplexMap
      (TopCat.toSSet.subcomplexOfSets U).ι R = hU.ρ' :=
  (KernelFork.IsLimit.lift'
    ((sSetPairOfSets U).isLimitKernelForkChainComplex R) _ hU.ρ'_chainComplexπ).2

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma ι_ρ :
    SSet.chainComplexMap
      (TopCat.toSSet.subcomplexOfSets U).ι R ≫ hU.ρ = 𝟙 _ := by
  simp [← cancel_mono (SSet.chainComplexMap (TopCat.toSSet.subcomplexOfSets U).ι R)]

variable (R) in
set_option backward.isDefEq.respectTransparency false in
/-- Given a family `U : ι → Set X` of subsets of a topological space `X` which
satisfies the condition `SmallSimplicesCondition U`, the inclusion of
`(toSSet.subcomplexOfSets U).toSSet.chainComplex R` in the singular chain
complex of `X` is an homotopy equivalence. -/
@[simps]
noncomputable def homotopyEquiv :
    HomotopyEquiv
      ((toSSet.subcomplexOfSets U).toSSet.chainComplex R)
      (X.singularChainComplex R) where
  hom := SSet.chainComplexMap (TopCat.toSSet.subcomplexOfSets U).ι R
  inv := hU.ρ
  homotopyHomInvId := .ofEq (by simp)
  homotopyInvHomId := .trans (.ofEq (by simp)) hU.homotopyρ'Id

variable (R) in
@[inherit_doc homotopyEquiv]
lemma homotopyEquivalences :
    homotopyEquivalences _ _
      (SSet.chainComplexMap (TopCat.toSSet.subcomplexOfSets U).ι R) :=
  ⟨hU.homotopyEquiv R, rfl⟩

end SmallSimplicesCondition

end TopCat

end -- Excision.SmallSimplices

/- Authored internal adapters: actual subspace inclusions, their simplicial
range isomorphisms, and preservation of the binary pushout on chains. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 0
open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial
namespace BinarySingularDescent
noncomputable abbrev Q := ModuleCat.of Rat Rat
noncomputable abbrev C := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj Q
noncomputable abbrev F := (SSet.chainComplexFunctor (ModuleCat.{0} Rat)).obj Q
noncomputable def inclusion {X : TopCat.{0}} (V : Set X) : TopCat.of V ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
lemma singular_mono {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono (TopCat.toSSet.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro ⟨⟨n⟩⟩
  rw [CategoryTheory.mono_iff_injective]
  intro x y h
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext t
  exact hf (DFunLike.congr_fun ((TopCat.toSSetObjEquiv Y (op ⦋n⦌)).congr_arg h) t)
noncomputable def subspaceIso {X : TopCat.{0}} (V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ≅ (TopCat.toSSet.subcomplexOfSet V).toSSet := by
  letI : Mono (TopCat.toSSet.map (inclusion V)) := singular_mono _ Subtype.val_injective
  exact asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (inclusion V)))
@[reassoc (attr := simp)]
lemma subspaceIso_ι {X : TopCat.{0}} (V : Set X) :
    (subspaceIso V).hom ≫ (TopCat.toSSet.subcomplexOfSet V).ι =
      TopCat.toSSet.map (inclusion V) := rfl
instance chainPreservesPushouts : PreservesColimitsOfShape WalkingSpan F := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation _ _).obj (op (SimplexCategory.mk n)) ⋙ (sigmaConst.obj Q))
  infer_instance
noncomputable def leftMap {X : TopCat.{0}} (A B : Set X) :
    TopCat.toSSet.obj (TopCat.of A) ⟶
      (TopCat.toSSet.subcomplexOfSet A ⊔ TopCat.toSSet.subcomplexOfSet B).toSSet :=
  (subspaceIso A).hom ≫ SSet.Subcomplex.homOfLE le_sup_left
noncomputable def rightMap {X : TopCat.{0}} (A B : Set X) :
    TopCat.toSSet.obj (TopCat.of B) ⟶
      (TopCat.toSSet.subcomplexOfSet A ⊔ TopCat.toSSet.subcomplexOfSet B).toSSet :=
  (subspaceIso B).hom ≫ SSet.Subcomplex.homOfLE le_sup_right
lemma singularPushout (X : TopCat.{0}) (A B : Set X) :
    IsPushout
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : A ∩ B ⊆ A))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B))))
      (leftMap A B) (rightMap A B) := by
  let SA := TopCat.toSSet.subcomplexOfSet A
  let SB := TopCat.toSSet.subcomplexOfSet B
  let sq : (SA ⊓ SB).BicartSq SA SB (SA ⊔ SB) := ⟨rfl, rfl⟩
  let eI := subspaceIso (A ∩ B) ≪≫
    SSet.Subcomplex.eqToIso (TopCat.toSSet.subcomplexOfSet_inter A B)
  apply sq.isPushout.of_iso' eI (subspaceIso A) (subspaceIso B) (Iso.refl _)
  · apply (cancel_mono SA.ι).1
    simp only [eI, SA, SB, Iso.trans_hom, SSet.Subcomplex.eqToIso_hom, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, subspaceIso_ι, ← Functor.map_comp]
    rfl
  · apply (cancel_mono SB.ι).1
    simp only [eI, SA, SB, Iso.trans_hom, SSet.Subcomplex.eqToIso_hom, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, subspaceIso_ι, ← Functor.map_comp]
    rfl
  · rfl
  · rfl
end BinarySingularDescent

theorem singularOpenCoverCokernelDescent :
let C : CategoryTheory.Functor TopCat.{0} (ChainComplex (ModuleCat.{0} Rat) Nat) :=
    (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
      (ModuleCat.of Rat Rat)
  ∀ (X : TopCat.{0}) (A B : Set X),
    IsOpen A → IsOpen B → A ∪ B = Set.univ →
    let I : TopCat.{0} := TopCat.of {x : X // x ∈ A ∩ B}
    let TA : TopCat.{0} := TopCat.of A
    let TB : TopCat.{0} := TopCat.of B
    let i : TopCat.Hom I TA := TopCat.ofHom
      (ContinuousMap.inclusion Set.inter_subset_left)
    let j : TopCat.Hom I TB := TopCat.ofHom
      (ContinuousMap.inclusion Set.inter_subset_right)
    let a : TopCat.Hom TA X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let b : TopCat.Hom TB X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let f := CategoryTheory.Limits.biprod.lift (C.map i) (-(C.map j))
    ∃ e : CategoryTheory.Limits.cokernel f ⟶ C.obj X,
      CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.cokernel.π f) e =
        CategoryTheory.Limits.biprod.desc (C.map a) (C.map b) ∧
      ∀ n : Nat, CategoryTheory.IsIso (HomologicalComplex.homologyMap e n) :=
by
  classical
  -- Research insight 02, numbered step 4: supply its chain-level open-cover
  -- input before using the long exact sequence.  The report cites classical
  -- Mayer--Vietoris; here subdivision proves the needed small-chain comparison
  -- directly.  No Mayer--Vietoris conclusion is assumed.
  change ∀ (X : TopCat.{0}) (A B : Set X), IsOpen A → IsOpen B → A ∪ B = Set.univ → _
  intro X A B hA hB hAB
  dsimp only
  let SA := TopCat.toSSet.subcomplexOfSet A
  let SB := TopCat.toSSet.subcomplexOfSet B
  let S := SA ⊔ SB
  let i : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of A :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let j : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of B :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let f := biprod.lift (BinarySingularDescent.C.map i) (-(BinarySingularDescent.C.map j))
  -- The algebraic pushout is the actual cokernel of (i_*,-j_*).
  -- Passing through subcomplex ranges respects the actual subspace maps.
  have hp := (BinarySingularDescent.singularPushout X A B).map BinarySingularDescent.F
  let q := biprod.desc
    (BinarySingularDescent.F.map (BinarySingularDescent.leftMap A B))
    (BinarySingularDescent.F.map (BinarySingularDescent.rightMap A B))
  have hq : IsColimit (CokernelCofork.ofπ q (by
      exact hp.cokernelCofork.condition)) := hp.isColimitCokernelCofork
  let E : cokernel f ≅ S.toSSet.chainComplex BinarySingularDescent.Q :=
    (cokernelIsCokernel f).coconePointUniqueUpToIso hq
  have hE : cokernel.π f ≫ E.hom = q :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f) hq WalkingParallelPair.one
  -- Openness and the cover hypothesis are used precisely in the small-simplices
  -- theorem.  Its chain homotopy equivalence includes ordinary degree zero;
  -- neither connectedness nor a nonempty intersection is needed.
  have hU : TopCat.SmallSimplicesCondition (Bool.rec A B) := by
    apply TopCat.SmallSimplicesCondition.of_isOpen
    · intro b; cases b <;> assumption
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ A ∪ B := by rw [hAB]; trivial
      rcases hx with hx | hx
      · exact ⟨false, hx⟩
      · exact ⟨true, hx⟩
  have hS : TopCat.toSSet.subcomplexOfSets (Bool.rec A B) = S :=
    TopCat.toSSet.subcomplexOfSets_bool _
  let t : S.toSSet.chainComplex BinarySingularDescent.Q ⟶ BinarySingularDescent.C.obj X :=
    SSet.chainComplexMap S.ι BinarySingularDescent.Q
  have ht : ∀ n : Nat, IsIso (HomologicalComplex.homologyMap t n) := by
    intro n
    obtain ⟨h, hh⟩ := hU.homotopyEquivalences BinarySingularDescent.Q
    have hi : IsIso (HomologicalComplex.homologyMap h.hom n) :=
      (h.toHomologyIso n).isIso_hom
    rw [hh] at hi
    have hi' : IsIso (HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.subcomplexOfSets (Bool.rec A B)).ι
          BinarySingularDescent.Q) n) := hi
    rw [hS] at hi'
    exact hi' 
  -- These identities identify the two maps into small chains with the
  -- actual subspace inclusions after composing with the small-chain inclusion.
  have hleft : BinarySingularDescent.leftMap A B ≫ S.ι =
      TopCat.toSSet.map (BinarySingularDescent.inclusion A) := by
    change ((BinarySingularDescent.subspaceIso A).hom ≫
      SSet.Subcomplex.homOfLE le_sup_left) ≫ S.ι = _
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι,
      BinarySingularDescent.subspaceIso_ι]
  have hright : BinarySingularDescent.rightMap A B ≫ S.ι =
      TopCat.toSSet.map (BinarySingularDescent.inclusion B) := by
    change ((BinarySingularDescent.subspaceIso B).hom ≫
      SSet.Subcomplex.homOfLE le_sup_right) ≫ S.ι = _
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι,
      BinarySingularDescent.subspaceIso_ι]
  let e := E.hom ≫ t
  refine ⟨e, ?_, ?_⟩
  · change cokernel.π f ≫ (E.hom ≫ t) = _
    rw [← Category.assoc, hE]
    apply biprod.hom_ext'
    · simp only [q, biprod.inl_desc_assoc, biprod.inl_desc]
      change BinarySingularDescent.F.map (BinarySingularDescent.leftMap A B) ≫
          BinarySingularDescent.F.map S.ι =
        BinarySingularDescent.F.map (TopCat.toSSet.map (BinarySingularDescent.inclusion A))
      rw [← Functor.map_comp, hleft]
    · simp only [q, biprod.inr_desc_assoc, biprod.inr_desc]
      change BinarySingularDescent.F.map (BinarySingularDescent.rightMap A B) ≫
          BinarySingularDescent.F.map S.ι =
        BinarySingularDescent.F.map (TopCat.toSSet.map (BinarySingularDescent.inclusion B))
      rw [← Functor.map_comp, hright]
  · intro n
    change IsIso (HomologicalComplex.homologyMap (E.hom ≫ t) n)
    rw [HomologicalComplex.homologyMap_comp]
    let := ht n
    infer_instance

#print axioms singularOpenCoverCokernelDescent

theorem checkedEndpoint :
let C : CategoryTheory.Functor TopCat.{0} (ChainComplex (ModuleCat.{0} Rat) Nat) :=
    (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
      (ModuleCat.of Rat Rat)
  ∀ (X : TopCat.{0}) (A B : Set X),
    IsOpen A → IsOpen B → A ∪ B = Set.univ →
    let I : TopCat.{0} := TopCat.of {x : X // x ∈ A ∩ B}
    let TA : TopCat.{0} := TopCat.of A
    let TB : TopCat.{0} := TopCat.of B
    let i : TopCat.Hom I TA := TopCat.ofHom
      (ContinuousMap.inclusion Set.inter_subset_left)
    let j : TopCat.Hom I TB := TopCat.ofHom
      (ContinuousMap.inclusion Set.inter_subset_right)
    let a : TopCat.Hom TA X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let b : TopCat.Hom TB X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let f := CategoryTheory.Limits.biprod.lift (C.map i) (-(C.map j))
    ∃ e : CategoryTheory.Limits.cokernel f ⟶ C.obj X,
      CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.cokernel.π f) e =
        CategoryTheory.Limits.biprod.desc (C.map a) (C.map b) ∧
      ∀ n : Nat, CategoryTheory.IsIso (HomologicalComplex.homologyMap e n) := singularOpenCoverCokernelDescent

#print axioms checkedEndpoint
