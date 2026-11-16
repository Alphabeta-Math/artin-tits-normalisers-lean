import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Convexity Opposite
open scoped Simplicial

namespace SingularNerve

/- Source inspiration: Alphabeta Math, Research insight 01, Argument and next steps,
numbered step 1 and D-group-cohomology:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
We construct the actual singular-to-topological-groupoid nerve map. This replaces the
resolution shorthand only for this geometric helper; no cohomology equivalence is assumed. -/

/-- The affine segment, oriented from x at time 0 to y at time 1. -/
noncomputable def segment {M : Type} (x y : StdSimplex ℝ M) : Path x y where
  toFun t := convexCombPair (R := ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y
  continuous_toFun := StdSimplex.continuous_convexCombPair x y
  source' := by simp
  target' := by simp

/-- Explicit linear homotopy relative to both endpoints, inside the actual simplex. -/
noncomputable def linearHomotopy {M : Type} [Finite M]
    {x y : StdSimplex ℝ M} (p q : Path x y) : p.Homotopy q where
  toFun z := convexCombPair (R := ℝ) (unitInterval.symm z.1) z.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (p z.2) (q z.2)
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_def, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      unitInterval.coe_symm_eq]
    fun_prop
  map_zero_left := by intro t; simp
  map_one_left := by intro t; simp
  prop' := by
    intro t z hz
    rcases hz with hz | hz
    · subst z; simp
    · obtain rfl := Set.mem_singleton_iff.mp hz; simp

/-- The triangle homotopy contracts the two consecutive affine edges to the direct edge. -/
noncomputable def triangle {M : Type} [Finite M] (x y z : StdSimplex ℝ M) :
    ((segment x y).trans (segment y z)).Homotopy (segment x z) :=
  linearHomotopy _ _

/-- The functor of all vertices and oriented affine edges of a singular simplex. -/
noncomputable def simplex {B : TopCat.{0}} {n : Nat}
    (s : C(StdSimplex ℝ (Fin (n + 1)), B)) : Fin (n + 1) ⥤ FundamentalGroupoid B where
  obj i := ⟨s (.single i)⟩
  map {i j} _ := Path.Homotopic.Quotient.mk
    ((segment (.single i) (.single j)).map s.continuous)
  map_id i := by
    apply Quotient.sound
    exact ⟨(linearHomotopy (segment (.single i) (.single i)) (Path.refl _)).map s⟩
  map_comp {i j k} _ _ := by
    change Path.Homotopic.Quotient.mk _ =
      (Path.Homotopic.Quotient.mk _).trans (Path.Homotopic.Quotient.mk _)
    rw [← Path.Homotopic.Quotient.mk_trans]
    apply Quotient.sound
    rw [← Path.map_trans]
    exact ⟨((triangle (.single i) (.single j) (.single k)).symm).map s⟩

/-- Compatibility with every monotone vertex map; this includes surjections (degeneracies). -/
theorem simplex_precomp {B : TopCat.{0}} {n m : Nat}
    (a : Fin (n + 1) →o Fin (m + 1))
    (s : C(StdSimplex ℝ (Fin (m + 1)), B)) :
    simplex (s.comp ⟨StdSimplex.map a, StdSimplex.continuous_map ℝ a⟩) =
      a.monotone.functor ⋙ simplex s := by
  refine CategoryTheory.Functor.ext
    (fun i => congrArg FundamentalGroupoid.mk (congrArg s (StdSimplex.map_single i a))) ?_
  intro i j h
  dsimp [simplex]
  rw [FundamentalGroupoid.conj_eqToHom, ← Path.Homotopic.Quotient.mk_cast]
  congr 1
  ext t
  change s (StdSimplex.map a (convexCombPair (R := ℝ) _ _ _ _ _ _ _)) =
    s (convexCombPair (R := ℝ) _ _ _ _ _ _ _)
  rw [(StdSimplex.isAffineMap_map ℝ a).map_convexCombPair]
  all_goals simp only [StdSimplex.map_single]

/-- Strict compatibility with postcomposition by an arbitrary continuous map. -/
theorem simplex_postcomp {B C : TopCat.{0}} {n : Nat}
    (s : C(StdSimplex ℝ (Fin (n + 1)), B)) (f : C(B, C)) :
    simplex (f.comp s) = simplex s ⋙ FundamentalGroupoid.map f := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j h
  dsimp [simplex]
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- The canonical simplicial map to the nerve of the topological fundamental groupoid. -/
noncomputable def eta (B : TopCat.{0}) :
    TopCat.toSSet.obj B ⟶ CategoryTheory.nerve (FundamentalGroupoid B) where
  app n := ↾fun s => simplex (B.toSSetObjEquiv n s)
  naturality {n m} a := by
    apply ConcreteCategory.hom_ext
    intro s
    exact simplex_precomp a.unop.toOrderHom (B.toSSetObjEquiv n s)

/-- Naturality is equality of simplicial maps, simultaneously for all spaces. -/
theorem eta_naturality {B C : TopCat.{0}} (f : C(B, C)) :
    eta B ≫ CategoryTheory.nerveMap (FundamentalGroupoid.map f) =
      TopCat.toSSet.map (TopCat.ofHom f) ≫ eta C := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact (simplex_postcomp (B.toSSetObjEquiv n s) f).symm

/-- The literal oriented singular edge, before taking its homotopy class. -/
noncomputable def edge {B : TopCat.{0}} {n : Nat}
    (s : (TopCat.toSSet.obj B).obj (op ⦋n⦌)) (i j : Fin (n + 1)) :
    Path (B.toSSetObjEquiv _ s (.single i)) (B.toSSetObjEquiv _ s (.single j)) :=
  (segment (.single i) (.single j)).map (B.toSSetObjEquiv _ s).continuous

/-- Time 0 is vertex i and time 1 is vertex j: the barycentric weights are 1-t and t. -/
theorem edge_apply {B : TopCat.{0}} {n : Nat}
    (s : (TopCat.toSSet.obj B).obj (op ⦋n⦌)) (i j : Fin (n + 1))
    (t : unitInterval) :
    edge s i j t = B.toSSetObjEquiv _ s
      (StdSimplex.duple i j (unitInterval.nonneg (unitInterval.symm t))
        (unitInterval.nonneg t) (by simp)) := by
  change B.toSSetObjEquiv _ s (convexCombPair (R := ℝ) _ _ _ _ _ _ _) = _
  congr 1
  ext k
  simp [StdSimplex.weights_convexCombPair, StdSimplex.duple, StdSimplex.single]

/-- The actual triangle homotopy after applying the singular simplex. -/
noncomputable def edge_triangle {B : TopCat.{0}} {n : Nat}
    (s : (TopCat.toSSet.obj B).obj (op ⦋n⦌)) (i j k : Fin (n + 1)) :
    ((edge s i j).trans (edge s j k)).Homotopy (edge s i k) := by
  simpa only [edge, ← Path.map_trans] using
    (triangle (.single i) (.single j) (.single k)).map (B.toSSetObjEquiv _ s)

/-- Every vertex is the actual image of the corresponding topological simplex vertex. -/
theorem eta_obj {B : TopCat.{0}} {n : Nat}
    (s : (TopCat.toSSet.obj B).obj (op ⦋n⦌)) (i : Fin (n + 1)) :
    ((eta B).app (op ⦋n⦌) s).obj i =
      FundamentalGroupoid.mk (B.toSSetObjEquiv _ s (.single i)) := rfl

/-- Each nerve morphism is the homotopy class of the actual oriented affine edge. -/
theorem eta_map {B : TopCat.{0}} {n : Nat}
    (s : (TopCat.toSSet.obj B).obj (op ⦋n⦌))
    {i j : Fin (n + 1)} (hij : i ⟶ j) :
    ((eta B).app (op ⦋n⦌) s).map hij = Path.Homotopic.Quotient.mk (edge s i j) := rfl

/-- In particular, the arrow of a singular 1-simplex is oriented from vertex 0 to vertex 1. -/
theorem eta_edge {B : TopCat.{0}}
    (s : (TopCat.toSSet.obj B).obj (op ⦋1⦌)) :
    ((eta B).app (op ⦋1⦌) s).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) =
      Path.Homotopic.Quotient.mk (edge s 0 1) := rfl

end SingularNerve
