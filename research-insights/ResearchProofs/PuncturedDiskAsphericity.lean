import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ResearchProofs.FinitePlanarRoundMeridianBouquetComparison

set_option maxHeartbeats 2000000

/- Verification in this continuation: Complete.lean compiled successfully with
Lean 4.36.0-rc2 and the prescribed project imports plus the proved prerequisite,
using --trust=0. The complete theorem's printed axioms are exactly
[propext, Classical.choice, Quot.sound]. No additional prerequisite is required.
The upstream Bouquet.lean at the recorded GitHub revision was retrieved again;
its SHA256 matches PuncturedGraphModule07. The pinned Mathlib InducedMaps.lean
was searched for the cited homotopy invariance and cylinder boundary proofs.
-/
/-
Proof of the accepted PuncturedDiskAsphericity endpoint, unchanged.
Alphabeta numbered steps: https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles
Steps 1.2--5.1 geometry is supplied by the proved prerequisite
FinitePlanarRoundMeridianBouquetComparison; its hypotheses are discharged
by the configuration injectivity supplied in the endpoint.
Steps 1.4, 2.2, 3.2: instead of assuming a Cayley cover or its contraction,
use the explicit graph path-cover, its proved evenly covered neighborhoods,
and its explicit arborescence contraction, then transport every basepoint.
Steps 1.1, 5.1, 6.1: a radial image of a round meridian need not itself
be round; the explicit cylinder and its seam prove the needed based
homotopy to the exact accepted counterclockwise round formula.

Literature qualifications (source URL above):
(1) Step 2.2 says finite-subgraph continuity implies continuity because
"continuity is local". That inference alone does not establish continuity
for a weak graph realization. Disposition: the imported/adapted external
TreeContraction construction proves quotient-product descent explicitly.
(2) Statement and final sentence of 6.1 claim no choice axiom is used.
Evidence: this formal implementation uses Classical.choose in tree
arborescence/lifting constructions and its printed axiom footprint contains
Classical.choice. Disposition: no choice-free implementation is claimed;
the accepted Lean proposition is proved with the pinned library foundations.

External graph proof: Arthur742Ramos/presentation-complex-lean,
revision aa11639b7f616a7b3e688c6261c94f59b15167dc, Apache-2.0.
The eight embedded modules retain source comments and are adapted only by
the recorded Lean 4.36 compatibility patch and removal of module/import
headers for this support block. Full per-file provenance is in JSON.
Locally generated ExactWedge, Meridian, assembly and transfer code is internal.
-/
namespace PuncturedDiskProof
set_option maxHeartbeats 4000000


section
/- Source component: external-src/FiniteGraphFreeGroup/Proof.lean -/


/-
Adapted minimal arbitrary-graph interface from Arthur742Ramos/finite-graph-fundamental-group
commit dd57e3ab8bc5a7042fcc5498e778b008d87ac032, Apache-2.0.
Finite-rank spanning-tree/counting wrappers are intentionally excluded.
-/

open CategoryTheory Quiver
noncomputable section
universe u
namespace FiniteGraphFreeGroup
class WeaklyConnected (V : Type u) [Quiver.{u} V] : Prop where
  path : ∀ a b : V,
    Nonempty (@Quiver.Path (Symmetrify V) (Quiver.symmetrifyQuiver V) a b)
abbrev graphFundamentalGroup {V : Type u} [Quiver.{u} V] (root : V) :=
  End ((Quiver.FreeGroupoid.of V).obj root)
/-- An arborescence cannot contain an edge and its formal reverse. -/
lemma no_reverse_edges {V : Type u} [Quiver.{u} V]
    (T : WideSubquiver (Symmetrify V)) [hT : @Arborescence T T.quiver]
    {a b : V} (e : @Quiver.Hom V _ a b)
    (h₁ : Sum.inl e ∈ T a b) (h₂ : Sum.inr e ∈ T b a) : False := by
  let p : @Quiver.Path T T.quiver hT.root a := (hT.uniquePath a).default
  let q : @Quiver.Path T T.quiver hT.root b := (hT.uniquePath b).default
  let f : @Quiver.Hom T T.quiver a b := ⟨Sum.inl e, h₁⟩
  let g : @Quiver.Hom T T.quiver b a := ⟨Sum.inr e, h₂⟩
  have hpq : q = p.cons f := ((hT.uniquePath b).uniq _).symm
  have hqp : p = q.cons g := ((hT.uniquePath a).uniq _).symm
  have hpq_len : q.length = p.length + 1 :=
    congrArg (@Quiver.Path.length T T.quiver hT.root b) hpq
  have hqp_len : p.length = q.length + 1 :=
    congrArg (@Quiver.Path.length T T.quiver hT.root a) hqp
  omega
end FiniteGraphFreeGroup

end
end


section
/- Source component: external-src/FiniteGraphFreeGroup/Cover.lean -/




open CategoryTheory Quiver

noncomputable section

universe u

namespace FiniteGraphFreeGroup

/-!
# The path-lifting cover

For a root `r`, a vertex of the cover remembers both a graph vertex `v` and a
morphism from `r` to `v` in the free groupoid.  An edge is a base edge whose
lift has exactly the prescribed endpoint.  This is the standard combinatorial
unfolding construction; the covering proof below is independent of the rank
calculation.
-/

/-- Vertices of the path-lifting cover over a chosen root. -/
abbrev graphCoverVertex {V : Type u} [Quiver.{u} V] (root : V) :=
  Σ v : V, ((Quiver.FreeGroupoid.of V).obj root ⟶
    (Quiver.FreeGroupoid.of V).obj v)

/-- The lifted edges whose endpoint is prescribed by composition in the free groupoid. -/
instance graphCoverQuiver {V : Type u} [Quiver.{u} V] (root : V) :
    Quiver (graphCoverVertex root) where
  Hom x y := {e : x.1 ⟶ y.1 //
    x.2 ≫ (Quiver.FreeGroupoid.of V).map e = y.2}

/-- The projection from the path-lifting cover to the original quiver. -/
def graphCoverProjection {V : Type u} [Quiver.{u} V] (root : V) :
    graphCoverVertex root ⥤q V where
  obj x := x.1
  map e := e.1

lemma graphCoverStar_ext {V : Type u} [Quiver.{u} V] {root : V}
    {x z y : graphCoverVertex root} (hy : z = y)
    {f : x ⟶ z} {e : x ⟶ y} (h : HEq f.1 e.1) :
    (⟨z, f⟩ : Quiver.Star x) = ⟨y, e⟩ := by
  cases hy
  refine Sigma.ext rfl ?_
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

lemma graphCoverCostar_ext {V : Type u} [Quiver.{u} V] {root : V}
    {x z y : graphCoverVertex root} (hy : z = y)
    {f : z ⟶ x} {e : y ⟶ x} (h : HEq f.1 e.1) :
    (⟨z, f⟩ : Quiver.Costar x) = ⟨y, e⟩ := by
  cases hy
  refine Sigma.ext rfl ?_
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

/-- Explicit lifting of a star at a cover vertex. -/
def graphCoverStarEquiv {V : Type u} [Quiver.{u} V] (root : V)
    (x : graphCoverVertex root) :
    Quiver.Star x ≃ Quiver.Star x.1 where
  toFun := (graphCoverProjection root).star x
  invFun := fun e =>
    ⟨⟨e.1, x.2 ≫ (Quiver.FreeGroupoid.of V).map e.2⟩,
      ⟨e.2, rfl⟩⟩
  left_inv := by
    rintro ⟨y, e⟩
    have hy :
        (⟨y.1, x.2 ≫ (Quiver.FreeGroupoid.of V).map e.1⟩ :
          graphCoverVertex root) = y := by
      apply Sigma.ext
      · rfl
      · exact heq_of_eq e.property
    let z : graphCoverVertex root :=
      ⟨y.1, x.2 ≫ (Quiver.FreeGroupoid.of V).map e.1⟩
    let f : x ⟶ z := ⟨e.1, rfl⟩
    change (⟨z, f⟩ : Quiver.Star x) = ⟨y, e⟩
    exact graphCoverStar_ext hy HEq.rfl
  right_inv := by
    rintro ⟨y, e⟩
    rfl

/-- Explicit lifting of a costar at a cover vertex. -/
def graphCoverCostarEquiv {V : Type u} [Quiver.{u} V] (root : V)
    (x : graphCoverVertex root) :
    Quiver.Costar x ≃ Quiver.Costar x.1 where
  toFun := (graphCoverProjection root).costar x
  invFun := fun e =>
    ⟨⟨e.1, x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.2)⟩,
      ⟨e.2, by simp [Category.assoc]⟩⟩
  left_inv := by
    rintro ⟨y, e⟩
    have hpath :
        x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1) = y.2 := by
      calc
        x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1) =
            (y.2 ≫ (Quiver.FreeGroupoid.of V).map e.1) ≫
              Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1) :=
          congrArg (fun q => q ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1))
            e.property.symm
        _ = y.2 := by simp [Category.assoc]
    have hy :
        (⟨y.1, x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1)⟩ :
          graphCoverVertex root) = y := by
      apply Sigma.ext
      · rfl
      · exact heq_of_eq hpath
    let z : graphCoverVertex root :=
      ⟨y.1, x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1)⟩
    let f : z ⟶ x := ⟨e.1, by simp [z, Category.assoc]⟩
    change (⟨z, f⟩ : Quiver.Costar x) = ⟨y, e⟩
    exact graphCoverCostar_ext hy HEq.rfl
  right_inv := by
    rintro ⟨y, e⟩
    rfl

/-- The path-lifting projection is a covering of quivers. -/
theorem graphCoverProjection_isCovering {V : Type u} [Quiver.{u} V] (root : V) :
    (graphCoverProjection root).IsCovering := by
  refine ⟨fun x => (graphCoverStarEquiv root x).bijective,
    fun x => (graphCoverCostarEquiv root x).bijective⟩

end FiniteGraphFreeGroup

end
end


section
/- Source component: external-src/FiniteGraphFreeGroup/Realization.lean -/




open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval

noncomputable section

universe u

namespace FiniteGraphFreeGroup

/-!
# A geometric realization of an arbitrary quiver

The combinatorial development works with a quiver and its free groupoid.  The
construction in this file supplies the missing topological object: every
directed edge gets a copy of the unit interval, and its two endpoints are
identified with the source and target vertices.  Parallel edges and loops are
kept as distinct interval cells.

The quotient topology is the standard weak topology on this arbitrary one-
dimensional cell complex.  The fundamental-group comparison is developed in
the later lemmas; the definitions here are intentionally independent of any
choice of spanning tree.
-/

/-- The disjoint union of discrete vertices and one interval for each edge. -/
abbrev graphRealizationPre (V : Type u) [Quiver.{u} V] :=
  WithDiscreteTopology V ⊕
    Σ _e : WithDiscreteTopology (Quiver.Total V), I

abbrev graphDiscreteVertex {V : Type u} (v : V) : WithDiscreteTopology V :=
  WithTopology.toTopology (⊥ : TopologicalSpace V) v

abbrev graphDiscreteEdge {V : Type u} [Quiver.{u} V] (e : Quiver.Total V) :
    WithDiscreteTopology (Quiver.Total V) :=
  WithTopology.toTopology (⊥ : TopologicalSpace (Quiver.Total V)) e

abbrev graphVertexUnderlying {V : Type u} (v : WithDiscreteTopology V) : V :=
  WithTopology.ofTopology v

abbrev graphEdgeUnderlying {V : Type u} [Quiver.{u} V]
    (e : WithDiscreteTopology (Quiver.Total V)) : Quiver.Total V :=
  WithTopology.ofTopology e

/-- The endpoint identifications used to form the geometric realization. -/
inductive graphRealizationGenerator {V : Type u} [Quiver.{u} V] :
    graphRealizationPre V → graphRealizationPre V → Prop
  | source (e : Quiver.Total V) :
      graphRealizationGenerator
        (Sum.inr ⟨graphDiscreteEdge e, 0⟩) (Sum.inl (graphDiscreteVertex e.left))
  | target (e : Quiver.Total V) :
      graphRealizationGenerator
        (Sum.inr ⟨graphDiscreteEdge e, 1⟩) (Sum.inl (graphDiscreteVertex e.right))

/-- The equivalence relation generated by the two endpoint identifications. -/
instance graphRealizationSetoid {V : Type u} [Quiver.{u} V] :
    Setoid (graphRealizationPre V) :=
  Relation.EqvGen.setoid (graphRealizationGenerator (V := V))

/-! The endpoint label is an invariant of the quotient relation.  Besides
    separating vertices, this records why no edge cell is accidentally glued
    to a vertex away from its two prescribed endpoints. -/

def graphRealizationEndpointLabel {V : Type u} [Quiver.{u} V]
    : graphRealizationPre V → Option V
  | Sum.inl v => some (graphVertexUnderlying v)
  | Sum.inr ⟨e, t⟩ =>
      if t = 0 then some (graphEdgeUnderlying e).left
      else if t = 1 then some (graphEdgeUnderlying e).right
      else none

lemma graphRealizationGenerator_endpointLabel {V : Type u} [Quiver.{u} V]
    {x y : graphRealizationPre V}
    (h : graphRealizationGenerator x y) :
  graphRealizationEndpointLabel x = graphRealizationEndpointLabel y := by
  cases h <;> simp [graphRealizationEndpointLabel, graphVertexUnderlying,
    graphEdgeUnderlying]

lemma graphRealization_eqvGen_endpointLabel {V : Type u} [Quiver.{u} V]
    {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    graphRealizationEndpointLabel x = graphRealizationEndpointLabel y := by
  induction h with
  | rel x y h => exact graphRealizationGenerator_endpointLabel h
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- The geometric realization of an arbitrary directed multigraph. -/
abbrev graphRealization (V : Type u) [Quiver.{u} V] :=
  Quotient (graphRealizationSetoid (V := V))

/-- The quotient map from the disjoint union of cells. -/
abbrev graphRealizationQuotient {V : Type u} [Quiver.{u} V] :
    graphRealizationPre V → graphRealization V :=
  Quotient.mk'

/-- The point of the realization corresponding to a vertex. -/
def graphVertex {V : Type u} [Quiver.{u} V] (v : V) : graphRealization V :=
  graphRealizationQuotient (Sum.inl (graphDiscreteVertex v))

/-- The endpoint label descends to the quotient as a set-theoretic invariant. -/
def graphRealizationEndpointLabelQuotient {V : Type u} [Quiver.{u} V] :
    graphRealization V → Option V :=
  Quotient.lift graphRealizationEndpointLabel
    (fun _ _ h => graphRealization_eqvGen_endpointLabel h)

@[simp]
theorem graphRealizationEndpointLabelQuotient_mk {V : Type u} [Quiver.{u} V]
    (x : graphRealizationPre V) :
    graphRealizationEndpointLabelQuotient (graphRealizationQuotient x) =
      graphRealizationEndpointLabel x := rfl

@[simp]
theorem graphRealizationEndpointLabelQuotient_vertex {V : Type u} [Quiver.{u} V]
    (v : V) :
    graphRealizationEndpointLabelQuotient (graphVertex v) = some v := by
  rfl

theorem graphRealization_isOpen_iff {V : Type u} [Quiver.{u} V]
    {s : Set (graphRealization V)} :
    IsOpen s ↔ IsOpen (graphRealizationQuotient ⁻¹' s) := by
  exact isOpen_coinduced

theorem graphRealization_image_preimage_eq_of_saturated
    {V : Type u} [Quiver.{u} V] {s : Set (graphRealizationPre V)}
    (hs : ∀ {x y : graphRealizationPre V},
      Relation.EqvGen (graphRealizationGenerator (V := V)) x y →
        (x ∈ s ↔ y ∈ s)) :
    graphRealizationQuotient ⁻¹' (graphRealizationQuotient '' s) = s := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (hs (Quotient.exact hxy)).mp hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem graphRealization_image_isOpen_of_saturated
    {V : Type u} [Quiver.{u} V] {s : Set (graphRealizationPre V)}
    (hs : ∀ {x y : graphRealizationPre V},
      Relation.EqvGen (graphRealizationGenerator (V := V)) x y →
        (x ∈ s ↔ y ∈ s))
    (hopen : IsOpen s) :
    IsOpen (graphRealizationQuotient '' s) := by
  rw [graphRealization_isOpen_iff,
    graphRealization_image_preimage_eq_of_saturated hs]
  exact hopen

/-- The characteristic path of the interval cell associated to an edge. -/
def graphEdgePath {V : Type u} [Quiver.{u} V] (e : Quiver.Total V) :
    C(I, graphRealization V) where
  toFun t := graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩)
  continuous_toFun :=
    continuous_quotient_mk'.comp <|
      continuous_inr.comp
        (continuous_sigmaMk (i := graphDiscreteEdge e))

@[simp]
theorem graphRealizationQuotient_vertex {V : Type u} [Quiver.{u} V] (v : V) :
    graphRealizationQuotient (Sum.inl (graphDiscreteVertex v)) = graphVertex v := rfl

@[simp]
theorem graphEdgePath_zero {V : Type u} [Quiver.{u} V] (e : Quiver.Total V) :
    graphEdgePath e 0 = graphVertex e.left := by
  exact Quotient.sound (Relation.EqvGen.rel _ _ (graphRealizationGenerator.source e))

@[simp]
theorem graphEdgePath_one {V : Type u} [Quiver.{u} V] (e : Quiver.Total V) :
    graphEdgePath e 1 = graphVertex e.right := by
  exact Quotient.sound (Relation.EqvGen.rel _ _ (graphRealizationGenerator.target e))

theorem graphRealization_edge_interior_ne_vertex {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) {t : I} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (v : V) :
    graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) ≠ graphVertex v := by
  intro h
  have hlabel := congrArg graphRealizationEndpointLabelQuotient h
  simp [graphRealizationEndpointLabelQuotient_mk,
    graphRealizationEndpointLabel, ht0, ht1] at hlabel

theorem continuous_graphEdgePath {V : Type u} [Quiver.{u} V] (e : Quiver.Total V) :
    Continuous (graphEdgePath e) :=
  (graphEdgePath e).continuous

/-- The interval cell, regarded as a path from the source to the target. -/
def graphRealizationForwardPath {V : Type u} [Quiver.{u} V]
    {a b : V} (e : a ⟶ b) :
    Path (graphVertex a) (graphVertex b) where
  toContinuousMap := graphEdgePath ⟨a, b, e⟩
  source' := graphEdgePath_zero ⟨a, b, e⟩
  target' := graphEdgePath_one ⟨a, b, e⟩

/-- A continuous parametrisation of the part of an interval cell from `t` to
    its source endpoint. -/
def graphEdgeRetraction (t : I) : C(I, I) where
  toFun s :=
    ⟨(1 - (s : ℝ)) * (t : ℝ),
      unitInterval.mul_mem
        ⟨unitInterval.one_sub_nonneg s, by linarith [s.2.1]⟩ t.2⟩
  continuous_toFun := by fun_prop

@[simp]
theorem graphEdgeRetraction_zero (t : I) : graphEdgeRetraction t 0 = t := by
  apply Subtype.ext
  simp [graphEdgeRetraction]

@[simp]
theorem graphEdgeRetraction_one (t : I) : graphEdgeRetraction t 1 = 0 := by
  apply Subtype.ext
  simp [graphEdgeRetraction]

def graphEdgePathToSource {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) (t : I) :
    Path (graphEdgePath e t) (graphVertex e.left) where
  toContinuousMap := (graphEdgePath e).comp (graphEdgeRetraction t)
  source' := by simp
  target' := by simp

theorem graphRealizationPre_join_vertex {V : Type u} [Quiver.{u} V]
    (x : graphRealizationPre V) :
    ∃ v : V, Joined (graphRealizationQuotient x) (graphVertex v) := by
  cases x with
  | inl v =>
      refine ⟨graphVertexUnderlying v, ?_⟩
      exact ⟨Path.refl _⟩
  | inr z =>
      rcases z with ⟨e, t⟩
      refine ⟨(graphEdgeUnderlying e).left, ?_⟩
      refine ⟨?path⟩
      simpa [graphEdgePath, graphEdgeUnderlying, graphDiscreteEdge] using
        (graphEdgePathToSource (graphEdgeUnderlying e) t)

/-! The symmetrified quiver is the combinatorial source used by the free
    groupoid.  Its positive arrows use the characteristic interval in the
    forward direction, while its negative arrows use the same interval in
    reverse. -/

def graphRealizationSymmetricEdgePath {V : Type u} [Quiver.{u} V]
    {a b : V} (e : (Quiver.symmetrifyQuiver V).Hom a b) :
    Path (graphVertex (V := V) a) (graphVertex (V := V) b) :=
  match e with
  | Sum.inl e => graphRealizationForwardPath e
  | Sum.inr e => (graphRealizationForwardPath e).symm

def graphRealizationQuiverPath {V : Type u} [Quiver.{u} V]
    {a b : V}
    (p : @Quiver.Path (Quiver.Symmetrify V)
      (Quiver.symmetrifyQuiver V) a b) :
    Path (graphVertex (V := V) a) (graphVertex (V := V) b) := by
  induction p with
  | nil => exact Path.refl _
  | cons p e ih => exact ih.trans (graphRealizationSymmetricEdgePath e)

theorem graphRealizationQuiverPath_nil {V : Type u} [Quiver.{u} V]
    (a : V) :
    graphRealizationQuiverPath
      (Quiver.Path.nil : @Quiver.Path (Quiver.Symmetrify V)
        (Quiver.symmetrifyQuiver V) a a) = Path.refl (graphVertex a) := rfl

theorem graphRealization_pathConnected {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) :
    PathConnectedSpace (graphRealization V) where
  nonempty := ⟨graphVertex root⟩
  joined x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro x y
    rcases graphRealizationPre_join_vertex x with ⟨a, hxa⟩
    rcases graphRealizationPre_join_vertex y with ⟨b, hyb⟩
    rcases WeaklyConnected.path a b with ⟨p⟩
    exact ⟨hxa.somePath.trans ((graphRealizationQuiverPath p).trans hyb.somePath.symm)⟩

def graphRealizationQuiverMap {V : Type u} [Quiver.{u} V] :
    V ⥤q FundamentalGroupoid (graphRealization V) where
  obj v := FundamentalGroupoid.mk (graphVertex v)
  map e := FundamentalGroupoid.fromPath
    (Path.Homotopic.Quotient.mk (graphRealizationForwardPath e))

/-! The universal property of Mathlib's free groupoid produces the canonical
    functor from the combinatorial graph groupoid into the topological
    fundamental groupoid of the realization. -/

def graphFreeGroupoidToTopological {V : Type u} [Quiver.{u} V] :
    Quiver.FreeGroupoid V ⥤ FundamentalGroupoid (graphRealization V) :=
  Quiver.FreeGroupoid.lift (graphRealizationQuiverMap (V := V))

theorem graphFreeGroupoidToTopological_restrict {V : Type u} [Quiver.{u} V] :
    (Quiver.FreeGroupoid.of V ⋙q
      (graphFreeGroupoidToTopological (V := V)).toPrefunctor) =
      graphRealizationQuiverMap (V := V) := by
  exact Quiver.FreeGroupoid.lift_spec (graphRealizationQuiverMap (V := V))

/-! A quiver map acts on the realization cell by cell.  This is the map used
    below for the realization of the path-lifting cover. -/

def graphRealizationPreMap {V W : Type u} [Quiver.{u} V] [Quiver.{u} W]
    (F : V ⥤q W) : graphRealizationPre V → graphRealizationPre W :=
  Sum.elim
    (fun v => Sum.inl (graphDiscreteVertex (F.obj (graphVertexUnderlying v))))
    (fun z =>
      let e := graphEdgeUnderlying z.1
      Sum.inr ⟨graphDiscreteEdge ⟨F.obj e.left, F.obj e.right, F.map e.hom⟩, z.2⟩)

theorem graphRealizationPreMap_generator {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) {x y : graphRealizationPre V}
    (h : graphRealizationGenerator x y) :
    graphRealizationGenerator (graphRealizationPreMap F x)
      (graphRealizationPreMap F y) := by
  cases h with
  | source e =>
      exact graphRealizationGenerator.source
        ⟨F.obj e.left, F.obj e.right, F.map e.hom⟩
  | target e =>
      exact graphRealizationGenerator.target
        ⟨F.obj e.left, F.obj e.right, F.map e.hom⟩

theorem graphRealizationPreMap_eqvGen {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    Relation.EqvGen (graphRealizationGenerator (V := W))
      (graphRealizationPreMap F x) (graphRealizationPreMap F y) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (graphRealizationPreMap_generator F h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z hxy hyz ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

def graphRealizationMap {V W : Type u} [Quiver.{u} V] [Quiver.{u} W]
    (F : V ⥤q W) : graphRealization V → graphRealization W := by
  let f : graphRealizationPre V → graphRealization W :=
    fun x => graphRealizationQuotient (graphRealizationPreMap F x)
  refine Quotient.lift f (fun x y h => ?_)
  exact Quotient.sound (graphRealizationPreMap_eqvGen F h)

theorem continuous_graphRealizationMap {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) :
    Continuous (graphRealizationMap F) := by
  let f : graphRealizationPre V → graphRealization W :=
    fun x => graphRealizationQuotient (graphRealizationPreMap F x)
  have hcont : Continuous (graphRealizationPreMap F) := by
    apply continuous_sumElim.2
    constructor
    · exact continuous_inl.comp continuous_of_discreteTopology
    · apply continuous_inr.comp
      apply continuous_sigma
      intro e
      change Continuous (fun t : I =>
        (⟨graphDiscreteEdge
            ⟨F.obj (graphEdgeUnderlying e).left,
              F.obj (graphEdgeUnderlying e).right,
              F.map (graphEdgeUnderlying e).hom⟩, t⟩ :
          Σ _e : WithDiscreteTopology (Quiver.Total W), I))
      exact (continuous_sigmaMk (i := graphDiscreteEdge
        ⟨F.obj (graphEdgeUnderlying e).left,
          F.obj (graphEdgeUnderlying e).right,
          F.map (graphEdgeUnderlying e).hom⟩)).comp continuous_id
  have hf : Continuous f := continuous_quotient_mk'.comp hcont
  change Continuous (Quotient.lift f _)
  apply hf.quotient_lift

@[simp]
theorem graphRealizationMap_vertex {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) (v : V) :
    graphRealizationMap F (graphVertex v) = graphVertex (F.obj v) := by
  rfl

@[simp]
theorem graphRealizationMap_edgePath {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) (e : Quiver.Total V) (t : I) :
    graphRealizationMap F (graphEdgePath e t) =
      graphEdgePath ⟨F.obj e.left, F.obj e.right, F.map e.hom⟩ t := by
  rfl

theorem graphRealizationMap_forwardPath {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) {a b : V} (e : a ⟶ b) :
    (graphRealizationMap F) ∘ (graphRealizationForwardPath e) =
      graphRealizationForwardPath (F.map e) := by
  ext t
  rfl

/-! Taking the endomorphism group at a chosen vertex gives the canonical
    comparison homomorphism on fundamental groups.  The present file proves
    its construction and its behavior on edge generators; an isomorphism
    theorem requires the separate topological normal-form argument for paths
    in an arbitrary one-dimensional cell complex. -/

def graphCombinatorialToTopological {V : Type u} [Quiver.{u} V]
    (root : V) :
    graphFundamentalGroup root →*
      FundamentalGroup (graphRealization V) (graphVertex root) :=
  (graphFreeGroupoidToTopological (V := V)).mapEnd _

/-! The geometric basepoint change is available independently of the still
    open comparison-isomorphism theorem. -/

noncomputable def graphTopologicalRootEquiv {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root₁ root₂ : V) :
    FundamentalGroup (graphRealization V) (graphVertex root₁) ≃*
      FundamentalGroup (graphRealization V) (graphVertex root₂) := by
  letI : PathConnectedSpace (graphRealization V) :=
    graphRealization_pathConnected root₁
  exact FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    (graphVertex root₁) (graphVertex root₂)

theorem graphVertex_injective {V : Type u} [Quiver.{u} V]
    {v w : V} (h : graphVertex v = graphVertex w) : v = w := by
  have h' := Quotient.exact h
  exact Option.some.inj <|
    graphRealization_eqvGen_endpointLabel h'

theorem graphVertex_injective_iff {V : Type u} [Quiver.{u} V]
    {v w : V} : graphVertex v = graphVertex w ↔ v = w := by
  exact ⟨graphVertex_injective, congrArg graphVertex⟩

end FiniteGraphFreeGroup

end
end


section
/- Source component: external-src/FiniteGraphFreeGroup/TopologicalCover.lean -/




open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval

noncomputable section

universe u

namespace FiniteGraphFreeGroup

/-!
# Local charts for graph realizations

The quotient realization has two kinds of local charts.  At a vertex we use
the vertex together with the two half-open germs of every incident edge.  At
an edge-interior point we use the open interval cell.  These sets are kept at
the prequotient level so that openness is checked by `isOpen_coinduced` and
the endpoint quotient is handled by a small saturation lemma.
-/

def graphHalf : I :=
  ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩

@[simp]
theorem graphHalf_coe : (graphHalf : ℝ) = (1 : ℝ) / 2 := rfl

@[simp]
theorem graphHalf_pos : (0 : I) < graphHalf := by
  change (0 : ℝ) < (1 : ℝ) / 2
  norm_num

@[simp]
theorem graphHalf_lt_one : graphHalf < (1 : I) := by
  change (1 : ℝ) / 2 < 1
  norm_num

@[simp]
theorem graphHalf_not_lt_zero : ¬graphHalf < (0 : I) := by
  exact not_lt_of_ge (le_of_lt graphHalf_pos)

@[simp]
theorem one_not_lt_graphHalf : ¬(1 : I) < graphHalf := by
  exact not_lt_of_ge (le_of_lt graphHalf_lt_one)

def graphVertexStarPre {V : Type u} [Quiver.{u} V] (v : V) :
    Set (graphRealizationPre V) := {x | match x with
      | Sum.inl w => graphVertexUnderlying w = v
      | Sum.inr z =>
          let e := graphEdgeUnderlying z.1
          (e.left = v ∧ z.2 < graphHalf) ∨
            (e.right = v ∧ graphHalf < z.2)}

theorem graphVertexStarPre_isOpen {V : Type u} [Quiver.{u} V]
    (v : V) : IsOpen (graphVertexStarPre v) := by
  rw [isOpen_sum_iff]
  constructor
  · exact isOpen_discrete _
  · rw [isOpen_sigma_iff]
    intro e
    change IsOpen {t : I |
      ((graphEdgeUnderlying e).left = v ∧ t < graphHalf) ∨
        ((graphEdgeUnderlying e).right = v ∧ graphHalf < t)}
    by_cases hleft : (graphEdgeUnderlying e).left = v
    · by_cases hright : (graphEdgeUnderlying e).right = v
      · simp only [hleft, hright, true_and]
        change IsOpen {t : I | t < graphHalf ∨ graphHalf < t}
        exact (isOpen_Iio : IsOpen (Set.Iio (graphHalf : I))).union
          (isOpen_Ioi : IsOpen (Set.Ioi (graphHalf : I)))
      · simp only [hleft, hright, true_and, false_and, or_false]
        change IsOpen {t : I | t < graphHalf}
        exact isOpen_Iio
    · by_cases hright : (graphEdgeUnderlying e).right = v
      · simp only [hleft, hright, false_and, true_and, false_or]
        change IsOpen {t : I | graphHalf < t}
        exact isOpen_Ioi
      · simp only [hleft, hright, false_and, false_or]
        exact isOpen_empty

theorem graphVertexStarPre_saturated {V : Type u} [Quiver.{u} V]
    (v : V) {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    (x ∈ graphVertexStarPre v ↔ y ∈ graphVertexStarPre v) := by
  induction h with
  | rel x y h =>
      cases h with
      | source e => simp [graphVertexStarPre]
      | target e => simp [graphVertexStarPre]
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem graphVertexStarPre_disjoint {V : Type u} [Quiver.{u} V]
    {v w : V} (hvw : v ≠ w) :
    Disjoint (graphVertexStarPre v) (graphVertexStarPre w) := by
  rw [Set.disjoint_left]
  intro z hzv hzw
  cases z with
  | inl z =>
      exact hvw (by
        have hv : graphVertexUnderlying z = v := by simpa [graphVertexStarPre] using hzv
        have hw : graphVertexUnderlying z = w := by simpa [graphVertexStarPre] using hzw
        exact hv.symm.trans hw)
  | inr z =>
      rcases z with ⟨z, t⟩
      change (((graphEdgeUnderlying z).left = v ∧ t < graphHalf) ∨
        ((graphEdgeUnderlying z).right = v ∧ graphHalf < t)) at hzv
      change (((graphEdgeUnderlying z).left = w ∧ t < graphHalf) ∨
        ((graphEdgeUnderlying z).right = w ∧ graphHalf < t)) at hzw
      rcases hzv with hzv | hzv <;> rcases hzw with hzw | hzw
      · exact hvw (hzv.1.symm.trans hzw.1)
      · exact (not_lt_of_ge (le_of_lt hzw.2)) hzv.2
      · exact (not_lt_of_ge (le_of_lt hzv.2)) hzw.2
      · exact hvw (hzv.1.symm.trans hzw.1)

def graphVertexStar {V : Type u} [Quiver.{u} V] (v : V) :
    Set (graphRealization V) :=
  graphRealizationQuotient '' graphVertexStarPre v

theorem graphVertexStar_isOpen {V : Type u} [Quiver.{u} V]
    (v : V) : IsOpen (graphVertexStar v) :=
  graphRealization_image_isOpen_of_saturated
    (graphVertexStarPre_saturated v) (graphVertexStarPre_isOpen v)

theorem graphVertexStar_preimage {V : Type u} [Quiver.{u} V]
    (v : V) :
    graphRealizationQuotient ⁻¹' graphVertexStar v = graphVertexStarPre v :=
  graphRealization_image_preimage_eq_of_saturated (graphVertexStarPre_saturated v)

theorem graphVertex_mem_graphVertexStar {V : Type u} [Quiver.{u} V]
    (v : V) : graphVertex v ∈ graphVertexStar v := by
  exact ⟨Sum.inl (graphDiscreteVertex v), by simp [graphVertexStarPre], rfl⟩

def graphEdgeInteriorPre {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) : Set (graphRealizationPre V) :=
  {x | match x with
    | Sum.inl _ => False
    | Sum.inr z => z.1 = graphDiscreteEdge e ∧ z.2 ∈ Ioo (0 : I) 1}

theorem graphEdgeInteriorPre_isOpen {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) : IsOpen (graphEdgeInteriorPre e) := by
  rw [isOpen_sum_iff]
  constructor
  · exact isOpen_empty
  · rw [isOpen_sigma_iff]
    intro e'
    by_cases h : e' = graphDiscreteEdge e
    · subst h
      change IsOpen {t : I |
        graphDiscreteEdge e = graphDiscreteEdge e ∧ t ∈ Ioo (0 : I) 1}
      simp only [true_and]
      exact isOpen_Ioo
    · simpa [graphEdgeInteriorPre, h] using
        (isOpen_empty : IsOpen (∅ : Set I))

theorem graphEdgeInteriorPre_saturated {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    (x ∈ graphEdgeInteriorPre e ↔ y ∈ graphEdgeInteriorPre e) := by
  induction h with
  | rel x y h =>
      cases h <;> simp [graphEdgeInteriorPre]
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

def graphEdgeInterior {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) : Set (graphRealization V) :=
  graphRealizationQuotient '' graphEdgeInteriorPre e

theorem graphEdgeInterior_isOpen {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) : IsOpen (graphEdgeInterior e) :=
  graphRealization_image_isOpen_of_saturated
    (graphEdgeInteriorPre_saturated e) (graphEdgeInteriorPre_isOpen e)

theorem graphEdgeInterior_preimage {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) :
    graphRealizationQuotient ⁻¹' graphEdgeInterior e = graphEdgeInteriorPre e :=
  graphRealization_image_preimage_eq_of_saturated (graphEdgeInteriorPre_saturated e)

theorem graphEdgePath_mem_graphEdgeInterior {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) {t : I} (ht0 : 0 < t) (ht1 : t < 1) :
    graphEdgePath e t ∈ graphEdgeInterior e := by
  exact ⟨Sum.inr ⟨graphDiscreteEdge e, t⟩, by simp [graphEdgeInteriorPre, ht0, ht1], rfl⟩

def graphRealizationInteriorLabel {V : Type u} [Quiver.{u} V]
    : graphRealizationPre V → Option (Quiver.Total V × I)
  | Sum.inl _ => none
  | Sum.inr z =>
      if z.2 = 0 ∨ z.2 = 1 then none
      else some (graphEdgeUnderlying z.1, z.2)

theorem graphRealizationGenerator_interiorLabel {V : Type u}
    [Quiver.{u} V] {x y : graphRealizationPre V}
    (h : graphRealizationGenerator x y) :
    graphRealizationInteriorLabel x = graphRealizationInteriorLabel y := by
  cases h with
  | source e => simp [graphRealizationInteriorLabel]
  | target e => simp [graphRealizationInteriorLabel]

theorem graphRealization_eqvGen_interiorLabel {V : Type u}
    [Quiver.{u} V] {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    graphRealizationInteriorLabel x = graphRealizationInteriorLabel y := by
  induction h with
  | rel x y h => exact graphRealizationGenerator_interiorLabel h
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem graphRealization_interior_eqvGen_eq {V : Type u}
    [Quiver.{u} V] {e e' : Quiver.Total V} {t t' : I}
    (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t') (ht1' : t' < 1)
    (h : Relation.EqvGen (graphRealizationGenerator (V := V))
      (Sum.inr ⟨graphDiscreteEdge e, t⟩)
      (Sum.inr ⟨graphDiscreteEdge e', t'⟩)) :
    e = e' ∧ t = t' := by
  have hl := graphRealization_eqvGen_interiorLabel h
  have hne0 : t ≠ 0 := ne_of_gt ht0
  have hne1 : t ≠ 1 := ne_of_lt ht1
  have hne0' : t' ≠ 0 := ne_of_gt ht0'
  have hne1' : t' ≠ 1 := ne_of_lt ht1'
  simp only [graphRealizationInteriorLabel, hne0, hne1, hne0', hne1',
    false_or, ↓reduceIte, Option.some.injEq] at hl
  exact Prod.ext_iff.mp hl

theorem graphRealization_vertex_edge_endpoint {V : Type u} [Quiver.{u} V]
    {v : V} {e : Quiver.Total V} {t : I}
    (h : graphRealizationQuotient (Sum.inl (graphDiscreteVertex v)) =
      graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩)) :
    t = 0 ∨ t = 1 := by
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  by_cases ht1 : t = 1
  · exact Or.inr ht1
  have hl := congrArg graphRealizationEndpointLabelQuotient h
  simp [graphRealizationEndpointLabelQuotient_mk,
    graphRealizationEndpointLabel, ht0, ht1] at hl

theorem graphRealization_vertex_edge_source {V : Type u} [Quiver.{u} V]
    {v : V} {e : Quiver.Total V} {t : I}
    (h : graphRealizationQuotient (Sum.inl (graphDiscreteVertex v)) =
      graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩))
    (ht : t = 0) : v = e.left := by
  have hl := congrArg graphRealizationEndpointLabelQuotient h
  simp [graphRealizationEndpointLabelQuotient_mk,
    graphRealizationEndpointLabel, ht] at hl
  exact hl

theorem graphRealization_vertex_edge_target {V : Type u} [Quiver.{u} V]
    {v : V} {e : Quiver.Total V} {t : I}
    (h : graphRealizationQuotient (Sum.inl (graphDiscreteVertex v)) =
      graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩))
    (ht : t = 1) : v = e.right := by
  have hl := congrArg graphRealizationEndpointLabelQuotient h
  simp [graphRealizationEndpointLabelQuotient_mk,
    graphRealizationEndpointLabel, ht] at hl
  exact hl

/-! The combinatorial cover viewed through the same geometric-realization
    construction. -/

abbrev graphCoverRealization {V : Type u} [Quiver.{u} V] (root : V) :=
  graphRealization (graphCoverVertex root)

def graphCoverRealizationProjection {V : Type u} [Quiver.{u} V] (root : V) :
    graphCoverRealization root → graphRealization V :=
  graphRealizationMap (graphCoverProjection root)

theorem continuous_graphCoverRealizationProjection
    {V : Type u} [Quiver.{u} V] (root : V) :
    Continuous (graphCoverRealizationProjection root) :=
  continuous_graphRealizationMap (graphCoverProjection root)

@[simp]
theorem graphRealizationMap_quotient {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) (x : graphRealizationPre V) :
    graphRealizationMap F (graphRealizationQuotient x) =
      graphRealizationQuotient (graphRealizationPreMap F x) := rfl

def graphCoverRootVertex {V : Type u} [Quiver.{u} V] (root : V) :
    graphCoverVertex root :=
  ⟨root, 𝟙 _⟩

@[simp]
theorem graphCoverRootVertex_projection {V : Type u} [Quiver.{u} V]
    (root : V) : (graphCoverRootVertex root).1 = root := rfl

def graphCoverVertexOver {V : Type u} [Quiver.{u} V] (root v : V) :=
  {x : graphCoverVertex root // x.1 = v}

instance graphCoverVertexOver_topology {V : Type u} [Quiver.{u} V]
    (root v : V) : TopologicalSpace (graphCoverVertexOver root v) := ⊥

instance graphCoverVertexOver_discrete {V : Type u} [Quiver.{u} V]
    (root v : V) : DiscreteTopology (graphCoverVertexOver root v) := by
  exact discreteTopology_bot _

def graphCoverSymmetricFreeGroupoidMap {V : Type u} [Quiver.{u} V]
    (root : V) :
    (Quiver.Symmetrify (graphCoverVertex root)) ⥤q
      Quiver.FreeGroupoid V :=
  Quiver.Symmetrify.lift
    ((graphCoverProjection root) ⋙q (Quiver.FreeGroupoid.of V))

theorem graphCoverSymmetricFreeGroupoidMap_map_pos
    {V : Type u} [Quiver.{u} V] (root : V) {x y : graphCoverVertex root}
    (e : x ⟶ y) :
    (graphCoverSymmetricFreeGroupoidMap root).map (Sum.inl e) =
      (Quiver.FreeGroupoid.of V).map e.1 := by
  rfl

theorem graphCoverVertexOver_nonempty {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root v : V) :
    Nonempty (graphCoverVertexOver root v) := by
  rcases WeaklyConnected.path root v with ⟨p⟩
  let φ := (graphCoverProjection root).symmetrify
  obtain ⟨q, hq⟩ :=
    ((graphCoverProjection_isCovering root).symmetrify.pathStar_bijective
      (graphCoverRootVertex root)).2 ⟨v, p⟩
  refine ⟨⟨q.1, ?_⟩⟩
  have hq' := congrArg Sigma.fst hq
  change q.1.1 = v at hq'
  exact hq'

theorem graphCoverPreMap_vertexStar_preimage {V : Type u} [Quiver.{u} V]
    {root v : V} :
    graphRealizationPreMap (graphCoverProjection root) ⁻¹'
        graphVertexStarPre v =
      ⋃ x : graphCoverVertexOver root v, graphVertexStarPre x.1 := by
  ext z
  cases z with
  | inl z =>
      constructor
      · intro hz
        have hz' : (graphVertexUnderlying z).1 = v := by
          simpa [graphRealizationPreMap, graphVertexStarPre,
            graphCoverProjection, graphVertexUnderlying,
            graphDiscreteVertex] using hz
        refine Set.mem_iUnion.mpr ?_
        refine ⟨⟨graphVertexUnderlying z, hz'⟩, ?_⟩
        simp [graphVertexStarPre]
      · intro hz
        rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
        have hx' : graphVertexUnderlying z = x.1 := by
          simpa [graphVertexStarPre] using hx
        simpa [graphRealizationPreMap, graphVertexStarPre,
          graphCoverProjection, graphVertexUnderlying,
          graphDiscreteVertex, hx', x.2]
  | inr z =>
      rcases z with ⟨z, t⟩
      let e : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying z
      constructor
      · intro hz
        change ((e.left.1 = v ∧ t < graphHalf) ∨
          (e.right.1 = v ∧ graphHalf < t)) at hz
        rcases hz with hz | hz
        · have he : e.left.1 = v := hz.1
          refine Set.mem_iUnion.mpr ⟨⟨e.left, hz.1⟩, ?_⟩
          simp only [graphVertexStarPre]
          exact Or.inl ⟨rfl, hz.2⟩
        · have he : e.right.1 = v := hz.1
          refine Set.mem_iUnion.mpr ⟨⟨e.right, hz.1⟩, ?_⟩
          simp only [graphVertexStarPre]
          exact Or.inr ⟨rfl, hz.2⟩
      · intro hz
        rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
        change ((e.left.1 = v ∧ t < graphHalf) ∨
          (e.right.1 = v ∧ graphHalf < t))
        change (e.left = x.1 ∧ t < graphHalf) ∨
          (e.right = x.1 ∧ graphHalf < t) at hx
        rcases hx with hx | hx
        · exact Or.inl ⟨(by
            calc
              e.left.1 = x.1.1 := congrArg Sigma.fst hx.1
              _ = v := x.2), hx.2⟩
        · exact Or.inr ⟨(by
            calc
              e.right.1 = x.1.1 := congrArg Sigma.fst hx.1
              _ = v := x.2), hx.2⟩

theorem graphCoverVertexStarPre_union_saturated {V : Type u}
    [Quiver.{u} V] {root v : V}
    {x y : graphRealizationPre (graphCoverVertex root)}
    (h : Relation.EqvGen
      (graphRealizationGenerator (V := graphCoverVertex root)) x y) :
    ((x ∈ ⋃ z : graphCoverVertexOver root v, graphVertexStarPre z.1) ↔
      y ∈ ⋃ z : graphCoverVertexOver root v, graphVertexStarPre z.1) := by
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨z, hz⟩
    exact Set.mem_iUnion.mpr ⟨z, (graphVertexStarPre_saturated z.1 h).mp hz⟩
  · intro hy
    rcases Set.mem_iUnion.mp hy with ⟨z, hz⟩
    exact Set.mem_iUnion.mpr ⟨z, (graphVertexStarPre_saturated z.1 h).mpr hz⟩

theorem graphCoverRealizationProjection_vertexStar_preimage
    {V : Type u} [Quiver.{u} V] {root v : V} :
    graphCoverRealizationProjection root ⁻¹' graphVertexStar v =
      ⋃ x : graphCoverVertexOver root v, graphVertexStar x.1 := by
  ext z
  refine Quotient.inductionOn z ?_
  intro z
  constructor
  · intro hz
    change graphRealizationMap (graphCoverProjection root)
        (graphRealizationQuotient z) ∈ graphVertexStar v at hz
    rw [graphRealizationMap_quotient] at hz
    have hz' : graphRealizationQuotient
        (graphRealizationPreMap (graphCoverProjection root) z) ∈
        graphVertexStar v := hz
    rcases hz' with ⟨y, hy, hzy⟩
    have hrel := Quotient.exact hzy
    have hpre : graphRealizationPreMap (graphCoverProjection root) z ∈
        graphVertexStarPre v := (graphVertexStarPre_saturated v hrel).mp hy
    have hzunion : z ∈
        ⋃ x : graphCoverVertexOver root v, graphVertexStarPre x.1 := by
      rw [← graphCoverPreMap_vertexStar_preimage]
      exact hpre
    rcases Set.mem_iUnion.mp hzunion with ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨x, ⟨z, hx, rfl⟩⟩
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
    rcases hx with ⟨y, hy, hzy⟩
    have hrel := Quotient.exact hzy
    have hyunion : y ∈
        ⋃ x : graphCoverVertexOver root v, graphVertexStarPre x.1 :=
      Set.mem_iUnion.mpr ⟨x, hy⟩
    have hzunion : z ∈
      ⋃ x : graphCoverVertexOver root v, graphVertexStarPre x.1 :=
      (graphCoverVertexStarPre_union_saturated hrel).mp hyunion
    have hpre : graphRealizationPreMap (graphCoverProjection root) z ∈
        graphVertexStarPre v := by
      have heq := (graphCoverPreMap_vertexStar_preimage (root := root) (v := v))
      change z ∈ graphRealizationPreMap (graphCoverProjection root) ⁻¹'
        graphVertexStarPre v
      rw [heq]
      exact hzunion
    change graphRealizationMap (graphCoverProjection root)
        (graphRealizationQuotient z) ∈ graphVertexStar v
    rw [graphRealizationMap_quotient]
    exact ⟨graphRealizationPreMap (graphCoverProjection root) z, hpre, rfl⟩

@[simp]
theorem graphCoverPreMap_vertex {V : Type u} [Quiver.{u} V]
    (root : V) (x : graphCoverVertex root) :
    graphRealizationPreMap (graphCoverProjection root)
        (Sum.inl (graphDiscreteVertex x)) =
      Sum.inl (graphDiscreteVertex x.1) := rfl

@[simp]
theorem graphCoverPreMap_edge {V : Type u} [Quiver.{u} V]
    (root : V) (e : Quiver.Total (graphCoverVertex root)) (t : I) :
    graphRealizationPreMap (graphCoverProjection root)
        (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
      Sum.inr ⟨graphDiscreteEdge
        ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩ := rfl

theorem graphVertexStar_disjoint {V : Type u} [Quiver.{u} V]
    {v w : V} (hvw : v ≠ w) :
    Disjoint (graphVertexStar v) (graphVertexStar w) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩
  have hrel : Relation.EqvGen
      (graphRealizationGenerator (V := V)) b a :=
    Quotient.exact (hbz.trans haz.symm)
  have hba : b ∈ graphVertexStarPre v :=
    (graphVertexStarPre_saturated v hrel).mpr ha
  exact (Set.disjoint_left.mp
    (graphVertexStarPre_disjoint (v := w) (w := v) hvw.symm)) hb hba

theorem graphStar_total_injective {V : Type u} [Quiver.{u} V]
    {x : V} : Function.Injective (fun s : Quiver.Star x =>
      (⟨x, s.1, s.2⟩ : Quiver.Total V)) := by
  rintro ⟨y, e⟩ ⟨z, f⟩ h
  cases h
  rfl

theorem graphCostar_total_injective {V : Type u} [Quiver.{u} V]
    {x : V} : Function.Injective (fun s : Quiver.Costar x =>
      (⟨s.1, x, s.2⟩ : Quiver.Total V)) := by
  rintro ⟨y, e⟩ ⟨z, f⟩ h
  cases h
  rfl

theorem graphCoverStarEquiv_map_eq_of_total_eq
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.left = x) (hf : f.left = x)
    (htot : (⟨e.left.1, e.right.1, e.hom.1⟩ : Quiver.Total V) =
      ⟨f.left.1, f.right.1, f.hom.1⟩) :
    (graphCoverStarEquiv root x) ⟨e.right, he ▸ e.hom⟩ =
      (graphCoverStarEquiv root x) ⟨f.right, hf ▸ f.hom⟩ := by
  change (graphCoverProjection root).star x
      ⟨e.right, he ▸ e.hom⟩ =
    (graphCoverProjection root).star x
      ⟨f.right, hf ▸ f.hom⟩
  apply Sigma.ext
  · exact (Quiver.Total.ext_iff.mp htot).2.1
  · change (he ▸ e.hom).1 ≍ (hf ▸ f.hom).1
    have hecast : (he ▸ e.hom).1 ≍ e.hom.1 := by
      cases he
      exact HEq.rfl
    have hfcast : (hf ▸ f.hom).1 ≍ f.hom.1 := by
      cases hf
      exact HEq.rfl
    have hh := (Quiver.Total.ext_iff.mp htot).2.2
    exact hecast.trans (hh.trans hfcast.symm)

theorem graphCoverCostarEquiv_map_eq_of_total_eq
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.right = x) (hf : f.right = x)
    (htot : (⟨e.left.1, e.right.1, e.hom.1⟩ : Quiver.Total V) =
      ⟨f.left.1, f.right.1, f.hom.1⟩) :
    (graphCoverCostarEquiv root x) ⟨e.left, he ▸ e.hom⟩ =
      (graphCoverCostarEquiv root x) ⟨f.left, hf ▸ f.hom⟩ := by
  change (graphCoverProjection root).costar x
      ⟨e.left, he ▸ e.hom⟩ =
    (graphCoverProjection root).costar x
      ⟨f.left, hf ▸ f.hom⟩
  apply Sigma.ext
  · exact (Quiver.Total.ext_iff.mp htot).1
  · change (he ▸ e.hom).1 ≍ (hf ▸ f.hom).1
    have hecast : (he ▸ e.hom).1 ≍ e.hom.1 := by
      cases he
      exact HEq.rfl
    have hfcast : (hf ▸ f.hom).1 ≍ f.hom.1 := by
      cases hf
      exact HEq.rfl
    have hh := (Quiver.Total.ext_iff.mp htot).2.2
    exact hecast.trans (hh.trans hfcast.symm)

theorem graphCover_total_eq_of_star_eq
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.left = x) (hf : f.left = x)
    (hstar : (⟨e.right, he ▸ e.hom⟩ : Quiver.Star x) =
      ⟨f.right, hf ▸ f.hom⟩) : e = f := by
  have hright : e.right = f.right := congrArg Sigma.fst hstar
  have hhom := (Sigma.ext_iff.mp hstar).2
  change (he ▸ e.hom) ≍ (hf ▸ f.hom) at hhom
  have hecast : he ▸ e.hom ≍ e.hom := by
    exact eqRec_heq (φ := fun z : graphCoverVertex root => z ⟶ e.right)
      he e.hom
  have hfcast : hf ▸ f.hom ≍ f.hom := by
    exact eqRec_heq (φ := fun z : graphCoverVertex root => z ⟶ f.right)
      hf f.hom
  exact Quiver.Total.ext (he.trans hf.symm) hright
    (hecast.symm.trans (hhom.trans hfcast))

theorem graphCover_total_eq_of_costar_eq
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.right = x) (hf : f.right = x)
    (hcostar : (⟨e.left, he ▸ e.hom⟩ : Quiver.Costar x) =
      ⟨f.left, hf ▸ f.hom⟩) : e = f := by
  have hleft : e.left = f.left := congrArg Sigma.fst hcostar
  have hhom := (Sigma.ext_iff.mp hcostar).2
  change (he ▸ e.hom) ≍ (hf ▸ f.hom) at hhom
  have hecast : he ▸ e.hom ≍ e.hom := by
    exact eqRec_heq (φ := fun z : graphCoverVertex root => e.left ⟶ z)
      he e.hom
  have hfcast : hf ▸ f.hom ≍ f.hom := by
    exact eqRec_heq (φ := fun z : graphCoverVertex root => f.left ⟶ z)
      hf f.hom
  exact Quiver.Total.ext hleft (he.trans hf.symm)
    (hecast.symm.trans (hhom.trans hfcast))

theorem graphCover_source_lift
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root) (e : Quiver.Total V)
    (h : x.1 = e.left) :
    ∃ d : Quiver.Total (graphCoverVertex root),
      d.left = x ∧
        (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) = e := by
  let s : Quiver.Star x.1 := ⟨e.right, h.symm ▸ e.hom⟩
  let l : Quiver.Star x := (graphCoverStarEquiv root x).symm s
  let d : Quiver.Total (graphCoverVertex root) := ⟨x, l.1, l.2⟩
  refine ⟨d, rfl, ?_⟩
  have hl := (graphCoverStarEquiv root x).apply_symm_apply s
  change (⟨l.1.1, l.2.1⟩ : Quiver.Star x.1) = s at hl
  have hl' := (Sigma.ext_iff.mp hl).2
  have hright : l.1.1 = e.right := congrArg Sigma.fst hl
  have hhom : l.2.1 ≍ h.symm ▸ e.hom := hl'
  change (⟨x.1, l.1.1, l.2.1⟩ : Quiver.Total V) = e
  refine Quiver.Total.ext h hright ?_
  exact hhom.trans (by
    exact eqRec_heq (φ := fun z : V => z ⟶ e.right) h.symm e.hom)

theorem graphCover_target_lift
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root) (e : Quiver.Total V)
    (h : e.right = x.1) :
    ∃ d : Quiver.Total (graphCoverVertex root),
      d.right = x ∧
        (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) = e := by
  let s : Quiver.Costar x.1 := ⟨e.left, h ▸ e.hom⟩
  let l : Quiver.Costar x := (graphCoverCostarEquiv root x).symm s
  let d : Quiver.Total (graphCoverVertex root) := ⟨l.1, x, l.2⟩
  refine ⟨d, rfl, ?_⟩
  have hl := (graphCoverCostarEquiv root x).apply_symm_apply s
  change (⟨l.1.1, l.2.1⟩ : Quiver.Costar x.1) = s at hl
  have hl' := (Sigma.ext_iff.mp hl).2
  have hleft : l.1.1 = e.left := congrArg Sigma.fst hl
  have hhom : l.2.1 ≍ h ▸ e.hom := hl'
  change (⟨l.1.1, x.1, l.2.1⟩ : Quiver.Total V) = e
  refine Quiver.Total.ext hleft h.symm ?_
  exact hhom.trans (by
    exact eqRec_heq h e.hom)

theorem graphCoverRealizationProjection_vertexStar_injective
    {V : Type u} [Quiver.{u} V] {root v : V}
    (x : graphCoverVertexOver root v) :
    Set.InjOn (graphCoverRealizationProjection root)
      (graphVertexStar x.1) := by
  intro a ha b hb hab
  rcases ha with ⟨a₀, ha₀, rfl⟩
  rcases hb with ⟨b₀, hb₀, rfl⟩
  have hbase :
      graphRealizationQuotient
          (graphRealizationPreMap (graphCoverProjection root) a₀) =
        graphRealizationQuotient
          (graphRealizationPreMap (graphCoverProjection root) b₀) := by
    change graphCoverRealizationProjection root
        (graphRealizationQuotient a₀) =
      graphCoverRealizationProjection root (graphRealizationQuotient b₀) at hab
    simpa only [graphRealizationMap_quotient,
      graphCoverRealizationProjection] using hab
  cases a₀ with
  | inl av =>
      have hav : graphVertexUnderlying av = x.1 := by
        simpa [graphVertexStarPre] using ha₀
      cases b₀ with
      | inl bv =>
          have hbv : graphVertexUnderlying bv = x.1 := by
            simpa [graphVertexStarPre] using hb₀
          have hv : graphVertexUnderlying av = graphVertexUnderlying bv :=
            hav.trans hbv.symm
          exact congrArg graphVertex hv
      | inr bz =>
          rcases bz with ⟨bz, t⟩
          let e : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying bz
          change ((e.left = x.1 ∧ t < graphHalf) ∨
            (e.right = x.1 ∧ graphHalf < t)) at hb₀
          have hbase' :
              graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex (graphVertexUnderlying av).1)) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge
                    ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩) := by
            simpa [graphRealizationPreMap, graphCoverProjection,
              graphVertexUnderlying, graphDiscreteVertex,
              graphEdgeUnderlying, graphDiscreteEdge, e] using hbase
          have ezero :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge e, 0⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex e.left)) := by
            exact graphEdgePath_zero e
          have eone :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge e, 1⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex e.right)) := by
            exact graphEdgePath_one e
          have hbz : bz = graphDiscreteEdge e := by
            simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
              (WithTopology.toTopology_ofTopology bz).symm
          rw [hbz]
          rcases graphRealization_vertex_edge_endpoint hbase' with ht | ht
          · have hes : e.left = x.1 := by
              rcases hb₀ with hb₀ | hb₀
              · exact hb₀.1
              · exfalso
                exact (not_lt_of_ge (le_of_lt graphHalf_pos))
                  (ht ▸ hb₀.2)
            calc
              graphRealizationQuotient (Sum.inl (graphDiscreteVertex
                  (graphVertexUnderlying av))) =
                  graphRealizationQuotient (Sum.inl (graphDiscreteVertex e.left)) := by
                    exact congrArg (fun z : graphCoverVertex root =>
                      graphRealizationQuotient
                        (Sum.inl (graphDiscreteVertex z)))
                      (hav.trans hes.symm)
              _ = graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, 0⟩) := ezero.symm
              _ = graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, t⟩) := by rw [ht]
          · have het : e.right = x.1 := by
              rcases hb₀ with hb₀ | hb₀
              · exfalso
                exact (not_lt_of_ge (le_of_lt graphHalf_lt_one))
                  (ht ▸ hb₀.2)
              · exact hb₀.1
            calc
              graphRealizationQuotient (Sum.inl (graphDiscreteVertex
                  (graphVertexUnderlying av))) =
                  graphRealizationQuotient (Sum.inl (graphDiscreteVertex e.right)) := by
                    exact congrArg (fun z : graphCoverVertex root =>
                      graphRealizationQuotient
                        (Sum.inl (graphDiscreteVertex z)))
                      (hav.trans het.symm)
              _ = graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, 1⟩) := eone.symm
              _ = graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, t⟩) := by rw [ht]
  | inr az =>
      rcases az with ⟨az, t⟩
      let e : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying az
      change ((e.left = x.1 ∧ t < graphHalf) ∨
        (e.right = x.1 ∧ graphHalf < t)) at ha₀
      cases b₀ with
      | inl bv =>
          have hbv : graphVertexUnderlying bv = x.1 := by
            simpa [graphVertexStarPre] using hb₀
          have hbase' :
              graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex (graphVertexUnderlying bv).1)) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge
                    ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩) := by
            simpa [graphRealizationPreMap, graphCoverProjection,
              graphVertexUnderlying, graphDiscreteVertex,
              graphEdgeUnderlying, graphDiscreteEdge, e] using hbase.symm
          have ezero :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge e, 0⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex e.left)) := by
            exact graphEdgePath_zero e
          have eone :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge e, 1⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex e.right)) := by
            exact graphEdgePath_one e
          have haz : az = graphDiscreteEdge e := by
            simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
              (WithTopology.toTopology_ofTopology az).symm
          rw [haz]
          rcases graphRealization_vertex_edge_endpoint hbase' with ht | ht
          · have hes : e.left = x.1 := by
              rcases ha₀ with ha₀ | ha₀
              · exact ha₀.1
              · exfalso
                exact (not_lt_of_ge (le_of_lt graphHalf_pos))
                  (ht ▸ ha₀.2)
            calc
              graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, t⟩) =
                  graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, 0⟩) := by rw [ht]
              _ = graphRealizationQuotient (Sum.inl (graphDiscreteVertex e.left)) :=
                ezero
              _ = graphRealizationQuotient (Sum.inl (graphDiscreteVertex
                  (graphVertexUnderlying bv))) := by
                    exact congrArg (fun z : graphCoverVertex root =>
                      graphRealizationQuotient
                        (Sum.inl (graphDiscreteVertex z)))
                      (hes.trans hbv.symm)
          · have het : e.right = x.1 := by
              rcases ha₀ with ha₀ | ha₀
              · exfalso
                exact (not_lt_of_ge (le_of_lt graphHalf_lt_one))
                  (ht ▸ ha₀.2)
              · exact ha₀.1
            calc
              graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, t⟩) =
                  graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, 1⟩) := by rw [ht]
              _ = graphRealizationQuotient (Sum.inl (graphDiscreteVertex e.right)) :=
                eone
              _ = graphRealizationQuotient (Sum.inl (graphDiscreteVertex
                  (graphVertexUnderlying bv))) := by
                    exact congrArg (fun z : graphCoverVertex root =>
                      graphRealizationQuotient
                        (Sum.inl (graphDiscreteVertex z)))
                      (het.trans hbv.symm)
      | inr bz =>
          rcases bz with ⟨bz, t'⟩
          let f : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying bz
          change ((f.left = x.1 ∧ t' < graphHalf) ∨
            (f.right = x.1 ∧ graphHalf < t')) at hb₀
          have hbase' :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge
                    ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge
                    ⟨f.left.1, f.right.1, f.hom.1⟩, t'⟩) := by
            simpa [graphRealizationPreMap, graphCoverProjection,
              graphEdgeUnderlying, graphDiscreteEdge, e, f] using hbase
          have ezero (d : Quiver.Total (graphCoverVertex root)) :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, 0⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex d.left)) := by
            exact graphEdgePath_zero d
          have eone (d : Quiver.Total (graphCoverVertex root)) :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, 1⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex d.right)) := by
            exact graphEdgePath_one d
          have bezero (d : Quiver.Total V) :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, 0⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex d.left)) := by
            exact graphEdgePath_zero d
          have beone (d : Quiver.Total V) :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, 1⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex d.right)) := by
            exact graphEdgePath_one d
          let eb : Quiver.Total V :=
            ⟨e.left.1, e.right.1, e.hom.1⟩
          let fb : Quiver.Total V :=
            ⟨f.left.1, f.right.1, f.hom.1⟩
          have hbase'' :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge eb, t⟩) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge fb, t'⟩) := by
            simpa [eb, fb] using hbase'
          have haz : az = graphDiscreteEdge e := by
            simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
              (WithTopology.toTopology_ofTopology az).symm
          have hbz : bz = graphDiscreteEdge f := by
            simpa [f, graphDiscreteEdge, graphEdgeUnderlying] using
              (WithTopology.toTopology_ofTopology bz).symm
          rw [haz, hbz]
          by_cases ht0 : t = 0
          · have hvertex :
                graphRealizationQuotient (Sum.inl (graphDiscreteVertex eb.left)) =
                  graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge
                    fb, t'⟩) := by
                have hbase0 :
                    graphRealizationQuotient
                        (Sum.inr ⟨graphDiscreteEdge eb, 0⟩) =
                      graphRealizationQuotient
                        (Sum.inr ⟨graphDiscreteEdge fb, t'⟩) := by
                  simpa [ht0] using hbase''
                exact (bezero eb).symm.trans hbase0
            rcases graphRealization_vertex_edge_endpoint hvertex with ht'0 | ht'1
            · have he : e.left = x.1 := by
                rcases ha₀ with ha₀ | ha₀
                · exact ha₀.1
                · exfalso
                  exact (not_lt_of_ge (le_of_lt graphHalf_pos)) (ht0 ▸ ha₀.2)
              have hf : f.left = x.1 := by
                rcases hb₀ with hb₀ | hb₀
                · exact hb₀.1
                · exfalso
                  exact (not_lt_of_ge (le_of_lt graphHalf_pos)) (ht'0 ▸ hb₀.2)
              calc
                graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
                    graphRealizationQuotient (Sum.inl (graphDiscreteVertex x.1)) := by
                      rw [ht0]
                      exact (ezero e).trans (congrArg graphVertex he)
                _ = graphRealizationQuotient (Sum.inr
                    ⟨graphDiscreteEdge f, t'⟩) := by
                      rw [ht'0]
                      exact (congrArg graphVertex hf.symm).trans (ezero f).symm
            · have he : e.left = x.1 := by
                rcases ha₀ with ha₀ | ha₀
                · exact ha₀.1
                · exfalso
                  exact (not_lt_of_ge (le_of_lt graphHalf_pos)) (ht0 ▸ ha₀.2)
              have hf : f.right = x.1 := by
                rcases hb₀ with hb₀ | hb₀
                · exfalso
                  exact (not_lt_of_ge (le_of_lt graphHalf_lt_one)) (ht'1 ▸ hb₀.2)
                · exact hb₀.1
              calc
                graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
                    graphRealizationQuotient (Sum.inl (graphDiscreteVertex x.1)) := by
                      rw [ht0]
                      exact (ezero e).trans (congrArg graphVertex he)
                _ = graphRealizationQuotient (Sum.inr
                    ⟨graphDiscreteEdge f, t'⟩) := by
                      rw [ht'1]
                      exact (congrArg graphVertex hf.symm).trans (eone f).symm
          · by_cases ht1 : t = 1
            · have hvertex :
                  graphRealizationQuotient (Sum.inl (graphDiscreteVertex eb.right)) =
                    graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge
                      fb, t'⟩) := by
                  have hbase1 :
                      graphRealizationQuotient
                          (Sum.inr ⟨graphDiscreteEdge eb, 1⟩) =
                        graphRealizationQuotient
                          (Sum.inr ⟨graphDiscreteEdge fb, t'⟩) := by
                    simpa [ht1] using hbase''
                  exact (beone eb).symm.trans hbase1
              rcases graphRealization_vertex_edge_endpoint hvertex with ht'0 | ht'1
              · have he : e.right = x.1 := by
                  rcases ha₀ with ha₀ | ha₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt graphHalf_lt_one)) (ht1 ▸ ha₀.2)
                  · exact ha₀.1
                have hf : f.left = x.1 := by
                  rcases hb₀ with hb₀ | hb₀
                  · exact hb₀.1
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt graphHalf_pos)) (ht'0 ▸ hb₀.2)
                calc
                  graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
                      graphRealizationQuotient (Sum.inl (graphDiscreteVertex x.1)) := by
                        rw [ht1]
                        exact (eone e).trans (congrArg graphVertex he)
                  _ = graphRealizationQuotient (Sum.inr
                      ⟨graphDiscreteEdge f, t'⟩) := by
                        rw [ht'0]
                        exact (congrArg graphVertex hf.symm).trans (ezero f).symm
              · have he : e.right = x.1 := by
                  rcases ha₀ with ha₀ | ha₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt graphHalf_lt_one)) (ht1 ▸ ha₀.2)
                  · exact ha₀.1
                have hf : f.right = x.1 := by
                  rcases hb₀ with hb₀ | hb₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt graphHalf_lt_one)) (ht'1 ▸ hb₀.2)
                  · exact hb₀.1
                calc
                  graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
                      graphRealizationQuotient (Sum.inl (graphDiscreteVertex x.1)) := by
                        rw [ht1]
                        exact (eone e).trans (congrArg graphVertex he)
                  _ = graphRealizationQuotient (Sum.inr
                      ⟨graphDiscreteEdge f, t'⟩) := by
                        rw [ht'1]
                        exact (congrArg graphVertex hf.symm).trans (eone f).symm
            · have ht0' : 0 < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
              have ht1' : t < 1 := lt_of_le_of_ne t.2.2 ht1
              have ht0ne : t' ≠ 0 := by
                intro ht'
                have hl := graphRealization_eqvGen_interiorLabel
                  (Quotient.exact hbase'')
                simp [graphRealizationInteriorLabel, ht0, ht1, ht'] at hl
              have ht1ne : t' ≠ 1 := by
                intro ht'
                have hl := graphRealization_eqvGen_interiorLabel
                  (Quotient.exact hbase'')
                simp [graphRealizationInteriorLabel, ht0, ht1, ht'] at hl
              have heq := graphRealization_interior_eqvGen_eq
                ht0' ht1' (by
                  exact lt_of_le_of_ne t'.2.1 (Ne.symm ht0ne))
                (by
                  exact lt_of_le_of_ne t'.2.2 ht1ne)
                (Quotient.exact hbase'')
              have hteq : t = t' := heq.2
              have hside : t < graphHalf ∨ graphHalf < t := by
                rcases ha₀ with ha₀ | ha₀
                · exact Or.inl ha₀.2
                · exact Or.inr ha₀.2
              rcases hside with hside | hside
              · have he : e.left = x.1 := by
                  rcases ha₀ with ha₀ | ha₀
                  · exact ha₀.1
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt hside)) ha₀.2
                have hf : f.left = x.1 := by
                  rcases hb₀ with hb₀ | hb₀
                  · exact hb₀.1
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt hside))
                      (hteq ▸ hb₀.2)
                let se : Quiver.Star x.1 := ⟨e.right, he ▸ e.hom⟩
                let sf : Quiver.Star x.1 := ⟨f.right, hf ▸ f.hom⟩
                have hstar :
                    se = sf := by
                  apply (graphCoverStarEquiv root x.1).injective
                  simpa [se, sf] using
                    (graphCoverStarEquiv_map_eq_of_total_eq x.1 e f he hf heq.1)
                have hedge : e = f := by
                  exact graphCover_total_eq_of_star_eq x.1 e f he hf (by
                    simpa [se, sf, he, hf] using hstar)
                simpa [hedge, hteq]
              · have he : e.right = x.1 := by
                  rcases ha₀ with ha₀ | ha₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt hside)) ha₀.2
                  · exact ha₀.1
                have hf : f.right = x.1 := by
                  rcases hb₀ with hb₀ | hb₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt hside))
                      (hteq ▸ hb₀.2)
                  · exact hb₀.1
                let ce : Quiver.Costar x.1 := ⟨e.left, he ▸ e.hom⟩
                let cf : Quiver.Costar x.1 := ⟨f.left, hf ▸ f.hom⟩
                have hcostar :
                    ce = cf := by
                  apply (graphCoverCostarEquiv root x.1).injective
                  simpa [ce, cf] using
                    (graphCoverCostarEquiv_map_eq_of_total_eq x.1 e f he hf heq.1)
                have hedge : e = f := by
                  exact graphCover_total_eq_of_costar_eq x.1 e f he hf (by
                    simpa [ce, cf, he, hf] using hcostar)
                simpa [hedge, hteq]

theorem graphCoverRealizationProjection_vertexStar_surjective
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root v : V} (x : graphCoverVertexOver root v) :
    Set.SurjOn (graphCoverRealizationProjection root)
      (graphVertexStar x.1) (graphVertexStar v) := by
  intro y hy
  rcases hy with ⟨z, hz, hzy⟩
  cases z with
  | inl zv =>
      have hzv : graphVertexUnderlying zv = v := by
        simpa [graphVertexStarPre] using hz
      have hp :
          graphCoverRealizationProjection root (graphVertex (x.1)) =
            graphRealizationQuotient
              (Sum.inl (graphDiscreteVertex (graphVertexUnderlying zv))) := by
        change graphRealizationMap (graphCoverProjection root)
          (graphVertex (x.1)) = _
        rw [graphRealizationMap_vertex]
        exact congrArg graphVertex (x.2.trans hzv.symm)
      refine ⟨graphVertex (x.1), graphVertex_mem_graphVertexStar x.1, ?_⟩
      exact hp.trans hzy
  | inr z =>
      rcases z with ⟨ze, t⟩
      let e : Quiver.Total V := graphEdgeUnderlying ze
      have hze : ze = graphDiscreteEdge e := by
        simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
          (WithTopology.toTopology_ofTopology ze).symm
      rw [hze] at hzy
      change ((e.left = v ∧ t < graphHalf) ∨
        (e.right = v ∧ graphHalf < t)) at hz
      rcases hz with hz | hz
      · obtain ⟨d, hdl, hde⟩ := graphCover_source_lift x.1 e
          (x.2.trans hz.1.symm)
        refine ⟨graphEdgePath d t, ?_, ?_⟩
        · refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, rfl⟩
          simp [graphVertexStarPre, graphEdgeUnderlying, graphDiscreteEdge,
            hdl, hz.2]
        · calc
            graphCoverRealizationProjection root (graphEdgePath d t) =
                graphEdgePath
                  (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
              exact graphRealizationMap_edgePath
                (graphCoverProjection root) d t
            _ = graphEdgePath e t := by rw [hde]
            _ = y := hzy
      · obtain ⟨d, hdr, hde⟩ := graphCover_target_lift x.1 e
          (hz.1.trans x.2.symm)
        refine ⟨graphEdgePath d t, ?_, ?_⟩
        · refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, rfl⟩
          simp [graphVertexStarPre, graphEdgeUnderlying, graphDiscreteEdge,
            hdr, hz.2]
        · calc
            graphCoverRealizationProjection root (graphEdgePath d t) =
                graphEdgePath
                  (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
              exact graphRealizationMap_edgePath
                (graphCoverProjection root) d t
            _ = graphEdgePath e t := by rw [hde]
            _ = y := hzy

theorem graphCoverRealizationProjection_vertexStar_open_iff
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root v : V} (x : graphCoverVertexOver root v)
    {W : Set (graphRealization V)} (hW : W ⊆ graphVertexStar v) :
    IsOpen W ↔ IsOpen
      (graphCoverRealizationProjection root ⁻¹' W ∩ graphVertexStar x.1) := by
  constructor
  · intro hopen
    exact (hopen.preimage
      (continuous_graphCoverRealizationProjection root)).inter
      (graphVertexStar_isOpen x.1)
  · intro hopen
    have hopen_cover : IsOpen
        (graphRealizationQuotient ⁻¹'
          (graphCoverRealizationProjection root ⁻¹' W ∩
            graphVertexStar x.1)) :=
      (graphRealization_isOpen_iff.mp hopen)
    have hbase_pre : IsOpen (graphRealizationQuotient ⁻¹' W) := by
      rw [isOpen_sum_iff]
      constructor
      · exact isOpen_discrete _
      · rw [isOpen_sigma_iff]
        intro eb
        change IsOpen {t : I | graphEdgePath
          (graphEdgeUnderlying eb) t ∈ W}
        let e : Quiver.Total V := graphEdgeUnderlying eb
        have hdecomp :
            {t : I | graphEdgePath e t ∈ W} =
              {t : I | e.left = v ∧ t < graphHalf ∧
                graphEdgePath e t ∈ W} ∪
              {t : I | e.right = v ∧ graphHalf < t ∧
                graphEdgePath e t ∈ W} := by
          ext t
          constructor
          · intro ht
            have hstar :
                Sum.inr ⟨graphDiscreteEdge e, t⟩ ∈
                  graphVertexStarPre v := by
              rw [← graphVertexStar_preimage]
              exact hW ht
            change ((e.left = v ∧ t < graphHalf) ∨
              (e.right = v ∧ graphHalf < t)) at hstar
            rcases hstar with hstar | hstar
            · exact Or.inl ⟨hstar.1, hstar.2, ht⟩
            · exact Or.inr ⟨hstar.1, hstar.2, ht⟩
          · intro ht
            rcases ht with ht | ht
            · exact ht.2.2
            · exact ht.2.2
        have hsource_open :
            IsOpen {t : I | t < graphHalf ∧ graphEdgePath e t ∈ W} := by
          by_cases hev : e.left = v
          · obtain ⟨d, hdl, hde⟩ := graphCover_source_lift x.1 e
              (x.2.trans hev.symm)
            have hopen_d : IsOpen
                ((graphEdgePath d) ⁻¹'
                  (graphCoverRealizationProjection root ⁻¹' W ∩
                    graphVertexStar x.1)) :=
              hopen.preimage (graphEdgePath d).continuous
            have hset :
                {t : I | t < graphHalf ∧ graphEdgePath e t ∈ W} =
                  (graphEdgePath d) ⁻¹'
                    (graphCoverRealizationProjection root ⁻¹' W ∩
                      graphVertexStar x.1) ∩
                    {t : I | t < graphHalf} := by
              ext t
              constructor
              · rintro ⟨ht, htW⟩
                have hmap :
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                      graphEdgePath e t := by
                  calc
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                        graphEdgePath
                          (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
                      exact graphRealizationMap_edgePath
                        (graphCoverProjection root) d t
                    _ = graphEdgePath e t := by rw [hde]
                have hmem : graphEdgePath d t ∈ graphVertexStar x.1 := by
                  refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, rfl⟩
                  simp [graphVertexStarPre, graphEdgeUnderlying,
                    graphDiscreteEdge, hdl, ht]
                have hmapW :
                    graphCoverRealizationProjection root (graphEdgePath d t) ∈ W :=
                  hmap.symm ▸ htW
                exact ⟨⟨hmapW, hmem⟩, ht⟩
              · rintro ⟨htA, ht⟩
                have hmap :
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                      graphEdgePath e t := by
                  calc
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                        graphEdgePath
                          (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
                      exact graphRealizationMap_edgePath
                        (graphCoverProjection root) d t
                    _ = graphEdgePath e t := by rw [hde]
                exact ⟨ht, hmap ▸ htA.1⟩
            rw [hset]
            exact hopen_d.inter isOpen_Iio
          · have hempty : {t : I |
                t < graphHalf ∧ graphEdgePath e t ∈ W} = ∅ := by
              ext t
              constructor
              · rintro ⟨ht, htW⟩
                have hstar :
                    Sum.inr ⟨graphDiscreteEdge e, t⟩ ∈
                      graphVertexStarPre v := by
                  rw [← graphVertexStar_preimage]
                  exact hW htW
                change ((e.left = v ∧ t < graphHalf) ∨
                  (e.right = v ∧ graphHalf < t)) at hstar
                rcases hstar with hstar | hstar
                · exact (hev hstar.1).elim
                · exact (not_lt_of_ge (le_of_lt hstar.2)) ht
              · intro ht
                exact False.elim (by simpa using ht)
            rw [hempty]
            exact isOpen_empty
        have htarget_open :
            IsOpen {t : I | graphHalf < t ∧ graphEdgePath e t ∈ W} := by
          by_cases hev : e.right = v
          · obtain ⟨d, hdr, hde⟩ := graphCover_target_lift x.1 e
              (hev.trans x.2.symm)
            have hopen_d : IsOpen
                ((graphEdgePath d) ⁻¹'
                  (graphCoverRealizationProjection root ⁻¹' W ∩
                    graphVertexStar x.1)) :=
              hopen.preimage (graphEdgePath d).continuous
            have hset :
                {t : I | graphHalf < t ∧ graphEdgePath e t ∈ W} =
                  (graphEdgePath d) ⁻¹'
                    (graphCoverRealizationProjection root ⁻¹' W ∩
                      graphVertexStar x.1) ∩
                    {t : I | graphHalf < t} := by
              ext t
              constructor
              · rintro ⟨ht, htW⟩
                have hmap :
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                      graphEdgePath e t := by
                  calc
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                        graphEdgePath
                          (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
                      exact graphRealizationMap_edgePath
                        (graphCoverProjection root) d t
                    _ = graphEdgePath e t := by rw [hde]
                have hmem : graphEdgePath d t ∈ graphVertexStar x.1 := by
                  refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, rfl⟩
                  simp [graphVertexStarPre, graphEdgeUnderlying,
                    graphDiscreteEdge, hdr, ht]
                have hmapW :
                    graphCoverRealizationProjection root (graphEdgePath d t) ∈ W :=
                  hmap.symm ▸ htW
                exact ⟨⟨hmapW, hmem⟩, ht⟩
              · rintro ⟨htA, ht⟩
                have hmap :
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                      graphEdgePath e t := by
                  calc
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                        graphEdgePath
                          (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
                      exact graphRealizationMap_edgePath
                        (graphCoverProjection root) d t
                    _ = graphEdgePath e t := by rw [hde]
                exact ⟨ht, hmap ▸ htA.1⟩
            rw [hset]
            exact hopen_d.inter isOpen_Ioi
          · have hempty : {t : I |
                graphHalf < t ∧ graphEdgePath e t ∈ W} = ∅ := by
              ext t
              constructor
              · rintro ⟨ht, htW⟩
                have hstar :
                    Sum.inr ⟨graphDiscreteEdge e, t⟩ ∈
                      graphVertexStarPre v := by
                  rw [← graphVertexStar_preimage]
                  exact hW htW
                change ((e.left = v ∧ t < graphHalf) ∨
                  (e.right = v ∧ graphHalf < t)) at hstar
                rcases hstar with hstar | hstar
                · exact (not_lt_of_ge (le_of_lt hstar.2)) ht
                · exact (hev hstar.1).elim
              · intro ht
                exact False.elim (by simpa using ht)
            rw [hempty]
            exact isOpen_empty
        have hsource' : IsOpen {t : I |
            e.left = v ∧ t < graphHalf ∧ graphEdgePath e t ∈ W} := by
          by_cases hev : e.left = v
          · simpa [hev] using hsource_open
          · simp [hev]
        have htarget' : IsOpen {t : I |
            e.right = v ∧ graphHalf < t ∧ graphEdgePath e t ∈ W} := by
          by_cases hev : e.right = v
          · simpa [hev] using htarget_open
          · simp [hev]
        rw [hdecomp]
        exact hsource'.union htarget'
    exact graphRealization_isOpen_iff.mpr hbase_pre

def graphCoverEdgeProjection {V : Type u} [Quiver.{u} V] (root : V)
    (d : Quiver.Total (graphCoverVertex root)) : Quiver.Total V :=
  ⟨d.left.1, d.right.1, d.hom.1⟩

def graphCoverEdgeOver {V : Type u} [Quiver.{u} V] (root : V)
    (e : Quiver.Total V) :=
  {d : Quiver.Total (graphCoverVertex root) //
    graphCoverEdgeProjection root d = e}

instance graphCoverEdgeOver_topology {V : Type u} [Quiver.{u} V]
    (root : V) (e : Quiver.Total V) :
    TopologicalSpace (graphCoverEdgeOver root e) := ⊥

instance graphCoverEdgeOver_discrete {V : Type u} [Quiver.{u} V]
    (root : V) (e : Quiver.Total V) :
    DiscreteTopology (graphCoverEdgeOver root e) := by
  exact discreteTopology_bot _

theorem graphEdgeInterior_disjoint {V : Type u} [Quiver.{u} V]
    {e f : Quiver.Total V} (hef : e ≠ f) :
    Disjoint (graphEdgeInterior e) (graphEdgeInterior f) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩
  have hrel : Relation.EqvGen
      (graphRealizationGenerator (V := V)) b a :=
    Quotient.exact (hbz.trans haz.symm)
  have hba : b ∈ graphEdgeInteriorPre e :=
    (graphEdgeInteriorPre_saturated e hrel).mpr ha
  cases b with
  | inl bv =>
      simp [graphEdgeInteriorPre] at hba
  | inr bz =>
      rcases bz with ⟨bz, t⟩
      have hbe' : bz = graphDiscreteEdge e ∧ t ∈ Ioo (0 : I) 1 := by
        simpa [graphEdgeInteriorPre] using hba
      have hbe : bz = graphDiscreteEdge e := hbe'.1
      have hbf : bz = graphDiscreteEdge f := by
        have hbf'' : bz = graphDiscreteEdge f ∧ t ∈ Ioo (0 : I) 1 := by
          simpa [graphEdgeInteriorPre] using hb
        exact hbf''.1
      apply hef
      have h := congrArg graphEdgeUnderlying (hbe.symm.trans hbf)
      simpa [graphEdgeUnderlying, graphDiscreteEdge] using h

theorem graphCoverEdgeOver_nonempty {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] {root : V} (e : Quiver.Total V) :
    Nonempty (graphCoverEdgeOver root e) := by
  rcases graphCoverVertexOver_nonempty root e.left with ⟨x⟩
  obtain ⟨d, _, hd⟩ := graphCover_source_lift x.1 e x.2
  exact ⟨⟨d, by simpa [graphCoverEdgeProjection] using hd⟩⟩

theorem graphCoverRealizationProjection_edgeInterior_injective
    {V : Type u} [Quiver.{u} V] {root : V}
    (d : Quiver.Total (graphCoverVertex root)) :
    Set.InjOn (graphCoverRealizationProjection root)
      (graphEdgeInterior d) := by
  intro a ha b hb hab
  rcases ha with ⟨a₀, ha₀, rfl⟩
  rcases hb with ⟨b₀, hb₀, rfl⟩
  cases a₀ with
  | inl av =>
      simp [graphEdgeInteriorPre] at ha₀
  | inr az =>
      rcases az with ⟨az, t⟩
      change az = graphDiscreteEdge d ∧ t ∈ Ioo (0 : I) 1 at ha₀
      rcases ha₀ with ⟨rfl, hta⟩
      cases b₀ with
      | inl bv =>
          simp [graphEdgeInteriorPre] at hb₀
      | inr bz =>
          rcases bz with ⟨bz, t'⟩
          change bz = graphDiscreteEdge d ∧ t' ∈ Ioo (0 : I) 1 at hb₀
          rcases hb₀ with ⟨rfl, htb⟩
          have hbase :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge (graphCoverEdgeProjection root d), t⟩) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge (graphCoverEdgeProjection root d), t'⟩) := by
            change graphCoverRealizationProjection root
                (graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, t⟩)) =
              graphCoverRealizationProjection root
                (graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, t'⟩)) at hab
            simpa [graphRealizationMap_quotient,
              graphCoverRealizationProjection, graphCoverPreMap_edge,
              graphCoverEdgeProjection] using hab
          have hteq := graphRealization_interior_eqvGen_eq
            hta.1 hta.2 htb.1 htb.2 (Quotient.exact hbase)
          simpa [hteq.2]

theorem graphCoverRealizationProjection_edgeInterior_surjective
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root : V} {e : Quiver.Total V}
    (d : graphCoverEdgeOver root e) :
    Set.SurjOn (graphCoverRealizationProjection root)
      (graphEdgeInterior d.1) (graphEdgeInterior e) := by
  intro y hy
  rcases hy with ⟨z, hz, hzy⟩
  cases z with
  | inl zv =>
      simp [graphEdgeInteriorPre] at hz
  | inr z =>
      rcases z with ⟨ze, t⟩
      change ze = graphDiscreteEdge e ∧ t ∈ Ioo (0 : I) 1 at hz
      rcases hz with ⟨rfl, ht⟩
      refine ⟨graphEdgePath d.1 t, ?_, ?_⟩
      · exact graphEdgePath_mem_graphEdgeInterior d.1 ht.1 ht.2
      · calc
          graphCoverRealizationProjection root (graphEdgePath d.1 t) =
              graphEdgePath (graphCoverEdgeProjection root d.1) t := by
            exact graphRealizationMap_edgePath
              (graphCoverProjection root) d.1 t
          _ = graphEdgePath e t := by rw [d.2]
          _ = y := hzy

theorem graphCoverRealizationProjection_edgeInterior_open_iff
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root : V} {e : Quiver.Total V}
    (d : graphCoverEdgeOver root e)
    {W : Set (graphRealization V)} (hW : W ⊆ graphEdgeInterior e) :
    IsOpen W ↔ IsOpen
      (graphCoverRealizationProjection root ⁻¹' W ∩
        graphEdgeInterior d.1) := by
  constructor
  · intro hopen
    exact (hopen.preimage
      (continuous_graphCoverRealizationProjection root)).inter
      (graphEdgeInterior_isOpen d.1)
  · intro hopen
    have hbase_pre : IsOpen (graphRealizationQuotient ⁻¹' W) := by
      rw [isOpen_sum_iff]
      constructor
      · change IsOpen {z : WithDiscreteTopology V |
          graphVertex (graphVertexUnderlying z) ∈ W}
        have hempty : {z : WithDiscreteTopology V |
            graphVertex (graphVertexUnderlying z) ∈ W} = ∅ := by
          ext z
          constructor
          · intro hz
            have hi : graphVertex (graphVertexUnderlying z) ∈
                graphEdgeInterior e := hW hz
            have hipre :
                Sum.inl (graphDiscreteVertex (graphVertexUnderlying z)) ∈
                  graphEdgeInteriorPre e := by
              rw [← graphEdgeInterior_preimage]
              exact hi
            simp [graphEdgeInteriorPre] at hipre
          · intro hz
            exact False.elim (by simpa using hz)
        rw [hempty]
        exact isOpen_empty
      · rw [isOpen_sigma_iff]
        intro eb
        let e' : Quiver.Total V := graphEdgeUnderlying eb
        change IsOpen {t : I | graphEdgePath e' t ∈ W}
        by_cases he' : e' = e
        · have hde : graphCoverEdgeProjection root d.1 = e := d.2
          have hopen_d : IsOpen
              ((graphEdgePath d.1) ⁻¹'
                (graphCoverRealizationProjection root ⁻¹' W ∩
                  graphEdgeInterior d.1)) :=
            hopen.preimage (graphEdgePath d.1).continuous
          have hset :
              {t : I | graphEdgePath e' t ∈ W} =
                (graphEdgePath d.1) ⁻¹'
                  (graphCoverRealizationProjection root ⁻¹' W ∩
                    graphEdgeInterior d.1) := by
            ext t
            constructor
            · intro htW
              have htint : t ∈ Ioo (0 : I) 1 := by
                have hi :
                    Sum.inr ⟨graphDiscreteEdge e, t⟩ ∈
                      graphEdgeInteriorPre e := by
                  rw [← graphEdgeInterior_preimage]
                  exact hW (he' ▸ htW)
                simpa [graphEdgeInteriorPre] using hi
              have hmap :
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) = graphEdgePath e t := by
                calc
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) =
                      graphEdgePath (graphCoverEdgeProjection root d.1) t := by
                    exact graphRealizationMap_edgePath
                      (graphCoverProjection root) d.1 t
                  _ = graphEdgePath e t := by rw [hde]
              have hmem : graphEdgePath d.1 t ∈ graphEdgeInterior d.1 :=
                graphEdgePath_mem_graphEdgeInterior d.1 htint.1 htint.2
              have hmapW :
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) ∈ W :=
                hmap.symm ▸ (he' ▸ htW)
              exact ⟨hmapW, hmem⟩
            · rintro ⟨htA, _⟩
              have hmap :
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) = graphEdgePath e t := by
                calc
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) =
                      graphEdgePath (graphCoverEdgeProjection root d.1) t := by
                    exact graphRealizationMap_edgePath
                      (graphCoverProjection root) d.1 t
                  _ = graphEdgePath e t := by rw [hde]
              have htAW :
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) ∈ W := htA
              have htW : graphEdgePath e t ∈ W := hmap ▸ htAW
              exact he'.symm ▸ htW
          rw [hset]
          exact hopen_d
        · have hempty : {t : I | graphEdgePath e' t ∈ W} = ∅ := by
            ext t
            constructor
            · intro htW
              have hi :
                  Sum.inr ⟨graphDiscreteEdge e', t⟩ ∈
                    graphEdgeInteriorPre e := by
                rw [← graphEdgeInterior_preimage]
                exact hW htW
              have hieq : e' = e := by
                have hi' : e' = e ∧ t ∈ Ioo (0 : I) 1 := by
                  simpa [graphEdgeInteriorPre] using hi
                exact hi'.1
              exact (he' hieq).elim
            · intro ht
              exact False.elim (by simpa using ht)
          rw [hempty]
          exact isOpen_empty
    exact graphRealization_isOpen_iff.mpr hbase_pre

theorem graphCoverRealizationProjection_edgeInterior_preimage
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root : V} (e : Quiver.Total V) :
    graphCoverRealizationProjection root ⁻¹' graphEdgeInterior e =
      ⋃ d : graphCoverEdgeOver root e, graphEdgeInterior d.1 := by
  ext z
  refine Quotient.inductionOn z ?_
  intro z
  constructor
  · intro hz
    change graphRealizationMap (graphCoverProjection root)
        (graphRealizationQuotient z) ∈ graphEdgeInterior e at hz
    rw [graphRealizationMap_quotient] at hz
    have hpre : graphRealizationPreMap (graphCoverProjection root) z ∈
        graphEdgeInteriorPre e := by
      rw [← graphEdgeInterior_preimage]
      exact hz
    cases z with
    | inl zv =>
        have hfalse : False := by
          simpa [graphRealizationPreMap, graphCoverProjection,
            graphEdgeInteriorPre] using hpre
        exact hfalse.elim
    | inr z =>
        rcases z with ⟨ze, t⟩
        let d : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying ze
        have hpre' : graphCoverEdgeProjection root d = e ∧
            t ∈ Ioo (0 : I) 1 := by
          simpa [graphRealizationPreMap, graphCoverProjection,
            graphEdgeInteriorPre, graphEdgeUnderlying, graphDiscreteEdge,
            graphCoverEdgeProjection, d] using hpre
        refine Set.mem_iUnion.mpr ⟨⟨d, hpre'.1⟩, ?_⟩
        refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, ?_⟩
        · have hmem :
              graphDiscreteEdge (d : Quiver.Total (graphCoverVertex root)) =
                graphDiscreteEdge (d : Quiver.Total (graphCoverVertex root)) ∧
                  t ∈ Ioo (0 : I) 1 :=
            ⟨rfl, hpre'.2⟩
          simpa [graphEdgeInteriorPre] using hmem
        · rfl
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨d, hd⟩
    rcases hd with ⟨w, hw, hwz⟩
    have hpw :
        graphCoverRealizationProjection root
            (graphRealizationQuotient w) ∈ graphEdgeInterior e := by
      cases w with
      | inl wv =>
          simp [graphEdgeInteriorPre] at hw
      | inr w =>
          rcases w with ⟨we, t⟩
          change we = graphDiscreteEdge d.1 ∧ t ∈ Ioo (0 : I) 1 at hw
          rcases hw with ⟨rfl, ht⟩
          have hmap :
              graphCoverRealizationProjection root
                  (graphEdgePath d.1 t) = graphEdgePath e t := by
            calc
              graphCoverRealizationProjection root (graphEdgePath d.1 t) =
                  graphEdgePath (graphCoverEdgeProjection root d.1) t := by
                exact graphRealizationMap_edgePath
                  (graphCoverProjection root) d.1 t
              _ = graphEdgePath e t := by rw [d.2]
          change graphCoverRealizationProjection root
              (graphEdgePath d.1 t) ∈ graphEdgeInterior e
          exact hmap.symm ▸ graphEdgePath_mem_graphEdgeInterior e ht.1 ht.2
    change graphCoverRealizationProjection root
        (graphRealizationQuotient z) ∈ graphEdgeInterior e
    exact (congrArg (graphCoverRealizationProjection root) hwz) ▸ hpw

/-! The local charts above assemble into an honest covering map.  Vertices use
the lifted stars, while the open interval cells use their lifted interiors. -/

theorem graphCoverRealizationProjection_isCovering
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    (root : V) :
    IsCoveringMap (graphCoverRealizationProjection root) := by
  have hvertex : ∀ v : V,
      IsEvenlyCovered (graphCoverRealizationProjection root)
        (graphVertex v) (graphCoverVertexOver root v) := by
    intro v
    letI : Nonempty (graphCoverVertexOver root v) :=
      graphCoverVertexOver_nonempty root v
    letI : Nonempty (graphCoverRealization root) := by
      rcases (inferInstance : Nonempty (graphCoverVertexOver root v)) with ⟨x⟩
      exact ⟨graphVertex x.1⟩
    let t := (graphVertexStar_isOpen (v := v)).trivializationDiscrete
      (fun x : graphCoverVertexOver root v => graphVertexStar x.1)
      (graphVertexStar v)
      (fun x {W} hW =>
        graphCoverRealizationProjection_vertexStar_open_iff x hW)
      (fun x => graphCoverRealizationProjection_vertexStar_injective x)
      (fun x => graphCoverRealizationProjection_vertexStar_surjective x)
      (by
        intro x y hxy
        have hxy' : x.1 ≠ y.1 := by
          intro h
          apply hxy
          exact Subtype.ext h
        exact graphVertexStar_disjoint hxy')
      (by
        rw [graphCoverRealizationProjection_vertexStar_preimage])
    exact IsEvenlyCovered.of_trivialization
      (t := t) (graphVertex_mem_graphVertexStar v)
  have hedge : ∀ (e : Quiver.Total V) {y : graphRealization V},
      y ∈ graphEdgeInterior e →
        IsEvenlyCovered (graphCoverRealizationProjection root) y
          (graphCoverEdgeOver root e) := by
    intro e y hy
    letI : Nonempty (graphCoverEdgeOver root e) :=
      graphCoverEdgeOver_nonempty e
    letI : Nonempty (graphCoverRealization root) := by
      rcases (inferInstance : Nonempty (graphCoverEdgeOver root e)) with ⟨d⟩
      exact ⟨graphEdgePath d.1 graphHalf⟩
    let t := (graphEdgeInterior_isOpen e).trivializationDiscrete
      (fun d : graphCoverEdgeOver root e => graphEdgeInterior d.1)
      (graphEdgeInterior e)
      (fun d {W} hW =>
        graphCoverRealizationProjection_edgeInterior_open_iff d hW)
      (fun d => graphCoverRealizationProjection_edgeInterior_injective d.1)
      (fun d => graphCoverRealizationProjection_edgeInterior_surjective d)
      (by
        intro d₁ d₂ hd
        have hval : d₁.1 ≠ d₂.1 := by
          intro h
          apply hd
          exact Subtype.ext h
        exact graphEdgeInterior_disjoint hval)
      (by
        rw [graphCoverRealizationProjection_edgeInterior_preimage])
    exact IsEvenlyCovered.of_trivialization (t := t) hy
  intro y
  refine Quotient.inductionOn y ?_
  intro z
  cases z with
  | inl v =>
      have hv : graphRealizationQuotient (Sum.inl v) =
          graphVertex (graphVertexUnderlying v) := by
        have hv' : v = graphDiscreteVertex (graphVertexUnderlying v) := by
          simpa [graphDiscreteVertex, graphVertexUnderlying] using
            (WithTopology.toTopology_ofTopology v).symm
        calc
          graphRealizationQuotient (Sum.inl v) =
              graphRealizationQuotient (Sum.inl
                (graphDiscreteVertex (graphVertexUnderlying v))) := by rw [hv']
          _ = graphVertex (graphVertexUnderlying v) := rfl
      change IsEvenlyCovered (graphCoverRealizationProjection root)
        (graphRealizationQuotient (Sum.inl v))
        (graphCoverRealizationProjection root ⁻¹'
          {graphRealizationQuotient (Sum.inl v)})
      rw [hv]
      exact (hvertex (graphVertexUnderlying v)).to_isEvenlyCovered_preimage
  | inr z =>
      rcases z with ⟨ze, t⟩
      let e : Quiver.Total V := graphEdgeUnderlying ze
      have hze : ze = graphDiscreteEdge e := by
        simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
          (WithTopology.toTopology_ofTopology ze).symm
      by_cases ht0 : t = 0
      · subst t
        have hp : graphRealizationQuotient (Sum.inr
            ⟨ze, (0 : I)⟩) = graphVertex e.left := by
          calc
            graphRealizationQuotient (Sum.inr ⟨ze, (0 : I)⟩) =
                graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, (0 : I)⟩) := by rw [hze]
            _ = graphEdgePath e 0 := rfl
            _ = graphVertex e.left := graphEdgePath_zero e
        change IsEvenlyCovered (graphCoverRealizationProjection root)
          (graphRealizationQuotient (Sum.inr ⟨ze, (0 : I)⟩))
          (graphCoverRealizationProjection root ⁻¹'
            {graphRealizationQuotient (Sum.inr ⟨ze, (0 : I)⟩)})
        rw [hp]
        exact (hvertex e.left).to_isEvenlyCovered_preimage
      · by_cases ht1 : t = 1
        · subst t
          have hp : graphRealizationQuotient (Sum.inr
              ⟨ze, (1 : I)⟩) = graphVertex e.right := by
            calc
              graphRealizationQuotient (Sum.inr ⟨ze, (1 : I)⟩) =
                  graphRealizationQuotient (Sum.inr
                    ⟨graphDiscreteEdge e, (1 : I)⟩) := by rw [hze]
              _ = graphEdgePath e 1 := rfl
              _ = graphVertex e.right := graphEdgePath_one e
          change IsEvenlyCovered (graphCoverRealizationProjection root)
            (graphRealizationQuotient (Sum.inr ⟨ze, (1 : I)⟩))
            (graphCoverRealizationProjection root ⁻¹'
              {graphRealizationQuotient (Sum.inr ⟨ze, (1 : I)⟩)})
          rw [hp]
          exact (hvertex e.right).to_isEvenlyCovered_preimage
        · have ht0' : 0 < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have ht1' : t < 1 := lt_of_le_of_ne t.2.2 ht1
          have hy : graphRealizationQuotient (Sum.inr ⟨ze, t⟩) ∈
              graphEdgeInterior e := by
            rw [hze]
            exact graphEdgePath_mem_graphEdgeInterior e ht0' ht1'
          exact (hedge e hy).to_isEvenlyCovered_preimage

end FiniteGraphFreeGroup

end
end


section
/- Source component: external-src/FiniteGraphFreeGroup/TreeContraction.lean -/




open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval

noncomputable section

universe u

namespace FiniteGraphFreeGroup

/-!
# Contraction data for a directed tree realization

This file isolates the geometric part of the eventual graph comparison theorem.
For an arborescence, every vertex has a unique directed path from the root.  The
cellwise formula below contracts each edge along that root path.  The formula is
the usual square filling of a concatenated path:

`(t, s) ↦ p ((1 - s) * (1 + t) / 2)`.

The horizontal boundary is the edge, while the two vertical boundaries are the
contractions of its endpoints.
-/

section

variable {V : Type u} [Quiver.{u} V] [Quiver.Arborescence V]

/-- The path in the realization associated to a directed quiver path. -/
def graphRealizationDirectedPath {a b : V} (p : Quiver.Path a b) :
    Path (graphVertex a) (graphVertex b) := by
  induction p with
  | nil => exact Path.refl _
  | cons p e ih => exact ih.trans (graphRealizationForwardPath e)

/-- The unique root path in the realization of an arborescence. -/
noncomputable def graphTreeRootPath (b : V) :
    Path (graphVertex (Quiver.root V)) (graphVertex b) :=
  graphRealizationDirectedPath
    (default : Quiver.Path (Quiver.root V) b)

theorem graphTreeRootPath_cons {a b : V} (e : a ⟶ b) :
    graphTreeRootPath b =
      (graphTreeRootPath a).trans (graphRealizationForwardPath e) := by
  have h :
      (default : Quiver.Path (Quiver.root V) b) =
        (default : Quiver.Path (Quiver.root V) a).cons e :=
    Subsingleton.elim _ _
  unfold graphTreeRootPath
  rw [h]
  rfl

def treeContractionCoordinate (t s : I) : I :=
  ⟨(1 - (s : ℝ)) * ((1 + (t : ℝ)) / 2), by
    have hs : 0 ≤ 1 - (s : ℝ) := by linarith [s.2.2]
    have hs' : 1 - (s : ℝ) ≤ 1 := by linarith [s.2.1]
    have ht : 0 ≤ (1 + (t : ℝ)) / 2 := by linarith [t.2.1]
    have ht' : (1 + (t : ℝ)) / 2 ≤ 1 := by linarith [t.2.2]
    constructor
    · exact mul_nonneg hs ht
    · calc
        (1 - (s : ℝ)) * ((1 + (t : ℝ)) / 2) ≤
            1 * ((1 + (t : ℝ)) / 2) := mul_le_mul_of_nonneg_right hs' ht
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ht' (by norm_num)
        _ = 1 := by norm_num
  ⟩

@[simp]
theorem treeContractionCoordinate_zero_right (t : I) :
    treeContractionCoordinate t 0 = ⟨(1 + (t : ℝ)) / 2, by
      constructor <;> nlinarith [t.2.1, t.2.2]⟩ := by
  apply Subtype.ext
  simp [treeContractionCoordinate]

@[simp]
theorem treeContractionCoordinate_zero_left (s : I) :
    treeContractionCoordinate 0 s = ⟨(1 - (s : ℝ)) / 2, by
      constructor <;> nlinarith [s.2.1, s.2.2]⟩ := by
  apply Subtype.ext
  simp [treeContractionCoordinate]
  ring

@[simp]
theorem treeContractionCoordinate_one_left (s : I) :
    treeContractionCoordinate 1 s = ⟨1 - (s : ℝ), by
      constructor <;> nlinarith [s.2.1, s.2.2]⟩ := by
  apply Subtype.ext
  simp [treeContractionCoordinate]

@[simp]
theorem treeContractionCoordinate_one_right (t : I) :
    treeContractionCoordinate t 1 = 0 := by
  apply Subtype.ext
  simp [treeContractionCoordinate]

/-- The square which contracts the cell of an edge towards the root. -/
def graphTreeEdgeContraction (e : Quiver.Total V) : C(I × I, graphRealization V) where
  toFun p := graphTreeRootPath e.right (treeContractionCoordinate p.1 p.2)
  continuous_toFun := by
    apply (graphTreeRootPath e.right).continuous.comp
    let prop : ∀ p : I × I,
        (1 - (p.2 : ℝ)) * ((1 + (p.1 : ℝ)) / 2) ∈ I := fun p => by
      have hs : 0 ≤ 1 - (p.2 : ℝ) := by linarith [p.2.2.2]
      have hs' : 1 - (p.2 : ℝ) ≤ 1 := by linarith [p.2.2.1]
      have ht : 0 ≤ (1 + (p.1 : ℝ)) / 2 := by linarith [p.1.2.1]
      have ht' : (1 + (p.1 : ℝ)) / 2 ≤ 1 := by linarith [p.1.2.2]
      constructor
      · exact mul_nonneg hs ht
      · calc
          (1 - (p.2 : ℝ)) * ((1 + (p.1 : ℝ)) / 2) ≤
              1 * ((1 + (p.1 : ℝ)) / 2) := mul_le_mul_of_nonneg_right hs' ht
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ht' (by norm_num)
          _ = 1 := by norm_num
    have hcont : Continuous (fun p : I × I =>
        (⟨(1 - (p.2 : ℝ)) * ((1 + (p.1 : ℝ)) / 2), prop p⟩ : I)) :=
      Continuous.subtype_mk (by fun_prop) prop
    have heq : (fun p : I × I =>
        (⟨(1 - (p.2 : ℝ)) * ((1 + (p.1 : ℝ)) / 2), prop p⟩ : I)) =
        (fun p => treeContractionCoordinate p.1 p.2) := by
      funext p
      apply Subtype.ext
      rfl
    rw [heq] at hcont
    exact hcont

/-- The path which contracts a vertex of the tree to the root. -/
def graphTreeVertexContraction (v : V) : C(I, graphRealization V) :=
  (graphTreeRootPath v).symm.toContinuousMap

@[simp]
theorem graphTreeVertexContraction_apply (v : V) (s : I) :
    graphTreeVertexContraction v s = graphTreeRootPath v (σ s) := by
  rfl

@[simp]
theorem graphTreeEdgeContraction_zero_right (e : Quiver.Total V) (t : I) :
    graphTreeEdgeContraction e (t, 0) = graphEdgePath e t := by
  change graphTreeRootPath e.right (treeContractionCoordinate t 0) = graphEdgePath e t
  rw [graphTreeRootPath_cons e.hom, Path.trans_apply]
  by_cases ht : t = 0
  · subst t
    simp [treeContractionCoordinate]
  · have h : ¬(treeContractionCoordinate t 0 : ℝ) ≤ 1 / 2 := by
      rw [treeContractionCoordinate_zero_right]
      norm_num
      have ht_ne : (t : ℝ) ≠ 0 := by
        intro hzero
        apply ht
        apply Subtype.ext
        exact hzero
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht_ne)
      linarith
    rw [dif_neg h]
    change graphEdgePath e _ = graphEdgePath e t
    apply congrArg (graphEdgePath e)
    apply Subtype.ext
    change 2 * (treeContractionCoordinate t 0 : ℝ) - 1 = (t : ℝ)
    rw [treeContractionCoordinate_zero_right]
    ring

@[simp]
theorem graphTreeEdgeContraction_zero_left (e : Quiver.Total V) (s : I) :
    graphTreeEdgeContraction e (0, s) = graphTreeVertexContraction e.left s := by
  change graphTreeRootPath e.right (treeContractionCoordinate 0 s) =
    graphTreeRootPath e.left (σ s)
  rw [graphTreeRootPath_cons e.hom, Path.trans_apply]
  have h : (treeContractionCoordinate 0 s : ℝ) ≤ 1 / 2 := by
    rw [treeContractionCoordinate_zero_left]
    norm_num
    linarith [s.2.1]
  simp only [dif_pos h]
  apply congrArg (graphTreeRootPath e.left)
  apply Subtype.ext
  change 2 * (treeContractionCoordinate 0 s : ℝ) = (σ s : ℝ)
  rw [treeContractionCoordinate_zero_left]
  norm_num [unitInterval.coe_symm_eq]
  ring

@[simp]
theorem graphTreeEdgeContraction_one_left (e : Quiver.Total V) (s : I) :
    graphTreeEdgeContraction e (1, s) = graphTreeVertexContraction e.right s := by
  change graphTreeRootPath e.right (treeContractionCoordinate 1 s) =
    graphTreeRootPath e.right (σ s)
  rw [treeContractionCoordinate_one_left]
  congr 1

@[simp]
theorem graphTreeEdgeContraction_one_right (e : Quiver.Total V) (t : I) :
    graphTreeEdgeContraction e (t, 1) = graphVertex (Quiver.root V) := by
  change graphTreeRootPath e.right (treeContractionCoordinate t 1) =
    graphVertex (Quiver.root V)
  rw [treeContractionCoordinate_one_right]
  exact (graphTreeRootPath e.right).source

section QuotientContraction

/-! The cellwise squares agree on the endpoint generators, so the quotient
    universal property turns them into a global homotopy. -/

def graphTreeVertexFamily :
    C(WithDiscreteTopology V, C(I, graphRealization V)) where
  toFun v := graphTreeVertexContraction (graphVertexUnderlying v)
  continuous_toFun := continuous_of_discreteTopology

def graphTreeEdgeFamily :
    C((Σ _e : WithDiscreteTopology (Quiver.Total V), I),
      C(I, graphRealization V)) where
  toFun e := ContinuousMap.curry
    (graphTreeEdgeContraction (graphEdgeUnderlying e.1)) e.2
  continuous_toFun := by
    apply continuous_sigma
    intro e
    exact (ContinuousMap.curry
      (graphTreeEdgeContraction (graphEdgeUnderlying e))).continuous

def graphTreeVertexFamilyUncurry :
    C(WithDiscreteTopology V × I, graphRealization V) :=
  ContinuousMap.uncurry graphTreeVertexFamily

def graphTreeEdgeFamilyUncurry :
    C((Σ _e : WithDiscreteTopology (Quiver.Total V), I) × I,
      graphRealization V) :=
  ContinuousMap.uncurry graphTreeEdgeFamily

def graphTreeContractionPieces :
    C((WithDiscreteTopology V × I) ⊕
      ((Σ _e : WithDiscreteTopology (Quiver.Total V), I) × I),
      graphRealization V) where
  toFun := Sum.elim graphTreeVertexFamilyUncurry graphTreeEdgeFamilyUncurry
  continuous_toFun := continuous_sumElim.2 ⟨
    graphTreeVertexFamilyUncurry.continuous,
    graphTreeEdgeFamilyUncurry.continuous⟩

/-- The cellwise contraction before descending to the endpoint quotient. -/
def graphTreeContractionPre :
    C(graphRealizationPre V × I, graphRealization V) := by
  let pieces := graphTreeContractionPieces (V := V)
  let distribute := Homeomorph.sumProdDistrib
    (X := WithDiscreteTopology V)
    (Y := Σ _e : WithDiscreteTopology (Quiver.Total V), I)
    (Z := I)
  exact pieces.comp ⟨distribute, distribute.continuous⟩

@[simp]
theorem graphTreeContractionPre_vertex
    (v : WithDiscreteTopology V) (s : I) :
    graphTreeContractionPre (Sum.inl v, s) =
      graphTreeVertexContraction (graphVertexUnderlying v) s := by
  simp [graphTreeContractionPre, graphTreeContractionPieces,
    graphTreeVertexFamilyUncurry, graphTreeVertexFamily]

@[simp]
theorem graphTreeContractionPre_edge
    (e : WithDiscreteTopology (Quiver.Total V)) (t s : I) :
    graphTreeContractionPre (Sum.inr ⟨e, t⟩, s) =
      graphTreeEdgeContraction (graphEdgeUnderlying e) (t, s) := by
  simp [graphTreeContractionPre, graphTreeContractionPieces,
    graphTreeEdgeFamilyUncurry, graphTreeEdgeFamily]

theorem graphTreeContractionPre_respects
    {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) (s : I) :
    graphTreeContractionPre (x, s) = graphTreeContractionPre (y, s) := by
  induction h with
  | rel x y h =>
      cases h with
      | source e =>
          simp [graphTreeContractionPre_edge, graphTreeContractionPre_vertex,
            graphTreeEdgeContraction_zero_left]
      | target e =>
          simp [graphTreeContractionPre_edge, graphTreeContractionPre_vertex,
            graphTreeEdgeContraction_one_left]
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- The cellwise contraction descended through the endpoint quotient. -/
def graphTreeContraction :
    C(graphRealization V × I, graphRealization V) := by
  let f : graphRealization V × I → graphRealization V := fun z =>
    Quotient.lift (fun x => graphTreeContractionPre (x, z.2))
      (fun x y h => graphTreeContractionPre_respects h z.2) z.1
  refine { toFun := f, continuous_toFun := ?_ }
  apply isQuotientMap_quotient_mk'.continuous_lift_prod_left
  have hcomp : (fun p : graphRealizationPre V × I =>
      f (graphRealizationQuotient p.1, p.2)) =
      (graphTreeContractionPre (V := V) : graphRealizationPre V × I →
        graphRealization V) := by
    funext p
    rfl
  rw [hcomp]
  exact (graphTreeContractionPre (V := V)).continuous

@[simp]
theorem graphTreeContraction_quotient
    (x : graphRealizationPre V) (s : I) :
    graphTreeContraction (graphRealizationQuotient x, s) =
      graphTreeContractionPre (x, s) := by
  change Quotient.lift (fun y => graphTreeContractionPre (y, s))
      (fun y z h => graphTreeContractionPre_respects h s) (Quotient.mk' x) =
    graphTreeContractionPre (x, s)
  exact Quotient.lift_mk _ _ _

@[simp]
theorem graphTreeContraction_vertex
    (v : WithDiscreteTopology V) (s : I) :
    graphTreeContraction (graphVertex (graphVertexUnderlying v), s) =
      graphTreeVertexContraction (graphVertexUnderlying v) s := by
  change graphTreeContraction (graphRealizationQuotient (Sum.inl v), s) = _
  rw [graphTreeContraction_quotient]
  exact graphTreeContractionPre_vertex v s

@[simp]
theorem graphTreeContraction_edge
    (e : WithDiscreteTopology (Quiver.Total V)) (t s : I) :
    graphTreeContraction
        (graphRealizationQuotient (Sum.inr ⟨e, t⟩), s) =
      graphTreeEdgeContraction (graphEdgeUnderlying e) (t, s) := by
  rw [graphTreeContraction_quotient]
  exact graphTreeContractionPre_edge e t s

theorem graphTreeContraction_zero (x : graphRealization V) :
    graphTreeContraction (x, 0) = x := by
  refine Quotient.inductionOn x ?_
  intro x
  cases x with
  | inl v =>
      change graphTreeContraction
          (graphRealizationQuotient (Sum.inl v), 0) =
        graphRealizationQuotient (Sum.inl v)
      rw [graphTreeContraction_quotient, graphTreeContractionPre_vertex]
      change graphTreeRootPath (graphVertexUnderlying v) (σ 0) =
        graphRealizationQuotient (Sum.inl v)
      rw [show σ (0 : I) = 1 by simp]
      exact (graphTreeRootPath (graphVertexUnderlying v)).target.trans rfl
  | inr z =>
      rcases z with ⟨e, t⟩
      change graphTreeContraction
          (graphRealizationQuotient (Sum.inr ⟨e, t⟩), 0) =
        graphRealizationQuotient (Sum.inr ⟨e, t⟩)
      rw [graphTreeContraction_quotient, graphTreeContractionPre_edge,
        graphTreeEdgeContraction_zero_right]
      rfl

theorem graphTreeContraction_one (x : graphRealization V) :
    graphTreeContraction (x, 1) = graphVertex (Quiver.root V) := by
  refine Quotient.inductionOn x ?_
  intro x
  cases x with
  | inl v =>
      change graphTreeContraction
          (graphRealizationQuotient (Sum.inl v), 1) =
        graphVertex (Quiver.root V)
      rw [graphTreeContraction_quotient, graphTreeContractionPre_vertex]
      change graphTreeRootPath (graphVertexUnderlying v) (σ 1) =
        graphVertex (Quiver.root V)
      rw [show σ (1 : I) = 0 by simp]
      exact (graphTreeRootPath (graphVertexUnderlying v)).source
  | inr z =>
      rcases z with ⟨e, t⟩
      change graphTreeContraction
          (graphRealizationQuotient (Sum.inr ⟨e, t⟩), 1) =
        graphVertex (Quiver.root V)
      rw [graphTreeContraction_quotient, graphTreeContractionPre_edge,
        graphTreeEdgeContraction_one_right]

/-- An arborescence realization is contractible. -/
noncomputable instance graphRealization_contractible :
    ContractibleSpace (graphRealization V) where
  hequiv_unit' := by
    let rootPoint : graphRealization V := graphVertex (Quiver.root V)
    let reverseContraction : C(I × graphRealization V, graphRealization V) := {
      toFun p := graphTreeContraction (p.2, σ p.1)
      continuous_toFun := by
        exact (graphTreeContraction (V := V)).continuous.comp (by fun_prop) }
    refine ⟨{
      toFun := ContinuousMap.const _ (),
      invFun := ContinuousMap.const _ rootPoint,
      left_inv := ?_,
      right_inv := ?_ }⟩
    · exact ⟨{
        toFun := reverseContraction,
        map_zero_left := by
          intro x
          simpa [reverseContraction, rootPoint] using graphTreeContraction_one x,
        map_one_left := by
          intro x
          simpa [reverseContraction] using graphTreeContraction_zero x }⟩
    · have hcomp :
          (ContinuousMap.const (graphRealization V) ()).comp
              (ContinuousMap.const Unit rootPoint) =
            ContinuousMap.id Unit := by
        ext x
      rw [hcomp]

end QuotientContraction

theorem graphRealization_tree_simplyConnected :
    SimplyConnectedSpace (graphRealization V) := by
  infer_instance

end

end FiniteGraphFreeGroup

end
end


section
/- Source component: external-src/FiniteGraphFreeGroup/TopologicalComparison.lean -/




open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
open ContinuousMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

namespace FiniteGraphFreeGroup

variable {V : Type u} [Quiver.{u} V]

def symEdgeLetter {a b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (Quiver.symmetrifyQuiver V) a b) :
    Quiver.Total V × Bool := by
  cases e using Sum.casesOn with
  | inl e => exact (⟨a, b, e⟩, true)
  | inr e => exact (⟨b, a, e⟩, false)

def symPathWord {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (Quiver.symmetrifyQuiver V) a b) :
    List (Quiver.Total V × Bool) := by
  induction p with
  | nil => exact []
  | cons p e ih => exact symEdgeLetter e :: ih

def coverSymPathValue {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    (graphCoverSymmetricFreeGroupoidMap root).obj a ⟶
      (graphCoverSymmetricFreeGroupoidMap root).obj b :=
  (CategoryTheory.Paths.lift (graphCoverSymmetricFreeGroupoidMap root)).map p

theorem coverSymPathValue_cons {root : V}
    {a b c : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b)
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) b c) :
    coverSymPathValue (@Quiver.Path.cons (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) _ _ _ p e) =
      coverSymPathValue p ≫ (graphCoverSymmetricFreeGroupoidMap root).map e := by
  exact CategoryTheory.Paths.lift_cons (graphCoverSymmetricFreeGroupoidMap root) p e

theorem graphCoverSymmetricFreeGroupoidMap_endpoint {root : V}
    {y z : Symmetrify (graphCoverVertex root)}
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) y z) :
    (z : graphCoverVertex root).2 =
      (y : graphCoverVertex root).2 ≫
        (graphCoverSymmetricFreeGroupoidMap root).map e := by
  change graphCoverVertex root at y z
  cases e using Sum.casesOn with
  | inl e =>
      exact e.property.symm
  | inr e =>
      calc
        z.2 = (z.2 ≫ (Quiver.FreeGroupoid.of V).map e.1) ≫
            Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1) := by
          simp [Category.assoc]
        _ = y.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1) := by
          rw [e.property]
        _ = y.2 ≫ (graphCoverSymmetricFreeGroupoidMap root).map (Sum.inr e) := by
          rfl

theorem coverSymPathValue_endpoint {root : V} (x : graphCoverVertex root)
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) x) :
    x.2 = coverSymPathValue p := by
  induction p using
      (@Quiver.Path.rec (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))) with
  | nil =>
      rfl
  | @cons y z p e ih =>
      change graphCoverVertex root at y z
      rw [coverSymPathValue_cons]
      exact (graphCoverSymmetricFreeGroupoidMap_endpoint e).trans
        (congrArg (fun q => q ≫ (graphCoverSymmetricFreeGroupoidMap root).map e) ih)

abbrev baseSymPathValue {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (Quiver.symmetrifyQuiver V) a b) :
    (Quiver.FreeGroupoid.of V).obj a ⟶ (Quiver.FreeGroupoid.of V).obj b :=
  Quot.mk _ p

theorem coverSymPathValue_eq_baseSymPathValue {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    coverSymPathValue p =
      baseSymPathValue ((graphCoverProjection root).symmetrify.mapPath p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
      rw [coverSymPathValue_cons, ih]
      cases e using Sum.casesOn <;> rfl
def graphFreeGroupPrefunctor {V : Type u} [Quiver.{u} V] :
    V ⥤q CategoryTheory.SingleObj (FreeGroup (Quiver.Total V)) where
  obj _ := ()
  map e := FreeGroup.of ⟨_, _, e⟩

abbrev singleObjHomValue {M : Type u} [Monoid M]
    {x y : CategoryTheory.SingleObj M} (f : x ⟶ y) : M := f

abbrev graphFreeGroupoidToFreeGroup {V : Type u} [Quiver.{u} V] :
    Quiver.FreeGroupoid V ⥤ CategoryTheory.SingleObj (FreeGroup (Quiver.Total V)) :=
  Quiver.FreeGroupoid.lift (graphFreeGroupPrefunctor (V := V))

def coverSymEdgeLetter {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    Quiver.Total V × Bool := by
  cases e using Sum.casesOn with
  | inl e => exact (⟨_, _, e.1⟩, true)
  | inr e => exact (⟨_, _, e.1⟩, false)

def coverSymPathWord {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    List (Quiver.Total V × Bool) := by
  induction p with
  | nil => exact []
  | cons p e ih => exact coverSymEdgeLetter e :: ih

theorem coverSymPathWord_cons {root : V}
    {a b c : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b)
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) b c) :
    coverSymPathWord
      (@Quiver.Path.cons (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root)) _ _ _ p e) =
      coverSymEdgeLetter e :: coverSymPathWord p := by
  rfl

inductive symPathNoBacktrack {W : Type u} [Quiver.{u} W]
    {a : Symmetrify W} : ∀ {b : Symmetrify W},
      @Quiver.Path (Symmetrify W) (Quiver.symmetrifyQuiver W) a b → Prop
  | nil : symPathNoBacktrack
      (@Quiver.Path.nil (Symmetrify W) (Quiver.symmetrifyQuiver W) a)
  | cons {b c : Symmetrify W}
      (p : @Quiver.Path (Symmetrify W) (Quiver.symmetrifyQuiver W) a b)
      (e : @Quiver.Hom (Symmetrify W) (Quiver.symmetrifyQuiver W) b c) :
      symPathNoBacktrack p →
      (∀ {d : Symmetrify W}
        (q : @Quiver.Path (Symmetrify W) (Quiver.symmetrifyQuiver W) a d)
        (f : @Quiver.Hom (Symmetrify W) (Quiver.symmetrifyQuiver W) d b),
        p = @Quiver.Path.cons (Symmetrify W) (Quiver.symmetrifyQuiver W)
          _ _ _ q f →
          (⟨b, c, e⟩ : Quiver.Total (Symmetrify W)) ≠
            ⟨b, d, Quiver.reverse f⟩) →
      symPathNoBacktrack
        (@Quiver.Path.cons (Symmetrify W) (Quiver.symmetrifyQuiver W)
          _ _ _ p e)

theorem symPathNoBacktrack_of_shortest {W : Type u} [Quiver.{u} W]
    {r a : Symmetrify W}
    (p : @Quiver.Path (Symmetrify W) (Quiver.symmetrifyQuiver W) r a)
    (hshort : ∀ q : @Quiver.Path (Symmetrify W)
      (Quiver.symmetrifyQuiver W) r a, p.length ≤ q.length) :
    symPathNoBacktrack p := by
  induction p using
      (@Quiver.Path.rec (Symmetrify W) (Quiver.symmetrifyQuiver W)) with
  | nil =>
      exact symPathNoBacktrack.nil
  | @cons b c p e ih =>
      apply symPathNoBacktrack.cons p e
      · apply ih
        intro q
        have h := hshort
          (@Quiver.Path.cons (Symmetrify W) (Quiver.symmetrifyQuiver W)
            _ _ _ q e)
        simp only [Quiver.Path.length_cons] at h ⊢
        omega
      · intro d q f hpq hcancel
        have hc : c = d := congrArg Quiver.Total.right hcancel
        cases hc
        have h := hshort q
        rw [hpq] at h
        simp only [Quiver.Path.length_cons] at h
        omega

theorem coverSymEdgeLetter_cancel {root : V}
    {a b c : Symmetrify (graphCoverVertex root)}
    (f : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b)
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) b c)
    (hbase : (coverSymEdgeLetter e).1 = (coverSymEdgeLetter f).1)
    (hbool : (coverSymEdgeLetter e).2 = !(coverSymEdgeLetter f).2) :
    (⟨b, c, e⟩ : Quiver.Total (Symmetrify (graphCoverVertex root))) =
      ⟨b, a, Quiver.reverse f⟩ := by
  change graphCoverVertex root at a b c
  cases e using Sum.casesOn with
  | inl e =>
      cases f using Sum.casesOn with
      | inl f => simp [coverSymEdgeLetter] at hbool
      | inr f =>
          have htot :
              (⟨b.1, c.1, e.1⟩ : Quiver.Total V) =
                ⟨b.1, a.1, f.1⟩ := by
            simpa [coverSymEdgeLetter] using hbase
          have hstar := graphCoverStarEquiv_map_eq_of_total_eq
            b ⟨b, c, e⟩ ⟨b, a, f⟩ rfl rfl htot
          have hstar' := (graphCoverStarEquiv root b).injective hstar
          have htotal := graphCover_total_eq_of_star_eq
            b ⟨b, c, e⟩ ⟨b, a, f⟩ rfl rfl hstar'
          cases htotal
          rfl
  | inr e =>
      cases f using Sum.casesOn with
      | inr f => simp [coverSymEdgeLetter] at hbool
      | inl f =>
          have htot :
              (⟨c.1, b.1, e.1⟩ : Quiver.Total V) =
                ⟨a.1, b.1, f.1⟩ := by
            simpa [coverSymEdgeLetter] using hbase
          have hcostar := graphCoverCostarEquiv_map_eq_of_total_eq
            b ⟨c, b, e⟩ ⟨a, b, f⟩ rfl rfl htot
          have hcostar' := (graphCoverCostarEquiv root b).injective hcostar
          have htotal := graphCover_total_eq_of_costar_eq
            b ⟨c, b, e⟩ ⟨a, b, f⟩ rfl rfl hcostar'
          cases htotal
          rfl

theorem coverSymEdge_eq_of_letter_eq {root : V}
    {a b c : Symmetrify (graphCoverVertex root)}
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b)
    (f : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a c)
    (h : coverSymEdgeLetter e = coverSymEdgeLetter f) : HEq e f := by
  change graphCoverVertex root at a b c
  cases e using Sum.casesOn with
  | inl e =>
      cases f using Sum.casesOn with
      | inl f =>
          have htot :
              (⟨a.1, b.1, e.1⟩ : Quiver.Total V) =
                ⟨a.1, c.1, f.1⟩ := by
            simpa [coverSymEdgeLetter] using congrArg Prod.fst h
          have hstar := graphCoverStarEquiv_map_eq_of_total_eq
            a ⟨a, b, e⟩ ⟨a, c, f⟩ rfl rfl htot
          have hstar' := (graphCoverStarEquiv root a).injective hstar
          cases hstar'
          exact HEq.rfl
      | inr f =>
          simp [coverSymEdgeLetter] at h
  | inr e =>
      cases f using Sum.casesOn with
      | inl f =>
          simp [coverSymEdgeLetter] at h
      | inr f =>
          have htot :
              (⟨b.1, a.1, e.1⟩ : Quiver.Total V) =
                ⟨c.1, a.1, f.1⟩ := by
            simpa [coverSymEdgeLetter] using congrArg Prod.fst h
          have hcostar := graphCoverCostarEquiv_map_eq_of_total_eq
            a ⟨b, a, e⟩ ⟨c, a, f⟩ rfl rfl htot
          have hcostar' := (graphCoverCostarEquiv root a).injective hcostar
          cases hcostar'
          exact HEq.rfl

theorem coverSymPathWord_isReduced {root : V}
    {a : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) a)
    (hp : symPathNoBacktrack p) :
    FreeGroup.IsReduced (coverSymPathWord p) := by
  induction hp with
  | nil =>
      exact FreeGroup.IsReduced.nil
  | @cons b c p e hp hlast ih =>
      rw [coverSymPathWord_cons]
      cases p with
      | nil =>
          exact FreeGroup.IsReduced.singleton
      | @cons d b q f =>
          rw [coverSymPathWord_cons]
          rw [FreeGroup.isReduced_cons_cons]
          constructor
          · intro hbase
            by_contra hbool
            have hopp : (coverSymEdgeLetter e).2 =
                !(coverSymEdgeLetter f).2 := by
              cases he : (coverSymEdgeLetter e).2 <;>
                cases hf : (coverSymEdgeLetter f).2 <;> simp_all
            have htotal := coverSymEdgeLetter_cancel f e hbase hopp
            exact hlast q f rfl htotal
          · exact ih

abbrev coverFreeGroupValue {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    FreeGroup (Quiver.Total V) :=
  singleObjHomValue ((graphFreeGroupoidToFreeGroup (V := V)).map
    (coverSymPathValue p))

theorem coverFreeGroupValue_nil {root : V} (x : graphCoverVertex root) :
    coverFreeGroupValue
      (Quiver.Path.nil : @Quiver.Path (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root)) x x) = 1 := by
  simp [coverFreeGroupValue, coverSymPathValue, CategoryTheory.Paths.lift_nil]
  change (1 : FreeGroup (Quiver.Total V)) = 1
  rfl

theorem coverFreeGroupValue_cons {root : V}
    {a b c : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b)
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) b c) :
    coverFreeGroupValue (@Quiver.Path.cons (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) _ _ _ p e) =
      singleObjHomValue ((graphFreeGroupoidToFreeGroup (V := V)).map
          ((graphCoverSymmetricFreeGroupoidMap root).map e)) *
        coverFreeGroupValue p := by
  unfold coverFreeGroupValue
  rw [coverSymPathValue_cons, Functor.map_comp, SingleObj.comp_as_mul]

theorem graphFreeGroupoidToFreeGroup_map_pos {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) :
    singleObjHomValue ((graphFreeGroupoidToFreeGroup (V := V)).map
      ((Quiver.FreeGroupoid.of V).map e.hom)) =
      FreeGroup.of e := by
  change (Quiver.FreeGroupoid.lift (graphFreeGroupPrefunctor (V := V))).map
      ((Quiver.FreeGroupoid.of V).map e.hom) =
      (graphFreeGroupPrefunctor (V := V)).map e.hom
  have h := Quiver.FreeGroupoid.lift_spec (graphFreeGroupPrefunctor (V := V))
  have hm := congrArg (fun ψ => ψ.map e.hom) h
  have hm' : singleObjHomValue
        ((Quiver.FreeGroupoid.lift (graphFreeGroupPrefunctor (V := V))).map
          ((Quiver.FreeGroupoid.of V).map e.hom)) =
      singleObjHomValue ((graphFreeGroupPrefunctor (V := V)).map e.hom) := by
    exact hm
  simpa [graphFreeGroupPrefunctor] using hm'

theorem coverFreeGroupMap_letter {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    singleObjHomValue ((graphFreeGroupoidToFreeGroup (V := V)).map
      ((graphCoverSymmetricFreeGroupoidMap root).map e)) =
      FreeGroup.mk [coverSymEdgeLetter e] := by
  cases e using Sum.casesOn with
  | inl e =>
      rw [graphCoverSymmetricFreeGroupoidMap_map_pos]
      have h := graphFreeGroupoidToFreeGroup_map_pos
        (V := V) (⟨_, _, e.1⟩ : Quiver.Total V)
      exact h
  | inr e =>
      change singleObjHomValue ((graphFreeGroupoidToFreeGroup (V := V)).map
        (Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1))) = _
      rw [Groupoid.inv_eq_inv, Functor.map_inv, SingleObj.inv_as_inv]
      have h := graphFreeGroupoidToFreeGroup_map_pos
        (V := V) (⟨_, _, e.1⟩ : Quiver.Total V)
      exact congrArg (fun q => q⁻¹) h

theorem coverFreeGroupValue_cons_letter {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) a)
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    coverFreeGroupValue
      (@Quiver.Path.cons (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) _ _ _ p e) =
      FreeGroup.mk [coverSymEdgeLetter e] * coverFreeGroupValue p := by
  rw [coverFreeGroupValue_cons, coverFreeGroupMap_letter]

theorem coverFreeGroupValue_eq_word {root : V}
    {a : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) a) :
    coverFreeGroupValue p = FreeGroup.mk (coverSymPathWord p) := by
  induction p using
      (@Quiver.Path.rec (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))) with
  | nil =>
      simp [coverFreeGroupValue_nil, coverSymPathWord]
      exact FreeGroup.one_eq_mk
  | @cons y z p e ih =>
      rw [coverFreeGroupValue_cons_letter, ih, FreeGroup.mul_mk]
      rfl

theorem coverSymPathWord_length {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    (coverSymPathWord p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
      rw [coverSymPathWord_cons, List.length_cons, Quiver.Path.length_cons]
      simp [ih]

theorem coverFreeGroupValue_eq_of_endpoint {root : V}
    {a : Symmetrify (graphCoverVertex root)}
    (p q : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) a) :
    coverFreeGroupValue p = coverFreeGroupValue q := by
  have hvalue : coverSymPathValue p = coverSymPathValue q :=
    (coverSymPathValue_endpoint a p).symm.trans
      (coverSymPathValue_endpoint a q)
  exact congrArg (fun h => singleObjHomValue
    ((graphFreeGroupoidToFreeGroup (V := V)).map h)) hvalue

theorem coverSymEdge_star_eq_of_letter_eq {root : V}
    {a b c : Symmetrify (graphCoverVertex root)}
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b)
    (f : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a c)
    (h : coverSymEdgeLetter e = coverSymEdgeLetter f) :
    (⟨b, e⟩ : Quiver.Star a) = ⟨c, f⟩ := by
  change graphCoverVertex root at a b c
  cases e using Sum.casesOn with
  | inl e =>
      cases f using Sum.casesOn with
      | inl f =>
          have htot :
              (⟨a.1, b.1, e.1⟩ : Quiver.Total V) =
                ⟨a.1, c.1, f.1⟩ := by
            simpa [coverSymEdgeLetter] using congrArg Prod.fst h
          have hstar := graphCoverStarEquiv_map_eq_of_total_eq
            a ⟨a, b, e⟩ ⟨a, c, f⟩ rfl rfl htot
          have hstar' := (graphCoverStarEquiv root a).injective hstar
          cases hstar'
          rfl
      | inr f => simp [coverSymEdgeLetter] at h
  | inr e =>
      cases f using Sum.casesOn with
      | inl f => simp [coverSymEdgeLetter] at h
      | inr f =>
          have htot :
              (⟨b.1, a.1, e.1⟩ : Quiver.Total V) =
                ⟨c.1, a.1, f.1⟩ := by
            simpa [coverSymEdgeLetter] using congrArg Prod.fst h
          have hcostar := graphCoverCostarEquiv_map_eq_of_total_eq
            a ⟨b, a, e⟩ ⟨c, a, f⟩ rfl rfl htot
          have hcostar' := (graphCoverCostarEquiv root a).injective hcostar
          cases hcostar'
          rfl

theorem coverSymPathStar_eq_of_word_eq {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) a)
    (q : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) b)
    (h : coverSymPathWord p = coverSymPathWord q) :
    (⟨a, p⟩ : Σ c : Symmetrify (graphCoverVertex root),
      @Quiver.Path (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))
        (graphCoverRootVertex root) c) =
      ⟨b, q⟩ := by
  induction p using
      (@Quiver.Path.rec (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))) generalizing b with
  | nil =>
      cases q with
      | nil => rfl
      | cons q f => cases h
  | @cons c d p e ih =>
      cases q with
      | nil => cases h
      | @cons c' d' q f =>
          have h' : coverSymEdgeLetter e :: coverSymPathWord p =
              coverSymEdgeLetter f :: coverSymPathWord q := by
            simpa [coverSymPathWord] using h
          injection h' with hhead htail
          have hpq := ih q htail
          cases hpq
          have hstar := coverSymEdge_star_eq_of_letter_eq e f hhead
          cases hstar
          rfl

theorem coverSymPath_eq_of_same_endpoint_of_noBacktrack {root : V}
    {a : Symmetrify (graphCoverVertex root)}
    (p q : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) a)
    (hp : symPathNoBacktrack p) (hq : symPathNoBacktrack q) : p = q := by
  classical
  have hgroup := coverFreeGroupValue_eq_of_endpoint p q
  rw [coverFreeGroupValue_eq_word p, coverFreeGroupValue_eq_word q] at hgroup
  have hword : coverSymPathWord p = coverSymPathWord q := by
    have hred := FreeGroup.reduce.sound hgroup
    simpa [(coverSymPathWord_isReduced p hp).reduce_eq,
      (coverSymPathWord_isReduced q hq).reduce_eq] using hred
  have hstar := coverSymPathStar_eq_of_word_eq p q hword
  exact eq_of_heq (Sigma.ext_iff.mp hstar).2

theorem graphCoverSymmetric_rootedConnected {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) :
    @RootedConnected (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) := by
  refine ⟨?_⟩
  intro x
  rcases x with ⟨v, p⟩
  refine Quot.inductionOn p ?_
  intro p
  let φ := (graphCoverProjection root).symmetrify
  obtain ⟨⟨x, q⟩, hq⟩ :=
    ((graphCoverProjection_isCovering root).symmetrify.pathStar_bijective
      (graphCoverRootVertex root)).2 ⟨v, p⟩
  have hqparts := Sigma.mk.inj_iff.mp hq
  obtain ⟨hq', hq''⟩ := hqparts
  change x.1 = v at hq'
  cases hq'
  have hmap : φ.mapPath q = p := eq_of_heq hq''
  have hx2 : x.2 = baseSymPathValue p := by
    have hx2' := (coverSymPathValue_endpoint x q).trans
      (coverSymPathValue_eq_baseSymPathValue q)
    rw [hmap] at hx2'
    exact hx2'
  have hx : x = ⟨x.1, Quot.mk _ p⟩ := by
    refine Sigma.ext (x := x) (y := ⟨x.1, Quot.mk _ p⟩) rfl ?_
    exact heq_of_eq hx2
  rw [← hx]
  exact ⟨q⟩

noncomputable def graphCoverSymmetricTree {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) :
    WideSubquiver (Symmetrify (graphCoverVertex root)) := by
  letI : @RootedConnected (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) := graphCoverSymmetric_rootedConnected root
  exact geodesicSubtree (graphCoverRootVertex root)

theorem graphCoverSymmetric_edge_or_reverse_mem_tree {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V)
    {a b : Symmetrify (graphCoverVertex root)}
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    e ∈ graphCoverSymmetricTree root a b ∨
      Quiver.reverse e ∈ graphCoverSymmetricTree root b a := by
  classical
  letI : @RootedConnected (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) := graphCoverSymmetric_rootedConnected root
  change e ∈ @geodesicSubtree (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) _ a b ∨
    Quiver.reverse e ∈ @geodesicSubtree (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) _ b a
  generalize hP : @shortestPath (Symmetrify (graphCoverVertex root))
    (Quiver.symmetrifyQuiver (graphCoverVertex root))
    (graphCoverRootVertex root) _ a = p
  have hp : symPathNoBacktrack p := by
    apply symPathNoBacktrack_of_shortest p
    intro q
    rw [← hP]
    exact @shortest_path_spec (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) _ a q
  by_cases hnb : symPathNoBacktrack (p.cons e)
  · left
    change ∃ q : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) a,
      @shortestPath (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))
        (graphCoverRootVertex root) _ b = q.cons e
    refine ⟨p, ?_⟩
    have hq : symPathNoBacktrack (@shortestPath
        (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))
        (graphCoverRootVertex root) _ b) := by
      apply symPathNoBacktrack_of_shortest
      intro q
      exact @shortest_path_spec (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))
        (graphCoverRootVertex root) _ b q
    exact (coverSymPath_eq_of_same_endpoint_of_noBacktrack
      (p.cons e) (@shortestPath (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))
        (graphCoverRootVertex root) _ b) hnb hq).symm
  · cases p with
    | nil =>
        exfalso
        apply hnb
        apply symPathNoBacktrack.cons (Quiver.Path.nil) e
          symPathNoBacktrack.nil
        intro d q f hpq hcancel
        exact (Quiver.Path.nil_ne_cons q f) hpq
    | @cons d a q f =>
        have hnot : ¬ ((⟨a, b, e⟩ : Quiver.Total
            (Symmetrify (graphCoverVertex root))) ≠
            ⟨a, d, Quiver.reverse f⟩) := by
          intro hne
          apply hnb
          apply symPathNoBacktrack.cons (q.cons f) e hp
          intro d' q' f' hpq' hcancel'
          have hdd : d = d' :=
            Quiver.Path.obj_eq_of_cons_eq_cons hpq'
          cases hdd
          have hff : HEq f f' :=
            Quiver.Path.hom_heq_of_cons_eq_cons hpq'
          have hff' : f = f' := eq_of_heq hff
          cases hff'
          exact hne hcancel'
        have htotal : (⟨a, b, e⟩ : Quiver.Total
            (Symmetrify (graphCoverVertex root))) =
            ⟨a, d, Quiver.reverse f⟩ := Classical.not_not.mp hnot
        right
        have hbd : b = d := (Quiver.Total.ext_iff.mp htotal).2.1
        cases hbd
        have hef : e = Quiver.reverse f :=
          eq_of_heq (Quiver.Total.ext_iff.mp htotal).2.2
        change ∃ r : @Quiver.Path (Symmetrify (graphCoverVertex root))
          (Quiver.symmetrifyQuiver (graphCoverVertex root))
          (graphCoverRootVertex root) b,
          @shortestPath (Symmetrify (graphCoverVertex root))
            (Quiver.symmetrifyQuiver (graphCoverVertex root))
            (graphCoverRootVertex root) _ a =
            r.cons (Quiver.reverse e)
        have hfmem : f ∈ @geodesicSubtree (Symmetrify (graphCoverVertex root))
            (Quiver.symmetrifyQuiver (graphCoverVertex root))
            (graphCoverRootVertex root) _ b a := by
          change ∃ r : @Quiver.Path (Symmetrify (graphCoverVertex root))
            (Quiver.symmetrifyQuiver (graphCoverVertex root))
            (graphCoverRootVertex root) b,
            @shortestPath (Symmetrify (graphCoverVertex root))
              (Quiver.symmetrifyQuiver (graphCoverVertex root))
              (graphCoverRootVertex root) _ a = r.cons f
          exact ⟨q, hP⟩
        change ∃ r : @Quiver.Path (Symmetrify (graphCoverVertex root))
          (Quiver.symmetrifyQuiver (graphCoverVertex root))
          (graphCoverRootVertex root) b,
          @shortestPath (Symmetrify (graphCoverVertex root))
            (Quiver.symmetrifyQuiver (graphCoverVertex root))
            (graphCoverRootVertex root) _ a = r.cons f at hfmem
        simpa [hef] using hfmem

def graphRealizationSignedPreMap {U W : Type u} [Quiver.{u} U] [Quiver.{u} W]
    (f : U → W) (g : Quiver.Total U → Quiver.Total W)
    (r : Quiver.Total U → C(I, I)) :
    graphRealizationPre U → graphRealizationPre W :=
  Sum.elim
    (fun v => Sum.inl (graphDiscreteVertex (f (graphVertexUnderlying v))))
    (fun z =>
      let e := graphEdgeUnderlying z.1
      Sum.inr ⟨graphDiscreteEdge (g e), r e z.2⟩)

theorem graphRealizationSignedPreMap_continuous
    {U W : Type u} [Quiver.{u} U] [Quiver.{u} W]
    (f : U → W) (g : Quiver.Total U → Quiver.Total W)
    (r : Quiver.Total U → C(I, I)) :
    Continuous (graphRealizationSignedPreMap f g r) := by
  apply continuous_sumElim.2
  constructor
  · exact continuous_inl.comp continuous_of_discreteTopology
  · apply continuous_inr.comp
    apply continuous_sigma
    intro e
    change Continuous (fun t : I =>
      (⟨graphDiscreteEdge (g (graphEdgeUnderlying e)),
        r (graphEdgeUnderlying e) t⟩ :
        Σ _e : WithDiscreteTopology (Quiver.Total W), I))
    exact (continuous_sigmaMk (i :=
      graphDiscreteEdge (g (graphEdgeUnderlying e)))).comp
      (r (graphEdgeUnderlying e)).continuous

def graphRealizationSignedMap {U W : Type u} [Quiver.{u} U] [Quiver.{u} W]
    (f : U → W) (g : Quiver.Total U → Quiver.Total W)
    (r : Quiver.Total U → C(I, I))
    (h0 : ∀ e : Quiver.Total U,
      graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (g e), r e 0⟩) =
        graphVertex (f e.left))
    (h1 : ∀ e : Quiver.Total U,
      graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (g e), r e 1⟩) =
        graphVertex (f e.right)) :
    graphRealization U → graphRealization W := by
  let F : graphRealizationPre U → graphRealization W := fun x =>
    graphRealizationQuotient (graphRealizationSignedPreMap f g r x)
  refine Quotient.lift F ?_
  intro x y h
  induction h with
  | rel x y h =>
      cases h with
      | source e => simpa [F, graphRealizationSignedPreMap] using h0 e
      | target e => simpa [F, graphRealizationSignedPreMap] using h1 e
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem continuous_graphRealizationSignedMap
    {U W : Type u} [Quiver.{u} U] [Quiver.{u} W]
    (f : U → W) (g : Quiver.Total U → Quiver.Total W)
    (r : Quiver.Total U → C(I, I))
    (h0 : ∀ e : Quiver.Total U,
      graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (g e), r e 0⟩) =
        graphVertex (f e.left))
    (h1 : ∀ e : Quiver.Total U,
      graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (g e), r e 1⟩) =
        graphVertex (f e.right)) :
    Continuous (graphRealizationSignedMap f g r h0 h1) := by
  let F : graphRealizationPre U → graphRealization W := fun x =>
    graphRealizationQuotient (graphRealizationSignedPreMap f g r x)
  have hcont : Continuous F :=
    continuous_quotient_mk'.comp (graphRealizationSignedPreMap_continuous f g r)
  change Continuous (Quotient.lift F _)
  exact hcont.quotient_lift _

@[simp]
theorem graphRealizationSignedMap_vertex
    {U W : Type u} [Quiver.{u} U] [Quiver.{u} W]
    (f : U → W) (g : Quiver.Total U → Quiver.Total W)
    (r : Quiver.Total U → C(I, I))
    (h0 : ∀ e : Quiver.Total U,
      graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (g e), r e 0⟩) =
        graphVertex (f e.left))
    (h1 : ∀ e : Quiver.Total U,
      graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (g e), r e 1⟩) =
        graphVertex (f e.right))
    (v : U) :
    graphRealizationSignedMap f g r h0 h1 (graphVertex v) = graphVertex (f v) := rfl

@[simp]
theorem graphRealizationSignedMap_edgePath
    {U W : Type u} [Quiver.{u} U] [Quiver.{u} W]
    (f : U → W) (g : Quiver.Total U → Quiver.Total W)
    (r : Quiver.Total U → C(I, I))
    (h0 : ∀ e : Quiver.Total U,
      graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (g e), r e 0⟩) =
        graphVertex (f e.left))
    (h1 : ∀ e : Quiver.Total U,
      graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (g e), r e 1⟩) =
        graphVertex (f e.right))
    (e : Quiver.Total U) (t : I) :
    graphRealizationSignedMap f g r h0 h1 (graphEdgePath e t) =
      graphEdgePath (g e) (r e t) := rfl

def graphCoverTreeEdgeBase {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V)
    (d : Quiver.Total (graphCoverSymmetricTree root)) :
    Quiver.Total (graphCoverVertex root) := by
  rcases d with ⟨a, b, ⟨f, hf⟩⟩
  change graphCoverVertex root at a b
  cases f using Sum.casesOn with
  | inl e => exact ⟨a, b, e⟩
  | inr e => exact ⟨b, a, e⟩

def graphCoverTreeEdgeSign {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V)
    (d : Quiver.Total (graphCoverSymmetricTree root)) : Bool := by
  cases d.hom.1 using Sum.casesOn with
  | inl _ => exact true
  | inr _ => exact false

def graphCoverTreeEdgeChoiceProperty {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root))
    (d : Quiver.Total (graphCoverSymmetricTree root)) : Prop :=
  graphCoverTreeEdgeBase root d = e

theorem graphCoverTreeEdgeChoice_exists {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root)) :
    Nonempty {d : Quiver.Total (graphCoverSymmetricTree root) //
      graphCoverTreeEdgeChoiceProperty root e d} := by
  have hr := graphCoverSymmetric_edge_or_reverse_mem_tree root (Sum.inl e.hom)
  rcases hr with hpos | hneg
  · exact ⟨⟨⟨(show Symmetrify (graphCoverVertex root) from e.left),
        (show Symmetrify (graphCoverVertex root) from e.right),
        ⟨Sum.inl e.hom, hpos⟩⟩, by
      change (⟨e.left, e.right, e.hom⟩ : Quiver.Total (graphCoverVertex root)) = e
      rfl⟩⟩
  · exact ⟨⟨⟨(show Symmetrify (graphCoverVertex root) from e.right),
        (show Symmetrify (graphCoverVertex root) from e.left),
        ⟨Sum.inr e.hom, hneg⟩⟩, by
      change (⟨e.left, e.right, e.hom⟩ : Quiver.Total (graphCoverVertex root)) = e
      rfl⟩⟩

noncomputable def graphCoverTreeEdgeChoice {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root)) :
    Quiver.Total (graphCoverSymmetricTree root) :=
  (Classical.choice (graphCoverTreeEdgeChoice_exists root e)).1

theorem graphCoverTreeEdgeChoice_base {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root)) :
    graphCoverTreeEdgeBase root (graphCoverTreeEdgeChoice root e) = e :=
  (Classical.choice (graphCoverTreeEdgeChoice_exists root e)).2

def graphCoverTreeVertexForget {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V)
    (v : graphCoverSymmetricTree root) : graphCoverVertex root := by
  change graphCoverVertex root at v
  exact v

def graphRealizationIntervalSymm : C(I, I) where
  toFun := σ
  continuous_toFun := by fun_prop

@[simp]
theorem graphRealizationIntervalSymm_apply (t : I) :
    graphRealizationIntervalSymm t = σ t := rfl

@[simp]
theorem graphRealizationIntervalSymm_zero :
    graphRealizationIntervalSymm 0 = 1 := by simp [graphRealizationIntervalSymm]

@[simp]
theorem graphRealizationIntervalSymm_one :
    graphRealizationIntervalSymm 1 = 0 := by simp [graphRealizationIntervalSymm]

@[simp]
theorem graphRealizationIntervalSymm_symm (t : I) :
    graphRealizationIntervalSymm (graphRealizationIntervalSymm t) = t := by
  apply Subtype.ext
  simp [graphRealizationIntervalSymm]

def graphCoverTreeFoldCoordinate {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V)
    (d : Quiver.Total (graphCoverSymmetricTree root)) : C(I, I) := by
  rcases d with ⟨a, b, ⟨f, hf⟩⟩
  change graphCoverVertex root at a b
  cases f using Sum.casesOn with
  | inl _ => exact ContinuousMap.id I
  | inr _ => exact graphRealizationIntervalSymm

theorem graphCoverTreeFoldCoordinate_positive {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) {a b : graphCoverVertex root}
    (e : a ⟶ b) (h : Sum.inl e ∈ graphCoverSymmetricTree root a b) :
    graphCoverTreeFoldCoordinate root
        ⟨a, b, ⟨Sum.inl e, h⟩⟩ = ContinuousMap.id I := by
  rfl

theorem graphCoverTreeFoldCoordinate_negative {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) {a b : graphCoverVertex root}
    (e : a ⟶ b) (h : Sum.inr e ∈ graphCoverSymmetricTree root b a) :
    graphCoverTreeFoldCoordinate root
        ⟨b, a, ⟨Sum.inr e, h⟩⟩ = graphRealizationIntervalSymm := by
  rfl

theorem graphCoverTreeFold_h0 {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (d : Quiver.Total (graphCoverSymmetricTree root)) :
    graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (graphCoverTreeEdgeBase root d),
            graphCoverTreeFoldCoordinate root d 0⟩) =
        graphVertex (graphCoverTreeVertexForget root d.left) := by
  rcases d with ⟨a, b, ⟨f, hf⟩⟩
  change graphCoverVertex root at a b
  cases f using Sum.casesOn with
  | inl e =>
      change graphEdgePath (⟨a, b, e⟩ : Quiver.Total (graphCoverVertex root)) 0 =
        graphVertex (graphCoverTreeVertexForget root a)
      rw [graphEdgePath_zero]
      rfl
  | inr e =>
      dsimp [graphCoverTreeEdgeBase, graphCoverTreeFoldCoordinate,
        graphRealizationIntervalSymm]
      rw [show σ (0 : I) = 1 by simp]
      change graphEdgePath (⟨b, a, e⟩ : Quiver.Total (graphCoverVertex root)) 1 =
        graphVertex (graphCoverTreeVertexForget root a)
      rw [graphEdgePath_one]
      rfl

theorem graphCoverTreeFold_h1 {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (d : Quiver.Total (graphCoverSymmetricTree root)) :
    graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (graphCoverTreeEdgeBase root d),
            graphCoverTreeFoldCoordinate root d 1⟩) =
        graphVertex (graphCoverTreeVertexForget root d.right) := by
  rcases d with ⟨a, b, ⟨f, hf⟩⟩
  change graphCoverVertex root at a b
  cases f using Sum.casesOn with
  | inl e =>
      change graphEdgePath (⟨a, b, e⟩ : Quiver.Total (graphCoverVertex root)) 1 =
        graphVertex (graphCoverTreeVertexForget root b)
      rw [graphEdgePath_one]
      rfl
  | inr e =>
      dsimp [graphCoverTreeEdgeBase, graphCoverTreeFoldCoordinate,
        graphRealizationIntervalSymm]
      rw [show σ (1 : I) = 0 by simp]
      change graphEdgePath (⟨b, a, e⟩ : Quiver.Total (graphCoverVertex root)) 0 =
        graphVertex (graphCoverTreeVertexForget root b)
      rw [graphEdgePath_zero]
      rfl

noncomputable def graphCoverTreeToCover {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) :
    graphRealization (graphCoverSymmetricTree root) →
      graphRealization (graphCoverVertex root) :=
  graphRealizationSignedMap
    (graphCoverTreeVertexForget root)
    (graphCoverTreeEdgeBase root)
    (graphCoverTreeFoldCoordinate root)
    (graphCoverTreeFold_h0 root)
    (graphCoverTreeFold_h1 root)

theorem continuous_graphCoverTreeToCover {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) :
    Continuous (graphCoverTreeToCover root) :=
  continuous_graphRealizationSignedMap _ _ _ _ _

@[simp]
theorem graphCoverTreeToCover_vertex {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (v : graphCoverSymmetricTree root) :
    graphCoverTreeToCover root (graphVertex v) =
      graphVertex (graphCoverTreeVertexForget root v) := rfl

@[simp]
theorem graphCoverTreeToCover_edgePath {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V)
    (e : Quiver.Total (graphCoverSymmetricTree root)) (t : I) :
    graphCoverTreeToCover root (graphEdgePath e t) =
      graphEdgePath (graphCoverTreeEdgeBase root e)
        (graphCoverTreeFoldCoordinate root e t) := rfl

def graphCoverVertexEmbed {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (v : graphCoverVertex root) :
    graphCoverSymmetricTree root := by
  change graphCoverVertex root at v
  exact v

noncomputable def graphCoverSectionCoordinate {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V)
    (e : Quiver.Total (graphCoverVertex root)) : C(I, I) :=
  match graphCoverTreeEdgeSign root (graphCoverTreeEdgeChoice root e) with
  | true => ContinuousMap.id I
  | false => graphRealizationIntervalSymm

theorem graphCoverSectionCoordinate_positive {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root))
    (h : graphCoverTreeEdgeSign root (graphCoverTreeEdgeChoice root e) = true) :
    graphCoverSectionCoordinate root e = ContinuousMap.id I := by
  simp [graphCoverSectionCoordinate, h]

theorem graphCoverSectionCoordinate_negative {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root))
    (h : graphCoverTreeEdgeSign root (graphCoverTreeEdgeChoice root e) = false) :
    graphCoverSectionCoordinate root e = graphRealizationIntervalSymm := by
  simp [graphCoverSectionCoordinate, h]

theorem graphCoverSection_h0 {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root)) :
    graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (graphCoverTreeEdgeChoice root e),
            graphCoverSectionCoordinate root e 0⟩) =
        graphVertex (graphCoverVertexEmbed root e.left) := by
  classical
  let d := graphCoverTreeEdgeChoice root e
  have hbase : graphCoverTreeEdgeBase root d = e :=
    graphCoverTreeEdgeChoice_base root e
  have hd : graphCoverTreeEdgeChoice root e = d := rfl
  dsimp [graphCoverSectionCoordinate]
  rw [hd]
  rcases d with ⟨a, b, ⟨f, hf⟩⟩
  change graphCoverVertex root at a b
  cases f using Sum.casesOn with
  | inl f =>
      change graphEdgePath
          (⟨a, b, ⟨Sum.inl f, hf⟩⟩ :
            Quiver.Total (graphCoverSymmetricTree root)) 0 =
        graphVertex (graphCoverVertexEmbed root e.left)
      rw [graphEdgePath_zero]
      have he : (⟨a, b, f⟩ : Quiver.Total (graphCoverVertex root)) = e := by
        simpa [graphCoverTreeEdgeBase] using hbase
      cases he
      rfl
  | inr f =>
      have hs : graphCoverTreeEdgeSign root
          ⟨(show Symmetrify (graphCoverVertex root) from a),
            (show Symmetrify (graphCoverVertex root) from b),
            ⟨Sum.inr f, hf⟩⟩ = false := rfl
      rw [hs]
      rw [show graphRealizationIntervalSymm 0 = 1 by simp]
      change graphEdgePath
          (⟨(show Symmetrify (graphCoverVertex root) from a),
            (show Symmetrify (graphCoverVertex root) from b),
            ⟨Sum.inr f, hf⟩⟩ :
            Quiver.Total (graphCoverSymmetricTree root)) 1 =
        graphVertex (graphCoverVertexEmbed root e.left)
      rw [graphEdgePath_one]
      have he : (⟨b, a, f⟩ : Quiver.Total (graphCoverVertex root)) = e := by
        simpa [graphCoverTreeEdgeBase] using hbase
      cases he
      rfl

theorem graphCoverSection_h1 {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root)) :
    graphRealizationQuotient
          (Sum.inr ⟨graphDiscreteEdge (graphCoverTreeEdgeChoice root e),
            graphCoverSectionCoordinate root e 1⟩) =
        graphVertex (graphCoverVertexEmbed root e.right) := by
  classical
  let d := graphCoverTreeEdgeChoice root e
  have hbase : graphCoverTreeEdgeBase root d = e :=
    graphCoverTreeEdgeChoice_base root e
  have hd : graphCoverTreeEdgeChoice root e = d := rfl
  dsimp [graphCoverSectionCoordinate]
  rw [hd]
  rcases d with ⟨a, b, ⟨f, hf⟩⟩
  change graphCoverVertex root at a b
  cases f using Sum.casesOn with
  | inl f =>
      change graphEdgePath
          (⟨a, b, ⟨Sum.inl f, hf⟩⟩ :
            Quiver.Total (graphCoverSymmetricTree root)) 1 =
        graphVertex (graphCoverVertexEmbed root e.right)
      rw [graphEdgePath_one]
      have he : (⟨a, b, f⟩ : Quiver.Total (graphCoverVertex root)) = e := by
        simpa [graphCoverTreeEdgeBase] using hbase
      cases he
      rfl
  | inr f =>
      have hs : graphCoverTreeEdgeSign root
          ⟨(show Symmetrify (graphCoverVertex root) from a),
            (show Symmetrify (graphCoverVertex root) from b),
            ⟨Sum.inr f, hf⟩⟩ = false := rfl
      rw [hs]
      rw [show graphRealizationIntervalSymm 1 = 0 by simp]
      change graphEdgePath
          (⟨(show Symmetrify (graphCoverVertex root) from a),
            (show Symmetrify (graphCoverVertex root) from b),
            ⟨Sum.inr f, hf⟩⟩ :
            Quiver.Total (graphCoverSymmetricTree root)) 0 =
        graphVertex (graphCoverVertexEmbed root e.right)
      rw [graphEdgePath_zero]
      have he : (⟨b, a, f⟩ : Quiver.Total (graphCoverVertex root)) = e := by
        simpa [graphCoverTreeEdgeBase] using hbase
      cases he
      rfl

noncomputable def graphCoverToTree {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) :
    graphRealization (graphCoverVertex root) →
      graphRealization (graphCoverSymmetricTree root) :=
  graphRealizationSignedMap
    (graphCoverVertexEmbed root)
    (graphCoverTreeEdgeChoice root)
    (graphCoverSectionCoordinate root)
    (graphCoverSection_h0 root)
    (graphCoverSection_h1 root)

theorem continuous_graphCoverToTree {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) :
    Continuous (graphCoverToTree root) :=
  continuous_graphRealizationSignedMap _ _ _ _ _

@[simp]
theorem graphCoverToTree_vertex {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (v : graphCoverVertex root) :
    graphCoverToTree root (graphVertex v) =
      graphVertex (graphCoverVertexEmbed root v) := rfl

@[simp]
theorem graphCoverToTree_edgePath {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root))
    (t : I) :
    graphCoverToTree root (graphEdgePath e t) =
      graphEdgePath (graphCoverTreeEdgeChoice root e)
        (graphCoverSectionCoordinate root e t) := rfl

theorem graphRealization_map_ext {U W : Type u} [Quiver.{u} U] [Quiver.{u} W]
    (F G : graphRealization U → graphRealization W)
    (hv : ∀ v : U, F (graphVertex v) = G (graphVertex v))
    (he : ∀ (e : Quiver.Total U) (t : I),
      F (graphEdgePath e t) = G (graphEdgePath e t)) :
    F = G := by
  funext x
  refine Quotient.inductionOn x ?_
  intro x
  cases x with
  | inl v => exact hv (graphVertexUnderlying v)
  | inr z =>
      rcases z with ⟨e, t⟩
      exact he (graphEdgeUnderlying e) t

theorem graphCoverTreeVertexForget_embed {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (v : graphCoverVertex root) :
    graphCoverTreeVertexForget root (graphCoverVertexEmbed root v) = v := by
  rfl

theorem graphCoverTreeToCover_comp_graphCoverToTree
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V] (root : V) :
    (graphCoverTreeToCover root) ∘ (graphCoverToTree root) =
      (id : graphRealization (graphCoverVertex root) →
        graphRealization (graphCoverVertex root)) := by
  apply graphRealization_map_ext
  · intro v
    change graphCoverTreeToCover root (graphCoverToTree root (graphVertex v)) =
      graphVertex v
    rw [graphCoverToTree_vertex, graphCoverTreeToCover_vertex,
      graphCoverTreeVertexForget_embed]
  · intro e t
    change graphCoverTreeToCover root (graphCoverToTree root (graphEdgePath e t)) =
      graphEdgePath e t
    rw [graphCoverToTree_edgePath, graphCoverTreeToCover_edgePath]
    let d := graphCoverTreeEdgeChoice root e
    have hbase : graphCoverTreeEdgeBase root d = e :=
      graphCoverTreeEdgeChoice_base root e
    have hd : graphCoverTreeEdgeChoice root e = d := rfl
    dsimp [graphCoverSectionCoordinate]
    rw [hd]
    rcases d with ⟨a, b, ⟨f, hf⟩⟩
    change graphCoverVertex root at a b
    cases f using Sum.casesOn with
    | inl f =>
        change graphEdgePath
            (⟨a, b, f⟩ : Quiver.Total (graphCoverVertex root))
            ((ContinuousMap.id I) ((ContinuousMap.id I) t)) =
          graphEdgePath e t
        rw [ContinuousMap.id_apply, ContinuousMap.id_apply]
        have he : (⟨a, b, f⟩ : Quiver.Total (graphCoverVertex root)) = e := by
          simpa [graphCoverTreeEdgeBase] using hbase
        rw [he]

    | inr f =>
        have hs : graphCoverTreeEdgeSign root
            ⟨(show Symmetrify (graphCoverVertex root) from a),
              (show Symmetrify (graphCoverVertex root) from b),
              ⟨Sum.inr f, hf⟩⟩ = false := rfl
        rw [hs]
        change graphEdgePath
            (⟨b, a, f⟩ : Quiver.Total (graphCoverVertex root))
            (graphRealizationIntervalSymm
              (graphRealizationIntervalSymm t)) =
          graphEdgePath e t
        rw [graphRealizationIntervalSymm_symm]
        have he : (⟨b, a, f⟩ : Quiver.Total (graphCoverVertex root)) = e := by
          simpa [graphCoverTreeEdgeBase] using hbase
        rw [he]

theorem graphCoverTreeEdgeBase_injective
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V] (root : V)
    (d₁ d₂ : Quiver.Total (graphCoverSymmetricTree root))
    (h : graphCoverTreeEdgeBase root d₁ =
      graphCoverTreeEdgeBase root d₂) : d₁ = d₂ := by
  classical
  letI : @RootedConnected (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) := graphCoverSymmetric_rootedConnected root
  letI : @Quiver.Arborescence (graphCoverSymmetricTree root)
      (graphCoverSymmetricTree root).quiver := by
    dsimp [graphCoverSymmetricTree]
    exact @Quiver.geodesicArborescence
      (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root)
      (inferInstance : @RootedConnected (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))
        (graphCoverRootVertex root))
  rcases d₁ with ⟨a, b, ⟨f, hf⟩⟩
  rcases d₂ with ⟨c, d, ⟨g, hg⟩⟩
  change graphCoverVertex root at a b c d
  cases f using Sum.casesOn with
  | inl f =>
      cases g using Sum.casesOn with
      | inl g =>
          have htotal : (⟨a, b, f⟩ : Quiver.Total (graphCoverVertex root)) =
              ⟨c, d, g⟩ := by
            simpa [graphCoverTreeEdgeBase] using h
          cases htotal
          rfl

      | inr g =>
          have htotal : (⟨a, b, f⟩ : Quiver.Total (graphCoverVertex root)) =
              ⟨d, c, g⟩ := by
            simpa [graphCoverTreeEdgeBase] using h
          have hsrc : a = d := congrArg Quiver.Total.left htotal
          have htgt : b = c := congrArg Quiver.Total.right htotal
          have hhom : HEq f g := (Quiver.Total.ext_iff.mp htotal).2.2
          cases hsrc
          cases htgt
          have hhom' : f = g := eq_of_heq hhom
          cases hhom'
          exact False.elim (no_reverse_edges (graphCoverSymmetricTree root)
            f hf hg)
  | inr f =>
      cases g using Sum.casesOn with
      | inl g =>
          have htotal : (⟨b, a, f⟩ : Quiver.Total (graphCoverVertex root)) =
              ⟨c, d, g⟩ := by
            simpa [graphCoverTreeEdgeBase] using h
          have hsrc : b = c := congrArg Quiver.Total.left htotal
          have htgt : a = d := congrArg Quiver.Total.right htotal
          have hhom : HEq f g := (Quiver.Total.ext_iff.mp htotal).2.2
          cases hsrc
          cases htgt
          have hhom' : f = g := eq_of_heq hhom
          cases hhom'
          exact False.elim (no_reverse_edges (graphCoverSymmetricTree root)
            f hg hf)
      | inr g =>
          have htotal : (⟨b, a, f⟩ : Quiver.Total (graphCoverVertex root)) =
              ⟨d, c, g⟩ := by
            simpa [graphCoverTreeEdgeBase] using h
          cases htotal
          rfl

theorem graphCoverToTree_comp_graphCoverTreeToCover
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V] (root : V) :
    (graphCoverToTree root) ∘ (graphCoverTreeToCover root) =
      (id : graphRealization (graphCoverSymmetricTree root) →
        graphRealization (graphCoverSymmetricTree root)) := by
  apply graphRealization_map_ext
  · intro v
    change graphCoverToTree root (graphCoverTreeToCover root (graphVertex v)) =
      graphVertex v
    rw [graphCoverTreeToCover_vertex, graphCoverToTree_vertex]
    rfl
  · intro d t
    change graphCoverToTree root
        (graphCoverTreeToCover root (graphEdgePath d t)) =
      graphEdgePath d t
    rw [graphCoverTreeToCover_edgePath, graphCoverToTree_edgePath]
    have hchoice : graphCoverTreeEdgeChoice root
          (graphCoverTreeEdgeBase root d) = d := by
      apply graphCoverTreeEdgeBase_injective root
      exact graphCoverTreeEdgeChoice_base root
        (graphCoverTreeEdgeBase root d)
    dsimp [graphCoverSectionCoordinate]
    rw [hchoice]
    rcases d with ⟨a, b, ⟨f, hf⟩⟩
    change graphCoverVertex root at a b
    cases f using Sum.casesOn with
    | inl f =>
        dsimp [graphCoverSectionCoordinate, graphCoverTreeFoldCoordinate]
        change graphEdgePath
            (⟨(show Symmetrify (graphCoverVertex root) from a),
              (show Symmetrify (graphCoverVertex root) from b),
              ⟨Sum.inl f, hf⟩⟩ :
              Quiver.Total (graphCoverSymmetricTree root))
            ((ContinuousMap.id I) ((ContinuousMap.id I) t)) =
          graphEdgePath
            (⟨a, b, ⟨Sum.inl f, hf⟩⟩ :
              Quiver.Total (graphCoverSymmetricTree root)) t
        rw [ContinuousMap.id_apply, ContinuousMap.id_apply]
    | inr f =>
        dsimp [graphCoverSectionCoordinate, graphCoverTreeFoldCoordinate]
        have hs : graphCoverTreeEdgeSign root
            ⟨(show Symmetrify (graphCoverVertex root) from a),
              (show Symmetrify (graphCoverVertex root) from b),
              ⟨Sum.inr f, hf⟩⟩ = false := rfl
        rw [hs]
        change graphEdgePath
            (⟨(show Symmetrify (graphCoverVertex root) from a),
              (show Symmetrify (graphCoverVertex root) from b),
              ⟨Sum.inr f, hf⟩⟩ :
              Quiver.Total (graphCoverSymmetricTree root))
            (graphRealizationIntervalSymm
              (graphRealizationIntervalSymm t)) =
          graphEdgePath
            (⟨(show Symmetrify (graphCoverVertex root) from a),
              (show Symmetrify (graphCoverVertex root) from b),
              ⟨Sum.inr f, hf⟩⟩ :
              Quiver.Total (graphCoverSymmetricTree root)) t
        rw [graphRealizationIntervalSymm_symm]

noncomputable def graphCoverRealizationHomotopyEquiv
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V] (root : V) :
    graphRealization (graphCoverVertex root) ≃ₕ
      graphRealization (graphCoverSymmetricTree root) := by
  letI : @RootedConnected (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) := graphCoverSymmetric_rootedConnected root
  letI : @Quiver.Arborescence (graphCoverSymmetricTree root)
      (graphCoverSymmetricTree root).quiver := by
    dsimp [graphCoverSymmetricTree]
    exact @Quiver.geodesicArborescence
      (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root)
      (inferInstance : @RootedConnected (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))
        (graphCoverRootVertex root))
  let f : C(graphRealization (graphCoverVertex root),
      graphRealization (graphCoverSymmetricTree root)) :=
    ⟨graphCoverToTree root, continuous_graphCoverToTree root⟩
  let g : C(graphRealization (graphCoverSymmetricTree root),
      graphRealization (graphCoverVertex root)) :=
    ⟨graphCoverTreeToCover root, continuous_graphCoverTreeToCover root⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
  · have hcomp : g.comp f = ContinuousMap.id _ := by
      ext x
      exact congrFun (graphCoverTreeToCover_comp_graphCoverToTree root) x
    rw [hcomp]
  · have hcomp : f.comp g = ContinuousMap.id _ := by
      ext x
      exact congrFun (graphCoverToTree_comp_graphCoverTreeToCover root) x
    rw [hcomp]

noncomputable instance graphCoverRealization_contractible
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V] (root : V) :
    ContractibleSpace (graphRealization (graphCoverVertex root)) := by
  letI : @RootedConnected (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) := graphCoverSymmetric_rootedConnected root
  letI : @Quiver.Arborescence (graphCoverSymmetricTree root)
      (graphCoverSymmetricTree root).quiver := by
    dsimp [graphCoverSymmetricTree]
    exact @Quiver.geodesicArborescence
      (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root)
      (inferInstance : @RootedConnected (Symmetrify (graphCoverVertex root))
        (Quiver.symmetrifyQuiver (graphCoverVertex root))
        (graphCoverRootVertex root))
  exact (graphCoverRealizationHomotopyEquiv root).contractibleSpace

abbrev graphBaseSymPathValue {V : Type u} [Quiver.{u} V]
    {a b : V}
    (p : @Quiver.Path (Symmetrify V) (Quiver.symmetrifyQuiver V) a b) :
    (Quiver.FreeGroupoid.of V).obj a ⟶ (Quiver.FreeGroupoid.of V).obj b :=
  @baseSymPathValue V _ (show Symmetrify V from a)
    (show Symmetrify V from b) p

theorem graphFreeGroupoidToTopological_map_path {V : Type u} [Quiver.{u} V]
    {a b : V}
    (p : @Quiver.Path (Symmetrify V) (Quiver.symmetrifyQuiver V) a b) :
    (graphFreeGroupoidToTopological (V := V)).map (graphBaseSymPathValue p) =
      FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk
          (@graphRealizationQuiverPath V _ a b p)) := by
  induction p with
  | nil =>
      rfl
  | cons p e ih =>
      change (CategoryTheory.Paths.lift
        (Quiver.Symmetrify.lift (graphRealizationQuiverMap (V := V)))).map
          (@Quiver.Path.cons (Symmetrify V) (Quiver.symmetrifyQuiver V)
            _ _ _ p e) = _
      rw [CategoryTheory.Paths.lift_cons]
      have ih' :
          (CategoryTheory.Paths.lift
            (Quiver.Symmetrify.lift (graphRealizationQuiverMap (V := V)))).map p =
          FundamentalGroupoid.fromPath
            (Path.Homotopic.Quotient.mk
              (@graphRealizationQuiverPath V _ _ _ p)) := by
        exact ih
      rw [ih']
      cases e using Sum.casesOn with
      | inl e =>
          rfl
      | inr e =>
          rfl
variable {V : Type u} [Quiver.{u} V] [WeaklyConnected V]

theorem graphCoverRealization_fiber_vertex
    (root : V) {z : graphCoverRealization root}
    (hz : graphCoverRealizationProjection root z = graphVertex root) :
    ∃ x : graphCoverVertex root, z = graphVertex x ∧ x.1 = root := by
  revert hz
  refine Quotient.inductionOn z ?_
  intro z hz
  cases z with
  | inl v =>
      let x : graphCoverVertex root := graphVertexUnderlying v
      have hzx : graphRealizationQuotient (Sum.inl v) = graphVertex x := by
        rfl
      have hproj : graphVertex x.1 = graphVertex root := by
        dsimp [graphCoverRealizationProjection] at hz
        change graphRealizationMap (graphCoverProjection root)
            (graphRealizationQuotient (Sum.inl v)) = graphVertex root at hz
        rw [hzx] at hz
        rw [graphRealizationMap_vertex] at hz
        exact hz
      refine ⟨x, hzx, ?_⟩
      exact graphVertex_injective hproj
  | inr z =>
      rcases z with ⟨ze, t⟩
      let e : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying ze
      have hze : ze = graphDiscreteEdge e := by
        simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
          (WithTopology.toTopology_ofTopology ze).symm
      have hzedge : graphRealizationQuotient
          (Sum.inr ⟨ze, t⟩) = graphEdgePath e t := by
        rw [hze]
        rfl
      have hzproj : graphEdgePath
          ⟨(graphCoverProjection root).obj e.left,
            (graphCoverProjection root).obj e.right,
            (graphCoverProjection root).map e.hom⟩ t =
          graphVertex root := by
        rw [← graphRealizationMap_edgePath (graphCoverProjection root) e t]
        rw [← hzedge]
        dsimp [graphCoverRealizationProjection] at hz
        exact hz
      have ht : t = 0 ∨ t = 1 := by
        apply graphRealization_vertex_edge_endpoint (V := V)
        change graphRealizationQuotient (Sum.inl (graphDiscreteVertex root)) =
          graphRealizationQuotient (Sum.inr
            ⟨graphDiscreteEdge
              ⟨(graphCoverProjection root).obj e.left,
                (graphCoverProjection root).obj e.right,
                (graphCoverProjection root).map e.hom⟩, t⟩)
        exact hzproj.symm
      rcases ht with rfl | rfl
      · refine ⟨e.left, ?_, ?_⟩
        · exact hzedge.trans (graphEdgePath_zero e)
        · exact graphVertex_injective (by
            simpa [graphCoverProjection] using hzproj)
      · refine ⟨e.right, ?_, ?_⟩
        · exact hzedge.trans (graphEdgePath_one e)
        · exact graphVertex_injective (by
            simpa [graphCoverProjection] using hzproj)

theorem graphCoverRealizationQuiverPath_map
    (root : V) {a b : graphCoverVertex root}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    (@graphRealizationQuiverPath (graphCoverVertex root)
      (graphCoverQuiver root) a b p).map
        (continuous_graphCoverRealizationProjection root) =
      @graphRealizationQuiverPath V (inferInstance : Quiver V) a.1 b.1
        ((graphCoverProjection root).symmetrify.mapPath p) := by
  induction p with
  | nil =>
      rfl
  | cons p e ih =>
      change ((@graphRealizationQuiverPath (graphCoverVertex root)
          (graphCoverQuiver root) _ _ p).trans
          (graphRealizationSymmetricEdgePath e)).map
          (continuous_graphCoverRealizationProjection root) =
        @graphRealizationQuiverPath V (inferInstance : Quiver V) _ _
          ((graphCoverProjection root).symmetrify.mapPath
            (@Quiver.Path.cons (Symmetrify (graphCoverVertex root))
              (Quiver.symmetrifyQuiver (graphCoverVertex root)) _ _ _ p e))
      rw [Prefunctor.mapPath_cons, Path.map_trans, ih]
      cases e using Sum.casesOn with
      | inl e =>
          rfl
      | inr e =>
          rfl

def graphCoverRootFiberPoint (root : V) :
    (graphCoverRealizationProjection root) ⁻¹' {graphVertex root} :=
  ⟨graphVertex (graphCoverRootVertex root), by
    change graphVertex ((graphCoverProjection root).obj
      (graphCoverRootVertex root)) = graphVertex root
    rfl
  ⟩

theorem graphCoverRealizationQuiverPath_is_lift
    (root : V) {a b : graphCoverVertex root}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    (@graphRealizationQuiverPath (graphCoverVertex root)
      (graphCoverQuiver root) a b p).map
        (continuous_graphCoverRealizationProjection root) =
      @graphRealizationQuiverPath V (inferInstance : Quiver V) _ _
        ((graphCoverProjection root).symmetrify.mapPath p) := by
  exact graphCoverRealizationQuiverPath_map root p

theorem graphRealizationQuiverPath_cast
    {W : Type u} [Quiver.{u} W]
    {a b a' b' : W} (ha : a = a') (hb : b = b')
    (p : @Quiver.Path (Symmetrify W) (Quiver.symmetrifyQuiver W) a b) :
    @graphRealizationQuiverPath W _ a' b' (Quiver.Path.cast ha hb p) =
      (@graphRealizationQuiverPath W _ a b p).cast
        (congrArg graphVertex ha).symm (congrArg graphVertex hb).symm := by
  cases ha
  cases hb
  rfl

theorem graphCombinatorialToTopological_surjective_of_path
    (root : V) (γ : Path (graphVertex root) (graphVertex root)) :
    ∃ p : @Quiver.Path (Symmetrify V) (Quiver.symmetrifyQuiver V)
        (show Symmetrify V from root) root,
      graphCombinatorialToTopological root (.of (graphBaseSymPathValue (V := V) p)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  let P := graphCoverRealizationProjection root
  let cov := graphCoverRealizationProjection_isCovering root
  let e₀ := graphCoverRootFiberPoint root
  have h₀ : γ 0 = P (e₀ : graphCoverRealization root) := by
    exact γ.source.trans e₀.2.symm
  let L := cov.liftPath γ.toContinuousMap (e₀ : graphCoverRealization root) h₀
  let z : graphCoverRealization root := L 1
  have hz : P z = graphVertex root := by
    have hL := congr_fun (cov.liftPath_lifts γ.toContinuousMap
      (e₀ : graphCoverRealization root) h₀) 1
    exact hL.trans γ.target
  obtain ⟨x, hzx, hx⟩ := graphCoverRealization_fiber_vertex root hz
  letI : @RootedConnected (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (graphCoverRootVertex root) := graphCoverSymmetric_rootedConnected root
  obtain ⟨q⟩ := (inferInstance : Nonempty
    (@Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root))
      (show Symmetrify (graphCoverVertex root) from graphCoverRootVertex root) x))
  have hpstart : (graphCoverProjection root).symmetrify.obj
        (graphCoverRootVertex root) = (show Symmetrify V from root) := by
    rfl
  have hpend : (graphCoverProjection root).symmetrify.obj x =
        (show Symmetrify V from root) := by
    change x.1 = root
    exact hx
  let p : @Quiver.Path (Symmetrify V) (Quiver.symmetrifyQuiver V)
      (show Symmetrify V from root) root :=
    Quiver.Path.cast hpstart hpend
      ((graphCoverProjection root).symmetrify.mapPath q)
  let qtop : Path (graphVertex (graphCoverRootVertex root)) (graphVertex x) :=
    @graphRealizationQuiverPath (graphCoverVertex root)
      (graphCoverQuiver root) _ _ q
  let Lpath : Path (graphVertex (graphCoverRootVertex root)) (graphVertex x) := {
    toContinuousMap := L
    source' := by
      exact cov.liftPath_zero γ.toContinuousMap (e₀ : graphCoverRealization root) h₀
    target' := hzx }
  have hpaths : Lpath.Homotopic qtop :=
    SimplyConnectedSpace.paths_homotopic Lpath qtop
  have hclasses : Path.Homotopic.Quotient.mk Lpath =
      Path.Homotopic.Quotient.mk qtop := Quotient.sound hpaths
  have hstart : graphVertex root = P (graphVertex (graphCoverRootVertex root)) :=
    e₀.2.symm
  have hxP : P (graphVertex x) = graphVertex root := by
    calc
      P (graphVertex x) = P z := congrArg P hzx.symm
      _ = graphVertex root := hz
  have htarget : graphVertex root = P (graphVertex x) := hxP.symm
  let qbase : Path (graphVertex root) (graphVertex root) :=
    (qtop.map cov.continuous).cast hstart htarget
  let Lbase : Path (graphVertex root) (graphVertex root) :=
    (Lpath.map cov.continuous).cast hstart htarget
  have hmap : Path.Homotopic.Quotient.mk γ =
      Path.Homotopic.Quotient.mk qbase := by
    have hmap' := congrArg (fun r => r.map ⟨P, cov.continuous⟩) hclasses
    rw [← Path.Homotopic.Quotient.mk_map] at hmap'
    have hcast := congrArg
      (fun r : Path.Homotopic.Quotient
          (P (graphVertex (graphCoverRootVertex root))) (P (graphVertex x)) =>
        r.cast hstart htarget) hmap'
    rw [← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast] at hcast
    have hLmap : Lbase = γ := by
      ext t
      exact congr_fun (cov.liftPath_lifts γ.toContinuousMap
        (e₀ : graphCoverRealization root) h₀) t
    rw [← hLmap]
    exact hcast
  refine ⟨p, ?_⟩
  apply CategoryTheory.End.ext
  change (graphFreeGroupoidToTopological (V := V)).map
      (graphBaseSymPathValue (V := V) p) = _
  rw [graphFreeGroupoidToTopological_map_path]
  change Path.Homotopic.Quotient.mk (@graphRealizationQuiverPath V _ root root p) =
    Path.Homotopic.Quotient.mk γ
  have hqmap₀ := graphCoverRealizationQuiverPath_map root q
  have hqcast := graphRealizationQuiverPath_cast (W := V) hpstart hpend
    ((graphCoverProjection root).symmetrify.mapPath q)
  have hqmap : qbase =
      @graphRealizationQuiverPath V (inferInstance : Quiver V) root root p := by
    ext t
    calc
      qbase t = (qtop.map cov.continuous) t := rfl
      _ = (@graphRealizationQuiverPath V (inferInstance : Quiver V)
          ((graphCoverProjection root).symmetrify.obj
            (graphCoverRootVertex root))
          ((graphCoverProjection root).symmetrify.obj x)
          ((graphCoverProjection root).symmetrify.mapPath q)) t := by
        exact congrArg (fun r => r t) hqmap₀
      _ = (@graphRealizationQuiverPath V (inferInstance : Quiver V) root root p) t :=
        (congrArg (fun r => r t) hqcast).symm
  rw [← hqmap, ← hmap]

theorem graphCombinatorialToTopological_surjective
    (root : V) :
    Function.Surjective (graphCombinatorialToTopological root) := by
  rintro ⟨g⟩
  refine Quotient.inductionOn g ?_
  intro γ
  obtain ⟨p, hp⟩ := graphCombinatorialToTopological_surjective_of_path root γ
  refine ⟨.of (graphBaseSymPathValue (V := V) p), ?_⟩
  simpa [graphCombinatorialToTopological, graphFreeGroupoidToTopological] using hp

theorem baseSymPathValue_cast_heq
    {V : Type u} [Quiver.{u} V]
    {a b a' b' : Symmetrify V} (ha : a = a') (hb : b = b')
    (p : @Quiver.Path (Symmetrify V) (Quiver.symmetrifyQuiver V) a b) :
    HEq (baseSymPathValue (Quiver.Path.cast ha hb p))
      (baseSymPathValue p) := by
  cases ha
  cases hb
  rfl

theorem graphCombinatorialToTopological_injective
    (root : V) :
    Function.Injective (graphCombinatorialToTopological root) := by
  rintro ⟨g⟩ ⟨h⟩ heq
  apply CategoryTheory.End.ext
  replace heq := congrArg CategoryTheory.End.asHom heq
  revert h
  refine Quot.inductionOn g ?_
  intro p h heq
  revert heq
  refine Quot.inductionOn h ?_
  intro q heq
  have htop : Path.Homotopic.Quotient.mk
      (@graphRealizationQuiverPath V _ _ _ p) =
      Path.Homotopic.Quotient.mk
        (@graphRealizationQuiverPath V _ _ _ q) := by
    change (graphFreeGroupoidToTopological (V := V)).map
        (Quot.mk _ p) =
      (graphFreeGroupoidToTopological (V := V)).map (Quot.mk _ q) at heq
    rw [graphFreeGroupoidToTopological_map_path,
      graphFreeGroupoidToTopological_map_path] at heq
    exact heq
  have hpstart : (graphCoverProjection root).symmetrify.obj
        (graphCoverRootVertex root) = (show Symmetrify V from root) := by
    rfl
  let p' := Quiver.Path.cast hpstart.symm (rfl : root = root) p
  let q' := Quiver.Path.cast hpstart.symm (rfl : root = root) q
  obtain ⟨⟨xp, rp⟩, hpstar⟩ :=
    ((graphCoverProjection_isCovering root).symmetrify.pathStar_bijective
      (graphCoverRootVertex root)).2 ⟨root, p'⟩
  obtain ⟨⟨xq, rq⟩, hqstar⟩ :=
    ((graphCoverProjection_isCovering root).symmetrify.pathStar_bijective
      (graphCoverRootVertex root)).2 ⟨root, q'⟩
  have hp_parts := Sigma.mk.inj_iff.mp hpstar
  have hq_parts := Sigma.mk.inj_iff.mp hqstar
  obtain ⟨hxp, hrp⟩ := hp_parts
  obtain ⟨hxq, hrq⟩ := hq_parts
  change xp.1 = root at hxp
  change xq.1 = root at hxq
  let P := graphCoverRealizationProjection root
  let cov := graphCoverRealizationProjection_isCovering root
  let e₀ := graphCoverRootFiberPoint root
  have hxp' : (show Symmetrify V from root) =
        (graphCoverProjection root).symmetrify.obj xp := by
    change root = xp.1
    exact hxp.symm
  have hxq' : (show Symmetrify V from root) =
        (graphCoverProjection root).symmetrify.obj xq := by
    change root = xq.1
    exact hxq.symm
  have hrp_cast : (graphCoverProjection root).symmetrify.mapPath rp =
        (p'.cast rfl hxp') := by
    exact (Quiver.Path.eq_cast_iff_heq rfl hxp' p'
      ((graphCoverProjection root).symmetrify.mapPath rp)).2 hrp
  have hrq_cast : (graphCoverProjection root).symmetrify.mapPath rq =
        (q'.cast rfl hxq') := by
    exact (Quiver.Path.eq_cast_iff_heq rfl hxq' q'
      ((graphCoverProjection root).symmetrify.mapPath rq)).2 hrq
  let ptop : Path (graphVertex root) (graphVertex root) :=
    @graphRealizationQuiverPath V _ _ _ p
  let qtop : Path (graphVertex root) (graphVertex root) :=
    @graphRealizationQuiverPath V _ _ _ q
  let plift : Path (graphVertex (graphCoverRootVertex root))
      (graphVertex xp) :=
    @graphRealizationQuiverPath (graphCoverVertex root)
      (graphCoverQuiver root) _ _ rp
  let qlift : Path (graphVertex (graphCoverRootVertex root))
      (graphVertex xq) :=
    @graphRealizationQuiverPath (graphCoverVertex root)
      (graphCoverQuiver root) _ _ rq
  let pbase : Path
      (graphVertex (V := V) ((graphCoverProjection root).symmetrify.obj
        (show Symmetrify (graphCoverVertex root) from graphCoverRootVertex root)))
      (graphVertex (V := V) ((graphCoverProjection root).symmetrify.obj xp)) :=
    @graphRealizationQuiverPath V _ _ _
      ((graphCoverProjection root).symmetrify.mapPath rp)
  let qbase : Path
      (graphVertex (V := V) ((graphCoverProjection root).symmetrify.obj
        (show Symmetrify (graphCoverVertex root) from graphCoverRootVertex root)))
      (graphVertex (V := V) ((graphCoverProjection root).symmetrify.obj xq)) :=
    @graphRealizationQuiverPath V _ _ _
      ((graphCoverProjection root).symmetrify.mapPath rq)
  have hpmap : plift.map cov.continuous = pbase := by
    exact graphCoverRealizationQuiverPath_map root rp
  have hqmap : qlift.map cov.continuous = qbase := by
    exact graphCoverRealizationQuiverPath_map root rq
  have hep : P (graphVertex xp) = graphVertex root := by
    change graphVertex xp.1 = graphVertex root
    exact congrArg graphVertex hxp
  have heq : P (graphVertex xq) = graphVertex root := by
    change graphVertex xq.1 = graphVertex root
    exact congrArg graphVertex hxq
  have hpbase_cast : pbase = ptop.cast e₀.2 hep := by
    dsimp [pbase, ptop]
    rw [hrp_cast]
    have h1 := graphRealizationQuiverPath_cast (W := V)
      (rfl : (graphCoverProjection root).symmetrify.obj
        (show Symmetrify (graphCoverVertex root) from graphCoverRootVertex root) =
        (graphCoverProjection root).symmetrify.obj
          (show Symmetrify (graphCoverVertex root) from graphCoverRootVertex root))
      hxp' p'
    have h2 := graphRealizationQuiverPath_cast (W := V)
      hpstart.symm (rfl : root = root) p
    rw [h1, h2]
    ext t
    rfl
  have hqbase_cast : qbase = qtop.cast e₀.2 heq := by
    dsimp [qbase, qtop]
    rw [hrq_cast]
    have h1 := graphRealizationQuiverPath_cast (W := V)
      (rfl : (graphCoverProjection root).symmetrify.obj
        (show Symmetrify (graphCoverVertex root) from graphCoverRootVertex root) =
        (graphCoverProjection root).symmetrify.obj
          (show Symmetrify (graphCoverVertex root) from graphCoverRootVertex root))
      hxq' q'
    have h2 := graphRealizationQuiverPath_cast (W := V)
      hpstart.symm (rfl : root = root) q
    rw [h1, h2]
    ext t
    rfl
  let ep : P ⁻¹' {graphVertex root} :=
    ⟨graphVertex (V := graphCoverVertex root) (xp : graphCoverVertex root), hep⟩
  let eqp : P ⁻¹' {graphVertex root} :=
    ⟨graphVertex (V := graphCoverVertex root) (xq : graphCoverVertex root), heq⟩
  have hpclass :
      (Path.Homotopic.Quotient.mk plift).map
          ⟨P, cov.continuous⟩ =
        (Path.Homotopic.Quotient.mk ptop).cast e₀.2 hep := by
    rw [← Path.Homotopic.Quotient.mk_map, hpmap, hpbase_cast]
    rfl
  have hqclass :
      (Path.Homotopic.Quotient.mk qlift).map
          ⟨P, cov.continuous⟩ =
        (Path.Homotopic.Quotient.mk qtop).cast e₀.2 heq := by
    rw [← Path.Homotopic.Quotient.mk_map, hqmap, hqbase_cast]
    rfl
  have hpmono : cov.monodromy (Path.Homotopic.Quotient.mk ptop) e₀ = ep := by
    exact cov.monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk plift) hpclass
  have hqmono : cov.monodromy (Path.Homotopic.Quotient.mk qtop) e₀ = eqp := by
    exact cov.monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk qlift) hqclass
  have hepf : ep = eqp := by
    calc
      ep = cov.monodromy (Path.Homotopic.Quotient.mk ptop) e₀ := hpmono.symm
      _ = cov.monodromy (Path.Homotopic.Quotient.mk qtop) e₀ := by
        congr 1
      _ = eqp := hqmono
  have hvertex :
      graphVertex (V := graphCoverVertex root) (xp : graphCoverVertex root) =
        graphVertex (V := graphCoverVertex root) (xq : graphCoverVertex root) := by
    exact congrArg (fun z : P ⁻¹' {graphVertex root} =>
      (z : graphCoverRealization root)) hepf
  have hxpq : (xp : graphCoverVertex root) = (xq : graphCoverVertex root) := by
    apply graphVertex_injective (V := graphCoverVertex root)
    exact hvertex
  cases hxpq
  have hval : coverSymPathValue rp = coverSymPathValue rq := by
    exact (coverSymPathValue_endpoint (xp : graphCoverVertex root) rp).symm.trans
      (coverSymPathValue_endpoint (xp : graphCoverVertex root) rq)
  have hbase :
      baseSymPathValue ((graphCoverProjection root).symmetrify.mapPath rp) =
        baseSymPathValue ((graphCoverProjection root).symmetrify.mapPath rq) := by
    rw [← coverSymPathValue_eq_baseSymPathValue rp,
      ← coverSymPathValue_eq_baseSymPathValue rq]
    exact hval
  have hbase' := hbase
  rw [hrp_cast, hrq_cast] at hbase'
  have hpcast :
      Quiver.Path.cast rfl hxp' p' =
        Quiver.Path.cast hpstart.symm hxp' p := by
    dsimp [p']
  have hqcast :
      Quiver.Path.cast rfl hxq' q' =
        Quiver.Path.cast hpstart.symm hxq' q := by
    dsimp [q']
  have hpvaleq :
      baseSymPathValue (Quiver.Path.cast rfl hxp' p') =
        baseSymPathValue (Quiver.Path.cast hpstart.symm hxp' p) := by
    rw [hpcast]
  have hqvaleq :
      baseSymPathValue (Quiver.Path.cast rfl hxq' q') =
        baseSymPathValue (Quiver.Path.cast hpstart.symm hxq' q) := by
    rw [hqcast]
  have hpval : HEq
      (baseSymPathValue (Quiver.Path.cast rfl hxp' p'))
      (baseSymPathValue p) :=
    (heq_of_eq hpvaleq).trans
      (baseSymPathValue_cast_heq hpstart.symm hxp' p)
  have hqval : HEq
      (baseSymPathValue (Quiver.Path.cast rfl hxq' q'))
      (baseSymPathValue q) :=
    (heq_of_eq hqvaleq).trans
      (baseSymPathValue_cast_heq hpstart.symm hxq' q)
  have hmid : HEq (baseSymPathValue p)
      (baseSymPathValue (Quiver.Path.cast rfl hxq' q')) :=
    hpval.symm.trans (heq_of_eq hbase')
  exact eq_of_heq (hmid.trans hqval)

noncomputable def graphCombinatorialToTopologicalEquiv
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V] (root : V) :
    graphFundamentalGroup root ≃*
      FundamentalGroup (graphRealization V) (graphVertex root) :=
  MulEquiv.ofBijective (graphCombinatorialToTopological root)
    ⟨graphCombinatorialToTopological_injective root,
      graphCombinatorialToTopological_surjective root⟩

end FiniteGraphFreeGroup

end
end


section
/- Source component: external-src/PresentationComplex/BouquetConstruction.lean -/




/-!
# The arbitrary bouquet and its canonical free-group generators

The vertex is universe-correct even when the generator type is not small.
The topology is exactly the weak endpoint quotient in `graphRealization`.
-/

open CategoryTheory Quiver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
universe u
namespace PresentationComplex

/-- The single vertex, in the same universe as the edge labels. -/
def Vertex (S : Type u) : Type u := PUnit

instance (S : Type u) : Inhabited (Vertex S) := ⟨PUnit.unit⟩
instance (S : Type u) : Subsingleton (Vertex S) := inferInstanceAs (Subsingleton PUnit)

instance (S : Type u) : Quiver.{u} (Vertex S) where
  Hom _ _ := S

instance (S : Type u) : FiniteGraphFreeGroup.WeaklyConnected (Vertex S) where
  path a b := by
    have h : a = b := Subsingleton.elim _ _
    subst b
    exact ⟨Quiver.Path.nil⟩

/-- The total edge indices of the one-vertex graph are exactly its labels. -/
def edgeIndexEquiv (S : Type u) : Quiver.Total (Vertex S) ≃ S where
  toFun e := e.hom
  invFun s := ⟨default, default, s⟩
  left_inv := by
    rintro ⟨a, b, s⟩
    cases a
    cases b
    rfl
  right_inv _ := rfl

/-- The actual endpoint quotient of one vertex and one interval for each label. -/
abbrev Bouquet (S : Type u) := FiniteGraphFreeGroup.graphRealization (Vertex S)

/-- The image of the unique vertex in the endpoint quotient. -/
def base (S : Type u) : Bouquet S := FiniteGraphFreeGroup.graphVertex (default : Vertex S)

/-- The actual forward traversal of the interval indexed by `s`. -/
def edgeLoop {S : Type u} (s : S) : Path (base S) (base S) :=
  FiniteGraphFreeGroup.graphRealizationForwardPath
    (show (default : Vertex S) ⟶ (default : Vertex S) from s)

instance (S : Type u) : PathConnectedSpace (Bouquet S) :=
  FiniteGraphFreeGroup.graphRealization_pathConnected (default : Vertex S)

end PresentationComplex

end
end


section
/- Source component: external-src/PresentationComplex/Bouquet.lean -/




/-!
# The arbitrary bouquet and its canonical free-group generators

The vertex is universe-correct even when the generator type is not small.
The topology is exactly the weak endpoint quotient in `graphRealization`.
-/

open CategoryTheory Quiver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
universe u
namespace PresentationComplex

abbrev bouquetVertexGroup (S : Type u) :=
  FiniteGraphFreeGroup.graphFundamentalGroup (default : Vertex S)

/-- The actual edge in the free groupoid, regarded as an endomorphism. -/
def edgeEnd {S : Type u} (s : S) : bouquetVertexGroup S :=
  .of ((Quiver.FreeGroupoid.of (Vertex S)).map
    (show (default : Vertex S) ⟶ (default : Vertex S) from s))

/-- The label map into the one-object groupoid of the free group. -/
def labelPrefunctor (S : Type u) : Vertex S ⥤q CategoryTheory.SingleObj (FreeGroup S) where
  obj _ := CategoryTheory.SingleObj.star _
  map s := FreeGroup.of s

/-- Its unique extension to the free groupoid. -/
def labelFunctor (S : Type u) : Quiver.FreeGroupoid (Vertex S) ⥤ CategoryTheory.SingleObj (FreeGroup S) :=
  Quiver.FreeGroupoid.lift (labelPrefunctor S)

/-- Read a free-group word from a combinatorial loop. -/
def vertexGroupToFree (S : Type u) : bouquetVertexGroup S →* FreeGroup S :=
  (CategoryTheory.SingleObj.toEnd (FreeGroup S)).symm.toMonoidHom.comp
    ((labelFunctor S).mapEnd ((Quiver.FreeGroupoid.of (Vertex S)).obj default))

/-- Realize a free-group word as a combinatorial loop. -/
def freeToVertexGroup (S : Type u) : FreeGroup S →* bouquetVertexGroup S :=
  FreeGroup.lift edgeEnd

@[simp]
theorem vertexGroupToFree_edgeEnd {S : Type u} (s : S) :
    vertexGroupToFree S (edgeEnd s) = FreeGroup.of s := by
  have h := Prefunctor.congr_hom
    (Quiver.FreeGroupoid.lift_spec (labelPrefunctor S))
    (show (default : Vertex S) ⟶ (default : Vertex S) from s)
  exact h

@[simp]
theorem freeToVertexGroup_of {S : Type u} (s : S) :
    freeToVertexGroup S (FreeGroup.of s) = edgeEnd s :=
  FreeGroup.lift_apply_of

/-- The two universal-property maps are mutually inverse on the free group. -/
theorem vertexGroupToFree_freeToVertexGroup (S : Type u) (w : FreeGroup S) :
    vertexGroupToFree S (freeToVertexGroup S w) = w := by
  have h : (vertexGroupToFree S).comp (freeToVertexGroup S) =
      MonoidHom.id (FreeGroup S) := by
    apply FreeGroup.lift.symm.injective
    funext s
    change vertexGroupToFree S (freeToVertexGroup S (FreeGroup.of s)) = FreeGroup.of s
    simp
  exact DFunLike.congr_fun h w

/-- The same inverse equation on the free groupoid follows from its universal property. -/
theorem freeToVertexGroup_vertexGroupToFree (S : Type u) (g : bouquetVertexGroup S) :
    freeToVertexGroup S (vertexGroupToFree S g) = g := by
  let E : Quiver.FreeGroupoid (Vertex S) ⥤ Quiver.FreeGroupoid (Vertex S) :=
    labelFunctor S ⋙ CategoryTheory.SingleObj.functor
      (C := Quiver.FreeGroupoid (Vertex S))
      (X := (Quiver.FreeGroupoid.of (Vertex S)).obj (default : Vertex S))
      (freeToVertexGroup S)
  have hrest : Quiver.FreeGroupoid.of (Vertex S) ⋙q E.toPrefunctor =
      Quiver.FreeGroupoid.of (Vertex S) := by
    apply Prefunctor.ext
      (fun x => by cases x; rfl)
    intro x y s
    cases x
    cases y
    change (freeToVertexGroup S ((labelFunctor S).map
      ((Quiver.FreeGroupoid.of (Vertex S)).map s))).asHom = (edgeEnd s).asHom
    rw [show (labelFunctor S).map ((Quiver.FreeGroupoid.of (Vertex S)).map s) =
      FreeGroup.of s from vertexGroupToFree_edgeEnd s]
    exact congrArg CategoryTheory.End.asHom (freeToVertexGroup_of s)
  have hE : E = 𝟭 (Quiver.FreeGroupoid (Vertex S)) :=
    (Quiver.FreeGroupoid.lift_unique (Quiver.FreeGroupoid.of (Vertex S)) E hrest).trans
      (Quiver.FreeGroupoid.lift_unique (Quiver.FreeGroupoid.of (Vertex S))
        (𝟭 _) rfl).symm
  have h := Prefunctor.congr_hom (congrArg Functor.toPrefunctor hE) g.asHom
  apply CategoryTheory.End.ext
  exact h

/-- The universe-correct one-vertex free groupoid is the free group on its edge labels. -/
def vertexGroupEquiv (S : Type u) : bouquetVertexGroup S ≃* FreeGroup S where
  toFun := vertexGroupToFree S
  invFun := freeToVertexGroup S
  left_inv := freeToVertexGroup_vertexGroupToFree S
  right_inv := vertexGroupToFree_freeToVertexGroup S
  map_mul' := (vertexGroupToFree S).map_mul

/-- The canonical topological realization of free-group words. -/
def freeGroupEquiv (S : Type u) : FreeGroup S ≃* FundamentalGroup (Bouquet S) (base S) :=
  (vertexGroupEquiv S).symm.trans
    (FiniteGraphFreeGroup.graphCombinatorialToTopologicalEquiv (default : Vertex S))

/-- The canonical labeling of topological loops. -/
def bouquetEquiv (S : Type u) : FundamentalGroup (Bouquet S) (base S) ≃* FreeGroup S :=
  (freeGroupEquiv S).symm

@[simp]
theorem freeGroupEquiv_of {S : Type u} (s : S) :
    freeGroupEquiv S (FreeGroup.of s) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (edgeLoop s)) := by
  change FiniteGraphFreeGroup.graphCombinatorialToTopological (default : Vertex S)
    (freeToVertexGroup S (FreeGroup.of s)) = _
  rw [freeToVertexGroup_of]
  apply CategoryTheory.End.ext
  have h := Prefunctor.congr_hom
    (FiniteGraphFreeGroup.graphFreeGroupoidToTopological_restrict (V := Vertex S))
    (show (default : Vertex S) ⟶ (default : Vertex S) from s)
  exact h

@[simp]
theorem bouquetEquiv_edgeLoop {S : Type u} (s : S) :
    bouquetEquiv S (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (edgeLoop s))) = FreeGroup.of s := by
  rw [← freeGroupEquiv_of]
  exact (freeGroupEquiv S).symm_apply_apply _

end PresentationComplex

end
end


section
/- Source component: ExactWedge.lean -/


open unitInterval
noncomputable section

namespace ExactWedge

def A (k : ℕ) := Unit ⊕ (Fin k × AddCircle (1 : ℝ))
instance (k : ℕ) : TopologicalSpace (A k) := inferInstanceAs (TopologicalSpace (Unit ⊕ (Fin k × AddCircle (1 : ℝ))))

def isBase {k : ℕ} : A k → Prop
  | .inl _ => True
  | .inr v => v.2 = 0

def R {k : ℕ} (a b : A k) : Prop := a = b ∨ (isBase a ∧ isBase b)
abbrev W (k : ℕ) := Quot (@R k)
def w0 (k : ℕ) : W k := Quot.mk _ (.inl ())

def incl {k : ℕ} (i : Fin k) (x : AddCircle (1 : ℝ)) : W k :=
  Quot.mk _ (.inr (i, x))

theorem continuous_incl {k : ℕ} (i : Fin k) : Continuous (incl i) :=
  continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))

@[simp] theorem incl_zero {k : ℕ} (i : Fin k) : incl i 0 = w0 k :=
  Quot.sound (Or.inr ⟨rfl, trivial⟩)

def sigma {k : ℕ} (i : Fin k) : Path (w0 k) (w0 k) where
  toFun t := incl i (t.val : AddCircle (1 : ℝ))
  continuous_toFun := (continuous_incl i).comp ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)
  source' := by simp
  target' := by
    change incl i ((1 : ℝ) : AddCircle (1 : ℝ)) = w0 k
    rw [AddCircle.coe_period]
    exact incl_zero i

@[simp] theorem sigma_apply {k : ℕ} (i : Fin k) (t : I) :
    sigma i t = Quot.mk (@R k) (.inr (i, (t.val : AddCircle (1 : ℝ)))) := rfl

def standardLoop : Path (0 : AddCircle (1 : ℝ)) 0 := AddCircle.zsmulLoop 1 0 1

@[simp] theorem standardLoop_apply (t : I) :
    standardLoop t = (t.val : AddCircle (1 : ℝ)) := by
  change (AddCircle.zsmulLoop (1 : ℝ) 0 1) t = _
  rw [AddCircle.zsmulLoop_apply]
  simp

theorem standardLoop_winding :
    AddCircle.windingNumber (FundamentalGroup.fromPath (.mk standardLoop)) = 1 := by
  exact AddCircle.windingNumber_zsmulLoop (p := 1) 0 1

theorem sigma_eq_map_standardLoop {k : ℕ} (i : Fin k) :
    sigma i = (standardLoop.map (continuous_incl i)).cast
      (incl_zero i).symm (incl_zero i).symm := by
  ext t
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, standardLoop_apply]
  rfl

def generator {k : ℕ} (i : Fin k) : FundamentalGroup (W k) (w0 k) :=
  FundamentalGroup.fromPath (.mk (sigma i))

noncomputable def loopMap (k : ℕ) : FreeGroup (Fin k) →* FundamentalGroup (W k) (w0 k) :=
  FreeGroup.lift generator

@[simp] theorem loopMap_of {k : ℕ} (i : Fin k) :
    loopMap k (FreeGroup.of i) = FundamentalGroup.fromPath (.mk (sigma i)) :=
  FreeGroup.lift_apply_of

instance : Subsingleton (W 0) := by
  constructor
  intro x y
  induction x using Quot.inductionOn with | h a =>
    induction y using Quot.inductionOn with | h b =>
      cases a with
      | inl u =>
        cases b with
        | inl v => rfl
        | inr v => exact Fin.elim0 v.1
      | inr v => exact Fin.elim0 v.1

def zeroHomeo : W 0 ≃ₜ Unit where
  toFun _ := ()
  invFun _ := w0 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

end ExactWedge

namespace ExactWedge
open FiniteGraphFreeGroup PresentationComplex

abbrev B (k : ℕ) := PresentationComplex.Bouquet (Fin k)

def toWPre (k : ℕ) : graphRealizationPre (Vertex (Fin k)) → W k :=
  Sum.elim (fun _ => w0 k)
    (fun z => incl (graphEdgeUnderlying z.1).hom (z.2.val : AddCircle (1 : ℝ)))

theorem continuous_toWPre (k : ℕ) : Continuous (toWPre k) := by
  unfold toWPre
  apply Continuous.sumElim
  · exact continuous_const
  · apply continuous_sigma
    intro e
    exact (continuous_incl (graphEdgeUnderlying e).hom).comp
      ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)

theorem toWPre_respects {k : ℕ} {a b : graphRealizationPre (Vertex (Fin k))}
    (h : Relation.EqvGen graphRealizationGenerator a b) : toWPre k a = toWPre k b := by
  induction h with
  | rel a b h =>
    cases h with
    | source e => exact incl_zero e.hom
    | target e =>
      change incl e.hom ((1 : ℝ) : AddCircle (1 : ℝ)) = w0 k
      rw [AddCircle.coe_period]
      exact incl_zero e.hom
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def toW (k : ℕ) : B k → W k := Quotient.lift (toWPre k) (fun _ _ h => toWPre_respects h)

theorem continuous_toW (k : ℕ) : Continuous (toW k) :=
  continuous_quot_lift _ (continuous_toWPre k)

@[simp] theorem toW_base (k : ℕ) : toW k (base (Fin k)) = w0 k := rfl

@[simp] theorem toW_edgeLoop {k : ℕ} (i : Fin k) (t : I) :
    toW k (edgeLoop i t) = sigma i t := rfl

-- Descend each actual interval cell through the circle's endpoint quotient.
def circleToB {k : ℕ} (i : Fin k) : AddCircle (1 : ℝ) → B k :=
  (Quot.lift (fun t : Set.Icc (0 : ℝ) (0 + 1) => edgeLoop i ⟨t.val, by simpa using t.property⟩)
    (by
      intro a b h
      cases h
      simpa using (edgeLoop i).source.trans (edgeLoop i).target.symm)) ∘
    (AddCircle.homeoIccQuot (1 : ℝ) 0)

theorem continuous_circleToB {k : ℕ} (i : Fin k) : Continuous (circleToB i) := by
  apply Continuous.comp _ (AddCircle.homeoIccQuot (1 : ℝ) 0).continuous
  apply continuous_quot_lift
  exact (edgeLoop i).continuous.comp (continuous_subtype_val.subtype_mk _)

@[simp] theorem circleToB_coe {k : ℕ} (i : Fin k) (t : I) :
    circleToB i (t.val : AddCircle (1 : ℝ)) = edgeLoop i t := by
  let u : Set.Icc (0 : ℝ) (0 + 1) := ⟨t.val, by simpa using t.property⟩
  have hu : (AddCircle.homeoIccQuot (1 : ℝ) 0).symm (Quot.mk _ u) =
      (t.val : AddCircle (1 : ℝ)) := rfl
  rw [circleToB, Function.comp_apply, ← hu, Homeomorph.apply_symm_apply]

@[simp] theorem circleToB_zero {k : ℕ} (i : Fin k) :
    circleToB i 0 = base (Fin k) := by
  simpa using (circleToB_coe i (0 : I)).trans (edgeLoop i).source

def fromWPre (k : ℕ) : A k → B k :=
  Sum.elim (fun _ => base (Fin k)) (fun v => circleToB v.1 v.2)

theorem fromWPre_of_base {k : ℕ} {a : A k} (h : isBase a) :
    fromWPre k a = base (Fin k) := by
  cases a with
  | inl u => rfl
  | inr v =>
    change v.2 = 0 at h
    simp [fromWPre, h]

theorem fromWPre_respects {k : ℕ} {a b : A k} (h : R a b) :
    fromWPre k a = fromWPre k b := by
  rcases h with rfl | ⟨ha, hb⟩
  · rfl
  · exact (fromWPre_of_base ha).trans (fromWPre_of_base hb).symm

def fromW (k : ℕ) : W k → B k := Quot.lift (fromWPre k) (fun _ _ h => fromWPre_respects h)

theorem continuous_fromWPre (k : ℕ) : Continuous (fromWPre k) := by
  unfold fromWPre
  apply Continuous.sumElim
  · exact continuous_const
  · apply continuous_prod_of_discrete_left.mpr
    intro i
    exact continuous_circleToB i

theorem continuous_fromW (k : ℕ) : Continuous (fromW k) :=
  continuous_quot_lift _ (continuous_fromWPre k)

@[simp] theorem fromW_w0 (k : ℕ) : fromW k (w0 k) = base (Fin k) := rfl

@[simp] theorem fromW_incl {k : ℕ} (i : Fin k) (x : AddCircle (1 : ℝ)) :
    fromW k (incl i x) = circleToB i x := rfl

end ExactWedge

namespace ExactWedge
open FiniteGraphFreeGroup PresentationComplex

theorem toW_fromW (k : ℕ) (x : W k) : toW k (fromW k x) = x := by
  induction x using Quot.inductionOn with | h a =>
    cases a with
    | inl u => rfl
    | inr v =>
      rcases v with ⟨i, c⟩
      change toW k (circleToB i c) = incl i c
      let h := AddCircle.homeoIccQuot (1 : ℝ) 0
      obtain ⟨q, rfl⟩ := h.symm.surjective c
      induction q using Quot.inductionOn with | h t =>
        change toW k (circleToB i (t.val : AddCircle (1 : ℝ))) = _
        rw [circleToB_coe i ⟨t.val, by simpa using t.property⟩]
        rfl

theorem fromW_toW (k : ℕ) (x : B k) : fromW k (toW k x) = x := by
  induction x using Quotient.inductionOn with | h a =>
    cases a with
    | inl v =>
      change base (Fin k) = graphVertex (graphVertexUnderlying v)
      exact congrArg graphVertex (Subsingleton.elim _ _)
    | inr v =>
      rcases v with ⟨e, t⟩
      change circleToB (graphEdgeUnderlying e).hom (t.val : AddCircle (1 : ℝ)) = _
      rw [circleToB_coe]
      change edgeLoop (graphEdgeUnderlying e).hom t =
        graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge (graphEdgeUnderlying e), t⟩)
      generalize graphEdgeUnderlying e = q
      rcases q with ⟨a, b, i⟩
      cases a
      cases b
      rfl

def bouquetHomeo (k : ℕ) : B k ≃ₜ W k where
  toFun := toW k
  invFun := fromW k
  left_inv := fromW_toW k
  right_inv := toW_fromW k
  continuous_toFun := continuous_toW k
  continuous_invFun := continuous_fromW k

end ExactWedge

namespace ExactWedge
open PresentationComplex

noncomputable def homeoPi1 (k : ℕ) :
    FundamentalGroup (B k) (base (Fin k)) ≃* FundamentalGroup (W k) (w0 k) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    (bouquetHomeo k).toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk (base (Fin k)))

noncomputable def e (k : ℕ) : FreeGroup (Fin k) ≃* FundamentalGroup (W k) (w0 k) :=
  (PresentationComplex.freeGroupEquiv (Fin k)).trans (homeoPi1 k)

@[simp] theorem e_of {k : ℕ} (i : Fin k) :
    e k (FreeGroup.of i) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sigma i)) := by
  rw [e, MulEquiv.trans_apply, PresentationComplex.freeGroupEquiv_of]
  rfl

theorem loopMap_eq_e (k : ℕ) : loopMap k = (e k).toMonoidHom := by
  apply FreeGroup.lift.symm.injective
  funext i
  change loopMap k (FreeGroup.of i) = e k (FreeGroup.of i)
  rw [loopMap_of, e_of]

theorem fundamentalGroup_calculation (k : ℕ) :
    ∃ e : FreeGroup (Fin k) ≃* FundamentalGroup (W k) (w0 k),
      ∀ i : Fin k, e (FreeGroup.of i) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sigma i)) :=
  ⟨e k, fun i => e_of i⟩

end ExactWedge

namespace ExactWedge

theorem fundamentalGroup_zero_subsingleton :
    Subsingleton (FundamentalGroup (W 0) (w0 0)) :=
  ⟨fun _ _ => (e 0).symm.injective (Subsingleton.elim _ _)⟩

-- This theorem uses the literal accepted quotient, with its inferred quotient topology.
theorem exactQuotientF2 (k : ℕ) :
    let A : Type := Sum Unit (Fin k × AddCircle (1 : ℝ))
    let isBase : A → Prop := fun a => match a with
      | .inl _ => True
      | .inr v => v.2 = 0
    let R : A → A → Prop := fun a b => a = b ∨ (isBase a ∧ isBase b)
    let W : Type := Quot R
    ∃ w0 : W, ∃ sigma : Fin k → Path w0 w0,
      (∀ (i : Fin k) (t : I), sigma i t = Quot.mk R (.inr (i, (t.val : AddCircle (1 : ℝ))))) ∧
      (∃ e : FreeGroup (Fin k) ≃* FundamentalGroup W w0,
        ∀ i : Fin k, e (FreeGroup.of i) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sigma i))) ∧
      (k = 0 → Nonempty (W ≃ₜ Unit)) := by
  refine ⟨w0 k, sigma, fun _ _ => rfl, ⟨e k, fun i => e_of i⟩, ?_⟩
  intro hk
  subst k
  exact ⟨zeroHomeo⟩

end ExactWedge

end
end


section
/- Source component: WedgeHigher.lean -/

/-
SPDX-License-Identifier: Apache-2.0
Alphabeta proof steps 1.4, 2.2 and 3.2:
https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles
We use the proved free-groupoid path cover and its arborescence contraction,
rather than duplicating a second geometric Cayley realization.  The quotient
comparison ExactWedge.bouquetHomeo is explicit and has already been checked.
In particular, neither a contractible cover nor the covering property is an
unproved input.  The arborescence contraction uses closed-edge formulas and
quotient-product descent; its continuity is supplied by TreeContraction.lean.
This classical mathlib implementation does not certify the source's
choice-free prose: its actual kernel axiom footprint is printed below.
-/

open CategoryTheory Quiver FiniteGraphFreeGroup PresentationComplex
noncomputable section

namespace ExactWedge

-- The surjectivity hypothesis needed for arbitrary basepoints is proved,
-- since Mathlib's IsCoveringMap alone permits empty fibers.
theorem graphCover_surjective {V : Type} [Quiver V] [WeaklyConnected V] (root : V) :
    Function.Surjective (graphCoverRealizationProjection root) := by
  letI : PathConnectedSpace (graphRealization V) := graphRealization_pathConnected root
  let p := graphCoverRealizationProjection root
  have hp : IsCoveringMap p := graphCoverRealizationProjection_isCovering root
  let e := graphVertex (graphCoverRootVertex root)
  have he : p e = graphVertex root := graphRealizationMap_vertex _ _
  intro x
  let γ := PathConnectedSpace.somePath (graphVertex root) x
  have hγ : γ.toContinuousMap 0 = p e := γ.source.trans he.symm
  refine ⟨hp.liftPath γ.toContinuousMap e hγ 1, ?_⟩
  exact (congrFun (hp.liftPath_lifts γ.toContinuousMap e hγ) 1).trans γ.target

-- Step 3.2, at every basepoint, for exactly the quotient in the accepted endpoint.
theorem higher (k : ℕ) (w : W k) (j : ℕ) (hj : 2 ≤ j) :
    Subsingleton (HomotopyGroup.Pi j (W k) w) := by
  let root : Vertex (Fin k) := default
  let h := bouquetHomeo k
  let x := h.symm w
  have hc := graphCoverRealizationProjection_isCovering root
  obtain ⟨e, he⟩ := graphCover_surjective root x
  have hx : Subsingleton (HomotopyGroup.Pi j (B k) x) := by
    rw [← he]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    simpa only [Nat.add_comm] using
      (hc.homotopyGroupPiMulEquiv e n).symm.toEquiv.injective.subsingleton
  letI : Subsingleton (HomotopyGroup (Fin j) (B k) (h.symm.toHomotopyEquiv.toFun w)) := hx
  have hh := HomotopyGroup.equivOfHomotopyEquiv (N := Fin j) h.symm.toHomotopyEquiv w
  exact hh.injective.subsingleton

end ExactWedge

end
end


section
/- Source component: Meridian.lean -/

/-
SPDX-License-Identifier: Apache-2.0
The square-boundary argument adapts mathlib's Path.Homotopic.map_trans_evalAt.
Copyright (c) 2022 Praneeth Kolichala. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.mathlib.
Original authors of that argument: Praneeth Kolichala, Yury Kudryashov.
Modified here to accept a cylinder with equal seam edges.
-/
-- Original meridian helpers for the prescribed research-insights environment.
-- Radial support reused from the task-supplied implementation; see proposal.json provenance.

-- Alphabeta step 1.1: construct exactly w / (1 + ‖w‖).
-- The library's Homeomorph.unitBall has a different formula, so it is not used.
noncomputable def radialDiskHomeomorph :
    Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)} := by
  let f : Complex → Complex := fun w => w / Complex.ofReal (1 + ‖w‖)
  let g : {z : Complex // ‖z‖ < (1 : Real)} → Complex :=
    fun z => z.val / Complex.ofReal (1 - ‖z.val‖)
  have denpos (w : Complex) : 0 < 1 + ‖w‖ := by positivity
  have fnorm (w : Complex) : ‖f w‖ = ‖w‖ / (1 + ‖w‖) := by
    dsimp [f]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (denpos w))]
  have fmem (w : Complex) : ‖f w‖ < (1 : Real) := by
    rw [fnorm]
    exact (div_lt_one (denpos w)).2 (by linarith)
  have gnorm (z : {z : Complex // ‖z‖ < (1 : Real)}) :
      ‖g z‖ = ‖z.val‖ / (1 - ‖z.val‖) := by
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [z.property])]
  refine
    { toFun := fun w => ⟨f w, fmem w⟩
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro w
    dsimp [g]
    rw [fnorm]
    have hr : 1 - ‖w‖ / (1 + ‖w‖) = (1 + ‖w‖)⁻¹ := by
      field_simp [ne_of_gt (denpos w)]
      ; ring
    rw [hr, Complex.ofReal_inv]
    dsimp [f]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (denpos w)))]
  · intro z
    apply Subtype.ext
    change f (g z) = z.val
    dsimp [f]
    rw [gnorm]
    have hr : 1 + ‖z.val‖ / (1 - ‖z.val‖) = (1 - ‖z.val‖)⁻¹ := by
      field_simp [show (1 - ‖z.val‖) ≠ 0 by linarith [z.property]]
      ; ring
    rw [hr, Complex.ofReal_inv]
    dsimp [g]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (show (1 - ‖z.val‖) ≠ 0 by linarith [z.property]))]
  · apply Continuous.subtype_mk
    exact continuous_id.div
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_norm))
      (fun w => Complex.ofReal_ne_zero.mpr (ne_of_gt (denpos w)))
  · exact continuous_subtype_val.div
      (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_norm.comp continuous_subtype_val)))
      (fun z => Complex.ofReal_ne_zero.mpr (by linarith [z.property]))


-- Step 1.1: restriction to complements uses only injectivity of the homeomorphism.
-- No injectivity assumption on the indexed family is needed for this local fact.
noncomputable def radialPuncturedHomeomorph (k : Nat) (p : Fin k → Complex)
    (h : Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)}) :
    {z : Complex // z ∉ Set.range p} ≃ₜ
    {z : Complex // ‖z‖ < (1 : Real) ∧
      z ∉ Set.range (fun i : Fin k => (h (p i)).val)} := by
  let e := h.subtype (p := fun z => z ∉ Set.range p)
    (q := fun z => z.val ∉ Set.range (fun i : Fin k => (h (p i)).val)) (by
      intro z
      constructor
      · intro hz hm
        obtain ⟨i, hi⟩ := hm
        apply hz
        exact ⟨i, h.injective (Subtype.ext hi)⟩
      · intro hz hm
        obtain ⟨i, hi⟩ := hm
        apply hz
        exact ⟨i, congrArg (fun z => (h z).val) hi⟩)
  let flatten :
      {z : {z : Complex // ‖z‖ < (1 : Real)} //
        z.val ∉ Set.range (fun i : Fin k => (h (p i)).val)} ≃ₜ
      {z : Complex // ‖z‖ < (1 : Real) ∧
        z ∉ Set.range (fun i : Fin k => (h (p i)).val)} :=
    { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.trans flatten

example (k : Nat) (p : Fin k → Complex)
    (h : Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)})
    (z : {z : Complex // z ∉ Set.range p}) :
    (radialPuncturedHomeomorph k p h z).val = (h z.val).val := rfl

-- Step 6.1 at EVERY basepoint, with no path-connectedness premise.
theorem transportHigherVanishing {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (hY : ∀ (y : Y) (j : Nat), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j Y y)) :
    ∀ (x : X) (j : Nat), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j X x) := by
  intro x j hj
  letI := hY (e.toFun x) j hj
  exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin j) e x).injective.subsingleton



noncomputable section
open scoped unitInterval
namespace Meridian
abbrev X {k : Nat} (U : Set ℂ) (p : Fin k → ℂ) :=
  {z : ℂ // z ∈ U ∧ z ∉ Set.range p}

def zeroPoint (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U) : X U p :=
  ⟨0, h0, by simp⟩

-- Step 1.2: direct contraction in the original subtype, not radial transport.
def zeroContraction (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U)
    (hs : ∀ (t : I) (z : ℂ), z ∈ U → (1 - (t : ℝ)) • z ∈ U) :
    (ContinuousMap.id (X U p)).Homotopy
      (ContinuousMap.const (X U p) (zeroPoint U p h0)) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • tx.2.val, hs tx.1 tx.2.val tx.2.property.1,
    by simp⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by apply Subtype.ext; simp
  map_one_left z := by apply Subtype.ext; simp [zeroPoint]

theorem zeroPlane (p : Fin 0 → ℂ) : ContractibleSpace (X Set.univ p) := by
  apply (contractible_iff_id_nullhomotopic _).2
  exact ⟨zeroPoint _ p (by simp), ⟨zeroContraction _ p (by simp) (by simp)⟩⟩

theorem zeroDisk (p : Fin 0 → ℂ) :
    ContractibleSpace (X {z : ℂ | ‖z‖ < (1 : ℝ)} p) := by
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨zeroPoint _ p (by simp), ⟨zeroContraction _ p (by simp) ?_⟩⟩
  intro t z hz
  change ‖(1 - (t : ℝ)) • z‖ < (1 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg (by linarith [t.property.2])]
  have : (1 - (t : ℝ)) * ‖z‖ ≤ ‖z‖ := by
    nlinarith [t.property.1, norm_nonneg z]
  exact lt_of_le_of_lt this hz

-- The endpoint's closed-radius condition, including all boundary points.
def Isolates {k : Nat} (U : Set ℂ) (p : Fin k → ℂ) (i : Fin k) (r : ℝ) : Prop :=
  ∀ z : ℂ, ‖z - p i‖ ≤ r → z ∈ U ∧ ∀ j : Fin k, z = p j → j = i

theorem exists_isolates {k : Nat} {U : Set ℂ} (hU : IsOpen U)
    (p : Fin k → ℂ) (hp : Function.Injective p) (hi : ∀ i, p i ∈ U) (i : Fin k) :
    ∃ r : ℝ, 0 < r ∧ Isolates U p i r := by
  let bad : Set ℂ := p '' {j | j ≠ i}
  have hbad : IsClosed bad := (Set.toFinite _).image p |>.isClosed
  have hmem : p i ∈ U ∩ badᶜ := by
    refine ⟨hi i, ?_⟩
    rintro ⟨j, hj, heq⟩
    exact hj (hp heq)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.inter hbad.isOpen_compl) (p i) hmem
  refine ⟨ε / 2, by positivity, ?_⟩
  intro z hz
  have hz' : z ∈ U ∩ badᶜ := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith)
  refine ⟨hz'.1, ?_⟩
  intro j heq
  by_contra hj
  exact hz'.2 ⟨j, hj, heq.symm⟩

def u (t : I) : ℂ := Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)
@[simp] theorem u_zero : u 0 = 1 := by simp [u]
@[simp] theorem u_one : u 1 = 1 := by
  simp [u, Complex.ofReal_mul]
@[simp] theorem norm_u (t : I) : ‖u t‖ = 1 := by
  simp [u, Complex.norm_exp]
theorem u_ne (t : I) : u t ≠ 0 := Complex.exp_ne_zero _

def round (q : ℂ) (r : ℝ) (t : I) : ℂ := q + Complex.ofReal r * u t

theorem round_mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) (t : I) :
    round (p i) r t ∈ U ∧ round (p i) r t ∉ Set.range p := by
  have hn : ‖round (p i) r t - p i‖ = r := by
    simp [round, Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨hU, hother⟩ := hiso _ hn.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := hother j hj.symm
  subst j
  have heq : round (p i) r t - p i = 0 := sub_eq_zero.mpr hj.symm
  rw [heq, norm_zero] at hn
  linarith

def roundBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) : X U p :=
  ⟨round (p i) r 0, round_mem hr hiso 0⟩

-- Exactly p i + ofReal r * exp (ofReal (2*pi*t.val)*I).
def roundPath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) :
    Path (roundBase hr hiso) (roundBase hr hiso) where
  toFun t := ⟨round (p i) r t, round_mem hr hiso t⟩
  continuous_toFun := by unfold round u; fun_prop
  source' := rfl
  target' := by apply Subtype.ext; simp [roundBase, round]

-- A cylinder allows the initial point of the loop to move.
structure Cylinder {Y : Type*} [TopologicalSpace Y] {a₀ a₁ : Y}
    (c₀ : Path a₀ a₀) (c₁ : Path a₁ a₁) where
  H : C(I × I, Y)
  start : ∀ t, H (0, t) = c₀ t
  finish : ∀ t, H (1, t) = c₁ t
  seam : ∀ s, H (s, 0) = H (s, 1)

namespace Cylinder
variable {Y : Type*} [TopologicalSpace Y] {a₀ a₁ : Y}
    {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁}

def seamPath (C : Cylinder c₀ c₁) : Path a₀ a₁ where
  toFun s := C.H (s, 0)
  continuous_toFun := by fun_prop
  source' := by rw [C.start]; exact c₀.source
  target' := by rw [C.finish]; exact c₁.source

theorem boundary (C : Cylinder c₀ c₁) :
    (c₀.trans C.seamPath).Homotopic (C.seamPath.trans c₁) := by
  let p₁ : Path ((0, 0) : I × I) (1, 1) :=
    .prod (.trans (.refl _) .id) (.trans .id (.refl _))
  let p₂ : Path ((0, 0) : I × I) (1, 1) :=
    .prod (.trans .id (.refl _)) (.trans (.refl _) .id)
  let Fsq : p₁.Homotopy p₂ :=
    Path.Homotopic.prodHomotopy (.trans (.reflTrans _) (.symm <| .transRefl _))
      (.trans (.transRefl _) (.symm <| .reflTrans _))
  refine ⟨((Fsq.map C.H).pathCast ?H0 ?H1).cast ?hp ?hq⟩
  · exact ((C.start 0).trans c₀.source).symm
  · exact ((C.finish 1).trans c₁.target).symm
  · ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.prod_coe, Path.trans_apply, p₁]
    split_ifs <;> simp_all [seamPath, C.start, ← C.seam]
  · ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.prod_coe, Path.trans_apply, p₂]
    split_ifs <;> simp_all [seamPath, C.finish]

-- For any old whisker α, the new one is α followed by the cylinder seam.
theorem whisker {b : Y} (C : Cylinder c₀ c₁) (α : Path b a₀) :
    ((α.trans c₀).trans α.symm).Homotopic
      (((α.trans C.seamPath).trans c₁).trans (α.trans C.seamPath).symm) := by
  apply Path.Homotopic.Quotient.eq.mp
  have hb := Path.Homotopic.Quotient.eq.mpr C.boundary
  have hc := congrArg (fun z => Path.Homotopic.Quotient.trans z
      (Path.Homotopic.Quotient.mk C.seamPath.symm)) hb
  simp only [← Path.Homotopic.Quotient.mk_trans] at hc
  have hc' : Path.Homotopic.Quotient.mk c₀ =
      Path.Homotopic.Quotient.mk ((C.seamPath.trans c₁).trans C.seamPath.symm) := by
    simpa only [Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] using hc
  have hw := congrArg (fun z => Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk α) z)
      (Path.Homotopic.Quotient.mk α.symm)) hc'
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.trans_symm] using hw
end Cylinder

-- A compact family of embeddings at the origin. No orientation hypothesis.
structure Anchored (q : ℂ) where
  F : C(I × ℂ, ℂ)
  center : ∀ s, F (s, 0) = q
  avoids : ∀ s v, v ≠ 0 → F (s, v) ≠ q
  finish : ∀ v, F (1, v) = q + v

namespace Anchored
variable {q : ℂ} (A : Anchored q)

-- Compactness of the parameter interval supplies a single small input radius.
theorem small {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧
      ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ := by
  let N : Set (I × ℂ) := {sv | ‖A.F sv - q‖ < ρ}
  have hN : IsOpen N := isOpen_lt (by fun_prop) continuous_const
  have hsub : (Set.univ : Set I) ×ˢ ({0} : Set ℂ) ⊆ N := by
    rintro ⟨s, v⟩ ⟨_, hv⟩
    simp only [Set.mem_singleton_iff] at hv
    subst v
    simpa [N, A.center] using hρ
  obtain ⟨V, W, _, hW, hV, h0W, hVW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hsub
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW 0 (h0W (by simp))
  refine ⟨min (ε / 2) ρ, lt_min (by positivity) hρ, min_le_right _ _, ?_⟩
  intro s v hv
  apply hVW
  refine ⟨hV (Set.mem_univ s), hεW ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt (hv.trans (min_le_left _ _)) (by linarith)

-- Every intermediate point is in the target complement, using CLOSED isolation.
theorem mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ)
    (s t : I) : A.F (s, Complex.ofReal r * u t) ∈ U ∧
      A.F (s, Complex.ofReal r * u t) ∉ Set.range p := by
  have hn : ‖Complex.ofReal r * u t‖ = r := by
    simp [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hball := hb s _ hn.le
  have hball' : ‖A.F (s, Complex.ofReal r * u t) - p i‖ < ρ := by
    simpa only [hq] using hball
  obtain ⟨hU, ho⟩ := hiso _ hball'.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := ho j hj.symm
  subst j
  apply A.avoids s _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (u_ne t))
  exact hj.symm.trans hq.symm

def inputBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) : X U p :=
  ⟨A.F (0, Complex.ofReal r * u 0), A.mem hq hr hiso hb 0 0⟩

def inputPath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) :
    Path (A.inputBase hq hr hiso hb) (A.inputBase hq hr hiso hb) where
  toFun t := ⟨A.F (0, Complex.ofReal r * u t), A.mem hq hr hiso hb 0 t⟩
  continuous_toFun := by unfold u; fun_prop
  source' := rfl
  target' := by apply Subtype.ext; simp [inputBase]

def cylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ) (hrρ : r ≤ ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) :
    Cylinder (A.inputPath hq hr hiso hb)
      (roundPath hr (fun z hz => hiso z (hz.trans hrρ))) where
  H := ⟨fun st => ⟨A.F (st.1, Complex.ofReal r * u st.2),
    A.mem hq hr hiso hb st.1 st.2⟩, by unfold u; fun_prop⟩
  start t := rfl
  finish t := by apply Subtype.ext; simp [A.finish, roundPath, round, hq]
  seam s := by apply Subtype.ext; simp
end Anchored

-- Radial family: K_a(w) = w/(1+a*‖w‖), a≥0.
def K (a : ℝ) (w : ℂ) : ℂ := w / Complex.ofReal (1 + a * ‖w‖)

theorem K_injective {a : ℝ} (ha : 0 ≤ a) : Function.Injective (K a) := by
  intro z w heq
  have hd (x : ℂ) : 0 < 1 + a * ‖x‖ := by positivity
  have hn (x : ℂ) : ‖K a x‖ = ‖x‖ / (1 + a * ‖x‖) := by
    simp only [K, norm_div, Complex.norm_real, Real.norm_of_nonneg (hd x).le]
  have he := congrArg norm heq
  rw [hn, hn] at he
  have hx := (div_eq_div_iff (hd z).ne' (hd w).ne').mp he
  have hnzw : ‖z‖ = ‖w‖ := by nlinarith
  dsimp [K] at heq
  rw [hnzw] at heq
  exact (div_left_inj₀ (Complex.ofReal_ne_zero.mpr (hd w).ne')).mp heq

def radialAnchored (c : ℂ) : Anchored (K 1 c) where
  F := ⟨fun sv => K 1 c + K (1 - (sv.1 : ℝ)) (c + sv.2) -
      K (1 - (sv.1 : ℝ)) c, by
    have hd (s : I) (w : ℂ) : Complex.ofReal (1 + (1 - (s : ℝ)) * ‖w‖) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have : 0 ≤ 1 - (s : ℝ) := by linarith [s.property.2]
      positivity
    have hs : Continuous (fun sv : I × ℂ => 1 - (sv.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hc : Continuous (fun sv : I × ℂ => c + sv.2) :=
      continuous_const.add continuous_snd
    have hd₁ : Continuous (fun sv : I × ℂ =>
        Complex.ofReal (1 + (1 - (sv.1 : ℝ)) * ‖c + sv.2‖)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (hs.mul hc.norm))
    have hd₂ : Continuous (fun sv : I × ℂ =>
        Complex.ofReal (1 + (1 - (sv.1 : ℝ)) * ‖c‖)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (hs.mul continuous_const))
    exact (continuous_const.add (hc.div hd₁ (fun sv => hd sv.1 (c + sv.2)))).sub
      (continuous_const.div hd₂ (fun sv => hd sv.1 c))⟩
  center s := by
    change K 1 c + K (1 - (s : ℝ)) (c + 0) - K (1 - (s : ℝ)) c = K 1 c
    simp only [add_zero, add_sub_cancel_right]
  avoids s v hv := by
    intro he
    change K 1 c + K (1 - (s : ℝ)) (c + v) - K (1 - (s : ℝ)) c = K 1 c at he
    have : K (1 - (s : ℝ)) (c + v) = K (1 - (s : ℝ)) c := by
      linear_combination he
    have hv' := K_injective (by linarith [s.property.2]) this
    apply hv
    linear_combination hv'
  finish v := by
    change K 1 c + K (1 - 1) (c + v) - K (1 - 1) c = K 1 c + v
    simp only [sub_self, K, zero_mul, add_zero, Complex.ofReal_one, div_one]
    ring

-- Inverse shear, followed by a rotation through θ; its final chart is a translation.
def shearCore (f : ℝ → ℝ) (a lam : ℝ) (v : ℂ) : ℂ :=
  v + Complex.I * Complex.ofReal (lam * (f (a + v.re) - f a))

theorem shearCore_ne (f : ℝ → ℝ) (a lam : ℝ) {v : ℂ} (hv : v ≠ 0) :
    shearCore f a lam v ≠ 0 := by
  intro he
  have hr : v.re = 0 := by simpa [shearCore] using congrArg Complex.re he
  have he' : v = 0 := by simpa [shearCore, hr] using he
  exact hv he'

def shearAnchored (q : ℂ) (f : ℝ → ℝ) (hf : Continuous f) (a θ : ℝ) : Anchored q where
  F := ⟨fun sv => q +
    Complex.exp (Complex.ofReal ((1 - (sv.1 : ℝ)) * θ) * Complex.I) *
      shearCore f a (1 - (sv.1 : ℝ)) sv.2, by unfold shearCore; fun_prop⟩
  center s := by simp [shearCore]
  avoids s v hv := by
    intro he
    change q + Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) *
      shearCore f a (1 - (s : ℝ)) v = q at he
    have he' : Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) *
        shearCore f a (1 - (s : ℝ)) v = 0 := by linear_combination he
    exact (mul_ne_zero (Complex.exp_ne_zero _) (shearCore_ne f a _ hv)) he'
  finish v := by simp [shearCore]

-- Shrink an already chosen meridian before applying the small-chart construction.
def radiusCylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R) (hiso : Isolates U p i R) :
    Cylinder (roundPath hR hiso)
      (roundPath hr (fun z hz => hiso z (hz.trans hrR))) := by
  let a : I → ℝ := fun s => (1 - (s : ℝ)) * R + (s : ℝ) * r
  have ha (s : I) : 0 < a s ∧ a s ≤ R := by
    dsimp [a]
    constructor <;> nlinarith [s.property.1, s.property.2]
  refine {
    H := ⟨fun st => ⟨round (p i) (a st.1) st.2,
      round_mem (ha st.1).1 (fun z hz => hiso z (hz.trans (ha st.1).2)) st.2⟩,
      by unfold round u a; fun_prop⟩
    start := ?_
    finish := ?_
    seam := ?_ }
  · intro t; apply Subtype.ext
    change round (p i) (a 0) t = round (p i) R t
    simp [a]
  · intro t; apply Subtype.ext
    change round (p i) (a 1) t = round (p i) r t
    simp [a]
  · intro s; apply Subtype.ext; simp [round]

def Cylinder.map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {a₀ a₁ : Y} {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁} (C : Cylinder c₀ c₁)
    (f : C(Y, Z)) : Cylinder (c₀.map f.continuous) (c₁.map f.continuous) where
  H := f.comp C.H
  start t := congrArg f (C.start t)
  finish t := congrArg f (C.finish t)
  seam s := congrArg f (C.seam s)

theorem localTransfer {k : Nat} {U : Set ℂ} (hU : IsOpen U)
    (p : Fin k → ℂ) (hp : Function.Injective p) (hi : ∀ i, p i ∈ U)
    (i : Fin k) (A : Anchored (p i)) :
    ∃ (r : ℝ) (hr : 0 < r) (hiso : Isolates U p i r),
      ∃ (a : X U p) (c : Path a a),
        (∀ t : I, (c t).val = A.F (0, Complex.ofReal r * u t)) ∧
        Nonempty (Cylinder c (roundPath hr hiso)) := by
  obtain ⟨ρ, hρ, hρiso⟩ := exists_isolates hU p hp hi i
  obtain ⟨r, hr, hrρ, hb⟩ := A.small hρ
  refine ⟨r, hr, (fun z hz => hρiso z (hz.trans hrρ)),
    A.inputBase rfl hr hρiso hb, A.inputPath rfl hr hρiso hb, (fun _ => rfl), ?_⟩
  exact ⟨A.cylinder rfl hr hρiso hrρ hb⟩

@[simp] theorem roundBase_val {k : Nat} {U : Set ℂ} {p : Fin k → ℂ}
    {i : Fin k} {r : ℝ} (hr : 0 < r) (hiso : Isolates U p i r) :
    (roundBase hr hiso).val = p i + Complex.ofReal r := by
  simp [roundBase, round]

-- This is the precise group-class equality required to replace an old meridian.
theorem Cylinder.whisker_class {Y : Type*} [TopologicalSpace Y] {a₀ a₁ b : Y}
    {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁} (C : Cylinder c₀ c₁) (α : Path b a₀) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((α.trans c₀).trans α.symm)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((α.trans C.seamPath).trans c₁).trans (α.trans C.seamPath).symm)) := by
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr (C.whisker α))

abbrev A0 := Sum Unit (Fin 0 × AddCircle (1 : ℝ))
abbrev W0 : Type := Quot (fun a b : A0 => a = b ∨
  ((match a with | .inl _ => True | .inr v => v.2 = 0) ∧
   (match b with | .inl _ => True | .inr v => v.2 = 0)))

instance : Subsingleton A0 := ⟨by
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => congr
    | inr b => exact Fin.elim0 b.1
  | inr a => exact Fin.elim0 a.1⟩

instance : Unique W0 where
  default := Quot.mk _ (Sum.inl ())
  uniq x := by
    induction x using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (Subsingleton.elim a (Sum.inl ()))

def zeroWedgeHomeomorph : W0 ≃ₜ Unit := Homeomorph.homeomorphOfUnique W0 Unit



-- The zero case also supplies the wedge equivalence, trivial free group, and all higher groups.
theorem zeroConsequences (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U)
    (hc : ContractibleSpace (X U p)) :
    Nonempty (ContinuousMap.HomotopyEquiv (X U p) W0) ∧
      (∃ b : X U p, Nonempty (FreeGroup (Fin 0) ≃* FundamentalGroup (X U p) b)) ∧
      (∀ (x : X U p) (j : ℕ), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j (X U p) x)) := by
  letI := hc
  refine ⟨ContractibleSpace.hequiv _ _, ?_, ?_⟩
  · let b := zeroPoint U p h0
    letI : Unique (FundamentalGroup (X U p) b) :=
      { default := 1, uniq := fun _ => Subsingleton.elim _ _ }
    exact ⟨b, ⟨MulEquiv.ofUnique⟩⟩
  · intro x j _
    infer_instance

-- r can be selected below a pre-existing source-meridian radius.
theorem Anchored.small_capped {q : ℂ} (A : Anchored q) {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ r ≤ ρ ∧
      ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ := by
  obtain ⟨r, hr, hrmin, hb⟩ := A.small (lt_min hρ hR)
  exact ⟨r, hr, hrmin.trans (min_le_right _ _), hrmin.trans (min_le_left _ _),
    fun s v hv => lt_of_lt_of_le (hb s v hv) (min_le_left _ _)⟩


-- Explicit compatibility with the exact radial implementation reused above.
theorem K_one_eq_radial (w : ℂ) : K 1 w = (radialDiskHomeomorph w).val := by
  simp only [K, one_mul]
  rfl

theorem radial_start (c v : ℂ) :
    (radialAnchored c).F (0, v) = (radialDiskHomeomorph (c + v)).val := by
  change K 1 c + K (1 - (0 : ℝ)) (c + v) - K (1 - (0 : ℝ)) c = _
  rw [sub_zero, ← K_one_eq_radial]
  ring

-- A loop initially based at any angular phase is moved to the positive real radius.
def phase (q : ℂ) (R θ : ℝ) (s t : I) : ℂ :=
  q + Complex.ofReal R *
    Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) * u t

theorem phase_mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) (s t : I) :
    phase (p i) R θ s t ∈ U ∧ phase (p i) R θ s t ∉ Set.range p := by
  have hn : ‖phase (p i) R θ s t - p i‖ = R := by
    simp [phase, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hR.le]
  obtain ⟨hU, ho⟩ := hiso _ hn.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := ho j hj.symm
  subst j
  rw [sub_eq_zero.mpr hj.symm, norm_zero] at hn
  linarith

def phaseBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) : X U p :=
  ⟨phase (p i) R θ 0 0, phase_mem hR hiso θ 0 0⟩

def phasePath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) :
    Path (phaseBase hR hiso θ) (phaseBase hR hiso θ) where
  toFun t := ⟨phase (p i) R θ 0 t, phase_mem hR hiso θ 0 t⟩
  continuous_toFun := by unfold phase u; fun_prop
  source' := rfl
  target' := by
    apply Subtype.ext
    change phase (p i) R θ 0 1 = phase (p i) R θ 0 0
    simp only [phase, u_zero, u_one]

def phaseCylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) :
    Cylinder (phasePath hR hiso θ) (roundPath hR hiso) where
  H := ⟨fun st => ⟨phase (p i) R θ st.1 st.2, phase_mem hR hiso θ st.1 st.2⟩,
    by unfold phase u; fun_prop⟩
  start t := rfl
  finish t := by
    apply Subtype.ext
    change phase (p i) R θ 1 t = round (p i) R t
    simp [phase, round]
  seam s := by
    apply Subtype.ext
    change phase (p i) R θ s 0 = phase (p i) R θ s 1
    simp only [phase, u_zero, u_one]


end Meridian


end
end


section
/- Source component: Assembly.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

open scoped unitInterval
noncomputable section

namespace PuncturedAssembly
open Meridian

-- This is the single remaining geometric comparison interface. It is a
-- definition of a proposition, not an axiom or an installed proof instance.
-- Alphabeta steps 1.2, 1.3, 2.1, 3.1, 4.1 and 5.1 motivate its construction.
-- It contains no fundamental-group or higher-homotopy conclusion.
def PlaneGeometry : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℂ), Function.Injective p →
    ∃ e : ContinuousMap.HomotopyEquiv (ExactWedge.W k) (X Set.univ p),
      ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧ Isolates Set.univ p i r ∧
        ∃ a : X Set.univ p, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path (e (ExactWedge.w0 k)) a, ∃ c : Path a a,
            (∀ t : unitInterval, (c t).val = round (p i) r t) ∧
            ((ExactWedge.sigma i).map e.continuous).Homotopic ((α.trans c).trans α.symm)

def Conclusions {k : ℕ} (U : Set ℂ) (p : Fin k → ℂ) : Prop :=
  Nonempty (ContinuousMap.HomotopyEquiv (X U p) (ExactWedge.W k)) ∧
  (∃ b : X U p, ∃ e : FreeGroup (Fin k) ≃* FundamentalGroup (X U p) b,
    ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧ Isolates U p i r ∧
      ∃ a : X U p, a.val = p i + Complex.ofReal r ∧
      ∃ α : Path b a, ∃ c : Path a a,
        (∀ t : unitInterval, (c t).val = round (p i) r t) ∧
        e (FreeGroup.of i) = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((α.trans c).trans α.symm))) ∧
  (∀ (x : X U p) (j : ℕ), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j (X U p) x)) ∧
  (k = 0 → ContractibleSpace (X U p))

-- The algebraic and higher-homotopy stages are fully proved here, conditional
-- only on PlaneGeometry. No desired conclusion is installed unconditionally.
theorem plane_of_geometry (G : PlaneGeometry) (k : ℕ) (p : Fin k → ℂ)
    (hp : Function.Injective p) : Conclusions Set.univ p := by
  obtain ⟨E, hE⟩ := G k p hp
  let f : FundamentalGroup (ExactWedge.W k) (ExactWedge.w0 k) ≃*
      FundamentalGroup (X Set.univ p) (E (ExactWedge.w0 k)) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk (ExactWedge.w0 k))
  -- Steps 5.1 and F2: preserve the positively oriented free generators.
  have hf (i : Fin k) :
      ((ExactWedge.e k).trans f) (FreeGroup.of i) =
        FundamentalGroup.fromPath (.mk ((ExactWedge.sigma i).map E.continuous)) := by
    rw [MulEquiv.trans_apply, ExactWedge.e_of]
    rfl
  refine ⟨⟨E.symm⟩, ⟨E (ExactWedge.w0 k), (ExactWedge.e k).trans f, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨r, hr, hi, a, ha, α, c, hc, hhom⟩ := hE i
    refine ⟨r, hr, hi, a, ha, α, c, hc, ?_⟩
    exact (hf i).trans (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hhom))
  -- Step 6.1: the equivOfHomotopyEquiv interface handles every basepoint.
  · exact transportHigherVanishing E.symm (ExactWedge.higher k)
  -- Step 1.2: direct zero-puncture contraction in the literal plane subtype.
  · intro hk
    subst k
    exact zeroPlane p

end PuncturedAssembly

end
end


section
/- Source component: DiskTransfer.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

open scoped unitInterval
noncomputable section
namespace PuncturedAssembly
open Meridian

abbrev disk : Set ℂ := {z | ‖z‖ < (1 : ℝ)}
def radialConfig {k : ℕ} (p : Fin k → ℂ) : Fin k → ℂ :=
  fun i => (radialDiskHomeomorph (p i)).val

def forgetUniv {k : ℕ} (p : Fin k → ℂ) :
    X Set.univ p ≃ₜ {z : ℂ // z ∉ Set.range p} where
  toFun z := ⟨z.val, z.property.2⟩
  invFun z := ⟨z.val, Set.mem_univ _, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def radialMap {k : ℕ} (p : Fin k → ℂ) : X Set.univ p ≃ₜ X disk (radialConfig p) :=
  (forgetUniv p).trans (radialPuncturedHomeomorph k p radialDiskHomeomorph)

-- Steps 1.1 and 6.1 do not make the image of a round circle round.
-- This cylinder, with its moving seam, supplies the missing geometric bridge.
-- It uses a radius capped by the old meridian radius and the uniform
-- neighborhood bound from Meridian.Anchored.small_capped.
def radialCylinder {k : ℕ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hr : 0 < r) (hρiso : Isolates disk (radialConfig p) i ρ) (hrρ : r ≤ ρ)
    (hsrc : Isolates Set.univ p i r)
    (hb : ∀ (s : unitInterval) (v : ℂ), ‖v‖ ≤ r →
      ‖(radialAnchored (p i)).F (s, v) - K 1 (p i)‖ < ρ) :
    Cylinder ((roundPath hr hsrc).map (radialMap p).continuous)
      (roundPath hr (fun z hz => hρiso z (hz.trans hrρ))) := by
  let A := radialAnchored (p i)
  have hq : K 1 (p i) = radialConfig p i := K_one_eq_radial _
  refine {
    H := ⟨fun st => ⟨A.F (st.1, Complex.ofReal r * u st.2),
      A.mem hq hr hρiso hb st.1 st.2⟩, by unfold A radialAnchored K u; fun_prop⟩
    start := ?_
    finish := ?_
    seam := ?_ }
  · intro t
    apply Subtype.ext
    exact radial_start (p i) (Complex.ofReal r * u t)
  · intro t
    apply Subtype.ext
    exact (A.finish _).trans (congrArg (fun z => z + Complex.ofReal r * u t) hq)
  · intro s
    apply Subtype.ext
    change A.F (s, Complex.ofReal r * u 0) = A.F (s, Complex.ofReal r * u 1)
    rw [u_zero, u_one]

-- Complete radial transfer of the EXACT conjunction used by the endpoint.
theorem radial_conclusions {k : ℕ} (p : Fin k → ℂ) (hp : Function.Injective p)
    (C : Conclusions Set.univ p) : Conclusions disk (radialConfig p) := by
  obtain ⟨⟨E⟩, ⟨b, e, hmer⟩, hh, _⟩ := C
  let H := radialMap p
  let q := radialConfig p
  have hqi : ∀ i, q i ∈ disk := fun i => (radialDiskHomeomorph (p i)).property
  have hqinj : Function.Injective q := by
    intro i j hij
    exact hp (radialDiskHomeomorph.injective (Subtype.ext hij))
  let f : FundamentalGroup (X Set.univ p) b ≃* FundamentalGroup (X disk q) (H b) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv H.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk b)
  refine ⟨⟨H.symm.toHomotopyEquiv.trans E⟩, ⟨H b, e.trans f, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨R, hR, hRiso, a, ha, α, c, hc, he⟩ := hmer i
    -- Identify an arbitrary endpoint witness with the canonical round loop.
    have ha' : a = roundBase hR hRiso :=
      Subtype.ext (ha.trans (roundBase_val hR hRiso).symm)
    subst a
    have hc' : c = roundPath hR hRiso := by
      ext t
      exact hc t
    subst c
    obtain ⟨ρ, hρ, hρiso⟩ := exists_isolates
      (isOpen_lt continuous_norm continuous_const) q hqinj hqi i
    obtain ⟨r, hr, hrR, hrρ, hb⟩ := (radialAnchored (p i)).small_capped hρ hR
    let hsrc : Isolates Set.univ p i r := fun z hz => hRiso z (hz.trans hrR)
    let htgt : Isolates disk q i r := fun z hz => hρiso z (hz.trans hrρ)
    let C₁ := (radiusCylinder hR hr hrR hRiso).map (⟨H, H.continuous⟩ : C(X Set.univ p, X disk q))
    let C₂ := radialCylinder hr hρiso hrρ hsrc hb
    let β := α.map H.continuous
    let β₁ := β.trans C₁.seamPath
    refine ⟨r, hr, htgt, roundBase hr htgt, roundBase_val hr htgt,
      β₁.trans C₂.seamPath, roundPath hr htgt, (fun _ => rfl), ?_⟩
    have hf : (e.trans f) (FreeGroup.of i) =
        FundamentalGroup.fromPath (.mk ((β.trans ((roundPath hR hRiso).map H.continuous)).trans β.symm)) := by
      rw [MulEquiv.trans_apply, he]
      change FundamentalGroup.fromPath (.mk (((α.trans (roundPath hR hRiso)).trans α.symm).map H.continuous)) = _
      simp only [Path.map_trans, Path.map_symm]
      rfl
    exact hf.trans ((C₁.whisker_class β).trans (C₂.whisker_class β₁))
  · exact transportHigherVanishing H.symm.toHomotopyEquiv hh
  · intro hk
    subst k
    exact zeroDisk q

-- The original disk configuration is recovered by the explicit radial inverse.
theorem disk_of_geometry (G : PlaneGeometry) (k : ℕ) (p : Fin k → ℂ)
    (hp : Function.Injective p) (hi : ∀ i, ‖p i‖ < (1 : ℝ)) : Conclusions disk p := by
  let q : Fin k → ℂ := fun i => radialDiskHomeomorph.symm ⟨p i, hi i⟩
  have hqp : radialConfig q = p := by
    funext i
    exact congrArg Subtype.val (radialDiskHomeomorph.apply_symm_apply ⟨p i, hi i⟩)
  have hq : Function.Injective q := by
    intro i j hij
    apply hp
    have hz := congrArg (fun z => (radialDiskHomeomorph z).val) hij
    change radialConfig q i = radialConfig q j at hz
    simpa only [hqp] using hz
  simpa only [hqp] using radial_conclusions q hq (plane_of_geometry G k q hq)

end PuncturedAssembly

end
end


section
/- Source component: FinalAssembly.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
open PuncturedAssembly

-- Local composition lemma: the proved prerequisite is supplied below.
theorem final_of_geometry (G : PlaneGeometry) :
let D : Type := {z : Complex // Norm.norm z < (1 : Real)};
∃ h : Homeomorph Complex D,
  (∀ w : Complex, (h w).val =
    w / Complex.ofReal (1 + Norm.norm w)) ∧
  (∀ z : D, h.symm z =
    z.val / Complex.ofReal (1 - Norm.norm z.val)) ∧
  ∀ k : Nat,
    let A : Type := Sum Unit (Fin k × AddCircle (1 : Real));
    let isBase : A → Prop := fun a =>
      match a with
      | Sum.inl _ => True
      | Sum.inr v => v.2 = 0;
    let W : Type := Quot (fun a b : A =>
      a = b ∨ (isBase a ∧ isBase b));
    let conclusions : Set Complex → (Fin k → Complex) → Prop := fun U p =>
      let X : Type := {z : Complex // z ∈ U ∧ z ∉ Set.range p};
      Nonempty (ContinuousMap.HomotopyEquiv X W) ∧
      (∃ b : X, ∃ e : MulEquiv (FreeGroup (Fin k)) (FundamentalGroup X b),
        ∀ i : Fin k, ∃ r : Real, 0 < r ∧
          (∀ z : Complex, Norm.norm (z - p i) ≤ r →
            z ∈ U ∧ ∀ j : Fin k, z = p j → j = i) ∧
          ∃ a : X, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path b a, ∃ c : Path a a,
            (∀ t : unitInterval,
              (c t).val = p i + Complex.ofReal r *
                Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)) ∧
            e (FreeGroup.of i) =
              FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk
                  (Path.trans (Path.trans α c) (Path.symm α)))) ∧
      (∀ (x : X) (j : Nat), 2 ≤ j →
        Subsingleton (HomotopyGroup.Pi j X x)) ∧
      (k = 0 → ContractibleSpace X);
    (k = 0 → Nonempty (Homeomorph W Unit)) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      (∀ i : Fin k, Norm.norm (p i) < (1 : Real)) →
      conclusions {z : Complex | Norm.norm z < (1 : Real)} p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      conclusions (Set.univ : Set Complex) p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      ∃ hQ : Homeomorph
        {z : Complex // z ∉ Set.range p}
        {z : Complex // Norm.norm z < (1 : Real) ∧
          z ∉ Set.range (fun i : Fin k => (h (p i)).val)},
        ∀ z : {z : Complex // z ∉ Set.range p},
          (hQ z).val = (h z.val).val) := by
  refine ⟨radialDiskHomeomorph, (fun _ => rfl), (fun _ => rfl), ?_⟩
  intro k
  change (k = 0 → Nonempty (Homeomorph (ExactWedge.W k) Unit)) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      (∀ i, ‖p i‖ < (1 : ℝ)) → Conclusions disk p) ∧
    (∀ p : Fin k → Complex, Function.Injective p → Conclusions Set.univ p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      ∃ hQ : Homeomorph {z : Complex // z ∉ Set.range p}
        {z : Complex // ‖z‖ < (1 : ℝ) ∧ z ∉ Set.range (radialConfig p)},
        ∀ z, (hQ z).val = (radialDiskHomeomorph z.val).val)
  refine ⟨?_, disk_of_geometry G k, plane_of_geometry G k, ?_⟩
  · intro hk
    subst k
    exact ⟨ExactWedge.zeroHomeo⟩
  · intro p _
    exact ⟨radialPuncturedHomeomorph k p radialDiskHomeomorph, fun _ => rfl⟩


end
end

end PuncturedDiskProof


theorem PuncturedDiskAsphericity : (let D : Type := {z : Complex // Norm.norm z < (1 : Real)};
∃ h : Homeomorph Complex D,
  (∀ w : Complex, (h w).val =
    w / Complex.ofReal (1 + Norm.norm w)) ∧
  (∀ z : D, h.symm z =
    z.val / Complex.ofReal (1 - Norm.norm z.val)) ∧
  ∀ k : Nat,
    let A : Type := Sum Unit (Fin k × AddCircle (1 : Real));
    let isBase : A → Prop := fun a =>
      match a with
      | Sum.inl _ => True
      | Sum.inr v => v.2 = 0;
    let W : Type := Quot (fun a b : A =>
      a = b ∨ (isBase a ∧ isBase b));
    let conclusions : Set Complex → (Fin k → Complex) → Prop := fun U p =>
      let X : Type := {z : Complex // z ∈ U ∧ z ∉ Set.range p};
      Nonempty (ContinuousMap.HomotopyEquiv X W) ∧
      (∃ b : X, ∃ e : MulEquiv (FreeGroup (Fin k)) (FundamentalGroup X b),
        ∀ i : Fin k, ∃ r : Real, 0 < r ∧
          (∀ z : Complex, Norm.norm (z - p i) ≤ r →
            z ∈ U ∧ ∀ j : Fin k, z = p j → j = i) ∧
          ∃ a : X, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path b a, ∃ c : Path a a,
            (∀ t : unitInterval,
              (c t).val = p i + Complex.ofReal r *
                Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)) ∧
            e (FreeGroup.of i) =
              FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk
                  (Path.trans (Path.trans α c) (Path.symm α)))) ∧
      (∀ (x : X) (j : Nat), 2 ≤ j →
        Subsingleton (HomotopyGroup.Pi j X x)) ∧
      (k = 0 → ContractibleSpace X);
    (k = 0 → Nonempty (Homeomorph W Unit)) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      (∀ i : Fin k, Norm.norm (p i) < (1 : Real)) →
      conclusions {z : Complex | Norm.norm z < (1 : Real)} p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      conclusions (Set.univ : Set Complex) p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      ∃ hQ : Homeomorph
        {z : Complex // z ∉ Set.range p}
        {z : Complex // Norm.norm z < (1 : Real) ∧
          z ∉ Set.range (fun i : Fin k => (h (p i)).val)},
        ∀ z : {z : Complex // z ∉ Set.range p},
          (hQ z).val = (h z.val).val)) :=
(by
  -- Alphabeta steps 1.1--6.1, composing the proved planar supplier.
  have G : PuncturedDiskProof.PuncturedAssembly.PlaneGeometry := by
    intro k p hp
    obtain ⟨E, hE⟩ := FinitePlanarRoundMeridianBouquetComparison k p hp
    refine ⟨E, ?_⟩
    intro i
    obtain ⟨r, hr, hi, a, ha, α, c, hc, hh⟩ := hE i
    refine ⟨r, hr, ?_, a, ha, α, c, hc, hh⟩
    intro z hz
    exact ⟨Set.mem_univ _, hi z hz⟩
  exact PuncturedDiskProof.final_of_geometry G)
