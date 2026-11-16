/-
Copyright (c) 2026. Released under the Apache 2.0 license.
Standalone partial inputs for PuncturedDiskAsphericity.
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
import ArtinAsphericityVendor.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

open scoped unitInterval

namespace PuncturedDiskCayley

abbrev A (k : ℕ) := Unit ⊕ (Fin k × AddCircle (1 : ℝ))
def isBase {k : ℕ} : A k → Prop
  | .inl _ => True
  | .inr v => v.2 = 0

def wedgeRel {k : ℕ} (a b : A k) : Prop := a = b ∨ (isBase a ∧ isBase b)
abbrev W (k : ℕ) := Quot (@wedgeRel k)

def base (k : ℕ) : W k := Quot.mk _ (.inl ())
def circleIncl {k : ℕ} (i : Fin k) (z : AddCircle (1 : ℝ)) : W k :=
  Quot.mk _ (.inr (i, z))

theorem circleIncl_zero {k : ℕ} (i : Fin k) : circleIncl i 0 = base k :=
  Quot.sound (.inr ⟨rfl, trivial⟩)

theorem continuous_circleIncl {k : ℕ} (i : Fin k) : Continuous (circleIncl i) :=
  continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))

instance : Subsingleton (W 0) := by
  have h (x : W 0) : x = base 0 := by
    induction x using Quot.ind with
    | _ a =>
      rcases a with u | ⟨i, z⟩
      · cases u
        rfl
      · exact Fin.elim0 i
  exact ⟨fun x y => (h x).trans (h y).symm⟩

instance (k : ℕ) : Nonempty (W k) := ⟨base k⟩

def zeroHomeomorph : W 0 ≃ₜ Unit := by
  letI : Unique (W 0) := { default := base 0, uniq := fun _ => Subsingleton.elim _ _ }
  exact Homeomorph.homeomorphOfUnique _ _

theorem zero_higher (w : W 0) (j : ℕ) : Subsingleton (HomotopyGroup.Pi j (W 0) w) :=
  inferInstance

/-- The exact algebraic obstruction to a nonempty reduced closed walk.
The reduced hypothesis excludes walks with immediate backtracking. -/
theorem reduced_closed_word_empty {α : Type*} [DecidableEq α]
    {L : List (α × Bool)} (hL : FreeGroup.IsReduced L)
    (h : FreeGroup.mk L = 1) : L = [] := by
  have hw := congrArg FreeGroup.toWord h
  simpa only [FreeGroup.toWord_mk, hL.reduce_eq, FreeGroup.toWord_one] using hw

theorem reduced_path_unique {α : Type*} [DecidableEq α]
    {L M : List (α × Bool)} (hL : FreeGroup.IsReduced L) (hM : FreeGroup.IsReduced M)
    (g : FreeGroup α) (h : g * FreeGroup.mk L = g * FreeGroup.mk M) : L = M := by
  have hw := congrArg FreeGroup.toWord (mul_left_cancel h)
  simpa only [FreeGroup.toWord_mk, hL.reduce_eq, hM.reduce_eq] using hw

/-- For any starting vertex a reduced closed label sequence is empty. -/
theorem reduced_closed_walk_empty {α : Type*} [DecidableEq α]
    (g : FreeGroup α) {L : List (α × Bool)} (hL : FreeGroup.IsReduced L)
    (h : g * FreeGroup.mk L = g) : L = [] := by
  apply reduced_closed_word_empty hL
  exact mul_left_cancel (h.trans (mul_one g).symm)

abbrev G (k : ℕ) := FreeGroup (Fin k)
instance vertexTopology (k : ℕ) : TopologicalSpace (G k) := ⊥
instance vertexDiscrete (k : ℕ) : DiscreteTopology (G k) := ⟨rfl⟩

abbrev RawTree (k : ℕ) := G k ⊕ ((G k × Fin k) × I)

/-- Only endpoints are glued. The `Quot` automatically takes the equivalence closure. -/
inductive treeRel (k : ℕ) : RawTree k → RawTree k → Prop
  | source (g : G k) (i : Fin k) : treeRel k (.inr ((g,i),0)) (.inl g)
  | target (g : G k) (i : Fin k) :
      treeRel k (.inr ((g,i),1)) (.inl (g * FreeGroup.of i))

abbrev T (k : ℕ) := Quot (treeRel k)
def vertex {k : ℕ} (g : G k) : T k := Quot.mk _ (.inl g)
def edge {k : ℕ} (g : G k) (i : Fin k) (s : I) : T k :=
  Quot.mk _ (.inr ((g,i),s))

theorem edge_zero {k : ℕ} (g : G k) (i : Fin k) : edge g i 0 = vertex g :=
  Quot.sound (.source g i)

theorem edge_one {k : ℕ} (g : G k) (i : Fin k) :
    edge g i 1 = vertex (g * FreeGroup.of i) :=
  Quot.sound (.target g i)

def rawProjection (k : ℕ) : RawTree k → W k
  | .inl _ => base k
  | .inr ((_,i),s) => circleIncl i (s.val : AddCircle (1 : ℝ))

theorem rawProjection_respects (k : ℕ) :
    ∀ a b, treeRel k a b → rawProjection k a = rawProjection k b := by
  intro a b h
  cases h with
  | source g i => exact circleIncl_zero i
  | target g i =>
    change circleIncl i ((1 : ℝ) : AddCircle (1 : ℝ)) = base k
    rw [AddCircle.coe_period]
    exact circleIncl_zero i

def projection (k : ℕ) : T k → W k :=
  Quot.lift (rawProjection k) (rawProjection_respects k)

theorem projection_vertex {k : ℕ} (g : G k) : projection k (vertex g) = base k := rfl

theorem projection_edge {k : ℕ} (g : G k) (i : Fin k) (s : I) :
    projection k (edge g i s) = circleIncl i (s.val : AddCircle (1 : ℝ)) := rfl

theorem continuous_rawProjection (k : ℕ) : Continuous (rawProjection k) := by
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_const
  · change Continuous (fun p : (G k × Fin k) × I =>
      Quot.mk (@wedgeRel k) (Sum.inr (p.1.2, (p.2.val : AddCircle (1 : ℝ)))))
    apply continuous_quot_mk.comp
    fun_prop

theorem continuous_projection (k : ℕ) : Continuous (projection k) :=
  continuous_quot_lift (rawProjection_respects k) (continuous_rawProjection k)

theorem projection_surjective (k : ℕ) : Function.Surjective (projection k) := by
  intro w
  induction w using Quot.ind with
  | _ a =>
    rcases a with u | ⟨i,z⟩
    · exact ⟨vertex 1, rfl⟩
    · let r := AddCircle.equivIco (1 : ℝ) 0 z
      have hr : 0 ≤ r.val ∧ r.val < 1 := by simpa using r.property
      refine ⟨edge 1 i ⟨r.val, hr.1, hr.2.le⟩, ?_⟩
      change circleIncl i (r.val : AddCircle (1 : ℝ)) = circleIncl i z
      rw [AddCircle.coe_equivIco]

/-- A signed generator specifies one of the finitely many incident half-edges. -/
def signedStep {k : ℕ} (g : G k) (a : Fin k × Bool) : G k :=
  g * FreeGroup.mk [a]

theorem signedStep_injective {k : ℕ} (g : G k) : Function.Injective (signedStep g) := by
  intro a b hab
  have h := congrArg FreeGroup.toWord (mul_left_cancel hab)
  simpa only [FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq,
    List.singleton_inj] using h

theorem signedStep_ne {k : ℕ} (g : G k) (a : Fin k × Bool) : signedStep g a ≠ g := by
  intro h
  have he := reduced_closed_walk_empty g FreeGroup.IsReduced.singleton h
  simp at he

theorem finite_neighbors {k : ℕ} (g : G k) : (Set.range (signedStep g)).Finite :=
  Set.finite_range _

/-- The already available cubical interface. This is conditional and does not assert
that the geometric covering and contraction obligations below have been discharged. -/
theorem higher_of_contractible_cover {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [ContractibleSpace E]
    {p : E → X} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (x : X) (j : ℕ) (hj : 2 ≤ j) : Subsingleton (HomotopyGroup.Pi j X x) := by
  obtain ⟨e, rfl⟩ := hs x
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  simpa only [Nat.add_comm] using (hp.homotopyGroupPiMulEquiv e n).symm.toEquiv.injective.subsingleton

/-- These are the remaining geometric statements, not axioms or assumed instances. -/
def CoveringObligation (k : ℕ) : Prop := IsCoveringMap (projection k)
def ContractionObligation (k : ℕ) : Prop :=
  Nonempty ((ContinuousMap.id (T k)).HomotopyRel
    (ContinuousMap.const (T k) (vertex (1 : G k))) {vertex (1 : G k)})

theorem higher_from_geometric_inputs (k : ℕ) (hc : CoveringObligation k)
    (hH : ContractionObligation k) (w : W k) (j : ℕ) (hj : 2 ≤ j) :
    Subsingleton (HomotopyGroup.Pi j (W k) w) := by
  obtain ⟨H⟩ := hH
  let : ContractibleSpace (T k) :=
    (contractible_iff_id_nullhomotopic (T k)).mpr ⟨vertex 1, ⟨H.toHomotopy⟩⟩
  exact higher_of_contractible_cover hc (projection_surjective k) w j hj

end PuncturedDiskCayley
