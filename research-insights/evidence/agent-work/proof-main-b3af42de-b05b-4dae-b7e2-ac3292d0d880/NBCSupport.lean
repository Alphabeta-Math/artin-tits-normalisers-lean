/-
Portions adapted from OrlikSolomon/Algebra/ExteriorWords.lean.
Copyright (c) 2026 Adam Topaz. All rights reserved.
Released under Apache 2.0 license as described in the source repository LICENSE.
Original authors: Adam Topaz, Claude, Codex.
-/
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
Research insight 01, numbered argument 2 and D-os-definition motivate these blocks.
Argument 2 imports the classical comparison. It does not prove NBC straightening.
The circuit-to-smaller-word lemma needed below is additional algebra/combinatorics;
no singular comparison or independence theorem is used here.

The word membership argument is adapted from Adam Topaz's
OrlikSolomon.Algebra.ExteriorWords, word_mem_exteriorPower and span_word_length,
revision 1568c3994d24e53d39471ffe810cb076cfbccc8c (Apache-2.0).
Ordered spanning uses mathlib's fixed-degree theorem rather than the ungraded
ExteriorAlgebra.ιMulti_span or the total exterior-algebra basis alone.
-/
namespace NBCSupport
open scoped BigOperators

abbrev F (A : Type) := A →₀ Complex
abbrev E (A : Type) := ExteriorAlgebra Complex (F A)
noncomputable def e {A : Type} (a : A) : E A :=
  ExteriorAlgebra.ι Complex (Finsupp.single a (1 : Complex))
noncomputable def mon {A : Type} (hs : List A) : E A := (hs.map e).prod
noncomputable def boundary {A : Type} (hs : List A) : E A :=
  ∑ i : Fin hs.length, ((-1 : Complex) ^ i.val) • mon (hs.eraseIdx i.val)

theorem mon_mem {A : Type} (hs : List A) :
    mon hs ∈ ExteriorAlgebra.exteriorPower Complex hs.length (F A) := by
  induction hs with
  | nil => exact Submodule.one_le.1 (pow_zero _).ge
  | cons a hs ih =>
    change e a * mon hs ∈ _
    rw [List.length_cons, ExteriorAlgebra.exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ih

theorem mon_eq_multi {A : Type} (hs : List A) :
    mon hs = ExteriorAlgebra.ιMulti Complex hs.length
      (fun i => Finsupp.single (hs.get i) (1 : Complex)) := by
  simp only [ExteriorAlgebra.ιMulti_apply]
  change (hs.map e).prod = (List.ofFn (fun i => e (hs.get i))).prod
  change (hs.map e).prod = (List.ofFn (e ∘ hs.get)).prod
  rw [← List.map_ofFn, List.ofFn_get]

theorem mon_eq_zero_of_repeat {A : Type} (hs : List A) (h : ¬hs.Nodup) : mon hs = 0 := by
  rw [mon_eq_multi]
  apply (ExteriorAlgebra.ιMulti Complex hs.length).map_eq_zero_of_not_injective
  intro hi
  apply h
  exact List.nodup_iff_injective_get.mpr (fun i j hij => hi (congrArg
    (fun a => Finsupp.single a (1 : Complex)) hij))

abbrev Increasing (A : Type) [LinearOrder A] (n : Nat) :=
  {hs : List A // hs.length = n ∧ hs.Pairwise (fun a b => a < b)}

theorem increasing_span {A : Type} [LinearOrder A] (n : Nat) :
    Submodule.span Complex (Set.range (fun b : Increasing A n => mon b.val)) =
      ExteriorAlgebra.exteriorPower Complex n (F A) := by
  have hs : Submodule.span Complex
      (Set.range (fun a : A => Finsupp.single a (1 : Complex))) = ⊤ := by
    simpa only [Finsupp.coe_basisSingleOne] using
      (Finsupp.basisSingleOne (R := Complex) (ι := A)).span_eq
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    rcases b with ⟨l, hl, hi⟩
    change mon l ∈ ExteriorAlgebra.exteriorPower Complex n (F A)
    subst n
    exact mon_mem l
  · rw [← exteriorPower.ιMulti_family_span_fixedDegree_of_span
      (n := n) Complex hs, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    let f : Fin n ↪o A := Set.powersetCard.ofFinEmbEquiv.symm s
    let b : Increasing A n := ⟨List.ofFn f, by simp,
      List.pairwise_ofFn.mpr (fun _ _ h => f.strictMono h)⟩
    apply Submodule.subset_span
    refine ⟨b, ?_⟩
    simp only [mon, b, List.map_ofFn, ExteriorAlgebra.ιMulti_family,
      ExteriorAlgebra.ιMulti_apply, Function.comp_apply, f]
    rfl

theorem quotient_increasing_span {A Q : Type} [LinearOrder A]
    [Ring Q] [Algebra Complex Q] (q : E A →ₐ[Complex] Q) (n : Nat) :
    Submodule.span Complex (Set.range (fun b : Increasing A n => q (mon b.val))) =
      Submodule.map q.toLinearMap (ExteriorAlgebra.exteriorPower Complex n (F A)) := by
  rw [← increasing_span n, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨mon b.val, ⟨b, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, rfl⟩

section OrderMeasure
variable (A : Type) [ord : LinearOrder A] [Finite A]
noncomputable def rank (a : A) : Nat := by
  classical
  letI := Fintype.ofFinite A
  exact (Finset.univ.filter (fun b : A => @LT.lt A ord.toLT b a)).card
noncomputable def weight (hs : List A) : Nat := (hs.map (rank A)).sum

theorem rank_strictMono : StrictMono (rank A) := by
  classical
  letI := Fintype.ofFinite A
  intro a b hab
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx).2 hab⟩
  · intro he
    have hm : a ∈ Finset.univ.filter (fun x : A => x < b) := by simp [hab]
    rw [← he] at hm
    exact (lt_irrefl a) (Finset.mem_filter.mp hm).2
end OrderMeasure

/-- A geometry-free formulation of the remaining missing lemma, with every
hypothesis explicit. Only one boundary relation is needed. This is a proposition
being defined, not a theorem being asserted. It even applies to a singleton c:
then its boundary is 1, so the quotient is zero. -/
def BoundaryStraightening {A Q : Type} [LinearOrder A] [Finite A]
    [Ring Q] [Algebra Complex Q] (q : E A →ₐ[Complex] Q) : Prop :=
  ∀ (n : Nat) (b : Increasing A n) (c : Finset A) (hc : c.Nonempty),
    q (boundary (c.sort (fun x y => x ≤ y))) = 0 →
    c.erase (c.min' hc) ⊆ b.val.toFinset →
    q (mon b.val) ∈ Submodule.span Complex
      {x | ∃ b' : Increasing A n, weight A b'.val < weight A b.val ∧ q (mon b'.val) = x}

section Geometry
variable {V : Type} [AddCommGroup V] [Module Complex V] [FiniteDimensional Complex V]
variable (A : Set (Submodule Complex V))

def dependent (hs : List A) : Prop :=
  Module.finrank Complex (V ⧸ (iInf (fun i : Fin hs.length => (hs.get i).val))) < hs.length
noncomputable def I : TwoSidedIdeal (E A) := TwoSidedIdeal.span
  {x | ∃ hs : List A, dependent A hs ∧ boundary hs = x}
def rel (x y : E A) : Prop := x - y ∈ I A
abbrev OS := RingQuot (rel A)
noncomputable def π : E A →ₐ[Complex] OS A := RingQuot.mkAlgHom Complex (rel A)

theorem boundary_zero (hs : List A) (h : dependent A hs) : π A (boundary hs) = 0 := by
  have hi : boundary hs ∈ I A := TwoSidedIdeal.subset_span ⟨hs, h, rfl⟩
  have hr : rel A (boundary hs) 0 := by simpa only [rel, sub_zero] using hi
  change (RingQuot.mkAlgHom Complex (rel A)) (boundary hs) = 0
  simpa only [map_zero] using RingQuot.mkAlgHom_rel Complex hr

theorem boundary_context_zero (hs : List A) (h : dependent A hs) (u v : E A) :
    π A (u * boundary hs * v) = 0 := by
  simp only [map_mul, boundary_zero A hs h, mul_zero, zero_mul]

/-- Exact solve-for-one-summand equation, valid for every dependent list,
including lists with repeated entries. No replacement by a circuit-only ideal. -/
theorem boundary_solve (hs : List A) (h : dependent A hs) (j : Fin hs.length) :
    ((-1 : Complex) ^ j.val) • π A (mon (hs.eraseIdx j.val)) =
      -∑ i ∈ (Finset.univ : Finset (Fin hs.length)).erase j,
        ((-1 : Complex) ^ i.val) • π A (mon (hs.eraseIdx i.val)) := by
  have hz := boundary_zero A hs h
  change π A (∑ i : Fin hs.length,
    ((-1 : Complex) ^ i.val) • mon (hs.eraseIdx i.val)) = 0 at hz
  rw [map_sum] at hz
  simp only [map_smul] at hz
  have hj : j ∈ (Finset.univ : Finset (Fin hs.length)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hj] at hz
  exact eq_neg_of_add_eq_zero_left hz

def dependentSet (c : Finset A) : Prop :=
  Module.finrank Complex
    (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ c => H.val)))) < c.card

def circuit (c : Finset A) : Prop :=
  dependentSet A c ∧ ∀ t : Finset A, t ⊂ c → ¬dependentSet A t

theorem intersection_toFinset (hs : List A) :
    (iInf (fun i : Fin hs.length => (hs.get i).val)) =
    (iInf (fun H : A => iInf (fun _ : H ∈ hs.toFinset => H.val))) := by
  classical
  ext x
  simp only [Submodule.mem_iInf]
  constructor
  · intro h H hH
    obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_toFinset.mp hH)
    exact h i
  · intro h i
    exact h (hs.get i) (List.mem_toFinset.mpr (List.get_mem hs i))

theorem dependent_iff_toFinset (hs : List A) (h : hs.Nodup) :
    dependent A hs ↔ dependentSet A hs.toFinset := by
  classical
  unfold dependent dependentSet
  rw [intersection_toFinset A hs, List.toFinset_card_of_nodup h]

theorem not_dependentSet_empty : ¬dependentSet A ∅ := by
  change ¬ _ < 0
  exact Nat.not_lt_zero _

theorem not_dependentSet_singleton
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) (a : A) :
    ¬dependentSet A {a} := by
  classical
  have hi : (iInf (fun H : A => iInf (fun _ : H ∈ ({a} : Finset A) => H.val))) = a.val := by
    ext x
    simp
  unfold dependentSet
  rw [hi, hcodim a, Finset.card_singleton]
  exact Nat.lt_irrefl 1

variable [ord : LinearOrder A]
def NBC (n : Nat) :=
  {hs : List A // hs.length = n ∧ hs.Pairwise (fun H K => @LT.lt A ord.toLT H K) ∧
    ∀ (c : Finset A) (hc : c.Nonempty), circuit A c →
      ¬(c.erase (c.min' hc) ⊆ hs.toFinset)}

noncomputable def nbcSpan (n : Nat) : Submodule Complex (OS A) :=
  Submodule.span Complex (Set.range (fun b : NBC A n => π A (mon b.val)))

theorem nbcSpan_le (n : Nat) : nbcSpan A n ≤
    Submodule.map (π A).toLinearMap (ExteriorAlgebra.exteriorPower Complex n (F A)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact Submodule.mem_map.mpr ⟨mon b.val, by simpa only [b.prop.1] using mon_mem b.val, rfl⟩

theorem broken_nonempty
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    (c : Finset A) (hc : c.Nonempty) (hcir : circuit A c) :
    (c.erase (c.min' hc)).Nonempty := by
  classical
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  rcases (Finset.erase_eq_empty_iff c (c.min' hc)).mp he with h | h
  · exact hc.ne_empty h
  · exact not_dependentSet_singleton A hcodim (c.min' hc) (h ▸ hcir.1)

/-- Degree zero is unconditional and includes an empty arrangement. -/
theorem spanning_zero
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) :
    nbcSpan A 0 = Submodule.map (π A).toLinearMap
      (ExteriorAlgebra.exteriorPower Complex 0 (F A)) := by
  classical
  have hempty : ∀ (c : Finset A) (hc : c.Nonempty), circuit A c →
      ¬(c.erase (c.min' hc) ⊆ ([] : List A).toFinset) := by
    intro c hc hcir hsub
    obtain ⟨a, ha⟩ := broken_nonempty A hcodim c hc hcir
    simpa using hsub ha
  let b0 : NBC A 0 := ⟨[], rfl, by simp, hempty⟩
  apply le_antisymm (nbcSpan_le A 0)
  rw [← quotient_increasing_span (π A) 0, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  have hl : b.val = [] := List.length_eq_zero_iff.mp b.prop.1
  apply Submodule.subset_span
  exact ⟨b0, by simp only [hl]; rfl⟩

variable [Finite A]
/-- The precise remaining standalone obligation. Its proof must supply the circuit
boundary, list/finset bridges and strictly decreasing rank sum. This definition is
not asserted here. It is an explicit input to the next theorem, not an axiom. -/
def StraighteningStep : Prop := ∀ (n : Nat) (b : Increasing A n),
  (∃ (c : Finset A) (hc : c.Nonempty), circuit A c ∧
    c.erase (c.min' hc) ⊆ b.val.toFinset) →
  π A (mon b.val) ∈ Submodule.span Complex
    {x | ∃ b' : Increasing A n, weight A b'.val < weight A b.val ∧ π A (mon b'.val) = x}

/-- The geometry needed by the missing purely algebraic lemma is compiled:
sorting a circuit produces one of the dependent lists generating the exact ideal. -/
theorem circuit_sorted_boundary_zero (c : Finset A) (hc : circuit A c) :
    π A (boundary (c.sort (fun x y => @LE.le A ord.toLE x y))) = 0 := by
  classical
  apply boundary_zero A
  apply (dependent_iff_toFinset A _ (Finset.sort_nodup _ _)).mpr
  simpa only [Finset.sort_toFinset] using hc.1

theorem step_of_boundary_straightening (h : BoundaryStraightening (π A)) :
    StraighteningStep A := by
  intro n b hb
  obtain ⟨c, hc, hcir, hsub⟩ := hb
  apply h n b c hc (circuit_sorted_boundary_zero A c hcir)
  simpa only [Finset.subset_iff, Finset.mem_erase, List.mem_toFinset] using hsub

/-- Compiled well-founded-induction block. This is conditional only on the
explicitly unproved one-step algebraic lemma; it does not assume comparison. -/
theorem spanning_of_step (step : StraighteningStep A) (n : Nat) :
    nbcSpan A n = Submodule.map (π A).toLinearMap
      (ExteriorAlgebra.exteriorPower Complex n (F A)) := by
  classical
  have hmon : ∀ (k : Nat) (b : Increasing A n), weight A b.val = k →
      π A (mon b.val) ∈ nbcSpan A n := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hb
      by_cases hn : ∀ (c : Finset A) (hc : c.Nonempty), circuit A c →
          ¬(c.erase (c.min' hc) ⊆ b.val.toFinset)
      · exact Submodule.subset_span ⟨⟨b.val, b.prop.1, b.prop.2, hn⟩, rfl⟩
      · push Not at hn
        have hx := step n b hn
        apply (Submodule.span_le.mpr ?_) hx
        rintro _ ⟨b', hlt, rfl⟩
        exact ih (weight A b'.val) (by simpa only [hb] using hlt) b' rfl
  apply le_antisymm (nbcSpan_le A n)
  rw [← quotient_increasing_span (π A) n, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  exact hmon (weight A b.val) b rfl

theorem spanning_empty [IsEmpty A] (n : Nat) :
    nbcSpan A n = Submodule.map (π A).toLinearMap
      (ExteriorAlgebra.exteriorPower Complex n (F A)) := by
  apply spanning_of_step A _ n
  intro n b hb
  obtain ⟨c, hc, _⟩ := hb
  exact isEmptyElim hc.choose

/-- A local-have-block integration example. The missing lemma remains an
explicit input; no `sorry`, comparison, or new mathematical axiom is introduced. -/
theorem local_have_blocks (hstraighten : BoundaryStraightening (π A)) (n : Nat) :
    nbcSpan A n = Submodule.map (π A).toLinearMap
      (ExteriorAlgebra.exteriorPower Complex n (F A)) := by
  have degree_n_monomials_span := quotient_increasing_span (π A) n
  have boundary_relation : ∀ c : Finset A, circuit A c →
      π A (boundary (c.sort (fun x y => @LE.le A ord.toLE x y))) = 0 :=
    circuit_sorted_boundary_zero A
  have one_step : StraighteningStep A := by
    intro k b hb
    obtain ⟨c, hc, hcir, hsub⟩ := hb
    apply hstraighten k b c hc (boundary_relation c hcir)
    simpa only [Finset.subset_iff, Finset.mem_erase, List.mem_toFinset] using hsub
  have well_founded_spanning := spanning_of_step A one_step n
  exact well_founded_spanning

end Geometry
end NBCSupport
#print axioms NBCSupport.increasing_span
#print axioms NBCSupport.boundary_solve
#print axioms NBCSupport.spanning_of_step

#print axioms NBCSupport.dependent_iff_toFinset
#print axioms NBCSupport.mon_eq_zero_of_repeat
#print axioms NBCSupport.spanning_zero

#print axioms NBCSupport.rank_strictMono
#print axioms NBCSupport.circuit_sorted_boundary_zero
#print axioms NBCSupport.spanning_empty
#print axioms NBCSupport.local_have_blocks
