import ArrangementBridge

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace NBCPairingMatrix
open Set
variable {V : Type} [NormedAddCommGroup V] [NormedSpace Complex V]
  [FiniteDimensional Complex V]
  (A : Set (Submodule Complex V)) [Finite A] [ord : LinearOrder A]

abbrev tuple (n : Nat) (b : NBCSupport.NBC A n) (i : Fin n) : A :=
  b.val.get ⟨i.val, by have h := b.property.1; omega⟩

lemma tuple_strictMono (n : Nat) (b : NBCSupport.NBC A n) :
    @StrictMono (Fin n) A inferInstance ord.toPreorder (tuple A n b) := by
  intro i j hij
  apply b.property.2.1.rel_get_of_lt
  exact hij

lemma tuple_range (n : Nat) (b : NBCSupport.NBC A n) :
    Set.range (tuple A n b) = (b.val.toFinset : Set A) := by
  classical
  ext x
  simp only [Set.mem_range, Finset.mem_coe, List.mem_toFinset, List.mem_iff_get]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.val, by have h := b.property.1; omega⟩, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨i.val, by have h := b.property.1; omega⟩, hi⟩

lemma range_injective (n : Nat) :
    Function.Injective (fun b : NBCSupport.NBC A n => Set.range (tuple A n b)) := by
  classical
  intro b c h
  apply Subtype.ext
  apply b.property.2.1.eq_of_mem_iff c.property.2.1
  intro x
  have hx := congrArg (fun s : Set A => x ∈ s) h
  simpa only [tuple_range, Finset.mem_coe, List.mem_toFinset] using Iff.of_eq hx

instance finiteNBC (n : Nat) : Finite (NBCSupport.NBC A n) :=
  Finite.of_injective (tuple A n) (fun _ _ h => range_injective A n (congrArg Set.range h))

-- The finite ordering is chosen by weight with an injective tie breaker.
-- This is proof-internal indexing, not an additional arrangement hypothesis.
noncomputable def weightedOrder {ι : Type} [Fintype ι] (w : ι → Nat) : LinearOrder ι :=
  LinearOrder.lift' (fun i => (toLex (w i, Fintype.equivFin ι i) : Nat ×ₗ Fin (Fintype.card ι)))
    (by
      intro i j h
      apply (Fintype.equivFin ι).injective
      exact congrArg (fun p : Nat ×ₗ Fin (Fintype.card ι) => (ofLex p).2) h)

lemma weightedOrder_monotone {ι : Type} [Fintype ι] (w : ι → Nat) :
    @Monotone ι Nat (weightedOrder w).toPreorder inferInstance w := by
  intro i j h
  change (toLex (w i, Fintype.equivFin ι i) : Nat ×ₗ Fin (Fintype.card ι)) ≤
    toLex (w j, Fintype.equivFin ι j) at h
  rcases Prod.Lex.le_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

-- Research insight 01, numbered argument 2 invokes the comparison. The
-- independent additional proof here verifies that its NBC flag matrix has
-- determinant +1 for the actual accepted list indices and codimension circuits.
-- This algebraic matrix computation makes no claim that singular cycles exist.
theorem determinant_one (α : A → V →L[Complex] Complex)
    (hker : ∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) (n : Nat) :
    letI := Fintype.ofFinite (NBCSupport.NBC A n)
    letI := Classical.decEq (NBCSupport.NBC A n)
    (Matrix.of (fun b c : NBCSupport.NBC A n =>
      (NBCFlagSeparation.flagMatrix (ArrangementBridge.M A α)
        (tuple A n b) (tuple A n c)).det)).det = 1 := by
  classical
  letI := Fintype.ofFinite (NBCSupport.NBC A n)
  let w : NBCSupport.NBC A n → Nat := fun b => ∑ i, NBCSupport.rank A (tuple A n b i)
  letI := weightedOrder w
  apply @NBCFlagSeparation.nbc_flag_det_eq_one A (NBCSupport.NBC A n) ord inferInstance
    (weightedOrder w) (Fintype.ofFinite _) (Classical.decEq _) (ArrangementBridge.M A α) n (tuple A n)
    (tuple_strictMono A n)
    (fun b => ?_) (fun _ => by simp [ArrangementBridge.M])
    (range_injective A n) (NBCSupport.rank A) (NBCSupport.rank_strictMono A)
    (weightedOrder_monotone w)
  rw [tuple_range]
  exact ArrangementBridge.noBroken A α hker n b

#print axioms finiteNBC
#print axioms determinant_one
end NBCPairingMatrix
