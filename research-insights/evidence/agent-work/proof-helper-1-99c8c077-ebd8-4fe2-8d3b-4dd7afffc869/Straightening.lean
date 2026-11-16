import NBCSupport

/-!
Alphabeta Math, Research insight 01, numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
The cited argument motivates the OS quotient; the straightening algebra below is
additional, and uses no comparison or singular-independence hypothesis.
-/
namespace NBCSupport
open scoped BigOperators

@[simp] theorem mon_nil' {A : Type} : mon ([] : List A) = 1 := rfl
@[simp] theorem mon_cons' {A : Type} (a : A) (l : List A) :
    mon (a :: l) = e a * mon l := rfl
@[simp] theorem mon_append' {A : Type} (l t : List A) :
    mon (l ++ t) = mon l * mon t := by simp [mon, List.map_append, List.prod_append]

theorem mon_perm_sign {A : Type} {l t : List A} (h : l.Perm t) :
    mon l = mon t ∨ mon l = -mon t := by
  induction h with
  | nil => exact Or.inl rfl
  | cons a h ih =>
    rcases ih with ih | ih
    · exact Or.inl (by simp only [mon_cons', ih])
    · exact Or.inr (by simp only [mon_cons', ih, mul_neg])
  | swap a b l =>
    right
    have h := ExteriorAlgebra.ι_add_mul_swap (R := Complex)
      (Finsupp.single b (1 : Complex)) (Finsupp.single a (1 : Complex))
    have he : e b * e a = -(e a * e b) := eq_neg_of_add_eq_zero_left h
    simp only [mon_cons', ← mul_assoc, he, neg_mul]
  | trans h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inr (h₁.trans h₂)
    · exact Or.inr (by rw [h₁, h₂])
    · exact Or.inl (by rw [h₁, h₂, neg_neg])

theorem mon_perm_mem {A Q : Type} [Ring Q] [Algebra Complex Q]
    (q : E A →ₐ[Complex] Q) (S : Submodule Complex Q)
    {l t : List A} (h : l.Perm t) : q (mon l) ∈ S ↔ q (mon t) ∈ S := by
  rcases mon_perm_sign h with he | he
  · rw [he]
  · rw [he, map_neg, S.neg_mem_iff]

theorem weight_perm {A : Type} [LinearOrder A] [Finite A]
    {l t : List A} (h : l.Perm t) : weight A l = weight A t :=
  (h.map (rank A)).sum_eq

theorem smaller_word_mem {A Q : Type} [LinearOrder A] [Finite A]
    [Ring Q] [Algebra Complex Q] (q : E A →ₐ[Complex] Q)
    (n : Nat) (b : Increasing A n) (l : List A) (hl : l.length = n)
    (hw : weight A l < weight A b.val) :
    q (mon l) ∈ Submodule.span Complex
      {x | ∃ b' : Increasing A n, weight A b'.val < weight A b.val ∧ q (mon b'.val) = x} := by
  classical
  by_cases hd : l.Nodup
  · let s := l.toFinset.sort (· ≤ ·)
    have hp : l.Perm s := List.perm_of_nodup_nodup_toFinset_eq hd
      (Finset.sort_nodup _ _) (by simp [s])
    have hs : s.Pairwise (· < ·) := by
      exact ((Finset.pairwise_sort l.toFinset (· ≤ ·)).and
        (Finset.sort_nodup l.toFinset (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)
    let b' : Increasing A n := ⟨s, hp.length_eq.symm.trans hl, hs⟩
    apply (mon_perm_mem q _ hp).mpr
    apply Submodule.subset_span
    exact ⟨b', by simpa only [b', weight_perm hp] using hw, rfl⟩
  · rw [mon_eq_zero_of_repeat l hd, map_zero]
    exact Submodule.zero_mem _

theorem boundary_cons' {A : Type} (a : A) (l : List A) :
    boundary (a :: l) = mon l + ∑ i : Fin l.length,
      ((-1 : Complex) ^ (i.val + 1)) • mon (a :: l.eraseIdx i.val) := by
  unfold boundary
  rw [List.length_cons, Fin.sum_univ_succ]
  simp

/-- Geometry-free straightening for an arbitrary algebra map and one sorted
boundary relation. Repeated replacement words are handled by exterior alternation. -/
theorem boundary_straightening {A Q : Type} [LinearOrder A] [Finite A]
    [Ring Q] [Algebra Complex Q] (q : E A →ₐ[Complex] Q) :
    BoundaryStraightening q := by
  classical
  intro n b c hc hz hsub
  let a := c.min' hc
  let D := (c.erase a).sort (· ≤ ·)
  let T := (b.val.toFinset \ c.erase a).sort (· ≤ ·)
  let S : Submodule Complex Q := Submodule.span Complex
    {x | ∃ b' : Increasing A n, weight A b'.val < weight A b.val ∧ q (mon b'.val) = x}
  have hD : D.Nodup := Finset.sort_nodup _ _
  have hT : T.Nodup := Finset.sort_nodup _ _
  have hDT : (D ++ T).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hD, hT, ?_⟩
    intro x hx y hy he
    subst y
    have hx' : x ∈ c.erase a := by simpa [D] using hx
    have hy' : x ∈ b.val.toFinset \ c.erase a := by simpa [T] using hy
    exact (Finset.mem_sdiff.mp hy').2 hx'
  have hp : (D ++ T).Perm b.val := by
    apply List.perm_of_nodup_nodup_toFinset_eq hDT b.prop.2.nodup
    simpa only [List.toFinset_append, Finset.sort_toFinset, D, T] using
      (Finset.union_sdiff_of_subset hsub)
  have hlen : D.length + T.length = n := by
    simpa only [List.length_append, b.prop.1] using hp.length_eq
  have hweight : weight A D + weight A T = weight A b.val := by
    simpa only [weight, List.map_append, List.sum_append] using weight_perm hp
  have hsort : c.sort (· ≤ ·) = a :: D := by
    have hi : insert a (c.erase a) = c := Finset.insert_erase (c.min'_mem hc)
    rw [← hi]
    exact Finset.sort_insert (· ≤ ·)
      (fun x hx => c.min'_le x (Finset.mem_of_mem_erase hx)) (Finset.notMem_erase _ _)
  have hterm (i : Fin D.length) : q (mon ((a :: D.eraseIdx i.val) ++ T)) ∈ S := by
    have hi : i.val < D.length := i.isLt
    have hd : D[i.val] ∈ c.erase a := by
      have hm := List.getElem_mem hi
      simpa only [D, Finset.mem_sort] using hm
    have had : a < D[i.val] := lt_of_le_of_ne
      (c.min'_le _ (Finset.mem_of_mem_erase hd))
      (Finset.ne_of_mem_erase hd).symm
    have herase := List.length_eraseIdx_add_one hi
    have hw := weight_perm (List.getElem_cons_eraseIdx_perm hi)
    have hw' : rank A D[i.val] + weight A (D.eraseIdx i.val) = weight A D := by
      simpa only [weight, List.map_cons, List.sum_cons] using hw
    apply smaller_word_mem q n b _
    · simp only [List.length_append, List.length_cons]
      omega
    · have hr := rank_strictMono A had
      simp only [weight, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      change rank A a + weight A (D.eraseIdx i.val) + weight A T < weight A b.val
      omega
  have hrel : q (mon (D ++ T)) + ∑ i : Fin D.length,
      ((-1 : Complex) ^ (i.val + 1)) • q (mon ((a :: D.eraseIdx i.val) ++ T)) = 0 := by
    have hmul := congrArg (fun z : Q => z * q (mon T)) hz
    rw [hsort, boundary_cons', map_add, map_sum, add_mul, Finset.sum_mul] at hmul
    simpa only [map_smul, Algebra.smul_mul_assoc, ← map_mul, ← mon_append', zero_mul] using hmul
  have hlead : q (mon (D ++ T)) ∈ S := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    apply S.neg_mem
    exact S.sum_mem (fun i _ => S.smul_mem _ (hterm i))
  exact (mon_perm_mem q S hp).mp hlead

theorem algebraic_spanning {V : Type} [AddCommGroup V] [Module Complex V]
    [FiniteDimensional Complex V] (A : Set (Submodule Complex V))
    [LinearOrder A] [Finite A] (n : Nat) :
    nbcSpan A n = Submodule.map (π A).toLinearMap
      (ExteriorAlgebra.exteriorPower Complex n (F A)) := by
  exact local_have_blocks A (boundary_straightening (π A)) n

/-- Exactly the fully quantified proposition used by RemainingGoals.Straightening. -/
theorem straightening_goal :
    ∀ (A Q : Type) [LinearOrder A] [Finite A] [Ring Q] [Algebra Complex Q]
      (q : E A →ₐ[Complex] Q), BoundaryStraightening q := by
  intro A Q _ _ _ _ q
  exact boundary_straightening q

end NBCSupport

#print axioms NBCSupport.mon_perm_sign
#print axioms NBCSupport.smaller_word_mem
#print axioms NBCSupport.boundary_straightening
#print axioms NBCSupport.algebraic_spanning

#print axioms NBCSupport.straightening_goal
