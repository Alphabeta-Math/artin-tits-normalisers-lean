import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
/- DRIVER STATUS: this is a helper-request round; proof is null, not an
empty Lean expression. No complete proof of the accepted conjunction is claimed.
Fresh progress: degree_zero_nbc_span proves the full degree-zero spanning equality
for the accepted written NBC indices. word_span_le handles the upper inclusion in
all degrees. independent_of_chosen is the previously supplied directional adapter.
The combined support compiles with --trust=0 and the four configured imports.

Concrete endpoint/interface compilation blocker reproduced unchanged:
  lake env lean --trust=0 /tmp/lean-agent-JLkfEY/IndexDiagnostic.lean
  /tmp/lean-agent-JLkfEY/IndexDiagnostic.lean:118:2: error: Type mismatch
    b
  has type
    writtenNBC V A n
  but is expected to have type
    helperNBC V A n
Exit code 1. This reports the retained definitional-conversion failure to the
driver; it is not a translation review. No endpoint or instance priority was
changed. The independent directional adapter below does not supply the reverse
spanning inclusion. Remaining work is explicitly dispatched in helpers.
The unchanged PreservedAcceptedEndpoint.lean elaborates separately; that check
is not a proof. No literature defect is asserted. -/

/- Alphabeta Math, Research insight 01, Numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
Step 2 motivates comparing logarithmic words with exterior degrees. Necessary
departure: this block proves only the degree-membership inclusion, directly in
the exterior algebra; it assumes no comparison, order adapter, or independence.
The reverse spanning inclusion and singular independence remain helper tasks.
No literature defect is asserted. -/
namespace ArrangementNBCPartial

theorem word_mem {A : Type} (hs : List A) :
    (hs.map (fun H => ExteriorAlgebra.ι Complex
      (Finsupp.single H (1 : Complex)))).prod ∈
      ExteriorAlgebra.exteriorPower Complex hs.length (A →₀ Complex) := by
  have h := ExteriorAlgebra.ιMulti_range Complex hs.length
    (show ExteriorAlgebra.ιMulti Complex hs.length
      (fun i => Finsupp.single (hs.get i) (1 : Complex)) ∈
      Set.range (ExteriorAlgebra.ιMulti Complex hs.length) from ⟨_, rfl⟩)
  have heq : ExteriorAlgebra.ιMulti Complex hs.length
      (fun i => Finsupp.single (hs.get i) (1 : Complex)) =
      (hs.map (fun H => ExteriorAlgebra.ι Complex
        (Finsupp.single H (1 : Complex)))).prod := by
    simp only [ExteriorAlgebra.ιMulti_apply]
    change (List.ofFn ((fun H => ExteriorAlgebra.ι Complex
      (Finsupp.single H (1 : Complex))) ∘ hs.get)).prod = _
    rw [← List.map_ofFn, List.ofFn_get]
  rwa [heq] at h

theorem word_span_le {A T Q : Type} [Ring Q] [Algebra Complex Q]
    (q : ExteriorAlgebra Complex (A →₀ Complex) →ₐ[Complex] Q)
    (n : Nat) (ls : T → List A) (hlen : ∀ t, (ls t).length = n) :
    Submodule.span Complex (Set.range (fun t => q
      ((ls t).map (fun H => ExteriorAlgebra.ι Complex
        (Finsupp.single H (1 : Complex)))).prod)) ≤
      Submodule.map q.toLinearMap
        (ExteriorAlgebra.exteriorPower Complex n (A →₀ Complex)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  refine ⟨_, ?_, rfl⟩
  change _ ∈ ExteriorAlgebra.exteriorPower Complex n (A →₀ Complex)
  simpa only [hlen t] using word_mem (ls t)

/- This adapter is directional. The codimension hypothesis is used explicitly;
it supplies no converse conversion for the spanning argument. -/
theorem pairwise_to_chosen (V : Type) [NormedAddCommGroup V]
    [NormedSpace Complex V] [FiniteDimensional Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A]
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    (hs : List A) (h : hs.Pairwise (fun H K : A => H < K)) :
    hs.Pairwise (fun H K : A => @LT.lt A ord.toLT H K) := by
  apply h.imp
  intro H K hHK
  change H.val < K.val at hHK
  -- The quotient dimension identities give equal dimensions for H and K.
  have hdH := H.val.finrank_quotient_add_finrank
  have hdK := K.val.finrank_quotient_add_finrank
  rw [hcodim H] at hdH
  rw [hcodim K] at hdK
  -- Inclusion between finite dimensional subspaces of equal dimension is equality.
  have heq : H.val = K.val := Submodule.eq_of_le_of_finrank_eq hHK.le (by omega)
  exact False.elim (hHK.ne heq)

noncomputable def ordered_list_embedding (V : Type) [NormedAddCommGroup V]
    [NormedSpace Complex V] [FiniteDimensional Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A]
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    (n : Nat) (P : List A → Prop) :
    {hs : List A // hs.length = n ∧ hs.Pairwise (fun H K : A => H < K) ∧ P hs} ↪
    {hs : List A // hs.length = n ∧
      hs.Pairwise (fun H K : A => @LT.lt A ord.toLT H K) ∧ P hs} where
  toFun b := ⟨b.val, b.property.1,
    pairwise_to_chosen V A hcodim b.val b.property.2.1, b.property.2.2⟩
  inj' := by
    intro b c h
    apply Subtype.ext
    exact congrArg (fun x : {hs : List A // hs.length = n ∧
      hs.Pairwise (fun H K : A => @LT.lt A ord.toLT H K) ∧ P hs} => x.val) h


theorem independent_of_chosen (V : Type) [NormedAddCommGroup V]
    [NormedSpace Complex V] [FiniteDimensional Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A]
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    (n : Nat) (P : List A → Prop) {Q : Type} [AddCommGroup Q] [Module Complex Q]
    (v : List A → Q)
    (hli : LinearIndependent Complex (fun b : {hs : List A // hs.length = n ∧
      hs.Pairwise (fun H K : A => @LT.lt A ord.toLT H K) ∧ P hs} => v b.val)) :
    LinearIndependent Complex (fun b : {hs : List A // hs.length = n ∧
      hs.Pairwise (fun H K : A => H < K) ∧ P hs} => v b.val) := by
  exact hli.comp (ordered_list_embedding V A hcodim n P)
    (ordered_list_embedding V A hcodim n P).injective

end ArrangementNBCPartial

/- Alphabeta Math, Research insight 01, Numbered argument 2,
D-os-definition and D-os-comparison, at
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions.
Departure from the comparison invoked there: verify the empty-word boundary
case directly. No comparison theorem or singular independence is assumed. -/
namespace ArrangementNBCPartial

theorem degree_zero_span {A Q : Type} [Ring Q] [Algebra Complex Q]
    (q : ExteriorAlgebra Complex (A →₀ Complex) →ₐ[Complex] Q)
    (R : A → A → Prop) (P : List A → Prop) (hempty : P []) :
    Submodule.span Complex (Set.range (fun b :
      {hs : List A // hs.length = 0 ∧ hs.Pairwise R ∧ P hs} =>
      q ((b.val.map (fun H => ExteriorAlgebra.ι Complex
        (Finsupp.single H (1 : Complex)))).prod))) =
    Submodule.map q.toLinearMap
      (ExteriorAlgebra.exteriorPower Complex 0 (A →₀ Complex)) := by
  have hrange : (Set.range (fun b :
      {hs : List A // hs.length = 0 ∧ hs.Pairwise R ∧ P hs} =>
      q ((b.val.map (fun H => ExteriorAlgebra.ι Complex
        (Finsupp.single H (1 : Complex)))).prod))) = {1} := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      have hb : b.val = [] := List.length_eq_zero_iff.mp b.property.1
      simp [hb]
    · intro hx
      have hx' : x = 1 := Set.mem_singleton_iff.mp hx
      subst x
      refine ⟨⟨[], rfl, by simp, hempty⟩, ?_⟩
      simp
  rw [hrange]
  change _ = Submodule.map q.toLinearMap (_ ^ (0 : Nat))
  rw [pow_zero, Submodule.map_one, Submodule.one_eq_span]

/- This proves admission of the empty word for the exact codimension-based
circuit predicate. The minimum is used only through its membership in c. -/
theorem empty_has_no_broken_circuit (V : Type) [NormedAddCommGroup V]
    [NormedSpace Complex V] [FiniteDimensional Complex V]
    (A : Set (Submodule Complex V)) [LinearOrder A]
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) :
    let dep := fun c : Finset A => Module.finrank Complex
      (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ c => H.val)))) < c.card
    ∀ (c : Finset A) (hc : c.Nonempty),
      (dep c ∧ ∀ t : Finset A, t ⊂ c → ¬ dep t) →
      ¬ (c.erase (c.min' hc) ⊆ ([] : List A).toFinset) := by
  classical
  dsimp only
  intro c hc hcir hsub
  have he : c.erase (c.min' hc) = ∅ := by
    exact Finset.subset_empty.mp (by simpa only [List.toFinset_nil] using hsub)
  have hs : c = {c.min' hc} := by
    rcases (Finset.erase_eq_empty_iff c (c.min' hc)).mp he with h | h
    · exact False.elim (hc.ne_empty h)
    · exact h
  have hi : (iInf (fun H : A =>
      iInf (fun _ : H ∈ ({c.min' hc} : Finset A) => H.val))) = (c.min' hc).val := by
    ext x
    simp
  have hd := hcir.1
  rw [hs, hi, hcodim, Finset.card_singleton] at hd
  exact (Nat.lt_irrefl 1) hd

/- The two preceding lemmas assemble directly at the degree-zero instance
of the accepted NBC subtype, without converting its Pairwise relation. -/
theorem degree_zero_nbc_span (V : Type) [NormedAddCommGroup V]
    [NormedSpace Complex V] [FiniteDimensional Complex V]
    (A : Set (Submodule Complex V)) [LinearOrder A]
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    {Q : Type} [Ring Q] [Algebra Complex Q]
    (q : ExteriorAlgebra Complex (A →₀ Complex) →ₐ[Complex] Q) :
    let dep := fun c : Finset A => Module.finrank Complex
      (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ c => H.val)))) < c.card
    let cir := fun c : Finset A => dep c ∧ ∀ t : Finset A, t ⊂ c → ¬ dep t
    let N := {hs : List A // hs.length = 0 ∧
      hs.Pairwise (fun H K : A => H < K) ∧
      ∀ (c : Finset A) (hc : c.Nonempty), cir c →
        ¬ (c.erase (c.min' hc) ⊆ hs.toFinset)}
    Submodule.span Complex (Set.range (fun b : N => q
      ((b.val.map (fun H => ExteriorAlgebra.ι Complex
        (Finsupp.single H (1 : Complex)))).prod))) =
    Submodule.map q.toLinearMap
      (ExteriorAlgebra.exteriorPower Complex 0 (A →₀ Complex)) := by
  dsimp only
  apply degree_zero_span
  exact empty_has_no_broken_circuit V A hcodim

end ArrangementNBCPartial

#print axioms ArrangementNBCPartial.word_mem
#print axioms ArrangementNBCPartial.word_span_le
#print axioms ArrangementNBCPartial.pairwise_to_chosen
#print axioms ArrangementNBCPartial.ordered_list_embedding
#print axioms ArrangementNBCPartial.independent_of_chosen
#print axioms ArrangementNBCPartial.degree_zero_span
#print axioms ArrangementNBCPartial.empty_has_no_broken_circuit
#print axioms ArrangementNBCPartial.degree_zero_nbc_span
