import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
/- DRIVER STATUS: a full proof is not supplied in this helper-request round.
The new declarations below compile with --trust=0 and the four configured imports.
Their checked axiom closure is [propext, Classical.choice, Quot.sound].
word_span_le proves the upper spanning inclusion for the accepted list indices.
independent_of_chosen supplies a checked directional transport to address the
previous independence conversion gap, using the given codimension hypotheses.
It preserves list values and the remaining NBC predicate exactly. It does not
provide a reverse adapter or the reverse spanning inclusion.

Reproduced interface diagnostic, with the four configured imports and unchanged
accepted endpoint, command from the configured research-insights project:
  lake env lean --trust=0 /tmp/lean-agent-tOAJmz/IndexDiagnostic.lean
Exit 1, IndexDiagnostic.lean:117:2:
  error: Type mismatch
    b
  has type
    writtenNBC V A n
  but is expected to have type
    helperNBC V A n
The failed diagnostic tests a definitional conversion only. The directional
propositional adapter proved below is fresh progress beyond that diagnostic.
PreservedAcceptedEndpoint.lean exits 0 (elaboration only, no theorem proved).
InheritedRelation.lean exits 0. The accepted endpoint and instance priorities
are unchanged. No translation review or literature-defect finding is made.

Helper tasks below request the remaining mathematical/integration work. The
proof field is null intentionally, and must not be compiled as Unit or as an
empty proof expression. No unfinished Lean declaration is included here.
-/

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