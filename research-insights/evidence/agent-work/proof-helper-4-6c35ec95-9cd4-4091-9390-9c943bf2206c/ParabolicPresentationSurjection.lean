import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

/-!
The presentation-surjection part of the parabolic application in Alphabeta
`lem-cg-positive-radical-and-affine-gram-exclusions`, Proof 4.1 (Facts F9–F10).
Only a surjection from the restricted presentation is needed to transfer
finiteness to the actual generated subgroup.
-/

namespace ResearchProofs.ParabolicPresentation

universe u
variable {S : Type u} (M : CoxeterMatrix S) (T : Set S)

/-- The principal restriction of the Coxeter matrix to the subtype `T`. -/
def restrictedMatrix : CoxeterMatrix T where
  M i j := M i.val j.val
  isSymm := M.isSymm.submatrix Subtype.val
  diagonal i := M.diagonal i.val
  off_diagonal i j hij := M.off_diagonal i.val j.val (fun h => hij (Subtype.ext h))

/-- Each selected generator, as an element of the actual generated subgroup. -/
def parabolicGenerator (i : T) : ArtinNormalisers.Artin.coxeterParabolic M T :=
  ⟨M.simple i.val, Subgroup.subset_closure ⟨i.val, i.property, rfl⟩⟩

theorem parabolicGenerator_relations :
    (restrictedMatrix M T).IsLiftable (parabolicGenerator M T) := by
  intro i j
  apply Subtype.ext
  change (M.simple i.val * M.simple j.val) ^ M i.val j.val = 1
  exact M.toCoxeterSystem.simple_mul_simple_pow i.val j.val

/-- The homomorphism induced by the restricted Coxeter presentation. -/
noncomputable def q :
    (restrictedMatrix M T).Group →* ArtinNormalisers.Artin.coxeterParabolic M T :=
  (restrictedMatrix M T).toCoxeterSystem.lift
    ⟨parabolicGenerator M T, parabolicGenerator_relations M T⟩

@[simp] theorem q_simple (i : T) :
    q M T ((restrictedMatrix M T).simple i) = parabolicGenerator M T i := by
  exact (restrictedMatrix M T).toCoxeterSystem.lift_apply_simple
    (parabolicGenerator_relations M T) i

@[simp] theorem q_simple_val (i : T) :
    (q M T ((restrictedMatrix M T).simple i)).val = M.simple i.val := by
  rw [q_simple]
  rfl

/-- Explicit induction lifting an ambient word all of whose letters lie in `T`. -/
theorem word_lift (w : List S) (hw : ∀ i ∈ w, i ∈ T) :
    ∃ x : (restrictedMatrix M T).Group,
      (q M T x).val = M.toCoxeterSystem.wordProd w := by
  induction w with
  | nil =>
      refine ⟨1, ?_⟩
      simp
  | cons i w ih =>
      have hi : i ∈ T := hw i (by simp)
      have htail : ∀ j ∈ w, j ∈ T := fun j hj => hw j (List.mem_cons_of_mem i hj)
      obtain ⟨x, hx⟩ := ih htail
      refine ⟨(restrictedMatrix M T).simple ⟨i, hi⟩ * x, ?_⟩
      rw [map_mul]
      change (q M T ((restrictedMatrix M T).simple ⟨i, hi⟩)).val *
        (q M T x).val = M.toCoxeterSystem.wordProd (i :: w)
      rw [q_simple_val, hx, CoxeterSystem.wordProd_cons]
      rfl

theorem q_surjective : Function.Surjective (q M T) := by
  intro y
  have hy : y.val ∈ M.toCoxeterSystem.parabolic T := y.property
  obtain ⟨w, hw, hprod⟩ :=
    M.toCoxeterSystem.exists_wordProd_eq_of_mem_parabolic hy
  obtain ⟨x, hx⟩ := word_lift M T w hw
  refine ⟨x, Subtype.ext ?_⟩
  exact hx.trans hprod

/-- Finiteness descends to the actual generated subgroup through `q`. -/
theorem finite_actual_parabolic [Finite (restrictedMatrix M T).Group] :
    Finite (ArtinNormalisers.Artin.coxeterParabolic M T) :=
  Finite.of_surjective (q M T) (q_surjective M T)

end ResearchProofs.ParabolicPresentation

#print axioms ResearchProofs.ParabolicPresentation.q_surjective
#print axioms ResearchProofs.ParabolicPresentation.finite_actual_parabolic
