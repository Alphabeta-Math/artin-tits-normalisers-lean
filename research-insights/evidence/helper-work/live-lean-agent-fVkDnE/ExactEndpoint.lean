import FiniteCWInterface

noncomputable section

/-- Exact scalar-extension subtask, with the missing supplier an explicit parameter. -/
theorem acceptedScalarSubtask
    (supplier : ScalarExtension.FiniteCWPairingSupplier) :
let simplices := fun (S : SSet.{0}) (n : ℕ) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : ℕ) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  LinearMap.ker (differential K S n);
let boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n));
let coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n);
let cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (cycles K S n) ⧸ (coboundaries K S n);
let classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.mkQ (coboundaries K S n);
let singular := fun (X : TopCat.{0}) => TopCat.toSSet.obj X;
(∀ X : TopCat.{0},
  (∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
    letI := cw;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv K X)) →
  (∃ extension : ∀ n : ℕ,
      TensorProduct ℚ ℂ (cohomology ℚ (singular X) n) ≃ₗ[ℂ]
        cohomology ℂ (singular X) n,
    ∀ (n : ℕ) (a : cycles ℚ (singular X) n),
      ∃ b : cycles ℂ (singular X) n,
        b.val = (fun s => (a.val s : ℂ)) ∧
        ∀ z : ℂ,
          extension n (TensorProduct.tmul ℚ z (classOf ℚ (singular X) n a)) =
            z • classOf ℂ (singular X) n b)) := by
  dsimp only
  intro X hX
  exact ScalarExtension.finiteCW_scalarExtension_of_supplier supplier X hX

#print axioms acceptedScalarSubtask
