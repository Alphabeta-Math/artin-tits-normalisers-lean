import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem cochainPull : (let simplices := fun (S : SSet.{0}) (n : Nat) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : Nat) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  LinearMap.ker (differential K S n);
let boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n));
let coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n);
let cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  (cycles K S n) ⧸ (coboundaries K S n);
let classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  Submodule.mkQ (coboundaries K S n);
let groupNerve := fun (G : Type) [Group G] =>
  CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G));
let singular := fun (B : TopCat.{0}) => TopCat.toSSet.obj B;
let pull := fun {S T : SSet.{0}} (k : CategoryTheory.NatTrans S T)
  (n : Nat) (u : cochains Rat T n) =>
  fun s : simplices S n => u (k.app (Opposite.op (SimplexCategory.mk n)) s);
∀ {S T : SSet.{0}} (k : CategoryTheory.NatTrans S T) (n : Nat),
    ∃ comparison : cohomology Rat T n →ₗ[Rat] cohomology Rat S n,
      ∀ u : cycles Rat T n,
        ∃ v : cycles Rat S n,
          v.val = pull k n u.val ∧
          comparison (classOf Rat T n u) = classOf Rat S n v) := by
  classical
  intro simplices cochains differential cycles boundaries coboundaries cohomology classOf
    groupNerve singular pull
  -- Research insight 01, numbered step 1: comparison must be induced by the
  -- displayed simplicial map. This local algebra applies to any such map.
  let P : ∀ {S T : SSet.{0}}, CategoryTheory.NatTrans S T → (n : Nat) →
      cochains Rat T n →ₗ[Rat] cochains Rat S n := fun k n =>
    { toFun := pull k n
      map_add' := by intro u v; rfl
      map_smul' := by intro a u; rfl }
  have comm : ∀ {S T : SSet.{0}} (k : CategoryTheory.NatTrans S T)
      (n : Nat) (u : cochains Rat T n),
      differential Rat S n (P k n u) = P k (n + 1) (differential Rat T n u) := by
    intro S T k n u
    funext s
    change (∑ i : Fin (n + 2), (-1 : Rat)^i.val *
      u (k.app _ (S.map (Opposite.op (SimplexCategory.δ i)) s))) =
      ∑ i : Fin (n + 2), (-1 : Rat)^i.val *
      u (T.map (Opposite.op (SimplexCategory.δ i)) (k.app _ s))
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    exact CategoryTheory.congr_fun (k.naturality (Opposite.op (SimplexCategory.δ i))) s
  intro S T k n
  let Z : cycles Rat T n →ₗ[Rat] cycles Rat S n :=
    (P k n).restrict (fun u hu => by
      change differential Rat S n (P k n u) = 0
      rw [comm]
      change differential Rat T n u = 0 at hu
      rw [hu, map_zero])
  have hb : ∀ m (u : cochains Rat T m), u ∈ boundaries Rat T m →
      P k m u ∈ boundaries Rat S m := by
    intro m u hu
    cases m with
    | zero =>
      change u ∈ (⊥ : Submodule Rat (cochains Rat T 0)) at hu
      change P k 0 u ∈ (⊥ : Submodule Rat (cochains Rat S 0))
      have hu0 : u = 0 := hu
      rw [hu0, map_zero]
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨v, hv⟩ := hu
      exact ⟨P k m v, by rw [comm, hv]⟩
  have hc : coboundaries Rat T n ≤ Submodule.comap Z (coboundaries Rat S n) := by
    intro u hu
    exact hb n u.val hu
  let Q := (coboundaries Rat T n).mapQ (coboundaries Rat S n) Z hc
  refine ⟨Q, ?_⟩
  intro u
  exact ⟨Z u, rfl, rfl⟩

#print axioms cochainPull
