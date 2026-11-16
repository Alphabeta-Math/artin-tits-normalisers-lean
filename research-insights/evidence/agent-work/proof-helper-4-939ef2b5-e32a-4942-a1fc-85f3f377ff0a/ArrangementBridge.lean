import NormalMatroidBridge
import NBCSupport

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ArrangementBridge
open Set
variable {V : Type} [NormedAddCommGroup V] [NormedSpace Complex V]
  [FiniteDimensional Complex V]
  (A : Set (Submodule Complex V)) [Finite A] [ord : LinearOrder A]
  (α : A → V →L[Complex] Complex)
  (hker : ∀ H : A, LinearMap.ker (α H).toLinearMap = H.val)

abbrev covector (H : A) : Module.Dual Complex V := (α H).toLinearMap
noncomputable abbrev M := NormalMatroidBridge.vectorMatroid (K := Complex) (covector A α)

include hker

-- This is the exact intersection convention of the accepted NBC endpoint.
lemma intersections (s : Finset A) :
    (⨅ i : s, LinearMap.ker (covector A α i)) =
      ⨅ H : A, ⨅ (_ : H ∈ s), H.val := by
  ext x
  simp only [Submodule.mem_iInf]
  constructor
  · intro hx H hH
    have hi := hx ⟨H, hH⟩
    simpa only [covector, hker] using hi
  · intro hx i
    simpa only [covector, hker] using hx i.val i.property

lemma dependent_iff (s : Finset A) :
    NBCSupport.dependentSet A s ↔ ¬ (M A α).Indep (s : Set A) := by
  rw [NormalMatroidBridge.codimension_dependence (covector A α) s,
    intersections A α hker s]
  rfl

lemma circuit_iff (c : Finset A) :
    NBCSupport.circuit A c ↔ (M A α).IsCircuit (c : Set A) := by
  classical
  rw [NormalMatroidBridge.circuit_iff]
  constructor
  · rintro ⟨hc, hmin⟩
    refine ⟨(dependent_iff A α hker c).mp hc, ?_⟩
    intro t ht
    by_contra hind
    exact hmin t ht ((dependent_iff A α hker t).mpr hind)
  · rintro ⟨hc, hmin⟩
    refine ⟨(dependent_iff A α hker c).mpr hc, ?_⟩
    intro t ht hd
    exact (dependent_iff A α hker t).mp hd (hmin t ht)

-- Argument 2 needs the actual codimension-defined NBC lists, rather than
-- assuming a circuit interpretation. The preceding lemmas justify that input.
lemma noBroken (n : Nat) (b : NBCSupport.NBC A n) :
    NBCFlagSeparation.NoBroken (M A α) (b.val.toFinset : Set A) := by
  classical
  intro C hC e he hmin hsub
  let c := (Set.toFinite C).toFinset
  have hcC : (c : Set A) = C := by simp [c]
  have hec : e ∈ c := by simpa only [← hcC, Finset.mem_coe] using he
  have hc : c.Nonempty := ⟨e, hec⟩
  have hceq : c.min' hc = e := by
    apply @le_antisymm A ord.toPartialOrder _ _ (Finset.min'_le c e hec)
    apply hmin
    rw [← hcC]
    exact c.min'_mem hc
  have hcir : NBCSupport.circuit A c :=
    (circuit_iff A α hker c).mpr (by simpa only [hcC] using hC)
  apply b.property.2.2 c hc hcir
  intro H hH
  have hmem : H ∈ c ∧ H ≠ e := by
    simpa only [Finset.mem_erase, hceq, ne_eq, and_comm] using hH
  exact hsub ⟨by simpa only [← hcC, Finset.mem_coe] using hmem.1,
    by simpa only [Set.mem_singleton_iff] using hmem.2⟩

#print axioms dependent_iff
#print axioms circuit_iff
#print axioms noBroken
end ArrangementBridge
