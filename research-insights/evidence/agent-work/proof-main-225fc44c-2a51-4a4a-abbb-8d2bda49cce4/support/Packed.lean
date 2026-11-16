import Integrated

namespace Packed
open scoped unitInterval
universe u

def Cylinder {Y : Type u} [TopologicalSpace Y] {a₀ a₁ : Y}
    (c₀ : Path a₀ a₀) (c₁ : Path a₁ a₁) :=
  { H : C(unitInterval × unitInterval, Y) //
    (∀ t, H (0, t) = c₀ t) ∧ (∀ t, H (1, t) = c₁ t) ∧
      (∀ s, H (s, 0) = H (s, 1)) }
namespace Cylinder
variable {Y : Type u} [TopologicalSpace Y] {a₀ a₁ : Y}
    {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁}
def mk (H : C(unitInterval × unitInterval, Y))
    (start : ∀ t, H (0, t) = c₀ t) (finish : ∀ t, H (1, t) = c₁ t)
    (seam : ∀ s, H (s, 0) = H (s, 1)) : Cylinder c₀ c₁ := ⟨H, start, finish, seam⟩
def H (C : Cylinder c₀ c₁) : C(unitInterval × unitInterval, Y) := C.val
def start (C : Cylinder c₀ c₁) : ∀ t, C.H (0, t) = c₀ t := C.property.1
def finish (C : Cylinder c₀ c₁) : ∀ t, C.H (1, t) = c₁ t := C.property.2.1
def seam (C : Cylinder c₀ c₁) : ∀ s, C.H (s, 0) = C.H (s, 1) := C.property.2.2
end Cylinder

def Anchored (q : ℂ) :=
  { F : C(unitInterval × ℂ, ℂ) //
    (∀ s, F (s, 0) = q) ∧ (∀ s v, v ≠ 0 → F (s, v) ≠ q) ∧
      (∀ v, F (1, v) = q + v) }
namespace Anchored
variable {q : ℂ}
def mk (F : C(unitInterval × ℂ, ℂ))
    (center : ∀ s, F (s, 0) = q) (avoids : ∀ s v, v ≠ 0 → F (s, v) ≠ q)
    (finish : ∀ v, F (1, v) = q + v) : Anchored q := ⟨F, center, avoids, finish⟩
def F (A : Anchored q) : C(unitInterval × ℂ, ℂ) := A.val
def center (A : Anchored q) : ∀ s, A.F (s, 0) = q := A.property.1
def avoids (A : Anchored q) : ∀ s v, v ≠ 0 → A.F (s, v) ≠ q := A.property.2.1
def finish (A : Anchored q) : ∀ v, A.F (1, v) = q + v := A.property.2.2
end Anchored
end Packed

#print Meridian.Cylinder.mk
#print Packed.Cylinder.mk
#print Meridian.Anchored.mk
#print Packed.Anchored.mk
