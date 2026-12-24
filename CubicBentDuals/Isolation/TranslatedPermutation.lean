import CubicBentDuals.Isolation.AffineExclusion

/-!
# The smaller permutations on the image of a derivative
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

def binaryLinear (f : X → Y) (h : ∀ x y, f (x+y) = f x + f y) : X →ₗ[𝔽] Y where
  toFun := f
  map_add' := h
  map_smul' c x := by
    have z : f 0 = 0 := by simpa [ZModModule.add_self] using h 0 0
    rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) c with rfl | rfl <;> simp [z]

structure Slice (G : Y → X) (V : Type*) [AddCommGroup V] [Module 𝔽 V] where
  b : Y
  N : X →ₗ[𝔽] V
  onto : Function.Surjective N
  i : V →ₗ[𝔽] Y
  inj : Function.Injective i
  reverse : ∀ t z, z + N (G (t+i z)) + N (G (t+b+i (z + N (G (t+i z))))) = z

def derivative (P : Quad F) (inv : Function.LeftInverse G F) (ret : Function.RightInverse G F)
    (h : X) : Slice G (LinearMap.range (P.pol h)) where
  b := F h + F 0
  N := (P.pol h).rangeRestrict
  onto := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)
  i := (LinearMap.range (P.pol h)).subtype
  inj := Submodule.subtype_injective _
  reverse t z := by
    let M := (P.pol h).rangeRestrict
    let x := G (t+z)
    have e : F (x+h) = t+(F h+F 0) + ((z: Y) + P.pol h x) := by
      have k := P.diff x h
      have eq : F x = t+z := ret _
      rw [eq] at k
      apply add_right_cancel (b := t+(z:Y))
      rw [k]
      abel_nf
      simp [two_smul,ZModModule.add_self]
    change z + M x + M (G (t+(F h+F 0) + ((z: Y) + P.pol h x))) = z
    rw [← e,inv,map_add,show M h = 0 from Subtype.ext (P.diag h),add_zero,add_assoc,
      ZModModule.add_self,add_zero]

namespace Slice
variable (S : Slice G V) (Q : Quad G)

def f (t : Y) (z : V) := z + S.N (G (t+S.i z))

theorem inv (t : Y) (z : V) : S.f (t+S.b) (S.f t z) = z := S.reverse t z

def perm (t : Y) : Equiv.Perm V where
  toFun := S.f t
  invFun := S.f (t+S.b)
  left_inv := S.inv t
  right_inv z := by simpa [add_assoc,ZModModule.add_self] using S.inv (t+S.b) z

def quad (t : Y) : Quad (S.f t) where
  pol := {
    toFun x := S.N.comp ((Q.pol (S.i x)).comp S.i)
    map_add' x y := by ext; simp
    map_smul' a x := by ext; simp }
  square a x y := by
    unfold f
    rw [face_add,face_id,zero_add,face_map (fun z => G (t+S.i z)) S.N]
    have eq : face (fun z => G (t+S.i z)) a x y = face G (t+S.i a) (S.i x) (S.i y) := by
      simp only [face,map_add,add_assoc]
    rw [eq,Q.square]
    rfl

theorem polar (t : Y) (x y : V) :
    (S.quad Q t).pol x y = S.N (Q.pol (S.i x) (S.i y)) := rfl

theorem affine_change (t : Y) (z : V) :
    S.f t z + S.f t 0 = S.f 0 z + S.f 0 0 + S.N (Q.pol t (S.i z)) := by
  have e := congrArg S.N (Q.square 0 t (S.i z))
  simp only [face,zero_add,map_add] at e
  simp only [f,map_zero,add_zero,zero_add,← e]
  abel_nf
  simp [two_smul,ZModModule.add_self]

end Slice

end Cutoff
end CubicBentDuals
