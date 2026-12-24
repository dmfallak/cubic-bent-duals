import CubicBentDuals.Isolation.InverseFamily

/-!
# Inverse families between two fixed subspaces
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

namespace InverseFamily
variable {X Y V : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  [AddCommGroup V] [Module 𝔽 V]

variable [Fintype X] [Fintype Y]

def Acts (R S : Submodule 𝔽 V) (A B : End 𝔽 V) : Prop :=
  ∀ u ∈ R, A u ∈ S ∧ B (A u) = u

def restrict (R S : Submodule 𝔽 V) (F : X → End 𝔽 V)
    (h : ∀ x, ∀ u ∈ R, F x u ∈ S) (x : X) : R →ₗ[𝔽] S :=
  ((F x).comp R.subtype).codRestrict S fun u => h x _ u.property

def change (R S : Submodule 𝔽 V) (a : End 𝔽 V) (A : X →ₗ[𝔽] End 𝔽 V)
    (h : ∀ x, ∀ u ∈ R, (a+A x) u ∈ S) : X →ₗ[𝔽] R →ₗ[𝔽] S :=
  let L := restrict R S (fun x => a+A x) h
  binaryLinear (fun x => L x + L 0) (by
    intro x y
    ext u
    change (a+A (x+y)) u + (a+A 0) u =
      (a+A x) u + (a+A 0) u + ((a+A y) u + (a+A 0) u)
    simp only [map_zero,map_add,LinearMap.add_apply,LinearMap.zero_apply]
    abel_nf
    simp [two_smul,ZModModule.add_self]
    rw [show (4:ℤ) = 2+2 by norm_num,add_smul,two_smul,ZModModule.add_self])

theorem stable (π : X ≃ Y) (size : finrank 𝔽 X = 3) (low : Floor (⇑π) 2)
    (R S : Submodule 𝔽 V) (a b : End 𝔽 V) (A : X →ₗ[𝔽] End 𝔽 V) (B : Y →ₗ[𝔽] End 𝔽 V)
    (left : ∀ x, Acts R S (a+A x) (b+B (π x)))
    (right : ∀ x, Acts S R (b+B (π x)) (a+A x)) :
    ∀ u ∈ R, ∀ x, A x u = 0 := by
  have l (x : X) (u : V) (hu : u ∈ R) := (left x u hu).1
  have r (y : Y) (v : V) (hv : v ∈ S) : (b+B y) v ∈ R := by
    obtain ⟨x,rfl⟩ := π.surjective y
    exact (right x v hv).1
  let e (x : X) : R ≃ₗ[𝔽] S := {
    toLinearMap := restrict R S (fun x => a+A x) l x
    invFun := restrict S R (fun y => b+B y) r (π x)
    left_inv u := Subtype.ext (show (b+B (π x)) ((a+A x) u) = u from (left x u u.property).2)
    right_inv v := Subtype.ext (show (a+A x) ((b+B (π x)) v) = v from (right x v v.property).2) }
  have eq : ∀ x, e x = e 0 := by
    apply lemma43 π size low e (change R S a A l) (change S R b B r)
    · intro x u
      change e x u = e 0 u + (e x u + e 0 u)
      rw [add_comm _ (e 0 u),← add_assoc,ZModModule.add_self,zero_add]
    intro x v
    apply Subtype.ext
    change (b+B (π x)) v = (b+B (π 0)) v + ((b+B (π x+π 0)) v + (b+B 0) v)
    simp only [map_zero,map_add,LinearMap.add_apply,LinearMap.zero_apply]
    abel_nf
    simp [two_smul,ZModModule.add_self]
    rw [show (3:ℤ) = 2+1 by norm_num,add_smul,two_smul,ZModModule.add_self,one_smul,zero_add]
  intro u hu x
  have k : (a+A x) u = (a+A 0) u :=
    congrArg (fun f : R ≃ₗ[𝔽] S => (f ⟨u,hu⟩:V)) (eq x)
  simpa using k

end InverseFamily

end Cutoff
end CubicBentDuals
