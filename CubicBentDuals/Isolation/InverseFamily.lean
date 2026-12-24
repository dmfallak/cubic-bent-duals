import CubicBentDuals.Isolation.NoLines

/-!
# Constancy in the three-bit inverse family
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

namespace InverseFamily
variable {X Y V : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  [AddCommGroup V] [Module 𝔽 V]

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]

theorem one_law {A B : End 𝔽 V} (h : (1+A)*(1+B) = 1) : A*B = A+B := by
  rw [add_mul,mul_add,one_mul,one_mul,mul_add,mul_one,← add_assoc,add_assoc 1 B A,
    add_assoc] at h
  have z := add_left_cancel (h.trans (add_zero 1).symm)
  exact (cancel _ _).mp z |>.symm.trans (add_comm _ _)

/-- The matrices themselves are constant. Neither the size nor even
finite dimensionality of the two spaces of slopes is required. -/
theorem lemma43 [Fintype X] [Fintype Y] (π : X ≃ Y) (size : finrank 𝔽 X = 3)
    (low : Floor (⇑π) 2) (e : X → V ≃ₗ[𝔽] W)
    (A : X →ₗ[𝔽] V →ₗ[𝔽] W) (B : Y →ₗ[𝔽] W →ₗ[𝔽] V)
    (left : ∀ x u, e x u = e 0 u + A x u)
    (right : ∀ x v, (e x).symm v = (e 0).symm v + B (π x + π 0) v) :
    ∀ x, e x = e 0 := by
  let P := π.trans (Equiv.addRight (π 0))
  have norm (x : X) : P x = π x + π 0 := rfl
  have zero : P 0 = 0 := ZModModule.add_self _
  let M : X →ₗ[𝔽] End 𝔽 V :=
    binaryLinear (fun x => (e 0).symm.toLinearMap.comp (A x)) (by intro x y; ext; simp)
  let N : Y →ₗ[𝔽] End 𝔽 V :=
    binaryLinear (fun y => (B y).comp (e 0).toLinearMap) (by intro x y; ext; simp)
  have f (x : X) (u : V) : (1 + M x) u = (e 0).symm (e x u) := by
    rw [left x u,map_add,LinearEquiv.symm_apply_apply]
    rfl
  have r (x : X) (u : V) : (1 + N (P x)) u = (e x).symm (e 0 u) := by
    rw [right x (e 0 u),LinearEquiv.symm_apply_apply]
    rfl
  have law (x : X) : Laws (M x) (N (P x)) := by
    constructor <;> apply one_law <;> ext u <;>
      simp only [End.mul_apply,f,r,LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_apply,End.one_apply]
  have card : Fintype.card Y = 8 := by
    rw [← Fintype.card_congr π,binary_card,size]
    decide
  intro x
  ext u
  have eq := f x u
  rw [all_zero card zero (no_lines π size low norm) M N law x,add_zero,End.one_apply] at eq
  exact ((e 0).symm_apply_eq.mp eq.symm)

end InverseFamily

end Cutoff
end CubicBentDuals
