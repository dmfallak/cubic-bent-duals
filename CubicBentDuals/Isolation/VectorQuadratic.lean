import CubicBentDuals.Isolation.PencilCycle

/-!
# Vector-valued quadratics and scalar component ranks
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}

structure Quad (F : X → Y) where
  pol : X →ₗ[𝔽] X →ₗ[𝔽] Y
  square : ∀ a x y, face F a x y = pol x y

namespace Quad
variable (P : Quad F)

theorem sym (x y : X) : P.pol x y = P.pol y x := by
  rw [← P.square 0,← P.square 0,face,face,zero_add,zero_add,add_comm x y,
    add_right_comm _ (F x)]

theorem diag (x : X) : P.pol x x = 0 := by
  rw [← P.square 0,face,zero_add,ZModModule.add_self,add_assoc (F 0),ZModModule.add_self,
    add_zero,ZModModule.add_self]

theorem diff (x y : X) : F (x+y) + F x = F y + F 0 + P.pol y x := by
  rw [P.sym,← P.square 0,face,zero_add,zero_add]
  abel_nf
  simp [two_smul,ZModModule.add_self]

def component (c : Dual 𝔽 Y) : LinearMap.BilinForm 𝔽 X where
  toFun x := c.comp (P.pol x)
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

@[simp] theorem apply_component (c : Dual 𝔽 Y) (x y : X) :
    P.component c x y = c (P.pol x y) := rfl

def Lower (d : ℕ) := ∀ c : Dual 𝔽 Y, c ≠ 0 → d ≤ finrank 𝔽 (LinearMap.range (P.component c))

theorem significant {d : ℕ} (low : P.Lower d) (pos : 0 < d)
    {c : Dual 𝔽 Y} (nc : c ≠ 0) : ∃ x y, c (P.pol x y) ≠ 0 := by
  by_contra! all
  have z : P.component c = 0 := by ext; apply all
  have l := low c nc
  rw [z,LinearMap.range_zero,finrank_bot] at l
  omega

theorem no_plane [FiniteDimensional 𝔽 X] {d : ℕ} (low : P.Lower d) (high : 2 < d)
    {c : Dual 𝔽 Y} (nc : c ≠ 0) (k : Dual 𝔽 X)
    (kill : ∀ x ∈ LinearMap.ker k, ∀ y ∈ LinearMap.ker k, c (P.pol x y) = 0) : False := by
  have e := Propagation.isotropic_cost (P.component c) (LinearMap.ker k) kill
  have b := low _ nc
  have h := k.finrank_range_add_finrank_ker
  have v := Submodule.finrank_le (LinearMap.range k)
  rw [Module.finrank_self] at v
  omega

end Quad

end Cutoff
end CubicBentDuals
