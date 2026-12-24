import CubicBentDuals.Isolation.SliceIncidence

/-!
# Mixed shifts of a translated row
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

namespace Slice
variable (S : Slice G V) (Q : Quad G)
 (J : V ≃ₗ[𝔽] Dual 𝔽 V)
open Propagation

def mov (a : V) : Y →ₗ[𝔽] V where
  toFun t := J.symm ((J a).comp (S.N.comp ((Q.pol t).comp S.i)))
  map_add' x y := by rw [← map_add]; congr 1; ext; simp
  map_smul' c x := by simp only [RingHom.id_apply,← map_smul]; congr 1; ext; simp

theorem mov_apply (a : V) (t : Y) (z : V) :
    J (S.mov Q J a t) z = J a (S.N (Q.pol t (S.i z))) := by
  unfold mov
  simp

theorem restrict_mov (a z : V) :
    S.mov Q J a (S.i z) = S.ev Q J z a := rfl

theorem included (a : V) : S.E Q J a ≤ LinearMap.range (S.mov Q J a) := by
  rintro _ ⟨z,rfl⟩
  exact ⟨S.i z,rfl⟩

theorem change_q (t : Y) (a z : V) :
    S.q J t a z + S.q J t a 0 = S.q J 0 a z + S.q J 0 a 0 + J (S.mov Q J a t) z := by
  rw [S.mov_apply,q,q,q,q,← map_add,← map_add,← map_add,S.affine_change Q]

variable [Fintype V]

theorem shift (t : Y) (a v : V) :
    S.C J t a (S.mov Q J a t + v) = phase (S.q J t a 0 + S.q J 0 a 0) * S.C J 0 a v := by
  rw [C,C,expansion,expansion,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [← phase_add,map_add,LinearMap.add_apply]
  congr 1
  linear_combination S.change_q Q J t a z + ZModModule.add_self (J (S.mov Q J a t) z)
    - ZModModule.add_self (S.q J t a 0)

theorem shifted (t : Y) {a v : V} (hv : S.C J 0 a v ≠ 0) :
    S.C J t a (S.mov Q J a t + v) ≠ 0 := by
  rw [S.shift]
  exact mul_ne_zero (phase_ne_zero _) hv

end Slice

end Cutoff
end CubicBentDuals
