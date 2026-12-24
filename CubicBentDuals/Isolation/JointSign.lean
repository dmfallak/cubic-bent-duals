import CubicBentDuals.Isolation.JointShift

/-!
# Cancellation of the two signs at a joint shift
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

variable [Fintype V] {v w a x : V} {t : Y}

theorem diagonal_shift (hx : S.mov Q J v (S.i x) = S.mov Q J v t) :
    S.C J t v a = phase (S.q J t v x + S.q J 0 v 0 + J a x) * S.C J 0 v a := by
  have eq : S.T Q J v x = J (S.mov Q J v t) := by rw [← hx,S.restrict_mov,S.ev_apply]
  have e := S.shift Q J t v (a + S.mov Q J v t)
  rw [add_comm a,← add_assoc,ZModModule.add_self,zero_add,add_comm _ a] at e
  have step : S.C J 0 v (a+S.mov Q J v t) =
      phase (S.q J 0 v x + S.q J 0 v 0 + J a x) * S.C J 0 v a :=
    image_shift J _ (S.ts Q J v) _ (S.quadratic Q J 0 v) x a _ eq
  have d := S.change_q Q J t v x
  rw [← eq,S.td,add_zero] at d
  rw [e,step,← mul_assoc,← phase_add]
  congr 2
  linear_combination -d + ZModModule.add_self (S.q J t v 0)

def ratio (a v c : V) (t : Y) :=
  S.q J (t+S.b) a c + S.q J (t+S.b) a 0 + J v c

theorem opposite (c : V) (hc : S.T Q J a c = J (v+w)) (t : Y) :
    S.C J t w a = phase (S.ratio J a v c t) * S.C J t v a := by
  rw [S.transpose,S.transpose J t v a]
  have e := image_shift J _ (S.ts Q J a) _ (S.quadratic Q J (t+S.b) a) c v _ hc
  rw [← add_assoc,ZModModule.add_self,zero_add] at e
  exact e

omit [Fintype V] in
theorem ratio_change (a v c : V) (t : Y) :
    S.ratio J a v c t + S.ratio J a v c 0 = J (S.mov Q J a t) c := by
  rw [ratio,ratio,zero_add,S.change_q Q J,S.change_q Q J S.b,map_add (S.mov Q J a),
    map_add,LinearMap.add_apply]
  abel_nf
  simp [two_smul,ZModModule.add_self]

theorem signs (hv : S.C J 0 v a ≠ 0) {c : V} (hc : S.T Q J a c = J (v+w))
    (h : S.mov Q J v (S.i x) = S.mov Q J v t)
    (k : S.mov Q J w (S.i x) = S.mov Q J w t) :
    S.q J t (v+w) x + S.q J 0 (v+w) 0 = J (S.mov Q J a t) c := by
  have e := S.opposite Q J c hc t
  rw [S.diagonal_shift Q J k,S.opposite Q J c hc 0,S.diagonal_shift Q J h,
    ← mul_assoc,← mul_assoc,← phase_add,← phase_add] at e
  have p := phase_inj (mul_right_cancel₀ hv e)
  rw [← S.ratio_change Q J a v c t,q,q,map_add,LinearMap.add_apply,LinearMap.add_apply]
  unfold q at p
  linear_combination p + ZModModule.add_self (J v (S.f t x)) +
    ZModModule.add_self (J v (S.f 0 0)) - ZModModule.add_self (S.ratio J a v c 0)

end Slice

end Cutoff
end CubicBentDuals
