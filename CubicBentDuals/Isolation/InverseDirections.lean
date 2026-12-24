import CubicBentDuals.Isolation.InvariantSpaces

/-!
# Polarization and the two-step twist identity
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {S : Type*} [AddCommGroup S]
  {x u : S → Module.End 𝔽 V}

def alpha (x u : S → Module.End 𝔽 V) (s : S) := x s + u s

structure Directions (x u : S → Module.End 𝔽 V) : Prop where
  ax : ∀ s r, x (s+r) = x s + x r
  au : ∀ s r, u (s+r) = u s + u r
  inv : ∀ s, (1 + x s) * (1 + u s) = 1

theorem expand {a b p q : Module.End 𝔽 V} (inv : a * b = 1) (h : (a+p) * (b+q) = 1) :
    p * b = a * q + p * q := by
  rw [add_mul,mul_add,mul_add,inv,add_assoc] at h
  have e : a * q + (p * b + p * q) = 0 := by
    simpa using add_left_cancel (show 1 + (a * q + (p * b + p * q)) = 1 + 0 by simpa using h)
  apply cancel
  rw [← add_assoc,add_comm (p*b),add_assoc,e]

theorem polar {a b : Module.End 𝔽 V} (ax : ∀ s r, x (s+r) = x s + x r)
    (au : ∀ s r, u (s+r) = u s + u r)
    (ab : a * b = 1) (inv : ∀ s, (a + x s) * (b + u s) = 1) (s r : S) :
    x s * u r = x r * u s := by
  have h := expand ab (inv (s+r))
  rw [ax,au,add_mul,expand ab (inv s),expand ab (inv r),mul_add,add_mul,mul_add,mul_add] at h
  apply cancel
  apply add_left_cancel (a := a * u s + x s * u s + (a * u r + x r * u r))
  rw [add_zero]
  conv => rhs; rw [h]
  abel

namespace Directions
variable (h : Directions x u)
include h
theorem prod (s : S) : x s * u s = alpha x u s := by
  have e := expand (one_mul (1 : Module.End 𝔽 V)) (h.inv s)
  rw [one_mul,mul_one] at e
  rw [alpha,← add_left_cancel_iff (a := u s),← e,add_comm (x s),twice]

theorem pol (s r : S) : x s * u r = x r * u s :=
  polar h.ax h.au (one_mul _) h.inv s r

variable [Fintype V]

theorem flip : Directions u x := ⟨h.au,h.ax,fun s => flip_mul (h.inv s)⟩

theorem central (s r : S) : Commute (alpha x u s) (x r) := by
  change _ * _ = _ * _
  rw [← h.prod,mul_assoc,h.flip.pol,← mul_assoc,h.pol,mul_assoc,
    h.flip.prod,h.prod,alpha,alpha,add_comm (u s)]

theorem centU (s r : S) : Commute (alpha x u s) (u r) := by
  simpa only [alpha,add_comm (u s)] using h.flip.central s r

theorem centA (s r : S) : Commute (alpha x u s) (alpha x u r) :=
  (h.central s r).add_right (h.centU s r)

theorem bracket (s r : S) : x s * x r + x r * x s =
    alpha x u s * x r + alpha x u r * x s := by
  rw [alpha,alpha,add_mul,add_mul,add_add_add_comm (x s * x r),h.flip.pol,
    ZModModule.add_self,add_zero]

omit [Fintype V] in
theorem square (s : S) : x s * x s = x s * alpha x u s + alpha x u s := by
  rw [alpha,mul_add,h.prod,← show alpha x u s = x s + u s from rfl,
    add_assoc,ZModModule.add_self,add_zero]

theorem ker (s : S) (v : V) (k : x s v = 0) : u s v = 0 := by
  have q := LinearMap.congr_fun (flip_mul (h.inv s)) v
  simpa [k] using q

/-- The only extra identity needed from a retained twist. -/
theorem twist_cube [Module 𝔽 S] (T : S ≃ₗ[𝔽] S)
    (p : ∀ s r, x s * u (T r) = x r * u (T s)) (s : S) :
    let d := alpha x u s + alpha x u (T s)
    d * d * d = 0 := by
  let a := alpha x u
  have prod (r : S) : a (T r) * a (T r) = a r * a (T (T r)) ∧
      a (T r) * a r = a r * a (T (T r)) := by
    have e : a (T r) = x r * u (T (T r)) := (h.prod _).symm.trans (p (T r) r)
    have f : a (T r) = x (T (T r)) * u r := e.trans (h.pol _ _)
    constructor
    · conv => lhs; lhs; rw [f]
      rw [e,mul_assoc,← mul_assoc (u r),h.flip.prod,alpha,add_comm (u r)]
      change x _ * (a r * u _) = _
      rw [← mul_assoc,← (h.central _ _).eq,mul_assoc,h.prod]
    have e₁ : a (T r) * x r = a r * x (T (T r)) := by
      rw [f,mul_assoc,h.flip.prod,alpha,add_comm (u r)]
      exact (h.central _ _).symm.eq
    have e₂ : a (T r) * u r = a r * u (T (T r)) := by
      rw [(h.centU _ _).eq,show alpha x u (T r) = _ from e,← mul_assoc,h.flip.prod,alpha,add_comm (u r)]
      rfl
    exact (mul_add _ _ _).trans ((congrArg₂ (· + ·) e₁ e₂).trans (mul_add _ _ _).symm)
  have q (r : S) : a (T r) * (a r + a (T r)) = 0 := by
    rw [mul_add,(prod r).1,(prod r).2,ZModModule.add_self]
  have b := q s
  have c := prod (T.symm s)
  rw [T.apply_symm_apply] at c
  let d := a s + a (T s)
  change d * d * d = 0
  have w : d * d = a s * a s + a (T s) * a (T s) := by
    unfold d
    rw [add_mul,mul_add,mul_add,(h.centA s (T s)).eq,add_assoc,← add_assoc (a (T s) * a s),
      ZModModule.add_self,zero_add]
  have y : a (T.symm s) * d = 0 := by
    unfold d
    rw [mul_add,← c.2,(h.centA _ _).eq,ZModModule.add_self]
  rw [w,add_mul,c.1,(h.centA _ _).eq,mul_assoc,y,mul_zero,mul_assoc,
    show a (T s) * d = 0 from b,mul_zero,add_zero]
end Directions

end Isotropy
end CubicBentDuals
