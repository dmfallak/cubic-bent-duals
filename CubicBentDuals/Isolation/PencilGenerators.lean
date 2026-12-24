import CubicBentDuals.Isolation.TwistKernel
import CubicBentDuals.Isolation.CommutingSquares

/-!
# Commuting generators for an affine inverse pencil
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {S : Type*} [AddCommGroup S]
  {x u : S → Module.End 𝔽 V}

variable [Fintype V] {J : LinearMap.BilinForm 𝔽 V}

omit [Fintype V] in
theorem Adj.inverse {f g : Module.End 𝔽 V} (h : Adj J f) (i : f*g = 1) : Adj J g := by
  intro v w
  have e := h (g v) (g w)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,i,Module.End.one_apply,Module.End.one_apply] at e
  exact e.symm

namespace Directions

def delta (x u : S → Module.End 𝔽 V) (e s : S) := alpha x u e * x s + alpha x u s * x e
def generators (x u : S → Module.End 𝔽 V) (e : S) := Sum.elim (alpha x u) (delta x u e)

variable (h : Directions x u)
include h

omit [Fintype V] in
theorem adA (ad : ∀ s, Adj J (x s)) (s : S) : Adj J (alpha x u s) := by
  have i : Adj J 1 := fun _ _ => rfl
  have b := (i.add (ad s)).inverse (h.inv s)
  simpa only [twice,alpha] using (ad s).add (i.add b)

theorem centD (e s r : S) : Commute (alpha x u r) (delta x u e s) :=
  ((h.centA r e).mul_right (h.central r s)).add_right
    ((h.centA r s).mul_right (h.central r e))

theorem bracketD (e s r : S) : x r * delta x u e s + delta x u e s * x r =
    alpha x u r * delta x u e s := by
  unfold delta
  rw [mul_add,add_mul,add_add_add_comm,← mul_assoc,← (h.central e r).eq,
    ← mul_assoc (x r),← (h.central s r).eq]
  simp only [mul_assoc]
  rw [← mul_add,← mul_add (alpha x u s),h.bracket,h.bracket,
    mul_add,mul_add (alpha x u s),mul_add (alpha x u r),
    add_add_add_comm,← mul_assoc,← mul_assoc (alpha x u s),← mul_assoc (alpha x u e),
    ← mul_assoc (alpha x u s),(h.centA e s).eq,ZModModule.add_self,add_zero,
    (h.centA e r).eq,(h.centA s r).eq,mul_assoc,mul_assoc]

theorem commD (e s r : S) : Commute (delta x u e s) (delta x u e r) := by
  apply cancel
  let D := delta x u e r
  change (alpha x u e * x s + alpha x u s * x e) * D +
    D * (alpha x u e * x s + alpha x u s * x e) = 0
  rw [add_mul,mul_add,add_add_add_comm,← mul_assoc D,← (h.centD _ _ e).eq,
    ← mul_assoc D,← (h.centD _ _ s).eq]
  simp only [mul_assoc]
  rw [← mul_add,← mul_add (alpha x u s),h.bracketD,h.bracketD,
    ← mul_assoc,← mul_assoc (alpha x u s),(h.centA e s).eq,ZModModule.add_self]

theorem commG (e : S) (i j : S ⊕ S) : Commute (generators x u e i) (generators x u e j) := by
  rcases i with s|s <;> rcases j with r|r
  · exact h.centA s r
  · exact h.centD e r s
  · exact (h.centD e s r).symm
  exact h.commD e s r

theorem squareG (e r : S) (i : S ⊕ S) : Commute (generators x u e i ^ 2) (x r) := by
  rcases i with s|s
  · exact (h.central s r).pow_left 2
  let D := delta x u e s
  change Commute (D ^ 2) (x r)
  symm
  apply cancel
  have z := h.bracketD e s r
  calc
    x r * D ^ 2 + D ^ 2 * x r =
        (x r * D + D * x r) * D + D * (x r * D + D * x r) := by
      rw [sq,add_mul,mul_add,mul_assoc,mul_assoc,mul_assoc,add_assoc,← add_assoc (D * (x r * D)),
        ZModModule.add_self,zero_add]
    _ = 0 := by rw [z,← mul_assoc D,← (h.centD _ _ _).eq,mul_assoc,ZModModule.add_self]

theorem adG (ad : ∀ s, Adj J (x s)) (e : S) (i : S ⊕ S) :
    Adj J (generators x u e i) := by
  rcases i with s|s
  · exact h.adA ad s
  exact ((h.adA ad e).mul (ad s) (h.central e s)).add
    ((h.adA ad s).mul (ad e) (h.central s e))

end Directions

end Isotropy
end CubicBentDuals
