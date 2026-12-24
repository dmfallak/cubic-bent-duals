import CubicBentDuals.Isolation.InverseDirections

/-!
# The common kernel of all retained twist differences
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {S : Type*} [AddCommGroup S]
  {x u : S → Module.End 𝔽 V}

variable {ι : Type*}

def joint (A : ι → Module.End 𝔽 V) := ⨅ i, LinearMap.ker (A i)

theorem mem_joint (A : ι → Module.End 𝔽 V) (v : V) : v ∈ joint A ↔ ∀ i, A i v = 0 := by
  simp [joint,Submodule.mem_iInf]

namespace Directions
variable [Fintype V] (h : Directions x u)
include h

theorem stable_joint (d : ι → S) (r : S) : Stable (x r) (joint (fun i => x (d i))) := by
  let K := joint (fun i => x (d i))
  have hu : Stable (u r) K := by
    intro v hv
    rw [mem_joint] at hv ⊢
    intro i
    rw [← Module.End.mul_apply,h.pol,Module.End.mul_apply,h.ker _ _ (hv i),map_zero]
  have hx := (stable_one.add hu).inverse (h.inv r)
  simpa only [twice] using stable_one.add hx

theorem stable_outer (d : ι → S) (T : S → S) {a b : Module.End 𝔽 V} (ab : a*b = 1)
    (inv : ∀ s, (a+x s) * (b+u (T s)) = 1)
    (closed : ∀ v, (∀ i, x (d i) v = 0) → ∀ i, x (T (d i)) v = 0) :
    Stable a (joint (fun i => x (d i))) := by
  apply Stable.inverse _ ab
  intro v hv
  rw [mem_joint] at hv ⊢
  intro i
  have e := LinearMap.congr_fun (expand ab (inv (d i))) v
  simpa [h.ker _ _ (closed v hv i)] using e

/-- Remove the twists simultaneously. First kill their central differences,
then use the square-zero maps on that invariant space. -/
theorem twist_kernel [Module 𝔽 S] (T : ι → S ≃ₗ[𝔽] S)
    (p : ∀ i s r, x s * u (T i r) = x r * u (T i s)) (nt : (⊤ : Submodule 𝔽 V) ≠ ⊥) :
    joint (fun z : ι × S => x (z.2 + T z.1 z.2)) ≠ ⊥ := by
  let d := fun z : ι × S => z.2 + T z.1 z.2
  let A := fun z => alpha x u (d z)
  have nil (z : ι × S) : A z * A z * A z = 0 := by
    have e : A z = alpha x u z.2 + alpha x u (T z.1 z.2) := by
      unfold A d alpha
      rw [h.ax,h.au,add_add_add_comm]
    rw [e]
    exact h.twist_cube _ (p z.1) _
  obtain ⟨v,_,nv,k⟩ := common_zero A nt (fun _ _ _ => mem_top)
    (fun i j w _ => LinearMap.congr_fun (h.centA (d i) (d j)).eq w)
    (fun i w _ => LinearMap.congr_fun (nil i) w)
  have ne : joint A ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_,(mem_joint A v).mpr k,nv⟩
  have st : ClosedFor (fun i => x (d i)) (joint A) := by
    intro i w hw
    rw [mem_joint] at hw ⊢
    intro j
    rw [← Module.End.mul_apply,(h.central _ _).eq,Module.End.mul_apply,
      show alpha x u (d j) w = 0 from hw j,map_zero]
  have zero (i j : ι × S) (w : V) (hw : w ∈ joint A) : alpha x u (d i) (x (d j) w) = 0 :=
    (mem_joint _ _).mp (st j hw) i
  have sq (i : ι × S) (w : V) (hw : w ∈ joint A) : x (d i) (x (d i) w) = 0 := by
    rw [← Module.End.mul_apply,h.square,LinearMap.add_apply,Module.End.mul_apply,
      show alpha x u (d i) w = 0 from (mem_joint _ _).mp hw i,map_zero,zero_add]
  have comm (i j : ι × S) (w : V) (hw : w ∈ joint A) :
      x (d i) (x (d j) w) = x (d j) (x (d i) w) := by
    apply cancel
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← LinearMap.add_apply,h.bracket,
      LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,zero _ _ _ hw,zero _ _ _ hw,add_zero]
  obtain ⟨w,_,nw,kw⟩ := common_zero (fun i => x (d i)) ne st comm
    (fun i w hw => sq i _ (st i hw))
  exact (Submodule.ne_bot_iff _).mpr ⟨_,(mem_joint _ _).mpr kw,nw⟩

end Directions

end Isotropy
end CubicBentDuals
