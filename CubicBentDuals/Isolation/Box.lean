import CubicBentDuals.Isolation.ResidualCheck

/-!
# Coordinates after splitting a maximal isotropic space
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

variable {Y : Type*} [AddCommGroup Y] [Module 𝔽 Y]
  {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

namespace Box
variable (e : ((Y × Z) × V × Dual 𝔽 Z) ≃ₗ[𝔽] W)

def i := e.toLinearMap.comp ((0 : V →ₗ[𝔽] Y × Z).prod (LinearMap.id.prod 0))
def j := e.toLinearMap.comp ((LinearMap.id : Y × Z →ₗ[𝔽] Y × Z).prod 0)
def X := e.toLinearMap.comp ((0 : Dual 𝔽 Z →ₗ[𝔽] Y × Z).prod ((0 : Dual 𝔽 Z →ₗ[𝔽] V).prod LinearMap.id))
def z := (j e).comp (LinearMap.inr 𝔽 Y Z)
def π := (LinearMap.fst 𝔽 (Y × Z) (V × Dual 𝔽 Z)).comp e.symm.toLinearMap
def p := ((LinearMap.fst 𝔽 V (Dual 𝔽 Z)).comp (LinearMap.snd 𝔽 (Y × Z) _)).comp e.symm.toLinearMap

@[simp] theorem read (l : Y × Z) (v : V) (x : Dual 𝔽 Z) : π e (e (l,v,x)) = l := by
  simp [π]

@[simp] theorem value (l : Y × Z) (v : V) (x : Dual 𝔽 Z) : p e (e (l,v,x)) = v := by
  simp [p]

@[simp] theorem section_eq (l : Y × Z) : π e (j e l) = l := read _ _ 0 0
@[simp] theorem shift (t : Z) : π e (z e t) = (0,t) := section_eq _ _
@[simp] theorem no_shift (l : Y × Z) : p e (j e l) = 0 := value _ _ 0 0
@[simp] theorem no_shift_z (t : Z) : p e (z e t) = 0 := no_shift _ _

theorem assemble (l : Y × Z) (v : V) (x : Dual 𝔽 Z) :
    e (l,v,x) = j e l + i e v + X e x := by
  change e _ = e (l,0,0) + e (0,v,0) + e (0,0,x)
  rw [← map_add,← map_add]
  simp

theorem independent (v : V) (x : Dual 𝔽 Z) (h : i e v + X e x = 0) :
    v = 0 ∧ x = 0 := by
  have E : e (0,v,x) = 0 := by rw [assemble,map_zero,zero_add,h]
  simpa using e.injective (E.trans (map_zero e).symm)

variable (h : Cubic F U) (l : Y → Z)
  (form : ∀ (r : Y × Z) v x, F (e (r,v,x)) = x (r.2 + l r.1) + F (e (r,v,0)))
include form

theorem evalX (x : Dual 𝔽 Z) (w : W) :
    diff F (X e x) w = x ((π e w).2 + l (π e w).1) := by
  obtain ⟨⟨r,v,a⟩,rfl⟩ := e.surjective w
  have add : e (r,v,a) + X e x = e (r,v,a+x) := by rw [assemble,assemble,map_add (X e),add_assoc]
  rw [diff,add,form,form r v a,read,LinearMap.add_apply]
  linear_combination ZModModule.add_self (a (r.2 + l r.1)) + ZModModule.add_self (F (e (r,v,0)))

theorem rebase (x : V) (w : W) (t : V) :
    diff F (i e x) (w + i e t) = diff F (i e x) (j e (π e w) + i e (p e w + t)) := by
  obtain ⟨⟨r,v,a⟩,rfl⟩ := e.surjective w
  have zero (b : V) : F (e (r,b,0)) = F (j e r + i e b) := by
    rw [assemble,map_zero,add_zero]
  have add (b c : V) : e (r,b,a) + i e c = e (r,b+c,a) := by
    rw [assemble,assemble,map_add,← add_assoc,add_right_comm]
  rw [read,value,diff,add,add,form,form r (v+t) a,zero,zero,map_add (i e) (v+t) x,diff,
    ← add_assoc (j e r)]
  linear_combination ZModModule.add_self (a (r.2 + l r.1))

include h

theorem kills (v : V) (x : Dual 𝔽 Z) : U (i e v) (X e x) = 0 := by
  ext w
  change U (i e v) (X e x) w = 0
  have ei : π e (i e v) = 0 := read e 0 v 0
  rw [h.flip,← h.polar_face _ 0,face,zero_add,zero_add]
  simp only [evalX e l form,map_add,ei,map_zero,zero_add,Prod.snd_zero,Prod.fst_zero]
  abel_nf
  linear_combination ZModModule.add_self (x (l 0)) +
    ZModModule.add_self (x ((π e w).2)) + ZModModule.add_self (x (l (π e w).1))

theorem quad (β : Dual 𝔽 Z) (a s t : W) :
    β (face (fun w => l (π e w).1) a s t) = U (X e β) s t := by
  rw [← h.polar_face _ a,face,face]
  simp only [evalX e l form,map_add,Prod.fst_add,Prod.snd_add]
  linear_combination -2 * ZModModule.add_self (β (π e a).2) -
    ZModModule.add_self (β (π e s).2) - ZModModule.add_self (β (π e t).2)

end Box

end CubicBentDuals
