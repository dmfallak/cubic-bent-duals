import CubicBentDuals.Isolation.BoxShear

/-!
# The last sign identity kills the pure vertical cubic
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

variable (h : Cubic F U) (l : Y → Z)
  (form : ∀ (r : Y × Z) v x, F (e (r,v,x)) = x (r.2 + l r.1) + F (e (r,v,0)))
  (b : Y)

include h form

theorem pure [Fintype Z] (d : ℕ) (size : 2 * finrank 𝔽 Z ≤ d)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (c : 𝔽) (φ : Dual 𝔽 (Y × Z))
    (sign : ∀ r, c + φ r + F (j e r) + F (j e ((labels e h l form b).perm r)) = 0)
    (s t u : Z) : U (z e s) (z e t) (z e u) = 0 := by
  let a : Y × Z := (0,s)
  let r : Y × Z := (0,t)
  let τ := (labels e h l form b).perm
  let q := diff F (z e s)
  have comm (y : Y × Z) (v : Z) : τ (y+(0,v)) = τ y + (0,v) := by
    rcases y with ⟨y,w⟩
    simp [τ,Prod.mk_add_mk,label_shift,add_right_comm w v]
  have eq (y : Y × Z) : q (j e y) + q (j e (τ y)) = φ a := by
    have k := sign (y+a)
    change c + φ (y+a) + F (j e (y+a)) + F (j e (τ (y+a))) = 0 at k
    rw [comm,map_add φ,map_add (j e),map_add (j e)] at k
    have p : c + φ y + F (j e y) + F (j e (τ y)) = 0 := sign y
    change (F (j e y + j e a) + F (j e y)) + (F (j e (τ y) + j e a) + F (j e (τ y))) = _
    change c + (φ y + φ a) + F (j e y + j e a) + F (j e (τ y) + j e a) = 0 at k
    linear_combination p + k - ZModModule.add_self c - ZModModule.add_self (φ y) -
      ZModModule.add_self (φ a)
  have cancel (y : Y × Z) : U (z e s) (j e y) (z e t) + U (z e s) (j e (τ y)) (z e t) = 0 := by
    have k := eq (y+r)
    rw [comm,map_add (j e),map_add (j e)] at k
    change q (j e y + z e t) + q (j e (τ y) + z e t) = _ at k
    have a' := eq y
    unfold q at k a'
    rw [h _ _ _,h _ _ _] at k
    linear_combination k - a' - ZModModule.add_self (diff F (z e s) (z e t)) -
      ZModModule.add_self (diff F (z e s) 0)
  let β := (U (z e s) (z e t)).comp (z e)
  have const (w : W) : β (l (π e w).1) = U (z e s) (z e t) (j e (b,0)) := by
    let y := π e w
    have E : τ y = y + (0,l y.1) + (b,0) := rfl
    have k := cancel y
    rw [h.symm _ _ (z e t),h.symm _ (j e (τ y)),E,map_add (j e),map_add (j e),
      map_add,map_add] at k
    change U (z e s) (z e t) (j e (0,l y.1)) = _
    linear_combination k - ZModModule.add_self (U (z e s) (z e t) (j e y)) -
      ZModModule.add_self (U (z e s) (z e t) (j e (b,0)))
  have nil : U (X e β) = 0 := by
    ext w v
    change U (X e β) w v = 0
    rw [← quad e h l form β 0,← face_map]
    simp_rw [const]
    exact face_const _ _ _ _
  have zero : β = 0 := by
    by_cases hz : finrank 𝔽 Z = 0
    · have := finrank_zero_iff.mp hz
      exact Subsingleton.elim _ _
    by_contra ne
    have hi := ambient (X e β) (fun hz => ne (independent e 0 β (by simp [hz])).2)
    rw [nil,LinearMap.range_zero,finrank_bot] at hi
    omega
  exact LinearMap.congr_fun zero u

end Box

end CubicBentDuals
