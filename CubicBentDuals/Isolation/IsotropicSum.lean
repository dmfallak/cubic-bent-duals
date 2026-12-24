import CubicBentDuals.Isolation.ImageSlice
import CubicBentDuals.Isolation.ShearBias

/-!
# Summing out the two isotropic subspaces with their signs
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

variable [Fintype V] [Fintype W] [Fintype Z] [Fintype (Dual 𝔽 Z)]

private theorem dual_sum (t : Z) :
    ∑ x : Dual 𝔽 Z, chi (x t) = if t = 0 then (Fintype.card (Dual 𝔽 Z):ℤ) else 0 := by
  by_cases h : t = 0
  · simp [h,chi]
  obtain ⟨x,nx⟩ : ∃ x : Dual 𝔽 Z, x t ≠ 0 := by
    by_contra! hn
    exact h ((Module.forall_dual_apply_eq_zero_iff 𝔽 t).mp hn)
  have e := Equiv.sum_comp (Equiv.addLeft x) (fun v : Dual 𝔽 Z => chi (v t))
  simp only [Equiv.coe_addLeft,LinearMap.add_apply,chi_add,← mul_sum,
    show chi (x t) = -1 by simp [chi,nx]] at e
  rw [ite_eq_right h]
  linarith

theorem isotropic_sum (K : W ≃ₗ[𝔽] Dual 𝔽 W) (J : V ≃ₗ[𝔽] Dual 𝔽 V)
    (e : (Z × V × Dual 𝔽 Z) ≃ W)
    (pair : ∀ z v x t u y, K (e (z,v,x)) (e (t,u,y)) = x t + y z + J v u)
    (l : Z) (f g : W → 𝔽) (a b : Z → V → 𝔽)
    (left : ∀ z v x, f (e (z,v,x)) = x (z+l) + a z v)
    (right : ∀ z v x, g (e (z,v,x)) = x (z+l) + b z v) :
    pairedSum K f g =
      (Fintype.card (Dual 𝔽 Z):ℤ)^2 * ∑ z, pairedSum J (a z) (b (z+l)) := by
  let n : ℤ := Fintype.card (Dual 𝔽 Z)
  have inner (z : Z) (v : V) (x : Dual 𝔽 Z) (t : Z) (u : V) :
      ∑ y, chi (g (e (t,u,y)) + K (e (z,v,x)) (e (t,u,y))) =
        if t = z+l then n * chi (x t + (b t u + J v u)) else 0 := by
    have eq (y : Dual 𝔽 Z) :
        g (e (t,u,y)) + K (e (z,v,x)) (e (t,u,y)) =
          y (t+(z+l)) + (x t + (b t u + J v u)) := by
      rw [right,pair,map_add y,map_add y,map_add y]
      ac_rfl
    simp_rw [eq,chi_add _ (x t + _)]
    rw [← sum_mul,dual_sum]
    have iff : t+(z+l) = 0 ↔ t = z+l :=
      ⟨fun h => add_right_cancel (h.trans (ZModModule.add_self _).symm),
        fun h => h ▸ ZModModule.add_self _⟩
    simp [iff,n]
  have row (z : Z) (v : V) (x : Dual 𝔽 Z) :
      signedWalsh K f g (e (z,v,x)) = n * signedWalsh J (a z) (b (z+l)) v := by
    rw [signedWalsh,raw_eq,← Equiv.sum_comp e,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,inner]
    rw [sum_eq_single (z+l)]
    · simp only [ite_true,← mul_sum,left,signedWalsh,raw_eq,
        chi_add (x (z+l)),← mul_sum]
      linear_combination chi (a z v) * n * (∑ u, chi (b (z+l) u + J v u)) * chi_sq (x (z+l))
    · intro t _ ht
      simp [ht]
    · simp
  rw [pairedSum,← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type,row,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
  unfold n pairedSum
  ring

end CubicBentDuals
