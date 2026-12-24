import CubicBentDuals.Isolation.MinimumExact

/-!
# Inverting the signed convolution on the original space
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

noncomputable def phase (x : 𝔽) : ℝ := chi x

theorem phase_add (x y : 𝔽) : phase (x+y) = phase x * phase y := by
  simp [phase,chi_add]

theorem expansion (q : W → 𝔽) (v : W) :
    coefficient J q v = (∑ x, phase (q x + J v x)) / Fintype.card W := by
  change (raw J q v:ℝ) / _ = _
  rw [raw_eq,Int.cast_sum]
  rfl

theorem inverse (q : W → 𝔽) (x : W) :
    ∑ v, coefficient J q v * phase (J v x) = phase (q x) := by
  have term (v y : W) : phase (q y + J v y) * phase (J v x) =
      phase (q y) * phase (J v (y+x)) := by rw [← phase_add,map_add,add_assoc,← phase_add]
  simp only [expansion,div_mul_eq_mul_div,sum_mul,term]
  rw [← sum_div,sum_comm]
  have orth (y : W) : ∑ v, phase (J v (y+x)) =
      if y = x then (Fintype.card W:ℝ) else 0 := by
    have e : y+x = 0 ↔ y = x :=
      ⟨fun h => add_right_cancel (h.trans (ZModModule.add_self x).symm),
        fun h => h ▸ ZModModule.add_self _⟩
    unfold phase
    rw [← Int.cast_sum,orthogonal_sum]
    simp [e]
  simp only [← mul_sum,orth,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem convolution (q r : W → 𝔽) (u : W) :
    ∑ v, coefficient J q v * coefficient J r (u+v) =
      coefficient J (fun x => q x + r x) u := by
  have e (v x : W) :
      coefficient J q v * phase (r x + J (u+v) x) =
        coefficient J q v * phase (J v x) * phase (r x + J u x) := by
    rw [map_add,LinearMap.add_apply,mul_assoc,← phase_add]
    congr 2
    ac_rfl
  simp only [expansion J r,← mul_div_assoc,mul_sum,e]
  rw [← sum_div,sum_comm,expansion]
  simp only [← sum_mul,inverse,← phase_add,add_assoc]

theorem delta (q : W → 𝔽) (u : W) :
    (∑ v, coefficient J q v * coefficient J q (u+v)) =
      if u = 0 then 1 else 0 := by
  rw [convolution]
  by_cases h : u = 0
  · simp [expansion,h,phase,chi,ZModModule.add_self]
  rw [ite_eq_right h]
  rw [show (fun x => q x + q x) = diff q 0 by funext x; simp [diff]]
  exact zero_diff J q u h

theorem left (f : W → 𝔽) (a z u : W) (orth : J u a = 0) :
    (∑ v, coefficient J (diff f a) v * coefficient J (diff f (a+z)) (u+v)) =
      coefficient J (diff f z) u := by
  rw [convolution,expansion,expansion,← Equiv.sum_comp (Equiv.addRight a)
    (fun x => phase (diff f z x + J u x))]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [Equiv.coe_addRight,map_add (J u),orth,add_zero]
  congr 2
  simp only [diff,add_assoc]
  linear_combination ZModModule.add_self (f x)

end Propagation
end CubicBentDuals
