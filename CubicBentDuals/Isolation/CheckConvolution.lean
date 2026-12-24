import CubicBentDuals.Isolation.RowConvolution

/-!
# The opposite inverse identity from one exact signed check
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

noncomputable def signed (q g : W → 𝔽) (y : W) :=
  ∑ v, coefficient J q v * phase (diff g v y)

theorem signed_square (q g : W → 𝔽) (y : W)
    (period : ∀ v w, coefficient J q v ≠ 0 → coefficient J q w ≠ 0 →
      diff g v y + diff g w y = diff g (v+w) y) :
    signed J q g y ^ 2 = 1 := by
  let c := coefficient J q
  have term (v w : W) : c v * phase (diff g v y) * (c w * phase (diff g w y)) =
      c v * c w * phase (diff g (v+w) y) := by
    by_cases a : c v = 0
    · simp [a]
    by_cases b : c w = 0
    · simp [b]
    rw [mul_mul_mul_comm,← phase_add,period _ _ a b]
  change (∑ v, c v * phase (diff g v y))^2 = _
  rw [sq,sum_mul_sum]
  simp_rw [term]
  have shift (v : W) : (∑ w, c v * c w * phase (diff g (v+w) y)) =
      ∑ u, c v * c (u+v) * phase (diff g u y) := by
    rw [← Equiv.sum_comp (Equiv.addRight v) (fun w => c v * c w * phase (diff g (v+w) y))]
    simp only [Equiv.coe_addRight,add_comm v (_+v),add_assoc,ZModModule.add_self,add_zero]
  simp_rw [shift]
  rw [sum_comm]
  simp only [← sum_mul,c,delta,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true]
  simp [phase,chi,diff,ZModModule.add_self]

theorem signs (f g : W → 𝔽) (a : W) (exactRow : rowCheck J f g a = 1)
    (period : ∀ y v w, coefficient J (diff f a) v ≠ 0 → coefficient J (diff f a) w ≠ 0 →
      diff g v y + diff g w y = diff g (v+w) y) (y : W) :
    signed J (diff f a) g y * phase (J a y) = 1 := by
  let A (x : W) := signed J (diff f a) g x * phase (J a x)
  have le (x : W) : A x ≤ 1 := by
    have p : phase (J a x)^2 = 1 := by unfold phase; exact_mod_cast chi_sq _
    have eq : A x ^ 2 = 1 := by rw [show A x = _ from rfl,mul_pow,p,
      signed_square J _ g x (period x),mul_one]
    nlinarith
  have sumA : ∑ x, A x = Fintype.card W := by
    unfold rowCheck at exactRow
    simp only [expansion J (diff g _),← mul_div_assoc,mul_sum,phase_add (diff g _ _),
      ← mul_assoc,← sum_div] at exactRow
    unfold A signed
    simp only [sum_mul]
    rw [sum_comm]
    have k := (div_eq_iff (by positivity : (Fintype.card W:ℝ) ≠ 0)).mp exactRow
    simpa only [one_mul] using k
  by_contra bad
  have strict := sum_lt_sum (s := univ) (fun w _ => le w)
    ⟨y,mem_univ y,lt_of_le_of_ne (le y) bad⟩
  rw [sumA,sum_const,card_univ,nsmul_eq_mul,mul_one] at strict
  exact strict.false

theorem right (f g : W → 𝔽) (a z u : W) (exactRow : rowCheck J f g a = 1)
    (period : ∀ y v w, coefficient J (diff f a) v ≠ 0 → coefficient J (diff f a) w ≠ 0 →
      diff g v y + diff g w y = diff g (v+w) y)
    (add : ∀ y v, coefficient J (diff f a) v ≠ 0 →
      diff g (u+v) y = diff g u y + diff g v y) :
    (∑ v, coefficient J (diff f a) v * coefficient J (diff g (u+v)) (a+z)) =
      coefficient J (diff g u) z := by
  let c := coefficient J (diff f a)
  have term (v y : W) : c v * phase (diff g (u+v) y + J (a+z) y) =
      c v * phase (diff g v y) * phase (J a y) * phase (diff g u y + J z y) := by
    by_cases hv : c v = 0
    · rw [hv,zero_mul,zero_mul,zero_mul,zero_mul]
    rw [add y v hv,map_add,LinearMap.add_apply]
    simp only [phase_add]
    ring
  change (∑ v, c v * coefficient J (diff g (u+v)) (a+z)) = _
  simp only [expansion J (diff g _),← mul_div_assoc,mul_sum,term]
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [← sum_mul,← sum_mul]
  change signed J (diff f a) g y * phase (J a y) * _ = _
  rw [signs J f g a exactRow period,one_mul]

end Propagation
end CubicBentDuals
