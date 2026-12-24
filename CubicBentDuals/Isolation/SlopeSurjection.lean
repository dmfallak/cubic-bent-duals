import CubicBentDuals.Isolation.ExactTranslations

/-!
# Every label on the span occurs
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

theorem phase_ne_zero (x : 𝔽) : phase x ≠ 0 := by
  unfold phase chi
  split <;> norm_num

noncomputable def coset (g : W → 𝔽) (H : Submodule 𝔽 W) (t x : W) :=
  ∑ z : H, coefficient J g (x+z) * phase (J (x+z) t)

theorem coset_sum (g : W → 𝔽) (H : Submodule 𝔽 W) (t : W) :
    ∑ x, coset J g H t x = Fintype.card H * phase (g t) := by
  let A (x : W) := coefficient J g x * phase (J x t)
  have mass (z : H) : ∑ x, A (x+z) = phase (g t) :=
    (Equiv.sum_comp (Equiv.addRight (z:W)) A).trans (inverse J g t)
  have r := sum_congr (s₁ := univ) rfl (fun z _ => mass z)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at r
  exact r

theorem coset_zero (H : Submodule 𝔽 W) (inc : H ≤ stabilizer (signedWalsh J f g))
    (flat : ∀ x y : W, x ∈ H → y ∈ H → ∀ w, diff f x (w+y) = diff f x w) (t : W) (x : W)
    (bad : ¬ represents J f H x t) : coset J g H t x = 0 := by
  let A (x : W) := coefficient J g x * phase (J x t)
  unfold represents at bad
  push Not at bad
  obtain ⟨v,hv,ne⟩ := bad
  have neg : phase (diff f v x + J v t) = -1 := by
    have n : diff f v x + J v t ≠ 0 :=
      fun h => ne (add_right_cancel (h.trans (ZModModule.add_self _).symm))
    simp [phase,chi,n]
  have eq (z : H) : A (x+((z+⟨v,hv⟩:H):W)) = -A (x+z) := by
    unfold A
    rw [Submodule.coe_add,← add_assoc,translate_entry J (inc hv),flat _ _ hv z.property x,
      map_add,LinearMap.add_apply,phase_add]
    rw [phase_add] at neg
    linear_combination (coefficient J g (x+z) * phase (J (x+z) t)) * neg
  have e := Equiv.sum_comp (Equiv.addRight (⟨v,hv⟩:H)) (fun z : H => A (x+z))
  simp only [Equiv.coe_addRight,eq,sum_neg_distrib] at e
  change ∑ z : H, A (x+z) = 0
  linarith

theorem surjective_slope (H : Submodule 𝔽 W) (inc : H ≤ stabilizer (signedWalsh J f g))
    (flat : ∀ x y : W, x ∈ H → y ∈ H → ∀ w, diff f x (w+y) = diff f x w) (t : W) :
    ∃ x, represents J f H x t := by
  by_contra no
  have zero (x : W) : coset J g H t x = 0 := coset_zero J H inc flat t x (fun e => no ⟨x,e⟩)
  have r := coset_sum J g H t
  simp only [zero,sum_const_zero] at r
  exact mul_ne_zero (by positivity) (phase_ne_zero _) r.symm

theorem ExactRows.onto {J : W ≃ₗ[𝔽] Dual 𝔽 W} {d : ℕ} (h : ExactRows J f g T U d)
    {a : W} (ha : a ∈ minima T d) (t : W) :
    ∃ x, represents J f (hull J f U a) x t :=
  surjective_slope J _ (h.span_translation ha) (h.span_periods ha) t

end Propagation
end CubicBentDuals
