import CubicBentDuals.Isolation.ImagePairs

/-!
# The minimum signed identity for any representative of the opposite slope
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

def represents (g : W → 𝔽) (L : Submodule 𝔽 W) (y t : W) : Prop :=
  ∀ i ∈ L, diff g i y = J i t

theorem phase_inj : Function.Injective phase := by
  intro x y h
  have e : chi x = chi y := by exact_mod_cast (show (chi x:ℝ) = chi y from h)
  exact (show ∀ a b : 𝔽, chi a = chi b → a = b by decide) x y e

omit [Fintype W] in
theorem represent_slope (js : ∀ x y, J x y = J y x) (f : W → 𝔽) (H : Submodule 𝔽 W)
    (flat : ∀ x y : W, x ∈ H → y ∈ H → ∀ w, diff f x (w+y) = diff f x w) (w : W) :
    ∃ t, represents J f H w t := by
  let p : Dual 𝔽 H := {
    toFun i := diff f i w
    map_add' i j := by
      rw [← flat _ _ i.property j.property w]
      simp only [Submodule.coe_add,diff,add_assoc,add_comm (i:W) (j:W)]
      linear_combination -ZModModule.add_self (f (w+j))
    map_smul' c i := by
      rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) c with rfl | rfl <;>
        simp [diff,ZModModule.add_self] }
  obtain ⟨b,e⟩ := p.exists_extend
  refine ⟨J.symm b,fun i hi => ?_⟩
  rw [js,J.apply_symm_apply]
  exact (LinearMap.congr_fun e (⟨i,hi⟩ : H)).symm

namespace ExactRows
variable {J} {d : ℕ} {a v y t r : W} (h : ExactRows J f g T U d)
include h

theorem lift_slope (ha : a ∈ minima T d) (y : W) :
    ∃ t, represents J g (polarImage J (T a)) y t := by
  have b := minimum_periods h.cf h.cg J h.js a
    (by rw [((mem_minima _ _ _).mp ha).2]; exact h.hi) (by rw [h.rows _ ha]; norm_num)
  exact represent_slope J h.js g _ (fun i j hi hj w => (b.2 i hi w).1 j hj) y

theorem slope_sign (ha : a ∈ minima T d) (hv : coefficient J (diff f a) v ≠ 0)
    (ht : represents J g (polarImage J (T a)) y t) :
    diff g v y + J v t = J a y + diff f a t := by
  have term (w : W) :
      coefficient J (diff f a) w * phase (diff g w y) =
      coefficient J (diff f a) w * phase (J w t) * phase (diff g v y + J v t) := by
    by_cases hw : coefficient J (diff f a) w = 0
    · simp [hw]
    have p := h.support_additive ha y w v hw hv
    rw [ht _ (in_coset J h.cf hw hv),map_add,LinearMap.add_apply] at p
    rw [mul_assoc,← phase_add]
    congr 2
    linear_combination p - ZModModule.add_self (diff g v y)
  have s := signs J f g a (h.rows _ ha) (h.support_additive ha) y
  unfold signed at s
  simp_rw [term] at s
  rw [← sum_mul,inverse,← phase_add,← phase_add] at s
  have k := phase_inj (s.trans (show (1:ℝ) = phase 0 by simp [phase,chi]))
  linear_combination k - ZModModule.add_self (J a y) - ZModModule.add_self (diff f a t)

theorem slope_change (ha : a ∈ minima T d) (hv : coefficient J (diff f a) v ≠ 0)
    (x : W) (hr : ∀ i ∈ polarImage J (T a), diff g i (y+x) + diff g i y = J i r) :
    diff g (J.symm (T a r)) y =
      diff g v (y+x) + diff g v y + J v r + J a x + diff f a r + diff f a 0 := by
  obtain ⟨t,ht⟩ := h.lift_slope ha y
  have k : represents J g (polarImage J (T a)) (y+x) (t+r) := by
    intro i hi
    rw [map_add,← ht i hi,← hr i hi]
    linear_combination -ZModModule.add_self (diff g i y)
  have e := h.slope_sign ha hv k
  rw [map_add,map_add,h.cf a t r,h.cf.symm a t r] at e
  rw [ht _ (show J.symm (T a r) ∈ polarImage J (T a) from ⟨r,rfl⟩),J.apply_symm_apply]
  linear_combination (h.slope_sign ha hv ht) - e - ZModModule.add_self (diff g v y)
    - ZModModule.add_self (J a x) - ZModModule.add_self (diff f a r) -
    ZModModule.add_self (diff f a 0)

end ExactRows

end Propagation
end CubicBentDuals
