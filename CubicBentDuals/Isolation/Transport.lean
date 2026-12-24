import CubicBentDuals.Isolation.MinimumIncidence

/-!
# Propagation through the opposite polar images
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

def covered (f : W → 𝔽) (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (a z : W) : Prop :=
  ∃ v, coefficient J (diff f a) v ≠ 0 ∧ z ∈ polarImage J (U v)

namespace ExactRows
variable {J} {d : ℕ} {a u z : W} (h : ExactRows J f g T U d)
include h

theorem next_minimum (ha : a ∈ minima T d) (hz : covered J f U a z) :
    a+z ∈ minima T d := by
  obtain ⟨v,hv,hz⟩ := hz
  obtain ⟨m,e⟩ := h.matched ha hv
  have n : coefficient J (diff g v) a ≠ 0 := e ▸ hv
  rw [add_comm]
  exact (h.swap.matched m ((support_add J h.cg n z).mpr hz)).1

theorem transport (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a)) (z : W) :
    coefficient J (diff g u) z =
      if covered J f U a z then coefficient J (diff f z) u else 0 := by
  have orth : J u a = 0 := by
    obtain ⟨w,hw⟩ := hu
    change J.symm (T a w) = u at hw
    rw [← hw,J.apply_symm_apply,h.cf.symm,h.cf.diag]
    rfl
  rw [← right J f g a z u (h.rows _ ha) (h.support_additive ha) (h.additive ha hu)]
  split
  next hz =>
    rw [← left J f a z u orth]
    apply sum_congr rfl
    intro v _
    by_cases hv : coefficient J (diff f a) v = 0
    · simp [hv]
    obtain ⟨m,_⟩ := h.matched ha ((support_add J h.cf hv u).mpr hu)
    rw [h.same (h.next_minimum ha hz) m]
  next hz =>
    apply sum_eq_zero
    intro v _
    by_cases hv : coefficient J (diff f a) v = 0
    · simp [hv]
    have nv := (support_add J h.cf hv u).mpr hu
    have n : coefficient J (diff g (u+v)) a ≠ 0 := by rwa [(h.matched ha nv).2]
    apply mul_eq_zero_of_right
    by_contra bad
    rw [add_comm a] at bad
    exact hz ⟨_,nv,(support_add J h.cg n z).mp bad⟩

theorem transported_entry (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a))
    (n : coefficient J (diff g u) z ≠ 0) :
    covered J f U a z ∧ coefficient J (diff g u) z = coefficient J (diff f z) u := by
  have eq := h.transport ha hu z
  split at eq
  · exact ⟨by assumption,eq⟩
  exact (n eq).elim

theorem transported_check (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a)) :
    rowCheck J g f u = 1 := by
  rw [rowCheck,← coefficient_norm J (diff g u)]
  apply sum_congr rfl
  intro z _
  by_cases n : coefficient J (diff g u) z = 0
  · simp [n]
  rw [← (h.transported_entry ha hu n).2,sq]

theorem transported_rank (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a))
    (n : coefficient J (diff g u) z ≠ 0) :
    finrank 𝔽 (LinearMap.range (U u)) = finrank 𝔽 (LinearMap.range (T z)) := by
  have eq := (h.transported_entry ha hu n).2
  have e := fixed_energy J _ (U u) (h.cg.symm u) (h.cg u) z n
  rw [eq] at e n
  have r := fixed_energy J _ (T z) (h.cf.symm z) (h.cf z) u n
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (mul_left_cancel₀ (pow_ne_zero 2 n) (e.trans r.symm))

theorem balanced (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a)) (n : u ≠ 0) :
    coefficient J (diff g u) 0 = 0 := by
  rw [h.transport ha hu,zero_diff J f _ n,ite_self]

theorem covered_balanced (ha : a ∈ minima T d) (hz : covered J f U a z) (n : z ≠ 0) :
    coefficient J (diff f z) 0 = 0 := by
  have e := h.transport ha (zero_mem _) z
  rwa [ite_eq_left hz,zero_diff J g _ n,eq_comm] at e

end ExactRows

end Propagation
end CubicBentDuals
