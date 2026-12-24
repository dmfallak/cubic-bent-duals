import CubicBentDuals.Isolation.SpanPeriods

/-!
# The two slopes compose to the original projection
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

namespace ExactRows
variable {J} {d : ℕ} {a x t : W} (h : ExactRows J f g T U d)
include h

theorem first_slope (ha : a ∈ minima T d) (x : W) :
    ∃ t, represents J f (hull J f U a) x t :=
  represent_slope J h.js f _ (h.span_periods ha) x

theorem projection (ha : a ∈ minima T d) (ht : represents J f (hull J f U a) x t) :
    represents J g (polarImage J (T a)) t x := by
  intro u hu
  have hit (z : W) (nz : coefficient J (diff g u) z ≠ 0) : z ∈ hull J f U a :=
    Submodule.subset_span (h.transported_entry ha hu nz).1
  have period (y v w : W) (nv : coefficient J (diff g u) v ≠ 0)
      (nw : coefficient J (diff g u) w ≠ 0) :
      diff f v y + diff f w y = diff f (v+w) y := by
    rw [← h.span_periods ha v w (hit v nv) (hit w nw) y]
    simp only [diff,add_assoc,add_comm v w]
    linear_combination ZModModule.add_self (f (y+w))
  have check := signs J g f u (h.transported_check ha hu) period x
  have eq : signed J (diff g u) f x = phase (diff g u t) := by
    rw [signed,← inverse J (diff g u) t]
    apply sum_congr rfl
    intro z _
    by_cases nz : coefficient J (diff g u) z = 0
    · rw [nz,zero_mul,zero_mul]
    rw [ht z (hit z nz)]
  rw [eq,← phase_add] at check
  have e := phase_inj (check.trans (show (1:ℝ) = phase 0 by simp [phase,chi]))
  exact add_right_cancel (e.trans (ZModModule.add_self _).symm)

end ExactRows

end Propagation
end CubicBentDuals
