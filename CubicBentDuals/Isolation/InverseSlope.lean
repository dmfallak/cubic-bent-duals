import CubicBentDuals.Isolation.SlopePermutation

/-!
# The inverse slope identity on the annihilator of the period space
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
variable {J} {d : ℕ} {a x t : W} {X : Submodule 𝔽 W} (h : ExactRows J f g T U d)
include h

theorem nested (ha : a ∈ minima T d) (D : Labels J f (hull J f U a) X) :
    hull J f U a ≤ stabilizer D.l := by
  intro z hz y
  apply unique_label J h.js D.compl
  intro b hb
  rw [← D.rep _ _ hb,← D.rep _ _ hb,h.span_periods ha _ _ hb hz]

theorem inverse_slope (ha : a ∈ minima T d) (pos : 0 < d)
    (D : Labels J f (hull J f U a) X) (hx : represents J f (hull J f U a) x t) :
    represents J g (perp J (stabilizer D.l)) t x := by
  let H := hull J f U a
  intro v hv
  have orth (z : W) (hz : z ∈ H) : J z v = 0 := by
    rw [h.js]
    exact (mem_perp _ _ _).mp hv _ (h.nested ha D hz)
  have e (w : W) : coset J g H (t+v) w = phase (J v x) * coset J g H t w := by
    by_cases hw : represents J f H w t
    · have sub := D.fibers (h.period_bound ha pos D) w x (D.same h.js hw hx)
      have same : J v w = J v x :=
        sub_eq_zero.mp (by rw [← map_sub]; exact (mem_perp _ _ _).mp hv _ sub)
      rw [coset,coset,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [map_add (J (w+z)),map_add J,LinearMap.add_apply (J w) (J z) v,orth z z.property,
        add_zero,h.js w v,same,phase_add]
      ring
    have n : ¬ represents J f H w (t+v) := by
      intro m
      apply hw
      intro z hz
      rw [m z hz,map_add,orth _ hz,add_zero]
    rw [coset_zero J H (h.span_translation ha) (h.span_periods ha) _ _ n,
      coset_zero J H (h.span_translation ha) (h.span_periods ha) _ _ hw,mul_zero]
  have i := sum_congr (s₁ := univ) rfl (fun w _ => e w)
  rw [coset_sum,← mul_sum,coset_sum,mul_left_comm] at i
  have r := mul_left_cancel₀ (by positivity : (Fintype.card H:ℝ) ≠ 0) i
  rw [← phase_add] at r
  rw [diff,phase_inj r,add_assoc,ZModModule.add_self,add_zero]

end ExactRows

end Propagation
end CubicBentDuals
