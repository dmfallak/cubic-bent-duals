import CubicBentDuals.Isolation.SlopeSurjection

/-!
# Repeated projections force a constant component on each derivative cell
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

def change (f : W → 𝔽) (H : Submodule 𝔽 W) (r x y : W) : Prop :=
  ∀ z ∈ H, diff f z (x+r) + diff f z x = J z y

omit [Fintype W] in
theorem add_change {J : W ≃ₗ[𝔽] Dual 𝔽 W} {H : Submodule 𝔽 W} {x t r y : W}
    (ht : represents J f H x t) (hy : change J f H r x y) : represents J f H (x+r) (t+y) := by
  intro z hz
  rw [map_add,← ht z hz,← hy z hz]
  linear_combination -ZModModule.add_self (diff f z x)

omit [Fintype W] in
theorem change_on_cell (cf : Cubic f T) {J : W ≃ₗ[𝔽] Dual 𝔽 W}
    {H : Submodule 𝔽 W} {x r y : W} (hy : change J f H r x y)
    {b : W} (hb : b ∈ LinearMap.ker (mixed (T r) H.subtype)) :
    change J f H r (x+b) y := by
  intro z hz
  have k : T r z b = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hb) ⟨z,hz⟩
  rw [cf.flip,cf.symm] at k
  have e := second_diff _ _ (cf z) b r x
  rw [k] at e
  rw [← hy z hz]
  linear_combination e - ZModModule.add_self (diff f z (x+r)) - ZModModule.add_self (diff f z x)

namespace ExactRows
variable {J} {d : ℕ} {a x v r y : W} (h : ExactRows J f g T U d)
include h

theorem change_formula (ha : a ∈ minima T d) (hv : coefficient J (diff f a) v ≠ 0)
    (hy : change J f (hull J f U a) r x y) :
    diff f (J.symm (U v y)) x + diff g v y + diff g v 0 + J v r =
      J a y + (diff f a (x+r) + diff f a x) := by
  obtain ⟨t,ht⟩ := h.first_slope ha x
  have m := h.slope_sign ha hv (h.projection ha ht)
  have n := h.slope_sign ha hv (h.projection ha (add_change ht hy))
  rw [h.cg v t y,map_add,map_add,h.cg.symm v t y] at n
  have z : J.symm (U v y) ∈ hull J f U a := into_hull hv (show J.symm (U v y) ∈
    polarImage J (U v) from ⟨y,rfl⟩)
  rw [ht _ z,J.apply_symm_apply]
  linear_combination n - m - ZModModule.add_self (diff f a x)

theorem collision_component (ha : a ∈ minima T d)
    (hr : r ∈ LinearMap.ker (T a)) (hy : change J f (hull J f U a) r x y)
    (vis : visible J f U a y) :
    ∃ z, covered J f U a z ∧ z ≠ 0 ∧
      ∀ t ∈ LinearMap.ker (mixed (T r) (hull J f U a).subtype), diff f z (x+t) + diff f z x = 0 := by
  obtain ⟨v,nv,n⟩ := vis
  let z := J.symm (U v y)
  have nz : z ≠ 0 := fun e => n (J.symm.injective (e.trans (map_zero J.symm).symm))
  refine ⟨z,⟨v,nv,y,rfl⟩,nz,?_⟩
  intro t ht
  have b := h.change_formula ha nv hy
  have c := h.change_formula ha nv (change_on_cell h.cf hy ht)
  have e := second_diff _ _ (h.cf a) t r x
  rw [h.cf.symm,LinearMap.mem_ker.mp hr] at e
  change _ = (0:𝔽) at e
  unfold z
  linear_combination c - b + e + ZModModule.add_self (diff f (J.symm (U v y)) x) -
    ZModModule.add_self (diff f a (x+r)) - ZModModule.add_self (diff f a x)

end ExactRows

end Propagation
end CubicBentDuals
