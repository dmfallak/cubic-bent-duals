import CubicBentDuals.Isolation.SlopeLabels

/-!
# The slope periods have codimension at most the label width
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

open Width

theorem collision_size {J : W ≃ₗ[𝔽] Dual 𝔽 W} (cf : Cubic f T)
    {H X : Submodule 𝔽 W} (D : Labels J f H X) (r : W) :
    (collisions D.l r).card ≤ 2^finrank 𝔽 (LinearMap.ker (mixed (T r) H.subtype)) := by
  rw [← size_pts]
  by_cases ne : (collisions D.l r).Nonempty
  · obtain ⟨x,hx⟩ := ne
    have cancel (y : W) (hy : y ∈ collisions D.l r) (z : H) :
        diff f z (y+r) = diff f z y := by
      rw [D.rep _ _ z.property,D.rep _ _ z.property,show D.l (y+r) = D.l y by simpa [collisions] using hy]
    apply card_le_card_of_injOn (fun y => x+y) _ (fun _ _ _ _ e => add_left_cancel e)
    intro y hy
    apply (mem_pts _ _).mpr
    apply LinearMap.mem_ker.mpr
    ext z
    change T r z (x+y) = 0
    rw [cf.flip,← second_diff _ _ (cf z) r (x+y) x,
      show x+r+(x+y) = y+r by
        rw [add_right_comm,← add_assoc,ZModModule.add_self,zero_add],
      ← add_assoc x x y,ZModModule.add_self,zero_add,cancel y hy,cancel x hx]
    linear_combination ZModModule.add_self (diff f z y) + ZModModule.add_self (diff f z x)
  simp [not_nonempty_iff_eq_empty.mp ne]

namespace ExactRows
variable {J} {d s : ℕ} {a r : W} {X : Submodule 𝔽 W} (h : ExactRows J f g T U d)
include h

theorem collision_rank (ha : a ∈ minima T d) (lo : floorRank U (polarImage J (T a)) s)
    (D : Labels J f (hull J f U a) X) (kr : r ∈ LinearMap.ker (T a))
    (hr : r ∉ stabilizer D.l) :
    s < finrank 𝔽 (LinearMap.range (mixed (T r) (hull J f U a).subtype)) := by
  obtain ⟨x,y,hy,vis⟩ := h.moved D hr
  obtain ⟨z,hz,nz,c⟩ := h.collision_component ha kr hy vis
  obtain ⟨u,hu,n,eq⟩ := h.covered_hit ha hz
  have nu : u ≠ 0 := by rintro rfl; exact n (zero_diff J g z nz)
  have l := lo u hu nu
  have lt := constant_cost J h.cf z x _ c (h.covered_balanced ha hz nz)
  have := (mixed (T r) (hull J f U a).subtype).finrank_range_add_finrank_ker
  omega

theorem period_bound (ha : a ∈ minima T d) (pos : 0 < d)
    (D : Labels J f (hull J f U a) X) :
    finrank 𝔽 W ≤ finrank 𝔽 X + finrank 𝔽 (stabilizer D.l) := by
  let H := hull J f U a
  obtain ⟨s,lo,_,_,_,cap⟩ := h.span_parameters ha pos
  have size : finrank 𝔽 X ≤ d+s := by
    have r := (X.prodEquivOfIsCompl (perp J H) D.compl).finrank_eq
    rw [finrank_prod] at r
    have := dim_perp J H
    change finrank 𝔽 H ≤ _ at cap
    omega
  have k := (T a).finrank_range_add_finrank_ker
  rw [((mem_minima _ _ _).mp ha).2] at k
  apply many_periods D.l _ d _ k (binary_card _)
  · intro r nr
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      nr (h.no_collision ha D x (by simpa [collisions] using hx))
  intro r kr hr
  have l := h.collision_rank ha lo D kr hr
  have rk := (mixed (T r) (hull J f U a).subtype).finrank_range_add_finrank_ker
  refine (Nat.mul_le_mul_left _ (collision_size h.cf D r)).trans ?_
  rw [binary_card,← pow_add,mul_comm (2:ℕ),← pow_succ,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ExactRows

end Propagation
end CubicBentDuals
