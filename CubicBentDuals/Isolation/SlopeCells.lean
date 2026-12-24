import CubicBentDuals.Isolation.ConstantFlat

/-!
# A strict multiplicity bound by differencing the signed identity
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

def visible (f : W → 𝔽) (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (a x : W) : Prop :=
  ∃ v, coefficient J (diff f a) v ≠ 0 ∧ U v x ≠ 0

namespace ExactRows
variable {J} {d : ℕ} {a x v : W} (h : ExactRows J f g T U d)
include h

theorem slope_witness (ha : a ∈ minima T d) (hx : visible J f U a x) :
    ∃ w r, (∀ i ∈ polarImage J (T a), diff g i (w+x) + diff g i w = J i r) ∧
      J.symm (T a r) ≠ 0 := by
  have nonzero : ∃ w i, i ∈ polarImage J (T a) ∧ diff g i (w+x) + diff g i w ≠ 0 := by
    by_contra! all
    obtain ⟨v,hv,nv⟩ := hx
    have eq (y : W) := h.slope_change (y := y) (r := 0) ha hv x
      (by intro i hi; rw [all y i hi,map_zero])
    apply nv
    ext t
    have e := eq t
    have b := eq 0
    simp only [map_zero,diff,add_zero,zero_add,ZModModule.add_self] at e b
    change U v x t = 0
    rw [← second_diff _ _ (h.cg v) x t 0,zero_add,zero_add,add_comm x t]
    simp only [diff,zero_add]
    linear_combination -e - b - ZModModule.add_self (J a x) -
      2 * ZModModule.add_self (f a) - 2 * ZModModule.add_self (f 0)
  obtain ⟨w,i,hi,ne⟩ := nonzero
  obtain ⟨s,hs⟩ := h.lift_slope ha (w+x)
  obtain ⟨t,ht⟩ := h.lift_slope ha w
  have eq (j : W) (hj : j ∈ polarImage J (T a)) :
      diff g j (w+x) + diff g j w = J j (s+t) := by rw [map_add,hs j hj,ht j hj]
  refine ⟨w,s+t,eq,fun n => ne ?_⟩
  rw [eq i hi]
  have ker : s+t ∈ LinearMap.ker (T a) :=
    LinearMap.mem_ker.mpr (J.symm.injective (n.trans (map_zero J.symm).symm))
  exact (mem_dualAnnihilator _).mp ((Width.annihilator J h.cf a i).mp hi) _ ker

theorem cell (ha : a ∈ minima T d) (hx : visible J f U a x)
    (hv : coefficient J (diff f a) v ≠ 0) :
    ∃ w u, u ∈ polarImage J (T a) ∧ u ≠ 0 ∧
      ∀ t ∈ LinearMap.ker (mixed (U x) (polarImage J (T a)).subtype),
        diff g u (w+t) + diff g u w = U v x t := by
  obtain ⟨w,r,hr,n⟩ := h.slope_witness ha hx
  refine ⟨w,J.symm (T a r),⟨r,rfl⟩,n,?_⟩
  intro t ht
  have hr' (i : W) (hi : i ∈ polarImage J (T a)) :
      diff g i (w+t+x) + diff g i (w+t) = J i r := by
    have z : U x i t = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp ht) ⟨i,hi⟩
    rw [h.cg.flip,h.cg.symm] at z
    have e := second_diff _ _ (h.cg i) t x w
    rw [z] at e
    rw [← hr _ hi]
    linear_combination e - ZModModule.add_self (diff g i (w+x)) - ZModModule.add_self (diff g i w)
  rw [h.slope_change ha hv x hr',h.slope_change ha hv x hr,h.cg.symm v x t,
    ← second_diff _ _ (h.cg v) t x w]
  linear_combination ZModModule.add_self (J v r) + ZModModule.add_self (J a x) +
    ZModModule.add_self (diff f a r) + ZModModule.add_self (diff f a 0)

theorem variation_rank (ha : a ∈ minima T d) (hx : visible J f U a x)
    (hv : coefficient J (diff f a) v ≠ 0) :
    let j := finrank 𝔽 (LinearMap.range (mixed (U x) (polarImage J (T a)).subtype))
    ∃ u ∈ polarImage J (T a), u ≠ 0 ∧ finrank 𝔽 (LinearMap.range (U u)) ≤ 2*j ∧
      (U v x = 0 → finrank 𝔽 (LinearMap.range (U u)) < 2*j) := by
  let F := mixed (U x) (polarImage J (T a)).subtype
  obtain ⟨w,u,hu,n,eq⟩ := h.cell ha hx hv
  refine ⟨u,hu,n,?_,?_⟩
  · have e := isotropic_cost (U u) (LinearMap.ker F)
      (flat_isotropic h.cg u w _ (U v x) eq)
    have := F.finrank_range_add_finrank_ker
    change _ ≤ 2*finrank 𝔽 (LinearMap.range F)
    omega
  intro kill
  have e := constant_cost J h.cg u w (LinearMap.ker F)
    (fun t ht => (eq t ht).trans (LinearMap.congr_fun kill _)) (h.balanced ha hu n)
  have := F.finrank_range_add_finrank_ker
  change _ < 2*finrank 𝔽 (LinearMap.range F)
  omega

end ExactRows

end Propagation
end CubicBentDuals
