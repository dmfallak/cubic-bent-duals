import CubicBentDuals.Isolation.SlopeLift

/-!
# The strict rank cost of a constant flat for a balanced quadratic
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

omit [Fintype W] in
theorem flat_isotropic (cg : Cubic g U) (u w : W) (H : Submodule 𝔽 W) (p : Dual 𝔽 W)
    (eq : ∀ t ∈ H, diff g u (w+t) + diff g u w = p t) :
    ∀ x ∈ H, ∀ y ∈ H, U u x y = 0 := by
  intro x hx y hy
  have e := eq _ (H.add_mem hx hy)
  rw [map_add] at e
  rw [← second_diff (U u) _ (cg u) x y w,add_assoc w]
  linear_combination e + eq x hx + eq y hy - ZModModule.add_self (diff g u w) +
    ZModModule.add_self (p x) + ZModModule.add_self (p y)

omit [Fintype W] in
theorem isotropic_cost [FiniteDimensional 𝔽 W] (B : LinearMap.BilinForm 𝔽 W)
    (H : Submodule 𝔽 W) (iso : ∀ x ∈ H, ∀ y ∈ H, B x y = 0) :
    finrank 𝔽 (LinearMap.range B) + 2*finrank 𝔽 H ≤ 2*finrank 𝔽 W := by
  have e : B.restrict H = 0 := by
    ext x y
    exact iso x x.property y y.property
  have c := LabelRank.restore B H
  rwa [e,LinearMap.range_zero,finrank_bot,zero_add] at c

theorem constant_cost (cg : Cubic g U) (u w : W) (H : Submodule 𝔽 W)
    (eq : ∀ t ∈ H, diff g u (w+t) + diff g u w = 0)
    (bal : coefficient J (diff g u) 0 = 0) :
    finrank 𝔽 (LinearMap.range (U u)) + 2*finrank 𝔽 H < 2*finrank 𝔽 W := by
  let K := LinearMap.ker (U u)
  have iso := flat_isotropic cg u w H 0 eq
  have big : ∀ x ∈ H ⊔ K, ∀ y ∈ H ⊔ K, U u x y = 0 := by
    intro x hx y hy
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sup.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hy
    rw [map_add (U u),LinearMap.mem_ker.mp ht,add_zero,map_add,iso s hs a ha,cg.symm u s b,
      LinearMap.mem_ker.mp hb]
    rfl
  have le := isotropic_cost (U u) _ big
  have strict : H < H ⊔ K := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro inc
    obtain ⟨v,nv⟩ := exists_entry J (diff g u)
    have nz : labelSum LinearMap.id (diff g u) (J v) 0 ≠ 0 := by simpa [coefficient] using nv
    have m : v ∈ polarImage J (U u) := by
      rw [Width.annihilator J cg,mem_dualAnnihilator]
      intro x hx
      have ker : ((U u).comp LinearMap.id LinearMap.id) x = 0 := by
        ext t
        exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) t
      have e := radical_value (U u) LinearMap.id _ (cg u) _ 0 nz x ker (cg.symm u)
      have p := second_diff _ _ (cg u) x w 0
      rw [LinearMap.id_apply,zero_add] at e
      rw [zero_add,zero_add,LinearMap.mem_ker.mp hx,add_comm x w] at p
      have k : diff g u (w+x) + diff g u w = 0 := eq x (inc ((show K ≤ H ⊔ K from le_sup_right) hx))
      change _ = (0:𝔽) at p
      linear_combination p - e - k
    have n := (support_add J cg nv v).mpr m
    rw [ZModModule.add_self,bal] at n
    exact n rfl
  have := finrank_lt_finrank_of_lt strict
  omega

end Propagation
end CubicBentDuals
