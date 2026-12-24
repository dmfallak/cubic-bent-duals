import CubicBentDuals.Isolation.CheckConvolution

/-!
# Exact incidence at the joint minimum and the affine supports
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

theorem support_add (cf : Cubic f T) {a v : W} (hv : coefficient J (diff f a) v ≠ 0) (u : W) :
    coefficient J (diff f a) (u+v) ≠ 0 ↔ u ∈ polarImage J (T a) := by
  have nz : labelSum LinearMap.id (diff f a) (J v) 0 ≠ 0 := by simpa [coefficient] using hv
  have h := allowed_frequencies (T a) LinearMap.id (diff f a) (cf a) (cf.symm a)
    (J v) 0 nz (J (u+v))
  rw [map_add,add_assoc,ZModModule.add_self,add_zero] at h
  rw [Width.annihilator J cf]
  refine Iff.trans ?_ h
  constructor
  · intro n
    exact ⟨0,by simpa [coefficient,map_add] using n⟩
  rintro ⟨z,n⟩
  have e := move_child LinearMap.id (diff f a) (J u + J v) 0 z
  rw [LinearMap.id_apply,zero_add] at e
  rw [e] at n
  simpa [coefficient,map_add] using (mul_ne_zero_iff.mp n).2

structure ExactRows (f g : W → 𝔽) (T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (d : ℕ) : Prop where
  cf : Cubic f T
  cg : Cubic g U
  js : ∀ x y, J x y = J y x
  lo : ∀ x ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T x))
  hi : ∀ x ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U x))
  rows : ∀ x ∈ minima T d, rowCheck J f g x = 1
  cols : ∀ x ∈ minima U d, rowCheck J g f x = 1

namespace ExactRows
variable {J} {d : ℕ} {a u v : W} (h : ExactRows J f g T U d)
include h

theorem swap : ExactRows J g f U T d :=
  ⟨h.cg,h.cf,h.js,h.hi,h.lo,h.cols,h.rows⟩

omit h in
theorem of_near (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (lo : ∀ x ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T x)))
    (hi : ∀ x ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U x)))
    (near : pairedLoss J f g ≤ 1/2^30) : ExactRows J f g T U d := by
  refine ⟨cf,cg,js,lo,hi,?_,?_⟩
  · intro x hx
    exact near_minimum_exact cf cg J js x (by rw [((mem_minima _ _ _).mp hx).2]; exact hi) near
  intro x hx
  rw [pairedLoss_swap J js] at near
  exact near_minimum_exact cg cf J js x (by rw [((mem_minima _ _ _).mp hx).2]; exact lo) near

theorem matched (ha : a ∈ minima T d) (hv : coefficient J (diff f a) v ≠ 0) :
    v ∈ minima U d ∧ coefficient J (diff g v) a = coefficient J (diff f a) v := by
  obtain ⟨na,dim⟩ := (mem_minima _ _ _).mp ha
  have b := alignment_local h.cf h.cg J a na d dim h.hi
  rw [h.rows _ ha,sub_self,mul_zero,zero_mul] at b
  have zero : (missed J f g U a d).card ≤ 0 := by exact_mod_cast b
  have m : v ≠ 0 ∧ finrank 𝔽 (LinearMap.range (U v)) = d ∧
      coefficient J (diff g v) a = coefficient J (diff f a) v :=
    of_not_not (fun n => (not_lt_of_ge zero) (card_pos.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _,hv,n⟩⟩))
  exact ⟨(mem_minima _ _ _).mpr ⟨m.1,m.2.1⟩,m.2.2⟩

theorem same (ha : a ∈ minima T d) (hv : v ∈ minima U d) :
    coefficient J (diff f a) v = coefficient J (diff g v) a := by
  by_cases n : coefficient J (diff f a) v = 0
  · by_cases m : coefficient J (diff g v) a = 0
    · exact n.trans m.symm
    exact (h.swap.matched hv m).2
  exact (h.matched ha n).2.symm

theorem additive (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a)) (y v : W)
    (hv : coefficient J (diff f a) v ≠ 0) :
    diff g (u+v) y = diff g u y + diff g v y := by
  have b := minimum_periods h.cf h.cg J h.js a
    (by rw [((mem_minima _ _ _).mp ha).2]; exact h.hi) (by rw [h.rows _ ha]; norm_num)
  rw [← (b.2 u hu y).2 v hv]
  simp only [diff,add_assoc,add_comm u v]
  linear_combination -ZModModule.add_self (g (y+v))

theorem support_additive (ha : a ∈ minima T d) (y v w : W)
    (hv : coefficient J (diff f a) v ≠ 0) (hw : coefficient J (diff f a) w ≠ 0) :
    diff g v y + diff g w y = diff g (v+w) y := by
  have k : v+w ∈ polarImage J (T a) := (support_add J h.cf hw _).mp
    (by rwa [add_assoc,ZModModule.add_self,add_zero])
  have b := h.additive ha k y w hw
  rw [add_assoc,ZModModule.add_self,add_zero] at b
  rw [b,add_assoc,ZModModule.add_self,add_zero]

end ExactRows

end Propagation
end CubicBentDuals
