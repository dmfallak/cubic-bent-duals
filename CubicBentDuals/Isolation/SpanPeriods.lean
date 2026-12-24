import CubicBentDuals.Isolation.SpanForms

/-!
# The opposite span is an M-subspace in every rank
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
namespace ExactRows
variable {J} {d s : ℕ} {a u : W} (h : ExactRows J f g T U d)
include h

theorem span_parameters (ha : a ∈ minima T d) (pos : 0 < d) :
    ∃ s, floorRank U (polarImage J (T a)) s ∧ d ≤ 2*s ∧ s < d ∧
      2*s < finrank 𝔽 (hull J f U a) ∧ finrank 𝔽 (hull J f U a) ≤ d+s := by
  let L := polarImage J (T a)
  have dim : finrank 𝔽 L = d := (image_dim _ _).trans ((mem_minima _ _ _).mp ha).2
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := 𝔽) (by omega)
  obtain ⟨x,nx⟩ := exists_ne (0:L)
  obtain ⟨u,hu,least⟩ := exists_min_image (univ.erase (0:L))
    (fun v => finrank 𝔽 (LinearMap.range (U v))) ⟨x,mem_erase.mpr ⟨nx,mem_univ _⟩⟩
  have nu : (u:W) ≠ 0 := fun e => (mem_erase.mp hu).1 (Subtype.ext e)
  obtain ⟨s,hs⟩ := h.cg.even_rank J u
  rw [← two_mul] at hs
  have lo : floorRank U (polarImage J (T a)) s := by
    intro v hv nv
    rw [← hs]
    exact least ⟨v,hv⟩ (mem_erase.mpr ⟨fun e => nv (congrArg Subtype.val e),mem_univ _⟩)
  obtain ⟨l,r⟩ := h.inside_rank ha u.property nu
  exact ⟨s,lo,by omega,by omega,h.span_dim ha lo u.property nu hs⟩

theorem image_period (ha : a ∈ minima T d) {v : W} (nv : coefficient J (diff f a) v ≠ 0)
    (x y : W) (hx : x ∈ polarImage J (U v)) (hy : y ∈ polarImage J (U v)) (w : W) :
    diff f x (w+y) = diff f x w := by
  have m := (h.matched ha nv).1
  have e := minimum_periods h.cg h.cf J h.js v
    (by rw [((mem_minima _ _ _).mp m).2]; exact h.lo) (by rw [h.cols _ m]; norm_num)
  exact (e.2 _ hx w).1 y hy

theorem span_periods (ha : a ∈ minima T d) (x y : W)
    (hx : x ∈ hull J f U a) (hy : y ∈ hull J f U a) (w : W) :
    diff f x (w+y) = diff f x w := by
  let H := hull J f U a
  by_cases pos : 0 < d
  case neg =>
    have empty : H ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro z ⟨v,nv,hz⟩
      have e := ((mem_minima _ _ _).mp (h.matched ha nv).1).2
      have zero : polarImage J (U v) = ⊥ := Submodule.finrank_eq_zero.mp
        (by rw [image_dim,e]; omega)
      exact zero ▸ hz
    rw [show y = 0 from empty hy,add_zero]
  obtain ⟨s,lo,_,_,_,cap⟩ := h.span_parameters ha pos
  have zero (t : W) : (T t).restrict H = 0 := by
    apply h.forms ha lo cap _ (fun b c => h.cf.symm t b c)
    intro v nv b c hb hc
    change T t b c = 0
    rw [h.cf.flip,h.cf.symm,← second_diff _ _ (h.cf b) c t 0,zero_add,zero_add,
      add_comm (c:W) t,h.image_period ha nv b c hb hc t]
    have e := h.image_period ha nv b c hb hc 0
    rw [zero_add] at e
    rw [e]
    linear_combination ZModModule.add_self (diff f b t) + ZModModule.add_self (diff f b 0)
  let F := child f LinearMap.id LinearMap.id w
  have c : Cubic F T := h.cf.child LinearMap.id LinearMap.id w
  let K : H ≃ₗ[𝔽] Dual 𝔽 H := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  obtain ⟨A,act⟩ := c.initial_slope H.subtype K
  let B : LinearMap.BilinForm 𝔽 H := K.toLinearMap.comp A
  have rep (b c : H) : B b c = diff f b (w+c) + diff f b w := by
    have rad : b ∈ radical T H.subtype := LinearMap.mem_ker.mpr (zero b)
    have e := act b rad c
    simp only [F,child_diff,LinearMap.id_apply,add_zero] at e
    exact e.symm
  have sym (b c : H) : B b c = B c b := by
    rw [rep,rep,diff,diff,diff,diff,add_right_comm w (c:W) (b:W)]
    ac_rfl
  have bz : B = 0 := by
    apply h.forms ha lo cap B sym
    intro v nv b c hb hc
    rw [rep,h.image_period ha nv b c hb hc w,ZModModule.add_self]
  have e := rep ⟨x,hx⟩ ⟨y,hy⟩
  rw [bz] at e
  exact add_right_cancel (e.symm.trans (ZModModule.add_self (diff f x w)).symm)

end ExactRows

end Propagation
end CubicBentDuals
