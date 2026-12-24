import CubicBentDuals.Isolation.SlopeCount

/-!
# Representing the slope by labels in any complementary space
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

structure Labels (J : W ≃ₗ[𝔽] Dual 𝔽 W) (f : W → 𝔽) (H X : Submodule 𝔽 W) where
  compl : IsCompl X (perp J H)
  l : W → X
  rep : ∀ x, represents J f H x (l x)
  onto : Function.Surjective l

omit [Fintype W] in
theorem unique_label (js : ∀ x y, J x y = J y x)
    {H X : Submodule 𝔽 W} (comp : IsCompl X (perp J H))
    {t u : X} (eq : ∀ z ∈ H, J z t = J z u) : t = u := by
  have sub : (t:W) - u ∈ perp J H := by
    rw [mem_perp]
    intro z hz
    rw [js,map_sub,eq z hz,sub_self]
  exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp comp.disjoint _
    (X.sub_mem t.property u.property) sub))

namespace ExactRows
variable {J} {d : ℕ} {a r : W} {X : Submodule 𝔽 W} (h : ExactRows J f g T U d)
include h

theorem labels (ha : a ∈ minima T d) (comp : IsCompl X (perp J (hull J f U a))) :
    Nonempty (Labels J f (hull J f U a) X) := by
  let H := hull J f U a
  have ex (x : W) : ∃ t : X, represents J f H x t := by
    obtain ⟨y,hy⟩ := h.first_slope ha x
    obtain ⟨⟨t,b⟩,rfl⟩ := (X.prodEquivOfIsCompl (perp J H) comp).surjective y
    refine ⟨t,fun z hz => ?_⟩
    rw [hy z hz]
    change J z ((t:W)+b) = _
    rw [map_add,h.js z b,(mem_perp J H _).mp b.property z hz,add_zero]
  choose l rep using ex
  refine ⟨⟨comp,l,rep,?_⟩⟩
  intro t
  obtain ⟨x,hx⟩ := h.onto ha t
  exact ⟨x,unique_label J h.js comp (fun z hz => ((rep x) z hz).symm.trans (hx z hz))⟩

theorem no_collision (ha : a ∈ minima T d) (D : Labels J f (hull J f U a) X)
    (x : W) (hx : D.l (x+r) = D.l x) : r ∈ LinearMap.ker (T a) := by
  rw [← perp_image J h.cf h.js,mem_perp]
  intro z hz
  have e := h.projection ha (D.rep (x+r)) z hz
  rw [hx,h.projection ha (D.rep x) z hz,map_add] at e
  rw [h.js]
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem moved (D : Labels J f (hull J f U a) X) (hr : r ∉ stabilizer D.l) :
    ∃ x y, change J f (hull J f U a) r x y ∧ visible J f U a y := by
  change ¬ ∀ x, D.l (x+r) = D.l x at hr
  push Not at hr
  obtain ⟨x,hx⟩ := hr
  let y := D.l (x+r) + D.l x
  refine ⟨x,y,?_,?_⟩
  · intro z hz
    rw [D.rep _ _ hz,D.rep _ _ hz]
    exact (map_add (J z) _ _).symm
  rw [← detected J h.cg h.js]
  intro n
  have eq : (y:W) = 0 := Submodule.disjoint_def.mp D.compl.disjoint _ y.property n
  exact hx (add_right_cancel ((show y = 0 from Subtype.ext eq).trans (ZModModule.add_self _).symm))

end ExactRows

end Propagation
end CubicBentDuals
