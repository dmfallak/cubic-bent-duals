import CubicBentDuals.Isolation.RadicalSubspaces

/-!
# The two signed derivative equations and the affine control permutation
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace RankZero

open Propagation Isotropy
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {R S H D Z X : Submodule 𝔽 W}
  {a b : Module.End 𝔽 W} {f g : W → 𝔽}
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

/-- The paired derivative laws in the same convention as Cutoff.Splits,
with the actual permutation exposed. -/
structure Laws (J : W ≃ₗ[𝔽] Dual 𝔽 W) (f g : W → 𝔽) (H D : Submodule 𝔽 W)
    {Z X : Submodule 𝔽 W} (π : Z ≃ X) : Prop where
  left : ∀ (z : Z) (p : perp J D) (x : H), diff f x ((z:W)+p) = J x (π z)
  right : ∀ (t : X) (p : perp J H) (y : D), diff g y ((t:W)+p) = J y (π.symm t)

theorem Laws.splits {π : Z ≃ X} (s : Laws J f g H D π) : Cutoff.Splits J f g H D Z X :=
  ⟨π,s.left,s.right⟩

def translate (L : Z ≃ₗ[𝔽] X) (c : X) : Z ≃ X := L.toEquiv.trans (Equiv.addRight c)

theorem translate_apply (L : Z ≃ₗ[𝔽] X) (c : X) (z : Z) : translate L c z = L z + c := rfl

theorem label (js : ∀ x y, J x y = J y x) (cx : IsCompl X (perp J H))
    (sf : Slopes J R f a) (sub : H ≤ R) (ort : H ≤ perp J D)
    (maps : Maps H D a b) (w : W) : ∃ t : X, represents J f H w t := by
  have flat (x y) (hx : x ∈ H) (hy : y ∈ H) (v : W) : diff f x (v+y) = diff f x v := by
    rw [sf _ (sub hx) (v+y),sf _ (sub hx) v,map_add,js (a x) y,
      (mem_perp _ _ _).mp (ort hy) _ (maps.1 x hx).1,add_zero]
  obtain ⟨u,h⟩ := represent_slope J js f H flat w
  obtain ⟨⟨t,r⟩,rfl⟩ := (X.prodEquivOfIsCompl (perp J H) cx).surjective u
  refine ⟨t,fun x hx => ?_⟩
  rw [h x hx]
  change J x ((t:W)+r) = _
  rw [map_add,js x r,(mem_perp J H _).mp r.property x hx,add_zero]

variable [Fintype W]

/-- Evaluating the reverse matched row at the represented derivative
cancels exactly the same constant, even for an arbitrary linear phase. -/
theorem reverse (js : ∀ x y, J x y = J y x) (cg : Cubic g U)
    (sf : Slopes J R f a) (sub : H ≤ R) (maps : Maps H D a b)
    (loss : pairedLoss J f g < 1/4) (z t : W) (rep : represents J f H z t)
    (p : perp J H) (y : D) : diff g y (t+p) = J y z := by
  obtain ⟨hx,eq⟩ := maps.2 _ y.property
  have h := affine_match J js cg loss (b y) (a (b y)) (diff f (b y) 0)
    (sf _ (sub hx)) (t+p)
  have e := rep _ hx
  rw [sf _ (sub hx),eq] at e
  rw [eq,map_add,js _ p,(mem_perp J H _).mp p.property _ hx,add_zero,← e,twice] at h
  exact h

theorem permutation (js : ∀ x y, J x y = J y x) (cg : Cubic g U)
    (sf : Slopes J R f a) (sub : H ≤ R) (ort : H ≤ perp J D)
    (maps : Maps H D a b) (loss : pairedLoss J f g < 1/4)
    (cz : IsCompl Z (perp J D)) (cx : IsCompl X (perp J H)) :
    ∃ (L : Z ≃ₗ[𝔽] X) (c : X), Laws J f g H D (translate L c) := by
  choose l rep using fun z : Z => label js cx sf sub ort maps z
  have back (z : Z) := reverse js cg sf sub maps loss _ _ (rep z)
  have inj : Function.Injective l := by
    intro z w e
    apply unique_label J js cz
    intro y hy
    have v := back z 0 ⟨y,hy⟩
    rw [e] at v
    exact v.symm.trans (back w 0 ⟨y,hy⟩)
  let m := fun z => l z + l 0
  have add (z w : Z) : m (z+w) = m z + m w := by
    apply unique_label J js cx
    intro x hx
    have law (r : Z) : J x (m r) = J (a x) r := by
      change J x ((l r:W)+l 0) = _
      rw [map_add,← rep r _ hx,← rep 0 _ hx,Submodule.coe_zero,(sf.entry x (sub hx) _).symm]
    rw [law,Submodule.coe_add,Submodule.coe_add,map_add,map_add,law,law]
  have im : Function.Injective m := fun _ _ e => inj (add_right_cancel e)
  have dim : finrank 𝔽 Z = finrank 𝔽 X := by
    obtain ⟨e⟩ := maps.equiv
    have := e.finrank_eq
    have := dim_perp J H
    have := dim_perp J D
    have := finrank_add_eq_of_isCompl cz
    have := finrank_add_eq_of_isCompl cx
    omega
  let L := LinearEquiv.ofInjectiveOfFinrankEq (Cutoff.binaryLinear m add) im dim
  let π := translate L (l 0)
  have eq (z : Z) : π z = l z := by
    change l z + l 0 + l 0 = l z
    rw [add_assoc,ZModModule.add_self,add_zero]
  refine ⟨L,l 0,?_⟩
  change Laws J f g H D π
  constructor
  · intro z p x
    rw [eq,← rep z _ x.property,sf _ (sub x.property) (z+p),sf _ (sub x.property) z,map_add,
      js _ p,(mem_perp J D _).mp p.property _ (maps.1 _ x.property).1,add_zero]
  intro t p y
  have h := back (π.symm t) p y
  rwa [← eq,π.apply_symm_apply] at h

end RankZero
end CubicBentDuals
