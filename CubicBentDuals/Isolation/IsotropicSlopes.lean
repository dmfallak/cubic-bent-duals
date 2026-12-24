import CubicBentDuals.Isolation.BoxShear
import CubicBentDuals.Isolation.IsotropicFrame

/-!
# Obtaining the quadratic shift and the full subspace formula from radical slopes
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

namespace ImageChart
variable [Fintype W] {L Y : Submodule 𝔽 W} {q : W → 𝔽}
  {K : W ≃ₗ[𝔽] Dual 𝔽 W} (C : ImageChart K q L Y)
  {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}
  (S : Isotropic.Axes C.K (radical U L.subtype) V Z)

noncomputable def coordinates : ((Y × Z) × V × Dual 𝔽 Z) ≃ₗ[𝔽] W :=
  ((LinearEquiv.prodAssoc 𝔽 Y Z (V × Dual 𝔽 Z)).trans
    ((LinearEquiv.refl 𝔽 Y).prodCongr S.e)).trans (Y.prodEquivOfIsCompl L C.compl)

theorem coord (y : Y) (t : Z) (v : V) (x : Dual 𝔽 Z) :
    C.coordinates S ((y,t),v,x) = (y:W) + S.e (t,v,x) := rfl

theorem lifted (t : Z) (v : V) (x : Dual 𝔽 Z) :
    C.coordinates S ((0,t),v,x) = (S.e (t,v,x):W) := by rw [coord,Submodule.coe_zero,zero_add]

theorem complete (v : V) (full : ∀ t a x s u y, U (Box.i (C.coordinates S) v)
    (C.coordinates S ((0,t),a,x)) (C.coordinates S ((0,s),u,y)) = 0) : v = 0 := by
  apply S.max
  apply LinearMap.mem_ker.mpr
  ext r s
  obtain ⟨⟨t,a,x⟩,rfl⟩ := S.e.surjective r
  obtain ⟨⟨w,b,y⟩,rfl⟩ := S.e.surjective s
  have e := full t a x w b y
  change U (C.coordinates S ((0,0),v,0)) _ _ = 0 at e
  rw [lifted,lifted,lifted] at e
  exact e

theorem axes_form [FiniteDimensional 𝔽 Z] (F : W → 𝔽)
    (sl : ∀ x ∈ radical U L.subtype, ∀ y : Y,
      (∀ t : L, diff F x ((y:W)+t) = diff F x y + C.K x t) ∧
      diff F x ((y+C.b:Y):W) = diff F x y) :
    ∃ l : Y → Z, (∀ y, l (y+C.b) = l y) ∧
      ∀ (r : Y × Z) v x, F (C.coordinates S (r,v,x)) =
        x (r.2 + l r.1) + F (C.coordinates S (r,v,0)) := by
  let X (x : Dual 𝔽 Z) := S.e (0,0,x)
  have orth (x : Dual 𝔽 Z) (t : Z) (v : V) (a : Dual 𝔽 Z) :
      C.K (X x) (S.e (t,v,a)) = x t := by simp [X,S.pair]
  let f (y : Y) (x : Dual 𝔽 Z) := diff F (X x) y
  have add (y : Y) (x u : Dual 𝔽 Z) : f y (x+u) = f y x + f y u := by
    have e := (sl _ (S.inc x) y).1 (S.e (0,0,u))
    change diff F (X x) ((y:W)+X u) = f y x + C.K (X x) (S.e (0,0,u)) at e
    rw [orth,map_zero,add_zero] at e
    change diff F (X (x+u)) y = f y x + diff F (X u) y
    rw [show X (x+u) = X u + X x by
      unfold X; rw [← map_add]; simp [add_comm],Submodule.coe_add,diff,← add_assoc,← e,diff,diff]
    linear_combination -ZModModule.add_self (F ((y:W) + X u))
  let P (y : Y) : Dual 𝔽 (Dual 𝔽 Z) := {
    toFun := f y
    map_add' := add y
    map_smul' := by
      intro a t
      have zero : f y 0 = 0 := by simpa [ZModModule.add_self] using add y 0 0
      rcases (show ∀ b : 𝔽, b = 0 ∨ b = 1 by decide) a with rfl|rfl <;> simp [zero] }
  let l (y : Y) := (evalEquiv 𝔽 Z).symm (P y)
  have val (y : Y) (x : Dual 𝔽 Z) : x (l y) = f y x :=
    LinearMap.congr_fun ((evalEquiv 𝔽 Z).apply_symm_apply (P y)) x
  refine ⟨l,?_,?_⟩
  · intro y
    apply (evalEquiv 𝔽 Z).injective
    ext x
    change x (l (y+C.b)) = x (l y)
    rw [val,val]
    exact (sl _ (S.inc x) y).2
  rintro ⟨y,t⟩ v x
  have e := (sl _ (S.inc x) y).1 (S.e (t,v,0))
  change diff F (X x) ((y:W)+S.e (t,v,0)) = f y x + C.K (X x) (S.e (t,v,0)) at e
  rw [diff,add_assoc,← Submodule.coe_add,show S.e (t,v,0)+X x = S.e (t,v,x) by
    unfold X; rw [← map_add]; simp,orth,← val] at e
  rw [coord,coord,map_add]
  dsimp only
  linear_combination e - ZModModule.add_self (F ((y:W)+S.e (t,v,0)))

end ImageChart

end CubicBentDuals
