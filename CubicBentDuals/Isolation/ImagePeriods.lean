import CubicBentDuals.Isolation.IsotropicSlopes
import CubicBentDuals.Isolation.PureVertical

/-!
# Periods of every directional derivative in the polar image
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
  {F : W → 𝔽}

theorem full_radical (h : Cubic F U)
    [FiniteDimensional 𝔽 V] (zero : finrank 𝔽 V = 0)
    (kill : ∀ x ∈ radical U L.subtype, LinearMap.range L.subtype ≤ LinearMap.ker (U x))
    (pure : ∀ s t u, U (Box.z (C.coordinates S) s)
        (Box.z (C.coordinates S) t) (Box.z (C.coordinates S) u) = 0) :
    ∀ x : L, x ∈ radical U L.subtype := by
  have : Subsingleton V := finrank_zero_iff.mp zero
  let z := Box.z (C.coordinates S)
  let x (β : Dual 𝔽 Z) : W := S.e (0,0,β)
  have expr (t : Z) (v : V) (β : Dual 𝔽 Z) : (S.e (t,v,β):W) = z t + x β := by
    have zz : z t = (S.e (t,0,0):W) := C.lifted S t 0 0
    unfold x
    rw [zz,← Submodule.coe_add,← map_add,Subsingleton.elim v 0]
    simp
  have van (β : Dual 𝔽 Z) (v : L) : U (x β) v = 0 :=
    LinearMap.mem_ker.mp (kill _ (S.inc β) ⟨v,rfl⟩)
  have drop (a b : L) (t : Z) (v : V) (β : Dual 𝔽 Z) :
      U a b (S.e (t,v,β)) = U a b (z t) := by
    rw [expr,map_add,h.symm _ _ (x β),h.flip _ (x β),van]
    exact add_zero _
  intro a
  apply LinearMap.mem_ker.mpr
  ext b c
  change U a b c = 0
  obtain ⟨⟨s,v,α⟩,rfl⟩ := S.e.surjective a
  obtain ⟨⟨t,w,β⟩,rfl⟩ := S.e.surjective b
  obtain ⟨⟨u,r,γ⟩,rfl⟩ := S.e.surjective c
  rw [drop,expr s,map_add U,LinearMap.add_apply,van,add_zero]
  have zz : z s = (S.e (s,0,0):W) := C.lifted S s 0 0
  rw [expr t,map_add (U (z s)),LinearMap.add_apply,h.flip _ (x β),
    show U (x β) (z s) = 0 by rw [zz,van],LinearMap.zero_apply,add_zero]
  exact pure s t u

theorem periods (g : W → 𝔽)
    (sl : ∀ x : L, ∀ y : Y,
      (∀ t : L, diff (C.corrected g) x ((y:W)+t) = diff (C.corrected g) x y + C.K x t) ∧
      diff (C.corrected g) x ((y+C.b:Y):W) = diff (C.corrected g) x y) :
    ∀ x : L, ∀ w, (∀ t : L, diff g x (w+t) = diff g x w) ∧
      ∀ v, coefficient K q v ≠ 0 → diff g x (w+v) = diff g x w := by
  intro x w
  have cancel (y : Y) (t : L) :
      diff (C.corrected g) x ((y:W)+t) =
        diff g x ((y:W)+t) + C.Q x + C.K x t := by
    have e (s : L) : C.corrected g ((y:W)+s) = g ((y:W)+s) + C.Q s := C.at_label g y s
    rw [diff,add_assoc,← Submodule.coe_add,e,e,C.quad,C.symm t x,diff,Submodule.coe_add,
      ← add_assoc (y:W)]
    linear_combination ZModModule.add_self (C.Q t)
  have base (y : Y) (t : L) : diff g x ((y:W)+t) + C.Q x = diff (C.corrected g) x y :=
    add_right_cancel ((cancel y t).symm.trans ((sl x y).1 t))
  obtain ⟨⟨y,s⟩,rfl⟩ := (Y.prodEquivOfIsCompl L C.compl).surjective w
  change (∀ t : L, diff g x ((y:W)+s+t) = diff g x ((y:W)+s)) ∧
    ∀ v, coefficient K q v ≠ 0 → diff g x ((y:W)+s+v) = diff g x ((y:W)+s)
  constructor
  · intro t
    rw [add_assoc,← Submodule.coe_add]
    exact add_right_cancel ((base y (s+t)).trans (base y s).symm)
  intro v hv
  obtain ⟨⟨b,t⟩,rfl⟩ := (Y.prodEquivOfIsCompl L C.compl).surjective v
  change coefficient K q ((b:W)+t) ≠ 0 at hv
  have be : b = C.b := by
    by_contra bad
    rw [C.row,ite_eq_right bad] at hv
    exact hv rfl
  subst b
  change diff g x ((y:W)+s+((C.b:W)+t)) = _
  rw [add_add_add_comm,← Submodule.coe_add,← Submodule.coe_add]
  exact add_right_cancel ((base (y+C.b) (s+t)).trans (((sl x y).2).trans (base y s).symm))

end ImageChart

end CubicBentDuals
