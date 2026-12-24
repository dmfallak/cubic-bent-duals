import CubicBentDuals.Isolation.TranslatedPermutation

/-!
# The translated family acts affinely modulo its common polar image
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

namespace Slice
variable (S : Slice G V) (Q : Quad G)

def image : Submodule 𝔽 V :=
  Submodule.span 𝔽 {v | ∃ x y : V, S.N (Q.pol (S.i x) (S.i y)) = v}

theorem kill (t : Y) (x y : V) : (S.image Q).mkQ ((S.quad Q t).pol x y) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x,y,rfl⟩)

def slope (t : Y) : V →ₗ[𝔽] (V ⧸ S.image Q) :=
  binaryLinear (fun z => (S.image Q).mkQ (S.f t z + S.f t 0)) fun x y => by
    have e := S.kill Q t x y
    rw [← (S.quad Q t).square 0,face,zero_add,zero_add,map_add,map_add,map_add] at e
    simp only [map_add]
    rw [add_add_add_comm ((S.image Q).mkQ (S.f t x)),ZModModule.add_self,add_zero]
    apply add_right_cancel (b := (S.image Q).mkQ (S.f t x) + (S.image Q).mkQ (S.f t y))
    rw [ZModModule.add_self]
    convert e using 1
    ac_rfl

theorem slope_apply (t : Y) (z : V) :
    S.slope Q t z = (S.image Q).mkQ (S.f t z + S.f t 0) := rfl

theorem reverse_slope (t : Y) (z : V) :
    S.slope Q t (S.f (t+S.b) z) = (S.image Q).mkQ (z + S.f t 0) := by
  have e := S.inv (t+S.b) z
  rw [add_assoc,ZModModule.add_self,add_zero] at e
  rw [slope_apply,e]

theorem stable (t : Y) : S.image Q ≤ LinearMap.ker (S.slope Q t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [← S.polar Q (t+S.b),← (S.quad Q (t+S.b)).square 0]
  simp only [face,map_add,reverse_slope,zero_add]
  abel_nf
  simp [two_smul,ZModModule.add_self]
  rw [show (4:ℤ) = 2+2 by decide,add_smul,two_smul,ZModModule.add_self]

def act (t : Y) : End 𝔽 (V ⧸ S.image Q) := (S.image Q).liftQ (S.slope Q t) (S.stable Q t)

theorem act_mk (t : Y) (z : V) :
    S.act Q t ((S.image Q).mkQ z) = (S.image Q).mkQ (S.f t z + S.f t 0) := rfl

theorem inverse (t : Y) (w : V ⧸ S.image Q) :
    S.act Q t (S.act Q (t+S.b) w) = w := by
  obtain ⟨z,rfl⟩ := (S.image Q).mkQ_surjective w
  rw [act_mk,map_add]
  change S.slope Q t (S.f (t+S.b) z + S.f (t+S.b) 0) = _
  rw [map_add,reverse_slope,reverse_slope,zero_add,← map_add,add_assoc,
    ZModModule.add_self,add_zero]

theorem motion (t : Y) (z : V) :
    (S.act Q t + S.act Q 0) ((S.image Q).mkQ z) =
      (S.image Q).mkQ (S.N (Q.pol t (S.i z))) := by
  rw [LinearMap.add_apply,act_mk,act_mk,S.affine_change Q,map_add,add_right_comm,
    ZModModule.add_self,zero_add]

def variation : Y →ₗ[𝔽] End 𝔽 (V ⧸ S.image Q) :=
  binaryLinear (fun t => S.act Q t + S.act Q 0) fun t u => by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (S.image Q).mkQ_surjective z
    rw [motion,LinearMap.add_apply,motion,motion,map_add,LinearMap.add_apply,map_add,map_add]

theorem variation_mk (t : Y) (z : V) :
    S.variation Q t ((S.image Q).mkQ z) = (S.image Q).mkQ (S.N (Q.pol t (S.i z))) :=
  S.motion Q t z

end Slice

end Cutoff
end CubicBentDuals
