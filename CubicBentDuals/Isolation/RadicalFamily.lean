import CubicBentDuals.Isolation.DenseIsotropy
import CubicBentDuals.Isolation.ChildRadical

/-!
# Affine families of slopes and their signed matches on the two radicals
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

/-- The label dependence required for unit isolation. The linear and
constant terms of individual phases are unrestricted. -/
def AffineQuadratics {I : Type*} [AddCommGroup I] (f : I → W → 𝔽) : Prop :=
  ∀ x t, Aff (fun i => diff (f i) x t + diff (f i) x 0)

def Slopes (J : W ≃ₗ[𝔽] Dual 𝔽 W) (R : Submodule 𝔽 W) (f : W → 𝔽)
    (a : Module.End 𝔽 W) : Prop :=
  ∀ x ∈ R, ∀ t, diff f x t = diff f x 0 + J (a x) t

theorem Slopes.entry (h : Slopes J R f a) (x) (hx : x ∈ R) (t : W) :
    J (a x) t = diff f x t + diff f x 0 := by
  rw [h x hx,add_comm _ (diff f x 0),twice]

theorem Slopes.alt (h : Slopes J R f a) (x) (hx : x ∈ R) : J (a x) x = 0 := by
  rw [h.entry _ hx]
  simp only [diff,ZModModule.add_self,zero_add,add_comm (f x) (f 0)]

theorem Slopes.symm (h : Slopes J R f a) (x) (hx : x ∈ R) (y) (hy : y ∈ R) :
    J (a x) y = J (a y) x := by
  rw [h.entry _ hx,h.entry _ hy]
  simp only [diff,zero_add,add_comm x y]
  abel

/-- Extend the maps off the radical using a single fixed projection,
preserving affinity of the entire family. -/
theorem family_slopes {I : Type*} [AddCommGroup I] (J : W ≃ₗ[𝔽] Dual 𝔽 W)
    {f : I → W → 𝔽} (cf : ∀ i, Cubic (f i) T) (af : AffineQuadratics f) :
    ∃ A : I → Module.End 𝔽 W, Aff A ∧ ∀ i, Slopes J (LinearMap.ker T) (f i) (A i) := by
  let K := LinearMap.ker T
  obtain ⟨L,c⟩ := K.exists_isCompl
  let p := K.projectionOnto L c
  choose A e using fun i => (cf i).initial_slope LinearMap.id J
  have val (i : I) (x : K) (t : W) : J (A i x) t = diff (f i) x t + diff (f i) x 0 := by
    apply Eq.symm
    apply e i
    apply LinearMap.mem_ker.mpr
    ext u v
    exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) u) v
  let B := fun i => A i ∘ₗ K.subtype ∘ₗ p
  have law (i x t) : J (B i x) t = diff (f i) (p x) t + diff (f i) (p x) 0 :=
    val i _ t
  refine ⟨B,?_,?_⟩
  · intro s i j
    apply LinearMap.ext
    intro x
    apply J.injective
    ext t
    simp only [LinearMap.add_apply,map_add,law]
    exact af _ _ s i j
  intro i x hx t
  have hx' : p x = ⟨x,hx⟩ := projectionOnto_apply_of_mem_left c hx
  rw [law,hx']
  exact (show ∀ b d : 𝔽, b = d + (b+d) by decide) _ _

/-- Both slopes restrict to inverse maps on a live label. -/
structure Matched (J : W ≃ₗ[𝔽] Dual 𝔽 W) (R S : Submodule 𝔽 W)
    (a b : Module.End 𝔽 W) : Prop where
  left : Cutoff.InverseFamily.Acts R S a b
  right : Cutoff.InverseFamily.Acts S R b a
  symm : ∀ x ∈ R, ∀ y ∈ R, J (a x) y = J (a y) x

variable [Fintype W]

theorem acts (js : ∀ x y, J x y = J y x) (cg : Cubic g U)
    (sf : Slopes J R f a) (sg : Slopes J (LinearMap.ker U) g b)
    (loss : pairedLoss J f g < 1/4) :
    Cutoff.InverseFamily.Acts R (LinearMap.ker U) a b := by
  intro x hx
  have e := affine_match J js cg loss x (a x) (diff f x 0) (sf x hx)
  have ha : a x ∈ LinearMap.ker U := by
    apply LinearMap.mem_ker.mpr
    ext t v
    have h := cg (a x) t v
    simp only [e,map_add,map_zero,add_zero] at h
    rw [add_add_add_comm (diff f x 0),ZModModule.add_self,zero_add,
      add_comm _ (diff f x 0)] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  refine ⟨ha,J.injective ?_⟩
  ext t
  have z := sg _ ha t
  rw [e,e 0,map_zero,add_zero] at z
  exact (add_left_cancel z).symm

theorem matched (js : ∀ x y, J x y = J y x) (cf : Cubic f T) (cg : Cubic g U)
    (sf : Slopes J (LinearMap.ker T) f a) (sg : Slopes J (LinearMap.ker U) g b)
    (loss : pairedLoss J f g < 1/4) :
    Matched J (LinearMap.ker T) (LinearMap.ker U) a b :=
  ⟨acts js cg sf sg loss,acts js cf sg sf (by rw [pairedLoss_swap J js]; exact loss),sf.symm⟩

end RankZero
end CubicBentDuals
