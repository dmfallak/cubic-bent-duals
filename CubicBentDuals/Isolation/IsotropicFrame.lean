import CubicBentDuals.Isolation.IsotropicPartner

/-!
# A hyperbolic splitting with no remaining directions of the given radical
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

namespace Isotropic

structure Axes (K : W ≃ₗ[𝔽] Dual 𝔽 W) (R : Submodule 𝔽 W) (V Z : Type*)
    [AddCommGroup V] [Module 𝔽 V] [AddCommGroup Z] [Module 𝔽 Z] where
  e : (Z × V × Dual 𝔽 Z) ≃ₗ[𝔽] W
  J : V ≃ₗ[𝔽] Dual 𝔽 V
  pair : ∀ z v x t u y, K (e (z,v,x)) (e (t,u,y)) = x t + y z + J v u
  symm : ∀ v w, J v w = J w v
  inc : ∀ x, e (0,0,x) ∈ R
  max : ∀ v, e (0,v,0) ∈ R → v = 0

variable [FiniteDimensional 𝔽 W] (K : W ≃ₗ[𝔽] Dual 𝔽 W) (R : Submodule 𝔽 W)
  (symm : ∀ x y, K x y = K y x)

include symm in
private theorem split [FiniteDimensional 𝔽 Z] (z : Z →ₗ[𝔽] W) (x : Dual 𝔽 Z →ₗ[𝔽] W)
    (pair : ∀ t a, K (z t) (x a) = a t)
    (xx : ∀ a b, K (x a) (x b) = 0) (zz : ∀ s t, K (z s) (z t) = 0)
    (inside : ∀ a, x a ∈ R)
    (stop : ∀ w ∈ R, (∀ a, K w (x a) = 0) → ∃ a, x a = w) :
    ∃ H : Submodule 𝔽 W, Nonempty (Axes K R H Z) := by
  let H : Submodule 𝔽 W := {
    carrier := {w | (∀ a, K w (x a) = 0) ∧ ∀ t, K w (z t) = 0}
    zero_mem' := by simp
    add_mem' := by
      intro s t hs ht
      exact ⟨fun a => by rw [map_add,LinearMap.add_apply,hs.1,ht.1,zero_add],
        fun a => by rw [map_add,LinearMap.add_apply,hs.2,ht.2,zero_add]⟩
    smul_mem' := by
      intro c w hw
      exact ⟨fun a => by rw [map_smul,LinearMap.smul_apply,hw.1,smul_zero],
        fun a => by rw [map_smul,LinearMap.smul_apply,hw.2,smul_zero]⟩ }
  let f : (Z × H × Dual 𝔽 Z) →ₗ[𝔽] W :=
    z.coprod (H.subtype.coprod x)
  have fx (t : Z) (v : H) (a b : Dual 𝔽 Z) : K (f (t,v,a)) (x b) = b t := by
    change K (z t + ((v:W) + x a)) (x b) = _
    rw [map_add,map_add K,LinearMap.add_apply,LinearMap.add_apply,pair,v.property.1,xx,
      zero_add,add_zero]
  have fz (t : Z) (v : H) (a : Dual 𝔽 Z) (s : Z) : K (f (t,v,a)) (z s) = a s := by
    change K (z t + ((v:W) + x a)) (z s) = _
    rw [map_add,map_add K,LinearMap.add_apply,LinearMap.add_apply,zz,v.property.2,
      symm (x a),pair,zero_add,zero_add]
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨t,v,a⟩ h
    have zero := LinearMap.mem_ker.mp h
    have t0 : t = 0 := (Module.forall_dual_apply_eq_zero_iff 𝔽 t).mp (fun b => by
      rw [← fx t v a b,zero,map_zero]; rfl)
    have a0 : a = 0 := by ext s; rw [← fz t v a s,zero,map_zero]; rfl
    subst t a
    change z 0 + ((v:W) + x 0) = 0 at zero
    rw [map_zero,map_zero,add_zero,zero_add] at zero
    rw [show v = 0 from Subtype.ext zero]
    exact Submodule.zero_mem _
  have onto : Function.Surjective f := by
    intro w
    let t := (evalEquiv 𝔽 Z).symm ((K w).comp x)
    let a := (K w).comp z
    have ev (b : Dual 𝔽 Z) : b t = K w (x b) :=
      LinearMap.congr_fun ((evalEquiv 𝔽 Z).apply_symm_apply ((K w).comp x)) b
    have mem : w - f (t,0,a) ∈ H := by
      constructor
      · intro b
        rw [map_sub,LinearMap.sub_apply,fx,ev,sub_self]
      intro s
      rw [map_sub,LinearMap.sub_apply,fz]
      exact sub_self _
    refine ⟨(t,⟨_,mem⟩,a),?_⟩
    change z t + (w - (z t + ((↑(0:H):W) + x a)) + x a) = w
    rw [Submodule.coe_zero]
    abel
  let B := LinearMap.BilinForm.comp K.toLinearMap H.subtype H.subtype
  have bi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    apply Subtype.ext
    apply K.injective
    ext w
    obtain ⟨⟨t,v,a⟩,rfl⟩ := onto w
    have zero : K u v = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
    change K u (z t + ((v:W) + x a)) = K 0 _
    rw [map_add,map_add,u.property.2,u.property.1,zero,add_zero,add_zero,map_zero]
    rfl
  let J := LinearEquiv.ofInjectiveOfFinrankEq B bi Subspace.dual_finrank_eq.symm
  let e := LinearEquiv.ofBijective f ⟨inj,onto⟩
  refine ⟨H,⟨⟨e,J,?_,fun v w => symm v w,?_,?_⟩⟩⟩
  · intro t v a s u b
    change K (f (t,v,a)) (z s + ((u:W) + x b)) = a s + b t + K v u
    rw [map_add,map_add,fx,fz,symm _ u]
    change a s + (K u (z t + ((v:W) + x a)) + b t) = _
    rw [map_add,map_add,u.property.2,u.property.1,zero_add,add_zero,symm u v,add_comm _ (b t),
      ← add_assoc]
  · intro a
    change z 0 + ((↑(0:H):W) + x a) ∈ R
    simpa using inside a
  intro v hv
  have h : (v:W) ∈ R := by
    change z 0 + ((v:W) + x 0) ∈ R at hv
    simpa using hv
  obtain ⟨a,ha⟩ := stop v h v.property.1
  have az : a = 0 := by
    ext s
    rw [← pair s a,ha,symm]
    exact v.property.2 s
  apply Subtype.ext
  rw [← ha,az,map_zero]
  rfl

include symm in
theorem axes [Fintype W] (alt : ∀ x, K x x = 0) :
    ∃ X H : Submodule 𝔽 W, Nonempty (Axes K R H (Dual 𝔽 X)) := by
  obtain ⟨X,hx,iso,max⟩ := maximal K symm alt R
  obtain ⟨z,pair,zz⟩ := partner K symm alt X iso
  let x := X.subtype.comp (evalEquiv 𝔽 X).symm.toLinearMap
  refine ⟨X,split K R symm z x ?_ (fun a b => iso _ _) zz
    (fun a => hx (Subtype.property _)) ?_⟩
  · intro t a
    exact (pair t _).trans (LinearMap.congr_fun ((evalEquiv 𝔽 X).apply_symm_apply a) t)
  have eq (s : X) : x (evalEquiv 𝔽 X s) = s :=
    congrArg X.subtype ((evalEquiv 𝔽 X).symm_apply_apply s)
  intro w hw orth
  have m := max w hw (fun s => by rw [← eq s]; exact orth _)
  exact ⟨evalEquiv 𝔽 X ⟨w,m⟩,eq _⟩

end Isotropic

end CubicBentDuals
