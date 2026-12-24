import CubicBentDuals.Isolation.SimplePencil
import CubicBentDuals.Isolation.AffineTests

/-!
# Removal of twists on the retained fibres
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

variable [Fintype V] {J : LinearMap.BilinForm 𝔽 V}
variable {I : Type*} [AddCommGroup I] {A B : I → Module.End 𝔽 V}

/-- The affine, unpermuted case at an arbitrary successful base. -/
theorem affine_simple (a : Aff A) (b : Aff B) (inv : ∀ i, A i * B i = 1)
    (irr : Simple A) (alt : ∀ v, J v v = 0) (ax : ∀ i v, J (A i v) v = 0)
    (i : I) (e : A i = 1) : J = 0 := by
  let x := fun s => A (i+s) + A i
  let u := fun s => B (i+s) + B i
  have k : B i = 1 := by simpa [e] using inv i
  have h : Directions x u := by
    refine ⟨a.linear i,b.linear i,fun s => ?_⟩
    simp only [x,u,e,k,add_comm _ (1 : Module.End 𝔽 V),twice,inv]
  apply h.simple_zero _ alt
  · intro s v
    simp [x,ax]
  intro M m
  apply irr
  intro j
  have l := (m (j-i)).add (stable_one (M := M))
  simpa only [x,e,add_sub_cancel,add_assoc,ZModModule.add_self,add_zero] using l

variable {T S : Type*} [AddCommGroup T] [Module 𝔽 T] [Fintype T]
  [AddCommGroup S] [Module 𝔽 S]
  {a b : T → Module.End 𝔽 V} {x u : S → Module.End 𝔽 V}
  {R : T → S ≃ₗ[𝔽] S} {P : T → Prop}

omit [Module 𝔽 T] [Module 𝔽 S] [AddCommGroup S] [Fintype V] [Fintype T] in
theorem inverse_extension (af : Aff a) (k : joint x = ⊥)
    (ab : ∀ t, P t → a t * b t = 1)
    (inv : ∀ t, P t → ∀ s, (a t+x s)*(b t+u s) = 1) :
    ∃ c : T → Module.End 𝔽 V, Aff c ∧ ∀ t, P t → c t = b t := by
  let X : V →ₗ[𝔽] (S → V) := LinearMap.pi x
  have ker : LinearMap.ker X = ⊥ := by
    rw [← k]
    ext v
    rw [mem_joint,LinearMap.mem_ker,funext_iff]
    rfl
  obtain ⟨L,l⟩ := LinearMap.exists_leftInverse_of_injective X ker
  let c (t : T) := L ∘ₗ (LinearMap.pi (fun s => a t * u s + x s * u s))
  refine ⟨c,?_,?_⟩
  · intro r i j
    have d (v : V) (t : T) : c (t+r) v + c t v =
        L (fun s => ((a (t+r) + a t) * u s) v) := by
      unfold c
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_add]
      congr 1
      funext s
      simp only [Pi.add_apply,LinearMap.pi_apply,add_mul,LinearMap.add_apply]
      rw [add_add_add_comm,ZModModule.add_self,add_zero]
    ext v
    rw [LinearMap.add_apply,LinearMap.add_apply,d,d,af r i j]
  intro t p
  ext v
  have eq : (LinearMap.pi (fun s => a t * u s + x s * u s)) v = X (b t v) := by
    funext s
    exact LinearMap.congr_fun (expand (ab t p) (inv t p s)).symm v
  rw [show c t v = _ from LinearMap.comp_apply _ _ _,eq]
  exact LinearMap.congr_fun l _

omit [Module 𝔽 T] in
theorem joint_trivial (h : Directions x u) (af : Aff a) (den : Dense 4 P)
    (ab : ∀ t, P t → a t * b t = 1)
    (inv : ∀ t, P t → ∀ s, (a t+x s)*(b t+u (R t s)) = 1)
    (irr : Simple (fun z : T × S => a z.1 + x z.2))
    {ι : Type*} (d : ι → S)
    (cl : ∀ t, P t → ∀ v, (∀ i, x (d i) v = 0) → ∀ i, x (R t (d i)) v = 0)
    (ne : joint (fun i => x (d i)) ≠ ⊥) : ∀ i, x (d i) = 0 := by
  have st := den.stable af (fun t pt => h.stable_outer d (R t) (ab t pt) (inv t pt) (cl t pt))
  have top := irr _ (fun z => (st z.1).add (h.stable_joint d z.2)) ne
  intro i
  exact LinearMap.ext (fun v => (mem_joint _ v).mp (top.ge mem_top) i)

omit [Module 𝔽 T] in
theorem layer (h : Directions x u) (af : Aff a) (den : Dense 4 P)
    (ab : ∀ t, P t → a t * b t = 1)
    (inv : ∀ t, P t → ∀ s, (a t+x s)*(b t+u (R t s)) = 1)
    (irr : Simple (fun z : T × S => a z.1 + x z.2))
    (alt : ∀ v, J v v = 0) (ax : ∀ t s v, J ((a t + x s) v) v = 0)
    (e : T) (ae : a e = 1) (nj : J ≠ 0) : (∀ s, x s = 0) ∧ (∀ s, u s = 0) := by
  have nt : (⊤ : Submodule 𝔽 V) ≠ ⊥ := by
    intro q
    apply nj
    ext v w
    have z : v = 0 := q.le (mem_top (x := v))
    simp [z]
  let F := fun t : {t // P t} => R t.val
  have pol (i : {t // P t}) (s r : S) : x s * u (F i r) = x r * u (F i s) :=
    polar (u := fun s => u (F i s)) h.ax (by intros; rw [map_add,h.au])
      (ab i i.property) (inv i i.property) s r
  let d := fun z : {t // P t} × S => z.2 + F z.1 z.2
  have cl (t : T) (pt : P t) (v : V) (hv : ∀ i, x (d i) v = 0) (i) :
      x (R t (d i)) v = 0 := by
    have l : x (d i + R t (d i)) v = 0 := hv (⟨t,pt⟩,d i)
    rwa [h.ax,LinearMap.add_apply,hv i,zero_add] at l
  have eq := joint_trivial h af den ab inv irr d cl (h.twist_kernel F pol nt)
  have same (t : T) (pt : P t) (s : S) : (a t+x s)*(b t+u s) = 1 := by
    have r : x (s + R t s) = 0 := eq (⟨t,pt⟩,s)
    have q : u s = u (R t s) := by
      apply cancel
      rw [← h.au]
      exact LinearMap.ext (fun v => h.ker _ v (by rw [r]; rfl))
    rw [q,inv t pt]
  by_cases k : joint x = ⊥
  · obtain ⟨c,ac,hc⟩ := inverse_extension af k ab same
    have full (z : T × S) : (a z.1 + x z.2) * (c z.1 + u z.2) = 1 :=
      den.product (af.add (Aff.const (x z.2))) (ac.add (Aff.const (u z.2)))
        (fun t pt => by rw [hc t pt]; exact same t pt _) z.1
    have zx : x 0 = 0 := by simpa [ZModModule.add_self] using h.ax 0 0
    exact (nj (affine_simple (af.pair x h.ax) (ac.pair u h.au) full irr alt
      (fun z => ax _ _) (e,0) (by simp [ae,zx]))).elim
  have z : ∀ s, x s = 0 := joint_trivial h af den ab inv irr id (fun t _ _ hv i => hv (R t i)) k
  exact ⟨z,fun s => LinearMap.ext (fun v => h.ker s v (by rw [z]; rfl))⟩

end Isotropy
end CubicBentDuals
