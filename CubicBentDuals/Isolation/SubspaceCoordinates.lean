import CubicBentDuals.Isolation.PairedResidual

/-!
# Paired linear coordinates and phase identities for a shared subspace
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

variable {C : Submodule 𝔽 W}

private theorem chart {i : C →ₗ[𝔽] W} (ort : H ≤ perp J D)
    (src : Cutoff.Residual J H D i) (cz : IsCompl Z (perp J D)) :
    ∃ L : (H × Z × C) ≃ₗ[𝔽] W, ∀ (x : H) (z : Z) (w : C),
      L (x,z,w) = (z:W) + i w + x := by
  let A : (H × Z × C) →ₗ[𝔽] W := {
    toFun := fun y => (y.2.1:W) + i y.2.2 + y.1
    map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]; abel
    map_smul' := by intros; simp [smul_add] }
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    rintro ⟨x,z,w⟩ h
    have e : (z:W) + i w + x = 0 := LinearMap.mem_ker.mp h
    rw [add_assoc] at e
    have v : (z:W) ∈ perp J D := (cancel e).symm ▸ add_mem (src.inc _) (ort x.property)
    have hz : z = 0 := Subtype.ext (Submodule.disjoint_def.mp cz.disjoint _ z.property v)
    rw [hz,Submodule.coe_zero,zero_add] at e
    have hw := src.sep w (by rw [cancel e]; exact x.property)
    rw [hw,map_zero,zero_add] at e
    have hx : x = 0 := Subtype.ext e
    rw [hx,hz,hw]
    exact zero_mem _
  have onto : Function.Surjective A := by
    intro v
    obtain ⟨z,hz,p,hp,rfl⟩ := Submodule.mem_sup.mp (cz.sup_eq_top.ge (mem_top (x := v)))
    obtain ⟨x,hx,w,rfl⟩ := src.cover p hp
    refine ⟨(⟨x,hx⟩,⟨z,hz⟩,w),?_⟩
    change z + i w + x = z + (x+i w)
    abel
  exact ⟨LinearEquiv.ofBijective A ⟨inj,onto⟩,fun _ _ _ => rfl⟩

namespace Axes
variable (q : Axes J H D Z X C)
include q

theorem pairing (js : ∀ x y, J x y = J y x) (ort : H ≤ perp J D)
    (x : H) (z : Z) (w : C) (y : D) (t : X) (v : C) :
    J ((z:W)+w+x) ((t:W)+q.k v+y) = J x t + J z y + q.K w v := by
  have w0 : J w y = 0 := (mem_perp J D _).mp (q.src.inc w) _ y.property
  have xy := (mem_perp J D _).mp (ort x.property) _ y.property
  have xv : J x (q.k v) = 0 := (js _ _).trans ((mem_perp J H _).mp (q.tgt.inc v) _ x.property)
  simp only [map_add,LinearMap.add_apply,q.zx,q.zk,q.ct,q.pair,w0,xy,xv,zero_add,add_zero]
  abel

theorem coordinates (js : ∀ x y, J x y = J y x) (ort : H ≤ perp J D) :
    ∃ (L : (H × Z × C) ≃ₗ[𝔽] W) (M : (D × X × C) ≃ₗ[𝔽] W),
      (∀ (x : H) (z : Z) (w : C), L (x,z,w) = (z:W)+w+x) ∧
      (∀ (y : D) (t : X) (v : C), M (y,t,v) = (t:W)+q.k v+y) ∧
      ∀ x z w y t v, J (L (x,z,w)) (M (y,t,v)) = J x t + J z y + q.K w v := by
  have rev : D ≤ perp J H := by
    intro d hd
    rw [mem_perp]
    intro h hh
    rw [js]
    exact (mem_perp _ _ _).mp (ort hh) d hd
  obtain ⟨L,l⟩ := chart ort q.src q.cz
  obtain ⟨M,m⟩ := chart rev q.tgt q.cx
  refine ⟨L,M,l,m,?_⟩
  intro x z w y t v
  rw [l,m]
  exact q.pairing js ort x z w y t v

theorem smaller [Fintype W] (ort : H ≤ perp J D)
    (pos : 0 < finrank 𝔽 H) : finrank 𝔽 C < finrank 𝔽 W := by
  obtain ⟨L,_⟩ := chart ort q.src q.cz
  have e := L.finrank_eq
  rw [finrank_prod,finrank_prod] at e
  omega

/-- The phase identities with the two residual functions defined by restriction.
The argument works for an arbitrary control permutation. -/
theorem phases {π : Z ≃ X} (h : Laws J f g H D π) :
    (∀ (x : H) (z : Z) (w : C), f ((z:W)+w+x) =
      J x (π z) + child f C.subtype Z.subtype z w) ∧
    (∀ (y : D) (t : X) (v : C), g ((t:W)+q.k v+y) =
      J y (π.symm t) + child g q.k X.subtype t v) := by
  constructor
  · intro x z w
    have e : f ((z:W)+w+x) + f ((z:W)+w) = J x (π z) := h.left z ⟨_,q.src.inc w⟩ x
    rw [← e,add_assoc (f ((z:W)+w+x))]
    change _ = _ + (f ((z:W)+w) + f ((z:W)+w))
    rw [ZModModule.add_self,add_zero]
  intro y t v
  have e : g ((t:W)+q.k v+y) + g ((t:W)+q.k v) = J y (π.symm t) := h.right t ⟨_,q.tgt.inc v⟩ y
  rw [← e,add_assoc (g ((t:W)+q.k v+y))]
  change _ = _ + (g ((t:W)+q.k v) + g ((t:W)+q.k v))
  rw [ZModModule.add_self,add_zero]
end Axes

end RankZero
end CubicBentDuals
