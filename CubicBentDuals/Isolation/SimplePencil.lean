import CubicBentDuals.Isolation.PencilGenerators

/-!
# A simple pencil with affine inverses has zero alternating form
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {S : Type*} [AddCommGroup S]
  {x u : S → Module.End 𝔽 V}

variable [Fintype V] {J : LinearMap.BilinForm 𝔽 V}

namespace Directions
variable (h : Directions x u)
include h

theorem generate (irr : Simple x) (e : S) (ne : alpha x u e ≠ 0)
    (N : Submodule 𝔽 V) (nn : N ≠ ⊥) (cl : ClosedFor (generators x u e) N) :
    N ⊔ N.map (x e) = ⊤ := by
  have inj : Function.Injective (alpha x u e) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra n
    have top := irr (LinearMap.ker (alpha x u e)) (by
      intro s v hv
      rw [LinearMap.mem_ker,← Module.End.mul_apply,(h.central _ _).eq,Module.End.mul_apply,
        LinearMap.mem_ker.mp hv,map_zero]) n
    exact ne (LinearMap.ker_eq_top.mp top)
  have a (r : S) : Stable (alpha x u r) N := cl (.inl r)
  have d (r : S) : Stable (delta x u e r) N := cl (.inr r)
  let H := N ⊔ N.map (x e)
  have mem (v w : V) (hv : v ∈ N) (hw : w ∈ N) : v + x e w ∈ H :=
    Submodule.mem_sup.mpr ⟨v,hv,_,⟨w,hw,rfl⟩,rfl⟩
  have ae : Stable (alpha x u e) H := by
    intro v hv
    obtain ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,← Module.End.mul_apply,(h.central _ _).eq,Module.End.mul_apply]
    exact mem _ _ (a e hp) (a e hq)
  have b (s : S) (v) (hv : v ∈ N) : alpha x u e (x s v) ∈ H := by
    have k := mem _ _ (d s hv) (a s hv)
    simpa only [delta,LinearMap.add_apply,← Module.End.mul_apply,
      (h.central s e).eq,add_assoc,ZModModule.add_self,add_zero] using k
  have st : Stable (x e) H := by
    intro v hv
    obtain ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,← Module.End.mul_apply,h.square,LinearMap.add_apply,Module.End.mul_apply,
      ← add_assoc,← map_add,add_comm]
    exact mem _ _ (a e hq) (add_mem hp (a e hq))
  apply irr _ _ (ne_bot_of_le_ne_bot nn le_sup_left)
  intro s v hv
  obtain ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  have k : alpha x u e (x s (p + x e q)) ∈ H := by
    rw [map_add,map_add]
    apply add_mem (b s p hp)
    have eq : x s * x e = x e * x s + delta x u e s := by
      rw [delta,add_comm (alpha x u e * x s),← h.bracket,add_comm (x s * x e),twice]
    rw [← Module.End.mul_apply (x s) (x e),eq,LinearMap.add_apply,map_add,Module.End.mul_apply,
      ← Module.End.mul_apply,(h.central _ _).eq,Module.End.mul_apply]
    exact add_mem (st (b s q hq)) (ae (show delta x u e s q ∈ H from
      (show N ≤ H from le_sup_left) (d s hq)))
  obtain ⟨w,hw,eq⟩ := ae.onto inj k
  rwa [← inj eq]

/-- This also works for a degenerate form, as needed on a subquotient. -/
theorem simple_zero (irr : Simple x) (alt : ∀ v, J v v = 0) (ax : ∀ s v, J (x s v) v = 0) :
    J = 0 := by
  have ad (s : S) : Adj J (x s) := adj_of_alt alt (ax s)
  by_contra nj
  have nt : (⊤ : Submodule 𝔽 V) ≠ ⊥ := by
    intro q
    apply nj
    ext v w
    have z : v = 0 := q.le (mem_top (x := v))
    simp [z]
  by_cases all : ∀ s, alpha x u s = 0
  · have c (s r : S) : Commute (x s) (x r) := by
      apply cancel
      rw [h.bracket,all,all,zero_mul,zero_mul,add_zero]
    have m : Minimal (fun L => L ≠ ⊥ ∧ ClosedFor x L) ⊤ :=
      ⟨⟨nt,fun _ _ _ => mem_top⟩,fun L l _ => (irr L l.2 l.1).ge⟩
    apply nj
    ext v w
    exact minimal_isotropic m c alt (fun i => (ad i).pow 2) v mem_top w mem_top
  push Not at all
  obtain ⟨e,ne⟩ := all
  obtain ⟨N,_,m⟩ := minimal_inside (generators x u e) nt (fun _ _ _ => mem_top)
  have top := h.generate irr e ne N m.1.1 m.1.2
  let L : LinearMap.BilinForm 𝔽 V := J ∘ₗ (x e)
  have adL (i : S ⊕ S) : Adj L (generators x u e i ^ 2) := by
    intro v w
    change J (x e ((generators x u e i ^ 2) v)) w = J (x e v) ((generators x u e i ^ 2) w)
    rw [← Module.End.mul_apply,← (h.squareG e e i).eq,Module.End.mul_apply]
    exact (h.adG ad e i).pow 2 _ _
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp m.1.1
  have kv : J v = 0 := by
    ext w
    obtain ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (top.ge (mem_top (x := w)))
    rw [map_add,minimal_isotropic m (h.commG e) alt (fun i => (h.adG ad e i).pow 2) v hv p hp,
      zero_add,← ad e v q]
    exact minimal_isotropic m (h.commG e) (J := L) (ax e) adL v hv q hq
  apply nj
  apply LinearMap.ker_eq_top.mp
  apply irr _ _ ((Submodule.ne_bot_iff _).mpr ⟨v,kv,nv⟩)
  intro s w hw
  rw [LinearMap.mem_ker]
  ext t
  rw [ad s,LinearMap.mem_ker.mp hw]
  rfl
end Directions

end Isotropy
end CubicBentDuals
