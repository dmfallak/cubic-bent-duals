import CubicBentDuals.Isolation.PencilCommutator

/-!
# Disjoint operator images at a nonzero cyclic coefficient
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
  {D : Submodule 𝔽 (End 𝔽 V)} {A δ S T : End 𝔽 V}
variable {X : Type*} {L : X → V} {B : X → X → End 𝔽 V}

structure Cycle (D : Submodule 𝔽 (End 𝔽 V)) (L : X → V) (B : X → X → End 𝔽 V) : Prop where
  onto : Function.Surjective L
  mem : ∀ x y, B x y ∈ D
  eq : ∀ x y z, B x y (L z) = B y z (L x) + B x z (L y)
  live : ∃ x y, B x y ≠ 0

namespace Regular
variable (p : Regular D A δ)
include p

theorem unique_at {u : V} (nu : u ≠ 0) (s : S ∈ D) (t : T ∈ D)
    (e : S u = T u) : S = T := by
  by_contra ne
  apply nu
  apply (p.unit _ (D.sub_mem s t) (sub_ne_zero.mpr ne)).1
  rw [map_zero,LinearMap.sub_apply,e,sub_self]

theorem move_fixed {u v : V} (s : S ∈ D) (r : End 𝔽 V) (com : Commute S r)
    (fixed : r u = u) (moved : r v ≠ v) (eq : S v = u) : S = 0 := by
  by_contra ne
  apply moved
  apply (p.unit S s ne).1
  rw [← End.mul_apply,com.eq,End.mul_apply,eq,fixed]

theorem pair [Finite V] (s : S ∈ D) (ns : S ≠ 0) (diff : S ≠ δ) (c : Cycle D L B) :
    ∃ x y, B x y ≠ 0 ∧ L x ≠ 0 ∧ L y ≠ 0 ∧
      ∀ E ∈ D, ∀ F ∈ D, E (L x) = F (L y) → F = 0 := by
  obtain ⟨r,comm,nr,rr⟩ := p.split s ns diff
  obtain ⟨v,mv⟩ : ∃ v, r v ≠ v := by
    by_contra! h
    exact nr (LinearMap.ext h)
  obtain ⟨x,hx⟩ := c.onto (r v+v)
  have nx : L x ≠ 0 := by
    rw [hx]
    exact fun e => mv (add_right_cancel (e.trans (ZModModule.add_self _).symm))
  have fix : r (L x) = L x := by
    rw [hx,map_add,← End.mul_apply,rr,End.one_apply,add_comm]
  obtain ⟨y,n⟩ : ∃ y, B x y ≠ 0 := by
    by_contra! h
    obtain ⟨a,b,ab⟩ := c.live
    have e := c.eq x a b
    rw [h,h,LinearMap.zero_apply,LinearMap.zero_apply,add_zero] at e
    exact nx ((p.unit _ (c.mem a b) ab).1 (e.symm.trans (map_zero _).symm))
  have my : r (L y) ≠ L y := by
    intro hy
    apply mv
    apply (p.unit _ (c.mem x y) n).1
    obtain ⟨z,rfl⟩ := c.onto v
    rw [← End.mul_apply,(comm _ (c.mem x y)).eq,End.mul_apply,c.eq,map_add,
      ← End.mul_apply r,← (comm _ (c.mem y z)).eq,End.mul_apply,fix,
      ← End.mul_apply r,← (comm _ (c.mem x z)).eq,End.mul_apply,hy]
  refine ⟨x,y,n,nx,fun e => my (by rw [e,map_zero]),?_⟩
  intro E e F f eq
  exact p.move_fixed f r (comm F f)
    (by rw [← End.mul_apply,← (comm E e).eq,End.mul_apply,fix]) my eq.symm

end Regular

end Cutoff
end CubicBentDuals
