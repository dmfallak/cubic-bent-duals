import CubicBentDuals.Isolation.PencilOrbit

/-!
# A cyclic identity forces at most one nonzero variation
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
  {D : Submodule 𝔽 (End 𝔽 V)} {A δ S T : End 𝔽 V}
variable {X : Type*} {L : X → V} {B : X → X → End 𝔽 V}


namespace Regular
variable (p : Regular D A δ)
include p

theorem span_pair (c : Cycle D L B) {x y : X} (n : B x y ≠ 0)
    {E F : End 𝔽 V} (ce : ∀ G ∈ D, Commute E G) (cf : ∀ G ∈ D, Commute F G)
    (u : E (L x) = F (L x)) (v : E (L y) = F (L y)) : E = F := by
  ext w
  apply (p.unit _ (c.mem x y) n).1
  obtain ⟨z,rfl⟩ := c.onto w
  have e (G : End 𝔽 V) (cg : ∀ H ∈ D, Commute G H) :
      B x y (G (L z)) = B y z (G (L x)) + B x z (G (L y)) := by
    rw [← End.mul_apply,← (cg _ (c.mem x y)).eq,End.mul_apply,c.eq,map_add,
      ← End.mul_apply G,(cg _ (c.mem y z)).eq,End.mul_apply,
      ← End.mul_apply G,(cg _ (c.mem x z)).eq,End.mul_apply]
  rw [e E ce,e F cf,u,v]

theorem product (c : Cycle D L B) {x y : X} (n : B x y ≠ 0)
    (nx : L x ≠ 0) (sep : ∀ E ∈ D, ∀ F ∈ D, E (L x) = F (L y) → F = 0)
    (s : S ∈ D) : ∃ T ∈ D, B x y * T = S^2 := by
  have choose (u : V) : ∃ z, B x y (L z) = S u := by
    obtain ⟨v,e⟩ := (p.unit _ (c.mem x y) n).2 (S u)
    obtain ⟨z,rfl⟩ := c.onto v
    exact ⟨z,e⟩
  obtain ⟨z,hz⟩ := choose (L x)
  obtain ⟨t,ht⟩ := choose (L y)
  have z' := (c.eq x y z).symm.trans hz
  have t' := (c.eq x y t).symm.trans ht
  have xz := sep _ (D.sub_mem s (c.mem y z)) _ (c.mem x z)
    (by rw [LinearMap.sub_apply,← z',add_comm,add_sub_cancel_right])
  have xt := sub_eq_zero.mp (sep _ (c.mem y t) _ (D.sub_mem s (c.mem x t))
    (by rw [LinearMap.sub_apply,← t',add_sub_cancel_right]))
  rw [xz,LinearMap.zero_apply,add_zero] at z'
  have yz := p.unique_at nx (c.mem y z) s z'
  have yt := p.unique_at nx (c.mem y t) (D.zero_mem)
    (by rw [← xt] at t'; exact add_right_cancel (t'.trans (zero_add _).symm))
  have a := c.eq x z t
  have b := c.eq y z t
  rw [xz,← xt,LinearMap.zero_apply] at a
  rw [yz,yt,LinearMap.zero_apply,add_zero] at b
  have a' : B z t (L x) = S (L z) :=
    add_right_cancel (a.symm.trans (ZModModule.add_self _).symm)
  refine ⟨_,c.mem z t,p.span_pair c n (fun G g => Commute.mul_left
    (p.comm _ (c.mem x y) _ g) (p.comm _ (c.mem z t) _ g))
    (fun G g => (p.comm _ s _ g).pow_left 2) ?_ ?_⟩
  · rw [End.mul_apply,a',← End.mul_apply,(p.comm _ (c.mem x y) _ s).eq,End.mul_apply,hz,sq,
      End.mul_apply]
  rw [End.mul_apply,← b,← End.mul_apply,(p.comm _ (c.mem x y) _ s).eq,End.mul_apply,ht,sq,
    End.mul_apply]

theorem singleton [Finite V] [Nontrivial V] (c : Cycle D L B) (s : S ∈ D)
    (ns : S ≠ 0) (t : T ∈ D) (nt : T ≠ 0) : S = T := by
  by_contra bad
  obtain ⟨x,y,n,nx,_,sep⟩ : ∃ x y, B x y ≠ 0 ∧ L x ≠ 0 ∧ L y ≠ 0 ∧
      ∀ E ∈ D, ∀ F ∈ D, E (L x) = F (L y) → F = 0 := by
    by_cases eq : S = δ
    · exact p.pair t nt (eq ▸ Ne.symm bad) c
    exact p.pair s ns eq c
  have all (T : End 𝔽 V) (t : T ∈ D) (nt : T ≠ 0) : B x y = T := by
    obtain ⟨R,r,e⟩ := p.product c n nx sep t
    have nr : R ≠ 0 := by
      intro zero
      rw [zero,mul_zero] at e
      exact ((Module.End.isUnit_iff T).mpr (p.unit _ t nt)).pow 2 |>.ne_zero <| e.symm
    have same := p.unique (c.mem x y) r n nr (by rw [e]; exact p.square t)
    rw [← same,← sq] at e
    have z : (B x y + T)^2 = 0 := by
      rw [sq,add_mul,mul_add,mul_add,← sq,← sq,e,(p.comm _ (c.mem x y) _ t).eq,
        add_comm (T * B x y),ZModModule.add_self]
    by_contra bad
    have nz : B x y + T ≠ 0 := fun b => bad (add_right_cancel (b.trans (ZModModule.add_self _).symm))
    exact (((Module.End.isUnit_iff _).mpr (p.unit _ (D.add_mem (c.mem x y) t) nz)).pow 2).ne_zero z
  exact bad ((all S s ns).symm.trans (all T t nt))

end Regular

end Cutoff
end CubicBentDuals
