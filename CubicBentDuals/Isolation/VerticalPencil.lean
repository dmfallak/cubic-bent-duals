import CubicBentDuals.Isolation.VerticalKernel

/-!
# Restricting the nonlinear inverse to a translated inverse
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

namespace ShearedPencil
variable [Fintype W] (P : ShearedPencil J R D)

theorem stableK (w : W) (x : V) (hx : x ∈ P.K) :
    P.A x + P.N w x ∈ P.K := by
  let M (a : W) := P.A x + P.N a x
  have pair (t : Z) (a : W) (ha : a ∈ P.G) (hb : a+D.z t ∈ P.G) :
      M a ∈ R ∧ P.N (D.z t) (M a) = 0 := by
    have h := P.inv _ hb x hx.1
    have e : (P.A + P.N (a+D.z t)) x = M a := by
      rw [map_add,LinearMap.add_apply,LinearMap.add_apply,hx.2 t,add_zero]
    rw [e,step,map_add P.N,← add_assoc,LinearMap.add_apply,
      show (P.A + P.N (D.perm a)) (M a) = x from P.inv a ha x hx.1] at h
    exact ⟨P.stable a ha x hx.1,add_left_cancel (h.trans (add_zero x).symm)⟩
  have all (t : Z) : M w ∈ R ∧ P.N (D.z t) (M w) = 0 := by
    obtain ⟨a,g,g'⟩ := cube P.G P.cubes 0 0 (D.z t)
    obtain ⟨c,k,k'⟩ := cube P.G P.cubes (w-a) 0 (D.z t)
    have u := pair t a g.1 g'.1
    have v := pair t c k.1 k'.1
    have r := pair t (c+(w-a)) k.2.1 (by rw [add_right_comm]; exact k'.2.1)
    have e : M w = M a + M c + M (c+(w-a)) := by
      unfold M
      rw [map_add P.N,LinearMap.add_apply (P.N c),map_sub P.N, LinearMap.sub_apply]
      calc
        _ = P.A x + P.N w x + ((P.A x + P.N c x) + (P.A x + P.N c x)) := by
          rw [ZModModule.add_self,add_zero]
        _ = _ := by abel
    rw [e]
    exact ⟨R.add_mem (R.add_mem u.1 v.1) r.1,by rw [map_add,map_add,u.2,v.2,r.2,add_zero,add_zero]⟩
  exact ⟨(all 0).1,fun t => (all t).2⟩

theorem invK (x : V) (hx : x ∈ P.K) (a : W) :
    (P.A + P.N (a+D.b)) ((P.A + P.N a) x) = x := by
  let q (w : W) := (P.A + P.N (w+D.b)) ((P.A + P.N w) x)
  have good (w : W) (hw : w ∈ P.G) : q w = x := by
    have h := P.inv w hw x hx.1
    have z : P.N (D.z (D.L w)) ((P.A + P.N w) x) = 0 := (P.stableK w x hx).2 _
    rw [show D.perm w = w+D.b+D.z (D.L w) from add_right_comm _ _ _,map_add P.N,
      ← add_assoc,LinearMap.add_apply,z,add_zero] at h
    exact h
  have edge (v t : W) : q (v+t) - q v =
      P.N t ((P.A + P.N v) x) + (P.A + P.N (v+t+D.b)) (P.N t x) := by
    unfold q
    simp only [map_add,LinearMap.add_apply]
    abel
  have square (v t s : W) : q (v+s+t) - q (v+s) - (q (v+t) - q v) =
      P.N t (P.N s x) + P.N s (P.N t x) := by
    rw [edge,edge,add_right_comm v s t,add_right_comm (v+t) s D.b,
      map_add P.N (v+t+D.b),map_add P.N v s,← add_assoc P.A (P.N v),
      ← add_assoc P.A (P.N (v+t+D.b)),LinearMap.add_apply (P.A + P.N v),
      LinearMap.add_apply (P.A + P.N (v+t+D.b)),map_add]
    abel
  obtain ⟨w,g,_⟩ := cube P.G P.cubes 0 0 0
  obtain ⟨b,h,_⟩ := cube P.G P.cubes (a-w) 0 0
  obtain ⟨c,k,_⟩ := cube P.G P.cubes (w-b) (a-w) 0
  have e := (square b (a-w) (w-b)).trans (square c (a-w) (w-b)).symm
  rw [add_sub_cancel,add_sub_cancel,good w g.1,good _ h.2.1,good _ h.1,
    good _ k.2.2.2,good _ k.2.1,good _ k.2.2.1,good _ k.1] at e
  simp only [sub_self,sub_zero] at e
  exact sub_eq_zero.mp e

def translated : SlopePencil J P.K D.b where
  A := P.A
  N := P.N
  stable := P.stableK
  inv w x hx := P.invK x hx w
  alt w x hx := P.alt w x hx.1
  altN := P.altN
  adj := P.adj
  symm := P.symm

end ShearedPencil

end CubicBentDuals
