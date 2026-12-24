import CubicBentDuals.Isolation.JointSign

/-!
# A rank-two component in the slice forces low rank in the ambient map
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
 (J : V ≃ₗ[𝔽] Dual 𝔽 V)
open Propagation

variable [Fintype V] {a v w c : V}

theorem split_constant {t : Y} {x : V} (hv : S.C J 0 v a ≠ 0) (hc : S.T Q J a c = J (v+w))
    (h : S.mov Q J v (S.i x) = S.mov Q J v t)
    (k : S.mov Q J w (S.i x) = S.mov Q J w t) :
    S.q J t (v+w) 0 = J (S.mov Q J a t) c + S.q J 0 (v+w) x := by
  have r : S.mov Q J (v+w) t = S.mov Q J (v+w) (S.i x) := by
    rw [S.mov_add,S.mov_add,h,k]
  have p := S.change_q Q J t (v+w) x
  rw [r,S.restrict_mov,S.ev_apply,S.td,add_zero] at p
  linear_combination p - S.signs Q J hv hc h k + ZModModule.add_self (S.q J 0 (v+w) 0)
    - ZModModule.add_self (J (S.mov Q J a t) c)

variable (low : (S.quad Q 0).Lower 1)
include low

theorem ambient_ker (ha : finrank 𝔽 (S.E Q J a) = 2) (hv : S.C J 0 v a ≠ 0)
    (hw : S.C J 0 w a ≠ 0) (n : v+w ≠ 0) :
    LinearMap.ker (S.mov Q J (v+w)) ≤ LinearMap.ker (Q.component ((J (v+w)).comp S.N)) := by
  have nv := hv
  have nw := hw
  rw [S.transpose] at nv nw
  obtain ⟨c,hc⟩ := (mem_polarImage J _ _).mp (S.between Q J _ nv nw)
  intro t ht
  rw [LinearMap.mem_ker]
  ext u
  obtain ⟨x,h,k⟩ := S.joint Q J low ha hv hw n t
  obtain ⟨y,l,m⟩ := S.joint Q J low ha hv hw n u
  have e := S.split_constant Q J (t := t+u) (x := x+y) hv hc
    (by rw [map_add,map_add,map_add,h,l]) (by rw [map_add,map_add,map_add,k,m])
  have z : S.T Q J (v+w) x y = 0 := by
    rw [← S.ev_apply,← S.restrict_mov,S.mov_add,h,k,← S.mov_add,
      LinearMap.mem_ker.mp ht,map_zero]
    rfl
  have p : S.q J (t+u) (v+w) 0 + S.q J t (v+w) 0 + S.q J u (v+w) 0 +
      S.q J 0 (v+w) 0 = 0 := by
    rw [e,S.split_constant Q J hv hc h k,S.split_constant Q J hv hc l m,
      map_add,map_add,LinearMap.add_apply,S.quadratic Q J,z]
    abel_nf
    simp [two_smul,ZModModule.add_self]
  simp only [q,f,map_zero,add_zero,zero_add] at p
  rw [Quad.apply_component,← Q.square 0 t u]
  simp only [face,LinearMap.comp_apply,map_add,zero_add,LinearMap.zero_apply]
  rw [map_add J] at p
  convert p using 1

theorem no_two [FiniteDimensional 𝔽 Y] {d : ℕ} (high : 2 < d) (back : Q.Lower d)
    (ha : finrank 𝔽 (S.E Q J a) = 2) : False := by
  obtain ⟨v,hv⟩ := S.hit J S.b a
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show S.E Q J a ≠ ⊥ by intro e; rw [e,finrank_bot] at ha; omega)
  have hw := (S.coset Q J S.b hv u).mpr hu
  rw [S.transpose,ZModModule.add_self] at hv hw
  have n : v+(u+v) ≠ 0 := by rwa [add_comm u v,← add_assoc,ZModModule.add_self,zero_add]
  have l := finrank_mono (S.ambient_ker Q J low ha hv hw n)
  have r := (S.pair Q J low ha hv hw n).1
  let j := v+(u+v)
  have nz : (J j).comp S.N ≠ 0 := by
    intro e
    apply n
    apply J.injective
    ext z
    obtain ⟨x,rfl⟩ := S.onto z
    rw [map_zero]
    exact LinearMap.congr_fun e x
  change finrank 𝔽 (LinearMap.ker (S.mov Q J j)) ≤
    finrank 𝔽 (LinearMap.ker (Q.component ((J j).comp S.N))) at l
  have := back _ nz
  have := (Q.component ((J j).comp S.N)).finrank_range_add_finrank_ker
  have f := (S.mov Q J j).finrank_range_add_finrank_ker
  rw [S.fixed Q J low r,r] at f
  omega

end Slice

end Cutoff
end CubicBentDuals
