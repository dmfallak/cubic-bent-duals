import CubicBentDuals.Isolation.FixedPlanes

/-!
# A common translation for two neighboring components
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

theorem mov_add (v w : V) (t : Y) :
    S.mov Q J (v+w) t = S.mov Q J v t + S.mov Q J w t := by
  apply J.injective
  rw [map_add]
  ext x
  simp only [LinearMap.add_apply,S.mov_apply,map_add]

theorem move_plane (v w : V) :
    S.E Q J v ⊔ S.E Q J w = S.E Q J (v+w) ⊔ S.E Q J w := by
  have sub (a b : V) : S.E Q J (a+b) ≤ S.E Q J a ⊔ S.E Q J b := by
    rintro _ ⟨x,rfl⟩
    exact mem_sup.mpr ⟨_,S.ev_mem Q J a x,_,S.ev_mem Q J b x,(map_add _ a b).symm⟩
  have e := sub (v+w) w
  rw [add_assoc,ZModModule.add_self,add_zero] at e
  exact le_antisymm (sup_le e le_sup_right) (sup_le (sub v w) le_sup_right)

variable {v w : V}

theorem correction [Fintype V] (hv : finrank 𝔽 (S.E Q J v) = 2)
    (hw : finrank 𝔽 (S.E Q J w) = 2) (hk : finrank 𝔽 (S.E Q J (v+w)) = 2)
    (dim : finrank 𝔽 ↥(S.E Q J v ⊔ S.E Q J w) = 3)
    (u : V) (hu : u ∈ S.E Q J (v+w) ⊓ S.E Q J w) :
    ∃ y, S.mov Q J v (S.i y) = 0 ∧ S.mov Q J w (S.i y) = u := by
  let K := LinearMap.ker (S.T Q J v)
  let L := K.map ((S.mov Q J w).comp S.i)
  have sub : L ≤ S.E Q J (v+w) ⊓ S.E Q J w := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨?_,S.ev_mem Q J w y⟩
    have h := S.ev_mem Q J (v+w) y
    rw [map_add,show S.ev Q J y v = 0 from J.injective
      ((S.ev_apply Q J y v).trans ((LinearMap.mem_ker.mp hy).trans (map_zero J).symm)),zero_add] at h
    exact h
  have nz : L ≠ ⊥ := by
    intro zero
    have inc : S.E Q J w ≤ S.E Q J v := by
      rintro _ ⟨x,rfl⟩
      rw [E,mem_polarImage]
      have e : mixed (S.T Q J v) LinearMap.id = S.T Q J v := by
        ext a b
        exact S.ts Q J v b a
      rw [← e,mixed_range,mem_dualAnnihilator]
      intro y hy
      have mem : S.ev Q J y w ∈ L := ⟨y,hy,rfl⟩
      rw [zero,Submodule.mem_bot] at mem
      change J (S.ev Q J x w) y = 0
      rw [S.ev_apply,S.ts,← S.ev_apply,mem,map_zero]
      rfl
    rw [sup_eq_left.mpr inc,hv] at dim
    omega
  have pos := finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nz)
  rw [finrank_bot] at pos
  rw [S.move_plane] at dim
  have := finrank_sup_add_finrank_inf_eq (S.E Q J (v+w)) (S.E Q J w)
  obtain ⟨y,hy,eq⟩ := (eq_of_le_of_finrank_le sub (by omega)).ge hu
  exact ⟨y,J.injective ((S.ev_apply Q J y v).trans
    ((LinearMap.mem_ker.mp hy).trans (map_zero J).symm)),eq⟩

variable [Fintype V] (low : (S.quad Q 0).Lower 1)
include low

theorem joint {a : V} (ha : finrank 𝔽 (S.E Q J a) = 2)
    (hv : S.C J 0 v a ≠ 0) (hw : S.C J 0 w a ≠ 0) (n : v+w ≠ 0) (t : Y) :
    ∃ x, S.mov Q J v (S.i x) = S.mov Q J v t ∧ S.mov Q J w (S.i x) = S.mov Q J w t := by
  have rv := (S.matched Q J 0 hv).trans ha
  have rw' := (S.matched Q J 0 hw).trans ha
  obtain ⟨rk,d,e⟩ := S.pair Q J low ha hv hw n
  rw [e] at d
  have mem {j : V} (h : finrank 𝔽 (S.E Q J j) = 2) (s : Y) : S.mov Q J j s ∈ S.E Q J j :=
    (S.fixed Q J low h).le ⟨s,rfl⟩
  obtain ⟨x,hx⟩ := mem rv t
  change S.mov Q J v (S.i x) = S.mov Q J v t at hx
  have z : S.mov Q J v (t+S.i x) = 0 := by rw [map_add,hx,ZModModule.add_self]
  have k := mem rk (t+S.i x)
  rw [S.mov_add,z,zero_add] at k
  obtain ⟨y,hy,g⟩ := S.correction Q J rv rw' rk d _ ⟨k,mem rw' _⟩
  refine ⟨x+y,by rw [map_add,map_add,hx,hy,add_zero],?_⟩
  rw [map_add,map_add,g,map_add,add_comm (S.mov Q J w t),← add_assoc,
    ZModModule.add_self,zero_add]

end Slice

end Cutoff
end CubicBentDuals
