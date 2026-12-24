import CubicBentDuals.Isolation.SliceShift

/-!
# Rank-two supports are independent of the translation label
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

variable [Fintype V] {a : V}

omit [Fintype V] in
theorem nonzero (ha : finrank 𝔽 (S.E Q J a) = 2) : a ≠ 0 := by
  rintro rfl
  rw [S.dim,map_zero,LinearMap.range_zero,finrank_bot] at ha
  omega

variable (low : (S.quad Q 0).Lower 1)
include low

theorem spaces (ha : finrank 𝔽 (S.E Q J a) = 2) {u : V}
    (hu : u ∈ S.E Q J a) (nu : u ≠ 0) (t : Y) :
    let H := S.D J (t+S.b) u
    finrank 𝔽 H = 3 ∧ S.D J t a ≤ S.labels Q J H := by
  obtain ⟨v,hv⟩ := S.hit J t a
  exact ⟨(S.neighbor Q J low ha hu nu hv).2.1,Submodule.span_le.mpr fun w hw =>
    (S.mem_labels Q J _ w).mpr (S.neighbor Q J low ha hu nu hw).2.2⟩

theorem common (ha : finrank 𝔽 (S.E Q J a) = 2) :
    ∃ H : Submodule 𝔽 V, finrank 𝔽 H ≤ 3 ∧ ∀ t, S.D J t a ≤ H := by
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show S.E Q J a ≠ ⊥ by intro e; rw [e,finrank_bot] at ha; omega)
  let B (t : Y) := S.D J (t+S.b) u
  have dim (t : Y) : finrank 𝔽 (B t) = 3 := (S.spaces Q J low ha hu nu t).1
  have sub (t : Y) : S.D J t a ≤ S.labels Q J (B t) := (S.spaces Q J low ha hu nu t).2
  refine ⟨S.labels Q J (B 0),?_,?_⟩
  · have e := S.label_bound Q J low (B 0)
    rw [dim] at e
    omega
  intro t
  let K := B t ⊓ B 0
  have inc : S.E Q J a ≤ S.labels Q J K := by
    intro j hj
    rw [S.mem_labels]
    exact le_inf ((S.mem_labels Q J _ j).mp (sub t (S.inside Q J t a hj)))
      ((S.mem_labels Q J _ j).mp (sub 0 (S.inside Q J 0 a hj)))
  have upper : finrank 𝔽 K ≤ 3 := (finrank_mono inf_le_left).trans_eq (dim t)
  have l := S.label_bound Q J low K
  have r := finrank_mono inc
  have full : finrank 𝔽 K = 3 := by interval_cases finrank 𝔽 K <;> omega
  have e : B t = B 0 := (eq_of_le_of_finrank_le (show K ≤ B t from inf_le_left)
    ((dim t).trans full.symm).le).symm.trans
    (eq_of_le_of_finrank_le inf_le_right ((dim 0).trans full.symm).le)
  exact e ▸ sub t

theorem fixed (ha : finrank 𝔽 (S.E Q J a) = 2) :
    LinearMap.range (S.mov Q J a) = S.E Q J a := by
  obtain ⟨H,size,sub⟩ := S.common Q J low ha
  obtain ⟨v,hv⟩ := S.hit J 0 a
  have m := sub 0 (S.into J hv)
  have lt : LinearMap.range (S.mov Q J a) < H := by
    apply lt_of_le_not_ge
    · rintro _ ⟨t,rfl⟩
      have h := sub t (S.into J (S.shifted Q J t hv))
      simpa [add_assoc,ZModModule.add_self] using H.add_mem h m
    intro inc
    obtain ⟨t,rfl⟩ := inc m
    have e := S.shifted Q J t hv
    rw [ZModModule.add_self,S.balanced J t (S.nonzero Q J ha)] at e
    exact e rfl
  have := finrank_lt_finrank_of_lt lt
  exact (eq_of_le_of_finrank_le (S.included Q J a) (by omega)).symm

end Slice

end Cutoff
end CubicBentDuals
