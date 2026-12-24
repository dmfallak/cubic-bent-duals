import CubicBentDuals.Isolation.SliceRows

/-!
# Bounding the label space of alternating forms supported on a subspace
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

def ev (x : V) : V →ₗ[𝔽] V := J.symm.toLinearMap.comp ((S.T Q J).flip x)

theorem ev_apply (x a : V) : J (S.ev Q J x a) = S.T Q J a x := J.apply_symm_apply _

theorem ev_mem (a x : V) : S.ev Q J x a ∈ S.E Q J a := ⟨x,rfl⟩

def labels (H : Submodule 𝔽 V) : Submodule 𝔽 V :=
  ⨅ x, H.comap (S.ev Q J x)

theorem mem_labels (H : Submodule 𝔽 V) (a : V) :
    a ∈ S.labels Q J H ↔ S.E Q J a ≤ H := by
  rw [labels,Submodule.mem_iInf]
  exact ⟨fun h _ ⟨x,e⟩ => e ▸ (show S.ev Q J x a ∈ H from h x),
    fun h x => h (S.ev_mem Q J a x)⟩

variable [Fintype V] (low : (S.quad Q 0).Lower 1)
include low

theorem positive {a : V} (na : a ≠ 0) : 2 ≤ finrank 𝔽 (S.E Q J a) := by
  obtain ⟨v,nv⟩ := S.hit J 0 a
  obtain ⟨k,e,_⟩ := coefficient_power J _ _ (S.ts Q J a) (S.quadratic Q J 0 a) v nv
  have l : 1 ≤ finrank 𝔽 (LinearMap.range (S.T Q J a)) := low (J a) (by simpa using na)
  rw [S.dim]
  omega

theorem label_bound (H : Submodule 𝔽 V) :
    2 * finrank 𝔽 (S.labels Q J H) + finrank 𝔽 H ≤ finrank 𝔽 H ^ 2 := by
  by_cases zh : H = ⊥
  · subst H
    have e : S.labels Q J ⊥ = ⊥ := by
      apply eq_bot_iff.mpr
      intro a ha
      change a = 0
      by_contra na
      have h := (S.positive Q J low na).trans
        (finrank_mono ((S.mem_labels Q J _ a).mp ha))
      rw [finrank_bot] at h
      omega
    simp [e]
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot zh
  obtain ⟨x,hx⟩ : ∃ x, J u x ≠ 0 := by
    by_contra! no
    exact nu (J.injective (by ext; simp [no]))
  let K := H ⊓ LinearMap.ker (J.toLinearMap.flip x)
  have lt : K < H := lt_of_le_not_ge inf_le_left fun e => hx (e hu).2
  have strict := finrank_lt_finrank_of_lt lt
  have smaller := label_bound K
  let A := S.labels Q J H
  let R := (S.ev Q J x).comp A.subtype
  have sub : LinearMap.range R ≤ K := by
    rintro _ ⟨a,rfl⟩
    refine ⟨((S.mem_labels Q J H _).mp a.property) (S.ev_mem Q J a x),?_⟩
    change J (S.ev Q J x a) x = 0
    rw [S.ev_apply,S.td]
  have inc : (LinearMap.ker R).map A.subtype ≤ S.labels Q J K := by
    rintro _ ⟨a,ha,rfl⟩
    rw [S.mem_labels]
    rintro _ ⟨y,rfl⟩
    refine ⟨((S.mem_labels Q J H _).mp a.property) (S.ev_mem Q J a y),?_⟩
    change J (S.ev Q J y a) x = 0
    rw [S.ev_apply,S.ts,← S.ev_apply,show S.ev Q J x a = 0 from ha,map_zero]
    rfl
  have bound := finrank_mono inc
  rw [finrank_map_subtype_eq] at bound
  have r := R.finrank_range_add_finrank_ker
  have n := finrank_mono sub
  change 2 * finrank 𝔽 A + _ ≤ _
  have e : finrank 𝔽 K + 1 ≤ finrank 𝔽 H := strict
  nlinarith [Nat.mul_le_mul_right (finrank 𝔽 H) e, Nat.mul_le_mul_right (finrank 𝔽 K) e]
termination_by finrank 𝔽 H
decreasing_by exact strict

end Slice

end Cutoff
end CubicBentDuals
