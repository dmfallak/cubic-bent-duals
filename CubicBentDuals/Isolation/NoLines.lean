import CubicBentDuals.Isolation.FanoRigidity

/-!
# A nonlinear permutation on three bits takes no plane to a plane
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

namespace InverseFamily
variable {X Y V : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  [AddCommGroup V] [Module 𝔽 V]

theorem coordinate [Fintype X] (size : finrank 𝔽 X = 3) {a b : X}
    (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) :
    ∃ c : Dual 𝔽 X, c ≠ 0 ∧ ∀ x, c x = 0 ↔ x = 0 ∨ x = a ∨ x = b ∨ x = a+b := by
  let H := (𝔽 ∙ a) ⊔ (𝔽 ∙ b)
  have h := finrank_sup_add_finrank_inf_eq (𝔽 ∙ a) (𝔽 ∙ b)
  rw [finrank_span_singleton ha,finrank_span_singleton hb] at h
  have l := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  have small : finrank 𝔽 H ≤ 2 := by unfold H; omega
  obtain ⟨c,hc,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show H.dualAnnihilator ≠ ⊥ by intro e; rw [e,finrank_bot] at l; omega)
  have d : finrank 𝔽 (LinearMap.ker c) = 2 := by
    have := c.finrank_range_add_finrank_ker
    have p := Submodule.finrank_le (LinearMap.range c)
    rw [Module.finrank_self] at p
    have nz : finrank 𝔽 (LinearMap.range c) ≠ 0 :=
      fun z => nc (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z))
    omega
  let L : Finset X := {0,a,b,a+b}
  have eq : L = Width.pts (LinearMap.ker c) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have u : a ∈ H := (show (𝔽 ∙ a) ≤ H from le_sup_left) (mem_span_singleton_self _)
      have v : b ∈ H := (show (𝔽 ∙ b) ≤ H from le_sup_right) (mem_span_singleton_self _)
      rw [Width.mem_pts,LinearMap.mem_ker]
      apply (mem_dualAnnihilator c).mp hc
      simp only [L,mem_insert,mem_singleton] at hx
      rcases hx with e|e|e|e <;> rw [e]
      · exact H.zero_mem
      · exact u
      · exact v
      exact H.add_mem u v
    have z : a+b ≠ 0 := mt (cancel a b).mp ne
    have p : a ≠ a+b := by simpa using hb
    have k : b ≠ a+b := by simpa using ha
    unfold L
    rw [Width.size_pts,d,card_insert_of_notMem,card_insert_of_notMem,
      card_insert_of_notMem,card_singleton] <;> simp [ha.symm,hb.symm,z.symm,ne,p,k]
  refine ⟨c,nc,fun x => ?_⟩
  rw [← LinearMap.mem_ker,← Width.mem_pts,← eq]
  simp [L]

theorem no_lines [Fintype X] [Fintype Y] (π : X ≃ Y) (size : finrank 𝔽 X = 3)
    (low : Floor (⇑π) 2) {P : X ≃ Y} (norm : ∀ x, P x = π x + π 0) :
    ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → P (x+y) ≠ P x + P y := by
  intro x y nx ny ne eq
  have dim := Fintype.card_congr π
  rw [binary_card,binary_card] at dim
  have sy := (Nat.pow_right_injective (by decide : 2 ≤ 2) dim).symm.trans size
  have zero : P 0 = 0 := (norm 0).trans (ZModModule.add_self _)
  obtain ⟨c,nc,hc⟩ := coordinate sy
    (show P x ≠ 0 by rw [← zero]; exact P.injective.ne nx)
    (show P y ≠ 0 by rw [← zero]; exact P.injective.ne ny) (P.injective.ne ne)
  obtain ⟨d,_,hd⟩ := coordinate size nx ny ne
  have val (z : X) : c (P z) = d z := by
    have e := hc (P z)
    conv at e => rhs; rw [← eq,← zero]
    simp only [P.injective.eq_iff,← hd] at e
    exact (show ∀ a b : 𝔽, (a = 0 ↔ b = 0) → a = b by decide) _ _ e
  obtain ⟨Q,h⟩ := low
  have z : Q.component c = 0 := by
    ext a b
    have e (t : X) : c (π t) = d t + c (π 0) :=
      (move _ _ _).mp (by rw [← map_add,← norm,val])
    rw [Quad.apply_component,← Q.square 0]
    simp only [face,zero_add,map_add,LinearMap.zero_apply]
    rw [e (a+b),e a,e b,map_add]
    linear_combination ZModModule.add_self (d a) + ZModModule.add_self (d b) +
      2 * ZModModule.add_self (c (π 0))
  have := h c nc
  rw [z,LinearMap.range_zero,finrank_bot] at this
  omega

end InverseFamily

end Cutoff
end CubicBentDuals
