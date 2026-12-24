import CubicBentDuals.Isolation.VerticalPencil

/-!
# A moving slope value with dense agreement on its fiber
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

theorem moving_coset (x : V) (y : W) (move : P.A x + P.N y x ≠ x)
    (H : Submodule 𝔽 W) :
    ∃ w, P.A x + P.N w x ≠ x ∧
      7 * Fintype.card H < 8 * (univ.filter fun s : H => w + (s:W) ∈ P.G).card := by
  let m (w : W) := P.A x + P.N w x
  obtain ⟨t,pair⟩ : ∃ t, ∀ w, m w ≠ x ∨ m (w+t) ≠ x := by
    by_cases h : ∃ w, m w = x
    · obtain ⟨p,hp⟩ := h
      refine ⟨y-p,fun w => or_iff_not_imp_left.mpr ?_⟩
      intro eq same
      apply move
      have e := same.trans (not_not.mp eq).symm
      unfold m at e hp
      rw [map_add P.N,LinearMap.add_apply (P.N w),map_sub P.N,LinearMap.sub_apply] at e
      have z := sub_eq_zero.mp (add_left_cancel ((add_left_cancel e).trans
        (add_zero _).symm) : P.N y x - P.N p x = 0)
      rw [z,hp]
    exact ⟨0,fun w => Or.inl (fun e => h ⟨w,e⟩)⟩
  let n (w : W) := (univ.filter fun s : H => w + (s:W) ∈ P.G).card
  have sum : ∑ w, n w = Fintype.card H * P.G.card := by
    unfold n
    simp_rw [Finset.card_filter]
    rw [sum_comm]
    have mass (s : H) : (∑ w : W, if w+(s:W) ∈ P.G then 1 else 0) = P.G.card := by
      refine (Equiv.sum_comp (Equiv.addRight (s:W)) (fun w => if w ∈ P.G then 1 else 0)).trans ?_
      simp
    simp_rw [mass]
    rw [sum_const,card_univ,smul_eq_mul]
  by_contra! bad
  have cost (w : W) : 8 * (n w + n (w+t)) ≤ 15 * Fintype.card H := by
    have a : n w ≤ Fintype.card H := card_le_univ _
    have b : n (w+t) ≤ Fintype.card H := card_le_univ _
    rcases pair w with h|h
    · have := bad w h
      unfold n at *
      omega
    have := bad _ h
    unfold n at *
    omega
  have h := sum_le_sum (s := univ) fun w _ => cost w
  rw [← mul_sum,sum_add_distrib,show ∑ w, n (w+t) = ∑ w, n w from Equiv.sum_comp (Equiv.addRight t) n,
    sum,sum_const,card_univ,smul_eq_mul] at h
  nlinarith only [h,Nat.mul_lt_mul_of_pos_left P.dense (Fintype.card_pos (α := H))]

end ShearedPencil

end CubicBentDuals
