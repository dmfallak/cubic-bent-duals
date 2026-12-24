import CubicBentDuals.Isolation.Incidence

/-!
# Collisions of uniform affine supports

Translate by any common point to count the overlap. Combining this with
kernel incidence and Cauchy–Schwarz avoids a Fourier norm estimate.
-/

namespace CubicBentDuals
open Finset Module Submodule
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

/-- All differences in S annihilate K under the fixed pairing. -/
def Parallel (J : V ≃ₗ[𝔽] Dual 𝔽 V) (S : Finset V) (K : Submodule 𝔽 V) : Prop :=
  S.card = 2^finrank 𝔽 K.dualAnnihilator ∧
    ∀ v ∈ S, ∀ w ∈ S, J (v-w) ∈ K.dualAnnihilator

theorem overlap [DecidableEq V] (J : V ≃ₗ[𝔽] Dual 𝔽 V) (S T : Finset V)
    (K L : Submodule 𝔽 V) (h : Parallel J S K) (k : Parallel J T L) :
    Fintype.card V * (S ∩ T).card ≤ 2^finrank 𝔽 ↥(K ⊓ L) * (S.card*T.card) := by
  classical
  by_cases ne : (S ∩ T).Nonempty
  · obtain ⟨w, hw⟩ := ne
    obtain ⟨hs, ht⟩ := mem_inter.mp hw
    let U := (K ⊔ L).dualAnnihilator
    let f : ↥(S ∩ T) → U := fun v => ⟨J ((v : V)-w), by
      obtain ⟨a,b⟩ := mem_inter.mp v.property
      unfold U
      rw [dualAnnihilator_sup_eq]
      exact ⟨h.2 _ a w hs, k.2 _ b w ht⟩⟩
    have inj : Function.Injective f := by
      intro x y e
      exact Subtype.ext (sub_left_inj.mp <| J.injective (congrArg Subtype.val e))
    let _ : Fintype (Dual 𝔽 V) := Fintype.ofEquiv V J.toEquiv
    have b := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe, binary_card] at b
    refine (Nat.mul_le_mul_left _ b).trans ?_
    rw [binary_card, h.1, k.1, ← pow_add, ← pow_add, ← pow_add]
    have eq (H : Submodule 𝔽 V) : finrank 𝔽 H + finrank 𝔽 H.dualAnnihilator =
        finrank 𝔽 V := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    have := eq K
    have := eq L
    have := eq (K ⊔ L)
    have := finrank_sup_add_finrank_inf_eq K L
    apply Nat.pow_le_pow_right (by decide)
    unfold U
    omega
  rw [not_nonempty_iff_eq_empty.mp ne, card_empty, mul_zero]
  exact Nat.zero_le _

open scoped Classical in
noncomputable def uniform (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 / S.card else 0

theorem collision (J : V ≃ₗ[𝔽] Dual 𝔽 V) (S T : Finset V)
    (K L : Submodule 𝔽 V) (h : Parallel J S K) (k : Parallel J T L) :
    Fintype.card V * (∑ v, uniform S v * uniform T v) ≤
      (2:ℝ)^finrank 𝔽 ↥(K ⊓ L) := by
  classical
  have eq (v : V) : uniform S v * uniform T v =
      if v ∈ S ∩ T then 1 / ((S.card:ℝ)*T.card) else 0 := by
    simp only [uniform, mem_inter]
    by_cases a : v ∈ S <;> by_cases b : v ∈ T <;> simp [a,b,mul_comm]
  have sp : 0 < (S.card:ℝ) := by rw [h.1]; positivity
  have tp : 0 < (T.card:ℝ) := by rw [k.1]; positivity
  simp_rw [eq]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc,
    mul_one, div_le_iff₀ (by positivity)]
  exact_mod_cast overlap J S T K L h k


/-- If each row is nearly supported on A, the column loads have high
second moment on A. But the collision bound controls even the full sum. -/
theorem load_bound {ι : Type*} [Fintype ι] (A : Finset ι) (ne : A.Nonempty)
    (a b : ℝ) (pa : 0 ≤ a) (gap : b < a^2)
    (P : ι → ι → ℝ) (dense : ∀ u ∈ A, a ≤ ∑ v ∈ A, P u v)
    (cap : ∀ u ∈ A, ∑ w ∈ A, (Fintype.card ι : ℝ) * (∑ v, P u v * P w v)
      ≤ (b) * Fintype.card ι) : False := by
  let L (v : ι) := ∑ u ∈ A, P u v
  have mass : (A.card:ℝ) * (a) ≤ ∑ v ∈ A, L v := by
    unfold L
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum dense
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) L
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have lower : ((A.card:ℝ) * (a))^2 ≤ A.card * ∑ v, L v^2 :=
    (pow_le_pow_left₀ (by positivity) mass 2).trans (cs.trans
      (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (by positivity)))
  have upper : (Fintype.card ι:ℝ) * ∑ v, L v^2 ≤
      A.card * (b * Fintype.card ι) := by
    have eq (v : ι) : L v^2 = ∑ u ∈ A, ∑ w ∈ A, P u v * P w v := by
      simp only [L, sq, sum_mul_sum]
    simp_rw [eq]
    rw [sum_comm, mul_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    rw [sum_comm, mul_sum]
    exact cap u hu
  have ap : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have bp : 0 < (Fintype.card ι:ℝ) := lt_of_lt_of_le ap (by exact_mod_cast card_le_univ A)
  have h := mul_le_mul_of_nonneg_left lower bp.le
  have hh := mul_le_mul_of_nonneg_left upper ap.le
  nlinarith only [h, hh, mul_pos (mul_pos bp (sq_pos_of_pos ap)) (sub_pos.mpr gap)]

/-- Strictly more than half the ambient dimension in every nonzero row
forces some minimum row to lose more than 1 percent. -/
theorem no_retention (J : V ≃ₗ[𝔽] Dual 𝔽 V) (S : V → Finset V) (K : V → Submodule 𝔽 V)
    (A : Finset V) (ne : A.Nonempty) (nz : ∀ u ∈ A, u ≠ 0)
    (density : 3 * A.card ≤ 2 * Fintype.card V) (swap : ∀ a b, a ∈ K b ↔ b ∈ K a)
    (even : Even (finrank 𝔽 V)) (strict : ∀ u ≠ 0, 2 * finrank 𝔽 (K u) < finrank 𝔽 V)
    (aff : ∀ u ∈ A, Parallel J (S u) (K u))
    (retain : ∀ u ∈ A, 99/100 ≤ ∑ v ∈ A, uniform (S u) v) : False := by
  apply load_bound A ne (99/100) (11/12) (by norm_num) (by norm_num) (fun u => uniform (S u)) retain
  intro u hu
  obtain ⟨m, hm⟩ := even
  have dim (c : V) (hc : c ≠ 0) : finrank 𝔽 (K c) ≤ m-1 := by
    have := strict c hc
    omega
  have bound := incidence K A u (m-1) swap dim
  have quarter : 4 * 2^(finrank 𝔽 (K u) + (m-1)) ≤ Fintype.card V := by
    rw [binary_card, show 4 = 2^2 by decide, ← pow_add]
    have := strict u (nz u hu)
    apply Nat.pow_le_pow_right (by decide)
    omega
  refine (sum_le_sum (fun w hw => collision J (S u) (S w) (K u) (K w)
    (aff u hu) (aff w hw))).trans ?_
  have nat : 12 * (∑ w ∈ A, 2^finrank 𝔽 ↥(K u ⊓ K w)) ≤ 11 * Fintype.card V := by omega
  have cast : 12 * (∑ w ∈ A, (2:ℝ)^finrank 𝔽 ↥(K u ⊓ K w)) ≤
      11 * Fintype.card V := by exact_mod_cast nat
  linarith

end CubicBentDuals
