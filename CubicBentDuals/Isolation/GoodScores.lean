import CubicBentDuals.Isolation.AmbientRows

/-!
# Good scores at a minimum of the mixing rank

The reverse row has energy strictly greater than half the forward
energy. Its nonzero energy is dyadic, so both mixing ranks agree.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V Λ : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [Fintype Λ] [Nonempty Λ]

omit [Module 𝔽 V] [Fintype V] in
theorem good_energy (A : V → V → Λ → ℝ) (τ : Equiv.Perm Λ) (S : V → Finset V)
    (m : V → ℕ) (card : ∀ u, (S u).card = 2^m u)
    (energy : ∀ u v, ∑ l, (A u v l)^2 = Fintype.card Λ * uniform (S u) v)
    (u v : V) (origin : ∀ l, A 0 u l = 0) (least : ∀ v ≠ 0, m u ≤ m v)
    (hv : v ∈ S u) (good : 99/100 / (S u).card < score A τ u v) :
    m v = m u ∧
    99/100 * ∑ l, (A u v l)^2 < ∑ l, A u v l * A v u (τ l) ∧
    ∑ l, (A v u l)^2 = ∑ l, (A u v l)^2 := by
  have forward : ∑ l, (A u v l)^2 = Fintype.card Λ * (1 / (S u).card : ℝ) := by
    simp [energy,uniform,hv]
  have pos : 0 < ∑ l, (A u v l)^2 := by rw [forward,card]; positivity
  have high : 99/100 * ∑ l, (A u v l)^2 < ∑ l, A u v l * A v u (τ l) := by
    unfold score at good
    rw [lt_div_iff₀ (by positivity)] at good
    rw [forward]
    convert good using 1
    ring
  have rev : (∑ l, (A u v l)^2) / 2 < ∑ l, (A v u l)^2 := by
    have h := sum_le_sum (s := univ) (fun l _ =>
      show 2 * (A u v l * A v u (τ l)) ≤ (A u v l)^2 + (A v u (τ l))^2 by
        nlinarith [sq_nonneg (A u v l - A v u (τ l))])
    rw [← mul_sum, sum_add_distrib, Equiv.sum_comp τ (fun l => (A v u l)^2)] at h
    linarith only [h,high,pos]
  have nz : v ≠ 0 := by
    rintro rfl
    simp [origin] at rev
    linarith
  rw [energy v,uniform] at rev
  split at rev
  · rename_i hu
    have eq : m v = m u := by
      apply le_antisymm _ (least v nz)
      by_contra! lt
      have double : 2 * (S u).card ≤ (S v).card := by
        rw [card,card,mul_comm,← pow_succ]
        exact Nat.pow_le_pow_right (by decide) lt
      have le := one_div_le_one_div_of_le
        (show 0 < 2 * ((S u).card:ℝ) by rw [card]; positivity)
        (show 2 * ((S u).card:ℝ) ≤ (S v).card by exact_mod_cast double)
      rw [forward] at rev
      apply rev.not_ge
      refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (Fintype.card Λ:ℝ))).trans ?_
      exact le_of_eq (by ring)
    refine ⟨eq,high,?_⟩
    simp only [forward, energy v, uniform, hu, ↓reduceIte, card, eq]
  · rw [mul_zero] at rev
    linarith

end CubicBentDuals
