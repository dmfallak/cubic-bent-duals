import CubicBentDuals.Isolation.Collision

/-!
# Signed averages on a family of derivative rows

Use the two different consequences of the same signed check. Minimum
restricted rank gives retention. Minimum rank with one ambient argument
gives a dense set of agreements, even with a permutation of the labels.
-/

namespace CubicBentDuals
open Finset
open scoped Classical
variable {V Λ : Type*} [Fintype V] [Fintype Λ] [Nonempty Λ]

noncomputable def score (A : V → V → Λ → ℝ) (τ : Equiv.Perm Λ) (u v : V) : ℝ :=
  (∑ l, A u v l * A v u (τ l)) / Fintype.card Λ

theorem uniform_sum (S : Finset V) (ne : S.Nonempty) : ∑ v, uniform S v = 1 := by
  have pos : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  unfold uniform
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

/-- The reverse magnitude drops by a factor of two outside the minima
(including the zero direction, whose reverse entry vanishes). -/
theorem retention (A : V → V → Λ → ℝ) (τ : Equiv.Perm Λ) (u : V) (S M : Finset V)
    (ne : S.Nonempty)
    (energy : ∀ v, ∑ l, (A u v l)^2 = Fintype.card Λ * uniform S v)
    (gap : ∀ v l, A u v l ≠ 0 →
      |A v u (τ l)| ≤ (if v ∈ M then 1 else 1/2) * |A u v l|)
    (near : 1 - 2 / (2:ℝ)^12 ≤ ∑ v, score A τ u v) :
    99/100 ≤ ∑ v ∈ M, uniform S v := by
  have pos : 0 < (Fintype.card Λ:ℝ) := by positivity
  let c (v : V) : ℝ := if v ∈ M then 1 else 1/2
  have bound (v : V) : score A τ u v ≤
      (uniform S v + if v ∈ M then uniform S v else 0) / 2 := by
    have h (l : Λ) : A u v l * A v u (τ l) ≤ c v * (A u v l)^2 := by
      by_cases hz : A u v l = 0
      · simp [hz]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (gap v l hz) (abs_nonneg _)).trans ?_
      change |A u v l| * (c v * |A u v l|) ≤ _
      rw [← mul_assoc, mul_comm _ (c v), mul_assoc, ← sq, sq_abs]
    unfold score
    rw [div_le_iff₀ pos]
    refine (sum_le_sum (fun l _ => h l)).trans ?_
    rw [← mul_sum, energy]
    unfold c
    split <;> linarith
  have h := near.trans (sum_le_sum (fun v _ => bound v))
  rw [← sum_div, sum_add_distrib, uniform_sum S ne, sum_ite_mem, univ_inter] at h
  linarith

/-- A uniform upper bound on the reverse energy suffices. -/
theorem score_fraction (δ : ℝ) (A : V → V → Λ → ℝ) (τ : Equiv.Perm Λ) (u : V) (S : Finset V)
    (ne : S.Nonempty)
    (energy : ∀ v, ∑ l, (A u v l)^2 = Fintype.card Λ * uniform S v)
    (reverse : ∀ v, ∑ l, (A v u l)^2 ≤ Fintype.card Λ * (1 / S.card : ℝ))
    (near : 1 - δ ≤ ∑ v, score A τ u v) :
    (1 - 100*δ) * S.card ≤ ((S.filter fun v => 99/100 / S.card < score A τ u v).card:ℝ) := by
  have pos : 0 < (Fintype.card Λ:ℝ) := by positivity
  have sp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have outside (v : V) (hv : v ∉ S) : score A τ u v = 0 := by
    have e := energy v
    simp [uniform, hv] at e
    have zero (l : Λ) : A u v l = 0 := by
      have b := single_le_sum (f := fun l => (A u v l)^2) (fun _ _ => sq_nonneg _) (mem_univ l)
      nlinarith
    simp [score, zero]
  have upper (v : V) (hv : v ∈ S) : score A τ u v ≤ 1 / S.card := by
    have h := sum_le_sum (s := univ) (fun l _ =>
      show 2 * (A u v l * A v u (τ l)) ≤ (A u v l)^2 + (A v u (τ l))^2 by
        nlinarith [sq_nonneg (A u v l - A v u (τ l))])
    rw [← mul_sum, sum_add_distrib, energy, Equiv.sum_comp τ (fun l => (A v u l)^2)] at h
    simp only [uniform, hv, ↓reduceIte] at h
    unfold score
    rw [div_le_iff₀ pos]
    linarith [reverse v]
  have bound (v : V) (hv : v ∈ S) : score A τ u v ≤
      99/100 / S.card + (if 99/100 / S.card < score A τ u v then 1 else 0) /
        (100 * S.card) := by
    split
    · refine (upper v hv).trans ?_
      field_simp
      norm_num
    · rw [zero_div, add_zero]; exact le_of_not_gt (by assumption)
  rw [← sum_subset (subset_univ S) (fun v _ hv => outside v hv)] at near
  have h := near.trans (sum_le_sum bound)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, sum_boole] at h
  generalize (S.filter fun v => 99/100 / S.card < score A τ u v).card = b at *
  field_simp at h
  linarith

theorem dense_scores (A : V → V → Λ → ℝ) (τ : Equiv.Perm Λ) (u : V) (S : Finset V)
    (ne : S.Nonempty)
    (energy : ∀ v, ∑ l, (A u v l)^2 = Fintype.card Λ * uniform S v)
    (reverse : ∀ v, ∑ l, (A v u l)^2 ≤ Fintype.card Λ * (1 / S.card : ℝ))
    (near : 1 - 2 / (2:ℝ)^12 ≤ ∑ v, score A τ u v) :
    3 * S.card < 4 * (S.filter fun v => 99/100 / S.card < score A τ u v).card := by
  have h := score_fraction _ A τ u S ne energy reverse near
  have sp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  suffices 3 * (S.card:ℝ) < 4 * ((S.filter fun v => 99/100 / S.card < score A τ u v).card:ℝ)
    by exact_mod_cast this
  linarith

end CubicBentDuals
