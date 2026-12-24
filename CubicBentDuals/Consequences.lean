import CubicBentDuals.Classification

/-!
# Equality in the Walsh bound

At unit correlation the squared distance between the Walsh spectrum
and a signed multiple of the second sign vector vanishes. The common
frame gives even dimension. Theorem A then applies in both directions.
-/

namespace CubicBentDuals
open Finset

/-- The same normalization as `walshCorrelation`, on arbitrary Boolean functions. -/
noncomputable def functionCorrelation {n : ℕ} (f g : Basis n → Bool) : ℝ :=
  (bilinearSum f g : ℝ) / (Real.sqrt (2 ^ n)) ^ 3

/-- Theorem B on functions given by a degree bound. -/
theorem unit_isolation_functions {n : ℕ} (f g : Basis n → Bool)
    (hf : Degree 3 f) (hg : Degree 3 g)
    (loss : 1 - functionCorrelation f g ^ 2 ≤ 1 / (2 : ℝ) ^ 30) :
    |functionCorrelation f g| = 1 ∧ ∃ m, n = 2 * m := by
  obtain ⟨P, hp⟩ := exists_phase_of_degree_three f hf
  obtain ⟨Q, hq⟩ := exists_phase_of_degree_three g hg
  rw [← funext hp, ← funext hq] at loss ⊢
  refine ⟨unit_isolation P Q loss, ?_⟩
  let F : Family n 0 := ⟨fun _ => P, fun _ => Q⟩
  have budget : Budget (walshCorrelation P Q) F.corr := by
    simp only [Budget, F, Family.corr, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  obtain ⟨m, B, _⟩ := Bridge.splitting.frame (Bridge.splitting.start P Q) budget loss
  have card := Fintype.card_congr B.L
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← pow_add] at card
  exact ⟨m, by rw [two_mul]; exact (Nat.pow_right_injective (by decide : 1 < 2) card).symm⟩

private theorem swap_sum {n : ℕ} (f g : Basis n → Bool) :
    bilinearSum f g = bilinearSum g f := by
  unfold bilinearSum
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [dot_symm x y]
  ring

private theorem dual_of_sum {m : ℕ} {f g : Basis (2 * m) → Bool} {b : Bool}
    (unit : bilinearSum f g = sign b * ((2 : ℤ) ^ m) ^ 3) :
    IsBentDual f (fun y => xor (g y) b) := by
  let w := walsh (fun x => sign (f x))
  let k := (2 : ℤ) ^ m
  have norm : ∑ y, (w y)^2 = k^4 := by
    rw [walsh_sign_norm, show (4 : ℤ) = 2^2 by decide, ← pow_mul]
    unfold k
    rw [← pow_mul]
    congr 1
    omega
  have inner : ∑ y, w y * sign (g y) = sign b * k^3 := by
    rw [← show bilinearSum f g = ∑ y, w y * sign (g y) by
      simp only [bilinearSum, w, walsh, sum_mul]]
    exact unit
  have card : (Fintype.card (Basis (2 * m)) : ℤ) = k^2 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, k, ← pow_mul, mul_comm m 2]
  have sq (c : Bool) : sign c ^ 2 = 1 := by cases c <;> decide
  have zero : ∑ y, (w y - k * sign (xor (g y) b))^2 = 0 := by
    have expand (y) : (w y - k * sign (xor (g y) b))^2 =
        (w y)^2 + k^2 - (2 * k * sign b) * (w y * sign (g y)) := by
      rw [sub_sq, mul_pow, sq, mul_one, sign_bxor]
      ring
    simp_rw [expand]
    rw [sum_sub_distrib, sum_add_distrib, norm, sum_const, card_univ, nsmul_eq_mul, card,
      ← mul_sum, inner]
    cases b <;> norm_num [sign] <;> ring
  intro y
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero y (mem_univ _)))

/-- A common sign for the two duality identities. -/
private theorem common_sign {m : ℕ} {f g : Basis (2 * m) → Bool}
    (unit : |functionCorrelation f g| = 1) :
    ∃ b : Bool, IsBentDual f (fun y => xor (g y) b) ∧ IsBentDual g (fun x => xor (f x) b) := by
  have root : Real.sqrt ((2 : ℝ) ^ (2 * m)) = (2 : ℝ) ^ m := by
    rw [mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  rw [functionCorrelation, root, abs_div, abs_of_pos (by positivity :
    (0 : ℝ) < ((2 : ℝ)^m)^3), div_eq_iff (by positivity), one_mul] at unit
  have eq : |bilinearSum f g| = ((2 : ℤ)^m)^3 := by exact_mod_cast unit
  obtain ⟨b, hb⟩ : ∃ b, bilinearSum f g = sign b * ((2 : ℤ)^m)^3 := by
    rcases le_total 0 (bilinearSum f g) with h | h
    · exact ⟨false, by rw [abs_of_nonneg h] at eq; simp [sign, eq]⟩
    · rw [abs_of_nonpos h] at eq
      exact ⟨true, by simp [sign, ← eq]⟩
  exact ⟨b, dual_of_sum hb, dual_of_sum ((swap_sum g f).trans hb)⟩

/-- The complete equality conclusion, with a single constant flip for both duals. -/
theorem unit_isolation_classification {n : ℕ} (f g : Basis n → Bool)
    (hf : Degree 3 f) (hg : Degree 3 g)
    (loss : 1 - functionCorrelation f g ^ 2 ≤ 1 / (2 : ℝ) ^ 30) :
    ∃ (m : ℕ) (e : n = 2 * m) (b : Bool),
      let F : Basis (2 * m) → Bool := e ▸ f
      let G : Basis (2 * m) → Bool := e ▸ g
      IsBentDual F (fun y => xor (G y) b) ∧ IsBentDual G (fun x => xor (F x) b) ∧
        InCompletedMM F ∧ InCompletedMM G := by
  obtain ⟨unit, m, rfl⟩ := unit_isolation_functions f g hf hg loss
  obtain ⟨b, fg, gf⟩ := common_sign unit
  exact ⟨m, rfl, b, fg, gf,
    cubic_bent_cubic_dual_mem_Msharp _ _ hf (hg.add (degree_const 3 b)) fg,
    cubic_bent_cubic_dual_mem_Msharp _ _ hg (hf.add (degree_const 3 b)) gf⟩

end CubicBentDuals
