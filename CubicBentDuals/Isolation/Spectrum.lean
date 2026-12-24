import CubicBentDuals.Preliminaries

/-!
# The shifted Walsh distribution

Each frequency carries the squared correlation obtained by adding the
corresponding linear form to the first polynomial. A check is a Walsh
coefficient of this probability distribution.
-/

namespace CubicBentDuals
open Finset
variable {n : ℕ}

noncomputable def weight (f g : Phase n) (c : Basis n) : ℝ :=
  (walsh (modulatedWalsh (phaseBit g) (phaseBit f)) c : ℝ)^2 / (2^n)^3

noncomputable def check (f g : Phase n) (u : Basis n) : ℝ :=
  ∑ c, (sign (dotB u c) : ℝ) * weight f g c

theorem weight_nonneg (f g : Phase n) (c : Basis n) : 0 ≤ weight f g c := by
  unfold weight
  positivity

theorem weight_shift (f g : Phase n) (c : Basis n) :
    weight f g c = (walshCorrelation (f ++ linPhase c) g)^2 := by
  have eq : walsh (modulatedWalsh (phaseBit g) (phaseBit f)) c =
      bilinearSum (phaseBit (f ++ linPhase c)) (phaseBit g) := by
    simp only [walsh, modulatedWalsh, signed, bilinearSum, phaseBit_append,
      phaseBit_linPhase, sign_bxor, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [dot_symm x y, dot_symm y c]
    ring
  rw [weight, eq, walshCorrelation, div_pow, ← pow_mul _ 3 2, Nat.mul_comm 3 2,
    pow_mul, Real.sq_sqrt (by positivity)]

theorem weight_zero (f g : Phase n) :
    weight f g (zeroVec n) = (walshCorrelation f g)^2 := by
  rw [weight_shift]
  have h : phaseBit (f ++ linPhase (zeroVec n)) = phaseBit f := by
    funext x
    rw [phaseBit_append, phaseBit_linPhase, dotB_zero_left, Bool.xor_false]
  rw [walshCorrelation, h, walshCorrelation]

theorem check_sum (f g : Phase n) (u : Basis n) :
    check f g u = (∑ c, sign (dotB u c) *
      (walsh (modulatedWalsh (phaseBit g) (phaseBit f)) c)^2 : ℤ) / ((2:ℝ)^n)^3 := by
  simp only [check, weight, ← mul_div_assoc, ← sum_div, Int.cast_sum, Int.cast_mul, Int.cast_pow]

theorem weight_total (f g : Phase n) : ∑ c, weight f g c = 1 := by
  have eq : check f g (zeroVec n) = ∑ c, weight f g c := by
    simp [check, dotB_zero_left, sign]
  rw [← eq, check_sum, walsh_parity]
  have sq (x : Basis n) :
      modulatedWalsh (phaseBit g) (phaseBit f) x * modulatedWalsh (phaseBit g) (phaseBit f) x =
      (walsh (fun y => sign (phaseBit g y)) x)^2 := by
    simp only [modulatedWalsh, signed]
    cases phaseBit f x <;> simp [sign, pow_two]
  simp only [xorVec_zero_right, sq, walsh_sign_norm]
  push_cast
  rw [div_eq_iff (by positivity), one_mul, ← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

end CubicBentDuals
