import CubicBentDuals.Preliminaries.Phases
import Mathlib.Analysis.Real.Sqrt

/-! # Walsh orthogonality, autocorrelation and normalization -/

namespace CubicBentDuals
open Finset

theorem sign_dotB_sum_zero {k : Nat} {u : Basis k} (hu : u ≠ zeroVec k) :
    ∑ x : Basis k, (if dotB u x then (-1 : Int) else 1) = 0 := by
  have hex : ∃ i : Fin k, u i = true := by
    by_contra h
    push Not at h
    apply hu
    funext i
    cases hui : u i
    · rfl
    · exact absurd hui (h i)
  obtain ⟨i, hi⟩ := hex
  have hshift : ∑ x : Basis k, (if dotB u (xorVec x (unitVec i)) then (-1 : Int) else 1) =
      ∑ x : Basis k, (if dotB u x then (-1 : Int) else 1) := by
    exact Equiv.sum_comp (shift (unitVec i)) (fun x => if dotB u x then (-1 : Int) else 1)
  have hneg : ∑ x : Basis k, (if dotB u (xorVec x (unitVec i)) then (-1 : Int) else 1) =
      -(∑ x : Basis k, (if dotB u x then (-1 : Int) else 1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [dotB_xor_right, dotB_unit_right, hi]
    cases dotB u x <;> rfl
  omega

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_bxor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

theorem character_sum {k : Nat} (a : Basis k) :
    (∑ θ : Basis k, sign (dotB a θ)) = if a=zeroVec k then (2 : Int)^k else 0 := by
  classical
  by_cases h : a=zeroVec k
  · subst a; simp [sign,dotB_zero_left]
  · simpa only [h,↓reduceIte,sign] using sign_dotB_sum_zero h

theorem WalshFiber.orthogonal {k : Nat} (a b : Basis k) :
    (∑ θ : Basis k, sign (dotB a θ) * sign (dotB b θ)) = if a=b then (2 : Int)^k else 0 := by
  simpa only [dotB_xor_left,sign_bxor,xorVec_eq_zero_iff] using character_sum (xorVec a b)

variable {n : ℕ}

/-- Unnormalized integer Walsh transform. -/
def walsh (ψ : Basis n → ℤ) (y : Basis n) : ℤ := ∑ x, ψ x * sign (dotB x y)

/-- The Walsh coefficient of a directional derivative. -/
def derivWalsh (f : Basis n → Bool) (a b : Basis n) : ℤ :=
  walsh (fun x => sign (bDeriv f a x)) b

theorem walsh_inversion (f : Basis n → ℤ) (a : Basis n) :
    (∑ y, sign (dotB a y) * walsh f y) = (2:ℤ)^n * f a := by
  simp only [walsh, mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm (sign (dotB a _)) (f _), ← mul_sum, WalshFiber.orthogonal]
  simp [mul_ite, mul_comm]

/-- The Walsh transform of a squared spectrum is a scaled autocorrelation. -/
theorem walsh_parity (b : Basis n → ℤ) (u : Basis n) :
    (∑ y, sign (dotB u y) * (walsh b y)^2) = (2:ℤ)^n * ∑ x, b x * b (xorVec x u) := by
  calc
    _ = ∑ y, ∑ x, b x * (sign (dotB (xorVec x u) y) * walsh b y) := by
      apply sum_congr rfl
      intro y _
      simp only [dotB_xor_left, sign_bxor, ← mul_assoc, ← sum_mul, pow_two]
      unfold walsh
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, walsh_inversion, mul_left_comm (b _) ((2:ℤ)^n), mul_sum]

/-- The squared Walsh coefficients of a sign function on `k` coordinates add up to `4^k`. -/
theorem walsh_sign_norm {n : Nat} (φ : Basis n → Bool) :
    ∑ y, (walsh (fun x => sign (φ x)) y)^2 = (4:ℤ)^n := by
  have h := walsh_parity (fun x => sign (φ x)) (zeroVec n)
  simp only [dotB_zero_left, xorVec_zero_right] at h
  have one (x : Basis n) : sign (φ x) * sign (φ x) = 1 := by cases φ x <;> rfl
  simp only [one, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have h4 : (4:ℤ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  rw [h4]
  simpa [sign] using h


def signed (g : Basis n → Bool) (a : Basis n → ℤ) (x : Basis n) : ℤ := sign (g x) * a x

/-- The spectrum of `F` multiplied pointwise by the signs of `G`. -/
def modulatedWalsh (F G : Basis n → Bool) : Basis n → ℤ := signed G (walsh fun x => sign (F x))

/-- Unnormalized bilinear Walsh sum. -/
def bilinearSum (F G : Basis n → Bool) : ℤ :=
  ∑ y, ∑ x, sign (F x) * sign (dotB x y) * sign (G y)

/-- Normalization by `2^(3n/2)`, also in odd dimension. -/
noncomputable def walshCorrelation (f g : Phase n) : ℝ :=
  (bilinearSum (phaseBit f) (phaseBit g) : ℝ) / (Real.sqrt (2 ^ n)) ^ 3

end CubicBentDuals
