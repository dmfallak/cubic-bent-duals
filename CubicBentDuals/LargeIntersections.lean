import Mathlib.Tactic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Kernel intersections on a contraction image

The rank inequality applies to subspaces of the true contraction kernels, so
it works on a restriction and on the ambient space. Further estimates for
LARGE-INTERSECTIONS.md use finite sums and real inequalities.
-/

namespace CubicBentDuals.LargeIntersections

open Module Submodule Finset

/-- The two sums of kernel subspaces are orthogonal for the third direction.
Here D may be strictly smaller than the kernel of the restricted form. -/
theorem triple_rank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : V →ₗ[K] LinearMap.BilinForm K V)
    (symm : ∀ a u v, U a u v = U a v u) (D : V → Submodule K V)
    (zero : ∀ a u, u ∈ D a → ∀ v, U a u v = 0)
    (t x y : V) (add : t = x + y) :
    finrank K (LinearMap.range (U t)) + 2 * finrank K (D t) +
        finrank K (D x) + finrank K (D y) ≤
      2 * finrank K V + finrank K ↥(D t ⊓ D x) + finrank K ↥(D t ⊓ D y) := by
  have orth : D t ⊔ D y ≤ (U t).orthogonal (D t ⊔ D x) := by
    intro v hv
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_sup.mp hu
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.mp hv
    have cross : U t s q = 0 := by
      rw [add, map_add, LinearMap.add_apply, LinearMap.add_apply, zero x s hs, symm y s q,
        zero y q hq, add_zero]
    rw [map_add (U t) r s, LinearMap.add_apply, zero t r hr, zero_add, map_add, cross, add_zero,
      symm t s p, zero t p hp]
  have h₁ := finrank_mono orth
  have h₂ := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := U t) (D t ⊔ D x)
  have h₃ := finrank_mono (inf_le_right (a := D t ⊔ D x) (b := LinearMap.ker (U t)))
  have h₄ := (U t).finrank_range_add_finrank_ker
  have h₅ := finrank_sup_add_finrank_inf_eq (D t) (D x)
  have h₆ := finrank_sup_add_finrank_inf_eq (D t) (D y)
  omega

/-- A single rank bound suffices after bounding the other two kernel sizes.
All inputs are base-two logarithms. -/
theorem triple_weight (d k g a b c r : ℕ)
    (hb : b ≤ k) (hc : c ≤ k)
    (ht : g + 2*a + b + c ≤ 2*d + 2*r) :
    2*(a+b+c) + g ≤ 2*(k+d+r) := by omega

/-- The double count uses only the symmetry of the kernel incidence table. -/
theorem common_mass {ι : Type*} [Fintype ι] (A : ι → ι → ℝ)
    (symm : ∀ x z, A x z = A z x) :
    ∑ x, ∑ y, ∑ z, A x z * A y z = ∑ z, (∑ x, A z x)^2 := by
  have swap (x : ι) : ∑ y, ∑ z, A x z * A y z = ∑ z, ∑ y, A x z * A y z := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp_rw [← mul_sum, ← sum_mul, fun x => symm x z, sq]

/-- A lower bound from the constant Fourier coefficient of the weight. -/
theorem positive_cubes {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι)
    (nonneg : ∀ j, 0 ≤ f j) :
    (f i)^3 ≤ ∑ j, (f j)^3 :=
  single_le_sum (f := fun j => (f j)^3) (fun j _ => pow_nonneg (nonneg j) _) (mem_univ i)

/-- Average row length suffices when only one cell is tested per row.
The b terms here are the coefficient energies on the row supports. -/
theorem average_rows {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (q : ℝ) (bound : ∑ i, b i ≤ q) :
    (∑ i, Real.sqrt (a i * b i))^2 ≤ (∑ i, a i) * q := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (b i))
  simp_rw [Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] at h
  simp_rw [Real.sqrt_mul (ha _)]
  exact h.trans (mul_le_mul_of_nonneg_left bound (sum_nonneg fun i _ => ha i))

/-- A minimum direction at the endpoint would have too few additive triples. -/
theorem density_conflict (p mass bias triples : ℝ)
    (hp : 49/100 ≤ p) (hp' : p ≤ 1) (hm : 99/100 ≤ mass)
    (hb : bias ≤ 1/2) (lower : mass*p^2 - bias*p*(1-p) ≤ triples)
    (upper : triples ≤ 1/100) : False := by
  have pn : 0 ≤ p := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg p),
    mul_le_mul_of_nonneg_right hb (mul_nonneg pn (show 0 ≤ 1-p by linarith)),
    mul_nonneg (show 0 ≤ p-49/100 by linarith) pn]

/-- Count good rows and columns, charging their overlap to the intersections. -/
theorem two_coordinates (bad peak deviation inside : ℝ)
    (both : 2*(peak-bad) ≤ 1+deviation+inside) :
    1 ≤ 2*(1-peak) + 2*bad + deviation + inside := by linarith

/-- In the two ranges of the dyadic ratio, the normalized intersection
estimate contradicts the lower bound from the two coordinate projections. -/
theorem boundary_conflict (p b : ℝ)
    (range : 1/16 ≤ b ∧ b ≤ 1/8 ∨ 1/4 ≤ b ∧ b ≤ 1)
    (weight : p^3 ≤ (1 + 3*b^2 + 2*b + 2*b^3)/16384)
    (capacity : 95/100 ≤ p/b + 2*Real.sqrt (p*b)) : False := by
  rcases range with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · have hb : 0 < b := by linarith
    have small : p ≤ 44/1000 := by
      by_contra! h
      have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 44/1000) h.le 3
      linarith [pow_le_pow_left₀ hb.le hi 2, pow_le_pow_left₀ hb.le hi 3]
    have ratio : p/b ≤ 704/1000 := (div_le_iff₀ hb).mpr (by linarith)
    have root : Real.sqrt (p*b) ≤ 75/1000 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [mul_le_mul small hi hb.le (by norm_num)]⟩
    linarith
  · have hb : 0 < b := by linarith
    have small : p ≤ 8/100 := by
      by_contra! h
      have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/100) h.le 3
      linarith [pow_le_pow_left₀ hb.le hi 2, pow_le_pow_left₀ hb.le hi 3]
    have ratio : p/b ≤ 32/100 := (div_le_iff₀ hb).mpr (by linarith)
    have root : Real.sqrt (p*b) ≤ 29/100 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [mul_le_mul small hi hb.le (by norm_num)]⟩
    linarith

/-- Centering both indicators turns the norm error into a fraction of
the missing collision probability. -/
theorem centered (collision change omitted b : ℝ)
    (bc : b ≤ 1/32) (hc : collision ≤ 1)
    (err : change ≤ 32/(2:ℝ)^30) (zero : omitted ≤ 2/(2:ℝ)^28)
    (mix : 1 - collision ≤ 2*change + b*(1-collision) + omitted) :
    1 - collision ≤ 1/1000000 := by
  nlinarith [mul_le_mul_of_nonneg_right bc (show 0 ≤ 1-collision by linarith)]

/-- A bounded potential absorbs the quadratic correction in the descent. -/
theorem potential_step (e child : ℝ) (he : 0 ≤ e) (hc : 0 ≤ child)
    (h : child ≤ (8/3)*(1+9*e)*e) :
    child / (1+6*child) ≤ 8/3 * (e / (1+6*e)) := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rcases le_total child (8/3*e) with h' | h'
  · nlinarith [mul_nonneg he hc]
  · nlinarith [mul_le_mul_of_nonneg_right h' he]

end CubicBentDuals.LargeIntersections
