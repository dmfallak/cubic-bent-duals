import CubicBentDuals.Isolation.WidthVariance

/-!
# Two averaged error bounds for the capacity count
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Width
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}
  {d k : ℕ}

omit [Fintype W] [AddCommGroup W] [Module 𝔽 W] in
private theorem cs (A : Finset W) (X : W → ℝ) (b : ℝ) (pos : 0 ≤ b)
    (h : A.card * (∑ a ∈ A, X a ^ 2) ≤ b^2) : ∑ a ∈ A, X a ≤ b := by
  have e := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) X
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at e
  nlinarith only [pos,e.trans h]

variable (J : W ≃ₗ[𝔽] Dual 𝔽 W)

theorem nonminimum_budget (cf : Cubic f T) (dim : d + k = finrank 𝔽 W)
    (bound : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a)))
    (B : Finset W) (b : ℝ) (pos : 0 ≤ b)
    (small : (Bᶜ.card:ℝ) * ((2:ℝ)^k)^2 ≤ (b * Fintype.card W)^2) :
    (∑ a ∈ minima T d, ∑ t ∈ Bᶜ, uniform (images J T a) t) ≤
      (Bᶜ.card:ℝ) + b * Fintype.card W := by
  let A := minima T d
  let N : ℝ := Fintype.card W
  let m : ℝ := A.card / N
  let R := load A (images J T)
  have np : 0 < N := by unfold N; positivity
  have le : (A.card:ℝ) ≤ N := by unfold N; exact_mod_cast card_le_univ A
  have up : m ≤ 1 := (div_le_one np).mpr le
  have eq : N * m = A.card := mul_div_cancel₀ _ np.ne'
  have var : (∑ v, (R v - m)^2) ≤ ((2:ℝ)^k)^2 := by
    have h : N * (∑ v, R v ^ 2) ≤ A.card * (A.card + ((2:ℝ)^k)^2) :=
      cap J cf dim bound _ (fun a _ => parallel_images J cf a)
    have e : ∑ v, R v = (A.card:ℝ) := total J T A
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,e,
      sum_const,card_univ,nsmul_eq_mul]
    change (∑ v, R v ^ 2) - _ + N * m^2 ≤ _
    apply le_of_mul_le_mul_left _ np
    linarith only [h,congrArg (fun x : ℝ => (x - A.card)^2) eq,
      mul_le_mul_of_nonneg_right le (sq_nonneg ((2:ℝ)^k))]
  have h := cs Bᶜ (fun v => R v - m) (b * N) (by positivity)
    ((mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans var)
      (Nat.cast_nonneg _)).trans small)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  rw [sum_comm]
  change ∑ v ∈ Bᶜ, R v ≤ _ + b * N
  linarith only [h, mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) Bᶜ.card)]

theorem solution_budget (cf : Cubic f T) (cg : Cubic g U) (dim : d + k = finrank 𝔽 W)
    (left : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a)))
    (right : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U a)))
    (c : W → W) (pick : ∀ a ∈ minima T d, c a ∈ LinearMap.ker (T a) ∧ c a ≠ 0)
    (b : ℝ) (pos : 0 ≤ b)
    (small : ((minima U d)ᶜ.card:ℝ) * ((2:ℝ)^k)^3 ≤ (b * Fintype.card W)^2) :
    (∑ a ∈ minima T d, (load univ (images J U) (c a) - 1)) ≤ b * Fintype.card W := by
  let A := minima T d
  let N : ℝ := Fintype.card W
  let q : ℝ := 2^k
  let F := load univ (images J U)
  let X (z : W) := (F z - 1)^2
  have multi : (∑ a ∈ A, X (c a)) ≤ q * (∑ z ∈ univ.erase 0, X z) := by
    have e (a : W) (ha : a ∈ A) :
        X (c a) = ∑ z ∈ univ.erase 0, if c a = z then X z else 0 := by
      simp [(pick a ha).2]
    rw [sum_congr rfl e,sum_comm,mul_sum]
    apply sum_le_sum
    intro z hz
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have sub : (A.filter fun a => c a = z) ⊆ pts (LinearMap.ker (T z)) := by
      intro a ha
      obtain ⟨mem,he⟩ := mem_filter.mp ha
      rw [mem_pts,swap cf,← he]
      exact (pick a mem).1
    have hi : finrank 𝔽 (LinearMap.ker (T z)) ≤ k := by
      have := left z (mem_erase.mp hz).1
      have := (T z).finrank_range_add_finrank_ker
      omega
    unfold q
    exact_mod_cast (card_le_card sub).trans ((size_pts _).le.trans
      (Nat.pow_le_pow_right (by decide) hi))
  have le : (A.card:ℝ) ≤ N := by unfold N; exact_mod_cast card_le_univ A
  have var : N * (∑ z ∈ univ.erase 0, X z) ≤ ((minima U d)ᶜ.card:ℝ) * q^2 :=
    off_origin J cg dim right
  apply cs _ _ _ (by positivity)
  refine le_trans ?_ small
  change A.card * (∑ a ∈ A, X (c a)) ≤ ((minima U d)ᶜ.card:ℝ) * q^3
  refine (mul_le_mul le multi (sum_nonneg fun _ _ => sq_nonneg _) (by unfold N; positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left var (show 0 ≤ q by unfold q; positivity)]

end Width
end CubicBentDuals
