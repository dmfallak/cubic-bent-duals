import CubicBentDuals.Isolation.ExactWidth

/-!
# Minimum alignment for a paired row

Count all forward support points at which the reverse direction fails
the minimum test or the signed entry differs. Above half width at
least one point must fail, by exact descent.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

theorem coefficient_norm (J : W ≃ₗ[𝔽] Dual 𝔽 W) (q : W → 𝔽) :
    ∑ v, (coefficient J q v)^2 = 1 := by
  have h : ∑ v, (labelSum LinearMap.id q (J v) 0:ℝ)^2 = (Fintype.card W:ℝ)^2 :=
    by exact_mod_cast label_norm LinearMap.id q J 0
  simp only [coefficient,div_pow,← sum_div,h,div_self (by positivity : (Fintype.card W:ℝ)^2 ≠ 0)]

noncomputable def missed (J : W ≃ₗ[𝔽] Dual 𝔽 W) (f g : W → 𝔽)
    (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (a : W) (d : ℕ) :=
  univ.filter (fun v => coefficient J (diff f a) v ≠ 0 ∧
    ¬(v ≠ 0 ∧ finrank 𝔽 (LinearMap.range (U v)) = d ∧
      coefficient J (diff g v) a = coefficient J (diff f a) v))

theorem alignment_local (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (a : W) (na : a ≠ 0)
    (d : ℕ) (dim : finrank 𝔽 (LinearMap.range (T a)) = d)
    (ambient : ∀ v ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U v))) :
    ((missed J f g U a d).card:ℝ) ≤ 2 * (1 - rowCheck J f g a) * 2^d := by
  let x := coefficient J (diff f a)
  let y (v : W) := coefficient J (diff g v) a
  let A := missed J f g U a d
  have cost (v : W) : (if v ∈ A then (1:ℝ) else 0) ≤
      2 * (x v ^ 2 - x v * y v) * 2^d := by
    by_cases bad : v ∈ A
    · rw [ite_eq_left bad]
      obtain ⟨nx,mis⟩ := (mem_filter.mp bad).2
      have strict : 2 * (x v * y v) ≤ x v ^ 2 := by
        by_cases rev : y v = 0
        · rw [rev,mul_zero,mul_zero]; exact sq_nonneg _
        have nv : v ≠ 0 := by rintro rfl; exact rev (zero_diff J g a na)
        obtain ⟨i,ri,ei⟩ := coefficient_power J _ (T a) (cf.symm a) (cf a) v nx
        obtain ⟨j,rj,ej⟩ := coefficient_power J (diff g v) (U v) (cg.symm v) (cg v) a rev
        have lo := ambient v nv
        change |x v| = _ at ei
        change |y v| = _ at ej
        by_cases e : i = j
        · have same : |y v| = |x v| := by rw [ei,ej,e]
          rcases abs_eq_abs.mp same with h|h
          · exact (mis ⟨nv,by omega,h⟩).elim
          rw [h]
          nlinarith [sq_nonneg (x v)]
        have drop : 2 * |y v| ≤ |x v| := by
          rw [ei,ej,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
            one_mul,mul_comm,← pow_succ]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have p := mul_le_mul_of_nonneg_left drop (abs_nonneg (x v))
        rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,← abs_mul,← sq,sq_abs] at p
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans p
      have e : x v ^ 2 * 2^d = 1 := by
        rw [← dim]
        exact fixed_energy J _ (T a) (cf.symm a) (cf a) v nx
      rw [← e]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [ite_eq_right bad]
    by_cases zero : x v = 0
    · simp [zero]
    have ok : v ≠ 0 ∧ finrank 𝔽 (LinearMap.range (U v)) = d ∧ y v = x v :=
      of_not_not (fun h => bad (mem_filter.mpr ⟨mem_univ _,zero,h⟩))
    rw [ok.2.2,sq,sub_self,mul_zero,zero_mul]
  have h := sum_le_sum (s := univ) (fun v _ => cost v)
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,← sum_mul,← mul_sum,sum_sub_distrib,
    show ∑ v, x v ^ 2 = 1 from coefficient_norm J _] at h
  exact h

theorem alignment_count (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x) (a : W) (na : a ≠ 0)
    (d : ℕ) (dim : finrank 𝔽 (LinearMap.range (T a)) = d)
    (ambient : ∀ v ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U v))) :
    ((missed J f g U a d).card:ℝ) ≤ 4 * pairedLoss J f g * 2^d := by
  have check : 1 - 2 * pairedLoss J f g ≤ rowCheck J f g a := paired_check J f g js a
  exact (alignment_local cf cg J a na d dim ambient).trans
    (mul_le_mul_of_nonneg_right (by linarith only [check]) (by positivity))

theorem wide_rank (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x) (a : W) (na : a ≠ 0)
    (d : ℕ) (dim : finrank 𝔽 (LinearMap.range (T a)) = d)
    (wide : finrank 𝔽 W < 2*d)
    (ambient : ∀ v ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U v)))
    (near : pairedLoss J f g ≤ 4/2^30) : 26 ≤ d := by
  have bad := inexact_wide cf cg J js a na (by omega) (by rw [dim]; exact ambient)
  have ne : (missed J f g U a d).Nonempty := by
    by_contra empty
    apply bad.ne
    unfold rowCheck
    rw [← coefficient_norm J (diff f a)]
    apply sum_congr rfl
    intro v _
    by_cases hz : coefficient J (diff f a) v = 0
    · simp [hz]
    have eq : v ≠ 0 ∧ finrank 𝔽 (LinearMap.range (U v)) = d ∧
        coefficient J (diff g v) a = coefficient J (diff f a) v :=
      of_not_not (fun h => empty ⟨v,mem_filter.mpr ⟨mem_univ _,hz,h⟩⟩)
    rw [eq.2.2,sq]
  have one : 1 ≤ ((missed J f g U a d).card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have e := one.trans (alignment_count cf cg J js a na d dim ambient)
  by_contra! short
  have p := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show d ≤ 25 by omega)
  have cmp := mul_le_mul (mul_le_mul_of_nonneg_left near (by norm_num : (0:ℝ) ≤ 4)) p
    (by positivity) (by norm_num)
  exact (not_le_of_gt (by norm_num : 4 * (4 / 2^30) * (2:ℝ)^25 < 1)) (e.trans cmp)

end CubicBentDuals
