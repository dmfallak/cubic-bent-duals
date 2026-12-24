import CubicBentDuals.Isolation.WidthOverlap

/-!
# Kernel addition from mutual image incidence
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Width
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}
  {d k : ℕ}

theorem cutoff (J : W ≃ₗ[𝔽] Dual 𝔽 W) (cf : Cubic f T)
    (dim : d + k = finrank 𝔽 W) (pos : 0 < k)
    (bound : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a)))
    (narrow : 3*k ≤ d)
    (tiny : 1024 * ((2:ℝ)^k)^2 ≤ Fintype.card W)
    (many : 9968/10000 * Fintype.card W * 2^d ≤ edgeCount J T U d k) :
    finrank 𝔽 W < 3*k + 3 := by
  have h := sum_le_sum (s := univ) (fun a _ =>
    sum_le_sum (s := univ) fun b _ => cost J cf dim (minima U d) a b)
  simp only [← mul_sum,← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul] at h
  let N : ℝ := Fintype.card W
  let E := ∑ a, ∑ b, fail T k a b
  let X := ∑ a, ∑ b, excess T d a b
  have np : 0 < N := by unfold N; positivity
  have lower := many_triangles J T U narrow many
  have cmp : 2 * N * (9904/10000 * N) ≤ N * (N*2) - E + 4 * X := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (2^d)^2)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 2*N)).trans h
  have small : 1024 * X ≤ N * N := by
    unfold X N
    linarith only [total_excess cf dim bound,
      mul_le_mul_of_nonneg_left tiny (Nat.cast_nonneg (α := ℝ) (Fintype.card W))]
  have few : 41 * E < N * N := by linarith only [cmp,small,mul_pos np np]
  apply kernel_density_cutoff T cf.symm cf.flip cf.diag k pos
  · intro x nx
    have := bound x nx
    have := (T x).finrank_range_add_finrank_ker
    omega
  unfold E fail N at few
  exact_mod_cast few

private theorem powers (dim : d + k = finrank 𝔽 W) (i : ℕ) (hi : k+i ≤ d) :
    (2:ℝ)^i * (2^k)^2 ≤ Fintype.card W := by
  rw [binary_card,Nat.cast_pow,Nat.cast_ofNat,sq,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem cubes (dim : d + k = finrank 𝔽 W) (i : ℕ) (hi : 2*k+i ≤ d) :
    (2:ℝ)^i * (2^k)^3 ≤ Fintype.card W := by
  rw [binary_card,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem oriented (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x)
    (dim : d + k = finrank 𝔽 W) (pos : 0 < k) (wide : 2*k ≤ d)
    (left : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a)))
    (right : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U a)))
    (near : pairedLoss J f g ≤ 4/2^30)
    (ne : (minima T d).Nonempty) (order : (minima U d).card ≤ (minima T d).card) : False := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨na,ra⟩ := (mem_minima T d a).mp ha
  have big := wide_rank cf cg J js a na d ra (by omega) right near
  have ev := cf.even_rank J a
  rw [ra] at ev
  obtain ⟨m,hm⟩ := ev
  have nn := Nat.cast_nonneg (α := ℝ) (Fintype.card W)
  by_cases narrow : 3*k ≤ d
  · have h := powers dim 18 (by omega)
    have l := cubes dim 10 (by omega)
    have cap := (capacity J cf cg js dim (by omega) left right near ⟨a,ha⟩ order
      (1/250000) (1/16000) (by norm_num) (by norm_num)
      (by linarith only [h,nn]) (by linarith only [l])).1
    have endgame := cutoff J cf dim pos left narrow (by linarith only [h,nn])
      (U := U) ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) nn) (by positivity)).trans cap)
    omega
  have h := powers dim 13 (by omega)
  have l := cubes dim 0 (by omega)
  have cap := (capacity J cf cg js dim (by omega) left right near ⟨a,ha⟩ order
    (1/8000) (1/80) (by norm_num) (by norm_num)
    (by linarith only [h,nn]) (by linarith only [l,nn])).1
  have zero : edgeCount J T U d k = 0 := by simp [edgeCount,edge,narrow]
  rw [zero] at cap
  exact (not_lt_of_ge cap) (mul_pos (mul_pos (by norm_num) (by positivity)) (by positivity))

end Width
end CubicBentDuals
