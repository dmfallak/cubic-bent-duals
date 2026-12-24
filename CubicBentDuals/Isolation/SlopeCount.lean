import CubicBentDuals.Isolation.RepeatedProjection

/-!
# A dyadic collision bound forcing a permutation modulo periods
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

open Width
variable {X : Type*} [Fintype X]

noncomputable def collisions (l : W → X) (r : W) := univ.filter (fun x => l (x+r) = l x)

omit [Module 𝔽 W] in
theorem collision_lower (l : W → X) :
    Fintype.card W ^ 2 ≤ Fintype.card X * ∑ r, (collisions l r).card := by
  let I (z : X) (x : W) : ℕ := if l x = z then 1 else 0
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℕ)) (fun z => ∑ x, I z x)
  have total : (∑ z, ∑ x, I z x) = Fintype.card W := by
    rw [sum_comm]
    simp [I]
  have prod (x y : W) : (∑ z, I z x * I z y) = if l y = l x then 1 else 0 := by
    simp [I,eq_comm]
  have shift (x : W) :
      (∑ y : W, if l y = l x then 1 else 0) = ∑ r, if l (x+r) = l x then 1 else 0 :=
    (Equiv.sum_comp (Equiv.addLeft x) (fun y => if l y = l x then (1:ℕ) else 0)).symm
  have second : (∑ z, (∑ x, I z x)^2) = ∑ r, (collisions l r).card := by
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := univ (α := X)) (t := univ (α := W)),prod,shift]
    rw [sum_comm]
    simp [collisions]
  simpa only [one_mul,one_pow,total,second,sum_const,card_univ,smul_eq_mul,mul_one] using cs

theorem many_periods (l : W → X) (K : Submodule 𝔽 W) (d m : ℕ)
    (width : d + finrank 𝔽 K = finrank 𝔽 W) (labels : Fintype.card X = 2^m)
    (outside : ∀ r, r ∉ K → (collisions l r).card = 0)
    (inside : ∀ r ∈ K, r ∉ stabilizer l →
      2 * 2^m * (collisions l r).card ≤ 2^d * Fintype.card W) :
    finrank 𝔽 W ≤ m + finrank 𝔽 (stabilizer l) := by
  let P := pts (stabilizer l)
  let D := pts K
  let N := Fintype.card W
  have n : 0 < N := Fintype.card_pos
  let cost (r : W) : ℕ := 2 * 2^m * (collisions l r).card
  let cap (r : W) : ℕ := (if r ∈ P then 2 * 2^m * N else 0) + (if r ∈ D then 2^d * N else 0)
  have bound (r : W) (_hr : r ∈ P) : cost r ≤ 2 * 2^m * N :=
    Nat.mul_le_mul_left _ (card_filter_le .. |>.trans_eq card_univ)
  have le (r : W) : cost r ≤ cap r := by
    unfold cap
    by_cases hr : r ∈ P
    · rw [ite_eq_left hr]
      exact (bound r hr).trans (Nat.le_add_right _ _)
    rw [ite_eq_right hr,zero_add]
    by_cases kr : r ∈ K
    · rw [ite_eq_left ((mem_pts _ _).mpr kr)]
      exact inside r kr (fun e => hr ((mem_pts _ _).mpr e))
    simp [cost,outside r kr]
  have lt : cost 0 < cap 0 := by
    have p : (0:W) ∈ P := (mem_pts _ _).mpr (zero_mem _)
    have k : (0:W) ∈ D := (mem_pts _ _).mpr (zero_mem _)
    unfold cap
    rw [ite_eq_left p,ite_eq_left k]
    exact (bound 0 p).trans_lt (Nat.lt_add_of_pos_right (by positivity))
  have a := sum_lt_sum (s := univ) (fun r _ => le r) ⟨0,mem_univ _,lt⟩
  have b : N^2 ≤ 2^m * ∑ r, (collisions l r).card := labels ▸ collision_lower l
  have cnt : D.card * 2^d = N := by
    rw [show D = pts K from rfl,size_pts,mul_comm,← pow_add,width,← binary_card]
  simp only [cost,cap,← mul_sum,sum_add_distrib,sum_ite_mem,univ_inter,sum_const,smul_eq_mul] at a
  rw [← mul_assoc (2^d) D.card,mul_comm (2^d) D.card,cnt] at a
  have more : N < 2 * 2^m * P.card := by
    have e : N * N < 2 * 2^m * P.card * N := by nlinarith only [a,b]
    exact Nat.lt_of_mul_lt_mul_right e
  rw [show P = pts (stabilizer l) from rfl,size_pts,show N = Fintype.card W from rfl,
    binary_card,mul_assoc,← pow_add,mul_comm,← pow_succ] at more
  by_contra! low
  exact more.not_ge (Nat.pow_le_pow_right (by decide) low)

end Propagation
end CubicBentDuals
