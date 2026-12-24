import CubicBentDuals.Isolation.WidthTriples
import CubicBentDuals.Isolation.KernelDensity

/-!
# The cost of violating kernel addition in the triple count
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Width
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}
  {d k : ℕ}

variable (J : W ≃ₗ[𝔽] Dual 𝔽 W)

theorem triangle_cap (cf : Cubic f T) (B : Finset W) (a b : W) :
    let H := LinearMap.ker (T a) ⊔ LinearMap.ker (T b) ⊔ LinearMap.ker (T (a+b))
    (∑ t ∈ B, triangle J T d t a b) ≤ (2:ℝ)^finrank 𝔽 H.dualAnnihilator := by
  intro H
  let _ : Fintype (Dual 𝔽 W) := Fintype.ofEquiv W J.toEquiv
  let D := H.dualAnnihilator
  let R := B.filter fun t => valid J T d t a ∧ valid J T d t b ∧ valid J T d t (a+b)
  have hit (t x : W) (hx : valid J T d t x) :
      J t ∈ (LinearMap.ker (T x)).dualAnnihilator :=
    (annihilator J cf x t).mp ((mem_pts _ _).mp hx.2)
  have le : R.card ≤ (pts D).card := by
    apply card_le_card_of_injOn J _ J.injective.injOn
    intro t ht
    obtain ⟨ha,hb,hc⟩ := (mem_filter.mp ht).2
    apply (mem_pts _ _).mpr
    unfold D H
    rw [dualAnnihilator_sup_eq,dualAnnihilator_sup_eq]
    exact ⟨⟨hit t a ha,hit t b hb⟩,hit t _ hc⟩
  rw [size_pts] at le
  unfold triangle
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast le

noncomputable def excess (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (d : ℕ) (a b : W) : ℝ :=
  if a ∈ minima T d ∧ b ∈ minima T d then
    2^finrank 𝔽 ↥(LinearMap.ker (T a) ⊓ LinearMap.ker (T b)) - 1 else 0

theorem total_excess (cf : Cubic f T) (dim : d + k = finrank 𝔽 W)
    (bound : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a))) :
    ∑ a, ∑ b, excess T d a b ≤ Fintype.card W * ((2:ℝ)^k)^2 := by
  have e (a : W) : ∑ b, excess T d a b ≤ ((2:ℝ)^k)^2 := by
    by_cases ha : a ∈ minima T d
    · simp only [excess,ha,true_and,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      rw [show (univ.filter fun b => b ∈ minima T d) = minima T d by ext; simp]
      linarith only [reciprocal cf dim bound a ha]
    simp [excess,ha]
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun a _ => e a)

noncomputable def fail (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (k : ℕ) (a b : W) : ℝ :=
  if regularPair T k a b then 0 else 1

theorem cost (cf : Cubic f T) (dim : d + k = finrank 𝔽 W) (B : Finset W) (a b : W) :
    2 * Fintype.card W * (∑ t ∈ B, triangle J T d t a b) ≤
      (2 - fail T k a b + 4 * excess T d a b) * ((2:ℝ)^d)^2 := by
  have p : fail T k a b ≤ 1 := by unfold fail; split <;> norm_num
  by_cases all : a ∈ minima T d ∧ b ∈ minima T d ∧ a+b ∈ minima T d
  · obtain ⟨ha,hb,hc⟩ := all
    have rank (x : W) (hx : x ∈ minima T d) : finrank 𝔽 (LinearMap.ker (T x)) = k := by
      have := (T x).finrank_range_add_finrank_ker
      have := ((mem_minima T d x).mp hx).2
      omega
    let X := LinearMap.ker (T a)
    let Y := LinearMap.ker (T b)
    let Z := LinearMap.ker (T (a+b))
    let H := X ⊔ Y ⊔ Z
    let j := finrank 𝔽 ↥(X ⊓ Y)
    let l := finrank 𝔽 H.dualAnnihilator
    have xx : finrank 𝔽 X = k := rank a ha
    have yy : finrank 𝔽 Y = k := rank b hb
    have s : finrank 𝔽 ↥(X ⊔ Y) + j = k+k := by
      rw [← show finrank 𝔽 X + finrank 𝔽 Y = k + k by rw [xx,yy]]
      exact finrank_sup_add_finrank_inf_eq _ _
    have dual : finrank 𝔽 H + l = finrank 𝔽 W :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq H
    have inc : X ⊔ Y ≤ H := le_sup_left
    have le := finrank_mono inc
    have e : excess T d a b = (2:ℝ)^j - 1 := ite_eq_left ⟨ha,hb⟩
    rw [e,binary_card,Nat.cast_pow,Nat.cast_ofNat]
    have cap : (∑ t ∈ B, triangle J T d t a b) ≤ (2:ℝ)^l := triangle_cap J cf B a b
    refine (mul_le_mul_of_nonneg_left cap (by positivity)).trans ?_
    have normal : (2:ℝ)^finrank 𝔽 W * 2^l ≤ 2^j * ((2:ℝ)^d)^2 := by
      rw [sq,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    by_cases j0 : j = 0
    · have dis : Disjoint X Y := disjoint_iff.mpr (Submodule.finrank_eq_zero.mp j0)
      rw [j0,pow_zero,one_mul] at normal
      rw [j0,pow_zero]
      by_cases ok : Z ≤ X ⊔ Y
      · have reg : regularPair T k a b := ⟨xx,yy,rank _ hc,dis,ok⟩
        rw [fail,ite_eq_left reg]
        linarith only [normal]
      have lt : finrank 𝔽 ↥(X ⊔ Y) < finrank 𝔽 H :=
        finrank_lt_finrank_of_lt (lt_of_le_not_ge inc (fun h => ok (le_sup_right.trans h)))
      have half : 2 * (2:ℝ)^finrank 𝔽 W * 2^l ≤ ((2:ℝ)^d)^2 := by
        rw [← pow_succ',sq,← pow_add,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [half,mul_le_mul_of_nonneg_right p (sq_nonneg ((2:ℝ)^d))]
    have big : (2:ℝ) ≤ 2^j := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ j)
    have q : 2 * (2:ℝ)^j ≤ 2 - fail T k a b + 4 * (2^j - 1) := by linarith only [big,p]
    linarith only [normal,mul_le_mul_of_nonneg_right q (sq_nonneg ((2:ℝ)^d))]
  have zero (t : W) : triangle J T d t a b = 0 := ite_eq_right
    (fun h => all ⟨h.1.1,h.2.1.1,h.2.2.1⟩)
  have lo : 0 ≤ excess T d a b := by
    unfold excess
    split
    · exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact le_rfl
  simp_rw [zero,sum_const_zero,mul_zero]
  exact mul_nonneg (by linarith only [p,lo]) (sq_nonneg _)

end Width
end CubicBentDuals
