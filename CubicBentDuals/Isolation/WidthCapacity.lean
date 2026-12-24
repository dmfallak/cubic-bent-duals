import CubicBentDuals.Isolation.WidthFibers
import CubicBentDuals.Isolation.WidthBudget

/-!
# From the translated common point to mutual image incidence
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

theorem plenty (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (c : W) (L : Submodule 𝔽 W)
    (size : finrank 𝔽 L = d)
    (dense : 999 * 2^d < 1000 * (univ.filter fun t : L => c ∈ polarImage J (U t)).card) :
    (999/1000 - (∑ t ∈ (minima U d)ᶜ, uniform (pts L) t)) * 2^d ≤
      ∑ t ∈ pts L, good J U d c t := by
  let B := minima U d
  let X (t : W) : ℝ := if c ∈ polarImage J (U t) then 1 else 0
  have many : 999 * (2:ℝ)^d < 1000 * ∑ t ∈ pts L, X t := by
    rw [sum_subtype (pts L) (fun t => mem_pts t L)]
    unfold X
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast dense
  have sub (t : W) : X t ≤ good J U d c t + (if t ∈ Bᶜ then 1 else 0) := by
    unfold X good B
    by_cases h : t ∈ minima U d <;> simp [h]; split <;> norm_num
  have lost : (∑ t ∈ Bᶜ, uniform (pts L) t) * 2^d =
      ∑ t ∈ pts L, if t ∈ Bᶜ then (1:ℝ) else 0 := by
    unfold uniform
    rw [sum_ite_mem,sum_ite_mem,inter_comm,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,size_pts,size,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  have b := sum_le_sum (s := pts L) (fun t _ => sub t)
  rw [sum_add_distrib,← lost] at b
  unfold B at b
  linarith only [many,b]

theorem local_capacity (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (dim : d + k = finrank 𝔽 W) (wide : finrank 𝔽 W < 2*d)
    (right : ∀ v ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U v)))
    (near : pairedLoss J f g ≤ 4/2^30) (a : W) (ha : a ∈ minima T d) :
    ∃ c, (c ∈ LinearMap.ker (T a) ∧ c ≠ 0) ∧
      (997/1000 - 3 * (∑ t ∈ (minima U d)ᶜ, uniform (images J T a) t) -
        2 * (load univ (images J U) c - 1)) * 2^d ≤
        ∑ t ∈ images J T a, edge J U d k a t := by
  obtain ⟨na,ra⟩ := (mem_minima T d a).mp ha
  obtain ⟨_,r,c,hc,nc,dense⟩ := wide_image cf cg J js a na d ra wide right near
  refine ⟨c,⟨hc,nc⟩,?_⟩
  let L := polarImage J (T a)
  have lower := plenty J U c L ((image_dim _ _).trans ra) dense
  have e := sum_le_sum (s := images J T a) fun t ht =>
    row_capacity J cf cg js dim a c t (r t ((mem_pts _ _).mp ht))
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at e
  have upper := outside J cg c L
  have N : (Fintype.card W:ℝ) = 2^d * 2^k := by
    rw [binary_card,← dim,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  rw [N] at upper
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  unfold images at *
  unfold L at *
  linarith only [e,upper,mul_le_mul_of_nonneg_left lower (by positivity : (0:ℝ) ≤ 2^k)]

noncomputable def edgeCount (J : W ≃ₗ[𝔽] Dual 𝔽 W)
    (T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (d k : ℕ) :=
  ∑ a ∈ minima T d, ∑ t ∈ images J T a, edge J U d k a t

theorem capacity (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (dim : d + k = finrank 𝔽 W) (wide : finrank 𝔽 W < 2*d)
    (left : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a)))
    (right : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U a)))
    (near : pairedLoss J f g ≤ 4/2^30)
    (ne : (minima T d).Nonempty) (order : (minima U d).card ≤ (minima T d).card)
    (r s : ℝ) (pr : 0 ≤ r) (ps : 0 ≤ s)
    (small : ((2:ℝ)^k)^2 ≤ (r-32/2^30) * Fintype.card W)
    (tiny : r * ((2:ℝ)^k)^3 ≤ s^2 * Fintype.card W) :
    (997/1000 - 7*r - 2*s) * Fintype.card W * 2^d ≤ edgeCount J T U d k ∧
    (1 - r) * Fintype.card W ≤ ((minima U d).card:ℝ) := by
  let N : ℝ := Fintype.card W
  let A := minima T d
  let B := minima U d
  have np : 0 ≤ N := by unfold N; positivity
  have den : (1-r) * N ≤ (B.card:ℝ) := by
    have h := density J js cf cg dim left right near ne order
    unfold B N
    unfold N at np
    linarith only [small,h,np]
  refine ⟨?_,den⟩
  have comp : (Bᶜ.card:ℝ) ≤ r * N := by
    rw [card_compl,Nat.cast_sub (card_le_univ _)]
    change N - _ ≤ _
    linarith only [den]
  have den' := den.trans (show (B.card:ℝ) ≤ A.card by exact_mod_cast order)
  have lo : ((2:ℝ)^k)^2 ≤ r * N := by
    change _ ≤ _ * N at small
    linarith only [np,small]
  have b := nonminimum_budget J cf dim left B r pr (by
    rw [mul_pow, sq r,sq N]
    exact (mul_le_mul comp lo (sq_nonneg _) (by positivity)).trans_eq (by unfold N; ring))
  choose! c pick h using local_capacity J cf cg js dim wide right near
  have m := solution_budget J cf cg dim left right c pick s ps (by
    refine (mul_le_mul_of_nonneg_right comp (by positivity : (0:ℝ) ≤ (2^k)^3)).trans ?_
    unfold N
    linarith only [mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) (Fintype.card W))])
  refine le_trans ?_ (sum_le_sum h)
  rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold B A N at *
  linarith only [den',comp,b,m]

end Width
end CubicBentDuals
