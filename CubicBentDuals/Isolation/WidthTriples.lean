import CubicBentDuals.Isolation.WidthCapacity

/-!
# Lower bound by counting triples inside each opposite image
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

def valid (J : W ≃ₗ[𝔽] Dual 𝔽 W) (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W)
    (d : ℕ) (t a : W) : Prop := a ∈ minima T d ∧ t ∈ images J T a

noncomputable def triangle (J : W ≃ₗ[𝔽] Dual 𝔽 W)
    (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (d : ℕ) (t a b : W) : ℝ :=
  if valid J T d t a ∧ valid J T d t b ∧ valid J T d t (a+b) then 1 else 0

noncomputable def links (J : W ≃ₗ[𝔽] Dual 𝔽 W)
    (T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (d : ℕ) (t : W) : ℝ :=
  ∑ a ∈ images J U t, if valid J T d t a then 1 else 0

theorem sum_links (T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (narrow : 3*k ≤ d) :
    ∑ t ∈ minima U d, links J T U d t = edgeCount J T U d k := by
  unfold links edgeCount
  simp only [← sum_filter]
  unfold edge
  simp only [← sum_filter]
  have x (t : W) : ((images J U t).filter (valid J T d t)) =
      (minima T d).filter fun a => t ∈ images J T a ∧ a ∈ polarImage J (U t) := by
    ext a
    simp only [valid,images,mem_filter,mem_pts]
    tauto
  have y (a : W) : ((images J T a).filter fun t =>
      t ∈ minima U d ∧ 3*k ≤ d ∧ a ∈ polarImage J (U t)) =
      (minima U d).filter fun t => t ∈ images J T a ∧ a ∈ polarImage J (U t) := by
    ext t
    simp only [mem_filter,narrow]
    tauto
  simp_rw [x,y,sum_filter]
  exact sum_comm

theorem triangle_lower (T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (d : ℕ)
    (t : W) (ht : t ∈ minima U d) :
    3 * 2^d * links J T U d t - 2 * ((2:ℝ)^d)^2 ≤
      ∑ a, ∑ b, triangle J T d t a b := by
  let H := polarImage J (U t)
  let X (a : H) : ℝ := if valid J T d t a then 1 else 0
  have size : (Fintype.card H:ℝ) = 2^d := by
    unfold H
    rw [binary_card,image_dim,((mem_minima U d t).mp ht).2,Nat.cast_pow,Nat.cast_ofNat]
  have total : links J T U d t = ∑ a, X a := by
    unfold links images
    rw [sum_subtype (pts H) (fun x => mem_pts x H)]
  have shift (a : H) : (∑ b, X (a+b)) = ∑ b, X b := Equiv.sum_comp (Equiv.addLeft a) X
  have low (a b : H) : X a + X b + X (a+b) - 2 ≤ triangle J T d t a b := by
    simp only [X,triangle,Submodule.coe_add]
    split_ifs <;> first | norm_num1; done | tauto
  have h := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) fun b _ => low a b)
  simp only [sum_sub_distrib,sum_add_distrib,shift,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,size] at h
  have sub : ∑ a : H, ∑ b : H, triangle J T d t a b ≤
      ∑ a, ∑ b, triangle J T d t a b := by
    have lo (a b : W) : 0 ≤ triangle J T d t a b := by unfold triangle; split <;> norm_num
    have le (a : W) : (∑ b : H, triangle J T d t a b) ≤ ∑ b, triangle J T d t a b := by
      rw [← sum_subtype (pts H) (fun x => mem_pts x H) (triangle J T d t a)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => lo _ _)
    refine (sum_le_sum (fun (a : H) _ => le a)).trans ?_
    rw [← sum_subtype (pts H) (fun x => mem_pts x H) (fun a => ∑ b, triangle J T d t a b)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => lo _ _)
  rw [total]
  linarith only [h,sub]

theorem many_triangles (T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W)
    (narrow : 3*k ≤ d)
    (many : 9968/10000 * Fintype.card W * 2^d ≤ edgeCount J T U d k) :
    9904/10000 * Fintype.card W * ((2:ℝ)^d)^2 ≤
      ∑ a, ∑ b, ∑ t ∈ minima U d, triangle J T d t a b := by
  have h := sum_le_sum (triangle_lower J T U d)
  rw [sum_sub_distrib,← mul_sum,sum_links J T U narrow,sum_const,nsmul_eq_mul,sum_comm] at h
  simp_rw [show ∀ a, (∑ t ∈ minima U d, ∑ b, triangle J T d t a b) =
    ∑ b, ∑ t ∈ minima U d, triangle J T d t a b from fun _ => sum_comm] at h
  have le : ((minima U d).card:ℝ) ≤ Fintype.card W := by exact_mod_cast card_le_univ _
  linarith only [h,mul_le_mul_of_nonneg_right many (by positivity : (0:ℝ) ≤ 2^d),
    mul_le_mul_of_nonneg_right le (sq_nonneg ((2:ℝ)^d))]

end Width
end CubicBentDuals
