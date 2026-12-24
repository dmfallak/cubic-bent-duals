import CubicBentDuals.Isolation.CubicExtension

/-!
# Exact matching of affine derivatives on dense label sets
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x)

theorem pairedLoss_nonneg (f g : V → 𝔽) : 0 ≤ pairedLoss J f g := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℤ)) (signedWalsh J f g)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,signed_norm] at cs
  rw [pairedLoss,sub_nonneg,div_le_iff₀ (by positivity),one_mul,pow_succ' (Fintype.card V:ℝ) 2]
  unfold pairedSum
  exact_mod_cast cs

include js

theorem affine_entry (q : V → 𝔽) (a : 𝔽) (v : V) (eq : ∀ x, q x = a + J v x) (w : V) :
    coefficient J q w = if w = v then (chi a:ℝ) else 0 := by
  have aux (x : V) : chi (q x + J w x) = chi a * chi (J x (v+w)) := by
    rw [eq,add_assoc,chi_add a,map_add,js x v,js x w]
  change (raw J q w : ℝ) / _ = _
  rw [raw_eq]
  simp_rw [aux,← mul_sum,orthogonal_sum]
  by_cases h : w = v
  · subst w
    simp [ZModModule.add_self]
  · have hn : v+w ≠ 0 := fun e => h (add_left_cancel (e.trans (ZModModule.add_self v).symm))
    simp [h,hn]

theorem affine_match {f g : V → 𝔽} {T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V}
    (cg : Cubic g T) (near : pairedLoss J f g < 1/4)
    (x v : V) (c : 𝔽) (aff : ∀ t, diff f x t = c + J v t) :
    ∀ t, diff g v t = c + J x t := by
  have b := paired_check J f g js x
  simp only [affine_entry J js _ c v aff,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,↓reduceIte] at b
  let e := coefficient J (diff g v) x
  have hi : 1/2 < (chi c:ℝ) * e := by unfold e; linarith
  have large : 1/2 < |e| := by
    have le := le_abs_self ((chi c:ℝ) * e)
    rw [abs_mul, show |(chi c:ℝ)| = 1 by unfold chi; split <;> norm_num, one_mul] at le
    exact hi.trans_le le
  obtain ⟨k,r,pow⟩ := coefficient_power J _ _ (cg.symm v) (cg v) x
    (abs_pos.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) large))
  have zero : k = 0 := by
    by_contra! nz
    apply large.not_ge
    unfold e
    rw [pow]
    exact one_div_le_one_div_of_le (by norm_num) (by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k by omega))
  have z : T v = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by
    rw [r,zero,mul_zero]))
  have form (t : V) : diff g v t = diff g v 0 + J x t := by
    have nz : labelSum LinearMap.id (diff g v) (J x) 0 ≠ 0 := by
      intro hn
      norm_num [e,coefficient,hn] at large
    have h := radical_value (T v) LinearMap.id _ (cg v) (J x) 0 nz t
      (by ext a; rw [LinearMap.BilinForm.comp_apply,z]; rfl) (cg.symm v)
    simp only [LinearMap.id_apply,zero_add] at h
    rw [← h, add_left_comm,ZModModule.add_self,add_zero]
  unfold e at hi
  rw [affine_entry J js _ _ x form x,ite_eq_left rfl,← Int.cast_mul,← chi_add] at hi
  have eq : c + diff g v 0 = 0 := by
    by_contra hn
    norm_num [chi,hn] at hi
  rw [show c = diff g v 0 from add_right_cancel (eq.trans (ZModModule.add_self _).symm)]
  exact form


variable {Y W : Type*} [AddCommGroup W] [Module 𝔽 W]
  [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]

omit js [AddCommGroup Y] [Module 𝔽 Y] in
theorem near_labels (f g : Y → V → 𝔽)
    (budget : ∑ y, pairedLoss J (f y) (g y) < (Fintype.card Y:ℝ) / 32) :
    7 * Fintype.card Y <
      8 * (univ.filter fun y => pairedLoss J (f y) (g y) < 1/4).card := by
  let G := univ.filter fun y => pairedLoss J (f y) (g y) < 1/4
  have h : (∑ y, ((1:ℝ) - (if y ∈ G then 1 else 0))) ≤
      ∑ y, 4 * pairedLoss J (f y) (g y) := by
    apply sum_le_sum
    intro y _
    split
    · linarith [pairedLoss_nonneg J (f y) (g y)]
    · rename_i hn
      simp only [G, mem_filter, mem_univ, true_and, not_lt] at hn
      linarith
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_mem,
    univ_inter,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h
  have : 7 * (Fintype.card Y:ℝ) < 8 * G.card := by linarith
  exact_mod_cast this

/-- Interpolate the reverse derivative directly. Its direction is
affine in y, so each evaluated phase is still cubic in the label. -/
theorem translated_match {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}
    (h : Cubic F U) (i : V →ₗ[𝔽] W) (j : Y →ₗ[𝔽] W) (b : Y)
    (budget : ∑ y, pairedLoss J (child F i j y) (child F i j (y+b)) < (Fintype.card Y:ℝ) / 32)
    (x v : V) (N : Y →ₗ[𝔽] V)
    (slope : ∀ a t, diff F (i x) (j a + i t) = diff F (i x) (j a) + J (v + N a) t) :
    ∀ a t, diff F (i (v + N a)) (j (a+b) + i t) = diff F (i x) (j a) + J x t := by
  intro a t
  let G := univ.filter fun y => pairedLoss J (child F i j y) (child F i j (y+b)) < 1/4
  have dense : 7 * Fintype.card Y < 8 * G.card := near_labels J _ _ budget
  let q := fun y => diff F (i (v + N y)) (j (y+b) + i t) + (diff F (i x) (j y) + J x t)
  have deg : ThirdConstant q := by
    have norm : q = fun y => (F (j b+i t+i v+(j+i.comp N) y) + F (j b+i t+j y)) +
        ((F (i x+j y) + F (0+j y)) + J x t) := by
      funext y
      simp only [q,diff,map_add,LinearMap.add_apply,LinearMap.comp_apply,zero_add]
      congr 3 <;> abel_nf
    rw [norm]
    exact ((h.composed _ _).add (h.composed _ _)).add
      (((h.composed _ _).add (h.composed _ _)).add (.const _))
  have good (y : Y) (hy : y ∈ G) : q y = 0 := by
    have hq := affine_match J js (h.child i j (y+b)) (f := child F i j y)
      (mem_filter.mp hy).2 x (v+N y) (diff F (i x) (j y))
      (fun u => by rw [child_diff]; exact slope y u) t
    rw [child_diff] at hq
    unfold q
    rw [hq,ZModModule.add_self]
  exact add_right_cancel ((ThirdConstant.extend q deg G dense good a).trans (ZModModule.add_self _).symm)

end CubicBentDuals
