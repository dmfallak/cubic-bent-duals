import CubicBentDuals.Isolation.ImageChart

/-!
# A signed check in paired coordinates

Regroup a single signed check as the mean of translated, quadratically
corrected overlaps on the polar image. This gives the mean squared-loss
bound with the same third tensor on both sides and all labels retained.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {q : W → 𝔽} {L Y : Submodule 𝔽 W}

noncomputable def rowCheck (J : W ≃ₗ[𝔽] Dual 𝔽 W) (f g : W → 𝔽) (a : W) :=
  ∑ v, coefficient J (diff f a) v * coefficient J (diff g v) a

namespace ImageChart
variable (D : ImageChart J q L Y) (g : W → 𝔽)

noncomputable def chart : Chart L.subtype Y.subtype where
  π := (LinearMap.fst 𝔽 _ _).comp (Y.prodEquivOfIsCompl L D.compl).symm.toLinearMap
  p := (LinearMap.snd 𝔽 _ _).comp (Y.prodEquivOfIsCompl L D.compl).symm.toLinearMap
  split w := ((Y.prodEquivOfIsCompl L D.compl).apply_symm_apply w).symm
  inj := L.subtype_injective

theorem proj (y : Y) : D.chart.π (Y.subtype y) = y := by
  simp [chart]

noncomputable def corrected (w : W) := g w + D.Q (D.chart.p w)

theorem at_label (y : Y) (v : L) :
    child (D.corrected g) L.subtype Y.subtype y v = g ((y:W)+v) + D.Q v := by
  have e : D.chart.p ((y:W)+v) = v := congrArg Prod.snd
    ((Y.prodEquivOfIsCompl L D.compl).symm_apply_apply (y,v))
  change g _ + D.Q (D.chart.p ((y:W)+v)) = _
  rw [e]
  rfl

theorem cubic {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} (hg : Cubic g U) :
    Cubic (D.corrected g) U := by
  let p := D.chart.p
  have e (u x : W) : diff (D.corrected g) u x = diff g u x + D.Q (p u) + D.K (p x) (p u) := by
    change (g (x+u) + D.Q (p (x+u))) + (g x + D.Q (p x)) = _
    rw [map_add,D.quad,diff]
    linear_combination ZModModule.add_self (D.Q (p x))
  intro u v w
  rw [e,e,e,e,hg,map_add,map_add,LinearMap.add_apply,map_zero, map_zero,LinearMap.zero_apply]
  linear_combination -ZModModule.add_self (D.Q (p u))

noncomputable def num (y : Y) :=
  pairedSum D.K (child (D.corrected g) L.subtype Y.subtype y)
    (child (D.corrected g) L.subtype Y.subtype (y+D.b))

theorem expand (y : Y) : D.num g y = ∑ t : L, ∑ v : L,
    chi (D.Q v + diff g ((D.b:W)+v) ((y:W)+t)) := by
  simp only [num,pairedSum,signedWalsh,raw_eq,mul_sum,at_label,← chi_add]
  refine sum_congr rfl (fun t _ => ?_)
  rw [← Equiv.sum_comp (Equiv.addLeft t)]
  refine sum_congr rfl (fun v _ => ?_)
  have e : D.Q v = D.Q t + D.Q (t+v) + D.K t (t+v) := by
    rw [← D.quad,← add_assoc,ZModModule.add_self,zero_add]
  rw [Equiv.coe_addLeft,diff,e,Submodule.coe_add,Submodule.coe_add,add_add_add_comm (y:W) (D.b:W)]
  congr 1
  ac_rfl

theorem sum_raw (a : W) (orth : ∀ t : L, J a t = 0) :
    ∑ v : L, chi (D.Q v) * raw J (diff g ((D.b:W)+v)) a =
      ∑ y : Y, chi (J a y) * D.num g y := by
  have eq (v : L) : raw J (diff g ((D.b:W)+v)) a =
      ∑ y : Y, ∑ t : L, chi (diff g ((D.b:W)+v) ((y:W)+t) + J a y) := by
    rw [raw_eq,← Equiv.sum_comp (Y.prodEquivOfIsCompl L D.compl).toEquiv,Fintype.sum_prod_type]
    refine sum_congr rfl (fun y _ => sum_congr rfl (fun t _ => ?_))
    change chi (diff g ((D.b:W)+v) ((y:W)+t) + J a ((y:W)+t)) = _
    rw [map_add (J a),orth,add_zero]
  simp only [eq,expand,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro v _
  rw [← chi_add,← chi_add]
  congr 1
  ac_rfl

noncomputable def term (a : W) (y : Y) : ℝ :=
  coefficient J q D.b * (chi (J a y):ℝ) * D.num g y / Fintype.card L

theorem term_sq (a : W) (y : Y) :
    (D.term g a y)^2 = (D.num g y:ℝ)^2 / (Fintype.card L:ℝ)^3 := by
  have e : (chi (J a y):ℝ)^2 = 1 := by exact_mod_cast chi_sq (J a y)
  rw [term,div_pow,mul_pow,mul_pow,e,mul_one]
  have h := D.mag
  field_simp
  linear_combination (D.num g y:ℝ)^2 * h

theorem check_sum (a : W) (orth : ∀ t : L, J a t = 0) :
    (Fintype.card Y:ℝ) * (∑ v, coefficient J q v * coefficient J (diff g v) a) =
      ∑ y : Y, D.term g a y := by
  have n : (Fintype.card W:ℝ) = (Fintype.card Y:ℝ) * Fintype.card L := by
    exact_mod_cast (Fintype.card_congr (Y.prodEquivOfIsCompl L D.compl).toEquiv).symm.trans
      (Fintype.card_prod _ _)
  have e : ∑ v, coefficient J q v * coefficient J (diff g v) a =
      ∑ v : L, ((chi (D.Q v):ℝ) * coefficient J q D.b) *
        ((raw J (diff g ((D.b:W)+v)) a:ℝ) / Fintype.card W) := by
    rw [← Equiv.sum_comp (Y.prodEquivOfIsCompl L D.compl).toEquiv,Fintype.sum_prod_type]
    rw [sum_eq_single D.b]
    · refine sum_congr rfl (fun v _ => ?_)
      change coefficient J q ((D.b:W)+v) * _ = _
      rw [D.row,ite_eq_left rfl]
      rfl
    · intro y _ hy
      apply sum_eq_zero
      intro t _
      change coefficient J q ((y:W)+t) * _ = _
      rw [D.row,ite_eq_right hy,zero_mul]
    · simp
  have r : ∑ v : L, (chi (D.Q v):ℝ) * raw J (diff g ((D.b:W)+v)) a =
      ∑ y : Y, (chi (J a y):ℝ) * D.num g y := by exact_mod_cast D.sum_raw g a orth
  rw [e]
  simp only [term,mul_comm _ (coefficient J q D.b),← mul_div_assoc,
    mul_assoc,← sum_div]
  rw [← mul_sum,r]
  simp only [n]
  field_simp
  simp only [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem loss (a : W) (orth : ∀ t : L, J a t = 0) :
    (∑ y, pairedLoss D.K (child (D.corrected g) L.subtype Y.subtype y)
      (child (D.corrected g) L.subtype Y.subtype (y+D.b))) ≤
      2 * (1 - ∑ v, coefficient J q v * coefficient J (diff g v) a) * Fintype.card Y := by
  have step (y : Y) : pairedLoss D.K (child (D.corrected g) L.subtype Y.subtype y)
      (child (D.corrected g) L.subtype Y.subtype (y+D.b)) ≤ 2 * (1-D.term g a y) := by
    change 1 - (D.num g y:ℝ)^2 / (Fintype.card L:ℝ)^3 ≤ _
    rw [← D.term_sq g a y]
    nlinarith [sq_nonneg (1 - D.term g a y)]
  refine (sum_le_sum (fun y _ => step y)).trans ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← D.check_sum g a orth]
  exact le_of_eq (by ring)

end ImageChart

/-- The mean loss bound for the actual contraction image. -/
theorem slice_check {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}
    {f g : W → 𝔽} (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x) (a : W)
    (L : Submodule 𝔽 W) (he : L = polarImage J (T a)) :
    ∃ (Y : Submodule 𝔽 W) (D : ImageChart J (diff f a) L Y),
      Cubic (D.corrected g) U ∧
      (∑ y, pairedLoss D.K (child (D.corrected g) L.subtype Y.subtype y)
        (child (D.corrected g) L.subtype Y.subtype (y+D.b))) ≤
        2 * (1 - rowCheck J f g a) * Fintype.card Y := by
  obtain ⟨Y,compl⟩ := L.exists_isCompl
  obtain ⟨D⟩ := image_chart J (T a) (cf.symm a) (diff f a) (cf a) L Y he compl.symm
  refine ⟨Y,D,D.cubic g cg,D.loss g a ?_⟩
  intro t
  obtain ⟨w,hw⟩ := (show (t:W) ∈ polarImage J (T a) from he.le t.property)
  change J.symm (T a w) = (t:W) at hw
  rw [js,← hw,J.apply_symm_apply,cf.symm,cf.diag]
  rfl

end CubicBentDuals
