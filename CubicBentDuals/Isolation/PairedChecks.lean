import CubicBentDuals.Isolation.PairedGauss

/-!
# Signed checks for an arbitrary symmetric perfect pairing

The unnormalized Walsh row of g, multiplied by the signs of f, has
squared norm N². Its autocorrelation at u is the product sum of the two
derivative rows. Cauchy–Schwarz on the row plus its translate gives
the loss bound with no positivity assumption on the correlation.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  (J : V ≃ₗ[𝔽] Dual 𝔽 V) (f g : V → 𝔽)

def diff (f : V → 𝔽) (u x : V) := f (x+u) + f x

def raw (q : V → 𝔽) (v : V) := labelSum LinearMap.id q (J v) 0

def signedWalsh (x : V) := chi (f x) * raw J g x

def pairedSum := ∑ x, signedWalsh J f g x

noncomputable def pairedLoss : ℝ :=
  1 - (pairedSum J f g : ℝ)^2 / (Fintype.card V:ℝ)^3

theorem raw_eq (q : V → 𝔽) (v : V) :
    raw J q v = ∑ x, chi (q x + J v x) := by simp [raw,labelSum]

theorem zero_diff (u : V) (hu : u ≠ 0) : coefficient J (diff g 0) u = 0 := by
  have eq : J u ≠ 0 := (map_ne_zero_iff J J.injective).mpr hu
  obtain ⟨x,hx⟩ : ∃ x, J u x ≠ 0 := by
    by_contra! h
    exact eq (by ext; apply h)
  have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => chi (J u y))
  simp only [Equiv.coe_addLeft,map_add,chi_add,← mul_sum,
    show chi (J u x) = -1 by simp [chi,hx]] at e
  have z : ∑ y, chi (J u y) = 0 := by linarith
  change (raw J (diff g 0) u : ℝ) / _ = 0
  simp [raw_eq,diff,ZModModule.add_self,z]

theorem signed_norm : ∑ x, signedWalsh J f g x ^ 2 = (Fintype.card V:ℤ)^2 := by
  simp only [signedWalsh,mul_pow,chi_sq,one_mul]
  exact label_norm LinearMap.id g J 0

theorem autocorrelation (symm : ∀ x y, J x y = J y x) (u : V) :
    (∑ x, signedWalsh J f g x * signedWalsh J f g (x+u)) =
      ∑ v, raw J (diff f u) v * raw J (diff g v) u := by
  have term (x z v : V) :
      chi (f x) * chi (g (z+v) + J x (z+v)) *
        (chi (f (x+u)) * chi (g z + J (x+u) z)) =
      chi (diff f u x + J v x) * chi (diff g v z + J u z) := by
    simp only [diff,map_add,LinearMap.add_apply,chi_add,symm v x]
    linear_combination chi (f x) * chi (g (z+v)) * chi (J x v) * chi (f (x+u)) *
      chi (g z) * chi (J u z) * (chi_sq (J x z))
  simp only [signedWalsh,raw_eq]
  conv_rhs => simp only [sum_mul_sum]
  simp only [mul_sum,sum_mul]
  rw [sum_comm (f := fun v x => ∑ z, chi (diff f u x + J v x) * chi (diff g v z + J u z))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (f := fun v z => chi (diff f u x + J v x) * chi (diff g v z + J u z))]
  apply sum_congr rfl
  intro z _
  rw [← Equiv.sum_comp (Equiv.addLeft z)]
  exact sum_congr rfl fun v _ => term x z v


omit [Module 𝔽 V] in
theorem translate_bound (h : V → ℤ) (norm : ∑ x, h x ^ 2 = (Fintype.card V:ℤ)^2) (u : V) :
    2 * (∑ x, h x)^2 ≤ (Fintype.card V:ℤ) *
      ((Fintype.card V:ℤ)^2 + ∑ x, h x * h (x+u)) := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℤ))
    (fun x => h x + h (x+u))
  have t : ∑ x, h (x+u) = ∑ x, h x := Equiv.sum_comp (Equiv.addRight u) h
  have t' : ∑ x, h (x+u)^2 = (Fintype.card V:ℤ)^2 :=
    (Equiv.sum_comp (Equiv.addRight u) (fun x => h x ^ 2)).trans norm
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  rw [sum_add_distrib,t] at cs
  simp_rw [add_sq (h _) (h (_+u)),mul_assoc (2:ℤ),sum_add_distrib,norm,t',← mul_sum] at cs
  linarith only [cs]

theorem paired_check (symm : ∀ x y, J x y = J y x) (u : V) :
    1 - 2 * pairedLoss J f g ≤
      ∑ v, coefficient J (diff f u) v * coefficient J (diff g v) u := by
  have b := translate_bound (signedWalsh J f g) (signed_norm J f g) u
  rw [autocorrelation J f g symm] at b
  have h : 2 * (pairedSum J f g:ℝ)^2 ≤ (Fintype.card V:ℝ) *
      ((Fintype.card V:ℝ)^2 + ∑ v, (raw J (diff f u) v:ℝ) * raw J (diff g v) u) := by
    unfold pairedSum
    exact_mod_cast b
  simp only [coefficient,div_mul_div_comm,← sum_div,pairedLoss]
  unfold raw at h
  field_simp
  linarith only [h]

end CubicBentDuals
