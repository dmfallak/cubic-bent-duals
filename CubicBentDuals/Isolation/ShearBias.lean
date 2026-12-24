import CubicBentDuals.Isolation.ShearDegree

/-!
# The zero-dimensional sign cannot be close to constant without being constant
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

namespace Deg
variable {d : ℕ} {f : V → 𝔽}

omit [Module 𝔽 V] in
theorem weight [Fintype V] (h : Deg d f) (hit : ∃ x, f x ≠ 0) :
    Fintype.card V ≤ 2^d * (∑ x, if f x ≠ 0 then 1 else 0 : ℕ) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := hit
    simp [show ∀ y, f y ≠ 0 from fun y => (h y x).symm ▸ hx]
  | succ d ih =>
    by_cases all : ∀ x, f x ≠ 0
    · simp only [ite_eq_left (all _),sum_const,card_univ,smul_eq_mul,mul_one]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    push Not at all
    obtain ⟨y,hy⟩ := all
    obtain ⟨x,hx⟩ := hit
    let a := y-x
    have nonzero : ∃ z, diff f a z ≠ 0 := by
      refine ⟨x,?_⟩
      rw [diff,show x+a=y by unfold a; abel,hy,zero_add]
      exact hx
    let w (z : V) := if f z ≠ 0 then 1 else 0
    have upper (z : V) : (if diff f a z ≠ 0 then 1 else 0) ≤ w z + w (z+a) := by
      unfold w diff
      split_ifs <;> first | omega | simp_all
    have count := sum_le_sum (s := univ) (fun z _ => upper z)
    have perm : ∑ z, w (z+a) = ∑ z, w z := Equiv.sum_comp (Equiv.addRight a) w
    rw [sum_add_distrib,perm,← two_mul] at count
    rw [pow_succ,mul_assoc]
    exact (ih (h a) nonzero).trans (Nat.mul_le_mul_left _ count)

omit [Module 𝔽 V] in
theorem gap [Fintype V] (h : Deg 6 f)
    (near : 31/32 * (Fintype.card V:ℝ) < ∑ x, (chi (f x):ℝ)) : ∀ x, f x = 0 := by
  by_contra! bad
  have low : (Fintype.card V:ℝ) ≤ 2^6 * ∑ x, if f x ≠ 0 then (1:ℝ) else 0 := by
    exact_mod_cast h.weight bad
  have eq (x : V) : (chi (f x):ℝ) = 1 - 2 * (if f x ≠ 0 then (1:ℝ) else 0) := by
    unfold chi
    by_cases hx : f x = 0 <;> norm_num [hx]
  simp_rw [eq] at near
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at near
  linarith only [near,low]

theorem shear (D : Shear W Z) : Quadratic D.perm := by
  intro φ x y a b
  have e (w : W) : diff (diff (fun s => φ (D.perm s)) x) y w =
      D.B (φ.comp D.z) y x := by
    rw [← D.quad _ w]
    simp only [diff,Shear.perm,Equiv.coe_fn_mk,map_add,LinearMap.comp_apply,face]
    linear_combination 2 * ZModModule.add_self (φ w) + ZModModule.add_self (φ x) +
      ZModModule.add_self (φ y) + 2 * ZModModule.add_self (φ D.b)
  rw [e,e]

omit [Module 𝔽 V] in
theorem linear_after {P : V → W} (hp : Quadratic P) {E : Type*}
    [AddCommGroup E] [Module 𝔽 E] (j : W →ₗ[𝔽] E) : Quadratic (fun x => j (P x)) :=
  fun φ => hp (φ.comp j)

end Deg

/-- A single check after removal of all paired variables is an average
of signs on the residual label space. Both signs are retained. -/
theorem zero_residual [Fintype V] [FiniteDimensional 𝔽 W]
    {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} (h : Cubic F U)
    (j : V →ₗ[𝔽] W) (D : Shear V Z) (φ : Dual 𝔽 V) (c : 𝔽) (b : ℝ)
    (formula : (Fintype.card V:ℝ) * b =
      ∑ l, (chi (c + φ l + F (j l) + F (j (D.perm l))):ℝ))
    (near : 31/32 < b) :
    b = 1 ∧ ∀ l, c + φ l + F (j l) + F (j (D.perm l)) = 0 := by
  let q (l : V) := c + φ l + F (j l) + F (j (D.perm l))
  have left : Deg.Quadratic j := fun ψ => (Deg.affine (ψ.comp j)).step
  have right := Deg.linear_after (Deg.shear D) j
  have a : Deg 6 (fun l => c + φ l) :=
    (Deg.const 6 c).add (Deg.affine φ).step.step.step.step.step
  have deg : Deg 6 q := (a.add ((Deg.cubic h).compose left)).add ((Deg.cubic h).compose right)
  have p : 0 < (Fintype.card V:ℝ) := by positivity
  have eq := deg.gap (by
    unfold q
    rw [← formula,mul_comm]
    exact mul_lt_mul_of_pos_left near p)
  change _ = ∑ l, (chi (q l):ℝ) at formula
  simp only [eq,chi,ite_true,Int.cast_one,sum_const,card_univ,nsmul_eq_mul] at formula
  exact ⟨mul_left_cancel₀ p.ne' formula,eq⟩

end CubicBentDuals
