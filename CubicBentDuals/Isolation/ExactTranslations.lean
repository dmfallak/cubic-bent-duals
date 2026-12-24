import CubicBentDuals.Isolation.SlopeProjection

/-!
# Exact checks give translation symmetry on the whole span
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

def stabilizer {X : Type*} (r : W → X) : Submodule 𝔽 W where
  carrier := {z | ∀ x, r (x+z) = r x}
  add_mem' := by
    intro z t hz ht x
    rw [← add_assoc,ht (x+z),hz x]
  zero_mem' := by intro x; rw [add_zero]
  smul_mem' := by
    intro c z hz x
    rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) c with rfl | rfl
    · rw [zero_smul,add_zero]
    · rw [one_smul,hz x]

theorem exact_translation (js : ∀ x y, J x y = J y x) {a : W} (check : rowCheck J f g a = 1) :
    a ∈ stabilizer (signedWalsh J f g) := by
  let R := signedWalsh J f g
  have cross : (∑ x, R x * R (x+a)) = (Fintype.card W:ℤ)^2 := by
    unfold R
    rw [autocorrelation J f g js]
    simp only [rowCheck,coefficient,div_mul_div_comm,← sum_div] at check
    rw [div_eq_iff (by positivity),one_mul,← sq] at check
    unfold raw
    exact_mod_cast check
  have norm : ∑ x, R x ^ 2 = (Fintype.card W:ℤ)^2 := signed_norm J f g
  have shift : ∑ x, R (x+a)^2 = (Fintype.card W:ℤ)^2 :=
    (Equiv.sum_comp (Equiv.addRight a) (fun x => R x ^ 2)).trans norm
  have zero : ∑ x, (R (x+a) - R x)^2 = 0 := by
    simp only [sub_sq,mul_assoc (2:ℤ),mul_comm (R (_+a)) (R _),sum_add_distrib,sum_sub_distrib,
      ← mul_sum,norm,shift,cross]
    ring
  intro x
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    zero x (mem_univ _)))

theorem translate_entry {z : W} (hz : z ∈ stabilizer (signedWalsh J f g)) (x : W) :
    coefficient J g (x+z) = phase (diff f z x) * coefficient J g x := by
  have h : chi (f (x+z)) * raw J g (x+z) = chi (f x) * raw J g x := hz x
  have e : raw J g (x+z) = chi (diff f z x) * raw J g x := by
    rw [diff,chi_add,mul_assoc,← h,← mul_assoc,← sq,chi_sq,one_mul]
  change (raw J g (x+z):ℝ) / _ = _ * ((raw J g x:ℝ) / _)
  rw [e,Int.cast_mul,mul_div_assoc]
  rfl

namespace ExactRows
variable {J} {d : ℕ} {a : W} (h : ExactRows J f g T U d)
include h

theorem span_translation (ha : a ∈ minima T d) :
    hull J f U a ≤ stabilizer (signedWalsh J f g) := by
  apply Submodule.span_le.mpr
  intro z hz
  have u := exact_translation J h.js (h.rows a ha)
  have v := exact_translation J h.js (h.rows _ (h.next_minimum ha hz))
  simpa [← add_assoc,ZModModule.add_self] using (stabilizer (signedWalsh J f g)).add_mem u v

end ExactRows

end Propagation
end CubicBentDuals
