import CubicBentDuals.Isolation.ListTensor
import CubicBentDuals.Isolation.ListRestriction

/-!
# A realization of a family of explicit cubic pairs
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Bridge

variable {n k p a m : ℕ}
  {W I : Type} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]

/-- Both functions use their own affine label coordinates. Only the list
on the right is indexed through F. The common tensor and affine conditions
apply even at labels outside the live set. -/
structure FamilyForms (A : Family n k) (W I : Type)
    [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I] where
  J : W ≃ₗ[𝔽] Dual 𝔽 W
  js : ∀ x y, J x y = J y x
  l : Word n ≃ₗ[𝔽] W
  r : Word n ≃ₗ[𝔽] W
  pair : ∀ x y, J (chart l x) (chart r y) = bit (dotB x y)
  σ : Basis k ≃ I
  add : ∀ i j, σ (xorVec i j) = σ i + σ j
  F : I → I
  f : I → W → 𝔽
  g : I → W → 𝔽
  T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W
  U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W
  cf : ∀ i, Cubic (f i) T
  cg : ∀ i, Cubic (g i) U
  af : RankZero.AffineQuadratics f
  ag : RankZero.AffineQuadratics g
  left : ∀ i x, bit (phaseBit (A.left i) x) = f (σ i) (chart l x)
  right : ∀ i y, bit (phaseBit (A.right i) y) = g (F (σ i)) (chart r y)

open Isotropy
variable {A : Family n k} [Fintype W] [Fintype I]

def FamilyForms.valid (M : FamilyForms A W I) : Prop :=
  Triangular M.F ∨ (LinearMap.ker M.T = ⊥ ∧ LinearMap.ker M.U = ⊥)

inductive Admissible : ∀ {n k}, Family n k → Prop where
  | mk {n k : ℕ} {A : Family n k} {W I : Type}
      [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]
      [Fintype W] [Fintype I] (M : FamilyForms A W I) (h : M.valid) : Admissible A

theorem start (P Q : Phase n) :
    Admissible (Family.mk (k := 0) (fun _ => P) (fun _ => Q)) := by
  let e := LinearEquiv.refl 𝔽 (Word n)
  obtain ⟨f,T,cf,hf⟩ := list_tensor P e
  obtain ⟨g,U,cg,hg⟩ := list_tensor Q e
  exact .mk (W := Word n) (I := Word 0)
    ⟨standard n,standard_symm,e,e,standard_dot,toZMod,toZMod_xorVec,
      id,fun _ => f,fun _ => g,T,U,fun _ => cf,fun _ => cg,
      fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ => hf,fun _ => hg⟩
    (.inl .identity)

namespace FamilyForms
variable (M : FamilyForms A W I)

include M in
omit [Fintype W] [Fintype I] in
theorem dim : finrank 𝔽 W = n := by
  rw [← M.l.finrank_eq]
  simp [Word]

private theorem chi_bit (b : Bool) : chi (bit b) = sign b := by
  cases b <;> decide

omit [Fintype I] in
theorem numerator (i : Basis k) :
    pairedSum M.J (M.f (M.σ i)) (M.g (M.F (M.σ i))) =
      bilinearSum (phaseBit (A.left i)) (phaseBit (A.right i)) := by
  unfold pairedSum bilinearSum
  rw [← Equiv.sum_comp (chart M.l),sum_comm (f := fun y x =>
    sign (phaseBit (A.left i) x) * sign (dotB x y) * sign (phaseBit (A.right i) y))]
  apply sum_congr rfl
  intro x _
  rw [signedWalsh,raw_eq,← Equiv.sum_comp (chart M.r),mul_sum]
  apply sum_congr rfl
  intro y _
  rw [chi_add,M.pair,← M.left,← M.right,chi_bit,chi_bit,chi_bit]
  ring

omit [Fintype I] in
theorem loss (i : Basis k) :
    pairedLoss M.J (M.f (M.σ i)) (M.g (M.F (M.σ i))) = 1 - (A.corr i)^2 := by
  rw [pairedLoss,M.numerator,Family.corr,walshCorrelation,div_pow,binary_card,M.dim,
    ← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt (by positivity)]
  norm_num

def live (i : I) := cutoff ≤ |A.corr (M.σ.symm i)|

omit [Fintype I] in
theorem small (i : I) (h : M.live i) : pairedLoss M.J (M.f i) (M.g (M.F i)) < 1/16 := by
  obtain ⟨i,rfl⟩ := M.σ.surjective i
  rw [M.loss]
  rw [live,M.σ.symm_apply_apply] at h
  have b := pow_le_pow_left₀ (by norm_num [cutoff] : 0 ≤ cutoff) h 2
  rw [sq_abs] at b
  unfold cutoff at b
  linarith

end FamilyForms

end Bridge
end CubicBentDuals
