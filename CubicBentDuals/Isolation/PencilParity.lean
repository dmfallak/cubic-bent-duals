import CubicBentDuals.Isolation.Incidence
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A parity obstruction for linear families of endomorphisms

At rank r the sum of principal r-minors detects whether the image
meets the kernel trivially. For a linear family in more than r binary
variables, every summand in the determinant expansion cancels in pairs.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

private theorem sum_minor {ι : Type*} [Fintype ι] [DecidableEq ι] (M : V →ₗ[𝔽] Matrix ι ι 𝔽)
    (lt : Fintype.card ι < finrank 𝔽 V) : ∑ x, (M x).det = 0 := by
  simp_rw [Matrix.det_apply]
  rw [sum_comm]
  apply Fintype.sum_eq_zero
  intro σ
  let f : V →ₗ[𝔽] (ι → 𝔽) := {
    toFun x i := M x (σ i) i
    map_add' a b := by ext i; simp
    map_smul' c a := by ext i; simp }
  obtain ⟨y,hy,ne⟩ : ∃ y, f y = 0 ∧ y ≠ 0 := by
    by_contra! h
    have inj : Function.Injective f := LinearMap.ker_eq_bot.mp
      (eq_bot_iff.mpr (fun x hx => h x (LinearMap.mem_ker.mp hx)))
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi] at this
    omega
  apply sum_involution (fun x _ => x+y)
  · intro x _
    have e (i : ι) : M (x+y) (σ i) i = M x (σ i) i := by
      change f (x+y) i = f x i
      exact congrFun ((map_add f x y).trans (by rw [hy,add_zero])) i
    simp only [e, ZModModule.add_self]
  · exact fun _ _ _ e => ne (add_left_cancel (e.trans (add_zero _).symm))
  · exact fun _ _ => mem_univ _
  · intro x _
    rw [add_assoc,ZModModule.add_self,add_zero]

private theorem matrix_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : V →ₗ[𝔽] Matrix ι ι 𝔽) (r : ℕ) (lt : r < finrank 𝔽 V) (le : r ≤ Fintype.card ι) :
    ∑ x, (M x).charpoly.coeff (Fintype.card ι-r) = 0 := by
  simp_rw [Matrix.charpoly_coeff_eq_sum_minors _ r le]
  rw [← mul_sum, sum_comm]
  refine mul_eq_zero_of_right _ (sum_eq_zero ?_)
  intro s hs
  let N : V →ₗ[𝔽] Matrix s s 𝔽 := {
    toFun x := (M x).submatrix Subtype.val Subtype.val
    map_add' a b := by ext i j; simp
    map_smul' c a := by ext i j; simp }
  change ∑ x, (N x).det = 0
  exact sum_minor N (by rw [Fintype.card_coe,(mem_powersetCard.mp hs).2]; exact lt)

private theorem parity (P : V →ₗ[𝔽] Module.End 𝔽 V) (r : ℕ) (lt : r < finrank 𝔽 V) :
    ∑ x, (P x).charpoly.coeff (finrank 𝔽 V-r) = 0 := by
  let b := Module.finBasis 𝔽 V
  have h := matrix_parity ((LinearMap.toMatrix b b).toLinearMap.comp P) r lt
    (by rw [Fintype.card_fin]; exact lt.le)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.charpoly_toMatrix,
    Fintype.card_fin] using h

/-- Factoring through the image peels off the zero roots. -/
private theorem first_coeff (f : Module.End 𝔽 V)
    (direct : Disjoint (LinearMap.range f) (LinearMap.ker f)) :
    f.charpoly.coeff (finrank 𝔽 V - finrank 𝔽 (LinearMap.range f)) = 1 := by
  let I := LinearMap.range f
  let g := f.rangeRestrict.comp I.subtype
  have inj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    exact Subtype.ext (Submodule.disjoint_def.mp direct (y:V) y.property
      (LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hy))))
  let b := Module.finBasis 𝔽 V
  let c := Module.finBasis 𝔽 I
  have h := Matrix.charpoly_mul_comm_of_le (LinearMap.toMatrix c b I.subtype)
    (LinearMap.toMatrix b c f.rangeRestrict) (by simp only [Fintype.card_fin]; exact I.finrank_le)
  rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp, LinearMap.charpoly_toMatrix,
    LinearMap.charpoly_toMatrix, LinearMap.subtype_comp_rangeRestrict, Fintype.card_fin,
    Fintype.card_fin] at h
  have hh : f.charpoly = Polynomial.X ^ (finrank 𝔽 V - finrank 𝔽 I) * g.charpoly := h
  rw [hh]
  have coeff := Polynomial.coeff_X_pow_mul g.charpoly (finrank 𝔽 V - finrank 𝔽 I) 0
  rw [zero_add] at coeff
  refine coeff.trans ?_
  have nz : g.charpoly.coeff 0 ≠ 0 := by
    intro hz
    have d := Matrix.det_eq_sign_charpoly_coeff (LinearMap.toMatrix c c g)
    rw [LinearMap.det_toMatrix, LinearMap.charpoly_toMatrix,hz,mul_zero] at d
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp d) (LinearMap.ker_eq_bot.mpr inj)
  exact (show ∀ x : 𝔽, x ≠ 0 → x = 1 by decide) _ nz

/-- A linear family on the full parameter space cannot have both
constant intermediate rank off zero and trivial image-kernel intersections. -/
theorem pencil_parity (P : V →ₗ[𝔽] Module.End 𝔽 V) (r : ℕ)
    (pos : 0 < r) (lt : r < finrank 𝔽 V)
    (rank : ∀ x ≠ 0, finrank 𝔽 (LinearMap.range (P x)) = r)
    (direct : ∀ x ≠ 0, Disjoint (LinearMap.range (P x)) (LinearMap.ker (P x))) : False := by
  have e (x : V) : (P x).charpoly.coeff (finrank 𝔽 V-r) =
      (if x = 0 then (1:𝔽) else 0) + 1 := by
    by_cases hx : x = 0
    · subst x
      rw [map_zero,LinearMap.charpoly_zero,Polynomial.coeff_X_pow,ite_eq_right (by omega),
        ite_eq_left rfl,ZModModule.add_self]
    rw [ite_eq_right hx,zero_add,← rank x hx]
    exact first_coeff _ (direct x hx)
  have h := parity P r lt
  simp_rw [e] at h
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,card_univ,binary_card,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,show (2:𝔽) = 0 by decide,
    zero_pow (by omega), zero_mul, add_zero] at h
  exact one_ne_zero h

end CubicBentDuals
