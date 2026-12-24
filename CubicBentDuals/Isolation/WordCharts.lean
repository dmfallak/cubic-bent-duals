import CubicBentDuals.Isolation.RankZeroBudget
import CubicBentDuals.Isolation.LiveChildren

/-!
# Dual binary word charts for the paired subspaces
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Bridge

variable {n k p a m : ℕ}
  {W I : Type} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]

abbrev Word (n : ℕ) := Fin n → 𝔽

def bit (b : Bool) : 𝔽 := if b then 1 else 0

theorem bit_inj : Function.Injective bit := by
  intro b c
  cases b <;> cases c <;> decide

theorem bit_xor (b c : Bool) : bit (xor b c) = bit b + bit c := by
  revert b c
  decide

def chart (e : Word n ≃ₗ[𝔽] W) := toZMod.trans e.toEquiv

theorem chart_add (e : Word n ≃ₗ[𝔽] W) (x y) :
    chart e (xorVec x y) = chart e x + chart e y := by
  simp only [chart,Equiv.trans_apply,toZMod_xorVec,LinearEquiv.coe_toEquiv,map_add]

theorem chart_zero (e : Word n ≃ₗ[𝔽] W) : chart e (zeroVec n) = 0 := by
  simp [chart,toZMod_zero]

noncomputable def standard (n : ℕ) : Word n ≃ₗ[𝔽] Dual 𝔽 (Word n) :=
  (Pi.basisFun 𝔽 (Fin n)).toDualEquiv

theorem standard_dot (x y : Basis n) :
    standard n (toZMod x) (toZMod y) = bit (dotB x y) := by
  let b := Pi.basisFun 𝔽 (Fin n)
  rw [bit,dotB_eq_zmod_sum]
  change b.toDual (toZMod x) (toZMod y) = _
  conv_lhs => rw [← b.sum_repr (toZMod x)]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,b.toDual_apply_right]
  simp [b,smul_eq_mul]

theorem standard_symm (x y : Word n) : standard n x y = standard n y x := by
  obtain ⟨x,rfl⟩ := toZMod.surjective x
  obtain ⟨y,rfl⟩ := toZMod.surjective y
  rw [standard_dot,standard_dot,dot_symm]

theorem dual_charts [Fintype W] (P : I ≃ₗ[𝔽] Dual 𝔽 W) (d : finrank 𝔽 W = p) :
    ∃ (e : Word p ≃ₗ[𝔽] W) (r : Word p ≃ₗ[𝔽] I),
      ∀ x y, P (chart r y) (chart e x) = bit (dotB x y) := by
  let e : Word p ≃ₗ[𝔽] W := LinearEquiv.ofFinrankEq _ _ (by simp [d,Word])
  let r := (standard p).trans (e.dualMap.symm.trans P.symm)
  refine ⟨e,r,fun x y => ?_⟩
  change P (P.symm (e.dualMap.symm (standard p (toZMod y)))) (e (toZMod x)) = _
  rw [P.apply_symm_apply,← LinearEquiv.dualMap_apply,e.dualMap.apply_symm_apply,
    standard_dot,dot_symm]

open Propagation

theorem subspace_charts [Fintype W] {J : W ≃ₗ[𝔽] Dual 𝔽 W}
    (js : ∀ x y, J x y = J y x) {H X : Submodule 𝔽 W}
    (cx : IsCompl X (perp J H)) (d : finrank 𝔽 H = p) :
    ∃ (e : Word p ≃ₗ[𝔽] H) (r : Word p ≃ₗ[𝔽] X),
      ∀ x y, J (chart e x) (chart r y) = bit (dotB x y) := by
  let P := (H.subtype.dualMap.comp J.toLinearMap).comp X.subtype
  have inj : Function.Injective P := by
    intro t u h
    apply unique_label J js cx
    intro z hz
    rw [js z,js z]
    exact LinearMap.congr_fun h (⟨z,hz⟩ : H)
  have dim : finrank 𝔽 X = finrank 𝔽 (Dual 𝔽 H) := by
    rw [Subspace.dual_finrank_eq]
    exact Nat.add_right_cancel ((finrank_add_eq_of_isCompl cx).trans (dim_perp J H).symm)
  obtain ⟨e,r,h⟩ := dual_charts (LinearEquiv.ofInjectiveOfFinrankEq P inj dim) d
  exact ⟨e,r,fun x y => (js _ _).trans (h x y)⟩

end Bridge
end CubicBentDuals
