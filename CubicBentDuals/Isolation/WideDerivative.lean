import CubicBentDuals.Isolation.SliceAffine

/-!
# Selecting a derivative by counting its annihilators
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}

variable [Fintype X] [Fintype Y]

theorem Quad.wide (P : Quad F) (dim : finrank 𝔽 X = finrank 𝔽 Y)
    (pos : 0 < finrank 𝔽 X) {d : ℕ} (low : P.Lower d) :
    ∃ h : X, h ≠ 0 ∧ d ≤ finrank 𝔽 (LinearMap.range (P.pol h)) := by
  have : Finite (Dual 𝔽 Y) := Module.finite_of_finite 𝔽
  let _ := Fintype.ofFinite (Dual 𝔽 Y)
  let J : X ≃ₗ[𝔽] Dual 𝔽 Y := LinearEquiv.ofFinrankEq _ _
    (dim.trans Subspace.dual_finrank_eq.symm)
  let f (x : X) (c : Dual 𝔽 Y) : ℕ := if x ∈ LinearMap.ker (P.component c) then 1 else 0
  have row (x : X) : ∑ c, f x c =
      2 ^ finrank 𝔽 (LinearMap.range (P.pol x)).dualAnnihilator := by
    have e (c : Dual 𝔽 Y) : x ∈ LinearMap.ker (P.component c) ↔
        c ∈ (LinearMap.range (P.pol x)).dualAnnihilator := by
      rw [LinearMap.mem_ker,mem_dualAnnihilator]
      constructor
      · rintro h _ ⟨y,rfl⟩
        exact LinearMap.congr_fun h y
      intro h
      ext y
      exact h _ ⟨y,rfl⟩
    simp only [f,e,← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact Width.size_pts _
  have col (c : Dual 𝔽 Y) : ∑ x, f x c =
      2 ^ finrank 𝔽 (LinearMap.ker (P.component c)) := by
    simp only [f,← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact Width.size_pts _
  by_contra! small
  have strict (x : X) (nx : x ≠ 0) : ∑ u, f u (J x) < ∑ c, f x c := by
    rw [row,col]
    have := low (J x) (by simpa using nx)
    have := (P.component (J x)).finrank_range_add_finrank_ker
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (P.pol x))
    have := small x nx
    exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega)
  have eq : ∑ x, ∑ u, f u (J x) = ∑ x, ∑ c, f x c := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => Equiv.sum_comp J.toEquiv (f x)
  refine ne_of_lt ?_ eq
  apply sum_lt_sum
  · intro x _
    by_cases nx : x = 0
    · subst x
      simp [f,LinearMap.mem_ker,binary_card,dim,Subspace.dual_finrank_eq,Quad.component]
    exact (strict x nx).le
  have : Nontrivial X := Module.finrank_pos_iff.mp pos
  obtain ⟨x,h⟩ := exists_ne (0 : X)
  exact ⟨x,mem_univ x,strict x h⟩

theorem descent (P : Quad F) (Q : Quad G) (inv : Function.LeftInverse G F)
    (ret : Function.RightInverse G F) {d : ℕ} (low : P.Lower d) (high : 2 < d)
    (back : Q.Lower d) (pos : 0 < finrank 𝔽 X) (bound : finrank 𝔽 X < 2*d) :
    ∃ h : X, d ≤ finrank 𝔽 (LinearMap.range (P.pol h)) ∧
      finrank 𝔽 (LinearMap.range (P.pol h)) < finrank 𝔽 X ∧
      ∀ t, ((derivative P inv ret h).quad Q t).Lower 1 := by
  have dim := Fintype.card_congr (show X ≃ Y from ⟨F,G,inv,ret⟩)
  rw [binary_card,binary_card] at dim
  have same := Nat.pow_right_injective (by decide : 2 ≤ 2) dim
  obtain ⟨h,nh,j⟩ := P.wide same pos low
  have l := (P.pol h).finrank_range_add_finrank_ker
  have k : 0 < finrank 𝔽 (LinearMap.ker (P.pol h)) :=
    Module.finrank_pos_iff.mpr ⟨⟨h,P.diag h⟩,0,fun e => nh (congrArg Subtype.val e)⟩
  refine ⟨h,j,by omega,?_⟩
  intro t c nc
  let S := derivative P inv ret h
  have wide : finrank 𝔽 Y < finrank 𝔽 (LinearMap.range S.i) + d := by
    rw [LinearMap.finrank_range_of_inj S.inj]
    omega
  have e := S.no_affine Q P inv low high back wide t c nc
  by_contra! bad
  have zero := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad))
  exact e (LinearMap.range_eq_bot.mp zero)

end Cutoff
end CubicBentDuals
