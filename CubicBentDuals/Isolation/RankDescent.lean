import CubicBentDuals.Isolation.AmbientRank

/-!
# Preserving the rank-four floor in a smaller inverse pair
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

namespace Slice
variable (S : Slice G V) (Q : Quad G)
 (J : V ≃ₗ[𝔽] Dual 𝔽 V)
open Propagation

variable [Fintype V] [FiniteDimensional 𝔽 Y] {d : ℕ}

theorem lower_four (low : (S.quad Q 0).Lower 1) (high : 2 < d) (back : Q.Lower d)
    (t : Y) : (S.quad Q t).Lower 4 := by
  let J : V ≃ₗ[𝔽] Dual 𝔽 V := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  intro c nc
  obtain ⟨a,rfl⟩ := J.surjective c
  obtain ⟨v,hv⟩ := S.hit J 0 a
  obtain ⟨k,e,_⟩ := coefficient_power J _ _ (S.ts Q J a) (S.quadratic Q J 0 a) v hv
  have bound := S.positive Q J low (a := a) (by simpa using nc)
  have ne : finrank 𝔽 (S.E Q J a) ≠ 2 := fun h => S.no_two Q J low high back h
  change 4 ≤ finrank 𝔽 (LinearMap.range (S.T Q J a))
  rw [S.dim] at bound ne
  omega

end Slice

variable [Fintype X] [Fintype Y]

/-- Rank four is inherited in a proper smaller width. Only the parent needs
the hypothesis that its width is less than twice its component floor. -/
theorem rank_descent (P : Quad F) (Q : Quad G) (inv : Function.LeftInverse G F)
    (ret : Function.RightInverse G F) {d : ℕ} (low : P.Lower d) (high : 2 < d)
    (back : Q.Lower d) (pos : 0 < finrank 𝔽 X) (bound : finrank 𝔽 X < 2*d) :
    ∃ h : X, d ≤ finrank 𝔽 (LinearMap.range (P.pol h)) ∧
      finrank 𝔽 (LinearMap.range (P.pol h)) < finrank 𝔽 X ∧
      ∀ t, ((derivative P inv ret h).quad Q t).Lower 4 := by
  obtain ⟨h,j,lt,k⟩ := descent P Q inv ret low high back pos bound
  exact ⟨h,j,lt,(derivative P inv ret h).lower_four Q (k 0) high back⟩

end Cutoff
end CubicBentDuals
