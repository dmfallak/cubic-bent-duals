import CubicBentDuals.Isolation.WidthInduction

/-!
# The rank cutoff and the strict high-minimum gap
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

universe u
open Propagation
variable {W : Type u} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {f g : W → 𝔽}
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {d : ℕ}


/-- A quadratic permutation with quadratic inverse in positive dimension has
a nonzero component of polar rank at most two on at least one side. -/
theorem permutation_cutoff {V : Type u} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    (pos : 0 < finrank 𝔽 W) (π : W ≃ V) (P : Quad (⇑π)) (Q : Quad (⇑π.symm)) :
    (∃ c : Dual 𝔽 V, c ≠ 0 ∧ finrank 𝔽 (LinearMap.range (P.component c)) ≤ 2) ∨
    (∃ c : Dual 𝔽 W, c ≠ 0 ∧ finrank 𝔽 (LinearMap.range (Q.component c)) ≤ 2) := by
  by_contra! bad
  have low : P.Lower 3 := bad.1
  have back : Q.Lower 3 := bad.2
  have lift {A B : Type u} [AddCommGroup A] [Module 𝔽 A] [Fintype A]
      [AddCommGroup B] [Module 𝔽 B] {f : A → B} (R : Quad f) (l : R.Lower 3) : R.Lower 4 := by
    let L : A ≃ₗ[𝔽] Dual 𝔽 A := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
    intro c nc
    let q (x : A) := c (f x)
    have sym (x y : A) : R.component c x y = R.component c y x := congrArg c (R.sym x y)
    have eq (x y : A) : q (x+y) = q x + q y + q 0 + R.component c x y := by
      have e := congrArg c (R.diff x y)
      rw [map_add,map_add,map_add,R.sym] at e
      unfold q
      rw [Quad.apply_component]
      linear_combination e - ZModModule.add_self (c (f x))
    obtain ⟨v,hv⟩ := exists_entry L q
    obtain ⟨k,hk,_⟩ := coefficient_power L q _ sym eq v hv
    have := l c nc
    omega
  exact (all_widths (finrank 𝔽 W + 1)).different pos (by omega) π
    ⟨P,lift P low⟩ ⟨Q,lift Q back⟩

theorem rank_cutoff (h : ExactRows J f g T U d) {a : W} (ha : a ∈ minima T d) :
    d = 0 ∨ d = 2 := by
  have le : d ≤ 2 := by
    by_contra! high
    exact (all_widths (finrank 𝔽 W)).minimum (by omega) h ha high
  obtain ⟨k,hk⟩ := h.cf.even_rank J a
  have := ((mem_minima _ _ _).mp ha).2
  omega

theorem three_bit_block (h : ExactRows J f g T U d) {a : W} (ha : a ∈ minima T d)
    (pos : 0 < d) :
    d = 2 ∧ finrank 𝔽 (hull J f U a) = 3 ∧ Nonempty (PermutationBlock J f g (hull J f U a)) := by
  have := rank_cutoff h ha
  obtain ⟨s,_,p,q,r,t⟩ := h.span_parameters ha pos
  exact ⟨by omega,by omega,h.permutation_block ha pos⟩

/-- The rank cutoff for an arbitrary symmetric perfect binary pairing. -/
theorem high_minimum_gap (pos : 0 < finrank 𝔽 W) (cf : Cubic f T) (cg : Cubic g U)
    (js : ∀ x y, J x y = J y x)
    (lo : ∀ u ≠ 0, 4 ≤ finrank 𝔽 (LinearMap.range (T u)))
    (hi : ∀ u ≠ 0, 4 ≤ finrank 𝔽 (LinearMap.range (U u))) :
    1/2^30 < pairedLoss J f g :=
  lt_of_not_ge ((all_widths (finrank 𝔽 W)).near pos (by omega) cf cg js lo hi)

end Cutoff
end CubicBentDuals
