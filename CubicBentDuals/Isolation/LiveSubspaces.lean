import CubicBentDuals.Isolation.SubspaceCoordinates

/-!
# Exact minimum rows and shared paired coordinates at the live cutoff
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

open Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {f g : W → 𝔽}
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {d : ℕ}

/-- No mismatched entries are possible when their integer count is
strictly below one. This gives the minimum-rank case. -/
theorem exact_by_count (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (hi : ∀ x ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U x)))
    (small : 4 * pairedLoss J f g * 2^d < 1) (a : W) (ha : a ∈ minima T d) :
    rowCheck J f g a = 1 := by
  obtain ⟨na,dim⟩ := (mem_minima _ _ _).mp ha
  have cap := (alignment_count cf cg J js a na d dim hi).trans_lt small
  have zero : (missed J f g U a d).card < 1 := by exact_mod_cast cap
  rw [rowCheck,← coefficient_norm J (diff f a)]
  apply sum_congr rfl
  intro v _
  by_cases h : coefficient J (diff f a) v = 0
  · simp [h]
  have eq : coefficient J (diff g v) a = coefficient J (diff f a) v := by
    by_contra n
    exact (not_le_of_gt zero) (card_pos.mpr ⟨v,mem_filter.mpr
      ⟨mem_univ _,h,fun good => n good.2.2⟩⟩)
  rw [eq,sq]

theorem live_exact (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (lo : ∀ x ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T x)))
    (hi : ∀ x ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U x)))
    (small : 4 * pairedLoss J f g * 2^d < 1) : ExactRows J f g T U d :=
  ⟨cf,cg,js,lo,hi,exact_by_count cf cg js hi small,
    exact_by_count cg cf js lo (by rwa [pairedLoss_swap J js])⟩

/-- Fix the subspaces and both residual maps using one near-unit witness.
All other live labels need only have squared loss below 1/16. -/
theorem live_subspaces (pos : 0 < finrank 𝔽 W) (cf : Cubic f T) (cg : Cubic g U)
    (js : ∀ x y, J x y = J y x)
    (left : ∀ u ≠ 0, T u ≠ 0) (right : ∀ u ≠ 0, U u ≠ 0)
    (near : pairedLoss J f g ≤ 1/2^30) :
    ∃ (H D Z X C : Submodule 𝔽 W) (q : RankZero.Axes J H D Z X C),
      finrank 𝔽 H = 3 ∧ finrank 𝔽 D = 3 ∧ H ≤ perp J D ∧
      ∀ (f' g' : W → 𝔽), Cubic f' T → Cubic g' U → pairedLoss J f' g' < 1/16 →
        ExactRows J f' g' T U 2 ∧
        ∃ π : Z ≃ X, RankZero.Laws J f' g' H D π ∧
          (∀ (x : H) (z : Z) (w : C), f' ((z:W)+(w:W)+x) = J x (π z) + child f' C.subtype Z.subtype z w) ∧
          (∀ (y : D) (t : X) (v : C), g' ((t:W)+q.k v+y) = J y (π.symm t) + child g' q.k X.subtype t v) := by
  obtain ⟨h,a,ha⟩ := rank_two_witness pos cf cg js left right near
  let H := directions J T U a
  let D := imagesOf J T H
  obtain ⟨Z,cz⟩ := (perp J D).exists_isCompl
  obtain ⟨X,cx⟩ := (perp J H).exists_isCompl
  obtain ⟨m,n,sub,_⟩ := in_coordinates h ha H D rfl rfl cx.symm cz.symm
  obtain ⟨P,Q,C,⟨q⟩⟩ := RankZero.paired_axes js sub
  refine ⟨H,D,P,Q,C,q,m,n,sub,?_⟩
  intro f' g' l r small
  have e := live_exact l r js h.lo h.hi (by linarith)
  obtain ⟨_,_,_,π,u,v⟩ := in_coordinates e ha H D rfl rfl q.cx q.cz
  have laws : RankZero.Laws J f' g' H D π := ⟨u,v⟩
  exact ⟨e,π,laws,q.phases laws⟩

end Cutoff
end CubicBentDuals
