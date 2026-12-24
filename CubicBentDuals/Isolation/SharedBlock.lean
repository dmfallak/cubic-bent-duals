import CubicBentDuals.Isolation.CommonDirections

/-!
# Common coordinates at rank two for all live labels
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

def Splits (J : W ≃ₗ[𝔽] Dual 𝔽 W) (f g : W → 𝔽)
    (H D Z X : Submodule 𝔽 W) : Prop :=
  ∃ π : Z ≃ X,
    (∀ (z : Z) (p : perp J D) (b : H), diff f b ((z:W)+p) = J b (π z)) ∧
    (∀ (t : X) (p : perp J H) (b : D), diff g b ((t:W)+p) = J b (π.symm t))

theorem in_coordinates (h : ExactRows J f g T U 2) {a : W} (ha : a ∈ minima T 2)
    {Z X : Submodule 𝔽 W} (H D : Submodule 𝔽 W)
    (hH : H = directions J T U a) (hD : D = imagesOf J T H)
    (cx : IsCompl X (perp J H)) (cz : IsCompl Z (perp J D)) :
    finrank 𝔽 H = 3 ∧ finrank 𝔽 D = 3 ∧ H ≤ perp J D ∧ Splits J f g H D Z X := by
  have e : hull J f U a = H := (hull_fixed h ha).1.trans hH.symm
  obtain ⟨L⟩ := h.labels ha (X := X) (by rw [e]; exact cx)
  have r := period_fixed h ha L
  rw [← hH,← hD] at r
  have sub := h.nested ha L
  rw [r.1,e] at sub
  obtain ⟨π,k,_⟩ := L.permutation (h.period_bound ha (by decide) L)
    (Z := Z) (by rw [r.1]; exact cz)
  refine ⟨by rw [hH]; exact (hull_fixed h ha).2,r.2,sub,π,?_,?_⟩
  · intro z p b
    have m : (p:W) ∈ stabilizer L.l := r.1.ge p.property
    rw [L.rep _ _ (e.ge b.property),show L.l ((z:W)+p) = L.l z from m z,k]
  intro t p b
  have rep : represents J f (hull J f U a) (π.symm t) ((t:W)+p) := by
    intro w hw
    rw [L.rep _ _ hw,← k,π.apply_symm_apply,map_add,h.js w p,
      (mem_perp _ _ _).mp p.property w (e.le hw),add_zero]
  have eq : perp J (stabilizer L.l) = D := by rw [r.1,double_perp h.js]
  exact h.inverse_slope ha (by decide) L rep _ (eq.ge b.property)

/-- One fixed pair of complements works even when the lower degree
coefficients depend arbitrarily on the labels. -/
theorem shared_block (h : ExactRows J f g T U 2) {a : W} (ha : a ∈ minima T 2) :
    ∃ H D Z X : Submodule 𝔽 W, finrank 𝔽 H = 3 ∧ finrank 𝔽 D = 3 ∧ H ≤ perp J D ∧
      IsCompl Z (perp J D) ∧ IsCompl X (perp J H) ∧
      ∀ (f' g' : W → 𝔽), ExactRows J f' g' T U 2 → Splits J f' g' H D Z X := by
  let H := directions J T U a
  let D := imagesOf J T H
  obtain ⟨Z,cz⟩ := (perp J D).exists_isCompl
  obtain ⟨X,cx⟩ := (perp J H).exists_isCompl
  obtain ⟨m,n,sub,_⟩ := in_coordinates h ha H D rfl rfl cx.symm cz.symm
  exact ⟨H,D,Z,X,m,n,sub,cz.symm,cx.symm,fun _ _ h' =>
    (in_coordinates h' ha H D rfl rfl cx.symm cz.symm).2.2.2⟩


/-- Only the witness needs the full high-minimum loss threshold. -/
theorem rank_two_witness (pos : 0 < finrank 𝔽 W) (cf : Cubic f T) (cg : Cubic g U)
    (js : ∀ x y, J x y = J y x)
    (left : ∀ u ≠ 0, T u ≠ 0) (right : ∀ u ≠ 0, U u ≠ 0)
    (near : pairedLoss J f g ≤ 1/2^30) :
    ExactRows J f g T U 2 ∧ (minima T 2).Nonempty := by
  have bound {A : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {p : W → 𝔽} (h : Cubic p A)
      (nz : ∀ u ≠ 0, A u ≠ 0) (u : W) (nu : u ≠ 0) :
      2 ≤ finrank 𝔽 (LinearMap.range (A u)) := by
    obtain ⟨k,hk⟩ := h.even_rank J u
    by_contra! bad
    exact nz _ nu (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)))
  have lo := bound cf left
  have hi := bound cg right
  have h := ExactRows.of_near cf cg js lo hi near
  have hit : (minima T 2).Nonempty := by
    by_contra miss
    have first (x : W) (nx : x ≠ 0) : 4 ≤ finrank 𝔽 (LinearMap.range (T x)) := by
      obtain ⟨k,hk⟩ := cf.even_rank J x
      have := lo x nx
      by_contra! bad
      exact miss ⟨x,(mem_minima _ _ _).mpr ⟨nx,by omega⟩⟩
    apply (high_minimum_gap pos cf cg js first _).not_ge near
    intro x nx
    have := hi x nx
    obtain ⟨k,hk⟩ := cg.even_rank J x
    by_contra! bad
    obtain ⟨y,hy⟩ := exists_entry J (diff g x)
    exact miss ⟨y,(h.swap.matched ((mem_minima _ _ _).mpr ⟨nx,by omega⟩) hy).1⟩
  exact ⟨h,hit⟩

/-- A single near-unit pair selects coordinates simultaneously for all
near-unit pairs with the same two third tensors and zero radicals. -/
theorem near_shared_block (pos : 0 < finrank 𝔽 W) (cf : Cubic f T) (cg : Cubic g U)
    (js : ∀ x y, J x y = J y x)
    (left : ∀ u ≠ 0, T u ≠ 0) (right : ∀ u ≠ 0, U u ≠ 0)
    (near : pairedLoss J f g ≤ 1/2^30) :
    ∃ H D Z X : Submodule 𝔽 W, finrank 𝔽 H = 3 ∧ finrank 𝔽 D = 3 ∧ H ≤ perp J D ∧
      IsCompl Z (perp J D) ∧ IsCompl X (perp J H) ∧
      ∀ (f' g' : W → 𝔽), Cubic f' T → Cubic g' U →
        pairedLoss J f' g' ≤ 1/2^30 → Splits J f' g' H D Z X := by
  obtain ⟨h,hit⟩ := rank_two_witness pos cf cg js left right near
  obtain ⟨a,ha⟩ := hit
  obtain ⟨H,D,Z,X,m,n,sub,cz,cx,all⟩ := shared_block h ha
  exact ⟨H,D,Z,X,m,n,sub,cz,cx,fun l r cl cr e => all l r (ExactRows.of_near cl cr js h.lo h.hi e)⟩

end Cutoff
end CubicBentDuals
