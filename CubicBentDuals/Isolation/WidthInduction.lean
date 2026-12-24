import CubicBentDuals.Isolation.GraphRank

/-!
# A fresh narrow block at each step of the width induction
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
variable {n : ℕ}

theorem Below.minimum (ih : Below.{u} n) (size : finrank 𝔽 W ≤ 2*n)
    (h : ExactRows J f g T U d) {a : W} (ha : a ∈ minima T d) (high : 2 < d) : False := by
  obtain ⟨B⟩ := h.permutation_block ha (by omega)
  obtain ⟨s,_,p,q,r,t⟩ := h.span_parameters ha (by omega)
  have width := B.dimZ
  have sub := finrank_mono B.nested
  have sum := finrank_add_eq_of_isCompl B.source
  have le : finrank 𝔽 B.Z ≤ n := by omega
  have pos : 0 < finrank 𝔽 B.Z := by omega
  have bound : finrank 𝔽 B.Z < 2*d := by omega
  obtain ⟨⟨P,lo⟩,⟨Q,back⟩⟩ := block_floor h B
  obtain ⟨x,j,lt,all⟩ := rank_descent P Q B.π.symm_apply_apply B.π.apply_symm_apply
    lo high back pos bound
  let S := derivative P B.π.symm_apply_apply B.π.apply_symm_apply x
  exact ih _ (by omega : 0 < finrank 𝔽 (LinearMap.range (P.pol x))) (lt.trans_le le)
    (S.perm 0) ⟨S.quad Q 0,all 0⟩ ⟨S.quad Q (0+S.b),all (0+S.b)⟩

theorem least_rank (pos : 0 < finrank 𝔽 W)
    (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) :
    ∃ d, (minima T d).Nonempty ∧ ∀ u ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T u)) := by
  have : Nontrivial W := Module.finrank_pos_iff.mp pos
  obtain ⟨x,nx⟩ := exists_ne (0:W)
  obtain ⟨a,ha,le⟩ := exists_min_image (univ.erase (0:W))
    (fun u => finrank 𝔽 (LinearMap.range (T u))) ⟨x,mem_erase.mpr ⟨nx,mem_univ _⟩⟩
  exact ⟨_,⟨a,(mem_minima _ _ _).mpr ⟨(mem_erase.mp ha).1,rfl⟩⟩,
    fun u nu => le _ (mem_erase.mpr ⟨nu,mem_univ _⟩)⟩

theorem Below.near (ih : Below.{u} n) (pos : 0 < finrank 𝔽 W) (size : finrank 𝔽 W ≤ 2*n)
    (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (lo : ∀ u ≠ 0, 4 ≤ finrank 𝔽 (LinearMap.range (T u)))
    (hi : ∀ u ≠ 0, 4 ≤ finrank 𝔽 (LinearMap.range (U u)))
    (near : pairedLoss J f g ≤ 1/2^30) : False := by
  obtain ⟨i,⟨a,ha⟩,low⟩ := least_rank pos T
  obtain ⟨j,⟨b,hb⟩,back⟩ := least_rank pos U
  rcases le_total i j with h | h
  · obtain ⟨na,eq⟩ := (mem_minima _ _ _).mp ha
    have := lo a na
    exact ih.minimum size (ExactRows.of_near cf cg js low
      (fun v nv => h.trans (back v nv)) near) ha (by omega)
  obtain ⟨nb,eq⟩ := (mem_minima _ _ _).mp hb
  have := hi b nb
  exact ih.minimum size (ExactRows.of_near cf cg js
    (fun v nv => h.trans (low v nv)) back near).swap hb (by omega)

theorem all_widths (n : ℕ) : Below.{u} n := by
  induction n with
  | zero =>
    intro V _ _ _ _ h
    omega
  | succ n ih =>
    intro V _ _ _ pos lt e hf hg
    by_cases small : finrank 𝔽 V < n
    · exact ih _ pos small e hf hg
    have eq : finrank 𝔽 V = n := by omega
    obtain ⟨P,lo⟩ := hf
    obtain ⟨Q,back⟩ := hg
    let K : V ≃ₗ[𝔽] Dual 𝔽 V := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
    apply ih.near (W := V × V) (by rw [finrank_prod]; omega) (by rw [finrank_prod]; omega)
      (Graph.cubic K P) (Graph.cubic K Q) (Graph.sym K)
      (Graph.lower K ih eq P lo ⟨Q,back⟩) (Graph.lower K ih eq Q back ⟨P,lo⟩)
    rw [Graph.unit]
    norm_num

end Cutoff
end CubicBentDuals
