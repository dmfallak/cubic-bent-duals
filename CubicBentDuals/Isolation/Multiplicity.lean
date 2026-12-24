import CubicBentDuals.Isolation.SlopeCells

/-!
# Counting support points annihilated by one visible functional
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

open Width

noncomputable def points (J : W ≃ₗ[𝔽] Dual 𝔽 W) (f : W → 𝔽) (a : W) :=
  univ.filter fun v => coefficient J (diff f a) v ≠ 0

@[simp] theorem mem_points (a v : W) :
    v ∈ points J f a ↔ coefficient J (diff f a) v ≠ 0 := by simp [points]

theorem points_nonempty (f : W → 𝔽) (a : W) : (points J f a).Nonempty := by
  obtain ⟨v,n⟩ := exists_entry J (diff f a)
  exact ⟨v,(mem_points _ _ _).mpr n⟩

theorem points_size (cf : Cubic f T) (a : W) :
    (points J f a).card = 2^finrank 𝔽 (polarImage J (T a)) := by
  obtain ⟨v,n⟩ := exists_entry J (diff f a)
  rw [← size_pts]
  apply card_bij' (fun w _ => w+v) (fun w _ => w+v)
  · intro w hw
    exact (mem_pts _ _).mpr (in_coset J cf ((mem_points _ _ _).mp hw) n)
  · intro w hw
    exact (mem_points _ _ _).mpr ((support_add J cf n _).mpr ((mem_pts _ _).mp hw))
  · intro w _; rw [add_assoc,ZModModule.add_self,add_zero]
  · intro w _; rw [add_assoc,ZModModule.add_self,add_zero]

def floorRank (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (L : Submodule 𝔽 W) (s : ℕ) :=
  ∀ u ∈ L, u ≠ 0 → 2*s ≤ finrank 𝔽 (LinearMap.range (U u))

namespace ExactRows
variable {J} {d s : ℕ} {a x : W} (h : ExactRows J f g T U d)
include h

theorem multiplicity (ha : a ∈ minima T d) (hx : visible J f U a x)
    (lo : floorRank U (polarImage J (T a)) s) :
    2^(s+1) * ((points J f a).filter fun v => U v x = 0).card ≤ (points J f a).card := by
  let L := polarImage J (T a)
  let K := (LinearMap.ker (U x)).comap L.subtype
  let A := (points J f a).filter fun v => U v x = 0
  by_cases ne : A.Nonempty
  · obtain ⟨v,hv⟩ := ne
    obtain ⟨pv,k⟩ := mem_filter.mp hv
    have nv := (mem_points _ _ _).mp pv
    obtain ⟨u,hu,n,_,strict⟩ := h.variation_rank ha hx nv
    have j : s+1 ≤ finrank 𝔽 (LinearMap.range (mixed (U x) L.subtype)) :=
      by have lt := (lo u hu n).trans_lt (strict k); unfold L; omega
    rw [mixed_range] at j
    have inj : A.card ≤ (pts (K.map L.subtype)).card := by
      apply card_le_card_of_injOn (fun w => w+v) _ (fun _ _ _ _ e => add_right_cancel e)
      intro w hw
      obtain ⟨pw,kw⟩ := mem_filter.mp hw
      apply (mem_pts _ _).mpr
      refine ⟨⟨w+v,in_coset J h.cf ((mem_points _ _ _).mp pw) nv⟩,?_,rfl⟩
      change U x (w+v) = 0
      rw [h.cg.flip,map_add,LinearMap.add_apply,kw,k,add_zero]
    rw [size_pts,finrank_map_subtype_eq] at inj
    rw [points_size J h.cf]
    refine (Nat.mul_le_mul_left _ inj).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have r := Subspace.finrank_add_finrank_dualAnnihilator_eq K
    change s+1 ≤ finrank 𝔽 K.dualAnnihilator at j
    change _ ≤ finrank 𝔽 L
    omega
  change 2^(s+1) * A.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp ne]

end ExactRows

end Propagation
end CubicBentDuals
