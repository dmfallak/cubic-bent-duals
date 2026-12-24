import CubicBentDuals.Isolation.ImageSpan

/-!
# A common count for the dimension and the alternating forms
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
namespace ExactRows
variable {J} {d s : ℕ} {a u : W} (h : ExactRows J f g T U d)
include h

theorem quotient_full (ha : a ∈ minima T d) (lo : floorRank U (polarImage J (T a)) s)
    (F : Submodule 𝔽 W) (sub : F ≤ hull J f U a)
    (small : ∀ v, coefficient J (diff f a) v ≠ 0 →
      finrank 𝔽 ↥(F ⊔ polarImage J (U v)) ≤ finrank 𝔽 F + s) :
    ∃ v, coefficient J (diff f a) v ≠ 0 ∧ F ⊔ polarImage J (U v) = hull J f U a := by
  by_contra! no
  let H := hull J f U a
  let X := probes J F H
  let S := points J f a
  let c (x v : W) : ℕ := if U v x = 0 then 1 else 0
  have cols (x : W) (hx : x ∈ X) : 2^(s+1) * (∑ v ∈ S, c x v) ≤ S.card := by
    have vis := (detected J (f := f) h.cg h.js a x).mp
      (fun e => (mem_sdiff.mp hx).2 ((mem_pts _ _).mpr e))
    simp only [c,← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact h.multiplicity ha vis lo
  have rows (v : W) (hv : v ∈ S) : X.card < 2^(s+1) * (∑ x ∈ X, c x v) := by
    have nv := (mem_points _ _ _).mp hv
    have lt : F ⊔ polarImage J (U v) < H :=
      lt_of_le_of_ne (sup_le sub (into_hull nv)) (no v nv)
    have e : (X.filter fun x => U v x = 0) = probes J (F ⊔ polarImage J (U v)) H := by
      ext x
      simp only [X,probes,perp_sup,perp_image J h.cg h.js,mem_filter,mem_sdiff,
        mem_pts,Submodule.mem_inf,LinearMap.mem_ker]
      tauto
    simp only [c,← sum_filter,sum_const,smul_eq_mul,mul_one,e]
    exact probe_strict J le_sup_left lt (small v nv)
  have l := sum_lt_sum_of_nonempty (points_nonempty J f a) rows
  have r := sum_le_sum cols
  rw [sum_const,smul_eq_mul,← mul_sum,sum_comm] at l
  rw [← mul_sum,sum_const,smul_eq_mul,mul_comm X.card] at r
  exact l.not_ge r

theorem span_dim (ha : a ∈ minima T d) (lo : floorRank U (polarImage J (T a)) s)
    (hu : u ∈ polarImage J (T a)) (nu : u ≠ 0)
    (attain : finrank 𝔽 (LinearMap.range (U u)) = 2*s) :
    2*s < finrank 𝔽 (hull J f U a) ∧ finrank 𝔽 (hull J f U a) ≤ d+s := by
  let F := Submodule.span 𝔽 {z | coefficient J (diff g u) z ≠ 0}
  have sub : F ≤ hull J f U a := by
    apply Submodule.span_le.mpr
    intro z hz
    exact Submodule.subset_span (h.transported_entry ha hu hz).1
  have lt : 2*s < finrank 𝔽 F := by
    rw [← attain]
    exact balanced_strict J h.cg (h.balanced ha hu nu) (fun _ n => Submodule.subset_span n)
  have size (v : W) (nv : coefficient J (diff f a) v ≠ 0) :
      finrank 𝔽 ↥(F ⊔ polarImage J (U v)) ≤ d+s := by
    have inc : F ⊔ polarImage J (U v) ≤ polarImage J (U v) ⊔ polarImage J (U (u+v)) :=
      sup_le (Submodule.span_le.mpr (fun z hz => h.support_pair ha hu nv z hz)) le_sup_left
    have le := finrank_mono inc
    have cap := (h.pair_bound ha hu nu nv).2
    omega
  have low := h.hi u nu
  obtain ⟨v,nv,e⟩ := h.quotient_full ha lo F sub (fun w nw => (size w nw).trans (by omega))
  exact ⟨lt.trans_le (finrank_mono sub),e ▸ size v nv⟩

end ExactRows

end Propagation
end CubicBentDuals
