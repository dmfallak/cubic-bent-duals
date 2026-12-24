import CubicBentDuals.Isolation.RankZeroChildren
import CubicBentDuals.Isolation.Budget

/-!
# Applying the rank-zero split at the isolation cutoff
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace RankZero

open Propagation Isotropy
universe u
variable {W I : Type u} [AddCommGroup W] [Module 𝔽 W]
  [AddCommGroup I] [Module 𝔽 I]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {F : I → I} {live : I → Prop}
  {f g : I → W → 𝔽} {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

variable [Fintype I] [Fintype W]

/-- The recursive indexing predicate certifies an actual permutation,
including on every discarded fibre. -/
theorem bijective (tr : Triangular F) : Function.Bijective F := by
  induction tr with
  | identity => exact Function.bijective_id
  | @inner T S _ _ _ _ _ _ G _ R c ih =>
    have inj : Function.Injective (bundle G R c) := by
      rintro ⟨t,s⟩ ⟨u,r⟩ e
      have h : G t = G u := congrArg Prod.fst e
      obtain rfl := ih.1 h
      have k : R t s + c t = R t r + c t := congrArg Prod.snd e
      rw [(R t).injective (add_right_cancel k)]
    exact ⟨inj,Finite.surjective_of_injective inj⟩
  | @chart _ _ _ _ _ _ _ _ G π _ e l eq ih =>
    have h : π = l ∘ G ∘ e.symm := by
      funext i
      simp only [Function.comp_apply,← eq,e.apply_symm_apply]
    rw [h]
    exact l.bijective.comp (ih.comp e.symm.bijective)

omit [AddCommGroup I] [Module 𝔽 I] in
theorem live_density [Nonempty I] {corr : I → ℝ}
    (bad : 2^18 * (univ.filter (fun i => |corr i| < cutoff)).card ≤ Fintype.card I) :
    Isotropy.Dense 16 (fun i => cutoff ≤ |corr i|) := by
  have e : misses (fun i => cutoff ≤ |corr i|) =
      (univ.filter (fun i => |corr i| < cutoff)).card := by
    unfold misses
    rw [show (univ.filter (fun i => |corr i| < cutoff)).card =
        ∑ i, if |corr i| < cutoff then (1:ℕ) else 0 by rw [← sum_filter]; simp]
    apply sum_congr rfl
    intro i _
    rcases lt_or_ge |corr i| cutoff with h|h
    · simp [h,h.not_ge]
    simp [h,h.not_gt]
  unfold Isotropy.Dense
  rw [e]
  have := Fintype.card_pos (α := I)
  omega

/-- The exception count is exactly the one in Family.Splitting.step.
For the application the correlation normalization is supplied on live
labels only. No high-minimum witness is needed in this branch. -/
theorem at_cutoff (js : ∀ x y, J x y = J y x) (tr : Triangular F)
    (cf : ∀ i, Cubic (f i) T) (cg : ∀ i, Cubic (g i) U)
    (af : AffineQuadratics f) (ag : AffineQuadratics g)
    (nz : LinearMap.ker T ≠ ⊥ ∨ LinearMap.ker U ≠ ⊥)
    (corr : I → ℝ)
    (bad : 2^18 * (univ.filter (fun i => |corr i| < cutoff)).card ≤ Fintype.card I)
    (norm : ∀ i, cutoff ≤ |corr i| → pairedLoss J (f i) (g (F i)) = 1 - (corr i)^2) :
    Nonempty (Split J T U f g F (fun i => cutoff ≤ |corr i|)) := by
  apply rank_zero_split js tr cf cg af ag nz (live_density bad)
  intro i hi
  rw [norm i hi]
  have b := pow_le_pow_left₀ (by norm_num [cutoff] : 0 ≤ cutoff) hi 2
  rw [sq_abs] at b
  unfold cutoff at b
  linarith

end RankZero
end CubicBentDuals
