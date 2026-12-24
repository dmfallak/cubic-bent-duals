import CubicBentDuals.Isolation.ScalarRanks

/-!
# Scalar ranks of both permutations in the minimum block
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

theorem double_perp (js : ∀ x y, J x y = J y x) (H : Submodule 𝔽 W) :
    perp J (perp J H) = H := by
  have := dim_perp J H
  have := dim_perp J (perp J H)
  symm
  apply eq_of_le_of_finrank_le _ (by omega)
  intro x hx
  rw [mem_perp]
  intro y hy
  rw [js]
  exact (mem_perp J H y).mp hy _ hx

theorem scalar_floor (cf : Cubic f T)
    (low : ∀ u ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T u)))
    {X Z R L : Submodule 𝔽 W} (src : IsCompl Z R) (tgt : IsCompl X L)
    (π : Z → X) (rep : ∀ (z : Z) (p : R) (b : perp J L), diff f b ((z:W)+p) = J b (π z)) :
    Floor π d := by
  let r := Z.projectionOnto R src
  let s := X.projectionOnto L tgt
  apply floor_of_components
  intro c
  let b := J.symm (c.comp s)
  have bh : b ∈ perp J L := by
    rw [mem_perp]
    intro x hx
    rw [show J b = c.comp s from J.apply_symm_apply _,LinearMap.comp_apply,
      show s x = 0 from projectionOnto_apply_right tgt ⟨x,hx⟩,map_zero]
  have eq (x : W) : c (π (r x)) = diff f b x := by
    obtain ⟨⟨z,p⟩,rfl⟩ := (Z.prodEquivOfIsCompl R src).surjective x
    change c (π (r ((z:W)+p))) = diff f b ((z:W)+p)
    have k : diff f b ((z:W)+p) = J b (π z) := rep z p ⟨b,bh⟩
    rw [k,map_add,show r z = z from projectionOnto_apply_left src z,
      show r p = 0 from projectionOnto_apply_right src p,add_zero]
    rw [show J b = c.comp s from J.apply_symm_apply _,LinearMap.comp_apply,
      show s (π z) = π z from projectionOnto_apply_left tgt _]
  have e (a x y : W) : c (face π (r a) (r x) (r y)) = T b x y := by
    simp only [face,← map_add r,map_add c,eq]
    exact second_diff _ _ (cf b) x y a
  let B := (T b).comp Z.subtype Z.subtype
  have k (a x y : Z) : c (face π a x y) = B x y := by
    change _ = T b x y
    simpa only [r,projectionOnto_apply_left] using e a x y
  refine ⟨B,k,?_⟩
  intro nc
  have nb : b ≠ 0 := by
    intro z
    apply nc
    ext t
    have m : c.comp s = J b := (J.apply_symm_apply _).symm
    rw [z,map_zero] at m
    have n := LinearMap.congr_fun m (t:W)
    rwa [LinearMap.comp_apply,show s t = t from projectionOnto_apply_left tgt t] at n
  have same : B.comp r r = T b := by
    ext x y
    change B (r x) (r y) = _
    rw [← k (r 0),e]
  have l := pull_rank B r
  rw [same] at l
  exact (low _ nb).trans l

theorem block_floor {H : Submodule 𝔽 W} (h : ExactRows J f g T U d)
    (B : PermutationBlock J f g H) : Floor B.π d ∧ Floor B.π.symm d := by
  refine ⟨scalar_floor (J := J) h.cf h.lo B.source B.target _ ?_,
    scalar_floor (J := J) h.cg h.hi B.target B.source _ B.reverse⟩
  intro z p b
  exact B.forward z p ⟨b,(double_perp h.js H).le b.property⟩

end Cutoff
end CubicBentDuals
