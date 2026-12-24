import CubicBentDuals.Isolation.RankDescent

/-!
# Transporting component floors under surjective linear projections
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}

variable {W Z : Type*} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]

def Floor (F : X → Y) (d : ℕ) : Prop := ∃ P : Quad F, P.Lower d

theorem dual_eq {x y : Y} (h : ∀ c : Dual 𝔽 Y, c x = c y) : x = y := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff 𝔽]
  intro c
  rw [map_sub,h,sub_self]

theorem floor_of_components {d : ℕ}
    (h : ∀ c : Dual 𝔽 Y, ∃ B : LinearMap.BilinForm 𝔽 X,
      (∀ a x y, c (face F a x y) = B x y) ∧
      (c ≠ 0 → d ≤ finrank 𝔽 (LinearMap.range B))) : Floor F d := by
  choose B e l using h
  let T (x : X) := binaryLinear (fun y => face F 0 x y) (fun y z =>
    dual_eq fun c => by rw [map_add,e,e,e,map_add])
  have ad (x y : X) : T (x+y) = T x + T y := by
    ext z
    change face F 0 (x+y) z = face F 0 x z + face F 0 y z
    exact dual_eq fun c => by rw [map_add,e,e,e,map_add,LinearMap.add_apply]
  let P : Quad F := ⟨binaryLinear T ad, fun a x y =>
    dual_eq fun c => (e c a x y).trans (e c 0 x y).symm⟩
  refine ⟨P,?_⟩
  intro c nc
  have eq : P.component c = B c := by ext x y; exact e c 0 x y
  rw [eq]
  exact l c nc

variable [FiniteDimensional 𝔽 X] [FiniteDimensional 𝔽 W] {d : ℕ}

theorem push {f : W → Z} (h : Floor F d) (r : X →ₗ[𝔽] W) (s : Y →ₗ[𝔽] Z)
    (onto : Function.Surjective r) (surj : Function.Surjective s)
    (eq : ∀ x, f (r x) = s (F x)) : Floor f d := by
  obtain ⟨P,low⟩ := h
  obtain ⟨j,hj⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have e (x : W) : s (F (j x)) = f x := by rw [← eq,show r (j x) = x from LinearMap.congr_fun hj x]
  apply floor_of_components
  intro c
  let B := (P.component (c.comp s)).comp j j
  have face_eq (a x y : W) : c (face f a x y) = B x y := by
    change _ = c (s (P.pol (j x) (j y)))
    rw [← P.square (j a)]
    simp only [face,← map_add j,map_add s,e]
  refine ⟨B,face_eq,?_⟩
  intro nc
  have ne : c.comp s ≠ 0 := by
    intro z
    apply nc
    ext v
    obtain ⟨x,rfl⟩ := surj v
    exact LinearMap.congr_fun z x
  have same : B.comp r r = P.component (c.comp s) := by
    ext x y
    change B (r x) (r y) = c (s (P.pol x y))
    rw [← face_eq (r 0),← P.square 0]
    simp only [face,← map_add r,eq,map_add s]
  have b := pull_rank B r
  rw [same] at b
  exact (low _ ne).trans b

end Cutoff
end CubicBentDuals
