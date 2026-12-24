import CubicBentDuals.Isolation.WordCharts

/-!
# Realizing affine restrictions by explicit cubic lists
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Bridge

variable {n k p a m : ℕ}
  {W I : Type} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]

/-- A linear substitution may change width or have a kernel. -/
theorem linear_list (P : Phase n) (u : Basis a → Basis n)
    (add : ∀ x y, u (xorVec x y) = xorVec (u x) (u y)) :
    ∃ Q : Phase a, ∀ x, phaseBit Q x = phaseBit P (u x) := by
  choose r hr using fun j => xor_character (fun x => u x j)
    (fun x y => congrFun (add x y) j)
  let S (j : Fin n) := ((List.finRange a).filter (r j)).map some
  have aux (x t : Basis a) (l : List (Fin a)) :
      par ((l.filter t).map x) = l.foldr (fun i s => xor (t i && x i) s) false := by
    induction l with
    | nil => rfl
    | cons i l ih => cases h : t i <;> simp [h,ih]
  refine ⟨substAffine S P, fun x => ?_⟩
  rw [phaseBit_substAffine]
  congr 1
  funext j
  rw [hr j x,dot_symm]
  simp only [sumOpt,S,List.map_map,Function.comp_def,optBit,aux,dotB]

/-- Restrict the original list to an affine slice in arbitrary binary
coordinates. The offset is allowed to depend on the entire label. -/
theorem slice_list (P : Phase n) (e : Word n ≃ₗ[𝔽] W) (d : Word a ≃ₗ[𝔽] I)
    (c : W) (j : I →ₗ[𝔽] W) :
    ∃ Q : Phase a, ∀ x, phaseBit Q x =
      phaseBit P ((chart e).symm (c + j (chart d x))) := by
  let u := fun x => (chart e).symm (j (chart d x))
  have add : ∀ x y, u (xorVec x y) = xorVec (u x) (u y) := by
    intro x y
    apply (chart e).injective
    simp only [u,Equiv.apply_symm_apply,chart_add,map_add]
  obtain ⟨Q,h⟩ := linear_list (translate ((chart e).symm c) P) u add
  refine ⟨Q,fun x => ?_⟩
  rw [h,translate_eval]
  congr 1
  apply (chart e).injective
  simp only [u,chart_add,Equiv.apply_symm_apply,add_comm]

end Bridge
end CubicBentDuals
