import CubicBentDuals.Isolation.SlopePeriods

/-!
# A permutation in complementary coordinates and its fibers
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

namespace Labels
variable {J} {H X Z : Submodule 𝔽 W} (D : Labels J f H X)
include D

theorem permutation (size : finrank 𝔽 W ≤ finrank 𝔽 X + finrank 𝔽 (stabilizer D.l))
    (comp : IsCompl Z (stabilizer D.l)) :
    ∃ π : Z ≃ X, (∀ z : Z, π z = D.l z) ∧
      ∀ (x : W) (z : Z), D.l x = π z ↔ x - z ∈ stabilizer D.l := by
  let P := stabilizer D.l
  let e := Z.prodEquivOfIsCompl P comp
  have dim := e.finrank_eq
  rw [finrank_prod] at dim
  have get (z : Z) (p : P) : D.l (e (z,p)) = D.l z := p.property z
  have surj : Function.Surjective (fun z : Z => D.l z) := by
    intro t
    obtain ⟨x,rfl⟩ := D.onto t
    obtain ⟨⟨z,p⟩,rfl⟩ := e.surjective x
    exact ⟨z,(get z p).symm⟩
  have card : Fintype.card Z = Fintype.card X := by
    apply le_antisymm _ (Fintype.card_le_of_surjective _ surj)
    change finrank 𝔽 W ≤ finrank 𝔽 X + finrank 𝔽 P at size
    rw [binary_card,binary_card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let π := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj,card⟩)
  refine ⟨π,fun _ => rfl,?_⟩
  intro x z
  constructor
  · obtain ⟨⟨w,p⟩,rfl⟩ := e.surjective x
    rw [get]
    intro h
    have eq : w = z := π.injective h
    change (w:W)+p-z ∈ P
    rw [eq,add_comm,add_sub_cancel_right]
    exact p.property
  intro h
  have k : D.l ((z:W)+(x-z)) = D.l z := h z
  rw [add_comm,sub_add_cancel] at k
  exact k

theorem fibers (size : finrank 𝔽 W ≤ finrank 𝔽 X + finrank 𝔽 (stabilizer D.l))
    (x y : W) (eq : D.l x = D.l y) : x-y ∈ stabilizer D.l := by
  obtain ⟨Z,comp⟩ := (stabilizer D.l).exists_isCompl
  obtain ⟨π,_,cells⟩ := D.permutation size comp.symm
  have e := (cells y (π.symm (D.l y))).mp (π.apply_symm_apply _).symm
  have b := (cells x (π.symm (D.l y))).mp (eq.trans (π.apply_symm_apply _).symm)
  simpa using (stabilizer D.l).sub_mem b e

omit [Fintype W] in
theorem same {x y t : W} (js : ∀ x y, J x y = J y x)
    (hx : represents J f H x t) (hy : represents J f H y t) : D.l x = D.l y := by
  apply unique_label J js D.compl
  intro z hz
  rw [← D.rep _ _ hz,← D.rep _ _ hz,hx z hz,hy z hz]

end Labels

end Propagation
end CubicBentDuals
