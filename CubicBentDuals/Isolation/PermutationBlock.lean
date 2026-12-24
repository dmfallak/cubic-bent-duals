import CubicBentDuals.Isolation.InverseSlope

/-!
# The removable permutation block at any positive joint minimum
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

/-- The residual directions are in P on the left and in Hᗮ on the right.
The two linear subspaces are H and Pᗮ. A complement to each linear
subspace inside the residual directions gives the remaining coordinates. -/
structure PermutationBlock (J : W ≃ₗ[𝔽] Dual 𝔽 W) (f g : W → 𝔽) (H : Submodule 𝔽 W) where
  P : Submodule 𝔽 W
  X : Submodule 𝔽 W
  Z : Submodule 𝔽 W
  nested : H ≤ P
  source : IsCompl Z P
  target : IsCompl X (perp J H)
  π : Z ≃ X
  dimX : finrank 𝔽 X = finrank 𝔽 H
  dimZ : finrank 𝔽 Z = finrank 𝔽 H
  dimD : finrank 𝔽 (perp J P) = finrank 𝔽 H
  forward : ∀ (z : Z) (p : P) (b : H), diff f b ((z:W)+p) = J b (π z)
  reverse : ∀ (t : X) (p : perp J H) (b : perp J P), diff g b ((t:W)+p) = J b (π.symm t)

namespace ExactRows
variable {J} {d : ℕ} {a : W} (h : ExactRows J f g T U d)
include h

theorem permutation_block (ha : a ∈ minima T d) (pos : 0 < d) :
    Nonempty (PermutationBlock J f g (hull J f U a)) := by
  let H := hull J f U a
  obtain ⟨X,comp⟩ := (perp J H).exists_isCompl
  obtain ⟨D⟩ := h.labels ha comp.symm
  let P := stabilizer D.l
  obtain ⟨Z,src⟩ := P.exists_isCompl
  obtain ⟨π,e,_⟩ := D.permutation (h.period_bound ha pos D) src.symm
  have target := (X.prodEquivOfIsCompl (perp J H) comp.symm).finrank_eq
  have source := (Z.prodEquivOfIsCompl P src.symm).finrank_eq
  rw [finrank_prod] at target source
  have eq : finrank 𝔽 Z = finrank 𝔽 X := by
    have card := Fintype.card_congr π
    rw [binary_card,binary_card] at card
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) card
  have dim : finrank 𝔽 X = finrank 𝔽 H := by have := dim_perp J H; omega
  have dimD : finrank 𝔽 (perp J P) = finrank 𝔽 H := by have := dim_perp J P; omega
  refine ⟨⟨P,X,Z,h.nested ha D,src.symm,comp.symm,π,dim,eq.trans dim,dimD,?_,?_⟩⟩
  · intro z p b
    rw [D.rep _ _ b.property,show D.l ((z:W)+p) = D.l z from p.property z,e]
  intro t p b
  have rep : represents J f H (π.symm t) ((t:W)+p) := by
    intro w hw
    rw [D.rep _ _ hw,← e,π.apply_symm_apply,map_add,h.js w p,
      (mem_perp _ _ _).mp p.property w hw,add_zero]
  exact h.inverse_slope ha pos D rep _ b.property

end ExactRows

end Propagation
end CubicBentDuals
