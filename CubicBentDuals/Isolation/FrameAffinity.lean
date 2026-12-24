import CubicBentDuals.Isolation.FamilyForms

/-!
# Affine second differences in every paired word frame
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Bridge

variable {n k p a m : ℕ}
  {W I : Type} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]

variable {A : Family n k}

private theorem frame_add (B : Frame n m) (x y z : Basis m) :
    B.L (xorVec x y,z) = xorVec (B.L (x,z)) (B.L (y,zeroVec m)) := by
  funext j
  obtain ⟨⟨u,v⟩,h⟩ := B.R.surjective (unitVec j)
  rw [← dotB_unit_right (B.L _) j,← dotB_unit_right (xorVec _ _) j,← h,dotB_xor_left,
    B.dot,B.dot,B.dot,dotB_zero_left,dotB_xor_left]
  exact (show ∀ a b c : Bool, xor (xor a b) c =
    xor (xor a c) (xor b false) by decide) _ _ _

private theorem square {f : W → 𝔽} {T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}
    (cf : Cubic f T) (s a b : W) :
    f (s+a+b) + f (s+a) + (f (s+b) + f s) =
      diff f b a + diff f b 0 + T b s a := by
  change diff f b (s+a) + diff f b s = _
  rw [cf b s a,add_right_comm _ (T b s a),add_right_comm _ (diff f b 0),
    add_right_comm _ (diff f b a),ZModModule.add_self,zero_add]

theorem FamilyForms.affine (M : FamilyForms A W I) : A.affine := by
  intro m B x y z
  let v := fun (i : Basis k) (s : Basis m) => phaseBit (A.left i) (B.L (s,z))
  let q := fun i => xor (xor (v i (xorVec x y)) (v i x)) (xor (v i y) (v i (zeroVec m)))
  let a := chart M.l (B.L (x,zeroVec m))
  let b := chart M.l (B.L (y,zeroVec m))
  let s := chart M.l (B.L (zeroVec m,z))
  have base (t : Basis m) : chart M.l (B.L (t,z)) = s + chart M.l (B.L (t,zeroVec m)) := by
    have h := frame_add B (zeroVec m) t z
    rw [xorVec_zero_left] at h
    rw [h,chart_add]
  have eq (i) : bit (q i) = diff (M.f (M.σ i)) b a + diff (M.f (M.σ i)) b 0 + M.T b s a := by
    simp only [q,v,bit_xor,M.left,frame_add B x y z,chart_add,base x,base y]
    exact square (M.cf _) s a b
  change ∀ d i j, bDeriv q d i = bDeriv q d j
  intro d i j
  apply bit_inj
  simp only [bDeriv,bit_xor,eq,M.add]
  rw [add_add_add_comm,add_add_add_comm _ (M.T b s a) _ (M.T b s a),
    ZModModule.add_self,add_zero,add_zero,add_comm,add_comm (diff (M.f (M.σ j)) _ _ + _)]
  exact M.af b a (M.σ d) (M.σ i) (M.σ j)

end Bridge
end CubicBentDuals
