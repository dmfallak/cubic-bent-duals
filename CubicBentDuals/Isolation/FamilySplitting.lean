import CubicBentDuals.Isolation.PairedStep
import CubicBentDuals.Isolation.FrameAffinity

/-!
# The three-bit step and the general family induction
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Bridge

variable {n k p a m : ℕ}
  {W I : Type} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]

variable {A : Family n k} [Fintype W] [Fintype I]
  (M : FamilyForms A W I)

/-- Once both radicals vanish, the witness fixes the two subspaces.
Choose the permutations once for all labels. Only the witness needs
all eight child estimates to certify the common restricted tensors. -/
theorem two_step (pos : 0 < n)
    (left : LinearMap.ker M.T = ⊥) (right : LinearMap.ker M.U = ⊥)
    (i : Basis k) (hi : cutoff ≤ |A.corr i|) (near : 1 - (A.corr i)^2 ≤ 1/2^30) :
    Reduces A := by
  have lo : ∀ u ≠ 0, M.T u ≠ 0 := fun u hu eq =>
    hu (by
      have h : u ∈ LinearMap.ker M.T := eq
      rw [left] at h
      exact h)
  have ro : ∀ u ≠ 0, M.U u ≠ 0 := fun u hu eq =>
    hu (by
      have h : u ∈ LinearMap.ker M.U := eq
      rw [right] at h
      exact h)
  have live : M.live (M.σ i) := by simpa [FamilyForms.live] using hi
  obtain ⟨H,D,Z,X,C,q,hd,dd,ort,all⟩ := Cutoff.live_subspaces
    (by rw [M.dim]; exact pos : 0 < finrank 𝔽 W) (M.cf (M.σ i)) (M.cg (M.F (M.σ i)))
    M.js lo ro (by rwa [M.loss])
  have atLive (j) (hj : M.live j) :=
    all _ _ (M.cf j) (M.cg (M.F j)) (M.small j hj)
  obtain ⟨rows,base,_⟩ := atLive _ live
  have total (j) : ∃ π : Z ≃ X, M.live j →
      RankZero.Laws M.J (M.f j) (M.g (M.F j)) H D π := by
    by_cases hj : M.live j
    · obtain ⟨_,π,h,_⟩ := atLive j hj
      exact ⟨π,fun _ => h⟩
    exact ⟨base,fun h => (hj h).elim⟩
  choose π laws using total
  obtain ⟨G,d,⟨b⟩,loss,adm⟩ := realize M q π (by decide : 0 < 3) hd dd ort laws
  refine ⟨3,_,G,adm (.inr ?_),⟨b⟩⟩
  have law := laws _ live
  apply Cutoff.child_radicals (π (M.σ i)) rows hd dd q.cz q.cx law.left law.right
    q.K q.symm q.src q.tgt
  intro z
  obtain ⟨z,rfl⟩ := (chart d).surjective z
  rw [loss]
  exact b.child_loss i hi z

/-- The local hypotheses for every width and every recursive family. -/
theorem splitting : Family.Splitting Admissible where
  start := start
  affine := by
    rintro n k A ⟨N,_⟩
    exact N.affine
  step := by
    rintro n k A pos ⟨N,valid⟩ ⟨i,hi,near⟩ bad
    by_cases both : LinearMap.ker N.T = ⊥ ∧ LinearMap.ker N.U = ⊥
    · exact two_step N pos both.1 both.2 i hi near
    have tr := Or.resolve_right valid both
    exact zero_step N tr (not_and_or.mp both) bad

end Bridge
end CubicBentDuals
