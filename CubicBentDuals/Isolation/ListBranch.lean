import CubicBentDuals.Isolation.ChildLists

/-!
# From paired axes and live permutation laws to a word branch
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Bridge

variable {n k p a m : ℕ}
  {W I : Type} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]

open Propagation Isotropy
variable {A : Family n k} {H D Z X C : Submodule 𝔽 W}
  (M : FamilyForms A W I) (q : RankZero.Axes M.J H D Z X C) (π : I → Z ≃ X)
  (d : Word p ≃ₗ[𝔽] Z) (l r : Word a ≃ₗ[𝔽] C)

private def swap : Basis p × Basis p × Basis a ≃ Basis p × Basis p × Basis a :=
  ⟨fun u => (u.2.1,u.1,u.2.2),fun u => (u.2.1,u.1,u.2.2),fun _ => rfl,fun _ => rfl⟩

variable {M q π d l r} {G : Family a (k+p)}

/-- The right paired chart expects the direction before the control.
The word block puts the control first, as required by the dot product. -/
theorem Slices.branch (s : Slices M q π d l r G)
    (ort : H ≤ perp M.J D) (sm : a < n)
    (h : Word p ≃ₗ[𝔽] H) (y : Word p ≃ₗ[𝔽] D) (t : Word p ≃ₗ[𝔽] X)
    (hx : ∀ x u, M.J (chart h x) (chart t u) = bit (dotB x u))
    (dz : ∀ v z, M.J (chart y v) (chart d z) = bit (dotB v z))
    (pair : ∀ w v, q.K (chart l w) (chart r v) = bit (dotB w v))
    (laws : ∀ i, M.live i → RankZero.Laws M.J (M.f i) (M.g (M.F i)) H D (π i)) :
    Nonempty (Family.Branch A G) := by
  obtain ⟨L,R,le,re,adj⟩ := q.coordinates M.js ort
  let U := ((chart h).prodCongr ((chart d).prodCongr (chart l))).trans
    (L.toEquiv.trans (chart M.l).symm)
  let V := swap.trans (((chart y).prodCongr ((chart t).prodCongr (chart r))).trans
    (R.toEquiv.trans (chart M.r).symm))
  have ul (x z w) : chart M.l (U (x,z,w)) = L (chart h x,chart d z,chart l w) :=
    (chart M.l).apply_symm_apply _
  have vr (u b v) : chart M.r (V (u,b,v)) = R (chart y b,chart t u,chart r v) :=
    (chart M.r).apply_symm_apply _
  have dot (x z w u b v) : dotB (U (x,z,w)) (V (u,b,v)) =
      xor (xor (dotB x u) (dotB z b)) (dotB w v) := by
    apply bit_inj
    rw [← M.pair,ul,vr,adj,hx,M.js (chart d z) (chart y b),dz,pair,dot_symm b z,bit_xor,bit_xor]
  let slope := fun i => (chart d).trans ((π (M.σ i)).trans (chart t).symm)
  have ctrl (i z) : chart t (slope i z) = π (M.σ i) (chart d z) :=
    (chart t).apply_symm_apply _
  have live (i) (hi : cutoff ≤ |A.corr i|) : M.live (M.σ i) := by
    simpa only [FamilyForms.live,Equiv.symm_apply_apply] using hi
  refine ⟨⟨sm,⟨U,V,dot⟩,slope,?_,?_⟩⟩
  · intro i hi x z w
    apply bit_inj
    change bit (phaseBit (A.left i) (U (x,z,w))) = _
    rw [M.left,ul,le,(q.phases (laws _ (live i hi))).1,bit_xor,s.left,← hx,ctrl]
  intro i hi z b v
  apply bit_inj
  change bit (phaseBit (A.right i) (V (slope i z,b,v))) = _
  rw [M.right,vr,re,ctrl,(q.phases (laws _ (live i hi))).2,Equiv.symm_apply_apply,
    bit_xor,s.right,dz,dot_symm b z]

end Bridge
end CubicBentDuals
