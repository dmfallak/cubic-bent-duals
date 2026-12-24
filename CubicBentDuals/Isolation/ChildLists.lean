import CubicBentDuals.Isolation.FamilyForms

/-!
# The two residual lists in the same word coordinates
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

/-- Both equations hold at all labels. In particular, the second
restriction uses the parent's actual right list at i. -/
structure Slices (G : Family a (k+p)) : Prop where
  left : ∀ i z w, bit (phaseBit (G.left (appendBasis i z)) w) =
    child (M.f (M.σ i)) C.subtype Z.subtype (chart d z) (chart l w)
  right : ∀ i z v, bit (phaseBit (G.right (appendBasis i z)) v) =
    child (M.g (M.F (M.σ i))) q.k X.subtype (π (M.σ i) (chart d z)) (chart r v)

theorem slices : ∃ G : Family a (k+p), Slices M q π d l r G := by
  choose P hp using fun i z => slice_list (A.left i) M.l l (chart d z : W) C.subtype
  choose Q hq using fun i z =>
    slice_list (A.right i) M.r r (π (M.σ i) (chart d z) : W) q.k
  let G : Family a (k+p) :=
    ⟨fun j => P (leftBasis j) (rightBasis j),fun j => Q (leftBasis j) (rightBasis j)⟩
  refine ⟨G,⟨?_,?_⟩⟩
  · intro i z w
    simp only [G,leftBasis_appendBasis,rightBasis_appendBasis,hp,M.left,
      Equiv.apply_symm_apply,child,Submodule.subtype_apply]
  intro i z v
  simp only [G,leftBasis_appendBasis,rightBasis_appendBasis,hq,M.right,
    Equiv.apply_symm_apply,child,Submodule.subtype_apply]

def nextLabel (e : Z ≃ₗ[𝔽] X) (u : I × Z) : I × Z := (M.F u.1,e.symm (π u.1 u.2))

def labels : Basis (k+p) ≃ I × Z := (unpack k p).trans (M.σ.prodCongr (chart d))

theorem labels_app (i : Basis k) (z : Basis p) :
    labels M d (appendBasis i z) = (M.σ i,chart d z) := by
  simp [labels,unpack,leftBasis_appendBasis,rightBasis_appendBasis]

variable {M q π d l r} {G : Family a (k+p)}

def Slices.childForms (s : Slices M q π d l r G)
    (pair : ∀ w v, q.K (chart l w) (chart r v) = bit (dotB w v)) (e : Z ≃ₗ[𝔽] X) :
    FamilyForms G C (I × Z) where
  J := q.K
  js := q.symm
  l := l
  r := r
  pair := pair
  σ := labels M d
  add i j := Prod.ext (M.add (leftBasis i) (leftBasis j)) (chart_add d (rightBasis i) (rightBasis j))
  F := nextLabel M π e
  f u := child (M.f u.1) C.subtype Z.subtype u.2
  g u := child (M.g u.1) q.k (X.subtype ∘ₗ e.toLinearMap) u.2
  T := restrictThird M.T C.subtype
  U := restrictThird M.U q.k
  cf u := (M.cf u.1).child _ _ u.2
  cg u := (M.cg u.1).child _ _ u.2
  af := M.af.restrict M.cf _ _
  ag := M.ag.restrict M.cg _ _
  left i w := by
    obtain ⟨⟨j,z⟩,rfl⟩ := (unpack k p).symm.surjective i
    change bit (phaseBit (G.left (appendBasis j z)) w) = _
    rw [s.left]
    simp [unpack,labels,leftBasis_appendBasis,rightBasis_appendBasis]
  right i v := by
    obtain ⟨⟨j,z⟩,rfl⟩ := (unpack k p).symm.surjective i
    change bit (phaseBit (G.right (appendBasis j z)) v) = _
    rw [s.right]
    simp [unpack,labels,leftBasis_appendBasis,rightBasis_appendBasis,nextLabel,child]

/-- The loss identity for each child is independent of the induction
invariant. It can therefore be used to prove that invariant. -/
theorem Slices.loss [Fintype W] (s : Slices M q π d l r G)
    (pair : ∀ w v, q.K (chart l w) (chart r v) = bit (dotB w v))
    (e : Z ≃ₗ[𝔽] X) (i : Basis k) (z : Basis p) :
    pairedLoss q.K (child (M.f (M.σ i)) C.subtype Z.subtype (chart d z))
      (child (M.g (M.F (M.σ i))) q.k X.subtype (π (M.σ i) (chart d z))) =
      1 - (G.corr (appendBasis i z))^2 := by
  rw [← (s.childForms pair e).loss]
  simp [childForms,labels_app,nextLabel]
  congr 1
  funext v
  simp [child]

end Bridge
end CubicBentDuals
