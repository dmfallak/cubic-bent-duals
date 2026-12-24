import CubicBentDuals.Isolation.RankZeroSplit

/-!
# The child label map, the two restrictions, and the decomposition formula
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

omit [Module 𝔽 I] in
/-- Restricting in fixed linear coordinates preserves joint affinity
of the quadratic terms for all labels, including discarded parents. -/
theorem AffineQuadratics.restrict {C Z : Type*} [AddCommGroup C] [Module 𝔽 C]
    [AddCommGroup Z] [Module 𝔽 Z] (af : AffineQuadratics f) (cf : ∀ i, Cubic (f i) T)
    (r : C →ₗ[𝔽] W) (j : Z →ₗ[𝔽] W) :
    AffineQuadratics (fun p : I × Z => child (f p.1) r j p.2) := by
  intro x y
  let a := fun i => diff (f i) (r x) (r y) + diff (f i) (r x) 0
  let b := fun z => T (r x) (j z) (r y)
  have eq (p : I × Z) : diff (child (f p.1) r j p.2) x y +
      diff (child (f p.1) r j p.2) x 0 = a p.1 + b p.2 := by
    rw [child_diff,child_diff,map_zero,add_zero,cf p.1 (r x) (j p.2) (r y)]
    unfold a b
    rw [add_comm _ (diff (f p.1) (r x) (j p.2)),← add_assoc,← add_assoc,← add_assoc,
      ZModModule.add_self,zero_add]
  simp only [eq]
  exact (af _ _).pair b (by intro s t; simp [b])

namespace Split
variable (s : Split J T U f g F live)

/-- Use the fixed linear identification at label zero for all right
controls. The zero label need not be live. -/
def π (i : I) := translate (s.L i) (s.c i)

def nextLabel (p : I × s.Z) : I × s.Z := (F p.1,(s.L 0).symm (s.π p.1 p.2))

def leftChild (p : I × s.Z) : s.C → 𝔽 :=
  child (f p.1) s.C.subtype s.Z.subtype p.2

def rightChild (p : I × s.Z) : s.C → 𝔽 :=
  child (g p.1) s.axes.k (s.X.subtype ∘ₗ (s.L 0).toLinearMap) p.2

theorem triangular [Fintype W] [Fintype I] (tr : Triangular F) :
    Triangular s.nextLabel := by
  let r := fun i => (s.L i).trans (s.L 0).symm
  let c := fun i => (s.L 0).symm (s.c i)
  have e : s.nextLabel = bundle F r c := by
    funext p
    simp [nextLabel,π,translate_apply,r,c,bundle]
  rw [e]
  exact .inner tr r c

omit [Module 𝔽 I] in
theorem children (af : AffineQuadratics f) (ag : AffineQuadratics g)
    (cf : ∀ i, Cubic (f i) T) (cg : ∀ i, Cubic (g i) U) :
    AffineQuadratics s.leftChild ∧ AffineQuadratics s.rightChild ∧
    (∀ p, Cubic (s.leftChild p) (restrictThird T s.C.subtype)) ∧
    (∀ p, Cubic (s.rightChild p) (restrictThird U s.axes.k)) :=
  ⟨af.restrict cf _ _,ag.restrict cg _ _,
    fun p => (cf p.1).child _ _ p.2,fun p => (cg p.1).child _ _ p.2⟩

omit [Module 𝔽 I] in
theorem paired_child (i : I) (z : s.Z) :
    s.rightChild (s.nextLabel (i,z)) = child (g (F i)) s.axes.k s.X.subtype (s.π i z) := by
  funext v
  simp [rightChild,nextLabel,child]

omit [Module 𝔽 I] in
/-- The phase identities and the exact dot-product decomposition in a single pair
of charts. The second identity uses the inverse affine permutation. -/
theorem formulas (js : ∀ x y, J x y = J y x) :
    ∃ (L : (s.H × s.Z × s.C) ≃ₗ[𝔽] W) (M : (s.D × s.X × s.C) ≃ₗ[𝔽] W),
    (∀ x z w y t v, J (L (x,z,w)) (M (y,t,v)) = J x t + J z y + s.axes.K w v) ∧
    ∀ i, live i →
      (∀ x z w, f i (L (x,z,w)) = J x (s.π i z) + s.leftChild (i,z) w) ∧
      (∀ y t v, g (F i) (M (y,t,v)) = J y ((s.π i).symm t) +
        s.rightChild (F i,(s.L 0).symm t) v) := by
  obtain ⟨L,M,l,m,pair⟩ := s.axes.coordinates js s.ort
  refine ⟨L,M,pair,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := s.axes.phases (s.laws i hi)
  constructor
  · intro x z w
    rw [l]
    exact a x z w
  intro y t v
  rw [m,b]
  simp [π,rightChild,child]

end Split

end RankZero
end CubicBentDuals
