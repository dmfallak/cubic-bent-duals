import CubicBentDuals.Isolation.RadicalPermutation

/-!
# Paired residual coordinates for two orthogonal subspaces
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace RankZero

open Propagation Isotropy
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {R S H D Z X : Submodule 𝔽 W}
  {a b : Module.End 𝔽 W} {f g : W → 𝔽}
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

variable [Fintype W] {C : Submodule 𝔽 W}

/-- A fixed pair of control complements and residual embeddings.
The same construction works for a nonlinear permutation on the controls. -/
structure Axes (J : W ≃ₗ[𝔽] Dual 𝔽 W) (H D Z X C : Submodule 𝔽 W) where
  cz : IsCompl Z (perp J D)
  cx : IsCompl X (perp J H)
  src : Cutoff.Residual J H D C.subtype
  k : C →ₗ[𝔽] W
  tgt : Cutoff.Residual J D H k
  K : C ≃ₗ[𝔽] Dual 𝔽 C
  symm : ∀ x y, K x y = K y x
  pair : ∀ x y : C, J x (k y) = K x y
  zx : ∀ (z : Z) (t : X), J z t = 0
  zk : ∀ (z : Z) (v : C), J z (k v) = 0
  ct : ∀ (w : C) (t : X), J w t = 0

private theorem controls (js : ∀ x y, J x y = J y x)
    (ort : H ≤ perp J D) (cz : IsCompl Z (perp J D))
    {p : W →ₗ[𝔽] C} (q : Section H (perp J D) C p) :
    IsCompl (perp J (Z ⊔ C)) (perp J H) := by
  have union : C ⊔ H = perp J D := by
    apply le_antisymm (sup_le q.sub ort)
    intro v hv
    exact Submodule.mem_sup.mpr ⟨_,(p v).property,_,q.diff v hv,by
      rw [add_comm,add_assoc,ZModModule.add_self,add_zero]⟩
  have dis : Disjoint (Z ⊔ C) H := by
    rw [Submodule.disjoint_def]
    intro x hx hh
    obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    have z0 : z = 0 := Submodule.disjoint_def.mp cz.disjoint _ hz
      (by simpa using sub_mem (ort hh) (q.sub hy))
    rw [z0,zero_add] at hh ⊢
    have a := q.kill y hh
    have b := q.ret ⟨y,hy⟩
    exact congrArg Subtype.val (b.symm.trans a)
  have bot : perp J (⊥ : Submodule 𝔽 W) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [mem_perp]
    intro v hv
    rw [show v = 0 from hv,map_zero]
  constructor
  · rw [disjoint_iff,← perp_sup,sup_assoc,union,cz.sup_eq_top,← bot,Cutoff.double_perp js]
  rw [codisjoint_iff,← Cutoff.double_perp js (perp J (Z ⊔ C) ⊔ perp J H),
    perp_sup,Cutoff.double_perp js,Cutoff.double_perp js,dis.eq_bot,bot]

theorem symmetric_pair (C : Submodule 𝔽 W) :
    ∃ K : C ≃ₗ[𝔽] Dual 𝔽 C, ∀ x y, K x y = K y x := by
  let e := Module.finBasis 𝔽 C
  refine ⟨e.toDualEquiv,?_⟩
  have h : e.toDual = e.toDual.flip := by
    apply e.ext
    intro j
    ext x
    exact (e.toDual_apply_right j x).trans (e.toDual_apply_left x j).symm
  exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Choose the left decomposition first. The right residual map is dual
to projection onto C along H and Z, so all cross terms vanish. -/
theorem paired_axes (js : ∀ x y, J x y = J y x) (ort : H ≤ perp J D) :
    ∃ Z X C : Submodule 𝔽 W, Nonempty (Axes J H D Z X C) := by
  obtain ⟨Z,cz⟩ := (perp J D).exists_isCompl
  obtain ⟨C,p,q⟩ := section_exists ort
  obtain ⟨K,ks⟩ := symmetric_pair C
  let X := perp J (Z ⊔ C)
  have cx : IsCompl X (perp J H) := controls js ort cz.symm q
  let r := (perp J D).subtype ∘ₗ (perp J D).projectionOnto Z cz
  let k := J.symm.toLinearMap ∘ₗ (p ∘ₗ r).dualMap ∘ₗ K.toLinearMap
  have val (v : C) (x : W) : J (k v) x = K v (p (r x)) := by
    change J (J.symm _) x = _
    rw [J.apply_symm_apply]
    rfl
  have rd (x : W) (hx : x ∈ perp J D) : r x = x := by
    simp [r,projectionOnto_apply_of_mem_left cz hx]
  have pair (u v : C) : J (k u) v = K u v := by
    rw [val,rd _ (q.sub v.property),q.ret]
  have inc (v : C) : k v ∈ perp J H := by
    rw [mem_perp]
    intro x hx
    rw [val,rd _ (ort hx),q.kill x hx,map_zero]
  have src : Cutoff.Residual J H D C.subtype := by
    refine ⟨fun x => q.sub x.property,?_,?_⟩
    · intro x hx
      exact ⟨_,q.diff x hx,p x,by simp [add_assoc,ZModModule.add_self]⟩
    intro x hx
    exact (q.ret x).symm.trans (q.kill _ hx)
  have tgt : Cutoff.Residual J D H k := by
    refine ⟨inc,?_,?_⟩
    · intro y hy
      let v := K.symm ((J y).comp C.subtype)
      have eq (w : C) : J (k v) w = J y w := by
        rw [pair,show K v = _ from K.apply_symm_apply _]
        rfl
      refine ⟨y + k v,?_,v,by rw [add_assoc,ZModModule.add_self,add_zero]⟩
      apply (Cutoff.double_perp js D).le
      rw [mem_perp]
      intro x hx
      obtain ⟨h,hh,w,rfl⟩ := src.cover _ hx
      change J (y + k v) (h + (w:W)) = 0
      rw [map_add J,LinearMap.add_apply,map_add,map_add,
        (mem_perp J H _).mp hy _ hh,(mem_perp J H _).mp (inc v) _ hh,eq,
        zero_add,ZModModule.add_self]
    intro v hv
    apply K.injective
    ext w
    rw [map_zero,← pair,js]
    exact (mem_perp J D _).mp (q.sub w.property) _ hv
  refine ⟨Z,X,C,⟨⟨cz.symm,cx,src,k,tgt,K,ks,fun x y => (js _ _).trans
    ((pair y x).trans (ks y x)),?_,?_,?_⟩⟩⟩
  · intro z t
    rw [js]
    exact (mem_perp J (Z ⊔ C) _).mp t.property _ (mem_sup_left z.property)
  · intro z v
    rw [js,val]
    simp [r,projectionOnto_apply_right]
  intro w t
  rw [js]
  exact (mem_perp J (Z ⊔ C) _).mp t.property _ (mem_sup_right w.property)

end RankZero
end CubicBentDuals
