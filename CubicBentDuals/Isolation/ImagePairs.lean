import CubicBentDuals.Isolation.SupportGeometry

/-!
# Dimension constraints from each pair of opposite images
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

theorem annihilated_dim (H K : Submodule 𝔽 W)
    (perp : ∀ x ∈ H, J x ∈ K.dualAnnihilator) :
    finrank 𝔽 H + finrank 𝔽 K ≤ finrank 𝔽 W := by
  have inc : H.map J.toLinearMap ≤ K.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact perp x hx
  have e := finrank_mono inc
  rw [← (equivMapOfInjective J.toLinearMap J.injective H).finrank_eq] at e
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  omega

theorem kernel_image_bound (cg : Cubic g U) (v w : W) :
    2 * finrank 𝔽 ↥(polarImage J (U v) ⊔ polarImage J (U w)) ≤
    finrank 𝔽 (LinearMap.range (U v)) + finrank 𝔽 (LinearMap.range (U w)) +
      finrank 𝔽 (LinearMap.range (U (v+w))) := by
  let K := LinearMap.ker (U v) ⊓ LinearMap.ker (U w)
  let Z := LinearMap.ker (U (v+w))
  let A := polarImage J (U v)
  let B := polarImage J (U w)
  have bound : finrank 𝔽 ↥(A ⊔ B) + finrank 𝔽 K ≤ finrank 𝔽 W := by
    apply annihilated_dim J
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
    rw [map_add]
    exact add_mem (dualAnnihilator_anti (show K ≤ LinearMap.ker (U v) from inf_le_left)
      ((Width.annihilator J cg v y).mp hy)) (dualAnnihilator_anti
        (show K ≤ LinearMap.ker (U w) from inf_le_right) ((Width.annihilator J cg w z).mp hz))
  let F := J.symm.toLinearMap.comp (LinearMap.comp (U v) Z.subtype)
  have eq (x : Z) : U v x = U w x := by
    have e : U (v+w) x = 0 := x.property
    rw [map_add,LinearMap.add_apply] at e
    exact add_right_cancel (e.trans (ZModModule.add_self _).symm)
  have img : LinearMap.range F ≤ A ⊓ B := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,⟨x,congrArg J.symm (eq x).symm⟩⟩
  have ker : (LinearMap.ker F).map Z.subtype ≤ K := by
    rintro _ ⟨x,hx,rfl⟩
    have n : U v x = 0 := J.symm.injective ((show J.symm (U v x) = 0 from hx).trans
      (map_zero J.symm).symm)
    exact ⟨n,(eq x).symm.trans n⟩
  have kl := finrank_mono ker
  rw [← (equivMapOfInjective Z.subtype Z.subtype_injective _).finrank_eq] at kl
  have il := finrank_mono img
  have rank := F.finrank_range_add_finrank_ker
  have rank' : finrank 𝔽 (LinearMap.range (U (v+w))) + finrank 𝔽 Z = finrank 𝔽 W :=
    (U (v+w)).finrank_range_add_finrank_ker
  have size := finrank_sup_add_finrank_inf_eq A B
  have x : finrank 𝔽 A = finrank 𝔽 (LinearMap.range (U v)) := image_dim J _
  have y : finrank 𝔽 B = finrank 𝔽 (LinearMap.range (U w)) := image_dim J _
  change 2 * finrank 𝔽 ↥(A ⊔ B) ≤ _
  omega

namespace ExactRows
variable {J} {d : ℕ} {a v u : W} (h : ExactRows J f g T U d)
include h

theorem support_pair (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a))
    (hv : coefficient J (diff f a) v ≠ 0) (z : W) (hz : coefficient J (diff g u) z ≠ 0) :
    z ∈ polarImage J (U v) ⊔ polarImage J (U (u+v)) := by
  have n (w : W) (hw : coefficient J (diff f a) w ≠ 0) :
      coefficient J (diff g w) a ≠ 0 := by rwa [(h.matched ha hw).2]
  have nv := (support_add J h.cf hv u).mpr hu
  have e : v+(u+v) = u := by rw [add_comm u v,← add_assoc,ZModModule.add_self,zero_add]
  obtain ⟨w,nw,n'⟩ := sum_support J g (a := v) (b := u+v) (v := z) (by rwa [e])
  exact mem_sup.mpr ⟨_,in_coset J h.cg (n _ hv) nw,_,in_coset J h.cg n' (n _ nv),
    by rw [add_comm (a+w),add_assoc,← add_assoc a a,ZModModule.add_self,zero_add,add_assoc,
      ZModModule.add_self,add_zero]⟩

theorem pair_bound (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a))
    (nu : u ≠ 0) (hv : coefficient J (diff f a) v ≠ 0) :
    let r := finrank 𝔽 (LinearMap.range (U u))
    let m := finrank 𝔽 ↥(polarImage J (U v) ⊔ polarImage J (U (u+v)))
    r < m ∧ 2*m ≤ 2*d+r := by
  refine ⟨balanced_strict J h.cg (h.balanced ha hu nu) (h.support_pair ha hu hv),?_⟩
  have e := kernel_image_bound J h.cg v (u+v)
  have nv := (support_add J h.cf hv u).mpr hu
  rw [((mem_minima _ _ _).mp (h.matched ha hv).1).2,
    ((mem_minima _ _ _).mp (h.matched ha nv).1).2,
    show v+(u+v) = u by rw [add_comm u v,← add_assoc,ZModModule.add_self,zero_add],
    ← two_mul] at e
  exact e

theorem inside_rank (ha : a ∈ minima T d) (hu : u ∈ polarImage J (T a)) (nu : u ≠ 0) :
    d ≤ finrank 𝔽 (LinearMap.range (U u)) ∧ finrank 𝔽 (LinearMap.range (U u)) + 2 ≤ 2*d := by
  obtain ⟨v,hv⟩ := exists_entry J (diff f a)
  obtain ⟨l,r⟩ := h.pair_bound ha hu nu hv
  exact ⟨h.hi u nu,by omega⟩

end ExactRows

end Propagation
end CubicBentDuals
