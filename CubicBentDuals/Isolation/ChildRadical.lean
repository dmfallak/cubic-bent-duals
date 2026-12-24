import CubicBentDuals.Isolation.ThreeSpace

/-!
# Zero radical after the nonlinear three-bit restriction
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

open Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {f g : W → 𝔽}
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {d : ℕ}

variable {H D Z X : Submodule 𝔽 W} (π : Z ≃ X)

omit [Fintype W] in
theorem subspace_supported (cf : Cubic f T) (cz : IsCompl Z (perp J D))
    (forward : ∀ (z : Z) (p : perp J D) (b : H), diff f b ((z:W)+p) = J b (π z)) :
    H ≤ supported J T D := by
  intro b hb
  rw [mem_supported]
  intro p hp
  have eq (x : W) : diff f b (x+p) = diff f b x := by
    obtain ⟨⟨z,r⟩,rfl⟩ := (Z.prodEquivOfIsCompl _ cz).surjective x
    change diff f b ((z:W)+r+p) = diff f b ((z:W)+r)
    rw [add_assoc]
    exact (forward z ⟨_,add_mem r.property hp⟩ ⟨b,hb⟩).trans (forward z r ⟨b,hb⟩).symm
  ext x
  change T b p x = 0
  rw [cf.symm,← second_diff _ _ (cf b) x p 0,zero_add,eq x,eq 0,
    ZModModule.add_self,zero_add,ZModModule.add_self]

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

/-- One side of the child radical assertion. The same argument applies
with the inverse permutation on the other side. -/
theorem child_radical (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (lo : ∀ b ≠ 0, 2 ≤ finrank 𝔽 (LinearMap.range (T b)))
    (hd : finrank 𝔽 H = 3) (dd : finrank 𝔽 D = 3) (cz : IsCompl Z (perp J D))
    (cx : IsCompl X (perp J H))
    (forward : ∀ (z : Z) (p : perp J D) (b : H), diff f b ((z:W)+p) = J b (π z))
    (K : V ≃ₗ[𝔽] Dual 𝔽 V) (ks : ∀ x y, K x y = K y x)
    (i k : V →ₗ[𝔽] W) (inc : ∀ t, i t ∈ perp J D)
    (cover : ∀ p ∈ perp J D, ∃ b ∈ H, ∃ t, p = b+i t) (sep : ∀ t, i t ∈ H → t = 0)
    (loss : ∀ z, pairedLoss K (child f i Z.subtype z) (child g k X.subtype (π z)) < 1/4) :
    radical T i = ⊥ := by
  have size : finrank 𝔽 Z = 3 := by
    have := dim_perp J D
    have := finrank_add_eq_of_isCompl cz
    omega
  have low : Floor (⇑π) 2 := by
    apply scalar_floor (J := J) cf lo cz cx
    intro z p b
    exact forward z p ⟨b,(double_perp js H).le b.property⟩
  have sub := subspace_supported π cf cz forward
  have kill (b : W) (hb : b ∈ H) (s : V) : T b (i s) = 0 :=
    (mem_supported _ _).mp (sub hb) _ (inc s)
  apply eq_bot_iff.mpr
  intro u hu
  apply sep
  apply (supported_eq cf js lo dd hd sub).le
  rw [mem_supported]
  intro p hp
  obtain ⟨b,hb,t,rfl⟩ := cover _ hp
  rw [map_add,cf.flip (i u) b,kill b hb,zero_add]
  ext y
  obtain ⟨⟨z,q⟩,rfl⟩ := (Z.prodEquivOfIsCompl _ cz).surjective y
  change T (i u) (i t) ((z:W)+q) = 0
  obtain ⟨w,hw,s,e⟩ := cover _ q.property
  have r : T (i u) (i t) (i s) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp hu) t) s
  have m : T (z:W) (i u) (i t) = 0 :=
    InverseFamily.mixed_zero K ks i k Z.subtype X.subtype cf cg π size low loss u hu z t
  rw [e,map_add,map_add,r,cf.symm (i u) _ z,cf.flip (i u) z,m,cf.symm (i u) _ w,
    cf.flip (i u) w,kill w hw]
  simp

/-- The residual space on one side of the split, in arbitrary coordinates. -/
structure Residual (J : W ≃ₗ[𝔽] Dual 𝔽 W) (H D : Submodule 𝔽 W) (i : V →ₗ[𝔽] W) : Prop where
  inc : ∀ t, i t ∈ perp J D
  cover : ∀ p ∈ perp J D, ∃ b ∈ H, ∃ t, p = b+i t
  sep : ∀ t, i t ∈ H → t = 0

theorem child_radicals (h : ExactRows J f g T U 2)
    (hd : finrank 𝔽 H = 3) (dd : finrank 𝔽 D = 3) (cz : IsCompl Z (perp J D))
    (cx : IsCompl X (perp J H))
    (forward : ∀ (z : Z) (p : perp J D) (b : H), diff f b ((z:W)+p) = J b (π z))
    (reverse : ∀ (t : X) (p : perp J H) (b : D), diff g b ((t:W)+p) = J b (π.symm t))
    (K : V ≃ₗ[𝔽] Dual 𝔽 V) (ks : ∀ x y, K x y = K y x)
    {i k : V →ₗ[𝔽] W} (src : Residual J H D i) (tgt : Residual J D H k)
    (loss : ∀ z, pairedLoss K (child f i Z.subtype z) (child g k X.subtype (π z)) < 1/4) :
    radical T i = ⊥ ∧ radical U k = ⊥ := by
  refine ⟨child_radical π h.cf h.cg h.js h.lo hd dd cz cx forward K ks i k src.inc
    src.cover src.sep loss, child_radical π.symm h.cg h.cf h.js h.hi dd hd cx cz reverse K ks
      k i tgt.inc tgt.cover tgt.sep ?_⟩
  intro t
  rw [pairedLoss_swap K ks]
  simpa only [π.apply_symm_apply] using loss (π.symm t)

end Cutoff
end CubicBentDuals
