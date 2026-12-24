import CubicBentDuals.Isolation.ChildSlopes

/-!
# The directions supported on a three-space have dimension at most three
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

theorem three_cap (cf : Cubic f T) (low : ∀ b ≠ 0, 2 ≤ finrank 𝔽 (LinearMap.range (T b)))
    {H D : Submodule 𝔽 W} (size : finrank 𝔽 D = 3) (sub : imagesOf J T H ≤ D) :
    finrank 𝔽 H ≤ 3 := by
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show D ≠ ⊥ by intro e; rw [e,finrank_bot] at size; omega)
  obtain ⟨x,hx⟩ : ∃ x, J v x ≠ 0 := by
    by_contra! no
    exact nv (J.injective (by ext; simp [no]))
  let K := D ⊓ LinearMap.ker (J.toLinearMap.flip x)
  have lt : K < D := lt_of_le_not_ge inf_le_left fun e => hx (e hv).2
  have k := finrank_lt_finrank_of_lt lt
  let A := J.symm.toLinearMap.comp ((T.flip x).comp H.subtype)
  have rep (u : H) : J (A u) = T u x := J.apply_symm_apply _
  have cap : LinearMap.range A ≤ K := by
    rintro _ ⟨u,rfl⟩
    refine ⟨images_le.mp sub _ u.property ⟨x,rfl⟩,?_⟩
    change J (A u) x = 0
    rw [rep,cf.flip,cf.symm,cf.diag]
    rfl
  have kill : imagesOf J T ((LinearMap.ker A).map H.subtype) ≤ K := by
    apply images_le.mpr
    rintro _ ⟨u,hu,rfl⟩ y hy
    refine ⟨images_le.mp sub _ u.property hy,?_⟩
    obtain ⟨z,rfl⟩ := hy
    change J (J.symm (T u z)) x = 0
    rw [J.apply_symm_apply,cf.symm,← rep,LinearMap.mem_ker.mp hu,map_zero]
    rfl
  have l := finrank_mono cap
  have m := finrank_mono kill
  have n := A.finrank_range_add_finrank_ker
  by_contra! bad
  have r := span_lower J cf low (L := (LinearMap.ker A).map H.subtype)
    (by rw [finrank_map_subtype_eq]; omega)
  omega

def supported (J : W ≃ₗ[𝔽] Dual 𝔽 W) (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W)
    (D : Submodule 𝔽 W) := ⨅ p : perp J D, LinearMap.ker (T.flip p)

omit [Fintype W] in
theorem mem_supported (D : Submodule 𝔽 W) (v : W) :
    v ∈ supported J T D ↔ ∀ p ∈ perp J D, T v p = 0 := by
  rw [supported,Submodule.mem_iInf]
  exact ⟨fun h p hp => h ⟨p,hp⟩,fun h p => h _ p.property⟩

theorem supported_eq (cf : Cubic f T) (js : ∀ x y, J x y = J y x)
    (low : ∀ b ≠ 0, 2 ≤ finrank 𝔽 (LinearMap.range (T b)))
    {H D : Submodule 𝔽 W} (size : finrank 𝔽 D = 3) (hd : finrank 𝔽 H = 3)
    (sub : H ≤ supported J T D) : supported J T D = H := by
  have cap : imagesOf J T (supported J T D) ≤ D := by
    apply images_le.mpr
    intro u hu
    have h : perp J D ≤ perp J (polarImage J (T u)) := by
      rw [perp_image J cf js]
      exact fun p hp => (mem_supported _ _).mp hu p hp
    have e := perp_anti J h
    rw [double_perp js,double_perp js] at e
    exact e
  exact (eq_of_le_of_finrank_le sub ((three_cap cf low size cap).trans_eq hd.symm)).symm

end Cutoff
end CubicBentDuals
