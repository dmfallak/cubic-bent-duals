import CubicBentDuals.Isolation.RankCutoff

/-!
# Two independent directions of rank at least two span at least three output dimensions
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

def imagesOf (J : W ≃ₗ[𝔽] Dual 𝔽 W)
    (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (L : Submodule 𝔽 W) : Submodule 𝔽 W :=
  Submodule.span 𝔽 {z | ∃ u ∈ L, z ∈ polarImage J (T u)}

omit [Fintype W] in
theorem images_le {H L : Submodule 𝔽 W} :
    imagesOf J T L ≤ H ↔ ∀ u ∈ L, polarImage J (T u) ≤ H := by
  constructor
  · intro h u hu z hz
    exact h (Submodule.subset_span (show ∃ v ∈ L, z ∈ polarImage J (T v) from ⟨u,hu,hz⟩))
  intro h
  apply Submodule.span_le.mpr
  rintro z ⟨u,hu,hz⟩
  exact h u hu hz

theorem span_lower (J : W ≃ₗ[𝔽] Dual 𝔽 W) (cf : Cubic f T)
    (low : ∀ u ≠ 0, 2 ≤ finrank 𝔽 (LinearMap.range (T u))) {L : Submodule 𝔽 W}
    (large : 2 ≤ finrank 𝔽 L) : 3 ≤ finrank 𝔽 (imagesOf J T L) := by
  let H := imagesOf J T L
  have sub : ∀ u ∈ L, polarImage J (T u) ≤ H := images_le.mp le_rfl
  by_contra! bad
  change finrank 𝔽 H < 3 at bad
  have full (u : W) (hu : u ∈ L) (nu : u ≠ 0) : polarImage J (T u) = H := by
    apply eq_of_le_of_finrank_le (sub u hu)
    rw [image_dim]
    have := low u nu
    omega
  obtain ⟨b,hb,nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show L ≠ ⊥ by intro e; rw [e,finrank_bot] at large; omega)
  have nz : H ≠ ⊥ := by
    have a := low b nb
    rw [← image_dim J,full b hb nb] at a
    intro e
    rw [e,finrank_bot] at a
    omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨x,hx⟩ : ∃ x, J v x ≠ 0 := by
    by_contra! no
    exact nv (J.injective (by ext; simp [no]))
  let A := J.symm.toLinearMap.comp ((T.flip x).comp L.subtype)
  have rep (u : L) : J (A u) = T u x := J.apply_symm_apply _
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    change u = 0
    by_contra n
    have m : v ∈ polarImage J (T u) := (full _ u.property (fun e => n (Subtype.ext e))).ge hv
    obtain ⟨y,hy⟩ := (mem_polarImage J _ _).mp m
    apply hx
    rw [← hy,cf.symm,← rep,LinearMap.mem_ker.mp hu,map_zero]
    rfl
  have lt : LinearMap.range A < H := by
    apply lt_of_le_not_ge
    · rintro _ ⟨u,rfl⟩
      exact sub _ u.property ⟨x,rfl⟩
    intro h
    obtain ⟨u,rfl⟩ := h hv
    apply hx
    rw [rep,cf.flip,cf.symm,cf.diag]
    rfl
  have b := finrank_lt_finrank_of_lt lt
  rw [LinearMap.finrank_range_of_inj inj] at b
  omega

end Cutoff
end CubicBentDuals
