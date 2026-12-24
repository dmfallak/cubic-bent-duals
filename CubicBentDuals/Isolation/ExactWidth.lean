import CubicBentDuals.Isolation.ImageSlice
import CubicBentDuals.Isolation.DominantCell

/-!
# Above half width every minimum check is inexact

An exact check has zero loss on every translated slice. The common
child tensor has minimum at least two-thirds of the new width, so
the same obstruction would occur at a smaller positive width.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

universe u
variable {W : Type u} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

private theorem descend_exact (n : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    {T U : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V} {f g : V → 𝔽},
    Cubic f T → Cubic g U →
    ∀ (J : V ≃ₗ[𝔽] Dual 𝔽 V), (∀ x y, J x y = J y x) →
    ∀ a ≠ 0, finrank 𝔽 V = n →
      n < 2 * finrank 𝔽 (LinearMap.range (T a)) →
      (∀ v ≠ 0, finrank 𝔽 (LinearMap.range (T a)) ≤ finrank 𝔽 (LinearMap.range (U v))) →
      rowCheck J f g a < 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ T U f g cf cg J js a na dim wide ambient
    by_contra! exactRow
    let L := polarImage J (T a)
    have size : finrank 𝔽 L = finrank 𝔽 (LinearMap.range (T a)) := image_dim _ _
    have smaller : finrank 𝔽 L < n := by
      have ne : LinearMap.ker (T a) ≠ ⊥ := by
        intro e
        have h := LinearMap.mem_ker.mpr (cf.diag a)
        rw [e] at h
        exact na h
      have := mt Submodule.finrank_eq_zero.mp ne
      have := (T a).finrank_range_add_finrank_ker
      omega
    obtain ⟨Y,D,ch,loss⟩ := slice_check cf cg J js a L rfl
    let G := child (D.corrected g) L.subtype Y.subtype
    have zero : (∑ y, pairedLoss D.K (G y) (G (y+D.b))) ≤ 0 :=
      loss.trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr exactRow)) (by positivity))
    have head : pairedLoss D.K (G 0) (G (0+D.b)) ≤ 0 :=
      (single_le_sum (f := fun y => pairedLoss D.K (G y) (G (y+D.b)))
        (fun _ _ => pairedLoss_nonneg _ _ _) (mem_univ 0)).trans zero
    let S := restrictThird U L.subtype
    have all (v : L) (nv : v ≠ 0) : 2 * finrank 𝔽 L ≤ 3 * finrank 𝔽 (LinearMap.range (S v)) :=
      ch.translated_growth D.chart D.proj (by omega) (size.symm ▸ cf.even_rank J a)
        (fun w nw => size.le.trans (ambient w nw)) D.K D.symm D.b
        (zero.trans (by positivity)) v nv
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := 𝔽) (by omega)
    obtain ⟨x,nx⟩ := exists_ne (0:L)
    obtain ⟨v,hv,least⟩ := exists_min_image (univ.erase (0:L))
      (fun t => finrank 𝔽 (LinearMap.range (S t))) ⟨x,mem_erase.mpr ⟨nx,mem_univ _⟩⟩
    have nv := (mem_erase.mp hv).1
    have more : finrank 𝔽 L < 2 * finrank 𝔽 (LinearMap.range (S v)) := by
      have := all v nv
      omega
    have bad := ih _ smaller (ch.child L.subtype Y.subtype 0)
      (ch.child L.subtype Y.subtype (0+D.b)) D.K D.symm v nv rfl more
      (fun t nt => least _ (mem_erase.mpr ⟨nt,mem_univ _⟩))
    have bound : 1 - 2 * pairedLoss D.K (G 0) (G (0+D.b)) ≤ rowCheck D.K (G 0) (G (0+D.b)) v :=
      paired_check D.K _ _ D.symm v
    exact (not_lt_of_ge ((show 1 ≤ 1 - 2 * pairedLoss D.K (G 0) (G (0+D.b)) by
      linarith only [head]).trans bound)) bad

theorem inexact_wide (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x) (a : W) (na : a ≠ 0)
    (wide : finrank 𝔽 W < 2 * finrank 𝔽 (LinearMap.range (T a)))
    (ambient : ∀ v ≠ 0, finrank 𝔽 (LinearMap.range (T a)) ≤ finrank 𝔽 (LinearMap.range (U v))) :
    rowCheck J f g a < 1 := descend_exact _ cf cg J js a na rfl wide ambient

end CubicBentDuals
