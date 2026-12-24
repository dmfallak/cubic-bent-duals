import CubicBentDuals.Isolation.Exclusion
import CubicBentDuals.Isolation.RadicalSlopes

/-!
# A large minimum transports to the translated child

When the child has more than half the parent width, its radical would
give a direction with too small an ambient rank. After excluding that
radical the signed label argument forces at least two-thirds rank in
every nonzero child direction.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {V W Y : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Y] [Module 𝔽 Y]
  {i : V →ₗ[𝔽] W} {j : Y →ₗ[𝔽] W}
  {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

/-- Ordinary translation is the shear with no isotropic block. -/
def Chart.translated (C : Chart i j) (section_eq : ∀ y, C.π (j y) = y)
    (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (b : Y) :
    ShearData U i j (Equiv.addRight b) (finrank 𝔽 V) (Fin 0 → 𝔽) where
  π := C.π
  section_eq := section_eq
  span u w := ⟨C.p w,congrArg (U (i u)) (C.split w)⟩
  shear := {
    z := 0
    L := fun _ => 0
    b := j b
    B := fun _ => 0
    fixed := fun _ _ => rfl
    quad := by intro β a x y; rw [face_const,map_zero]; rfl }
  acts := by intro w; simp [Shear.perm,section_eq]
  X := 0
  independent := by
    intro v β h
    simp only [LinearMap.zero_apply,add_zero] at h
    exact ⟨C.inj (h.trans (map_zero i).symm),Subsingleton.elim _ _⟩
  component := by intro β; simp
  width := by simp

variable [Fintype V] [Fintype Y] [FiniteDimensional 𝔽 W]

theorem Cubic.large_image (h : Cubic F U) (C : Chart i j)
    (wide : finrank 𝔽 W < 2 * finrank 𝔽 V)
    (ambient : ∀ w ≠ 0, finrank 𝔽 V ≤ finrank 𝔽 (LinearMap.range (U w)))
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x) (b : Y)
    (budget : ∑ y, pairedLoss J (CubicBentDuals.child F i j y) (CubicBentDuals.child F i j (y+b)) <
      (Fintype.card Y:ℝ) / 32) : radical U i = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra nx
  have sl := h.radical_slopes i j J C js b ambient budget x hx
  have sub := h.kill_image i j C J x (fun y => (sl y).1)
  have lo := finrank_mono sub
  rw [LinearMap.finrank_range_of_inj C.inj] at lo
  have := ambient (i x) (fun e => nx (C.inj (e.trans (map_zero i).symm)))
  have := (U (i x)).finrank_range_add_finrank_ker
  omega

theorem Cubic.translated_growth (h : Cubic F U) (C : Chart i j)
    (proj : ∀ y, C.π (j y) = y)
    (wide : finrank 𝔽 W < 2 * finrank 𝔽 V) (ev : Even (finrank 𝔽 V))
    (ambient : ∀ w ≠ 0, finrank 𝔽 V ≤ finrank 𝔽 (LinearMap.range (U w)))
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x) (b : Y)
    (budget : ∑ y, pairedLoss J (CubicBentDuals.child F i j y) (CubicBentDuals.child F i j (y+b)) ≤
      1 / (2:ℝ)^12 * Fintype.card Y) (x : V) (nx : x ≠ 0) :
    2 * finrank 𝔽 V ≤ 3 * finrank 𝔽 (LinearMap.range (restrictThird U i x)) := by
  have rad := h.large_image C wide ambient J js b
    (budget.trans_lt (by linarith only [show 0 < (Fintype.card Y:ℝ) by positivity]))
  let r (u : V) := finrank 𝔽 (LinearMap.range (restrictThird U i u))
  obtain ⟨u,hu,least⟩ := exists_min_image (univ.erase 0) r ⟨x,mem_erase.mpr ⟨nx,mem_univ _⟩⟩
  have ne := (mem_erase.mp hu).1
  have pos : 0 < r u := by
    by_contra! zero
    have e : LinearMap.range (restrictThird U i u) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero zero)
    have hz : u ∈ radical U i := LinearMap.mem_ker.mpr (LinearMap.range_eq_bot.mp e)
    rw [rad] at hz
    exact ne hz
  obtain ⟨v,hv⟩ := (h.child i j 0).even_rank J u
  change r u = v+v at hv
  have bound (t : V) (ht : t ≠ 0) : r u ≤ r t := least t (mem_erase.mpr ⟨ht,mem_univ _⟩)
  change _ ≤ 3 * r x
  by_contra! short
  exact exclusion U i F h (finrank 𝔽 V) (r u) ev (by omega) (by have := bound x nx; omega)
    ambient bound ⟨u,ne,rfl⟩ J js j _ (C.translated proj U b) budget

end CubicBentDuals
