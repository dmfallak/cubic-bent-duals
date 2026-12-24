import CubicBentDuals.Isolation.TranslatedWidth

/-!
# A minimum check forces a nonzero ambient kernel direction

No assumption of exactness or inexactness is needed. The loss bound on
this single row suffices, irrespective of the global squared loss.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

theorem minimum_radical (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x)
    (a : W) (d : ℕ) (pos : 0 < d) (rank : finrank 𝔽 (LinearMap.range (T a)) = d)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (check : 1 - 2/2^30 ≤ rowCheck J f g a) :
    let L := polarImage J (T a)
    ∃ x ∈ L, x ≠ 0 ∧ L ≤ LinearMap.ker (U x) := by
  intro L
  have size : finrank 𝔽 L = d := (image_dim _ _).trans rank
  have ev : Even (finrank 𝔽 L) := by rw [size,← rank]; exact cf.even_rank J a
  have bound (x : W) (nx : x ≠ 0) : finrank 𝔽 L ≤ finrank 𝔽 (LinearMap.range (U x)) :=
    size.le.trans (ambient x nx)
  obtain ⟨Y,D,h,loss⟩ := slice_check cf cg J js a L rfl
  have budget := loss.trans (mul_le_mul_of_nonneg_right
    (show 2 * (1 - rowCheck J f g a) ≤ 4 / (2:ℝ)^30 by linarith only [check]) (by positivity))
  have ne : radical U L.subtype ≠ ⊥ := by
    intro zero
    have := positive_exclusion U L.subtype _ h _ ev bound D.K D.symm Y.subtype _
      (D.chart.translated D.proj U D.b) budget zero
    omega
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have sl := h.radical_slopes L.subtype Y.subtype D.K D.chart D.symm D.b bound
    (budget.trans_lt (by linarith only [show 0 < (Fintype.card Y:ℝ) by positivity])) x hx
  refine ⟨x,x.property,fun e => nx (Subtype.ext e),?_⟩
  have kill := h.kill_image L.subtype Y.subtype D.chart D.K x (fun y => (sl y).1)
  rwa [range_subtype] at kill

theorem half_width (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x)
    (a : W) (d : ℕ) (rank : finrank 𝔽 (LinearMap.range (T a)) = d)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (near : pairedLoss J f g ≤ 1/2^30) : 2*d ≤ finrank 𝔽 W := by
  by_cases pos : 0 < d
  · have lo : 1 - 2 * pairedLoss J f g ≤ rowCheck J f g a := paired_check J f g js a
    obtain ⟨x,_,nx,sub⟩ := minimum_radical cf cg J js a d pos rank ambient
      (by linarith only [lo,near])
    have le := finrank_mono sub
    rw [image_dim,rank] at le
    have := ambient x nx
    have := (U x).finrank_range_add_finrank_ker
    omega
  omega

end CubicBentDuals
