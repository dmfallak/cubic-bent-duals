import CubicBentDuals.Isolation.Shear

/-!
# Lifting the label rows to the ambient space

Pull the row back by a projection onto label representatives. Moving
off the representatives changes a direction by a child vector modulo
the radical of the ambient contraction. The polar of the relative sign
therefore agrees with the full-space polar.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]

variable (U : LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W)
  (R : W →ₗ[𝔽] W) (symm : ∀ x y, U x y = U y x)
  (span : ∀ w, ∃ t, U w = U (R w + i t))
include symm span

omit [Fintype V] [FiniteDimensional 𝔽 W] in
theorem mixed_project (w : W) : ∃ t, mixed U i w = mixed U i (R w + i t) := by
  obtain ⟨t,ht⟩ := span w
  refine ⟨t,?_⟩
  ext x
  change U (i x) w = U (i x) _
  rw [symm, ht, symm]

omit [Fintype V] [FiniteDimensional 𝔽 W] in
theorem fiber_project (s : W) : R s ∈ fullFiber U i ↔ s ∈ fullFiber U i := by
  let H := fullFiber U i
  have diff : s - R s ∈ H := by
    obtain ⟨t,ht⟩ := mixed_project U i R symm span s
    change mixed U i (s - R s) ∈ LinearMap.range (U.comp i i)
    rw [map_sub, ht, map_add, add_sub_cancel_left, ← child_map U i symm]
    exact ⟨t,rfl⟩
  constructor
  · intro h
    simpa using H.add_mem diff h
  · intro h
    exact (H.sub_mem_iff_right h).mp diff

omit symm span [Fintype V] [FiniteDimensional 𝔽 W] in
def polarKernel {H : Submodule 𝔽 W} (C : LinearMap.BilinForm 𝔽 H) : Submodule 𝔽 W :=
  (LinearMap.ker C).map H.subtype

theorem ambient_rows (Q : W → 𝔽) (quad : ∀ a b, Q (a+b) = Q a + Q b + Q 0 + U a b) :
    let H := fullFiber U i
    ∃ C P : LinearMap.BilinForm 𝔽 H, U.restrict H = C + P ∧
      finrank 𝔽 (LinearMap.range P) = finrank 𝔽 (LinearMap.range (U.comp i i)) ∧
      (∀ v, SignedFlat H C (fun w => (labelSum i Q v (R w) : ℝ) / Fintype.card V)) ∧
      LinearMap.range i ≤ polarKernel C ∧ LinearMap.ker U ≤ polarKernel C := by
  intro H
  obtain ⟨p,kill,dec,rank⟩ := polar_decomposition U i symm
  let l := H.subtype + i.comp p
  let r : H →ₗ[𝔽] H := (R.comp H.subtype).codRestrict H
    (fun s => (fiber_project U i R symm span s).mpr s.property)
  have drop (s t : H) : U (l (r s)) (l t) = U (l s) (l t) := by
    obtain ⟨x,hx⟩ := span s
    have e (a : H) : U (l a) (l t) = U a (l t) := by
      change U ((a:W) + i (p a)) (l t) = _
      rw [map_add, LinearMap.add_apply, symm (i _), kill, add_zero]
    rw [e, e, hx, map_add, LinearMap.add_apply (U (R s)) (U (i x)), symm (i _), kill, add_zero]
    rfl
  have incl (s : H) (h : ∀ t : H, U s (l t) = 0) : (s : W) ∈ polarKernel (U.comp l l) := by
    refine ⟨s,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext t
    change U ((s:W)+i (p s)) (l t) = 0
    rw [map_add,LinearMap.add_apply,h,symm (i _),kill,add_zero]
  have cover : LinearMap.range i ≤ polarKernel (U.comp l l) := by
    rintro _ ⟨x,rfl⟩
    have hx : i x ∈ H := by
      change mixed U i (i x) ∈ LinearMap.range (U.comp i i)
      exact ⟨x, LinearMap.congr_fun (child_map U i symm).symm x⟩
    exact incl ⟨i x,hx⟩ (fun t => (symm _ _).trans (kill t x))
  have rad : LinearMap.ker U ≤ polarKernel (U.comp l l) := by
    intro w hw
    have eq := LinearMap.mem_ker.mp hw
    have hw' : w ∈ H := by
      change mixed U i w ∈ LinearMap.range (U.comp i i)
      refine ⟨0,?_⟩
      ext t
      rw [map_zero]
      change 0 = U (i t) w
      rw [symm,eq]
      rfl
    exact incl ⟨w,hw'⟩ (fun t => LinearMap.congr_fun eq _)
  refine ⟨U.comp l l,_,dec,rank,?_,cover,rad⟩
  intro v y hn
  have ne (w : W) : (labelSum i Q v (R w) : ℝ) / Fintype.card V ≠ 0 ↔
      labelSum i Q v (R w) ≠ 0 := by simp
  have base := (ne y).mp hn
  obtain ⟨law,pol⟩ := sign_on_fiber U i Q quad symm p kill v (R y)
  let q := fun s : H => Q (R y + l (r s)) + Q (R y) + v (p (r s))
  have move (s : H) : labelSum i Q v (R (y+s)) = chi (q s) * labelSum i Q v (R y) := by
    rw [map_add]
    exact law (r s)
  refine ⟨fun s => (ne _).trans ⟨fun hs => ?_, fun hs => ?_⟩,q,?_,?_⟩
  · rw [map_add] at hs
    exact (fiber_project U i R symm span s).mp (same_label U i Q quad symm v _ base _ hs)
  · rw [move ⟨s,hs⟩]
    exact mul_ne_zero (by unfold chi; split <;> decide) base
  · intro s t
    unfold q
    rw [map_add r]
    refine (pol (r s) (r t)).trans ?_
    change U (l (r s)) (l (r t)) = U (l s) (l t)
    rw [drop, symm, drop, symm]
  · intro s
    dsimp only
    rw [move, Int.cast_mul, mul_div_assoc]

omit symm span
section
variable {Λ : Type*} [AddCommGroup Λ] [Module 𝔽 Λ] [Fintype Λ] [Fintype W]
  (j : Λ →ₗ[𝔽] W) (π : W →ₗ[𝔽] Λ) (section_eq : ∀ l, π (j l) = l)
include section_eq
omit [FiniteDimensional 𝔽 W]

/-- Pullback by the label projection preserves uniform averages. -/
theorem project_sum (f : Λ → ℝ) :
    (Fintype.card Λ : ℝ) * ∑ w, f (π w) = Fintype.card W * ∑ l, f l := by
  have e (l : Λ) : ∑ w, f (π w + l) = ∑ w, f (π w) := by
    simpa only [Equiv.coe_addRight, map_add, section_eq] using
      Equiv.sum_comp (Equiv.addRight (j l)) (fun w => f (π w))
  calc
    _ = ∑ l, ∑ w, f (π w + l) := by simp only [e,sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [show ∀ w, ∑ l, f (π w + l) = ∑ l, f l from
        fun w => Equiv.sum_comp (Equiv.addLeft (π w)) f]
      rw [sum_const, card_univ, nsmul_eq_mul]

theorem project_score (σ : Equiv.Perm W) (τ : Equiv.Perm Λ)
    (acts : ∀ w, π (σ w) = τ (π w)) (f g : Λ → ℝ)
    (good : 99/100 * ∑ l, f l ^ 2 < ∑ l, f l * g (τ l))
    (rev : ∑ l, g l ^ 2 ≤ ∑ l, f l ^ 2) :
    99/100 * ∑ w, f (π w) ^ 2 < ∑ w, f (π w) * g (π (σ w)) ∧
    ∑ w, g (π w) ^ 2 ≤ ∑ w, f (π w) ^ 2 := by
  have eq := project_sum j π section_eq
  have pos : 0 < (Fintype.card Λ : ℝ) := by positivity
  constructor
  · simp_rw [acts]
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [mul_left_comm, eq (fun l => f l ^ 2), eq (fun l => f l * g (τ l)), mul_left_comm]
    exact mul_lt_mul_of_pos_left good (by positivity)
  · apply le_of_mul_le_mul_left _ pos
    rw [eq (fun l => g l ^ 2), eq (fun l => f l ^ 2)]
    exact mul_le_mul_of_nonneg_left rev (by positivity)
end

end CubicBentDuals
