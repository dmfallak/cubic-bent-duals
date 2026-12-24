import CubicBentDuals.Isolation.GoodScores

/-!
# From the shear coordinates of (1) to corrected restrictions

The label permutation lifts to W. The polar of each scalar component
of its shift is a contraction in X. The child and X are independent.
The only projection condition on a child contraction is equality modulo
a child vector and the radical, as in the decomposition W = Y + X + Z + E.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Λ Z : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
  [AddCommGroup Λ] [Module 𝔽 Λ] [AddCommGroup Z] [Module 𝔽 Z]

/-- Coordinate data from the labeled descent, before any score comparison. -/
structure ShearData (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W)
    (j : Λ →ₗ[𝔽] W) (τ : Equiv.Perm Λ) (d : ℕ) (Z : Type*) [AddCommGroup Z] [Module 𝔽 Z]
    where
  π : W →ₗ[𝔽] Λ
  section_eq : ∀ l, π (j l) = l
  span : ∀ u w, ∃ t, U (i u) w = U (i u) (j (π w) + i t)
  shear : Shear W Z
  acts : ∀ w, π (shear.perm w) = τ (π w)
  X : Dual 𝔽 Z →ₗ[𝔽] W
  independent : ∀ s β, i s + X β = 0 → s = 0 ∧ β = 0
  component : ∀ β, shear.B β = U (X β)
  width : d = finrank 𝔽 V + 2 * finrank 𝔽 Z

namespace ShearData
variable {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {i : V →ₗ[𝔽] W}
  {j : Λ →ₗ[𝔽] W} {τ : Equiv.Perm Λ} {d : ℕ} (D : ShearData U i j τ d Z)

include D in
theorem cover (symm : ∀ a x y, U a x y = U a y x) (u : V) (w : W) :
    ∃ a t, mixed (U (i u)) i w = mixed (U (i u)) i (j a + i t) :=
  ⟨D.π w, mixed_project _ _ (j.comp D.π) (symm _) (D.span u) w⟩

variable [Fintype V] [Fintype W] [Fintype Λ] [FiniteDimensional 𝔽 Z]

omit [Fintype V] [Fintype Λ] [FiniteDimensional 𝔽 Z] in
/-- A rank bound on the full fiber, from the ambient estimate. -/
theorem margin (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (H : Submodule 𝔽 W) (m r : ℕ) (half : 2*m ≤ finrank 𝔽 V) (pos : 0 < r)
    (codim : finrank 𝔽 H + m = finrank 𝔽 W + r) (β : Dual 𝔽 Z) (nz : β ≠ 0) :
    2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range ((D.shear.B β).restrict H)) := by
  have ne : D.X β ≠ 0 := fun h => nz (D.independent 0 β (by simp [h])).2
  rw [D.component]
  have := ambient _ ne
  have cost := LabelRank.restore (U (D.X β)) H
  have width := D.width
  omega

omit [Fintype V] in
/-- If 2m ≤ e, the forward and reverse
fiber directions coincide and their polar difference comes from X.
The score is written relative to the forward squared norm, which is
the number of labels times 2^(-m) on the forward support. -/
theorem lemma204 (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (m r : ℕ) (half : 2*m ≤ finrank 𝔽 V) (pos : 0 < r)
    {H K : Submodule 𝔽 W} {C : LinearMap.BilinForm 𝔽 H} {C' : LinearMap.BilinForm 𝔽 K}
    (codim : finrank 𝔽 H + m = finrank 𝔽 W + r)
    (f g : Λ → ℝ) (left : SignedFlat H C (fun w => f (D.π w)))
    (right : SignedFlat K C' (fun w => g (D.π w)))
    (good : 99/100 * ∑ l, f l ^ 2 < ∑ l, f l * g (τ l))
    (rev : ∑ l, g l ^ 2 ≤ ∑ l, f l ^ 2) :
    ∃ e : H = K, ∃ x ∈ LinearMap.range D.X,
      C + (e.symm ▸ C' : LinearMap.BilinForm 𝔽 H) = (U x).restrict H := by
  obtain ⟨score,le⟩ := project_score j D.π D.section_eq D.shear.perm τ D.acts f g good rev
  obtain ⟨e,β,eq⟩ := compare_flats D.shear left right score le (D.margin ambient H m r half pos codim)
  exact ⟨e,D.X β,⟨β,rfl⟩,by rw [← D.component]; exact eq⟩

omit [Fintype V] [Fintype Λ] [Fintype W] [FiniteDimensional 𝔽 Z] in
/-- Correct a good reverse contraction to the fixed forward polar C.
The two codimension formulas have the same m by good_energy. -/
theorem correct (v : V) (m r : ℕ)
    {H K : Submodule 𝔽 W} {C : LinearMap.BilinForm 𝔽 H} {C' P' : LinearMap.BilinForm 𝔽 K}
    (codim : finrank 𝔽 H + m = finrank 𝔽 W + r)
    (codim' : finrank 𝔽 K + m = finrank 𝔽 W + finrank 𝔽 (LinearMap.range P'))
    (dec : (U (i v)).restrict K = C' + P')
    (comparison : ∃ e : H = K, ∃ x ∈ LinearMap.range D.X,
      C + (e.symm ▸ C' : LinearMap.BilinForm 𝔽 H) = (U x).restrict H) :
    ∃ (β : Dual 𝔽 Z) (P : LinearMap.BilinForm 𝔽 H),
      finrank 𝔽 (LinearMap.range P) = r ∧ (U (i v + D.X β)).restrict H = C + P := by
  obtain ⟨e,_,⟨β,rfl⟩,eq⟩ := comparison
  subst K
  change C + C' = (U (D.X β)).restrict H at eq
  refine ⟨β,P',by omega,?_⟩
  rw [map_add]
  change (U (i v)).restrict H + (U (D.X β)).restrict H = _
  rw [dec, ← eq, add_comm (C' + P'), add_assoc C, ← add_assoc C',
    ZModModule.add_self C', zero_add]

end ShearData
end CubicBentDuals
