import CubicBentDuals.Isolation.Cubes

/-!
# Comparing quadratic signs on one flat under a shear

The rank margin is needed twice. Differences in the vertical directions
eliminate the vertical block of the second polar. Comparing two parallel
squares inside cosets of the mixed block's kernel eliminates that block too.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V Z : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup Z] [Module 𝔽 Z] [FiniteDimensional 𝔽 Z]

omit [FiniteDimensional 𝔽 Z] in
/-- A high-rank component is still visible on every subspace of
codimension at most dim Z. -/
theorem detect (B : Dual 𝔽 Z → LinearMap.BilinForm 𝔽 V)
    (high : ∀ β ≠ 0, 2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range (B β)))
    (K : Submodule 𝔽 V) (small : finrank 𝔽 V ≤ finrank 𝔽 K + finrank 𝔽 Z)
    (β : Dual 𝔽 Z) (vanish : ∀ x y : K, B β x y = 0) : β = 0 := by
  by_contra hn
  have bound := high β hn
  have zero : (B β).restrict K = 0 := by ext x y; exact vanish x y
  have le := LabelRank.restore (B β) K
  rw [zero, LinearMap.range_zero, finrank_bot] at le
  omega

variable (A : Finset V) (dense : 7 * Fintype.card V < 8 * A.card)
  (z : Z →ₗ[𝔽] V) (L : V → Z) (B : Dual 𝔽 Z → LinearMap.BilinForm 𝔽 V)
  (fixed : ∀ s t, L (s+z t) = L s)
  (quad : ∀ β a x y, β (face L a x y) = B β x y)
  (high : ∀ β ≠ 0, 2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range (B β)))
  {q q' : V → 𝔽} {C C' : LinearMap.BilinForm 𝔽 V}
  (h : Polar q C) (h' : Polar q' C')
  (agree : ∀ s ∈ A, q s = q' (s + z (L s)))
include dense fixed quad high h h' agree

omit [FiniteDimensional 𝔽 Z] in
theorem shear_vertical (u t : Z) : C' (z u) (z t) = 0 := by
  let β : Dual 𝔽 Z := (C'.flip (z t)).comp z
  let f := C.flip (z t) + C'.flip (z t)
  let c := q (z t) + q' (z t)
  have pair (s : V) (hs : s ∈ A) (ht : s+z t ∈ A) : β (L s) = f s + c := by
    have eq := agree _ ht
    rw [fixed, add_right_comm s, h.add, h'.add, agree _ hs, map_add C',
      LinearMap.add_apply] at eq
    change C' (z (L s)) (z t) = C s (z t) + C' s (z t) + (q (z t) + q' (z t))
    linear_combination -eq - ZModModule.add_self (q' (z t)) - ZModModule.add_self (C' s (z t))
  have zero : β = 0 := by
    apply detect B high ⊤ (by simp)
    intro x y
    obtain ⟨a,ha,hb⟩ := cube A dense (x : V) (y : V) (z t)
    have inside : Inside (A.filter fun s => s + z t ∈ A) a (x : V) (y : V) := by
      refine ⟨mem_filter.mpr ⟨ha.1, hb.1⟩, mem_filter.mpr ⟨ha.2.1, ?_⟩,
        mem_filter.mpr ⟨ha.2.2.1, ?_⟩, mem_filter.mpr ⟨ha.2.2.2, ?_⟩⟩
      · rw [add_right_comm]; exact hb.2.1
      · rw [add_right_comm]; exact hb.2.2.1
      · rw [add_right_comm (a+_) _ (z t), add_right_comm a _ (z t)]; exact hb.2.2.2
    have e := inside.congr (fun s => β (L s)) (fun s => f s + c)
      (fun s hs => pair s (mem_filter.mp hs).1 (mem_filter.mp hs).2)
    rwa [face_map, quad, face_affine] at e
  exact LinearMap.congr_fun zero u

/-- On a flat, agreement on more than seven eighths of the points
forces the polar correction to be a single component of the shear. -/
theorem shear_polars : ∃ β, C + C' = B β := by
  let l : Dual 𝔽 Z := {
    toFun := fun t => q' (z t)
    map_add' := by
      intro u t
      rw [map_add, h'.add, shear_vertical A dense z L B fixed quad high h h' agree, add_zero]
    map_smul' := by
      intro c t
      rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) c with rfl | rfl <;> simp [h'.zero] }
  let M : V →ₗ[𝔽] Dual 𝔽 Z := z.dualMap.comp C'
  have point (s : V) (hs : s ∈ A) : q s + q' s = (l + M s) (L s) := by
    rw [agree s hs, h'.add, add_comm _ (q' s), ← add_assoc, ← add_assoc,
      ZModModule.add_self, zero_add]
    rfl
  let K := LinearMap.ker M
  have square (x y a : V) (hx : M x = 0) (hy : M y = 0) (ha : Inside A a x y) :
      C x y + C' x y = (l + M a) (face L 0 x y) := by
    have same : Inside (A.filter fun s => M s = M a) a x y := by
      simp only [Inside, mem_filter, map_add, hx, hy, add_zero, and_true]
      exact ha
    have e := same.congr (fun s => q s + q' s) (fun s => (l + M a) (L s))
      (fun s hs => by rw [point s (mem_filter.mp hs).1, (mem_filter.mp hs).2])
    rw [face_add, h.square, h'.square, face_map, quad] at e
    rwa [quad]
  have zero (w : V) : M w = 0 := by
    have small := Submodule.finrank_le (LinearMap.range M)
    rw [Subspace.dual_finrank_eq] at small
    have rank := M.finrank_range_add_finrank_ker
    apply detect B high K (by unfold K; omega)
    intro x y
    obtain ⟨a,ha,hb⟩ := cube A dense (x : V) (y : V) w
    have e := (square x y a x.property y.property ha).symm.trans
      (square x y (a+w) x.property y.property hb)
    rw [map_add M, ← add_assoc, LinearMap.add_apply (l + M a) (M w)] at e
    rw [← quad _ 0]
    exact (add_left_cancel ((add_zero _).trans e)).symm
  refine ⟨l, ?_⟩
  ext x y
  obtain ⟨a,ha,_⟩ := cube A dense x y 0
  rw [LinearMap.add_apply, LinearMap.add_apply, square x y a (zero _) (zero _) ha,
    zero, add_zero, quad]

end CubicBentDuals
