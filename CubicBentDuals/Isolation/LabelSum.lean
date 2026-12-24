import CubicBentDuals.Isolation.Lift

/-!
# The label-fiber identities

Write a derivative as a single quadratic Q on ambient words. A coset of
the child is represented by any y in the ambient space. Extra coordinates
which leave the row unchanged may be included. Sums are unnormalized.
-/

namespace CubicBentDuals
open Finset Module Submodule
local notation "𝔽" => ZMod 2

def chi (b : 𝔽) : ℤ := if b = 0 then 1 else -1

theorem chi_add (a b : 𝔽) : chi (a+b) = chi a * chi b := by
  revert a b
  decide

variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]

def labelSum (i : V →ₗ[𝔽] W) (Q : W → 𝔽) (v : Dual 𝔽 V) (y : W) : ℤ :=
  ∑ t, chi (Q (y+i t) + v t)

variable (U : LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W) (Q : W → 𝔽)
  (quad : ∀ a b, Q (a+b) = Q a + Q b + Q 0 + U a b)
include quad

omit [Fintype V] [FiniteDimensional 𝔽 W] in
theorem second_diff (a b y : W) :
    Q (y+a+b) + Q (y+a) + Q (y+b) + Q y = U a b := by
  rw [quad (y+a), quad y b, map_add, LinearMap.add_apply]
  have eq (w x z t r : 𝔽) : w+x+z+(t+r)+w+(Q y+x+z+t)+Q y = r := by
    linear_combination ZModModule.add_self w + ZModModule.add_self x +
      ZModModule.add_self z + ZModModule.add_self t + ZModModule.add_self (Q y)
  exact eq _ _ _ _ _

omit [FiniteDimensional 𝔽 W] in
theorem move_both (v : Dual 𝔽 V) (y z : W) :
    labelSum i Q (v + mixed U i z) (y+z) =
      chi (Q (y+z)+Q y) * labelSum i Q v y := by
  rw [labelSum, labelSum, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← chi_add, add_right_comm y z, LinearMap.add_apply]
  congr 1
  change Q (y+i t+z) + (v t + U (i t) z) = _
  have h := second_diff U Q quad (i t) z y
  rw [← h]
  linear_combination ZModModule.add_self (Q (y+i t+z))

omit quad [FiniteDimensional 𝔽 W] in
theorem move_child (v : Dual 𝔽 V) (y : W) (x : V) :
    labelSum i Q v (y+i x) = chi (v x) * labelSum i Q v y := by
  unfold labelSum
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun t => chi (Q (y+i t) + v t)), mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [Equiv.coe_addLeft, map_add, ← add_assoc, ← chi_add]
  congr 1
  rw [add_right_comm (v x), ZModModule.add_self, zero_add]

omit [FiniteDimensional 𝔽 W] in
theorem radical_value (v : Dual 𝔽 V) (y : W) (nonzero : labelSum i Q v y ≠ 0)
    (x : V) (ker : (U.comp i i) x = 0) (symm : ∀ a b, U a b = U b a) :
    Q (y+i x) + Q y = v x := by
  have zero : mixed U i (i x) = 0 := by
    rw [← LinearMap.comp_apply, child_map U i symm, ker]
  have h := move_both U i Q quad v y (i x)
  rw [zero, add_zero, move_child] at h
  have e := mul_right_cancel₀ nonzero h
  exact (show ∀ a b, chi b = chi a → a = b by decide) _ _ e

omit [FiniteDimensional 𝔽 W] in
theorem same_label (symm : ∀ a b, U a b = U b a)
    (v : Dual 𝔽 V) (y : W) (nonzero : labelSum i Q v y ≠ 0) (s : W)
    (also : labelSum i Q v (y+s) ≠ 0) : s ∈ fullFiber U i := by
  have range : LinearMap.range (U.comp i i) =
      (LinearMap.ker (U.comp i i)).dualAnnihilator := by
    have eq : mixed (U.comp i i) LinearMap.id = U.comp i i := by
      ext a b
      exact symm (i b) (i a)
    have h := mixed_range (U.comp i i) LinearMap.id
    rw [eq] at h
    exact h
  rw [fullFiber, mem_comap, range, mem_dualAnnihilator]
  intro x hx
  change U (i x) s = 0
  rw [symm, ← second_diff U Q quad s (i x) y]
  have e := radical_value U i Q quad v y nonzero x hx symm
  have b := radical_value U i Q quad v (y+s) also x hx symm
  rw [add_assoc (Q (y+s+i x) + _), b, e, ZModModule.add_self]


theorem allowed_frequencies (symm : ∀ a b, U a b = U b a)
    (v : Dual 𝔽 V) (y : W) (nonzero : labelSum i Q v y ≠ 0) (w : Dual 𝔽 V) :
    (∃ z, labelSum i Q w z ≠ 0) ↔ w+v ∈ ((LinearMap.ker U).comap i).dualAnnihilator := by
  constructor
  · rintro ⟨z,hz⟩
    rw [mem_dualAnnihilator]
    intro x hx
    change U (i x) = 0 at hx
    have ker : (U.comp i i) x = 0 := by
      ext t
      rw [LinearMap.BilinForm.comp_apply, hx]
      rfl
    rw [LinearMap.add_apply, ← radical_value U i Q quad w z hz x ker symm,
      ← radical_value U i Q quad v y nonzero x ker symm, quad z, quad y, symm z (i x),
      symm y (i x), hx]
    change _ + (0:𝔽) + _ + (_ + (0:𝔽) + _) = _
    linear_combination ZModModule.add_self (Q z) + ZModModule.add_self (Q (i x)) +
      ZModModule.add_self (Q 0) + ZModModule.add_self (Q y)
  · rw [← mixed_range]
    rintro ⟨z,hz⟩
    refine ⟨y+z, ?_⟩
    have h := move_both U i Q quad v y z
    rw [hz, add_left_comm, ZModModule.add_self, add_zero] at h
    rw [h]
    exact mul_ne_zero (by unfold chi; split <;> decide) nonzero

omit [FiniteDimensional 𝔽 W] in
theorem sign_on_fiber (symm : ∀ a b, U a b = U b a)
    (p : fullFiber U i →ₗ[𝔽] V)
    (kill : ∀ s x, U (s + i (p s)) (i x) = 0)
    (v : Dual 𝔽 V) (y : W) :
    let l := (fullFiber U i).subtype + i.comp p
    let q := fun s => Q (y + l s) + Q y + v (p s)
    (∀ s : fullFiber U i, labelSum i Q v (y+s) = chi (q s) * labelSum i Q v y) ∧
    ∀ s t, q (s+t) + q s + q t = U (l s) (l t) := by
  intro l q
  constructor
  · intro s
    have e : mixed U i (l s) = 0 := by
      ext x
      change U (i x) (l s) = 0
      rw [symm]
      exact kill s x
    have eq := move_both U i Q quad v y (l s)
    rw [e, add_zero, show y+l s = y+s+i (p s) from (add_assoc _ _ _).symm, move_child] at eq
    unfold q
    rw [chi_add, mul_comm (chi (Q _ + Q _)), mul_assoc,
      show y+l s = y+s+i (p s) from (add_assoc _ _ _).symm, ← eq, ← mul_assoc,
      show chi (v (p s)) * chi (v (p s)) = 1 by rw [← chi_add, ZModModule.add_self]; rfl,
      one_mul]
  · intro s t
    unfold q
    rw [map_add, map_add p, map_add v, ← add_assoc y, ← second_diff U Q quad (l s) (l t) y]
    linear_combination ZModModule.add_self (Q y) + ZModModule.add_self (v (p s)) +
      ZModModule.add_self (v (p t))

/-- A single rank-r remainder works for every frequency and every
base label. Each nonempty label fiber is an entire coset of H. -/
theorem label_polar (symm : ∀ a b, U a b = U b a) :
    let H := fullFiber U i
    ∃ P : LinearMap.BilinForm 𝔽 H,
      finrank 𝔽 (LinearMap.range P) = finrank 𝔽 (LinearMap.range (U.comp i i)) ∧
      ∀ v y, labelSum i Q v y ≠ 0 →
        (∀ s, labelSum i Q v (y+s) ≠ 0 ↔ s ∈ H) ∧
        ∃ q : H → 𝔽, (∀ s : H, labelSum i Q v (y+s) = chi (q s) * labelSum i Q v y) ∧
          ∀ s t, q (s+t) + q s + q t + P s t = U s t := by
  intro H
  obtain ⟨p,kill,eq,rank⟩ := polar_decomposition U i symm
  refine ⟨_,rank,fun v y hn => ?_⟩
  obtain ⟨law,pol⟩ := sign_on_fiber U i Q quad symm p kill v y
  refine ⟨fun s => ⟨same_label U i Q quad symm v y hn s, fun hs => ?_⟩,
    (fun s => Q (y + (H.subtype + i.comp p) s) + Q y + v (p s)), law, ?_⟩
  · rw [law ⟨s,hs⟩]
    exact mul_ne_zero (by unfold chi; split <;> decide) hn
  · intro s t
    refine (congrArg (· + (U.comp i i) (p s) (p t)) (pol s t)).trans ?_
    exact (LinearMap.congr_fun (LinearMap.congr_fun eq s) t).symm

end CubicBentDuals
