import CubicBentDuals.Isolation.Doubled

/-!
# Signed checks and exact concentration

This module reduces both claims to isolation on actual phase lists.
UnitIsolation.lean supplies the proof and exports the unconditional results.
There is no restriction on the unshifted correlation.
-/

namespace CubicBentDuals
open Finset

/-- The isolation property, proved by `unit_isolation`. -/
def UnitIsolation : Prop :=
  ∀ {n : ℕ} (f g : Phase n),
    1 - (walshCorrelation f g)^2 ≤ 1/(2:ℝ)^30 →
      |(walshCorrelation f g)| = 1

variable {n : ℕ}

theorem check_gap (iso : UnitIsolation) (f g : Phase n) (u : Basis n) :
    check f g u = 1 ∨ check f g u = -1 ∨ 1 - (check f g u)^2 > 1/(2:ℝ)^30 := by
  by_cases h : 1 - (check f g u)^2 ≤ 1/(2:ℝ)^30
  · obtain ⟨a,b,eq⟩ := check_as_pair f g u
    rw [eq] at h ⊢
    have val := iso a b h
    rcases le_total 0 (walshCorrelation a b) with hp | hp
    · exact Or.inl ((abs_of_nonneg hp).symm.trans val)
    · rw [abs_of_nonpos hp] at val
      exact Or.inr (Or.inl (by linarith))
  exact Or.inr (Or.inr (lt_of_not_ge h))

/-- Exact mass on the wrong side of a parity equation. -/
theorem parity_mass (f g : Phase n) (u : Basis n) (b : Bool) :
    (sign b : ℝ) * check f g u =
      1 - 2 * ∑ c : Basis n with dotB u c ≠ b, weight f g c := by
  rw [check, mul_sum, ← weight_total f g, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  cases b <;> cases dotB u c <;> norm_num [sign] <;> ring

/-- A set known to satisfy a parity bounds all violations, including
violations outside the known set. -/
theorem violations (f g : Phase n) (u : Basis n) (b : Bool) (S : Finset (Basis n))
    (good : ∀ c ∈ S, dotB u c = b) :
    ∑ c : Basis n with dotB u c ≠ b, weight f g c ≤ 1 - ∑ c ∈ S, weight f g c := by
  have disj : Disjoint (univ.filter fun c => dotB u c ≠ b) S :=
    Finset.disjoint_left.mpr fun c hc h => (mem_filter.mp hc).2 (good c h)
  rw [le_sub_iff_add_le, ← sum_union disj, ← weight_total f g]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => weight_nonneg f g c)

/-- Signed row lower bound before any rank argument. -/
theorem check_lower (f g : Phase n) (u : Basis n) :
    1 - 2 * (1 - (walshCorrelation f g)^2) ≤ check f g u := by
  have v := violations f g u false {zeroVec n} (by simp [dotB_zero_right])
  rw [sum_singleton, weight_zero] at v
  have h := parity_mass f g u false
  norm_num [sign] at h v
  linarith

/-- The known set may be any subset. Every affine equation holding on
it extends to the whole support, provided its mass is sufficiently high. -/
theorem extend_parity (iso : UnitIsolation) (f g : Phase n) (S : Finset (Basis n))
    (mass : 1 - 1/(2:ℝ)^32 ≤ ∑ c ∈ S, weight f g c)
    (u : Basis n) (b : Bool) (good : ∀ c ∈ S, dotB u c = b)
    (c : Basis n) (nz : weight f g c ≠ 0) : dotB u c = b := by
  let q := ∑ t : Basis n with dotB u t ≠ b, weight f g t
  have cap : q ≤ 1/(2:ℝ)^32 := (violations f g u b S good).trans (by linarith)
  have h : (sign b : ℝ) * check f g u = 1 - 2*q := parity_mass f g u b
  have small : 1 - check f g u ^ 2 ≤ 1/(2:ℝ)^30 := by
    have h2 := congrArg (fun x : ℝ => x^2) h
    rw [show (↑(sign b) * check f g u)^2 =
      check f g u ^ 2 by cases b <;> simp [sign]] at h2
    nlinarith [sq_nonneg q]
  have zero : q = 0 := by
    rcases check_gap iso f g u with hp | hn | hbig
    · rw [hp] at h
      cases b <;> norm_num [sign] at h <;> linarith
    · rw [hn] at h
      cases b <;> norm_num [sign] at h <;> linarith
    · exact False.elim ((not_lt_of_ge small) hbig)
  by_contra bad
  have le : weight f g c ≤ q :=
    single_le_sum (f := weight f g) (fun x _ => weight_nonneg f g x)
      (mem_filter.mpr ⟨mem_univ _, bad⟩)
  exact nz (le_antisymm (le.trans zero.le) (weight_nonneg f g c))

/-- Affine subspaces given by any list of parity equations, including
the empty list and nonhomogeneous right-hand sides. -/
theorem concentration (iso : UnitIsolation) (f g : Phase n) (S : Finset (Basis n))
    (U : Finset (Basis n)) (b : Basis n → Bool)
    (flat : ∀ c, c ∈ S ↔ ∀ u ∈ U, dotB u c = b u)
    (mass : 1 - 1/(2:ℝ)^32 ≤ ∑ c ∈ S, weight f g c) :
    ∀ c, weight f g c ≠ 0 → c ∈ S := by
  intro c hc
  refine (flat c).mpr (fun u hu => ?_)
  exact extend_parity iso f g S mass u (b u) (fun x hx => (flat x).mp hx u hu) c hc

end CubicBentDuals
