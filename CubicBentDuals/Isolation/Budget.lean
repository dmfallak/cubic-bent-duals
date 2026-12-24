import CubicBentDuals.Isolation.Half

/-!
# A single invariant for arbitrarily many branching steps

Compare the average clipped magnitude directly with the magnitude at
the root. This recovers a witness of no worse squared loss at any depth.
There is no need to track a selected path or inherited discard flags.
-/

namespace CubicBentDuals
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℝ}

noncomputable def cutoff : ℝ := 1 - 1/2^12

def Budget (r : ℝ) (a : ι → ℝ) : Prop :=
  Fintype.card ι * |r| ≤ ∑ i, max cutoff |a i|

theorem budget_root (x : ℝ) : Budget x (fun _ : Unit => x) := by
  simp [Budget]

theorem Budget.branch {a : ι → ℝ} (b : ι → κ → ℝ) (h : Budget r a)
    (avg : ∀ i, cutoff ≤ |a i| → ∑ j, b i j = Fintype.card κ * a i) :
    Budget r (fun ij : ι × κ => b ij.1 ij.2) := by
  have step (i : ι) : (Fintype.card κ:ℝ) * max cutoff |a i| ≤ ∑ j, max cutoff |b i j| := by
    rcases le_total cutoff |a i| with ha | ha
    · rw [max_eq_right ha]
      have h₁ := abs_sum_le_sum_abs (b i) univ
      rw [avg i ha, abs_mul, Nat.abs_cast] at h₁
      exact h₁.trans (sum_le_sum (fun j _ => le_max_right _ _))
    · rw [max_eq_left ha, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum (fun j _ => le_max_left _ _)
  unfold Budget at *
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card ι:ℝ), mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card κ:ℝ))).trans ?_
  rw [mul_sum]
  exact sum_le_sum (fun i _ => step i)

theorem Budget.relabel {a : ι → ℝ} (h : Budget r a) (e : κ ≃ ι) :
    Budget r (a ∘ e) := by
  unfold Budget at *
  rwa [Fintype.card_congr e, show (∑ j, max cutoff |(a ∘ e) j|) =
    ∑ i, max cutoff |a i| from e.sum_comp (fun i => max cutoff |a i|)]

theorem root_large (hr : 1 - r^2 ≤ 1/(2:ℝ)^30) : 1 - 1/(2:ℝ)^30 ≤ |r| := by
  nlinarith [abs_nonneg r, sq_abs r]

theorem Budget.witness [Nonempty ι] {a : ι → ℝ} (h : Budget r a)
    (loss : 1 - r^2 ≤ 1/(2:ℝ)^30) :
    ∃ i, cutoff ≤ |a i| ∧ 1 - (a i)^2 ≤ 1/(2:ℝ)^30 := by
  have strict : cutoff < |r| := by unfold cutoff; linarith [root_large loss]
  obtain ⟨i,hi⟩ : ∃ i, |r| ≤ max cutoff |a i| := by
    by_contra! all
    have cap := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset ι).Nonempty)
      (fun j _ => all j)
    rw [sum_const, card_univ, nsmul_eq_mul] at cap
    exact (not_lt_of_ge h) cap
  have ge := (le_max_iff.mp hi).resolve_left (not_le_of_gt strict)
  refine ⟨i, strict.le.trans ge, ?_⟩
  nlinarith [pow_le_pow_left₀ (abs_nonneg r) ge 2, sq_abs r, sq_abs (a i)]

theorem Budget.exceptions {a : ι → ℝ} (h : Budget r a)
    (loss : 1 - r^2 ≤ 1/(2:ℝ)^30) (unit : ∀ i, |a i| ≤ 1) :
    2^18 * (univ.filter fun i => |a i| < cutoff).card ≤ Fintype.card ι := by
  have one (i : ι) : max cutoff |a i| ≤ 1 - (if |a i| < cutoff then (1:ℝ) else 0) / 2^12 := by
    split
    · rename_i hi
      rw [max_eq_left hi.le, cutoff]
    · exact max_le (by norm_num [cutoff]) (by simpa using unit i)
  have upper := h.trans (sum_le_sum (s := univ) (fun i _ => one i))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, sum_boole] at upper
  have lower := mul_le_mul_of_nonneg_left (root_large loss)
    (by positivity : 0 ≤ (Fintype.card ι:ℝ))
  suffices (2:ℝ)^18 * (univ.filter fun i => |a i| < cutoff).card ≤ Fintype.card ι by
    exact_mod_cast this
  linarith

/-- Affine interpolation for all second differences on ascent. More
generally it works up to degree seventeen with this same budget. -/
theorem Budget.extend {k d : ℕ} {a : Basis k → ℝ} (h : Budget r a)
    (loss : 1 - r^2 ≤ 1/(2:ℝ)^30) (unit : ∀ i, |a i| ≤ 1)
    (p : Basis k → Bool) (deg : Degree d p) (small : d < 18)
    (live : ∀ i, cutoff ≤ |a i| → p i = false) : ∀ i, p i = false := by
  intro i
  by_contra hn
  have ht : p i = true := by cases he : p i <;> simp_all
  have lower := deg.weight true ⟨i, ht⟩
  rw [← card_filter] at lower
  have inc : (univ.filter fun j => p j = true) ⊆ univ.filter fun j => |a j| < cutoff := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge (fun ge => ?_)⟩
    exact Bool.noConfusion ((live j ge).symm.trans (mem_filter.mp hj).2)
  have le := card_le_card inc
  have pos := card_pos.mpr (show (univ.filter fun j => p j = true).Nonempty from
    ⟨i, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
  have strict := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1 < 2) small) pos
  exact (not_lt_of_ge ((Nat.mul_le_mul_left _ le).trans
    ((h.exceptions loss unit).trans lower))) strict

theorem correlation_bound {n : ℕ} (f g : Phase n) : |(walshCorrelation f g)| ≤ 1 := by
  have h := single_le_sum (f := weight f g) (fun c _ => weight_nonneg f g c) (mem_univ (zeroVec n))
  rw [weight_zero, weight_total] at h
  nlinarith [sq_abs (walshCorrelation f g)]

end CubicBentDuals
