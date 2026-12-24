import CubicBentDuals.Isolation.Degree
import CubicBentDuals.Isolation.Concentration
import CubicBentDuals.LabelRank

/-!
# The root of the low-rank induction

Once paired coordinates put the first list in half-width form, the
remaining exponent has degree at most six. No bijectivity of its slope
map is needed.
-/

namespace CubicBentDuals
open Finset
variable {n m : ℕ}

theorem Degree.pull {d : ℕ} {p : Basis n → Bool} (h : Degree d p)
    (a : Basis m → Basis n) (linear : ∀ x y, a (xorVec x y) = xorVec (a x) (a y)) :
    Degree d (fun x => p (a x)) := by
  induction d generalizing p with
  | zero => exact fun _ _ => h _ _
  | succ d ih =>
    intro t
    have eq : bDeriv (fun x => p (a x)) t = fun x => bDeriv p (a t) (a x) := by
      funext x; simp only [bDeriv, linear]
    rw [eq]
    exact ih (h (a t))

theorem bias_gap (p : Basis n → Bool) (deg : Degree 6 p) :
    let a := (∑ z, (sign (p z):ℝ)) / 2^n
    |a| = 1 ∨ |a| ≤ 31/32 := by
  dsimp only
  by_cases hit : ∀ b, ∃ z, p z = b
  · have one (b : Bool) : (sign b:ℝ) * (∑ z, (sign (p z):ℝ)) ≥ -(31/32) * 2^n := by
      have h := deg.weight b (hit b)
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
      have lower : (2:ℝ)^n ≤ 64 * ∑ z, (if p z = b then (1:ℝ) else 0) := by
        rw [show (64:ℝ) = 2^6 by norm_num]
        exact_mod_cast h
      have e : (sign b:ℝ) * (∑ z, (sign (p z):ℝ)) =
          2 * (∑ z, (if p z = b then (1:ℝ) else 0)) - (2:ℝ)^n := by
        have count : (2:ℝ)^n = ∑ _ : Basis n, (1:ℝ) := by simp
        rw [count, mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro z _
        cases b <;> cases hz : p z <;> norm_num [sign]
      linarith
    have a := one true
    have b := one false
    norm_num only [show sign true = -1 by rfl, show sign false = 1 by rfl] at a b
    right
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith
  push Not at hit
  obtain ⟨b,hb⟩ := hit
  have e : ∀ z, p z = !b := by
    intro z
    have := hb z
    cases b <;> cases e : p z <;> simp_all
  left
  simp_rw [e]
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]
  cases b <;> norm_num [sign]

variable (f g : Phase (m+m)) (P : Basis m → Basis m) (h : Basis m → Bool)
    (form : ∀ x z, phaseBit f (appendBasis x z) = xor (dotB x (P z)) (h z))
include form

theorem root_degree :
    Degree 6 (fun a : Basis (m+m) =>
      xor (xor (h (leftBasis a)) (dotB (leftBasis a) (rightBasis a)))
        (phaseBit g (appendBasis (P (leftBasis a)) (rightBasis a)))) := by
  let E (a : Basis (m+m)) := appendBasis (zeroVec m) (leftBasis a)
  have lin (a b) : E (xorVec a b) = xorVec (E a) (E b) := by
    funext j
    simp only [E, appendBasis, xorVec, zeroVec, leftBasis]
    split <;> rfl
  have df : Degree 3 (phaseBit f) := degree_subst (d := 1) f id degree_coord
  have dh : Degree 3 (fun a => h (leftBasis (b := m) a)) := by
    simpa only [E, form, dotB_zero_left, Bool.false_xor] using df.pull E lin
  have dp (j : Fin m) : Degree 2 (fun a => P (leftBasis (b := m) a) j) := by
    let v := appendBasis (unitVec j) (zeroVec m)
    have eq (a) : xorVec (E a) v = appendBasis (unitVec j) (leftBasis a) := by
      funext i
      simp only [E, v, xorVec, appendBasis, zeroVec]
      split <;> simp
    have hd : Degree 2 (bDeriv (phaseBit f) v) := df v
    have e : (fun a => bDeriv (phaseBit f) v (E a)) =
        fun a => P (leftBasis a) j := by
      funext a
      rw [bDeriv, eq, form, form, dot_symm (unitVec j), dotB_unit_right]
      rw [dotB_zero_left, Bool.false_xor, Bool.xor_comm (P (leftBasis a) j), ← Bool.xor_assoc,
        Bool.xor_self, Bool.false_xor]
    rw [← e]
    exact hd.pull E lin
  have dot : Degree 2 (fun a : Basis (m+m) => dotB (leftBasis a) (rightBasis a)) :=
    degree_dot (d := 1) (e := 1) (leftBasis (b := m)) (rightBasis (a := m))
      (fun j => degree_coord (Fin.castAdd m j)) (fun j => degree_coord (Fin.natAdd m j))
  apply Degree.add ((dh.mono (by decide : 3 ≤ 6)).add (dot.mono (by decide)))
  apply degree_subst (d := 2) g
  intro j
  simp only [appendBasis]
  split
  · exact dp _
  · exact (degree_coord _).step


theorem root_sum :
    bilinearSum (phaseBit f) (phaseBit g) = (2:ℤ)^m * ∑ a : Basis (m+m),
      sign (xor (xor (h (leftBasis a)) (dotB (leftBasis a) (rightBasis a)))
        (phaseBit g (appendBasis (P (leftBasis a)) (rightBasis a)))) := by
  let C (a b z : Basis m) :=
    sign (xor (xor (h z) (dotB z b)) (phaseBit g (appendBasis a b)))
  have row (a b : Basis m) :
      (∑ t, sign (phaseBit f t) * sign (dotB t (appendBasis a b)) *
        sign (phaseBit g (appendBasis a b))) =
      ∑ z, (if P z = a then (2:ℤ)^m else 0) * C a b z := by
    rw [sum_appendBasis, sum_comm]
    apply sum_congr rfl
    intro z _
    have orth : ∑ x, sign (dotB (P z) x) * sign (dotB a x) =
        if P z = a then (2:ℤ)^m else 0 := WalshFiber.orthogonal _ _
    rw [← orth, sum_mul]
    apply sum_congr rfl
    intro x _
    simp only [form, C, dotB_appendBasis, sign_bxor, dot_symm x (P z), dot_symm x a]
    ring
  rw [bilinearSum, sum_appendBasis, sum_comm]
  simp_rw [row]
  conv_rhs => rw [sum_appendBasis, sum_comm, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro z _
  simp [C, ite_mul, leftBasis_appendBasis, rightBasis_appendBasis]

/-- Unit isolation on explicit lists after changing
paired bases. The representation of the left phase is the only structural
hypothesis. This includes the zero-width base case. -/
theorem half_isolation (loss : 1 - (walshCorrelation f g)^2 ≤ 1/(2:ℝ)^30) :
    |walshCorrelation f g| = 1 := by
  apply LabelRank.isolate _ loss
  let p (a : Basis (m+m)) := xor (xor (h (leftBasis a)) (dotB (leftBasis a) (rightBasis a)))
    (phaseBit g (appendBasis (P (leftBasis a)) (rightBasis a)))
  have eq : (walshCorrelation f g) = (∑ a, (sign (p a):ℝ)) / 2^(m+m) := by
    rw [walshCorrelation, root_sum f g P h form, pow_add, ← sq, Real.sqrt_sq (by positivity)]
    push_cast
    unfold p
    field_simp
  rw [eq]
  exact bias_gap p (root_degree f g P h form)

end CubicBentDuals
