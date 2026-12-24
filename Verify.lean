import CubicBentDuals

/-! # Statement and dependency audit -/

open CubicBentDuals

set_option pp.funBinderTypes true

#print Basis
#print xorVec
#print dotB
#print bDeriv
#print sign
#print walsh
#print Term
#print Phase
#print phaseBit
#print bilinearSum
#print walshCorrelation
#print functionCorrelation

#check IsBentDual
#print IsBentDual
#check InCompletedMM
#print InCompletedMM
#check HasNoAffineDerivative
#print HasNoAffineDerivative
#check Degree
#print equations Degree

#check cubic_bent_cubic_dual_mem_Msharp
#print axioms cubic_bent_cubic_dual_mem_Msharp

#check cubic_bent_cubic_dual_exists_Msubspace
#print axioms cubic_bent_cubic_dual_exists_Msubspace

#check radical_free_cubic_bent_cubic_dual_six_dvd
#print axioms radical_free_cubic_bent_cubic_dual_six_dvd

#check unit_isolation
#print axioms unit_isolation

#check signed_check_gap
#print axioms signed_check_gap

#check support_parity
#print axioms support_parity

#check exact_concentration
#print axioms exact_concentration

#check unit_isolation_functions
#print axioms unit_isolation_functions

#check unit_isolation_classification
#print axioms unit_isolation_classification

/-! ## A six-variable example

The quadratic involution below has all three mixed monomials, one in
each component. Orthogonality reduces duality to the involution identity.
Six mixed differences recover the six bits of a derivative direction.
-/

namespace CubicBentDuals.Six
open Finset

def twist (z : Basis 3) : Basis 3 :=
  ![xor (xor (z 0) (z 1)) (z 1 && z 2),
    xor (xor (z 1) (z 2)) (z 2 && z 0),
    xor (xor (z 2) (z 0)) (z 0 && z 1)]

theorem involution (z : Basis 3) : twist (twist z) = z := by
  have h : ∀ a b c : Bool, ∀ i : Fin 3, twist (twist ![a,b,c]) i = ![a,b,c] i := by
    decide
  have e : ![z 0, z 1, z 2] = z := by funext i; fin_cases i <;> rfl
  simpa only [e] using funext (h (z 0) (z 1) (z 2))

def f (w : Basis 6) := dotB (leftBasis (a := 3) (b := 3) w : Basis 3) (twist (rightBasis (a := 3) (b := 3) w))
def g (w : Basis 6) := dotB (twist (leftBasis (a := 3) (b := 3) w)) (rightBasis (a := 3) (b := 3) w : Basis 3)

private theorem degree_twist (z : Basis 6 → Basis 3)
    (hz : ∀ i, Degree 1 (fun w => z w i)) (j : Fin 3) :
    Degree 2 (fun w => twist (z w) j) := by
  fin_cases j
  · exact ((hz 0).add (hz 1)).step.add ((hz 1).mul (hz 2))
  · exact ((hz 1).add (hz 2)).step.add ((hz 2).mul (hz 0))
  · exact ((hz 2).add (hz 0)).step.add ((hz 0).mul (hz 1))

private theorem degree_left (i : Fin 3) :
    Degree 1 (fun w : Basis 6 => (leftBasis (a := 3) (b := 3) w : Basis 3) i) :=
  degree_coord (Fin.castAdd 3 i)

private theorem degree_right (i : Fin 3) :
    Degree 1 (fun w : Basis 6 => (rightBasis (a := 3) (b := 3) w : Basis 3) i) :=
  degree_coord (Fin.natAdd 3 i)

theorem degree_f : Degree 3 f :=
  degree_dot (d := 1) (e := 2) _ _ degree_left (degree_twist _ degree_right)

theorem degree_g : Degree 3 g :=
  degree_dot (d := 2) (e := 1) _ _ (degree_twist _ degree_left) degree_right

theorem dual : IsBentDual (m := 3) f g := by
  intro y
  let a : Basis 3 := leftBasis (a := 3) (b := 3) y
  let b : Basis 3 := rightBasis (a := 3) (b := 3) y
  have e : appendBasis a b = y := appendBasis_left_right (a := 3) (b := 3) y
  rw [← e]
  unfold walsh
  rw [sum_appendBasis (k := 3) (m := 3), sum_comm]
  have row (z : Basis 3) :
      (∑ x : Basis 3, sign (f (appendBasis x z)) *
        sign (dotB (appendBasis x z) (appendBasis a b))) =
      (if z = twist a then (2 : ℤ)^3 else 0) * sign (dotB z b) := by
    have iff : twist z = a ↔ z = twist a :=
      ⟨fun h => by rw [← h, involution], fun h => by rw [h, involution]⟩
    rw [if_congr iff.symm rfl rfl, ← WalshFiber.orthogonal, sum_mul]
    apply sum_congr rfl
    intro x _
    simp only [f, leftBasis_appendBasis, rightBasis_appendBasis, dotB_appendBasis,
      sign_bxor, dot_symm x (twist z), dot_symm x a, mul_assoc]
  refine (sum_congr rfl (fun z _ => row z)).trans ?_
  simp [ite_mul, g, leftBasis_appendBasis, rightBasis_appendBasis]

/-- Each coordinate is the coefficient of a particular quadratic monomial
in the first difference. -/
private def probe (i : Fin 6) : Fin 6 × Fin 6 :=
  ![(4,5), (3,5), (3,4), (1,5), (0,5), (0,4)] i

private def mixed (a : Basis 6) (i : Fin 6) : Bool :=
  let q := bDeriv (bDeriv f a) (unitVec (probe i).1)
  xor (q (unitVec (probe i).2)) (q (zeroVec 6))

set_option maxHeartbeats 2000000 in
private theorem read_direction (a : Basis 6) : mixed a = a := by
  have h : ∀ p q r s t u : Bool, ∀ i : Fin 6,
      mixed ![p,q,r,s,t,u] i = ![p,q,r,s,t,u] i := by decide +kernel
  have e : ![a 0, a 1, a 2, a 3, a 4, a 5] = a := by funext i; fin_cases i <;> rfl
  simpa only [e] using funext (h (a 0) (a 1) (a 2) (a 3) (a 4) (a 5))

theorem radical_free : HasNoAffineDerivative f := by
  intro a ha affine
  apply ha
  rw [← read_direction a]
  funext i
  exact (congrArg (fun b => xor b (bDeriv (bDeriv f a) (unitVec (probe i).1) (zeroVec 6)))
    (affine (unitVec (probe i).1) (unitVec (probe i).2) (zeroVec 6))).trans (Bool.xor_self _)

theorem witness :
    Degree 3 f ∧ Degree 3 g ∧ IsBentDual (m := 3) f g ∧ HasNoAffineDerivative f :=
  ⟨degree_f, degree_g, dual, radical_free⟩

/-- Both degree bounds are sharp, as seen from a nonzero third difference. -/
theorem exact_degrees : ¬ Degree 2 f ∧ ¬ Degree 2 g := by
  have detect (p : Basis 6 → Bool) (i j k : Fin 6)
      (h : bDeriv (bDeriv p (unitVec i)) (unitVec j) (unitVec k) ≠
        bDeriv (bDeriv p (unitVec i)) (unitVec j) (zeroVec 6)) : ¬ Degree 2 p :=
    fun low => h (low (unitVec i) (unitVec j) (unitVec k) (zeroVec 6))
  exact ⟨detect f 0 4 5 (by decide +kernel), detect g 3 1 2 (by decide +kernel)⟩

end CubicBentDuals.Six

#check Six.witness
#print axioms Six.witness
#check Six.exact_degrees
#print axioms Six.exact_degrees

example : InCompletedMM (m := 3) Six.f :=
  cubic_bent_cubic_dual_mem_Msharp _ _ Six.degree_f Six.degree_g Six.dual

example : 6 ∣ 2 * 3 :=
  radical_free_cubic_bent_cubic_dual_six_dvd _ _ Six.degree_f Six.degree_g Six.dual Six.radical_free
