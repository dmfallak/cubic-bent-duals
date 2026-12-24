import CubicBentDuals.Isolation.Spectrum

/-!
# A cubic pair for every check, without a choice of rank normal form

Write Q for the quadratic derivative and R for its polar. Use coordinates
(y,x) and (t,w+Rt) on opposite sides of the pairing. The cross term
x·Rt combines Q(x), Q(t) and Q(0) into Q(x+t).
-/

namespace CubicBentDuals
open Finset
variable {n : ℕ}

/-- The slopes of a quadratic give a self-adjoint alternating map.
The row at a unit vector computes the corresponding bit of the output. -/
theorem polar_map (Q : Basis n → Bool) (h : IsQuadratic Q) :
    ∃ R : Basis n → Basis n, (∀ x t, dotB (R t) x =
      xor (xor (Q x) (Q (xorVec x t))) (xor (Q (zeroVec n)) (Q t))) ∧
      (∀ t, dotB t (R t) = false) ∧ ∀ t j, R t j = dotB (R (unitVec j)) t := by
  choose c R e using h
  have eq (x t : Basis n) : dotB (R t) x =
      xor (xor (Q x) (Q (xorVec x t))) (xor (Q (zeroVec n)) (Q t)) := by
    have b := e t (zeroVec n)
    rw [xorVec_zero_left, dotB_zero_right, Bool.xor_false] at b
    rw [e t x, b]
    cases c t <;> simp
  refine ⟨R, eq, ?_, ?_⟩
  · intro t
    rw [dot_symm, eq, xorVec_self, Bool.xor_comm (Q t), Bool.xor_self]
  · intro t j
    rw [← dotB_unit_right (R t), eq, eq, xorVec_comm t (unitVec j)]
    generalize Q (unitVec j) = a
    generalize Q t = b
    generalize Q (zeroVec n) = c
    generalize Q (xorVec (unitVec j) t) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

def translate (u : Basis n) (f : Phase n) : Phase n :=
  substAffine (fun j => some j :: (if u j then [none] else [])) f

theorem translate_eval (u : Basis n) (f : Phase n) (y : Basis n) :
    phaseBit (translate u f) y = phaseBit f (xorVec y u) := by
  rw [translate, phaseBit_substAffine]
  congr 1
  funext i
  cases e : u i <;> simp [sumOpt, e, optBit, xorVec]

def deriv (u : Basis n) (f : Phase n) := f ++ translate u f

theorem deriv_eval (u : Basis n) (f : Phase n) (y : Basis n) :
    phaseBit (deriv u f) y = bDeriv (phaseBit f) u y := by
  rw [deriv, phaseBit_append, translate_eval]
  rfl

def shear (R : Basis n → Basis n) (f : Phase n) : Phase (n+n) :=
  substAffine (fun j => some (Fin.natAdd n j) ::
    (((List.finRange n).filter (R (unitVec j))).map fun k => some (Fin.castAdd n k))) f

theorem shear_eval (R : Basis n → Basis n)
    (h : ∀ t j, R t j = dotB (R (unitVec j)) t)
    (g : Phase n) (t w : Basis n) :
    phaseBit (shear R g) (appendBasis t w) = phaseBit g (xorVec w (R t)) := by
  have a (j : Fin n) : appendBasis t w (Fin.castAdd n j) = t j :=
    congrFun (leftBasis_appendBasis t w) j
  have b (j : Fin n) : appendBasis t w (Fin.natAdd n j) = w j :=
    congrFun (rightBasis_appendBasis t w) j
  have aux (r : Basis n) (l : List (Fin n)) :
      par ((l.filter r).map t) = l.foldr (fun i s => xor (r i && t i) s) false := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases e : r i <;> simp [e, ih]
  rw [shear, phaseBit_substAffine]
  congr 1
  funext j
  simp only [sumOpt, List.map_cons, List.map_map, Function.comp_def, optBit, a, b, par_cons,
    xorVec, h t j, dotB, aux]

def doubleLeft (f g : Phase n) (u : Basis n) : Phase (n+n) :=
  ((g ++ linPhase u).map (mapTerm (Fin.castAdd n))) ++
    ((deriv u f).map (mapTerm (Fin.natAdd n))) ++ pairingPhase n

def doubleRight (f g : Phase n) (u : Basis n) (R : Basis n → Basis n) : Phase (n+n) :=
  (shear R g ++ ((deriv u f).map (mapTerm (Fin.castAdd n)))) ++
    constPhase (phaseBit (deriv u f) (zeroVec n)) ++ pairingPhase n

theorem doubled_entry (f g : Phase n) (u : Basis n) (R : Basis n → Basis n)
    (pol : ∀ x t, dotB (R t) x =
      xor (xor (phaseBit (deriv u f) x) (phaseBit (deriv u f) (xorVec x t)))
        (xor (phaseBit (deriv u f) (zeroVec n)) (phaseBit (deriv u f) t)))
    (diag : ∀ t, dotB t (R t) = false)
    (lin : ∀ t j, R t j = dotB (R (unitVec j)) t)
    (y x t w : Basis n) :
    sign (phaseBit (doubleLeft f g u) (appendBasis y x)) *
      sign (dotB (appendBasis y x) (appendBasis t (xorVec w (R t)))) *
      sign (phaseBit (doubleRight f g u R) (appendBasis t (xorVec w (R t)))) =
    sign (phaseBit (deriv u f) (xorVec x t)) *
      (sign (phaseBit g y) * sign (dotB y (xorVec (xorVec x t) u))) *
      (sign (phaseBit g w) * sign (dotB w (xorVec x t))) := by
  have left (a b : Basis n) : (fun j => appendBasis a b (Fin.castAdd n j)) = a :=
    leftBasis_appendBasis a b
  have right (a b : Basis n) : (fun j => appendBasis a b (Fin.natAdd n j)) = b :=
    rightBasis_appendBasis a b
  have combine :
      sign (phaseBit (deriv u f) x) * sign (dotB x (R t)) *
        sign (phaseBit (deriv u f) t) * sign (phaseBit (deriv u f) (zeroVec n)) =
      sign (phaseBit (deriv u f) (xorVec x t)) := by
    rw [dot_symm x, pol]
    generalize phaseBit (deriv u f) x = a
    generalize phaseBit (deriv u f) (xorVec x t) = b
    generalize phaseBit (deriv u f) (zeroVec n) = c
    generalize phaseBit (deriv u f) t = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  simp only [doubleLeft, doubleRight, phaseBit_append, phaseBit_map, phaseBit_pairingPhase,
    left, right, phaseBit_linPhase, shear_eval R lin, phaseBit_constPhase, dotB_appendBasis,
    xorVec_assoc w, xorVec_self, xorVec_zero_right, dotB_xor_right, diag, Bool.xor_false, sign_bxor]
  rw [← combine, dot_symm u y, dot_symm x w, dot_symm t w]
  ring

theorem doubled_sum (f g : Phase n) (u : Basis n) (R : Basis n → Basis n)
    (pol : ∀ x t, dotB (R t) x =
      xor (xor (phaseBit (deriv u f) x) (phaseBit (deriv u f) (xorVec x t)))
        (xor (phaseBit (deriv u f) (zeroVec n)) (phaseBit (deriv u f) t)))
    (diag : ∀ t, dotB t (R t) = false)
    (lin : ∀ t j, R t j = dotB (R (unitVec j)) t) :
    bilinearSum (phaseBit (doubleLeft f g u)) (phaseBit (doubleRight f g u R)) =
      ∑ c, sign (dotB u c) * (walsh (modulatedWalsh (phaseBit g) (phaseBit f)) c)^2 := by
  let L (z : Basis n) := modulatedWalsh (phaseBit g) (phaseBit f) z
  let e (z y w : Basis n) := sign (phaseBit (deriv u f) z) *
    (sign (phaseBit g y) * sign (dotB y (xorVec z u))) * (sign (phaseBit g w) * sign (dotB w z))
  have collapse (z : Basis n) : ∑ w, ∑ y, e z y w = L z * L (xorVec z u) := by
    simp only [e, ← sum_mul, ← mul_sum, deriv_eval, bDeriv, sign_bxor, L, modulatedWalsh, signed, walsh]
    ring
  have single (t : Basis n) :
      ∑ w, ∑ y, ∑ x, e (xorVec x t) y w = ∑ z, L z * L (xorVec z u) := by
    calc
      _ = ∑ w, ∑ x, ∑ y, e (xorVec x t) y w := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x, ∑ w, ∑ y, e (xorVec x t) y w := sum_comm
      _ = _ := by
        simp_rw [collapse]
        exact Equiv.sum_comp (shift t) (fun z => L z * L (xorVec z u))
  rw [walsh_parity, bilinearSum, sum_appendBasis]
  have eq : (2:ℤ)^n * ∑ z, L z * L (xorVec z u) =
      ∑ _ : Basis n, ∑ z, L z * L (xorVec z u) := by
    simp
  rw [show modulatedWalsh (phaseBit g) (phaseBit f) = L from rfl, eq]
  apply sum_congr rfl
  intro t _
  rw [← single t, ← Equiv.sum_comp (shift (R t))]
  apply sum_congr rfl
  intro w _
  rw [sum_appendBasis]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    doubled_entry f g u R pol diag lin y x t w

/-- No restriction on the input correlation and no chart or rank hypothesis. -/
theorem check_as_pair (f g : Phase n) (u : Basis n) :
    ∃ a b : Phase (n+n), check f g u = (walshCorrelation a b) := by
  have h : IsQuadratic (phaseBit (deriv u f)) := by
    rw [show phaseBit (deriv u f) = bDeriv (phaseBit f) u from funext (deriv_eval u f)]
    exact isCubic_phaseBit f u
  obtain ⟨R,pol,diag,lin⟩ := polar_map _ h
  refine ⟨doubleLeft f g u, doubleRight f g u R, ?_⟩
  rw [check_sum, walshCorrelation, doubled_sum f g u R pol diag lin, pow_add, ← sq,
    Real.sqrt_sq (by positivity)]

end CubicBentDuals
