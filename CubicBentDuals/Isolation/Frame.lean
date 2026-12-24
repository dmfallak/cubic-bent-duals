import CubicBentDuals.Isolation.Budget

/-!
# Paired frames on the original words

An additive Boolean function is a dot product, by taking any nonzero
Walsh coefficient. Dual frames therefore give actual substitutions
on phase lists, without assuming a particular expression for the basis change.
-/

namespace CubicBentDuals
open Finset
variable {n m p a : ℕ}

def unpack (p m : ℕ) : Basis (p+m) ≃ Basis p × Basis m where
  toFun z := (leftBasis z, rightBasis z)
  invFun z := appendBasis z.1 z.2
  left_inv := appendBasis_left_right
  right_inv z := by simp [leftBasis_appendBasis, rightBasis_appendBasis]

theorem xor_character (f : Basis n → Bool)
    (add : ∀ x y, f (xorVec x y) = xor (f x) (f y)) :
    ∃ u, ∀ x, f x = dotB x u := by
  let w := walsh (fun x => sign (f x))
  obtain ⟨u,hu⟩ : ∃ u, w u ≠ 0 := by
    by_contra! h
    have e : ∑ u, w u ^ 2 = (4:ℤ)^n := walsh_sign_norm f
    simp [h] at e
    exact (by positivity : (4:ℤ)^n ≠ 0) e.symm
  refine ⟨u, fun x => ?_⟩
  have e : w u = w u * (sign (f x) * sign (dotB x u)) := by
    unfold w walsh
    conv_lhs => rw [← Equiv.sum_comp (shift x)]
    rw [sum_mul]
    apply sum_congr rfl
    intro z _
    change sign (f (xorVec z x)) * sign (dotB (xorVec z x) u) = _
    rw [add, dotB_xor_left, sign_bxor, sign_bxor]
    ring
  have val := mul_left_cancel₀ hu ((mul_one (w u)).trans e)
  exact (show ∀ a b : Bool, (1:ℤ) = sign a * sign b → a = b by decide) _ _ val

/-- A Boolean function of two sets of variables is affine in the first. -/
def Flat (f : Basis m → Basis m → Bool) : Prop :=
  ∀ x y z, xor (xor (f (xorVec x y) z) (f x z)) (xor (f y z) (f (zeroVec m) z)) = false

theorem Flat.form {f : Basis m → Basis m → Bool} (hf : Flat f) :
    ∃ P : Basis m → Basis m, ∀ x z, f x z = xor (dotB x (P z)) (f (zeroVec m) z) := by
  have add (z x y : Basis m) : xor (f (xorVec x y) z) (f (zeroVec m) z) =
      xor (xor (f x z) (f (zeroVec m) z)) (xor (f y z) (f (zeroVec m) z)) := by
    exact (show ∀ a b c d : Bool, xor (xor a b) (xor c d) = false →
      xor a d = xor (xor b d) (xor c d) by decide) _ _ _ _ (hf x y z)
  choose P eq using fun z => xor_character (fun x => xor (f x z) (f (zeroVec m) z)) (add z)
  refine ⟨P, fun x z => ?_⟩
  rw [← eq z x, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

structure Frame (n m : ℕ) where
  L : Basis m × Basis m ≃ Basis n
  R : Basis m × Basis m ≃ Basis n
  dot : ∀ x z y t, dotB (L (x,z)) (R (y,t)) = xor (dotB x y) (dotB z t)

theorem dot_substitution (e e' : Basis m ≃ Basis n)
    (adj : ∀ x y, dotB (e x) (e' y) = dotB x y) (f : Phase n) :
    ∃ g : Phase m, ∀ x, phaseBit g x = phaseBit f (e x) := by
  let r (j : Fin n) := e'.symm (unitVec j)
  let S (j : Fin n) := ((List.finRange m).filter (r j)).map some
  have aux (x t : Basis m) (l : List (Fin m)) :
      par ((l.filter t).map x) = l.foldr (fun i s => xor (t i && x i) s) false := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases h : t i <;> simp [h,ih]
  refine ⟨substAffine S f, fun x => ?_⟩
  rw [phaseBit_substAffine]
  congr 1
  funext j
  have eq := adj x (r j)
  rw [show e' (r j) = unitVec j from e'.apply_symm_apply _, dotB_unit_right, dot_symm x] at eq
  rw [eq]
  simp only [sumOpt, S, List.map_map, Function.comp_def, optBit, aux, dotB]

theorem Frame.isolate (B : Frame n m) (f g : Phase n)
    (flat : Flat (fun x z => phaseBit f (B.L (x,z))))
    (loss : 1 - (walshCorrelation f g)^2 ≤ 1/(2:ℝ)^30) :
    |walshCorrelation f g| = 1 := by
  let l := (unpack m m).trans B.L
  let r := (unpack m m).trans B.R
  have adj (x y : Basis (m+m)) : dotB (l x) (r y) = dotB x y := by
    change dotB (B.L (leftBasis x, rightBasis x)) (B.R (leftBasis y, rightBasis y)) = _
    rw [B.dot, ← dotB_appendBasis, appendBasis_left_right, appendBasis_left_right]
  obtain ⟨f',hf⟩ := dot_substitution l r adj f
  obtain ⟨g',hg⟩ := dot_substitution r l (by intro x y; rw [dot_symm, adj, dot_symm]) g
  have eq : (walshCorrelation f g) = (walshCorrelation f' g') := by
    have dim := Fintype.card_congr l
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at dim
    have pow : (2:ℝ)^n = 2^(m+m) := by exact_mod_cast dim.symm
    rw [walshCorrelation, walshCorrelation, pow]
    congr 2
    unfold bilinearSum
    rw [← Equiv.sum_comp r]
    apply sum_congr rfl
    intro y _
    rw [← Equiv.sum_comp l]
    simp only [hf, hg, adj]
  rw [eq] at loss ⊢
  obtain ⟨P,form⟩ := flat.form
  apply half_isolation f' g' P (fun z => phaseBit f (B.L (zeroVec m,z))) _ loss
  intro x z
  rw [hf]
  simpa only [l, Equiv.trans_apply, unpack, Equiv.coe_fn_mk,
    leftBasis_appendBasis, rightBasis_appendBasis] using form x z

end CubicBentDuals
