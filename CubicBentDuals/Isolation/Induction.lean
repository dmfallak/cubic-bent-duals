import CubicBentDuals.Isolation.Frame

/-!
# The common subspace induction

FamilySplitting.lean instantiates this induction with a class closed under
restriction. The local step produces the same paired coordinates for all
live labels. The common half-dimensional subspace follows by induction.
-/

namespace CubicBentDuals
open Finset
variable {n m p a k : ℕ}

/-- Directions, controls and residual words in paired coordinates. -/
structure Block (n p a : ℕ) where
  L : Basis p × Basis p × Basis a ≃ Basis n
  R : Basis p × Basis p × Basis a ≃ Basis n
  dot : ∀ x z w y t v, dotB (L (x,z,w)) (R (y,t,v)) =
    xor (xor (dotB x y) (dotB z t)) (dotB w v)

def interleave (B : Basis m × Basis m ≃ Basis a) :
    Basis (p+m) × Basis (p+m) ≃ Basis p × Basis p × Basis a where
  toFun z := (leftBasis z.1, leftBasis z.2, B (rightBasis z.1, rightBasis z.2))
  invFun z := (appendBasis z.1 (B.symm z.2.2).1, appendBasis z.2.1 (B.symm z.2.2).2)
  left_inv z := by simp [appendBasis_left_right]
  right_inv z := by simp [leftBasis_appendBasis, rightBasis_appendBasis]

def Block.join (D : Block n p a) (B : Frame a m) : Frame n (p+m) where
  L := (interleave B.L).trans D.L
  R := (interleave B.R).trans D.R
  dot x z y t := by
    simp only [interleave, Equiv.trans_apply, Equiv.coe_fn_mk, D.dot, B.dot]
    have e (u v : Basis (p+m)) : dotB u v =
        xor (dotB (leftBasis (b := m) u) (leftBasis v)) (dotB (rightBasis u) (rightBasis v)) := by
      rw [← dotB_appendBasis, appendBasis_left_right, appendBasis_left_right]
    rw [e x y, e z t]
    exact (show ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d)
      by decide) _ _ _ _

/-- The right component is already indexed by the permuted label. -/
structure Family (n k : ℕ) where
  left : Basis k → Phase n
  right : Basis k → Phase n

namespace Family

noncomputable def corr (F : Family n k) (i : Basis k) :=
  (walshCorrelation (F.left i) (F.right i))

def common (F : Family n k) (B : Frame n m) :=
  ∀ i, Flat (fun x z => phaseBit (F.left i) (B.L (x,z)))

/-- Only the affine dependence of second differences is used on ascent. -/
def affine (F : Family n k) : Prop :=
  ∀ {m} (B : Frame n m) (x y z : Basis m), Degree 1 (fun i =>
    let v (s : Basis m) := phaseBit (F.left i) (B.L (s,z))
    xor (xor (v (xorVec x y)) (v x)) (xor (v y) (v (zeroVec m))))

/-- Local data to be proved from the minimum-rank alternative. Behaviour
at dead labels is unconstrained except for membership of the next family
in the same class. -/
structure Branch (F : Family n k) (G : Family a (k+p)) where
  smaller : a < n
  D : Block n p a
  slope : Basis k → Equiv.Perm (Basis p)
  formula : ∀ i, cutoff ≤ |F.corr i| → ∀ x z w,
    phaseBit (F.left i) (D.L (x,z,w)) =
      xor (dotB x (slope i z)) (phaseBit (G.left (appendBasis i z)) w)
  dual : ∀ i, cutoff ≤ |F.corr i| → ∀ z t v,
    phaseBit (F.right i) (D.R (slope i z,t,v)) =
      xor (dotB z t) (phaseBit (G.right (appendBasis i z)) v)

variable {F : Family n k} {G : Family a (k+p)} {r : ℝ}

theorem Branch.numerator (s : Branch F G) (i : Basis k) (hi : cutoff ≤ |F.corr i|) :
    bilinearSum (phaseBit (F.left i)) (phaseBit (F.right i)) =
    (2:ℤ)^p * 2^p * ∑ z : Basis p, bilinearSum (phaseBit (G.left (appendBasis i z)))
      (phaseBit (G.right (appendBasis i z))) := by
  let b (z : Basis p) (w v : Basis a) :=
    sign (phaseBit (G.left (appendBasis i z)) w) * sign (dotB w v) *
      sign (phaseBit (G.right (appendBasis i z)) v)
  let c (x z : Basis p) (w : Basis a) (y t : Basis p) (v : Basis a) :=
    sign (phaseBit (F.left i) (s.D.L (x,z,w))) * sign (dotB (s.D.L (x,z,w))
      (s.D.R (s.slope i y,t,v))) * sign (phaseBit (F.right i) (s.D.R (s.slope i y,t,v)))
  have cancel (z : Basis p) (w : Basis a) (y t : Basis p) (v : Basis a) :
      ∑ x, c x z w y t v = if z = y then (2:ℤ)^p * b y w v else 0 := by
    let k' := sign (phaseBit (G.left (appendBasis i z)) w) * sign (dotB z t) * sign (dotB w v) *
      sign (xor (dotB y t) (phaseBit (G.right (appendBasis i y)) v))
    have orth : ∑ x, sign (dotB (s.slope i z) x) * sign (dotB (s.slope i y) x) =
        if z = y then (2:ℤ)^p else 0 := by
      have hw : ∑ x, sign (dotB (s.slope i z) x) * sign (dotB (s.slope i y) x) =
          if s.slope i z = s.slope i y then (2:ℤ)^p else 0 := WalshFiber.orthogonal _ _
      simpa only [(s.slope i).injective.eq_iff] using hw
    calc
      _ = (∑ x, sign (dotB (s.slope i z) x) * sign (dotB (s.slope i y) x)) * k' := by
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        simp only [c, s.formula i hi, s.dual i hi, s.D.dot, k', sign_bxor,
          dot_symm x (s.slope i z), dot_symm x (s.slope i y)]
        ring
      _ = _ := by
        rw [orth]
        split
        · subst z
          unfold b k'
          rw [sign_bxor]
          cases dotB y t <;> simp only [show sign true = -1 by rfl,
            show sign false = 1 by rfl] <;> ring
        · rw [zero_mul]
  have row (y t : Basis p) (v : Basis a) :
      ∑ x, ∑ z, ∑ w, c x z w y t v = (2:ℤ)^p * ∑ w, b y w v := by
    rw [sum_comm]
    have e (z : Basis p) : ∑ x, ∑ w, c x z w y t v = ∑ w, ∑ x, c x z w y t v := sum_comm
    simp_rw [e, cancel]
    rw [sum_comm, mul_sum]
    simp
  rw [bilinearSum, ← Equiv.sum_comp s.D.R, Fintype.sum_prod_type,
    ← Equiv.sum_comp (s.slope i), mul_sum]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  have one (t : Basis p) (v : Basis a) :
      ∑ x, sign (phaseBit (F.left i) x) * sign (dotB x (s.D.R (s.slope i z,t,v))) *
        sign (phaseBit (F.right i) (s.D.R (s.slope i z,t,v))) = (2:ℤ)^p * ∑ w, b z w v := by
    rw [← Equiv.sum_comp s.D.L]
    simp only [Fintype.sum_prod_type]
    exact row z t v
  simp_rw [one]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← mul_assoc]
  simp [b, bilinearSum]

theorem Branch.average (s : Branch F G) (i : Basis k) (hi : cutoff ≤ |F.corr i|) :
    ∑ z : Basis p, G.corr (appendBasis i z) = Fintype.card (Basis p) * F.corr i := by
  have eq := Fintype.card_congr s.D.L
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at eq
  have e : (2:ℝ)^n = (2^p)^2 * 2^a := by
    rw [sq, mul_assoc]
    exact_mod_cast eq.symm
  simp only [corr, walshCorrelation, ← sum_div, s.numerator i hi, e, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ (2:ℝ)^p), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  push_cast
  field_simp


theorem Branch.inherit_budget (s : Branch F G) (h : Budget r F.corr) : Budget r G.corr := by
  have next := h.branch (fun i z => G.corr (appendBasis i z)) s.average
  have rel := next.relabel (unpack k p)
  simpa only [Function.comp_def, unpack, Equiv.coe_fn_mk, appendBasis_left_right] using rel

theorem Branch.lift (s : Branch F G) (aff : F.affine) (h : Budget r F.corr)
    (loss : 1-r^2 ≤ 1/(2:ℝ)^30) (B : Frame a m) (child : G.common B) :
    F.common (s.D.join B) := by
  intro i x y z
  apply h.extend loss (fun j => correlation_bound (F.left j) (F.right j)) _
    (aff (s.D.join B) x y z) (by decide) _ i
  intro j hj
  have e := child (appendBasis j (leftBasis z)) (rightBasis x) (rightBasis y) (rightBasis z)
  have xl : leftBasis (b := m) (xorVec x y) = xorVec (leftBasis x) (leftBasis y) := rfl
  have xr : rightBasis (a := p) (xorVec x y) = xorVec (rightBasis x) (rightBasis y) := rfl
  have zl : leftBasis (b := m) (zeroVec (p+m)) = zeroVec p := rfl
  have zr : rightBasis (a := p) (zeroVec (p+m)) = zeroVec m := rfl
  simp only [Block.join, interleave, Equiv.trans_apply, Equiv.coe_fn_mk, s.formula j hj,
    xl, xr, zl, zr, dotB_xor_left, dotB_zero_left, Bool.false_xor]
  exact (show ∀ a b c d u v : Bool, xor (xor a b) (xor c d) = false →
    xor (xor (xor (xor u v) a) (xor u b)) (xor (xor v c) d) = false by decide) _ _ _ _ _ _ e

/-- The induction invariant records the
triangular indexing used while either radical is nonzero. -/
structure Splitting (C : ∀ {n k}, Family n k → Prop) : Prop where
  start : ∀ {n} (f g : Phase n), C (Family.mk (k := 0) (fun _ => f) (fun _ => g))
  affine : ∀ {n k} {F : Family n k}, C F → F.affine
  step : ∀ {n k} {F : Family n k}, 0 < n → C F →
    (∃ i, cutoff ≤ |F.corr i| ∧ 1 - (F.corr i)^2 ≤ 1/(2:ℝ)^30) →
    2^18 * (univ.filter fun i => |F.corr i| < cutoff).card ≤ Fintype.card (Basis k) →
    ∃ p a, ∃ G : Family a (k+p), C G ∧ Nonempty (Branch F G)

variable {C : ∀ {n k}, Family n k → Prop}

theorem Splitting.frame (s : Splitting C) (adm : C F)
    (budget : Budget r F.corr) (loss : 1-r^2 ≤ 1/(2:ℝ)^30) :
    ∃ m, ∃ B : Frame n m, F.common B := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      let B : Frame 0 0 := ⟨(unpack 0 0).symm, (unpack 0 0).symm, by
        intro x z y t
        exact dotB_appendBasis x y z t⟩
      refine ⟨0, B, fun i x y z => ?_⟩
      simp only [xorVec_zero_left, Subsingleton.elim x (zeroVec 0),
        Subsingleton.elim y (zeroVec 0), Bool.xor_self]
    obtain ⟨p,a,G,cg,⟨b⟩⟩ := s.step (Nat.pos_of_ne_zero hz) adm (budget.witness loss)
      (budget.exceptions loss (fun i => correlation_bound (F.left i) (F.right i)))
    obtain ⟨m,B,hb⟩ := ih a b.smaller cg (b.inherit_budget budget)
    exact ⟨p+m, b.D.join B, b.lift (s.affine adm) budget loss B hb⟩

theorem Splitting.isolation (s : Splitting C) : UnitIsolation := by
  intro n f g loss
  let F : Family n 0 := ⟨fun _ => f, fun _ => g⟩
  let r := (walshCorrelation f g)
  have h : Budget r F.corr := by
    simp only [Budget, F, corr, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  obtain ⟨m,B,hb⟩ := s.frame (s.start f g) h loss
  exact B.isolate f g (hb (zeroVec 0)) loss

end Family
end CubicBentDuals
