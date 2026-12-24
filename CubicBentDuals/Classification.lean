import CubicBentDuals.UnitIsolation

/-!
# Classification of cubic bent functions with cubic duals

The classification follows from simultaneous splitting in `FamilySplitting.lean`.

* `cubic_bent_cubic_dual_mem_Msharp`: every Boolean function `f : 𝔽₂^{2m} → 𝔽₂`
  of algebraic degree at most 3 whose Walsh dual `g` also has algebraic degree
  at most 3 lies in the completed Maiorana–McFarland class `M#`.
* `cubic_bent_cubic_dual_exists_Msubspace`: Dillon's M-subspace formulation of
  the same theorem.
* `radical_free_cubic_bent_cubic_dual_six_dvd`: if `f` additionally has no
  affine derivatives, then `6 ∣ 2m` (equivalently `3 ∣ m`).
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2

/-- `f` is a bent Boolean function on `𝔽₂^{2m}` with Walsh dual `g`. -/
def IsBentDual {m : ℕ} (f g : Basis (2 * m) → Bool) : Prop :=
  ∀ y : Basis (2 * m), walsh (fun x => sign (f x)) y = (2 : ℤ) ^ m * sign (g y)

/-- `f` lies in the completed Maiorana–McFarland class `M#`: up to an
`𝔽₂`-linear change of coordinates `(x, z) ↦ L (x, z)`, `f` has the form
`x · π(z) ⊕ h(z)` for a permutation `π` of `𝔽₂^m` and `h : 𝔽₂^m → 𝔽₂`. -/
def InCompletedMM {m : ℕ} (f : Basis (2 * m) → Bool) : Prop :=
  ∃ (L : Basis m × Basis m ≃ Basis (2 * m)),
    (∀ u v, L (xorVec u.1 v.1, xorVec u.2 v.2) = xorVec (L u) (L v)) ∧
    ∃ (π : Equiv.Perm (Basis m)) (h : Basis m → Bool),
      ∀ x z, f (L (x, z)) = xor (dotB x (π z)) (h z)

/-- Every non-zero directional derivative of `f` has algebraic degree at least 2. -/
def HasNoAffineDerivative {n : ℕ} (f : Basis n → Bool) : Prop :=
  ∀ a : Basis n, a ≠ zeroVec n → ¬ Degree 1 (bDeriv f a)

section Representation

private theorem phaseBit_cons {n : ℕ} (t : Term n) (P : Phase n) (x : Basis n) :
    phaseBit (t :: P) x = xor (termBit t x) (phaseBit P x) := by
  simp only [phaseBit_eq_par, List.map_cons, par_cons]

private def liftTerm {n : ℕ} (t : Term n) : Term (n + 1) :=
  ⟨t.1, fun j => (t.2 j).succ⟩

private theorem termBit_lift {n : ℕ} (t : Term n) (x : Basis (n + 1)) :
    termBit (liftTerm t) x = termBit t (fun i => x i.succ) :=
  all_ofFn_comp t.2 Fin.succ x

private theorem phaseBit_lift {n : ℕ} (P : Phase n) (x : Basis (n + 1)) :
    phaseBit (P.map liftTerm) x = phaseBit P (fun i => x i.succ) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [List.map_cons, phaseBit_cons, termBit_lift, ih]

private def mulZeroTerm {n : ℕ} (t : Term n) (ht : t.1.val < 3) : Term (n + 1) :=
  ⟨⟨t.1.val + 1, by omega⟩, Fin.cases 0 (fun j => (t.2 j).succ)⟩

private theorem termBit_mulZero {n : ℕ} (t : Term n) (ht : t.1.val < 3) (x : Basis (n + 1)) :
    termBit (mulZeroTerm t ht) x = (x 0 && termBit t (fun i => x i.succ)) := by
  simp only [termBit, mulZeroTerm, List.ofFn_succ, List.all_cons, Fin.cases_zero, Fin.cases_succ]
  congr 1
  exact all_ofFn_comp t.2 Fin.succ x

private def mulZeroPhase {n : ℕ} : (P : Phase n) → (∀ t ∈ P, t.1.val < 3) → Phase (n + 1)
  | [], _ => []
  | t :: P, h =>
    mulZeroTerm t (h t (List.mem_cons_self ..)) ::
      mulZeroPhase P (fun s hs => h s (List.mem_cons_of_mem _ hs))

private theorem phaseBit_mulZero {n : ℕ} (P : Phase n) (h : ∀ t ∈ P, t.1.val < 3)
    (x : Basis (n + 1)) :
    phaseBit (mulZeroPhase P h) x = (x 0 && phaseBit P (fun i => x i.succ)) := by
  induction P with
  | nil => simp [mulZeroPhase, phaseBit]
  | cons t P ih =>
    simp only [mulZeroPhase, phaseBit_cons, termBit_mulZero,
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    cases x 0 <;> simp

private theorem mulZeroPhase_arity {n : ℕ} (P : Phase n) (h : ∀ t ∈ P, t.1.val < 3)
    {d : ℕ} (hd : ∀ t ∈ P, t.1.val ≤ d) :
    ∀ t ∈ mulZeroPhase P h, t.1.val ≤ d + 1 := by
  induction P with
  | nil => intro t ht; cases ht
  | cons s P ih =>
    intro t ht
    simp only [mulZeroPhase, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Nat.succ_le_succ (hd s (List.mem_cons_self ..))
    · exact ih _ (fun u hu => hd u (List.mem_cons_of_mem _ hu)) t ht

private def consBit {n : ℕ} (b : Bool) (y : Basis n) : Basis (n + 1) :=
  Fin.cases b y

private theorem consBit_false_linear {n : ℕ} (y z : Basis n) :
    consBit false (xorVec y z) = xorVec (consBit false y) (consBit false z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consBit, xorVec]

private theorem consBit_true_eq {n : ℕ} (y : Basis n) :
    consBit true y = xorVec (consBit false y) (unitVec 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consBit, xorVec, unitVec]

private theorem consBit_eta {n : ℕ} (x : Basis (n + 1)) :
    consBit (x 0) (fun i => x i.succ) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consBit]

/-- Every Boolean function of algebraic degree `d ≤ 3` is realized by an
explicit `Phase` whose monomials have degree at most `d`. -/
private theorem exists_phase_of_degree {n : ℕ} :
    ∀ {d : ℕ} (_ : d ≤ 3) (f : Basis n → Bool), Degree d f →
      ∃ P : Phase n, (∀ t ∈ P, t.1.val ≤ d) ∧ ∀ x, phaseBit P x = f x := by
  induction n with
  | zero =>
    intro d _ f _
    by_cases h0 : f (zeroVec 0)
    · refine ⟨[⟨⟨0, by decide⟩, Fin.elim0⟩], ?_, ?_⟩
      · intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        exact Nat.zero_le d
      · intro x
        have hx : x = zeroVec 0 := Subsingleton.elim _ _
        subst hx
        simp [phaseBit, h0]
    · refine ⟨[], ?_, ?_⟩
      · intro t ht; cases ht
      · intro x
        have hx : x = zeroVec 0 := Subsingleton.elim _ _
        subst hx
        simp [phaseBit, Bool.eq_false_iff.mpr h0]
  | succ n ih =>
    intro d hd f hf
    let f₀ : Basis n → Bool := fun y => f (consBit false y)
    let f₁ : Basis n → Bool := fun y => f (consBit true y)
    have hf₀ : Degree d f₀ := hf.pull (consBit false) consBit_false_linear
    obtain ⟨P₀, hP₀a, hP₀e⟩ := ih hd f₀ hf₀
    cases d with
    | zero =>
      refine ⟨P₀.map liftTerm, ?_, ?_⟩
      · intro t ht
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        exact hP₀a s hs
      · intro x
        rw [phaseBit_lift, hP₀e]
        exact hf (consBit false (fun i => x i.succ)) x
    | succ d' =>
      let g : Basis n → Bool := fun y => xor (f₀ y) (f₁ y)
      have hg_eq : g = fun y => bDeriv f (unitVec 0) (consBit false y) := by
        funext y
        simp only [g, f₀, f₁, bDeriv, consBit_true_eq]
      have hg : Degree d' g := by
        rw [hg_eq]
        exact (hf (unitVec 0)).pull (consBit false) consBit_false_linear
      obtain ⟨P₁, hP₁a, hP₁e⟩ := ih (by omega : d' ≤ 3) g hg
      have hlt : ∀ t ∈ P₁, t.1.val < 3 := fun t ht => lt_of_le_of_lt (hP₁a t ht) (by omega)
      refine ⟨P₀.map liftTerm ++ mulZeroPhase P₁ hlt, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
          exact hP₀a s hs
        · exact mulZeroPhase_arity P₁ hlt hP₁a t ht
      · intro x
        rw [phaseBit_append, phaseBit_lift, phaseBit_mulZero, hP₀e, hP₁e]
        have heta := consBit_eta x
        cases hx0 : x 0
        · simp only [Bool.false_and, Bool.xor_false, f₀]
          rw [← hx0, heta]
        · simp only [Bool.true_and, g, f₀, f₁]
          rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, ← hx0, heta]

theorem exists_phase_of_degree_three {n : ℕ} (f : Basis n → Bool) (hf : Degree 3 f) :
    ∃ P : Phase n, ∀ x, phaseBit P x = f x :=
  let ⟨P, _, hP⟩ := exists_phase_of_degree (le_refl 3) f hf
  ⟨P, hP⟩

end Representation

section BentCorrelation

private theorem sign_sq_int (b : Bool) : sign b * sign b = 1 := by
  cases b <;> rfl

theorem bent_dual_bilinearSum {m : ℕ} {f g : Basis (2 * m) → Bool}
    (hdual : IsBentDual f g) :
    bilinearSum f g = (2 : ℤ) ^ (3 * m) := by
  have h1 : bilinearSum f g = ∑ y : Basis (2 * m), walsh (fun x => sign (f x)) y * sign (g y) := by
    unfold bilinearSum walsh
    apply sum_congr rfl
    intro y _
    rw [sum_mul]
  rw [h1]
  have h2 : ∀ y : Basis (2 * m),
      walsh (fun x => sign (f x)) y * sign (g y) = (2 : ℤ) ^ m := by
    intro y
    rw [hdual y, mul_assoc, sign_sq_int, mul_one]
  simp_rw [h2]
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [← pow_add]
  congr 1
  omega

theorem bent_dual_correlation {m : ℕ} {P Q : Phase (2 * m)}
    (hdual : IsBentDual (phaseBit P) (phaseBit Q)) :
    (walshCorrelation P Q) = 1 := by
  rw [walshCorrelation, bent_dual_bilinearSum hdual]
  have hsq : Real.sqrt ((2 : ℝ) ^ (2 * m)) = (2 : ℝ) ^ m := by
    rw [show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm]]
    exact Real.sqrt_sq (by positivity)
  rw [hsq, ← pow_mul, mul_comm m 3]
  push_cast
  exact div_self (by positivity)

theorem Frame.L_linear {n m : ℕ} (B : Frame n m) (u v : Basis m × Basis m) :
    B.L (xorVec u.1 v.1, xorVec u.2 v.2) = xorVec (B.L u) (B.L v) := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  funext j
  obtain ⟨⟨y, t⟩, hy⟩ := B.R.surjective (unitVec j)
  have h1 := B.dot (xorVec u1 v1) (xorVec u2 v2) y t
  have h2 := B.dot u1 u2 y t
  have h3 := B.dot v1 v2 y t
  rw [hy, dotB_unit_right] at h1 h2 h3
  rw [xorVec, h1, h2, h3, dotB_xor_left, dotB_xor_left]
  cases dotB u1 y <;> cases dotB v1 y <;> cases dotB u2 t <;> cases dotB v2 t <;> rfl

end BentCorrelation

/-- **Theorem A (Exact classification).** Every cubic bent Boolean function on
`𝔽₂^{2m}` whose Walsh dual is also cubic lies in the completed
Maiorana–McFarland class `M#`. -/
theorem cubic_bent_cubic_dual_mem_Msharp {m : ℕ}
    (f g : Basis (2 * m) → Bool)
    (hf : Degree 3 f) (hg : Degree 3 g)
    (hdual : IsBentDual f g) :
    InCompletedMM f := by
  obtain ⟨P, hP⟩ := exists_phase_of_degree_three f hf
  obtain ⟨Q, hQ⟩ := exists_phase_of_degree_three g hg
  have hdualPQ : IsBentDual (phaseBit P) (phaseBit Q) := by
    intro y
    have hfn : (fun x => sign (phaseBit P x)) = fun x => sign (f x) := by
      funext x; rw [hP]
    rw [hfn, hQ, hdual y]
  have hcorr : (walshCorrelation P Q) = 1 := bent_dual_correlation hdualPQ
  have hloss : 1 - (walshCorrelation P Q) ^ 2 ≤ 1 / (2 : ℝ) ^ 30 := by
    rw [hcorr]; norm_num
  let F : Family (2 * m) 0 := ⟨fun _ => P, fun _ => Q⟩
  let r := (walshCorrelation P Q)
  have hbud : Budget r F.corr := by
    simp only [Budget, F, Family.corr, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  obtain ⟨m', B, hb⟩ := Bridge.splitting.frame (Bridge.splitting.start P Q) hbud hloss
  have hm' : m' = m := by
    have hcard := Fintype.card_congr B.L
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    rw [← pow_add] at hcard
    have heq := Nat.pow_right_injective (by decide : 1 < 2) hcard
    omega
  subst m'
  have hflat : Flat (fun x z => f (B.L (x, z))) := by
    intro x y z
    simpa only [F, hP] using hb (zeroVec 0) x y z
  obtain ⟨π₀, hform⟩ := hflat.form
  let h : Basis m → Bool := fun z => f (B.L (zeroVec m, z))
  have hsurj : Function.Surjective π₀ := by
    intro a
    by_contra hnone
    push Not at hnone
    have hw : walsh (fun w => sign (f w)) (B.R (a, zeroVec m)) = 0 := by
      unfold walsh
      rw [← Equiv.sum_comp B.L, Fintype.sum_prod_type, sum_comm]
      apply sum_eq_zero
      intro z _
      have horth : ∑ x : Basis m, sign (dotB (π₀ z) x) * sign (dotB a x) =
          if π₀ z = a then (2 : ℤ) ^ m else 0 := WalshFiber.orthogonal _ _
      have hterm : ∑ x : Basis m, sign (f (B.L (x, z))) * sign (dotB (B.L (x, z)) (B.R (a, zeroVec m))) =
          sign (h z) * ∑ x : Basis m, sign (dotB (π₀ z) x) * sign (dotB a x) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        rw [hform x z, B.dot, dotB_zero_right, Bool.xor_false, sign_bxor, dot_symm x (π₀ z),
          dot_symm x a]
        ring
      rw [hterm, horth, ite_eq_right_iff.mpr fun heq => (hnone z heq).elim, mul_zero]
    rw [hdual (B.R (a, zeroVec m))] at hw
    have hne : (2 : ℤ) ^ m * sign (g (B.R (a, zeroVec m))) ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero m (by decide))
      cases g (B.R (a, zeroVec m)) <;> decide
    exact hne hw
  have hbij : Function.Bijective π₀ := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨B.L, B.L_linear, Equiv.ofBijective π₀ hbij, h, fun x z => hform x z⟩

/-- Dillon's M-subspace formulation of Theorem A: there is an `m`-dimensional
linear subspace of `𝔽₂^{2m}` on which every second-order derivative of `f`
vanishes identically. -/
theorem cubic_bent_cubic_dual_exists_Msubspace {m : ℕ}
    (f g : Basis (2 * m) → Bool)
    (hf : Degree 3 f) (hg : Degree 3 g)
    (hdual : IsBentDual f g) :
    ∃ (L : Basis m × Basis m ≃ Basis (2 * m)),
      (∀ u v, L (xorVec u.1 v.1, xorVec u.2 v.2) = xorVec (L u) (L v)) ∧
      ∀ a b : Basis m, ∀ x : Basis (2 * m),
        bDeriv (bDeriv f (L (a, zeroVec m))) (L (b, zeroVec m)) x = false := by
  obtain ⟨L, hL, π, h, hform⟩ := cubic_bent_cubic_dual_mem_Msharp f g hf hg hdual
  refine ⟨L, hL, fun a b x => ?_⟩
  obtain ⟨⟨u, z⟩, rfl⟩ := L.surjective x
  have h1 : xorVec (L (u, z)) (L (b, zeroVec m)) = L (xorVec u b, z) := by
    rw [← hL, xorVec_zero_right]
  have h2 : xorVec (L (u, z)) (L (a, zeroVec m)) = L (xorVec u a, z) := by
    rw [← hL, xorVec_zero_right]
  have h3 : xorVec (L (xorVec u b, z)) (L (a, zeroVec m)) = L (xorVec (xorVec u b) a, z) := by
    rw [← hL, xorVec_zero_right]
  simp only [bDeriv, h1, h2, h3, hform, dotB_xor_left]
  cases dotB u (π z) <;> cases dotB a (π z) <;> cases dotB b (π z) <;> cases h z <;> rfl

section RadicalFreeSixDvd

theorem walsh_deriv_duality {m : ℕ} {f g : Basis (2 * m) → Bool}
    (hdual : IsBentDual f g) (a b : Basis (2 * m)) :
    derivWalsh g b a = sign (dotB a b) * derivWalsh f a b := by
  unfold derivWalsh
  have hmul : (2 : ℤ) ^ (2 * m) * walsh (fun y => sign (bDeriv g b y)) a =
      (2 : ℤ) ^ (2 * m) * (sign (dotB a b) * walsh (fun x => sign (bDeriv f a x)) b) := by
    have lhs_expand :
        (2 : ℤ) ^ (2 * m) * walsh (fun y => sign (bDeriv g b y)) a =
        ∑ x : Basis (2 * m), ∑ z : Basis (2 * m),
          sign (f x) * sign (f z) * sign (dotB z b) *
            ∑ y : Basis (2 * m), sign (dotB (xorVec (xorVec x z) a) y) := by
      rw [walsh, mul_sum]
      have hterm : ∀ y : Basis (2 * m),
          (2 : ℤ) ^ (2 * m) * (sign (bDeriv g b y) * sign (dotB y a)) =
          ∑ x : Basis (2 * m), ∑ z : Basis (2 * m),
            sign (f x) * sign (f z) * sign (dotB z b) * sign (dotB (xorVec (xorVec x z) a) y) := by
        intro y
        have hw1 := hdual y
        have hw2 := hdual (xorVec y b)
        have hprod : walsh (fun x => sign (f x)) y * walsh (fun z => sign (f z)) (xorVec y b) =
            (2 : ℤ) ^ (2 * m) * sign (bDeriv g b y) := by
          rw [hw1, hw2, bDeriv, sign_bxor]
          have hp : (2 : ℤ) ^ m * (2 : ℤ) ^ m = (2 : ℤ) ^ (2 * m) := by
            rw [← pow_add, two_mul]
          calc
            (2 : ℤ) ^ m * sign (g y) * ((2 : ℤ) ^ m * sign (g (xorVec y b)))
              = ((2 : ℤ) ^ m * (2 : ℤ) ^ m) * (sign (g y) * sign (g (xorVec y b))) := by ring
            _ = (2 : ℤ) ^ (2 * m) * (sign (g y) * sign (g (xorVec y b))) := by rw [hp]
        rw [← mul_assoc, ← hprod]
        unfold walsh
        rw [sum_mul, sum_mul]
        apply sum_congr rfl
        intro x _
        rw [mul_sum, sum_mul]
        apply sum_congr rfl
        intro z _
        rw [dotB_xor_right, dotB_xor_left, dotB_xor_left, sign_bxor, sign_bxor, sign_bxor,
          dot_symm y a]
        ring
      simp_rw [hterm]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [mul_sum]
    rw [lhs_expand]
    have horth : ∀ x z : Basis (2 * m),
        ∑ y : Basis (2 * m), sign (dotB (xorVec (xorVec x z) a) y) =
          if z = xorVec x a then (2 : ℤ) ^ (2 * m) else 0 := by
      intro x z
      rw [character_sum]
      have hiff : xorVec (xorVec x z) a = zeroVec (2 * m) ↔ z = xorVec x a := by
        constructor
        · intro heq
          funext i
          have hi := congrFun heq i
          simp only [xorVec, zeroVec] at hi ⊢
          revert hi
          generalize x i = bx; generalize z i = bz; generalize a i = ba
          exact (show ∀ bx bz ba : Bool, xor (xor bx bz) ba = false → bz = xor bx ba by decide)
            bx bz ba
        · intro heq
          subst heq
          funext i
          simp only [xorVec, zeroVec]
          cases x i <;> cases a i <;> rfl
      rw [if_congr hiff rfl rfl]
    simp_rw [horth, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [walsh, mul_sum, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [bDeriv, sign_bxor, dotB_xor_left, sign_bxor, dot_symm a b]
    ring
  exact mul_left_cancel₀ (pow_ne_zero (2 * m) (by decide)) hmul

private theorem const_of_walsh_abs_eq {n : ℕ} (h : Basis n → Bool)
    (heq : |walsh (fun x => sign (h x)) (zeroVec n)| = (2 : ℤ) ^ n) :
    ∀ x y : Basis n, h x = h y := by
  have hsum : |∑ x : Basis n, sign (h x)| = (2 : ℤ) ^ n := by
    simpa [walsh, dotB_zero_right, sign] using heq
  have hcard : (Fintype.card (Basis n) : ℤ) = (2 : ℤ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rcases abs_eq (pow_nonneg (by decide : (0 : ℤ) ≤ 2) n) |>.mp hsum with hpos | hneg
  · have hall : ∀ x : Basis n, h x = false := by
      intro x
      by_contra hx
      have hxt : h x = true := Bool.eq_true_of_not_eq_false hx
      have hle : ∑ y : Basis n, sign (h y) ≤ ∑ y : Basis n, (if y = x then (-1 : ℤ) else 1) := by
        apply sum_le_sum
        intro y _
        split_ifs with hy
        · subst hy; simp [hxt, sign]
        · cases h y <;> decide
      have hval : ∑ y : Basis n, (if y = x then (-1 : ℤ) else 1) = (2 : ℤ) ^ n - 2 := by
        have : ∑ y : Basis n, (if y = x then (-1 : ℤ) else 1) =
            (∑ _y : Basis n, (1 : ℤ)) - 2 := by
          rw [← sum_erase_add _ _ (mem_univ x)]
          simp only [↓reduceIte]
          have hrest : ∑ y ∈ univ.erase x, (if y = x then (-1 : ℤ) else 1) =
              ∑ _y ∈ univ.erase x, (1 : ℤ) :=
            sum_congr rfl fun y hy => by rw [ite_eq_right_iff.mpr fun h' => ((mem_erase.mp hy).1 h').elim]
          rw [hrest, ← sum_erase_add (s := univ) (f := fun _ => (1 : ℤ)) (mem_univ x)]
          ring
        rw [this, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard]
      linarith
    intro x y; rw [hall x, hall y]
  · have hall : ∀ x : Basis n, h x = true := by
      intro x
      by_contra hx
      have hxf : h x = false := Bool.eq_false_of_not_eq_true hx
      have hge : ∑ y : Basis n, (if y = x then (1 : ℤ) else -1) ≤ ∑ y : Basis n, sign (h y) := by
        apply sum_le_sum
        intro y _
        split_ifs with hy
        · subst hy; simp [hxf, sign]
        · cases h y <;> decide
      have hval : ∑ y : Basis n, (if y = x then (1 : ℤ) else -1) = -((2 : ℤ) ^ n) + 2 := by
        have : ∑ y : Basis n, (if y = x then (1 : ℤ) else -1) =
            (∑ _y : Basis n, (-1 : ℤ)) + 2 := by
          rw [← sum_erase_add _ _ (mem_univ x)]
          simp only [↓reduceIte]
          have hrest : ∑ y ∈ univ.erase x, (if y = x then (1 : ℤ) else -1) =
              ∑ _y ∈ univ.erase x, (-1 : ℤ) :=
            sum_congr rfl fun y hy => by rw [ite_eq_right_iff.mpr fun h' => ((mem_erase.mp hy).1 h').elim]
          rw [hrest, ← sum_erase_add (s := univ) (f := fun _ => (-1 : ℤ)) (mem_univ x)]
          ring
        rw [this, sum_const, card_univ, nsmul_eq_mul, mul_neg_one, hcard]
      linarith
    intro x y; rw [hall x, hall y]

private theorem hasNoAffineDerivative_dual {m : ℕ} {f g : Basis (2 * m) → Bool}
    (hdual : IsBentDual f g) (hnad : HasNoAffineDerivative f) :
    HasNoAffineDerivative g := by
  intro b hb hdeg
  let gb := bDeriv g b
  let h₀ (y : Basis (2 * m)) := xor (gb y) (gb (zeroVec (2 * m)))
  have hadd : ∀ x y, h₀ (xorVec x y) = xor (h₀ x) (h₀ y) := by
    intro x y
    have h : xor (gb x) (gb (xorVec x y)) = xor (gb (zeroVec (2 * m))) (gb (xorVec (zeroVec (2 * m)) y)) :=
      hdeg y x (zeroVec (2 * m))
    rw [xorVec_zero_left] at h
    simp only [h₀]
    generalize gb (xorVec x y) = a1 at h ⊢
    generalize gb x = a2 at h ⊢
    generalize gb y = a3 at h ⊢
    generalize gb (zeroVec (2 * m)) = a4 at h ⊢
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> simp_all
  obtain ⟨a, ha_eq⟩ := xor_character h₀ hadd
  have hgb : ∀ y, bDeriv g b y = xor (dotB y a) (bDeriv g b (zeroVec (2 * m))) := by
    intro y
    have := ha_eq y
    simp only [h₀, gb] at this
    rw [← this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hwg : |walsh (fun y => sign (bDeriv g b y)) a| = (2 : ℤ) ^ (2 * m) := by
    unfold walsh
    have hterm : ∀ y : Basis (2 * m),
        sign (bDeriv g b y) * sign (dotB y a) = sign (bDeriv g b (zeroVec (2 * m))) := by
      intro y
      rw [hgb y, sign_bxor, mul_comm (sign (dotB y a)), mul_assoc, sign_sq_int, mul_one]
    simp_rw [hterm]
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by decide : (0 : ℤ) ≤ 2) (2 * m))]
    cases bDeriv g b (zeroVec (2 * m)) <;> simp [sign]
  have hwf : |walsh (fun x => sign (bDeriv f a x)) b| = (2 : ℤ) ^ (2 * m) := by
    change |derivWalsh g b a| = _ at hwg
    rw [walsh_deriv_duality hdual a b, abs_mul] at hwg
    have hs : |sign (dotB a b)| = 1 := by cases dotB a b <;> decide
    rwa [hs, one_mul] at hwg
  have ha_ne : a ≠ zeroVec (2 * m) := by
    intro ha0
    subst ha0
    have hz : walsh (fun x => sign (bDeriv f (zeroVec (2 * m)) x)) b = 0 := by
      unfold walsh
      have hterm : ∀ x : Basis (2 * m),
          sign (bDeriv f (zeroVec (2 * m)) x) * sign (dotB x b) = sign (dotB b x) := by
        intro x
        rw [bDeriv, xorVec_zero_right, Bool.xor_self, show sign false = 1 by rfl, one_mul, dot_symm]
      simp_rw [hterm, character_sum]
      exact ite_eq_right_iff.mpr fun h => (hb h).elim
    rw [hz, abs_zero] at hwf
    exact (pow_ne_zero (2 * m) (by decide : (2 : ℤ) ≠ 0)) hwf.symm
  have hconst : ∀ x y : Basis (2 * m),
      xor (bDeriv f a x) (dotB x b) = xor (bDeriv f a y) (dotB y b) := by
    apply const_of_walsh_abs_eq (fun x => xor (bDeriv f a x) (dotB x b))
    have eqw : walsh (fun x => sign (xor (bDeriv f a x) (dotB x b))) (zeroVec (2 * m)) =
        walsh (fun x => sign (bDeriv f a x)) b := by
      unfold walsh
      apply sum_congr rfl
      intro x _
      dsimp only
      rw [sign_bxor, dotB_zero_right, show sign false = 1 by rfl, mul_one]
    rwa [eqw]
  have hdegf : Degree 1 (bDeriv f a) := by
    intro u x y
    let fa := bDeriv f a
    change xor (fa x) (fa (xorVec x u)) = xor (fa y) (fa (xorVec y u))
    have hx : xor (fa (xorVec x u)) (xor (dotB x b) (dotB u b)) = xor (fa x) (dotB x b) := by
      simpa only [fa, dotB_xor_left] using hconst (xorVec x u) x
    have hy : xor (fa (xorVec y u)) (xor (dotB y b) (dotB u b)) = xor (fa y) (dotB y b) := by
      simpa only [fa, dotB_xor_left] using hconst (xorVec y u) y
    exact (show ∀ p1 p2 p3 p4 q1 q2 q3 : Bool,
      xor p2 (xor q1 q3) = xor p1 q1 → xor p4 (xor q2 q3) = xor p3 q2 →
      xor p1 p2 = xor p3 p4 by decide) _ _ _ _ _ _ _ hx hy
  exact hnad a ha_ne hdegf

private theorem ker_eq_bot_of_hasNoAffineDerivative {n : ℕ} (P : Phase n)
    (hnad : HasNoAffineDerivative (phaseBit P))
    {f : Bridge.Word n → 𝔽} {T : Bridge.Word n →ₗ[𝔽] LinearMap.BilinForm 𝔽 (Bridge.Word n)}
    (cf : Cubic f T)
    (hf : ∀ x, Bridge.bit (phaseBit P x) = f (Bridge.chart (LinearEquiv.refl 𝔽 (Bridge.Word n)) x)) :
    LinearMap.ker T = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  by_contra hu0
  let e := LinearEquiv.refl 𝔽 (Bridge.Word n)
  obtain ⟨u₀, rfl⟩ := (Bridge.chart e).surjective u
  have hu₀ : u₀ ≠ zeroVec n := by
    intro h0
    subst h0
    apply hu0
    funext i; rfl
  have hdeg1 : Degree 1 (bDeriv (phaseBit P) u₀) := by
    intro a x y
    have bit_inj : ∀ b₁ b₂ : Bool, Bridge.bit b₁ = Bridge.bit b₂ → b₁ = b₂ := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> decide
    apply bit_inj
    have hdiff (w : Basis n) :
        Bridge.bit (bDeriv (bDeriv (phaseBit P) u₀) a w) =
          diff (diff f (Bridge.chart e u₀)) (Bridge.chart e a) (Bridge.chart e w) := by
      simp only [bDeriv, Bridge.bit_xor, hf, Bridge.chart_add, diff]
      ring
    rw [hdiff x, hdiff y]
    have h0 (v : Bridge.Word n) : diff (diff f (Bridge.chart e u₀)) (Bridge.chart e a) v =
        diff (diff f (Bridge.chart e u₀)) (Bridge.chart e a) 0 := by
      have hc := cf (Bridge.chart e u₀) (Bridge.chart e a) v
      have ht : T (Bridge.chart e u₀) (Bridge.chart e a) v = 0 := by
        rw [hu]; rfl
      rw [ht, add_zero] at hc
      change diff f (Bridge.chart e u₀) (v + Bridge.chart e a) + diff f (Bridge.chart e u₀) v =
        diff f (Bridge.chart e u₀) (0 + Bridge.chart e a) + diff f (Bridge.chart e u₀) 0
      rw [zero_add, add_comm v (Bridge.chart e a), hc]
      have hself : ∀ z : 𝔽, z + z = 0 := ZModModule.add_self
      calc
        diff f (Bridge.chart e u₀) (Bridge.chart e a) + diff f (Bridge.chart e u₀) v +
            diff f (Bridge.chart e u₀) 0 + diff f (Bridge.chart e u₀) v
          = diff f (Bridge.chart e u₀) (Bridge.chart e a) + diff f (Bridge.chart e u₀) 0 +
              (diff f (Bridge.chart e u₀) v + diff f (Bridge.chart e u₀) v) := by abel
        _ = diff f (Bridge.chart e u₀) (Bridge.chart e a) + diff f (Bridge.chart e u₀) 0 := by
              rw [hself, add_zero]
    rw [h0 (Bridge.chart e x), h0 (Bridge.chart e y)]
  exact hnad u₀ hu₀ hdeg1

/-- Strong induction along the radical-free six-dimensional reduction in `FamilySplitting.lean`:
every radical-free admissible family within the `2^{-30}` budget has width divisible by 6. -/
private theorem radical_free_six_dvd {n : ℕ} :
    ∀ {k : ℕ} {A : Family n k} {W I : Type}
      [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]
      [Fintype W] [Fintype I]
      (M : Bridge.FamilyForms A W I)
      (_ : LinearMap.ker M.T = ⊥) (_ : LinearMap.ker M.U = ⊥)
      {r : ℝ} (_ : Budget r A.corr) (_ : 1 - r ^ 2 ≤ 1 / (2 : ℝ) ^ 30),
      6 ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k A W I _ _ _ _ _ _ M hT hU r hbud hloss
    by_cases hz : n = 0
    · subst hz; exact dvd_zero 6
    have pos : 0 < n := Nat.pos_of_ne_zero hz
    obtain ⟨i, hi, near⟩ := hbud.witness hloss
    have lo : ∀ u ≠ 0, M.T u ≠ 0 := fun u hu eq =>
      hu (by have h : u ∈ LinearMap.ker M.T := eq; rw [hT] at h; exact h)
    have ro : ∀ u ≠ 0, M.U u ≠ 0 := fun u hu eq =>
      hu (by have h : u ∈ LinearMap.ker M.U := eq; rw [hU] at h; exact h)
    have live : M.live (M.σ i) := by simpa [Bridge.FamilyForms.live] using hi
    obtain ⟨H, D, Z, X, C, q, hd, dd, ort, all⟩ := Cutoff.live_subspaces
      (by rw [M.dim]; exact pos : 0 < finrank 𝔽 W) (M.cf (M.σ i)) (M.cg (M.F (M.σ i)))
      M.js lo ro (by rwa [M.loss])
    have atLive (j) (hj : M.live j) :=
      all _ _ (M.cf j) (M.cg (M.F j)) (M.small j hj)
    obtain ⟨rows, base, _⟩ := atLive _ live
    have total (j) : ∃ π : Z ≃ X, M.live j →
        RankZero.Laws M.J (M.f j) (M.g (M.F j)) H D π := by
      by_cases hj : M.live j
      · obtain ⟨_, π, h, _⟩ := atLive j hj
        exact ⟨π, fun _ => h⟩
      exact ⟨base, fun h => (hj h).elim⟩
    choose π laws using total
    obtain ⟨h_chart, t_chart, hx⟩ := Bridge.subspace_charts M.js q.cx hd
    obtain ⟨y_chart, d_chart, dz⟩ := Bridge.subspace_charts M.js q.cz dd
    obtain ⟨l_chart, r_chart, kl⟩ := Bridge.dual_charts q.K (p := finrank 𝔽 C) rfl
    have pair (w v) : q.K (Bridge.chart l_chart w) (Bridge.chart r_chart v) = Bridge.bit (dotB w v) :=
      (q.symm _ _).trans (kl w v)
    obtain ⟨G, s⟩ := Bridge.slices M q π d_chart l_chart r_chart
    have sm := q.smaller ort (hd.symm ▸ (by decide : 0 < 3))
    rw [M.dim] at sm
    let e := d_chart.symm.trans t_chart
    obtain ⟨b⟩ := s.branch ort sm h_chart y_chart t_chart hx dz pair laws
    have hrad : radical M.T C.subtype = ⊥ ∧ radical M.U q.k = ⊥ := by
      apply Cutoff.child_radicals (π (M.σ i)) rows hd dd q.cz q.cx
        (laws _ live).left (laws _ live).right q.K q.symm q.src q.tgt
      intro z
      obtain ⟨z, rfl⟩ := (Bridge.chart d_chart).surjective z
      rw [s.loss pair e]
      exact b.child_loss i hi z
    have hG_dvd : 6 ∣ finrank 𝔽 C :=
      ih (finrank 𝔽 C) sm (s.childForms pair e) hrad.1 hrad.2 (b.inherit_budget hbud) hloss
    have hcard := Fintype.card_congr b.D.L
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    rw [← pow_add, ← pow_add] at hcard
    have hdim : 6 + finrank 𝔽 C = n := by
      have := Nat.pow_right_injective (by decide : 1 < 2) hcard
      omega
    rw [← hdim]
    exact dvd_add (by decide : 6 ∣ 6) hG_dvd

/-- **Radical-free divisibility by 6.** If `f` is a cubic bent function on
`𝔽₂^{2m}` with a cubic Walsh dual `g` and no affine derivatives, then `6 ∣ 2m`
(equivalently `3 ∣ m`). In particular, no such function exists in `10, 14, 16, …`
variables. -/
theorem radical_free_cubic_bent_cubic_dual_six_dvd {m : ℕ}
    (f g : Basis (2 * m) → Bool)
    (hf : Degree 3 f) (hg : Degree 3 g)
    (hdual : IsBentDual f g)
    (hnad : HasNoAffineDerivative f) :
    6 ∣ (2 * m) := by
  obtain ⟨P, hP⟩ := exists_phase_of_degree_three f hf
  obtain ⟨Q, hQ⟩ := exists_phase_of_degree_three g hg
  have hdualPQ : IsBentDual (phaseBit P) (phaseBit Q) := by
    intro y
    have hfn : (fun x => sign (phaseBit P x)) = fun x => sign (f x) := by
      funext x; rw [hP]
    rw [hfn, hQ, hdual y]
  have hnadP : HasNoAffineDerivative (phaseBit P) := by
    intro a ha hd
    have heq : bDeriv (phaseBit P) a = bDeriv f a := by
      funext x; simp [bDeriv, hP]
    rw [heq] at hd
    exact hnad a ha hd
  have hnadQ : HasNoAffineDerivative (phaseBit Q) :=
    hasNoAffineDerivative_dual hdualPQ hnadP
  let e := LinearEquiv.refl 𝔽 (Bridge.Word (2 * m))
  obtain ⟨f', T, cf, hf'⟩ := Bridge.list_tensor P e
  obtain ⟨g', U, cg, hg'⟩ := Bridge.list_tensor Q e
  have hT : LinearMap.ker T = ⊥ := ker_eq_bot_of_hasNoAffineDerivative P hnadP cf hf'
  have hU : LinearMap.ker U = ⊥ := ker_eq_bot_of_hasNoAffineDerivative Q hnadQ cg hg'
  let A : Family (2 * m) 0 := ⟨fun _ => P, fun _ => Q⟩
  let M : Bridge.FamilyForms A (Bridge.Word (2 * m)) (Bridge.Word 0) :=
    ⟨Bridge.standard (2 * m), Bridge.standard_symm, e, e, Bridge.standard_dot,
      toZMod, toZMod_xorVec, id, fun _ => f', fun _ => g', T, U,
      fun _ => cf, fun _ => cg, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ => hf', fun _ => hg'⟩
  have hcorr : (walshCorrelation P Q) = 1 := bent_dual_correlation hdualPQ
  have hloss : 1 - (walshCorrelation P Q) ^ 2 ≤ 1 / (2 : ℝ) ^ 30 := by
    rw [hcorr]; norm_num
  have hbud : Budget (walshCorrelation P Q) A.corr := by
    simp only [Budget, A, Family.corr, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  exact radical_free_six_dvd M hT hU hbud hloss

end RadicalFreeSixDvd

end CubicBentDuals
