import CubicBentDuals

/-!
# A second formulation of the statements

Run `lake env lean audit/Statements.lean` after building the library.
The definitions in the first section use only binary words, finite sums
and differences. The proofs below connect them to the exported theorems.
-/

set_option autoImplicit false

namespace Referee

abbrev V (n : ℕ) := Fin n → Bool

variable {n m : ℕ}

def plus (x y : V n) : V n := fun i => xor (x i) (y i)
def diff (f : V n → Bool) (a x : V n) := xor (f x) (f (plus x a))

def Low (f : V n → Bool) : Prop :=
  ∀ a b c d x, diff (diff (diff (diff f a) b) c) d x = false

def Affine (f : V n → Bool) : Prop :=
  ∀ a b x, diff (diff f a) b x = false

def inner (x y : V n) : Bool :=
  decide ((∑ i, if x i && y i then (1 : ZMod 2) else 0) = 1)

def eps (b : Bool) : ℤ := if b then -1 else 1
def W (f : V n → Bool) (y : V n) := ∑ x, eps (xor (f x) (inner x y))

def Dual (f g : V (2 * m) → Bool) : Prop :=
  ∀ y, W f y = (2 : ℤ)^m * eps (g y)

noncomputable def phi (f g : V n → Bool) : ℝ :=
  (∑ y, W f y * eps (g y) : ℤ) / ((2 : ℝ)^n * Real.sqrt (2^n))

noncomputable def mass (f g : V n → Bool) (c : V n) : ℝ :=
  phi (fun x => xor (f x) (inner c x)) g ^ 2

noncomputable def parity (f g : V n → Bool) (u : V n) : ℝ :=
  ∑ c, (eps (inner u c) : ℝ) * mass f g c

/-! ## Comparison lemmas -/

open CubicBentDuals Finset

theorem inner_eq (x y : V n) : inner x y = dotB x y := by
  have h (i : Fin n) : (if x i && y i then (1 : ZMod 2) else 0) =
      toZMod x i * toZMod y i := by
    simp only [toZMod, Equiv.coe_fn_mk]
    cases x i <;> cases y i <;> decide
  unfold inner
  simp_rw [h, ← dotB_eq_zmod_sum]
  cases dotB x y <;> decide

theorem W_eq (f : V n → Bool) (y : V n) : W f y = walsh (fun x => sign (f x)) y := by
  unfold W walsh
  apply sum_congr rfl
  intro x _
  rw [inner_eq]
  exact sign_bxor _ _

theorem dual_iff (f g : V (2 * m) → Bool) : Dual f g ↔ IsBentDual f g := by
  simp only [Dual, IsBentDual, W_eq, eps, sign]

theorem constant_iff (p : V n → Bool) :
    Degree 0 p ↔ ∀ a x, diff p a x = false := by
  constructor
  · intro h a x
    exact (congrArg (xor (p x)) (h (plus x a) x)).trans (Bool.xor_self _)
  · intro h x y
    have e : plus x (plus x y) = y := by
      funext i
      simp only [plus]
      cases x i <;> cases y i <;> rfl
    have t := h (plus x y) x
    rw [diff, e] at t
    cases hx : p x <;> cases hy : p y <;> simp_all only [Bool.xor_true, Bool.xor_false,
      Bool.not_false, Bool.true_eq_false]

theorem low_iff (f : V n → Bool) : Low f ↔ Degree 3 f := by
  change Low f ↔ ∀ a b c, Degree 0 (diff (diff (diff f a) b) c)
  simp only [Low, constant_iff]

theorem affine_iff (p : V n → Bool) : Affine p ↔ Degree 1 p := by
  change Affine p ↔ ∀ a, Degree 0 (diff p a)
  simp only [Affine, constant_iff]

theorem affine_form (p : V n → Bool) :
    Affine p ↔ ∃ (s : V n) (r : Bool), ∀ x, p x = xor (inner x s) r := by
  constructor
  · intro h
    let z : V n := fun _ => false
    have add (x y : V n) : xor (p (xorVec x y)) (p z) =
        xor (xor (p x) (p z)) (xor (p y) (p z)) := by
      have eq := h y x z
      change xor (xor (p (zeroVec n)) (p (xorVec (zeroVec n) y)))
        (xor (p (xorVec (zeroVec n) x)) (p (xorVec (xorVec (zeroVec n) x) y))) = false at eq
      rw [xorVec_zero_left, xorVec_zero_left] at eq
      exact (show ∀ a b c d : Bool, xor (xor a b) (xor c d) = false →
        xor d a = xor (xor c a) (xor b a) by decide) _ _ _ _ eq
    obtain ⟨s, hs⟩ := xor_character (fun x => xor (p x) (p z)) add
    refine ⟨s, p z, fun x => ?_⟩
    rw [inner_eq, ← hs, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rintro ⟨s, r, e⟩
    intro a b x
    change bDeriv (bDeriv p a) b x = false
    simp only [bDeriv, e, inner_eq, dotB_xor_left]
    cases dotB x s <;> cases dotB a s <;> cases dotB b s <;> cases r <;> rfl

theorem phi_eq (f g : V n → Bool) : phi f g = functionCorrelation f g := by
  have h : Real.sqrt ((2:ℝ)^n)^3 = (2:ℝ)^n * Real.sqrt (2^n) := by
    rw [pow_succ, Real.sq_sqrt (by positivity)]
  simp only [phi, functionCorrelation, h, W_eq, walsh, sum_mul, bilinearSum, eps, sign]

/-! ## Classification and the cosets of the embedded subspace -/

theorem A (f g : V (2 * m) → Bool) (hf : Low f) (hg : Low g) (h : Dual f g) :
    ∃ L : V m × V m ≃ V (2 * m),
      (∀ u v, L (plus u.1 v.1, plus u.2 v.2) = plus (L u) (L v)) ∧
      ∃ (π : V m → V m) (r : V m → Bool), Function.Bijective π ∧
        ∀ x z, f (L (x,z)) = xor (inner x (π z)) (r z) := by
  obtain ⟨L, add, π, r, eq⟩ := cubic_bent_cubic_dual_mem_Msharp f g
    ((low_iff f).mp hf) ((low_iff g).mp hg) ((dual_iff f g).mp h)
  exact ⟨L, add, π, r, π.bijective, fun x z => by rw [inner_eq]; exact eq x z⟩

theorem A_cosets (f g : V (2 * m) → Bool) (hf : Low f) (hg : Low g) (h : Dual f g) :
    ∃ ι : V m → V (2 * m), Function.Injective ι ∧
      (∀ u v, ι (plus u v) = plus (ι u) (ι v)) ∧
      ∀ x, ∃ (s : V m) (r : Bool), ∀ u, f (plus x (ι u)) = xor (inner u s) r := by
  obtain ⟨L, add, van⟩ := cubic_bent_cubic_dual_exists_Msubspace f g
    ((low_iff f).mp hf) ((low_iff g).mp hg) ((dual_iff f g).mp h)
  let ι := fun u => L (u, zeroVec m)
  have linear (u v) : ι (plus u v) = plus (ι u) (ι v) := by
    have e := add (u, zeroVec m) (v, zeroVec m)
    simp only [xorVec_self] at e
    exact e
  refine ⟨ι, fun _ _ e => congrArg Prod.fst (L.injective e), linear, ?_⟩
  intro x
  apply (affine_form (fun u => f (plus x (ι u)))).mp
  intro a b u
  have assoc (p q r : V (2*m)) : plus p (plus q r) = plus (plus p q) r :=
    (xorVec_assoc p q r).symm
  simp only [diff, linear, assoc]
  exact van a b (plus x (ι u))

theorem A_div (f g : V (2 * m) → Bool) (hf : Low f) (hg : Low g) (h : Dual f g)
    (free : ∀ a, a ≠ (fun _ => false) →
      ¬ ∃ (s : V (2*m)) (r : Bool), ∀ x, diff f a x = xor (inner x s) r) :
    6 ∣ 2 * m := by
  apply radical_free_cubic_bent_cubic_dual_six_dvd f g
    ((low_iff f).mp hf) ((low_iff g).mp hg) ((dual_iff f g).mp h)
  exact fun a ha e => free a ha ((affine_form _).mp ((affine_iff _).mpr e))

/-! ## Isolation for functions without a chosen polynomial representation -/

theorem B (f g : V n → Bool) (hf : Low f) (hg : Low g)
    (loss : 1 - |phi f g|^2 ≤ 1/(2:ℝ)^30) : |phi f g| = 1 := by
  rw [sq_abs, phi_eq] at loss
  rw [phi_eq]
  exact (unit_isolation_functions f g ((low_iff f).mp hf) ((low_iff g).mp hg) loss).1

theorem mass_eq (P Q : Phase n) (c : V n) :
    mass (phaseBit P) (phaseBit Q) c = weight P Q c := by
  rw [mass, phi_eq, weight_shift]
  have shifted : (fun x => xor (phaseBit P x) (inner c x)) =
      phaseBit (P ++ linPhase c) := by
    funext x
    rw [inner_eq, phaseBit_append, phaseBit_linPhase]
  rw [shifted]
  rfl

theorem parity_eq (P Q : Phase n) (u : V n) :
    parity (phaseBit P) (phaseBit Q) u = check P Q u := by
  simp only [parity, check, inner_eq, mass_eq, eps, sign]

theorem represent (f : V n → Bool) : Low f ↔ ∃ P : Phase n, f = phaseBit P := by
  rw [low_iff]
  constructor
  · intro h
    obtain ⟨P, e⟩ := exists_phase_of_degree_three f h
    exact ⟨P, (funext e).symm⟩
  · rintro ⟨P, rfl⟩
    exact degree_subst (d := 1) P (fun x => x) degree_coord

theorem signed_gap (f g : V n → Bool) (hf : Low f) (hg : Low g) (u : V n) :
    parity f g u = 1 ∨ parity f g u = -1 ∨ 1 - parity f g u ^ 2 > 1/(2:ℝ)^30 := by
  obtain ⟨P, rfl⟩ := (represent f).mp hf
  obtain ⟨Q, rfl⟩ := (represent g).mp hg
  rw [parity_eq]
  exact signed_check_gap P Q u

theorem extend (f g : V n → Bool) (hf : Low f) (hg : Low g)
    (S : Finset (V n)) (u : V n) (b : Bool)
    (large : 1 - 1/(2:ℝ)^32 ≤ ∑ c ∈ S, mass f g c)
    (eq : ∀ c ∈ S, inner u c = b) :
    ∀ c, mass f g c ≠ 0 → inner u c = b := by
  obtain ⟨P, rfl⟩ := (represent f).mp hf
  obtain ⟨Q, rfl⟩ := (represent g).mp hg
  simp only [inner_eq, mass_eq] at large eq ⊢
  exact support_parity P Q S large u b eq

theorem concentrate (f g : V n → Bool) (hf : Low f) (hg : Low g)
    (S U : Finset (V n)) (b : V n → Bool)
    (flat : ∀ c, c ∈ S ↔ ∀ u ∈ U, inner u c = b u)
    (large : 1 - 1/(2:ℝ)^32 ≤ ∑ c ∈ S, mass f g c) :
    ∀ c, mass f g c ≠ 0 → c ∈ S := by
  obtain ⟨P, rfl⟩ := (represent f).mp hf
  obtain ⟨Q, rfl⟩ := (represent g).mp hg
  simp only [inner_eq, mass_eq] at flat large ⊢
  exact exact_concentration P Q S U b flat large

#print axioms A
#print axioms A_cosets
#print axioms A_div
#print axioms B
#print axioms signed_gap
#print axioms extend
#print axioms concentrate

end Referee
