import CubicBentDuals.Isolation.Doubled

/-!
# Degree and minimum weight on binary words

The finite-difference test works for arbitrary widths, including width
zero. The substitution lemma accounts for repeated variables in a term.
-/

namespace CubicBentDuals
open Finset
variable {n k : ℕ}

/-- Upper bound on algebraic degree. -/
def Degree : ℕ → (Basis n → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ a, Degree d (bDeriv f a)

variable {f g : Basis n → Bool} {d e : ℕ}

theorem degree_const (d : ℕ) (c : Bool) : Degree d (fun _ : Basis n => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ => ih (xor c c)

theorem Degree.step (h : Degree d f) : Degree (d+1) f := by
  induction d generalizing f with
  | zero =>
    intro a x y
    unfold bDeriv
    rw [h x y, h (xorVec x a) (xorVec y a)]
  | succ d ih => exact fun a => ih (h a)

theorem Degree.mono (h : Degree d f) (le : d ≤ e) : Degree e f := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Degree.add (hf : Degree d f) (hg : Degree d g) : Degree d (fun x => xor (f x) (g x)) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ xor (hf x y) (hg x y)
  | succ d ih =>
    intro a
    have eq : bDeriv (fun x => xor (f x) (g x)) a =
        fun x => xor (bDeriv f a x) (bDeriv g a x) := by
      funext x
      simp only [bDeriv]
      cases f x <;> cases f (xorVec x a) <;> cases g x <;> cases g (xorVec x a) <;> rfl
    rw [eq]
    exact ih (hf a) (hg a)

theorem Degree.translate (h : Degree d f) (a : Basis n) :
    Degree d (fun x => f (xorVec x a)) := by
  induction d generalizing f with
  | zero => exact fun x y => h _ _
  | succ d ih =>
    intro t
    have eq : bDeriv (fun x => f (xorVec x a)) t = fun x => bDeriv f t (xorVec x a) := by
      funext x
      simp only [bDeriv, xorVec_assoc, xorVec_comm t a]
    rw [eq]
    exact ih (h t)

theorem Degree.mul (hf : Degree d f) (hg : Degree e g) :
    Degree (d+e) (fun x => f x && g x) := by
  induction d generalizing e f g with
  | zero =>
    have eq : (fun x => f x && g x) = fun x => f (zeroVec n) && g x := by
      funext x; rw [hf x (zeroVec n)]
    rw [eq, Nat.zero_add]
    cases f (zeroVec n) <;> simp [degree_const, hg]
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      have eq : (fun x => f x && g x) = fun x => f x && g (zeroVec n) := by
        funext x; rw [hg x (zeroVec n)]
      rw [eq, Nat.add_zero]
      cases g (zeroVec n) <;> simp [degree_const, hf]
    | succ e jh =>
      intro a
      have eq : bDeriv (fun x => f x && g x) a =
          fun x => xor (bDeriv f a x && g (xorVec x a)) (f x && bDeriv g a x) := by
        funext x
        simp only [bDeriv]
        cases f x <;> cases f (xorVec x a) <;> cases g x <;> cases g (xorVec x a) <;> rfl
      rw [eq]
      have h := ih (hf a) (hg.translate a)
      rw [show d+(e+1) = d+1+e by omega] at h
      exact h.add (jh (hg a))

theorem degree_coord (i : Fin n) : Degree 1 (fun x : Basis n => x i) := by
  intro a x y
  simp only [bDeriv, xorVec]
  cases x i <;> cases y i <;> cases a i <;> rfl

theorem degree_dot (a : Basis n → Basis k) (b : Basis n → Basis k)
    (ha : ∀ j, Degree d (fun x => a x j)) (hb : ∀ j, Degree e (fun x => b x j)) :
    Degree (d+e) (fun x => dotB (a x) (b x)) := by
  unfold dotB
  induction List.finRange k with
  | nil => exact degree_const _ _
  | cons j l ih => exact ((ha j).mul (hb j)).add ih

theorem degree_subst (p : Phase k) (a : Basis n → Basis k)
    (h : ∀ j, Degree d (fun x => a x j)) :
    Degree (3*d) (fun x => phaseBit p (a x)) := by
  have prod (l : List (Fin k)) : Degree (l.length*d) (fun x => l.all (a x)) := by
    induction l with
    | nil => exact degree_const _ _
    | cons j l ih =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact (h j).mul ih
  simp_rw [phaseBit_eq_par]
  induction p with
  | nil => exact degree_const _ _
  | cons t p ih =>
    have le : (List.ofFn t.2).length ≤ 3 := by rw [List.length_ofFn]; exact Nat.le_of_lt_succ t.1.isLt
    exact ((prod _).mono (Nat.mul_le_mul_right d le)).add ih

/-- A nonempty level set has relative weight at least 2^(-d). -/
theorem Degree.weight (h : Degree d f) (b : Bool) (hit : ∃ x, f x = b) :
    Fintype.card (Basis n) ≤ 2^d * (∑ x, if f x = b then 1 else 0 : ℕ) := by
  induction d generalizing f b with
  | zero =>
    obtain ⟨x,rfl⟩ := hit
    simp [show ∀ y, f y = f x from fun y => h y x]
  | succ d ih =>
    by_cases all : ∀ x, f x = b
    · simp only [all, ↓reduceIte, sum_const, card_univ, smul_eq_mul, mul_one]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    push Not at all
    obtain ⟨y,hy⟩ := all
    obtain ⟨x,hx⟩ := hit
    let a := xorVec x y
    have nonzero : ∃ z, bDeriv f a z = true := by
      refine ⟨x, ?_⟩
      rw [bDeriv, show xorVec x a = y by unfold a; rw [← xorVec_assoc, xorVec_self,
        xorVec_zero_left], hx]
      cases b <;> cases e : f y <;> simp_all
    let w (z : Basis n) := if f z = b then 1 else 0
    have upper (z : Basis n) : (if bDeriv f a z = true then 1 else 0) ≤ w z + w (xorVec z a) := by
      simp only [w, bDeriv]
      exact (show ∀ r s t : Bool, (if xor r s = true then 1 else 0) ≤
        (if r = t then 1 else 0) + (if s = t then 1 else 0) by decide) _ _ _
    have count := sum_le_sum (s := univ) (fun z _ => upper z)
    have perm : ∑ z, w (xorVec z a) = ∑ z, w z := Equiv.sum_comp (shift a) w
    rw [sum_add_distrib, perm, ← two_mul] at count
    rw [pow_succ, mul_assoc]
    exact (ih (h a) true nonzero).trans (Nat.mul_le_mul_left _ count)

end CubicBentDuals
