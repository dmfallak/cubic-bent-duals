import CubicBentDuals.Preliminaries.Vectors

/-! # Cubic polynomials and affine substitutions -/

namespace CubicBentDuals
open Finset

/-- A monomial in at most three variables. The empty product is one. -/
abbrev Term (n : ℕ) := (d : Fin 4) × (Fin d.val → Fin n)

/-- A sum of monomials over the binary field, allowing repetitions. -/
abbrev Phase (n : ℕ) := List (Term n)

def phaseBit {n} (f : Phase n) (x : Basis n) : Bool :=
  f.foldl (fun b t => xor b ((List.ofFn t.2).all fun i => x i)) false

def termBit {n : ℕ} (τ : Term n) (y : Basis n) : Bool := (List.ofFn τ.2).all fun i => y i

variable {n W : ℕ}

/-- The XOR of a list of bits. -/
def par (l : List Bool) : Bool := l.foldr xor false

@[simp] theorem par_nil : par [] = false := rfl

@[simp] theorem par_cons (b : Bool) (l : List Bool) : par (b :: l) = xor b (par l) := rfl

theorem par_append (l l' : List Bool) : par (l ++ l') = xor (par l) (par l') := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem par_flatMap {α : Type} (l : List α) (g : α → List Bool) :
    par (l.flatMap g) = par (l.map fun a => par (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, par_append, ih]

theorem par_and_left {α : Type} (l : List α) (b : Bool) (h : α → Bool) :
    par (l.map fun a => b && h a) = (b && par (l.map h)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, par_cons, ih]
    cases b <;> simp

theorem par_and_right {α : Type} (l : List α) (b : Bool) (h : α → Bool) :
    par (l.map fun a => h a && b) = (par (l.map h) && b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, par_cons, ih]
    cases b <;> simp

theorem phaseBit_eq_par (f : Phase W) (y : Basis W) :
    phaseBit f y = par (f.map fun τ => termBit τ y) := by
  have h : ∀ (f : Phase W) (b : Bool),
      f.foldl (fun b t => xor b ((List.ofFn t.2).all fun i => y i)) b =
        xor b (par (f.map fun τ => termBit τ y)) := by
    intro f
    induction f with
    | nil => intro b; simp
    | cons τ f ih =>
      intro b
      simp only [List.foldl_cons, List.map_cons, par_cons, ih, termBit, Bool.xor_assoc]
  simpa [phaseBit] using h f false

theorem phaseBit_append (f g : Phase W) (y : Basis W) :
    phaseBit (f ++ g) y = xor (phaseBit f y) (phaseBit g y) := by
  simp only [phaseBit_eq_par, List.map_append, par_append]

/-- Rename the coordinates of a monomial. -/
def mapTerm (e : Fin n → Fin W) (τ : Term n) : Term W := ⟨τ.1, fun t => e (τ.2 t)⟩

theorem all_ofFn_comp {α β : Type} : ∀ {d : ℕ} (idx : Fin d → α) (e : α → β) (p : β → Bool),
    (List.ofFn fun t => e (idx t)).all p = (List.ofFn idx).all fun a => p (e a)
  | 0, _, _, _ => by simp
  | d + 1, idx, e, p => by
    simp only [List.ofFn_succ, List.all_cons]
    rw [all_ofFn_comp (fun t => idx t.succ) e p]

theorem termBit_mapTerm (e : Fin n → Fin W) (τ : Term n) (y : Basis W) :
    termBit (mapTerm e τ) y = termBit τ fun i => y (e i) :=
  all_ofFn_comp τ.2 e _

theorem phaseBit_map (e : Fin n → Fin W) (f : Phase n) (y : Basis W) :
    phaseBit (f.map (mapTerm e)) y = phaseBit f fun i => y (e i) := by
  simp only [phaseBit_eq_par, List.map_map]
  congr 1
  apply List.map_congr_left
  intro τ _
  exact termBit_mapTerm e τ y

/-- Explicit linear phase `∑_{i : a i = true} x_i` realizing `dotB a x`. -/
def linPhase {n : ℕ} (a : Basis n) : Phase n :=
  ((List.finRange n).filter fun i => a i).map fun i => ⟨⟨1, by omega⟩, fun _ => i⟩

theorem phaseBit_linPhase {n : ℕ} (a x : Basis n) :
    phaseBit (linPhase a) x = dotB a x := by
  rw [phaseBit_eq_par]
  have hrec : ∀ l : List (Fin n),
      par ((l.filter fun i => a i).map fun i => (List.ofFn (fun _ : Fin 1 => i)).all fun j => x j) =
      l.foldr (fun i acc => xor (a i && x i) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.filter_cons, List.foldr_cons]
      cases ha : a i with
      | false => simpa [ha] using ih
      | true =>
        simp only [Bool.true_and, par]
        change xor ((List.ofFn (fun _ : Fin 1 => i)).all fun j => x j)
            (par ((rest.filter fun i => a i).map _)) = xor (x i) _
        rw [ih]
        simp [List.ofFn_succ, List.ofFn_zero]
  have hmap :
      ((linPhase a).map fun t => termBit t x) =
      ((List.finRange n).filter fun i => a i).map
        fun i => (List.ofFn (fun _ : Fin 1 => i)).all fun j => x j := by
    unfold linPhase termBit
    rw [List.map_map]
    rfl
  rw [hmap, hrec (List.finRange n)]
  rfl

/-- The `k` bilinear selector monomials `u_i && v_i` on `k + k` coordinates. -/
def pairingPhase (k : ℕ) : Phase (k + k) :=
  (List.finRange k).map fun i => ⟨2, ![Fin.castAdd k i, Fin.natAdd k i]⟩

theorem phaseBit_pairingPhase (k : ℕ) (u v : Basis k) :
    phaseBit (pairingPhase k) (appendBasis u v) = dotB u v := by
  rw [phaseBit_eq_par, pairingPhase, List.map_map]
  have h : ∀ l : List (Fin k),
      par (l.map fun i => termBit (⟨2, ![Fin.castAdd k i, Fin.natAdd k i]⟩ : Term (k + k))
        (appendBasis u v)) =
      l.foldr (fun i acc => xor (u i && v i) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have l1 : appendBasis u v (Fin.castAdd k a) = u a :=
        congrFun (leftBasis_appendBasis u v) a
      have l2 : appendBasis u v (Fin.natAdd k a) = v a :=
        congrFun (rightBasis_appendBasis u v) a
      have tb : termBit (⟨2, ![Fin.castAdd k a, Fin.natAdd k a]⟩ : Term (k + k))
          (appendBasis u v) = (u a && v a) := by
        change ((appendBasis u v (Fin.castAdd k a) && (appendBasis u v (Fin.natAdd k a) && true))) = _
        rw [l1, l2, Bool.and_true]
      simp only [List.map_cons, par_cons, ih, List.foldr_cons, tb]
  exact h (List.finRange k)

/-- Evaluate an optional coordinate (`none` denotes the constant `1`). -/
def optBit {W : ℕ} (y : Basis W) : Option (Fin W) → Bool
  | none => true
  | some w => y w

/-- The word whose bit `i` is the XOR of the optional coordinates in `S i`. -/
def sumOpt {n W : ℕ} (S : Fin n → List (Option (Fin W))) (y : Basis W) : Basis n :=
  fun i => par ((S i).map (optBit y))

/-- All choices of one optional coordinate from each of `d` lists, keeping only coordinate indices. -/
def choicesOpt {W : ℕ} : (d : ℕ) → (Fin d → List (Option (Fin W))) → List (List (Fin W))
  | 0, _ => [[]]
  | d + 1, L =>
    (L 0).flatMap fun a =>
      (choicesOpt d fun t => L t.succ).map fun c =>
        match a with
        | none => c
        | some w => w :: c

theorem choicesOpt_length_le {W : ℕ} : ∀ (d : ℕ) (L : Fin d → List (Option (Fin W)))
    (c : List (Fin W)), c ∈ choicesOpt d L → c.length ≤ d
  | 0, _, c, hc => by
    simp only [choicesOpt, List.mem_singleton] at hc
    subst hc; simp
  | d + 1, L, c, hc => by
    simp only [choicesOpt, List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨a, _, c', hc', rfl⟩
    have hle := choicesOpt_length_le d _ c' hc'
    cases a with
    | none => simp; omega
    | some w => simp; omega

theorem par_choicesOpt {W : ℕ} (y : Basis W) : ∀ (d : ℕ) (L : Fin d → List (Option (Fin W))),
    par ((choicesOpt d L).map fun c => c.all fun i => y i) =
      (List.ofFn L).all fun l => par (l.map (optBit y))
  | 0, L => by simp [choicesOpt]
  | d + 1, L => by
    have inner (a : Option (Fin W)) :
        par (((choicesOpt d fun t => L t.succ).map fun c =>
            match a with | none => c | some w => w :: c).map fun c => c.all fun i => y i) =
        (optBit y a && (List.ofFn fun t => L t.succ).all fun l => par (l.map (optBit y))) := by
      rw [← par_choicesOpt y d fun t => L t.succ, ← par_and_left, List.map_map]
      congr 1
      apply List.map_congr_left
      intro c _
      cases a <;> simp [optBit]
    simp only [choicesOpt, List.map_flatMap, par_flatMap, inner, List.ofFn_succ, List.all_cons]
    exact par_and_right (L 0) _ (optBit y)

/-- Turn a list of coordinates of length `< 4` into a `Term W`. -/
def listToTerm {W : ℕ} (c : List (Fin W)) (h : c.length < 4) : Term W :=
  ⟨⟨c.length, h⟩, fun t => c.get t⟩

theorem termBit_listToTerm {W : ℕ} (c : List (Fin W)) (h : c.length < 4) (y : Basis W) :
    termBit (listToTerm c h) y = c.all fun i => y i := by
  simp only [termBit, listToTerm]
  have hf : List.ofFn (fun t : Fin c.length => c.get t) = c := List.ofFn_get c
  rw [hf]

/-- Substitute affine forms `S` into one monomial `τ` without raising its degree. -/
def substAffineTerm {n W : ℕ} (S : Fin n → List (Option (Fin W))) (τ : Term n) : Phase W :=
  (choicesOpt τ.1.val fun t => S (τ.2 t)).attach.map fun ⟨c, hc⟩ =>
    listToTerm c (Nat.lt_of_le_of_lt (choicesOpt_length_le τ.1.val _ c hc) τ.1.isLt)

/-- Substitute affine forms `S` into a cubic `Phase n`. -/
def substAffine {n W : ℕ} (S : Fin n → List (Option (Fin W))) (g : Phase n) : Phase W :=
  g.flatMap (substAffineTerm S)

theorem phaseBit_substAffine {n W : ℕ} (S : Fin n → List (Option (Fin W)))
    (g : Phase n) (y : Basis W) :
    phaseBit (substAffine S g) y = phaseBit g (sumOpt S y) := by
  simp only [phaseBit_eq_par, substAffine, List.map_flatMap, par_flatMap]
  congr 1
  apply List.map_congr_left
  intro τ _
  have h := par_choicesOpt y τ.1.val fun t => S (τ.2 t)
  rw [all_ofFn_comp τ.2 S fun l => par (l.map (optBit y))] at h
  have map_eq :
      ((substAffineTerm S τ).map fun σ => termBit σ y) =
      (choicesOpt τ.1.val fun t => S (τ.2 t)).map fun c => c.all fun i => y i := by
    simp only [substAffineTerm, List.map_map, Function.comp_def, termBit_listToTerm]
    have hm : ∀ (l : List (List (Fin W))) (f : List (Fin W) → Bool),
        l.attach.map (fun x => f x.1) = l.map f := by
      intro l f
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        exact congrArg (List.cons (f a)) ih
    exact hm (choicesOpt τ.1.val fun t => S (τ.2 t)) (fun c => c.all fun i => y i)
  rw [map_eq]
  simpa [termBit, sumOpt] using h

/-- Constant phase monomial (`[]` for `false`, `[1]` for `true`). -/
def constPhase {W : ℕ} (c : Bool) : Phase W := if c then [⟨0, Fin.elim0⟩] else []

theorem phaseBit_constPhase {W : ℕ} (c : Bool) (y : Basis W) :
    phaseBit (constPhase c) y = c := by
  cases c <;> simp [constPhase, phaseBit]

end CubicBentDuals
