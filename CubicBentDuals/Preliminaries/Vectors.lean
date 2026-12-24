import Mathlib.Tactic

/-! # Binary words, the standard pairing and directional differences -/

namespace CubicBentDuals
open Finset

/-- Binary vectors of length `n`. -/
abbrev Basis (n : ℕ) := Fin n → Bool

/-- XOR fold over `Fin n`. -/
def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f 0) (xorFin n (fun i => f i.succ))

/-- Zero vector in `𝔽₂^n`. -/
def zeroVec (n : Nat) : Basis n := fun _ => false

/-- Pointwise XOR (addition in `𝔽₂^n`). -/
def xorVec {n : Nat} (u v : Basis n) : Basis n := fun i => xor (u i) (v i)

theorem xorVec_comm {n : Nat} (u v : Basis n) : xorVec u v = xorVec v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

theorem xorVec_assoc {n : Nat} (u v w : Basis n) : xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

theorem xorVec_self {n : Nat} (u : Basis n) : xorVec u u = zeroVec n := by
  funext i; exact Bool.xor_self (u i)

theorem xorVec_zero_left {n : Nat} (u : Basis n) : xorVec (zeroVec n) u = u := by
  funext i; exact Bool.false_xor (u i)

theorem xorVec_zero_right {n : Nat} (u : Basis n) : xorVec u (zeroVec n) = u := by
  funext i; exact Bool.xor_false (u i)

/-- Concatenate two bit vectors `u : Basis a` and `v : Basis b` into `Basis (a + b)`. -/
def appendBasis {a b : Nat} (u : Basis a) (v : Basis b) : Basis (a + b) :=
  fun i =>
    if h : i.val < a then u ⟨i.val, h⟩
    else v ⟨i.val - a, by omega⟩

/-- Extract the left `a` bits of `x : Basis (a + b)`. -/
def leftBasis {a b : Nat} (x : Basis (a + b)) : Basis a :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩

/-- Extract the right `b` bits of `x : Basis (a + b)`. -/
def rightBasis {a b : Nat} (x : Basis (a + b)) : Basis b :=
  fun j => x ⟨a + j.val, by omega⟩

theorem leftBasis_appendBasis {a b : Nat} (u : Basis a) (v : Basis b) :
    leftBasis (appendBasis u v) = u := by
  funext i; simp [leftBasis, appendBasis, i.isLt]

theorem rightBasis_appendBasis {a b : Nat} (u : Basis a) (v : Basis b) :
    rightBasis (appendBasis u v) = v := by
  funext j
  have hnot : ¬ (a + j.val < a) := by omega
  simp [rightBasis, appendBasis, hnot]

theorem appendBasis_left_right {a b : Nat} (x : Basis (a + b)) :
    appendBasis (leftBasis x) (rightBasis x) = x := by
  funext i
  unfold appendBasis leftBasis rightBasis
  dsimp only
  split
  · rfl
  · rename_i h
    have hval : a + (i.val - a) = i.val := by omega
    exact congrArg x (Fin.ext hval)

/-- Unit basis vector `e_k ∈ 𝔽₂^n` (`1` at `k`, `0` elsewhere). -/
def unitVec {n : Nat} (k : Fin n) : Basis n :=
  fun i => decide (i = k)

theorem xorVec_eq_zero_iff {n : Nat} (u v : Basis n) : xorVec u v = zeroVec n ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    unfold xorVec zeroVec at hi
    revert hi
    cases u i <;> cases v i <;> simp
  · rintro rfl
    exact xorVec_self u

/-- The pairing `Σ_i u_i · v_i` over `𝔽₂`. -/
def dotB {p : Nat} (u v : Basis p) : Bool :=
  (List.finRange p).foldr (fun i acc => xor (u i && v i) acc) false

private theorem foldr_xor_pointwise {ι : Type} (c c' : ι → Bool) (l : List ι) :
    l.foldr (fun i acc => xor (xor (c i) (c' i)) acc) false =
      xor (l.foldr (fun i acc => xor (c i) acc) false)
        (l.foldr (fun i acc => xor (c' i) acc) false) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons, ih]
    cases c a <;> cases c' a <;> cases l.foldr (fun i acc => xor (c i) acc) false <;>
      cases l.foldr (fun i acc => xor (c' i) acc) false <;> rfl

private theorem foldr_xor_false {ι : Type} (l : List ι) :
    l.foldr (fun _ acc => xor false acc) false = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih]; rfl

private theorem foldr_xor_single {ι : Type} [DecidableEq ι] (c : ι → Bool) (i : ι) (l : List ι)
    (hl : l.Nodup) :
    l.foldr (fun j acc => xor (c j && decide (j = i)) acc) false = (c i && decide (i ∈ l)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hnd := List.nodup_cons.mp hl
    simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
    by_cases ha : a = i
    · subst ha
      simp [hnd.1]
    · have hia : ¬ i = a := fun h => ha h.symm
      simp [ha, hia]

theorem dotB_xor_right {p : Nat} (u v v' : Basis p) :
    dotB u (xorVec v v') = xor (dotB u v) (dotB u v') := by
  have hfun : (fun i acc => xor (u i && xorVec v v' i) acc) =
      (fun i acc => xor (xor (u i && v i) (u i && v' i)) acc) := by
    funext i acc
    unfold xorVec
    cases u i <;> cases v i <;> cases v' i <;> rfl
  unfold dotB
  rw [hfun, foldr_xor_pointwise]

theorem dotB_xor_left {p : Nat} (u u' v : Basis p) :
    dotB (xorVec u u') v = xor (dotB u v) (dotB u' v) := by
  have hfun : (fun i acc => xor (xorVec u u' i && v i) acc) =
      (fun i acc => xor (xor (u i && v i) (u' i && v i)) acc) := by
    funext i acc
    unfold xorVec
    cases u i <;> cases u' i <;> cases v i <;> rfl
  unfold dotB
  rw [hfun, foldr_xor_pointwise]

theorem dotB_zero_left {p : Nat} (v : Basis p) : dotB (zeroVec p) v = false := by
  have hfun : (fun i acc => xor (zeroVec p i && v i) acc) = (fun _ acc => xor false acc) := by
    funext i acc; rfl
  unfold dotB
  rw [hfun, foldr_xor_false]

theorem dotB_zero_right {p : Nat} (u : Basis p) : dotB u (zeroVec p) = false := by
  have hfun : (fun i acc => xor (u i && zeroVec p i) acc) = (fun _ acc => xor false acc) := by
    funext i acc
    unfold zeroVec
    cases u i <;> rfl
  unfold dotB
  rw [hfun, foldr_xor_false]

theorem dotB_unit_right {p : Nat} (u : Basis p) (i : Fin p) : dotB u (unitVec i) = u i := by
  unfold dotB unitVec
  rw [foldr_xor_single (fun j => u j) i _ (List.nodup_finRange p)]
  simp [List.mem_finRange]

theorem dotB_appendBasis {a b : Nat} (u₁ v₁ : Basis a) (u₂ v₂ : Basis b) :
    dotB (appendBasis u₁ u₂) (appendBasis v₁ v₂) = xor (dotB u₁ v₁) (dotB u₂ v₂) := by
  have hfold : ∀ (n : Nat) (f : Fin n → Bool),
      (List.finRange n).foldr (fun i acc => xor (f i) acc) false = xorFin n f := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro f
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
      exact congrArg (xor (f 0)) (ih (fun i => f i.succ))
  have hcongr : ∀ {m : Nat} {f₁ f₂ : Fin m → Bool}, (∀ i, f₁ i = f₂ i) → xorFin m f₁ = xorFin m f₂ := by
    intro m f₁ f₂ h; induction m with | zero => rfl | succ r ihr => simp only [xorFin, h 0]; rw [ihr (fun i => h i.succ)]
  have hlast : ∀ (m : Nat) (f : Fin (m + 1) → Bool),
      xorFin (m + 1) f = xor (xorFin m (fun i => f ⟨i.val, by omega⟩)) (f ⟨m, Nat.lt_succ_self m⟩) := by
    intro m
    induction m with
    | zero => intro f; simp [xorFin]
    | succ m' ihm =>
      intro f
      conv_lhs => unfold xorFin
      conv_rhs => arg 1; unfold xorFin
      rw [ihm (fun i => f i.succ)]
      have h1 : (fun i : Fin m' => (fun j : Fin (m' + 1) => f j.succ) ⟨i.val, by omega⟩) =
          (fun i : Fin m' => (fun j : Fin (m' + 1) => f ⟨j.val, by omega⟩) i.succ) :=
        funext fun i => congrArg f (Fin.ext rfl)
      have h2 : (fun j : Fin (m' + 1) => f ⟨j.val, by omega⟩) 0 = f 0 := congrArg f (Fin.ext rfl)
      have h3 : f (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)).succ =
          f ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ := congrArg f (Fin.ext rfl)
      rw [h1, h2, h3]
      cases f 0 <;> cases xorFin m' (fun i => (fun j : Fin (m' + 1) => f ⟨j.val, by omega⟩) i.succ) <;>
        cases f ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ <;> rfl
  unfold dotB
  rw [hfold, hfold, hfold]
  have hsplit : ∀ (p q : Nat) (g : Fin (p + q) → Bool),
      xorFin (p + q) g = xor (xorFin p (fun i => g ⟨i.val, by omega⟩))
        (xorFin q (fun j => g ⟨p + j.val, by omega⟩)) := by
    intro p q
    induction q with
    | zero =>
      intro g
      change xorFin p g = xor (xorFin p (fun i => g ⟨i.val, by omega⟩)) false
      rw [Bool.xor_false]
      exact hcongr (fun i => rfl)
    | succ q ih =>
      intro g
      change xorFin (p + q + 1) g = _
      rw [hlast (p + q) g, ih (fun i => g ⟨i.val, by omega⟩), hlast q (fun j => g ⟨p + j.val, by omega⟩)]
      generalize xorFin p (fun i => g ⟨i.val, by omega⟩) = x1
      generalize xorFin q (fun j => g ⟨p + j.val, by omega⟩) = x2
      generalize g ⟨p + q, by omega⟩ = x3
      cases x1 <;> cases x2 <;> cases x3 <;> rfl
  rw [hsplit a b]
  congr 1
  · exact hcongr (fun i => by simp [appendBasis, i.isLt])
  · exact hcongr (fun j => by
      have hnot : ¬ (a + j.val < a) := by omega
      simp [appendBasis, hnot])

theorem dot_symm {n : ℕ} (u v : Basis n) : dotB u v = dotB v u := by
  unfold dotB
  congr 1
  funext i b
  rw [Bool.and_comm]

def shift {n : ℕ} (u : Basis n) : Equiv.Perm (Basis n) where
  toFun x := xorVec x u
  invFun x := xorVec x u
  left_inv x := by simp only [xorVec_assoc, xorVec_self, xorVec_zero_right]
  right_inv x := by simp only [xorVec_assoc, xorVec_self, xorVec_zero_right]


theorem sum_appendBasis {k m : ℕ} (f : Basis (k + m) → ℤ) :
    ∑ x, f x = ∑ u : Basis k, ∑ v : Basis m, f (appendBasis u v) := by
  let e : Basis k × Basis m ≃ Basis (k + m) :=
    ⟨fun p => appendBasis p.1 p.2, fun x => (leftBasis x, rightBasis x),
      fun p => by simp [leftBasis_appendBasis, rightBasis_appendBasis],
      appendBasis_left_right⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

/-- Bijection between `Basis n` (`Fin n → Bool`) and `Fin n → ZMod 2`. -/
def toZMod {n : ℕ} : Basis n ≃ (Fin n → ZMod 2) where
  toFun x i := if x i then 1 else 0
  invFun v i := decide (v i = 1)
  left_inv x := by
    funext i
    dsimp only
    have h : ∀ b : Bool, decide ((if b = true then (1 : ZMod 2) else 0) = 1) = b := by decide
    exact h (x i)
  right_inv v := by
    funext i
    dsimp only
    have h : ∀ c : ZMod 2, (if decide (c = 1) = true then (1 : ZMod 2) else 0) = c := by decide
    exact h (v i)

theorem toZMod_zero (n : ℕ) : toZMod (zeroVec n) = 0 := by
  funext i; simp [toZMod, zeroVec]

theorem toZMod_xorVec {n : ℕ} (x y : Basis n) :
    toZMod (xorVec x y) = toZMod x + toZMod y := by
  funext i
  simp only [toZMod, Equiv.coe_fn_mk, xorVec, Pi.add_apply]
  have hb : ∀ a b : Bool,
      (if xor a b then (1 : ZMod 2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
    decide
  exact hb (x i) (y i)

theorem dotB_eq_zmod_sum {n : ℕ} (u v : Basis n) :
    (if dotB u v then (1 : ZMod 2) else 0) = ∑ i : Fin n, toZMod u i * toZMod v i := by
  have hb : ∀ x y : Bool,
      (if xor x y then (1 : ZMod 2) else 0) = (if x then 1 else 0) + (if y then 1 else 0) := by
    decide
  let b2 : Bool → ZMod 2 := fun b => if b then 1 else 0
  have hb' : ∀ x y : Bool, b2 (xor x y) = b2 x + b2 y := hb
  have hrec : ∀ l : List (Fin n),
      b2 (l.foldr (fun i acc => xor (u i && v i) acc) false) =
      (l.map fun i => b2 (u i && v i)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [hb', ih]
  change b2 (dotB u v) = _
  unfold dotB
  rw [hrec (List.finRange n), ← List.sum_toFinset _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = (univ : Finset (Fin n)) := by
    ext i; simp
  rw [hfin]
  apply sum_congr rfl; intro i _
  simp only [b2, toZMod, Equiv.coe_fn_mk]
  cases u i <;> cases v i <;> decide

/-- Directional derivative `D_h F(y) = F(y) ⊕ F(y ⊕ h)`. -/
def bDeriv {n : ℕ} (F : Basis n → Bool) (h : Basis n) : Basis n → Bool :=
  fun y => xor (F y) (F (xorVec y h))

end CubicBentDuals
