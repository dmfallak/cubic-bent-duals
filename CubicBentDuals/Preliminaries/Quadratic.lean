import CubicBentDuals.Preliminaries.Phases

/-! # Quadratic derivatives of cubic monomial sums -/

namespace CubicBentDuals
open Finset

/-- Semantic quadraticity: every directional derivative `x ↦ q(x) ⊕ q(x ⊕ a)` is affine. -/
def IsQuadratic {n : ℕ} (q : Basis n → Bool) : Prop :=
  ∀ a : Basis n, ∃ (c : Bool) (ℓ : Basis n), ∀ x : Basis n,
    xor (q x) (q (xorVec x a)) = xor c (dotB ℓ x)

/-- Semantic cubicity: every directional derivative `bDeriv f a` is quadratic. -/
def IsCubic {n : ℕ} (f : Basis n → Bool) : Prop :=
  ∀ a : Basis n, IsQuadratic (bDeriv f a)

theorem isQuadratic_const {n : ℕ} (c : Bool) : IsQuadratic (fun _ : Basis n => c) := by
  intro a
  refine ⟨false, zeroVec n, fun x => ?_⟩
  simp [dotB_zero_left]

theorem isQuadratic_coord {n : ℕ} (i : Fin n) : IsQuadratic (fun x : Basis n => x i) := by
  intro a
  refine ⟨a i, zeroVec n, fun x => ?_⟩
  simp only [xorVec, dotB_zero_left, Bool.xor_false]
  cases x i <;> cases a i <;> rfl

theorem isQuadratic_dotB {n : ℕ} (ℓ : Basis n) : IsQuadratic (fun x : Basis n => dotB ℓ x) := by
  intro a
  refine ⟨dotB ℓ a, zeroVec n, fun x => ?_⟩
  dsimp only
  rw [dotB_xor_right, dotB_zero_left, Bool.xor_false]
  cases dotB ℓ x <;> cases dotB ℓ a <;> rfl

theorem isQuadratic_xor {n : ℕ} {q₁ q₂ : Basis n → Bool}
    (h₁ : IsQuadratic q₁) (h₂ : IsQuadratic q₂) :
    IsQuadratic (fun x => xor (q₁ x) (q₂ x)) := by
  intro a
  obtain ⟨c₁, ℓ₁, hq₁⟩ := h₁ a
  obtain ⟨c₂, ℓ₂, hq₂⟩ := h₂ a
  refine ⟨xor c₁ c₂, xorVec ℓ₁ ℓ₂, fun x => ?_⟩
  have e1 := hq₁ x
  have e2 := hq₂ x
  rw [dotB_xor_left]
  have hr : xor (xor (q₁ x) (q₂ x)) (xor (q₁ (xorVec x a)) (q₂ (xorVec x a))) =
      xor (xor (q₁ x) (q₁ (xorVec x a))) (xor (q₂ x) (q₂ (xorVec x a))) := by
    cases q₁ x <;> cases q₂ x <;> cases q₁ (xorVec x a) <;> cases q₂ (xorVec x a) <;> rfl
  rw [hr, e1, e2]
  cases c₁ <;> cases c₂ <;> cases dotB ℓ₁ x <;> cases dotB ℓ₂ x <;> rfl

private theorem dotB_unitVec_left' {n : ℕ} (i : Fin n) (x : Basis n) :
    dotB (unitVec i) x = x i := by
  rw [dot_symm, dotB_unit_right]

theorem isQuadratic_and_coord {n : ℕ} (i j : Fin n) :
    IsQuadratic (fun x : Basis n => x i && x j) := by
  intro a
  let ℓ : Basis n := xorVec (if a i then unitVec j else zeroVec n)
    (if a j then unitVec i else zeroVec n)
  refine ⟨a i && a j, ℓ, fun x => ?_⟩
  have hℓ : dotB ℓ x = xor (a i && x j) (a j && x i) := by
    dsimp only [ℓ]
    rw [dotB_xor_left]
    have h1 : dotB (if a i then unitVec j else zeroVec n) x = (a i && x j) := by
      cases a i <;> simp [dotB_zero_left, dotB_unitVec_left']
    have h2 : dotB (if a j then unitVec i else zeroVec n) x = (a j && x i) := by
      cases a j <;> simp [dotB_zero_left, dotB_unitVec_left']
    rw [h1, h2]
  rw [hℓ]
  simp only [xorVec]
  cases x i <;> cases x j <;> cases a i <;> cases a j <;> rfl

theorem isCubic_of_isQuadratic {n : ℕ} {q : Basis n → Bool} (hq : IsQuadratic q) :
    IsCubic q := by
  intro a
  obtain ⟨c, ℓ, heq⟩ := hq a
  have hfun : bDeriv q a = fun x => xor c (dotB ℓ x) := funext heq
  rw [hfun]
  exact isQuadratic_xor (isQuadratic_const c) (isQuadratic_dotB ℓ)

theorem isCubic_xor {n : ℕ} {f g : Basis n → Bool} (hf : IsCubic f) (hg : IsCubic g) :
    IsCubic (fun x => xor (f x) (g x)) := by
  intro a
  have hfun : bDeriv (fun x => xor (f x) (g x)) a = fun x => xor (bDeriv f a x) (bDeriv g a x) := by
    funext x
    unfold bDeriv
    dsimp only
    cases f x <;> cases g x <;> cases f (xorVec x a) <;> cases g (xorVec x a) <;> rfl
  rw [hfun]
  exact isQuadratic_xor (hf a) (hg a)

theorem isCubic_and3_coord {n : ℕ} (i j k : Fin n) :
    IsCubic (fun x : Basis n => x i && x j && x k) := by
  intro a
  have hfun : bDeriv (fun x : Basis n => x i && x j && x k) a =
      fun x =>
        xor (if a i then x j && x k else false)
          (xor (if a j then x i && x k else false)
            (xor (if a k then x i && x j else false)
              (xor (if a i && a j then x k else false)
                (xor (if a i && a k then x j else false)
                  (xor (if a j && a k then x i else false)
                    (a i && a j && a k)))))) := by
    funext x
    simp only [bDeriv, xorVec]
    cases x i <;> cases x j <;> cases x k <;> cases a i <;> cases a j <;> cases a k <;> rfl
  rw [hfun]
  have hq_if : ∀ (b : Bool) (q : Basis n → Bool), IsQuadratic q →
      IsQuadratic (fun x => if b then q x else false) := by
    intro b q hq
    cases b
    · simpa using isQuadratic_const false
    · simpa using hq
  exact isQuadratic_xor (hq_if _ _ (isQuadratic_and_coord j k))
    (isQuadratic_xor (hq_if _ _ (isQuadratic_and_coord i k))
      (isQuadratic_xor (hq_if _ _ (isQuadratic_and_coord i j))
        (isQuadratic_xor (hq_if _ _ (isQuadratic_coord k))
          (isQuadratic_xor (hq_if _ _ (isQuadratic_coord j))
            (isQuadratic_xor (hq_if _ _ (isQuadratic_coord i))
              (isQuadratic_const _))))))

/-- Every syntactic monomial of degree `≤ 3` is semantically cubic. -/
theorem isCubic_term {n : ℕ} (t : Term n) :
    IsCubic (fun x : Basis n => (List.ofFn t.2).all fun i => x i) := by
  rcases t with ⟨⟨d, hd⟩, idx⟩
  match d, hd, idx with
  | 0, _, idx =>
    have h : (fun x : Basis n => (List.ofFn idx).all fun i => x i) = fun _ => true := by
      funext x; simp [List.ofFn_zero]
    rw [h]
    exact isCubic_of_isQuadratic (isQuadratic_const true)
  | 1, _, idx =>
    have h : (fun x : Basis n => (List.ofFn idx).all fun i => x i) = fun x => x (idx 0) := by
      funext x; simp [List.ofFn_succ, List.ofFn_zero]
    rw [h]
    exact isCubic_of_isQuadratic (isQuadratic_coord (idx 0))
  | 2, _, idx =>
    have h : (fun x : Basis n => (List.ofFn idx).all fun i => x i) =
        fun x => x (idx 0) && x (idx 1) := by
      funext x; simp [List.ofFn_succ, List.ofFn_zero]
    rw [h]
    exact isCubic_of_isQuadratic (isQuadratic_and_coord (idx 0) (idx 1))
  | 3, _, idx =>
    have h : (fun x : Basis n => (List.ofFn idx).all fun i => x i) =
        fun x => x (idx 0) && x (idx 1) && x (idx 2) := by
      funext x; simp [List.ofFn_succ, List.ofFn_zero, Bool.and_assoc]
    rw [h]
    exact isCubic_and3_coord (idx 0) (idx 1) (idx 2)
  | d + 4, hd, _ => omega

/-- **Syntactic bridge:** every explicit `Phase n` is semantically cubic. -/
theorem isCubic_phaseBit {n : ℕ} (f : Phase n) : IsCubic (phaseBit f) := by
  have hfold : ∀ (l : Phase n) (init : Basis n → Bool),
      IsCubic init →
      IsCubic (fun x => l.foldl (fun b t => xor b ((List.ofFn t.2).all fun i => x i)) (init x)) := by
    intro l
    induction l with
    | nil => intro init hinit; exact hinit
    | cons t rest ih =>
      intro init hinit
      simpa only [List.foldl_cons] using ih (fun x => xor (init x) ((List.ofFn t.2).all fun i => x i))
        (isCubic_xor hinit (isCubic_term t))
  exact hfold f (fun _ => false) (isCubic_of_isQuadratic (isQuadratic_const false))

end CubicBentDuals
