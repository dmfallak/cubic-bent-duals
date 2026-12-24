import CubicBentDuals.Isolation.RadicalSlopes
import CubicBentDuals.Isolation.Shear

/-!
# Degree of a cubic evaluated after a quadratic shear
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

/-- Algebraic degree on a binary space in paired coordinates. -/
def Deg : ℕ → (V → 𝔽) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ a, Deg d (diff f a)

namespace Deg
variable {d e : ℕ} {f g : V → 𝔽}

omit [Module 𝔽 V] in
theorem const (d : ℕ) (c : 𝔽) : Deg d (fun _ : V => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ => ih (c+c)

omit [Module 𝔽 V] in
theorem step (h : Deg d f) : Deg (d+1) f := by
  induction d generalizing f with
  | zero =>
    intro a x y
    unfold diff
    rw [h x y,h (x+a) (y+a)]
  | succ d ih => exact fun a => ih (h a)

omit [Module 𝔽 V] in
theorem add (h : Deg d f) (k : Deg d g) : Deg d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (h x y) (k x y)
  | succ d ih =>
    intro a
    have e : diff (fun x => f x + g x) a = fun x => diff f a x + diff g a x := by
      funext x; exact add_add_add_comm _ _ _ _
    rw [e]
    exact ih (h a) (k a)

omit [Module 𝔽 V] in
theorem shift (h : Deg d f) (a : V) : Deg d (fun x => f (x+a)) := by
  induction d generalizing f with
  | zero => exact fun x y => h _ _
  | succ d ih =>
    intro t
    have e : diff (fun x => f (x+a)) t = fun x => diff f t (x+a) := by
      funext x; simp [diff,add_right_comm x t a]
    rw [e]
    exact ih (h t)

omit [Module 𝔽 V] in
theorem scale (h : Deg d f) (c : 𝔽) : Deg d (fun x => c * f x) := by
  rcases (show ∀ v : 𝔽, v = 0 ∨ v = 1 by decide) c with rfl|rfl <;> simp [const,h]

omit [Module 𝔽 V] in
theorem mul (h : Deg d f) (k : Deg e g) : Deg (d+e) (fun x => f x * g x) := by
  induction d generalizing f g e with
  | zero =>
    rw [show (fun x => f x * g x) = fun x => f 0 * g x by funext x; rw [h x 0], zero_add]
    exact k.scale _
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      rw [show (fun x => f x * g x) = fun x => g 0 * f x by funext x; rw [k x 0,mul_comm]]
      exact h.scale _
    | succ e jh =>
      intro a
      have eq : diff (fun x => f x * g x) a =
          fun x => diff f a x * g (x+a) + f x * diff g a x := by
        funext x
        simp only [diff]
        linear_combination -ZModModule.add_self (f x * g (x+a))
      rw [eq]
      have hi := ih (h a) (k.shift a)
      rw [show d+(e+1) = d+1+e by omega] at hi
      exact hi.add (jh (k a))

def Quadratic (P : V → W) : Prop := ∀ φ : Dual 𝔽 W, Deg 2 (fun x => φ (P x))

omit [Module 𝔽 V] in
theorem compose [FiniteDimensional 𝔽 W] {q : W → 𝔽} (h : Deg d q)
    {P : V → W} (hp : Quadratic P) : Deg (2*d) (fun x => q (P x)) := by
  induction d generalizing q P with
  | zero =>
    rw [mul_zero]
    exact fun x y => h _ _
  | succ d ih =>
    rw [Nat.mul_succ]
    intro a
    let b := Module.finBasis 𝔽 W
    let c (i : Fin (finrank 𝔽 W)) (x : V) := diff (fun y => b.coord i (P y)) a x
    have low (i) : Deg 1 (c i) := hp (b.coord i) a
    let R (s : Finset (Fin (finrank 𝔽 W))) (x : V) := P x + ∑ i ∈ s, c i x • b i
    have all (s : Finset (Fin (finrank 𝔽 W))) :
        Quadratic (R s) ∧ Deg (2*d+1) (fun x => q (R s x) + q (P x)) := by
      induction s using Finset.induction_on with
      | empty => simp [R,ZModModule.add_self,const,hp]
      | @insert i s hi prev =>
        have e (x : V) : R (insert i s) x = R s x + c i x • b i := by
          simp [R,sum_insert hi,add_left_comm,add_comm]
        constructor
        · intro φ
          simp_rw [e,map_add φ,map_smul,smul_eq_mul,mul_comm _ (φ (b i))]
          exact (prev.1 φ).add ((low i).step.scale _)
        have delta := (ih (h (b i)) prev.1).mul (low i)
        have eq : (fun x => q (R (insert i s) x) + q (P x)) =
            fun x => diff q (b i) (R s x) * c i x + (q (R s x) + q (P x)) := by
          funext x
          rw [e]
          rcases (show ∀ v : 𝔽, v = 0 ∨ v = 1 by decide) (c i x) with hz|hz
          · simp [hz]
          simp only [hz,one_smul,mul_one,diff]
          linear_combination -ZModModule.add_self (q (R s x))
        rw [eq]
        exact delta.add prev.2
    have full (x : V) : R univ x = P (x+a) := by
      have sum : ∑ i, c i x • b i = P (x+a) + P x := by
        simpa only [c,diff,Module.Basis.coord_apply,map_add,Finsupp.add_apply] using
          b.sum_repr (P (x+a) + P x)
      unfold R
      rw [sum,← add_assoc,add_comm (P x),add_assoc,ZModModule.add_self,add_zero]
    have e := (all univ).2
    simp_rw [full] at e
    exact e

theorem affine (φ : Dual 𝔽 V) : Deg 1 φ := by
  intro a x y
  simp only [diff,map_add,add_right_comm _ (φ a),ZModModule.add_self,zero_add]

theorem cubic {U : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V} (cf : Cubic f U) : Deg 3 f := by
  intro a t s x y
  have e (v : V) : diff (diff (diff f a) t) s v = U a s t := by
    rw [← cf.polar_face a v]
    simp only [diff,face,add_assoc]
  rw [e,e]

end Deg

end CubicBentDuals
