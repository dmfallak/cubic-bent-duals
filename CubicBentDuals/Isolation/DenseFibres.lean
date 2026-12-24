import CubicBentDuals.Isolation.InvariantSpaces

/-!
# Strict density and affine interpolation in a fibre
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {I T S : Type*} [Fintype I] [Fintype T] [Fintype S]

noncomputable def misses (P : I → Prop) := ∑ i, if P i then 0 else 1

def Dense (n : ℕ) (P : I → Prop) := n * misses P < Fintype.card I

variable {P : I → Prop} {n : ℕ}

theorem Dense.mono (h : Dense n P) {Q : I → Prop} (k : ∀ i, P i → Q i) : Dense n Q := by
  apply lt_of_le_of_lt _ h
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro i _
  by_cases p : P i
  · simp [p,k i p]
  simp [p]
  split <;> decide

theorem Dense.reindex (h : Dense n P) (e : T ≃ I) : Dense n (fun t => P (e t)) := by
  unfold Dense misses
  rw [Fintype.card_congr e,Equiv.sum_comp e (fun i => if P i then 0 else 1)]
  exact h

theorem Dense.exists_mem (h : Dense n P) (hn : 0 < n := by decide) : ∃ i, P i := by
  by_contra! k
  have e : misses P = Fintype.card I := by simp [misses,k]
  unfold Dense at h
  rw [e] at h
  exact (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ hn)) h

theorem Dense.pairs [AddCommGroup I] (h : Dense (2*n) P) (s : I) :
    Dense n (fun i => P i ∧ P (i+s)) := by
  have e : misses (fun i => P (i+s)) = misses P :=
    Equiv.sum_comp (Equiv.addRight s) (fun i => if P i then 0 else 1)
  have l : misses (fun i => P i ∧ P (i+s)) ≤ misses P + misses (fun i => P (i+s)) := by
    unfold misses
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases p : P i <;> by_cases q : P (i+s) <;> simp [p,q]
  rw [e] at l
  apply lt_of_le_of_lt (Nat.mul_le_mul_left n l)
  rwa [← two_mul,← mul_assoc,mul_comm n]

theorem Dense.fibres {P : T × S → Prop} (h : Dense 16 P) :
    Dense 4 (fun t => Dense 4 (fun s => P (t,s))) := by
  have l : misses (fun t => Dense 4 (fun s => P (t,s))) * Fintype.card S ≤
      4 * misses P := by
    unfold misses
    rw [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    apply sum_le_sum
    intro t _
    split
    · simp
    · rw [one_mul]
      rename_i hn
      exact le_of_not_gt hn
  unfold Dense at *
  rw [Fintype.card_prod] at h
  apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card S)
  rw [mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 l) (by rwa [← mul_assoc])

theorem Dense.drop {Q : T → Prop} (h : Dense n (fun z : T × S => Q z.1)) :
    Dense n Q := by
  unfold Dense misses at *
  rw [Fintype.card_prod,Fintype.sum_prod_type] at h
  apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card S)
  rw [mul_assoc,Finset.sum_mul]
  refine lt_of_eq_of_lt ?_ h
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases p : Q t <;> simp [p]

/-- Translation differences are independent of the base point. -/
def Aff {W : Type*} [Add W] [Add I] (f : I → W) : Prop :=
  ∀ s i j, f (i+s) + f i = f (j+s) + f j

variable [AddCommGroup I] [Module 𝔽 I] {W : Type*} [AddCommGroup W] [Module 𝔽 W]

omit [Module 𝔽 I] in
theorem Dense.pair (h : Dense 2 P) (s : I) : ∃ i, P i ∧ P (i+s) :=
  (Dense.pairs (n := 1) h s).exists_mem

omit [Module 𝔽 I] [Module 𝔽 W] in
theorem Dense.affine_zero {f : I → W} (h : Dense 2 P) (a : Aff f)
    (q : ∀ i, P i → f i = 0) (v : I) : f v = 0 := by
  obtain ⟨i,p⟩ := h.exists_mem
  obtain ⟨j,b,c⟩ := h.pair (v-i)
  have e := a (v-i) i j
  rw [add_sub_cancel,q i p,q j b,q _ c,add_zero,add_zero] at e
  exact e

omit [Fintype I] [Module 𝔽 I] in
theorem Aff.split {f : I → W} (a : Aff f) (s i j : I) :
    f (i+s) = f i + (f (j+s) + f j) := by
  rw [← a s i j,add_comm (f (i+s)),twice]

omit [Fintype I] [Module 𝔽 I] in
theorem Aff.linear {f : I → W} (a : Aff f) (i s t : I) :
    f (i+(s+t)) + f i = (f (i+s) + f i) + (f (i+t) + f i) := by
  rw [← add_assoc i,a.split t (i+s) i,add_right_comm (f (i+s))]

omit [Module 𝔽 I] [Module 𝔽 W] in
theorem Dense.quadratic_zero {f : I → W} (h : Dense 4 P)
    (a : ∀ s, Aff (fun i => f (i+s) + f i))
    (q : ∀ i, P i → f i = 0) (v : I) : f v = 0 := by
  obtain ⟨i,p⟩ := h.exists_mem
  have e := (Dense.pairs (n := 2) h (v-i)).affine_zero (a (v-i))
    (fun j z => by rw [q _ z.2,q _ z.1,add_zero]) i
  rwa [add_sub_cancel,q i p,add_zero] at e

end Isotropy
end CubicBentDuals
