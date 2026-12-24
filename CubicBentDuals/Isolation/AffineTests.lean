import CubicBentDuals.Isolation.DenseFibres

/-!
# Product tests of two affine families
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

variable {I U W : Type*} [AddCommGroup I] [AddCommGroup U] [AddCommGroup W]
  {f g : I → W}

theorem Aff.const (v : W) : Aff (fun _ : I => v) := fun _ _ _ => rfl

theorem Aff.add (a : Aff f) (b : Aff g) : Aff (fun i => f i + g i) := by
  intro s i j
  rw [add_add_add_comm,add_add_add_comm (f (j+s)),a s i j,b s i j]

theorem Aff.post (a : Aff f) (k : W → U) (l : ∀ v w, k (v+w) = k v + k w) :
    Aff (fun i => k (f i)) := by
  intro s i j
  rw [← l,← l,a s i j]

theorem Aff.comp [Module 𝔽 I] (a : Aff f) {k : U → I} (b : Aff k) :
    Aff (fun i => f (k i)) := by
  intro s i j
  dsimp only
  rw [b.split s i j]
  simpa only [add_comm (k (j+s)) (k j),twice] using a (k (j+s) + k j) (k i) (k j)

theorem Aff.of_add (a : ∀ v w, f (v+w) = f v + f w) [Module 𝔽 W] : Aff f := by
  intro s i j
  rw [a,a,add_comm (f i),add_comm (f j),add_assoc,add_assoc,ZModModule.add_self,ZModModule.add_self]

theorem Aff.shift (a : Aff f) (v : I) : Aff (fun i => f (v+i)) := by
  intro s i j
  dsimp only
  rw [← add_assoc,← add_assoc]
  exact a _ _ _

theorem Aff.pair [Module 𝔽 W] {T : Type*} [AddCommGroup T]
    (a : Aff f) (b : T → W) (l : ∀ s r, b (s+r) = b s + b r) :
    Aff (fun z : I × T => f z.1 + b z.2) := by
  apply Aff.add
  · exact fun s i j => a s.1 i.1 j.1
  exact Aff.of_add (fun v w => l v.2 w.2)

variable [Fintype I] {P : I → Prop} {A B : I → Module.End 𝔽 V}

theorem Dense.product (h : Dense 4 P) (a : Aff A) (b : Aff B)
    (e : ∀ i, P i → A i * B i = 1) (v : I) : A v * B v = 1 := by
  apply cancel
  refine Dense.quadratic_zero (f := fun i => A i * B i + 1) h ?_
    (fun i p => by rw [e i p,ZModModule.add_self]) v
  intro s
  let p := A (0+s) + A 0
  let q := B (0+s) + B 0
  have eq (i : I) : A (i+s) * B (i+s) + 1 + (A i * B i + 1) =
      A i * q + (p * B i + p * q) := by
    rw [add_add_add_comm,ZModModule.add_self,add_zero,a.split s i 0,b.split s i 0,
      add_mul,mul_add,mul_add,add_comm _ (A i * B i),← add_assoc,twice,← mul_add p]
  simp only [eq]
  exact (a.post (· * q) (fun _ _ => add_mul _ _ _)).add
    ((b.post (p * ·) (fun _ _ => mul_add _ _ _)).add (Aff.const _))

theorem Dense.stable (h : Dense 4 P) (a : Aff A) {M : Submodule 𝔽 V}
    (e : ∀ i, P i → Stable (A i) M) : ClosedFor A M := by
  obtain ⟨i,p⟩ := h.exists_mem
  have h₂ : Dense 2 P := by unfold Dense at *; omega
  intro j
  obtain ⟨k,r,t⟩ := h₂.pair (j-i)
  rw [← add_sub_cancel i j,a.split (j-i) i k]
  exact (e i p).add ((e _ t).add (e k r))

end Isotropy
end CubicBentDuals
