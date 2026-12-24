import CubicBentDuals.Isolation.LabelSum

/-!
# Squares and cubes of agreeing labels

Two parallel faces in a dense set let us compare second differences
without choosing polynomial extensions of functions on different flats.
-/

namespace CubicBentDuals
open Finset Module Submodule
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

def face (f : V → W) (a x y : V) := f (a+x+y) + f (a+x) + f (a+y) + f a

def Inside (A : Finset V) (a x y : V) : Prop :=
  a ∈ A ∧ a+x ∈ A ∧ a+y ∈ A ∧ a+x+y ∈ A

theorem Inside.congr {A : Finset V} {a x y : V} (h : Inside A a x y)
    (f g : V → W) (e : ∀ v ∈ A, f v = g v) : face f a x y = face g a x y := by
  unfold face
  rw [e _ h.2.2.2, e _ h.2.1, e _ h.2.2.1, e _ h.1]

theorem face_add (f g : V → W) (a x y : V) :
    face (fun s => f s + g s) a x y = face f a x y + face g a x y := by
  simp only [face]
  ac_rfl

theorem face_map [Module 𝔽 W] {Z : Type*} [AddCommGroup Z] [Module 𝔽 Z]
    (f : V → W) (p : W →ₗ[𝔽] Z) (a x y : V) :
    face (fun s => p (f s)) a x y = p (face f a x y) := by simp [face]

theorem face_const [Module 𝔽 W] (c : W) (a x y : V) :
    face (fun _ => c) a x y = 0 := by simp [face, ZModModule.add_self]

theorem face_id [Module 𝔽 V] (a x y : V) : face (fun s => s) a x y = 0 := by
  unfold face
  rw [add_right_comm (a+x) y (a+x), ZModModule.add_self, zero_add,
    add_comm a y, ← add_assoc y y, ZModModule.add_self, zero_add, ZModModule.add_self]

theorem face_shift (f : V → W) (t a x y : V) :
    face (fun s => f (t+s)) a x y = face f (t+a) x y := by simp [face, add_assoc]

theorem face_affine [Module 𝔽 V] [Module 𝔽 W] (p : V →ₗ[𝔽] W) (c : W) (a x y : V) :
    face (fun s => p s + c) a x y = 0 := by
  rw [face_add, face_const, face_map (fun s => s) p, face_id, map_zero, zero_add]

/-- Normalized quadratic exponent and its polar. -/
def Polar [Module 𝔽 V] (q : V → 𝔽) (C : LinearMap.BilinForm 𝔽 V) : Prop :=
  ∀ x y, q (x+y) + q x + q y = C x y

namespace Polar

variable [Module 𝔽 V] {q : V → 𝔽} {C : LinearMap.BilinForm 𝔽 V}

theorem zero (h : Polar q C) : q 0 = 0 := by
  simpa [ZModModule.add_self] using h 0 0

theorem add (h : Polar q C) (x y : V) : q (x+y) = q x + q y + C x y := by
  rw [← h x y]
  linear_combination -ZModModule.add_self (q x) - ZModModule.add_self (q y)

theorem square (h : Polar q C) (a x y : V) : face q a x y = C x y :=
  second_diff C q (fun s t => by rw [h.zero, add_zero, h.add]) x y a

end Polar

/-- A square and its translate by any prescribed w, with all eight
vertices in A. Directions may coincide or be zero. -/
theorem cube [Fintype V] (A : Finset V) (dense : 7 * Fintype.card V < 8 * A.card)
    (x y w : V) : ∃ a, Inside A a x y ∧ Inside A (a+w) x y := by
  classical
  let B := A.map (Equiv.addRight w).symm.toEmbedding
  have size : B.card = A.card := card_map _
  have all := card_le_univ (A ∪ B)
  have sum := card_union_add_card_inter A B
  obtain ⟨a,h,hx,hy,hxy⟩ := LabelRank.square (A ∩ B) (by omega) x y
  have iff (v : V) : v ∈ A ∩ B ↔ v ∈ A ∧ v+w ∈ A := by
    simp [B]
  rw [iff] at h hx hy hxy
  refine ⟨a, ⟨h.1,hx.1,hy.1,hxy.1⟩, h.2, ?_, ?_, ?_⟩
  · rw [add_right_comm]; exact hx.2
  · rw [add_right_comm]; exact hy.2
  · rw [add_right_comm a w x, add_right_comm (a+x) w y]; exact hxy.2

end CubicBentDuals
