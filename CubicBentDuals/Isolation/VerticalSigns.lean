import CubicBentDuals.Isolation.MovingCoset

/-!
# Comparing derivative signs on a moving or fixed slope fiber
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

variable {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

private theorem relative (h : Cubic F U) (x w : W) (φ : Dual 𝔽 W) (H : Submodule 𝔽 W) :
    Polar (fun s : H => (diff F x (w+s) + φ (w+s)) + (diff F x w + φ w))
      ((U x).restrict H) := by
  intro s t
  have e := h.polar_face x w (s:W) (t:W)
  rw [face,add_assoc w] at e
  change _ = U x s t
  simp only [Submodule.coe_add,map_add]
  rw [← e]
  linear_combination ZModModule.add_self (diff F x w) + ZModModule.add_self (φ s) +
    ZModModule.add_self (φ t) + 3 * ZModModule.add_self (φ w)

private theorem recenter [Fintype W] (G : Finset W) (w : W) (H : Submodule 𝔽 W)
    (h : 7 * Fintype.card H < 8 * (univ.filter fun s : H => w + (s:W) ∈ G).card) :
    ∃ p ∈ G, p-w ∈ H ∧
      7 * Fintype.card H < 8 * (univ.filter fun s : H => p + (s:W) ∈ G).card := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (univ.filter fun s : H => w + (s:W) ∈ G).card by omega)
  refine ⟨w+t,(mem_filter.mp ht).2,by simp,?_⟩
  have e : (univ.filter fun s : H => w + (t:W) + (s:W) ∈ G).card =
      (univ.filter fun s : H => w + (s:W) ∈ G).card := by
    simp_rw [Finset.card_filter,add_assoc]
    exact Equiv.sum_comp (Equiv.addLeft t) (fun s : H => if w+(s:W) ∈ G then 1 else 0)
  rwa [e]

theorem Shear.signs [Fintype W] [FiniteDimensional 𝔽 Z]
    (D : Shear W Z) (h : Cubic F U) (x v : W) (φ : Dual 𝔽 W)
    (H : Submodule 𝔽 W) (vert : ∀ t, D.z t ∈ H)
    (high : ∀ β ≠ 0, 2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range ((D.B β).restrict H)))
    (G : Finset W) (w : W)
    (dense : 7 * Fintype.card H < 8 * (univ.filter fun s : H => w + (s:W) ∈ G).card)
    (agree : ∀ y ∈ G, y-w ∈ H → diff F x y + φ y = diff F v (D.perm y)) :
    (∃ β, (U x).restrict H + (U v).restrict H = (D.B β).restrict H) ∧
      ∀ s t, U v (D.z s) (D.z t) = 0 := by
  obtain ⟨p,hp,mem,big⟩ := recenter G w H dense
  let A := univ.filter fun s : H => p + (s:W) ∈ G
  let z := D.z.codRestrict H vert
  let L := fun s : H => D.shift p s
  let B := fun β => (D.B β).restrict H
  have fixed (s : H) (t : Z) : L (s + z t) = L s := by
    change D.L (p+((s:W)+D.z t)) + D.L p = D.L (p+s) + D.L p
    rw [← add_assoc,D.fixed]
  have quad (β : Dual 𝔽 Z) (a s t : H) : β (face L a s t) = B β s t :=
    D.centered β p a s t
  let q := fun s : H => (diff F x (p+s) + φ (p+s)) + (diff F x p + φ p)
  let r := fun s : H => diff F v (D.perm p + s) + diff F v (D.perm p)
  have a : Polar q ((U x).restrict H) := relative h x p φ H
  have b : Polar r ((U v).restrict H) := by
    simpa [r] using relative h v (D.perm p) 0 H
  have eq (s : H) (hs : s ∈ A) : q s = r (s + z (L s)) := by
    have inside : p+(s:W)-w ∈ H := by rw [add_sub_right_comm]; exact H.add_mem mem s.property
    unfold q r
    rw [agree _ (mem_filter.mp hs).2 inside,agree _ hp mem,D.translate]
    rfl
  exact ⟨shear_polars A big z L B fixed quad high a b eq,
    shear_vertical A big z L B fixed quad high a b eq⟩

end CubicBentDuals
