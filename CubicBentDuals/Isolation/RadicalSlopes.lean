import CubicBentDuals.Isolation.RadicalCheck

/-!
# The slopes obtained from a single ambient cubic

On the radical of the child tensor the derivative is affine. Its
linear part depends affinely on the label, with variation obtained
from the ambient third difference. Only the fixed part needs extension
from the radical to the child.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Y : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Y] [Module 𝔽 Y]
  {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

private def binaryLinear (f : V → W) (h : ∀ x y, f (x+y) = f x + f y) : V →ₗ[𝔽] W where
  toFun := f
  map_add' := h
  map_smul' c x := by
    have z : f 0 = 0 := by simpa [ZModModule.add_self] using h 0 0
    rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) c with rfl | rfl <;> simp [z]

def radical (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W) :=
  LinearMap.ker (restrictThird U i)

variable (h : Cubic F U) (i : V →ₗ[𝔽] W) (j : Y →ₗ[𝔽] W)
  (J : V ≃ₗ[𝔽] Dual 𝔽 V)
include h

theorem Cubic.initial_slope :
    ∃ A : V →ₗ[𝔽] V, ∀ x ∈ radical U i, ∀ t,
      diff F (i x) (i t) + diff F (i x) 0 = J (A x) t := by
  let R := radical U i
  let B := fun x t => diff F (i x) (i t) + diff F (i x) 0
  have add (x : V) (hx : x ∈ R) (y z : V) : B x (y+z) = B x y + B x z := by
    have eq : U (i x) (i y) (i z) = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y) z
    unfold B
    rw [map_add,h _ _ _,eq,add_zero]
    abel
  have left (x y : R) (z : V) : B (x+y) z = B x z + B y z := by
    simp only [B,diff,map_add,zero_add]
    have e := h (i z) (i x) (i y)
    rw [h.flip, h.symm, show U (i x) (i y) (i z) = 0 from
      LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) y) z] at e
    simp only [diff,zero_add] at e
    simp only [add_comm (i z) (i x+i y),add_comm (i z) (i x),add_comm (i z) (i y)]
    linear_combination e
  let p (x : R) := binaryLinear (B x) (add x x.property)
  let L := binaryLinear p (fun x y => by ext z; exact left x y z)
  obtain ⟨A,ha⟩ := (J.symm.toLinearMap.comp L).exists_extend
  refine ⟨A,fun x hx t => ?_⟩
  have eq : A x = J.symm (p ⟨x,hx⟩) := LinearMap.congr_fun ha (⟨x,hx⟩ : R)
  rw [eq,J.apply_symm_apply]
  rfl

def variation (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W)
    (j : Y →ₗ[𝔽] W) (J : V ≃ₗ[𝔽] Dual 𝔽 V) : Y →ₗ[𝔽] V →ₗ[𝔽] V where
  toFun y := J.symm.toLinearMap.comp ((U (j y)).comp i i)
  map_add' a b := by ext x; apply J.injective; ext t; simp
  map_smul' c a := by ext x; apply J.injective; ext t; simp

omit h in
theorem variation_apply (y : Y) (x t : V) :
    J (variation U i j J y x) t = U (j y) (i x) (i t) := by
  change J (J.symm _) t = _
  rw [J.apply_symm_apply]
  rfl

theorem Cubic.slopes :
    ∃ A : V →ₗ[𝔽] V, ∀ x ∈ radical U i, ∀ y t,
      diff F (i x) (j y + i t) =
      diff F (i x) (j y) + J (A x + variation U i j J y x) t := by
  obtain ⟨A,base⟩ := h.initial_slope i J
  refine ⟨A,fun x hx y t => ?_⟩
  rw [h _ _ _,map_add J,LinearMap.add_apply,variation_apply,h.flip (j y),← base x hx]
  abel


theorem Cubic.radical_of_affine (y : Y) (v x : V) (c : 𝔽)
    (e : ∀ t, diff F (i v) (j y + i t) = c + J x t) : v ∈ radical U i := by
  apply LinearMap.mem_ker.mpr
  ext t s
  change U (i v) (i t) (i s) = 0
  rw [← h.polar_face (i v) (j y)]
  unfold face
  rw [add_assoc (j y),← map_add i,e,e,e,
    show diff F (i v) (j y) = c by simpa using e 0, map_add]
  linear_combination ZModModule.add_self c + ZModModule.add_self c +
    ZModModule.add_self (J x t) + ZModModule.add_self (J x s)

theorem Cubic.kill_image (C : Chart i j) (J : V ≃ₗ[𝔽] Dual 𝔽 V) (x : V)
    (sl : ∀ y t, diff F (i x) (j y + i t) = diff F (i x) (j y) + J x t) :
    LinearMap.range i ≤ LinearMap.ker (U (i x)) := by
  rintro _ ⟨t,rfl⟩
  apply LinearMap.mem_ker.mpr
  ext w
  have e := sl (C.π w) (C.p w + t)
  rw [map_add i,← add_assoc,← C.split w,map_add] at e
  have a := sl (C.π w) (C.p w)
  rw [← C.split w] at a
  have z := sl 0 t
  rw [map_zero,zero_add] at z
  change U (i x) (i t) w = 0
  rw [h.symm,← h.polar_face _ 0,face,zero_add,zero_add,e,a,z]
  simp only [add_assoc]
  linear_combination ZModModule.add_self (diff F (i x) (j (C.π w))) +
    ZModModule.add_self (J x (C.p w)) + ZModModule.add_self (J x t) +
    ZModModule.add_self (diff F (i x) 0)

/-- Under translated pairing of the children, each radical direction
has exactly its own slope, and the constants match across all labels.
This establishes the slope conclusion of (2) in NEAR-UNIT.md. -/
theorem Cubic.radical_slopes [Fintype V] [Fintype Y] [FiniteDimensional 𝔽 W]
    (C : Chart i j) (js : ∀ x y, J x y = J y x) (b : Y)
    (ambient : ∀ w ≠ 0, finrank 𝔽 V ≤ finrank 𝔽 (LinearMap.range (U w)))
    (budget : ∑ y, pairedLoss J (CubicBentDuals.child F i j y) (CubicBentDuals.child F i j (y+b)) < (Fintype.card Y:ℝ) / 32) :
    ∀ x ∈ radical U i, ∀ y,
      (∀ t, diff F (i x) (j y + i t) = diff F (i x) (j y) + J x t) ∧
      diff F (i x) (j (y+b)) = diff F (i x) (j y) := by
  let R := radical U i
  let N := variation U i j J
  obtain ⟨A,sl⟩ := h.slopes i j J
  have rev (x : V) (hx : x ∈ R) (y : Y) (t : V) :
      diff F (i (A x + N y x)) (j (y+b) + i t) = diff F (i x) (j y) + J x t :=
    translated_match J js h i j b budget x (A x) (N.flip x) (sl x hx) y t
  have stable (y : Y) (x : V) (hx : x ∈ R) : A x + N y x ∈ R :=
    h.radical_of_affine i j J (y+b) _ x _ (rev x hx y)
  have inv (y : Y) (x : V) (hx : x ∈ R) : (A + N (y+b)) ((A + N y) x) = x := by
    apply J.injective
    ext t
    have base : diff F (i (A x+N y x)) (j (y+b)) = diff F (i x) (j y) := by
      simpa using rev x hx y 0
    have e := sl _ (stable y x hx) (y+b) t
    rw [base,rev x hx] at e
    exact (add_left_cancel e).symm
  have alt (y : Y) (x : V) (hx : x ∈ R) : J (A x + N y x) x = 0 := by
    have e := sl x hx y x
    have p : diff F (i x) (j y + i x) = diff F (i x) (j y) := by
      rw [diff,add_assoc,ZModModule.add_self,add_zero,add_comm,diff]
    rw [p] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have altN (y : Y) (x : V) : J (N y x) x = 0 := by
    rw [show N = variation U i j J from rfl,variation_apply,h.flip,h.symm,h.diag]
    rfl
  have adj (y : Y) (x t : V) : J (N y x) t = J x (N y t) := by
    unfold N
    rw [js x,variation_apply,variation_apply,h.symm]
  let P : SlopePencil J R b := ⟨A,N,stable,inv,alt,altN,adj,js⟩
  have rigid := P.rigid (fun x hx => P.large C h ambient x (sl x hx) (rev x hx))
  intro x hx y
  have e : A x + N y x = x := rigid x hx y
  constructor
  · intro t
    rw [sl x hx]
    change _ + J (A x + N y x) t = _
    rw [e]
  · have v := rev x hx y 0
    rw [e] at v
    simpa using v

end CubicBentDuals
