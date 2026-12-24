import CubicBentDuals.Isolation.SlopeSquares
import CubicBentDuals.Isolation.Cubes

/-!
# Matching on a slope fiber

At a fixed value v of the slope at x, the two corresponding ambient
derivatives differ by a linear function on the whole affine fiber.
This forces a low rank for the ambient contraction at i(x+v).
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Y : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Y] [Module 𝔽 Y]
  {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

/-- Paired ambient coordinates before isotropic removal. -/
structure Chart (i : V →ₗ[𝔽] W) (j : Y →ₗ[𝔽] W) where
  π : W →ₗ[𝔽] Y
  p : W →ₗ[𝔽] V
  split : ∀ w, w = j (π w) + i (p w)
  inj : Function.Injective i

variable {i : V →ₗ[𝔽] W} {j : Y →ₗ[𝔽] W} {J : V ≃ₗ[𝔽] Dual 𝔽 V}
  {R : Submodule 𝔽 V} {b : Y}

theorem Cubic.polar_face (h : Cubic F U) (u a x y : W) :
    face (diff F u) a x y = U u x y := second_diff _ _ (h u) x y a

theorem SlopePencil.large [FiniteDimensional 𝔽 W] [FiniteDimensional 𝔽 Y]
    (P : SlopePencil J R b) (C : Chart i j) (h : Cubic F U)
    (ambient : ∀ w ≠ 0, finrank 𝔽 V ≤ finrank 𝔽 (LinearMap.range (U w)))
    (x : V) (slope : ∀ a t, diff F (i x) (j a + i t) =
      diff F (i x) (j a) + J (P.A x + P.N a x) t)
    (reverse : ∀ a t, diff F (i (P.A x + P.N a x)) (j (a+b) + i t) =
      diff F (i x) (j a) + J x t)
    (y : Y) (moved : P.A x + P.N y x ≠ x) :
    finrank 𝔽 V ≤ 2 * finrank 𝔽 (LinearMap.range (P.N.flip x)) := by
  let v := P.A x + P.N y x
  let L := (P.N.flip x).comp C.π
  let K := LinearMap.ker L
  let f := fun w => diff F (i x) (j y + w)
  let g := fun w => diff F (i v) (j (y+b) + w)
  let a := (J x + J v).comp C.p
  have eq (w : W) (hw : w ∈ K) : f w + g w = a w := by
    have zero : P.N (C.π w) x = 0 := hw
    have e : P.A x + P.N (y+C.π w) x = v := by
      rw [map_add,LinearMap.add_apply,zero,add_zero]
    have r := reverse (y+C.π w) (C.p w)
    rw [e,add_right_comm y _ b,map_add j (y+b), add_assoc] at r
    have l := slope (y+C.π w) (C.p w)
    rw [e,map_add j,add_assoc] at l
    rw [map_add j y (C.π w)] at r
    unfold f g
    rw [← C.split w] at l r
    rw [l,r,add_add_add_comm,ZModModule.add_self,zero_add,add_comm]
    rfl
  have vanish : (U (i (x+v))).restrict K = 0 := by
    ext s t
    have E : face (fun w => f w + g w) 0 (s:W) (t:W) = face a 0 s t := by
      simp only [face, zero_add, eq _ (K.add_mem s.property t.property),
        eq _ s.property,eq _ t.property,eq _ (K.zero_mem)]
    unfold f g at E
    rw [face_add,face_shift,face_shift,h.polar_face,h.polar_face,
      face_map (fun w => w) a, face_id, map_zero] at E
    change U (i (x+v)) s t = 0
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply]
    exact E
  have nz : i (x+v) ≠ 0 := by
    intro hn
    have hh := C.inj (hn.trans (map_zero i).symm)
    exact moved (add_left_cancel (hh.trans (ZModModule.add_self x).symm))
  have cost := LabelRank.restore (U (i (x+v))) K
  rw [vanish,LinearMap.range_zero,finrank_bot] at cost
  have high := ambient _ nz
  have le := finrank_mono (LinearMap.range_comp_le_range C.π (P.N.flip x))
  have dim : finrank 𝔽 (LinearMap.range L) + finrank 𝔽 K = finrank 𝔽 W :=
    L.finrank_range_add_finrank_ker
  change finrank 𝔽 (LinearMap.range L) ≤ _ at le
  omega

end CubicBentDuals
