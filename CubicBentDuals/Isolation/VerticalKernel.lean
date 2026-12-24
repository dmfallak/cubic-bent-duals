import CubicBentDuals.Isolation.RadicalSlopes
import CubicBentDuals.Isolation.Shear

/-!
# Vertical variations of inverse slopes under a quadratic shear
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

structure ShearedPencil (J : V ≃ₗ[𝔽] Dual 𝔽 V) (R : Submodule 𝔽 V)
    (D : Shear W Z) [Fintype W] where
  A : V →ₗ[𝔽] V
  N : W →ₗ[𝔽] V →ₗ[𝔽] V
  G : Finset W
  dense : 15 * Fintype.card W < 16 * G.card
  stable : ∀ w ∈ G, ∀ x ∈ R, (A + N w) x ∈ R
  inv : ∀ w ∈ G, ∀ x ∈ R, (A + N (D.perm w)) ((A + N w) x) = x
  alt : ∀ w x, x ∈ R → J (A x + N w x) x = 0
  altN : ∀ w x, J (N w x) x = 0
  adj : ∀ w x y, J (N w x) y = J x (N w y)
  symm : ∀ x y, J x y = J y x
  high : ∀ β ≠ 0, 2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range (D.B β))

namespace ShearedPencil
variable [Fintype W] (P : ShearedPencil J R D)

def K : Submodule 𝔽 V where
  carrier := {x | x ∈ R ∧ ∀ t, P.N (D.z t) x = 0}
  zero_mem' := ⟨R.zero_mem,by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨R.add_mem hx.1 hy.1,fun t => by rw [map_add,hx.2 t,hy.2 t,add_zero]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨R.smul_mem c hx.1,fun t => by rw [map_smul,hx.2 t,smul_zero]⟩

theorem cubes : 7 * Fintype.card W < 8 * P.G.card := by
  have := P.dense
  omega

omit [Fintype W] in
theorem step (w : W) (t : Z) :
    D.perm (w + D.z t) = D.perm w + D.z t := by
  simp only [Shear.perm,Equiv.coe_fn_mk,D.fixed]
  abel

/-- Subtract two inverse identities differing by one vertical step.
The only nonlinear term left is the shear component in the slope
variation of the vertical image. -/
theorem difference (x : V) (hx : x ∈ R) (t : Z) (w : W)
    (hw : w ∈ P.G) (hw' : w+D.z t ∈ P.G) :
    let v := P.N (D.z t) x
    P.N (D.z (D.L w)) v =
      (P.N.flip v + (P.N (D.z t)).comp (P.N.flip x)) w +
      ((P.A + P.N D.b) v + P.N (D.z t) (P.A x + v)) := by
  intro v
  have a := P.inv _ hw' _ hx
  rw [step,map_add P.N,map_add P.N] at a
  have e : (P.A + P.N (D.perm w)) v +
      P.N (D.z t) ((P.A + P.N w) x + v) = 0 := by
    rw [← add_assoc,← add_assoc P.A (P.N w)] at a
    let M := P.A + P.N (D.perm w)
    let B := P.A + P.N w
    change (M + P.N (D.z t)) (B x + v) = x at a
    rw [LinearMap.add_apply,map_add M,show M (B x) = x from P.inv w hw x hx,add_assoc] at a
    exact add_left_cancel (a.trans (add_zero x).symm)
  change (P.A + P.N (w + D.z (D.L w) + D.b)) v + _ = 0 at e
  simp only [LinearMap.add_apply,map_add,LinearMap.comp_apply,LinearMap.flip_apply] at e ⊢
  apply add_left_cancel (a := P.N (D.z (D.L w)) v)
  rw [ZModModule.add_self,← e]
  abel

theorem vertical_zero (x : V) (hx : x ∈ R) (t u : Z) :
    P.N (D.z u) (P.N (D.z t) x) = 0 := by
  let v := P.N (D.z t) x
  let f := P.N.flip v + (P.N (D.z t)).comp (P.N.flip x)
  let c := (P.A + P.N D.b) v + P.N (D.z t) (P.A x + v)
  apply J.injective
  ext y
  rw [map_zero,LinearMap.zero_apply,P.symm]
  let β := (J y).comp ((P.N.flip v).comp D.z)
  have e : β = 0 := by
    apply detect D.B P.high ⊤ (by simp)
    intro a b
    obtain ⟨w,h1,h2⟩ := cube P.G P.cubes (a:W) (b:W) (D.z t)
    have good : Inside (P.G.filter fun s => s + D.z t ∈ P.G) w (a:W) (b:W) := by
      refine ⟨mem_filter.mpr ⟨h1.1,h2.1⟩,mem_filter.mpr ⟨h1.2.1,?_⟩,
        mem_filter.mpr ⟨h1.2.2.1,?_⟩,mem_filter.mpr ⟨h1.2.2.2,?_⟩⟩
      · rw [add_right_comm]; exact h2.2.1
      · rw [add_right_comm]; exact h2.2.2.1
      · rw [add_right_comm (w+_) _ (D.z t),add_right_comm w _ (D.z t)]
        exact h2.2.2.2
    have eq := good.congr (fun s => β (D.L s)) (fun s => ((J y).comp f) s + J y c)
      (fun s hs => by
        rw [LinearMap.comp_apply (J y) f,← map_add]
        exact congrArg (J y) (P.difference x hx t s (mem_filter.mp hs).1 (mem_filter.mp hs).2))
    rwa [face_map,D.quad,face_affine] at eq
  exact LinearMap.congr_fun e u

theorem nonzero (h : R ≠ ⊥) : P.K ≠ ⊥ := by
  intro eq
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  apply nx
  suffices x ∈ P.K by rw [eq] at this; exact this
  refine ⟨hx,fun t => ?_⟩
  suffices P.N (D.z t) x ∈ P.K by rw [eq] at this; exact this
  refine ⟨?_,fun u => P.vertical_zero x hx t u⟩
  obtain ⟨w,g,g'⟩ := cube P.G P.cubes 0 0 (D.z t)
  have e := P.stable _ g'.1 x hx
  rw [map_add,← add_assoc,LinearMap.add_apply] at e
  exact (R.add_mem_iff_right (P.stable w g.1 x hx)).mp e

end ShearedPencil

end CubicBentDuals
