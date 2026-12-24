import CubicBentDuals.Isolation.VectorQuadratic

/-!
# Third differences of the product of a quadratic operator and a linear value
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

variable (P : Quad F) (N : Y →ₗ[𝔽] End 𝔽 V) (L : X →ₗ[𝔽] V)

theorem product_face (a x y : X) :
    face (fun w => N (F w) (L w)) a x y =
    N (face F a x y) (L a) +
      N (F (a+x+y) + F (a+x)) (L x) + N (F (a+x+y) + F (a+y)) (L y) := by
  simp only [face,map_add,LinearMap.add_apply]
  ac_rfl

include P in
theorem third_product
    (quadratic : ∀ a x y, face (fun w => N (F w) (L w)) a x y =
      face (fun w => N (F w) (L w)) 0 x y) (x y z : X) :
    N (P.pol x y) (L z) = N (P.pol y z) (L x) + N (P.pol x z) (L y) := by
  have e := quadratic z x y
  rw [product_face,product_face,P.square,map_zero,map_zero,zero_add,zero_add,zero_add] at e
  have h (s t : X) :
      F (z+s+t) + F (z+s) + (F (s+t)+F s) = P.pol t z := by
    rw [P.diff,P.diff,map_add]
    abel_nf
    simp [two_smul,ZModModule.add_self]
  apply add_right_cancel (b := N (F (z+x+y) + F (z+x)) (L x) +
    N (F (z+x+y) + F (z+y)) (L y))
  rw [← add_assoc,e,← h x y,← h y x,add_right_comm z y x,add_comm y x,
    map_add N (_ + _) (_ + _),map_add N (_ + _) (_ + _),
    LinearMap.add_apply,LinearMap.add_apply,add_add_add_comm
      (N (F (z+x+y) + F (z+x)) (L x)),add_comm (_ + _) (_ + _),← add_assoc,
      ZModModule.add_self,zero_add]

include P in
theorem rigid_product [FiniteDimensional 𝔽 X] [Finite V] {A δ : End 𝔽 V} {d : ℕ}
    (p : Regular (LinearMap.range N) A δ)
    (surj : Function.Surjective L) (low : P.Lower d) (high : 2 < d)
    (quadratic : ∀ a x y, face (fun w => N (F w) (L w)) a x y =
      face (fun w => N (F w) (L w)) 0 x y) : N = 0 := by
  by_contra bad
  obtain ⟨t,u,nu⟩ : ∃ t u, N t u ≠ 0 := by
    by_contra! all
    exact bad (by ext; apply all)
  have : Nontrivial V := ⟨_,_,nu⟩
  obtain ⟨φ,nφ⟩ := Module.Projective.exists_dual_ne_zero 𝔽 nu
  let c := φ.comp ((LinearMap.applyₗ (R := 𝔽) (M₂ := V) u).comp N)
  have nc : c ≠ 0 := fun e => nφ (LinearMap.congr_fun e t)
  obtain ⟨a,b,ab⟩ := P.significant low (by omega) nc
  have cyc : Cycle (LinearMap.range N) L (fun x y => N (P.pol x y)) := by
    refine ⟨surj,fun x y => ⟨_,rfl⟩,third_product P N L quadratic,a,b,?_⟩
    intro e
    apply ab
    change φ (N (P.pol a b) u) = 0
    rw [e,LinearMap.zero_apply,map_zero]
  let k := φ.comp ((N t).comp L)
  have kill (x : X) (hx : x ∈ LinearMap.ker k) (s : Y) : φ (N s (L x)) = 0 := by
    by_cases z : N s = 0
    · rw [z,LinearMap.zero_apply,map_zero]
    have nt : N t ≠ 0 := fun e => nu (LinearMap.congr_fun e u)
    rw [p.singleton cyc (LinearMap.mem_range_self _ s) z (LinearMap.mem_range_self _ t) nt]
    exact hx
  obtain ⟨w,hw⟩ := surj u
  apply P.no_plane low high nc k
  intro x hx y hy
  change φ (N (P.pol x y) u) = 0
  rw [← hw,cyc.eq,map_add,kill x hx,kill y hy,zero_add]

end Cutoff
end CubicBentDuals
