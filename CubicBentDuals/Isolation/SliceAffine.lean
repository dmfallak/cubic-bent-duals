import CubicBentDuals.Isolation.PolarQuotient

/-!
# No affine component survives in a wide derivative slice
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

namespace Slice
variable (S : Slice G V) (Q : Quad G)

def factor : Factor Q (LinearMap.range S.i) S.b (V ⧸ S.image Q) := by
  let K := S.image Q
  have e (t : Y) : S.act Q S.b + S.variation Q t = S.act Q (t+S.b) := by
    have a : S.variation Q (t+S.b) = S.variation Q t + S.variation Q S.b := map_add _ _ _
    change S.act Q (t+S.b) + S.act Q 0 =
      S.variation Q t + (S.act Q S.b + S.act Q 0) at a
    rw [← add_assoc] at a
    rw [add_comm,add_right_cancel a]
  refine ⟨K.mkQ.comp S.N,K.mkQ_surjective.comp S.onto,S.act Q S.b,S.variation Q,?_,?_,?_⟩
  · intro y z
    rw [e,e,add_assoc,ZModModule.add_self,add_zero]
    exact S.inverse Q y z
  · intro y
    have r := S.slope_apply Q (y+S.b) (S.f y 0)
    rw [S.inv,zero_add] at r
    rw [e]
    have zero (t : Y) : S.f t 0 = S.N (G t) := by simp [f]
    rw [zero,zero] at r
    exact r.symm
  rintro _ ⟨z,rfl⟩
  exact ⟨K.mkQ z,fun t => (S.variation_mk Q t z).symm⟩

theorem full_image [FiniteDimensional 𝔽 X] [FiniteDimensional 𝔽 Y] [Finite V]
    (P : Quad F) (inv : Function.LeftInverse G F) {d : ℕ}
    (low : P.Lower d) (high : 2 < d) (back : Q.Lower d)
    (wide : finrank 𝔽 Y < finrank 𝔽 (LinearMap.range S.i) + d) :
    S.image Q = ⊤ := by
  by_contra bad
  let K := S.image Q
  obtain ⟨z,nz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr bad)
  have : Nontrivial (V ⧸ K) := ⟨K.mkQ z,0,fun e => nz.2 ((Submodule.Quotient.mk_eq_zero K).mp e)⟩
  have : Finite (V ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
  exact Factor.exclude P inv low high back wide (S.factor Q)

theorem no_affine [FiniteDimensional 𝔽 X] [FiniteDimensional 𝔽 Y] [Finite V]
    (P : Quad F) (inv : Function.LeftInverse G F) {d : ℕ}
    (low : P.Lower d) (high : 2 < d) (back : Q.Lower d)
    (wide : finrank 𝔽 Y < finrank 𝔽 (LinearMap.range S.i) + d)
    (t : Y) (c : Dual 𝔽 V) (nc : c ≠ 0) : (S.quad Q t).component c ≠ 0 := by
  intro zero
  apply nc
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← S.full_image Q P inv low high back wide]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,rfl⟩
  exact LinearMap.congr_fun (LinearMap.congr_fun zero x) y

end Slice

end Cutoff
end CubicBentDuals
