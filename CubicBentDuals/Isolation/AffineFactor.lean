import CubicBentDuals.Isolation.CyclicProduct

/-!
# The affine quotient of a translated family of permutations
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {I : Submodule 𝔽 Y} {b : Y} {Q : Quad G}

/-- The output L is a projection of the ambient inverse permutation.
A + N y acts on this quotient in the slice at the translated label. -/
structure Factor (Q : Quad G) (I : Submodule 𝔽 Y) (b : Y)
    (V : Type*) [AddCommGroup V] [Module 𝔽 V] where
  L : X →ₗ[𝔽] V
  onto : Function.Surjective L
  A : End 𝔽 V
  N : Y →ₗ[𝔽] End 𝔽 V
  inv : ∀ y x, (A + N (y+b)) ((A + N y) x) = x
  carry : ∀ y, L (G (y+b)) = (A + N y) (L (G y))
  mix : ∀ u ∈ I, ∃ v, ∀ y, L (Q.pol y u) = N y v

namespace Factor
variable (D : Factor Q I b V)

theorem rule (s : Y) :
    D.A * D.N s + D.N s * D.A = D.N s * D.N s + D.N b * D.N s := by
  ext x
  have h := D.inv s x
  have e := D.inv 0 x
  simp only [map_zero,zero_add,add_zero,LinearMap.add_apply] at e
  simp only [map_add,LinearMap.add_apply] at h
  have u := h.trans e.symm
  simp only [LinearMap.add_apply,End.mul_apply]
  apply add_right_cancel (b := D.A (D.N s x) + D.N s (D.A x))
  rw [ZModModule.add_self]
  apply add_left_cancel (a := D.A (D.A x) + D.N b (D.A x))
  conv_lhs => rw [add_zero,← u]
  abel

theorem commute (s t : Y) : Commute (D.N s) (D.N t) := by
  have h := D.rule (s+t)
  rw [map_add,mul_add,add_mul,add_mul,mul_add,mul_add,mul_add] at h
  have e : D.N s * D.N t + D.N t * D.N s = 0 := by
    apply add_left_cancel (a := (D.A*D.N s+D.N s*D.A) + (D.A*D.N t+D.N t*D.A))
    rw [add_zero,D.rule s,D.rule t]
    conv_rhs => rw [← D.rule s,← D.rule t,add_add_add_comm,h]
    abel
  exact add_right_cancel (e.trans (ZModModule.add_self _).symm)

theorem regular (all : ∀ s, D.N s ≠ 0 → Function.Bijective (D.N s)) :
    Regular (LinearMap.range D.N) D.A (D.N b) := by
  refine ⟨⟨_,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨s,rfl⟩; exact all s
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩; exact D.commute s t
  rintro _ ⟨s,rfl⟩
  rw [D.rule,(D.commute b s).eq]

theorem stable (s : Y) : LinearMap.ker (D.N s) ≤ (LinearMap.ker (D.N s)).comap D.A := by
  intro x hx
  have e := LinearMap.congr_fun (D.rule s) x
  simp only [LinearMap.add_apply,End.mul_apply,LinearMap.mem_ker.mp hx,map_zero,zero_add] at e
  exact e

theorem stableN (s t : Y) : LinearMap.ker (D.N s) ≤ (LinearMap.ker (D.N s)).comap (D.N t) := by
  intro x hx
  change D.N s (D.N t x) = 0
  rw [← End.mul_apply,(D.commute s t).eq,End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]

def quotient (s : Y) : Factor Q I b (V ⧸ LinearMap.ker (D.N s)) := by
  let K := LinearMap.ker (D.N s)
  let M : Y →ₗ[𝔽] End 𝔽 (V ⧸ K) := {
    toFun y := K.mapQ K (D.N y) (D.stableN s y)
    map_add' y z := by
      apply LinearMap.ext
      intro x
      obtain ⟨x,rfl⟩ := K.mkQ_surjective x
      change K.mkQ (D.N (y+z) x) = K.mkQ (D.N y x) + K.mkQ (D.N z x)
      rw [map_add,LinearMap.add_apply,map_add]
    map_smul' a y := by
      apply LinearMap.ext
      intro x
      obtain ⟨x,rfl⟩ := K.mkQ_surjective x
      change K.mkQ (D.N (a • y) x) = a • K.mkQ (D.N y x)
      rw [map_smul,LinearMap.smul_apply,map_smul] }
  refine ⟨K.mkQ.comp D.L,K.mkQ_surjective.comp D.onto,K.mapQ K D.A (D.stable s),M,?_,?_,?_⟩
  · intro y x
    obtain ⟨x,rfl⟩ := K.mkQ_surjective x
    exact congrArg K.mkQ (D.inv y x)
  · intro y
    exact congrArg K.mkQ (D.carry y)
  intro u hu
  obtain ⟨v,e⟩ := D.mix u hu
  exact ⟨K.mkQ v,fun y => congrArg K.mkQ (e y)⟩

end Factor

end Cutoff
end CubicBentDuals
