import CubicBentDuals.Isolation.RestrictedFamily

/-!
# Exact inverse restrictions from the eight child loss bounds
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

namespace InverseFamily
variable {X Y V : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  [AddCommGroup V] [Module 𝔽 V]

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype V]
  {f g : W → 𝔽} {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}
  (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x)
  (i k : V →ₗ[𝔽] W) (j : X →ₗ[𝔽] W) (l : Y →ₗ[𝔽] W)

include js

theorem actions (cg : Cubic g U) (a b : End 𝔽 V)
    (sl : ∀ u ∈ radical T i, ∀ x t, diff f (i u) (j x+i t) =
      diff f (i u) (j x) + J (a u + variation T i j J x u) t)
    (sr : ∀ v ∈ radical U k, ∀ y t, diff g (k v) (l y+k t) =
      diff g (k v) (l y) + J (b v + variation U k l J y v) t)
    (x : X) (y : Y) (loss : pairedLoss J (child f i j x) (child g k l y) < 1/4) :
    Acts (radical T i) (radical U k) (a+variation T i j J x) (b+variation U k l J y) := by
  intro u hu
  let v := a u + variation T i j J x u
  have e := affine_match J js (cg.child k l y) loss u v (diff f (i u) (j x))
    (fun t => by rw [child_diff]; exact sl u hu x t)
  simp only [child_diff] at e
  have hv := cg.radical_of_affine k l J y v u _ e
  refine ⟨hv,?_⟩
  apply J.injective
  ext t
  have p := sr v hv y t
  rw [e,show diff g (k v) (l y) = diff f (i u) (j x) by simpa using e 0] at p
  exact (add_left_cancel p).symm

theorem mixed_zero [Fintype X] [Fintype Y] (cf : Cubic f T) (cg : Cubic g U)
    (π : X ≃ Y) (size : finrank 𝔽 X = 3) (low : Floor (⇑π) 2)
    (loss : ∀ x, pairedLoss J (child f i j x) (child g k l (π x)) < 1/4)
    (u : V) (hu : u ∈ radical T i) (x : X) (t : V) :
    T (j x) (i u) (i t) = 0 := by
  obtain ⟨a,sl⟩ := cf.slopes i j J
  obtain ⟨b,sr⟩ := cg.slopes k l J
  have z := stable π size low _ _ a b (variation T i j J) (variation U k l J)
    (fun z => actions J js i k j l cg a b sl sr z (π z) (loss z))
    (fun z => actions J js k i l j cf b a sr sl (π z) z
      (by rw [pairedLoss_swap J js]; exact loss z)) u hu x
  rw [← variation_apply i j J x u t,z,map_zero]
  rfl

end InverseFamily

end Cutoff
end CubicBentDuals
