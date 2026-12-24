import CubicBentDuals.Isolation.FanoOrder

/-!
# A translated pair of affine operator families has no variation
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

namespace InverseFamily
variable {X Y V : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  [AddCommGroup V] [Module 𝔽 V]

def Laws (a b : End 𝔽 V) := a*b = a+b ∧ b*a = b+a

theorem eliminate {u v w r s t : End 𝔽 V}
    (a : Laws u r) (b : Laws v (r+t)) (c : Laws w (r+s+t))
    (d : Laws (u+v) (s+t)) (e : Laws (v+w) (r+s)) (f : Laws (u+v+w) t)
    (g : Laws (u+w) s) : u = 0 ∧ v = 0 :=
  have z := constant (u := u) (v := v) (w := w) (r := r) (s := s) (t := t)
    ⟨a.1,b.1,c.1,d.1,e.1,f.1,g.1⟩ ⟨a.2,g.2,f.2,e.2,d.2,c.2,b.2⟩
  ⟨z.1,z.2.1⟩

variable [Fintype Y] {P : X ≃ Y} (size : Fintype.card Y = 8) (zero : P 0 = 0)
  (nl : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → P (x+y) ≠ P x + P y)
  (A : X →ₗ[𝔽] End 𝔽 V) (B : Y →ₗ[𝔽] End 𝔽 V) (law : ∀ x, Laws (A x) (B (P x)))

include size zero nl law

theorem vanish {x y z : X} (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) (eq : P z = P x + P y)
    (first : P (x+y+z) + P (x+y) = P x) : A x = 0 ∧ A y = 0 := by
  let g := x+y+z
  obtain ⟨a,b⟩ := ordered size zero nl nx ny ne eq first
  have py : P y = P x + P z := by rw [eq,← add_assoc,ZModModule.add_self,zero_add]
  have pg : P g = P x + P (y+z) + P z := by
    rw [add_right_comm _ (P (y+z)),← py]
    exact (move _ _ _).mp b
  have pd : P (x+y) = P (y+z) + P z := by
    have q : P (x+y) = P x + P g := (move _ _ _).mp ((add_comm _ _).trans first)
    rw [q,pg,← add_assoc,← add_assoc,ZModModule.add_self,zero_add]
  have pe : P (x+z) = P x + P (y+z) := by
    have q : P (x+z) = P z + P g := (move _ _ _).mp ((add_comm _ _).trans a)
    rw [q,pg,add_comm (P z),add_assoc,ZModModule.add_self,add_zero]
  apply eliminate (w := A g) (r := B (P x)) (s := B (P (y+z))) (t := B (P z)) (law x)
  · rw [← map_add,← py]
    exact law y
  · rw [← map_add,← map_add,← pg]
    exact law g
  · rw [← map_add,← map_add,← pd]
    exact law (x+y)
  · rw [← map_add,← map_add,← pe,show y+g = x+z by
      rw [show g = x+y+z from rfl,← add_assoc y,add_comm y,add_assoc x y,
        ZModModule.add_self,add_zero]]
    exact law (x+z)
  · rw [← map_add,← map_add,show x+y+g = z by
      rw [show g = x+y+z from rfl,← add_assoc,ZModModule.add_self,zero_add]]
    exact law z
  rw [← map_add,show x+g = y+z by
    rw [show g = x+y+z from rfl,← add_assoc,← add_assoc,ZModModule.add_self,zero_add]]
  exact law (y+z)

theorem all_zero (x : X) : A x = 0 := by
  by_cases nx : x = 0
  · rw [nx,map_zero]
  obtain ⟨y,ny,ne⟩ : ∃ y : X, y ≠ 0 ∧ x ≠ y := by
    let _ := Fintype.ofEquiv Y P.symm
    by_contra! none
    have small : (univ : Finset X) ⊆ {0,x} := by
      intro y _
      by_cases ny : y = 0
      · simp [ny]
      simp [none y ny]
    have h := card_le_card small
    rw [card_univ,Fintype.card_congr P,size,card_insert_of_notMem (by simp [Ne.symm nx]),
      card_singleton] at h
    omega
  obtain ⟨z,hz⟩ := P.surjective (P x+P y)
  rcases split size zero nl nx ny ne hz with h|h
  · exact (vanish size zero nl A B law nx ny ne hz h).1
  exact (vanish size zero nl A B law ny nx ne.symm (z := z)
    (by rwa [add_comm]) (by rwa [add_comm y x])).2

end InverseFamily

end Cutoff
end CubicBentDuals
