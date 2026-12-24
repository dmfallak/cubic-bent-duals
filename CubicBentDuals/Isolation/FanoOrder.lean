import CubicBentDuals.Isolation.BinaryPlane

/-!
# Ordering a pair of disjoint Fano planes
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

namespace InverseFamily
variable {X Y V : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  [AddCommGroup V] [Module 𝔽 V]

variable [Fintype Y] {P : X ≃ Y} (size : Fintype.card Y = 8) (zero : P 0 = 0)
  (nl : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → P (x+y) ≠ P x + P y)
  {x y z : X}

include size zero nl
theorem split (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) (eq : P z = P x + P y) :
    P (x+y+z) + P (x+y) = P x ∨ P (x+y+z) + P (x+y) = P y := by
  have px : P x ≠ 0 := fun e => nx (P.injective (e.trans zero.symm))
  have py : P y ≠ 0 := fun e => ny (P.injective (e.trans zero.symm))
  have nz : z ≠ 0 := fun h => ne (P.injective
    ((cancel _ _).mp (eq.symm.trans (by rw [h,zero]))))
  have xz : x ≠ z := by
    intro e
    rw [← e] at eq
    exact py (by simpa using eq)
  have yz : y ≠ z := by
    intro e
    rw [← e] at eq
    exact px (by simpa using eq)
  have d : x+y ≠ z := fun h => nl x y nx ny ne (by rw [h,eq])
  have nd : x+y ≠ 0 := mt (cancel _ _).mp ne
  have nz' : x+y+z ≠ 0 := mt (cancel _ _).mp d
  have g1 : x+y+z ≠ x := by rw [add_assoc]; simpa using mt (cancel y z).mp yz
  have g2 : x+y+z ≠ y := by rw [add_comm x y,add_assoc]; simpa using mt (cancel x z).mp xz
  have a := other size px py (P.injective.ne ne) (c := P (x+y+z)) (d := P (x+y))
    (by rw [← eq,← zero]; exact ⟨P.injective.ne nz',P.injective.ne g1,
      P.injective.ne g2,P.injective.ne (by simpa using nd)⟩)
    (by rw [← eq,← zero]; exact ⟨P.injective.ne nd,P.injective.ne (by simpa using ny),
      P.injective.ne (by simpa using nx),P.injective.ne d⟩)
    (P.injective.ne (by simpa using nz))
  rcases a with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  exfalso
  apply nl _ _ nd nz d
  rw [(move _ _ _).mp h,eq,add_comm]

theorem ordered (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) (eq : P z = P x + P y)
    (first : P (x+y+z) + P (x+y) = P x) :
    P (x+y+z) + P (x+z) = P z ∧ P (x+y+z) + P (y+z) = P y := by
  have px : P x ≠ 0 := fun e => nx (P.injective (e.trans zero.symm))
  have py : P y ≠ 0 := fun e => ny (P.injective (e.trans zero.symm))
  have nz : z ≠ 0 := fun h => ne (P.injective
    ((cancel _ _).mp (eq.symm.trans (by rw [h,zero]))))
  have xz : x ≠ z := fun e => py (by rw [← e] at eq; simpa using eq)
  have yz : y ≠ z := fun e => px (by rw [← e] at eq; simpa using eq)
  have k := split size zero nl nx nz xz (z := y)
    (by rw [eq,← add_assoc,ZModModule.add_self,zero_add])
  rw [add_right_comm x z y] at k
  have second := k.resolve_left (fun e => yz
    (add_left_cancel (P.injective (add_left_cancel (first.trans e.symm)))))
  have l := split size zero nl ny nz yz (z := x)
    (by rw [eq,add_comm (P x),← add_assoc,ZModModule.add_self,zero_add])
  rw [add_comm (y+z) x,← add_assoc] at l
  exact ⟨second,l.resolve_right fun e => ne
    (add_right_cancel (P.injective (add_left_cancel (second.trans e.symm))))⟩

end InverseFamily

end Cutoff
end CubicBentDuals
