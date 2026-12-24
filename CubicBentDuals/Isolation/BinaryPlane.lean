import CubicBentDuals.Isolation.FanoEquations

/-!
# Three possible differences outside a plane on three bits
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

namespace InverseFamily
variable {X Y V : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  [AddCommGroup V] [Module 𝔽 V]

theorem cancel (x y : X) : x+y = 0 ↔ x = y :=
  ⟨fun e => add_right_cancel (e.trans (ZModModule.add_self y).symm),
    fun h => h ▸ ZModModule.add_self _⟩

theorem move (x y z : X) : x+y = z ↔ x = z+y := by
  constructor
  · intro e
    rw [← e,add_assoc,ZModModule.add_self,add_zero]
  intro e
  rw [e,add_assoc,ZModModule.add_self,add_zero]

theorem other [Fintype X] (size : Fintype.card X = 8) {a b c d : X}
    (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b)
    (hc : c ≠ 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ a+b)
    (hd : d ≠ 0 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ a+b)
    (cd : c ≠ d) : c+d = a ∨ c+d = b ∨ c+d = a+b := by
  let L : Finset X := {0,a,b,a+b}
  have four : L.card = 4 := by
    have z : a+b ≠ 0 := mt (cancel a b).mp ne
    have h : a ≠ a+b := by simpa using hb
    have k : b ≠ a+b := by simpa using ha
    unfold L
    rw [card_insert_of_notMem,card_insert_of_notMem,
      card_insert_of_notMem,card_singleton] <;> simp [ha.symm,hb.symm,z.symm,ne,h,k]
  let T := L.map (Equiv.addLeft c).toEmbedding
  have dis : Disjoint L T := by
    rw [Finset.disjoint_left]
    intro x hx m
    obtain ⟨y,hy,rfl⟩ := mem_map.mp m
    change c+y ∈ L at hx
    simp only [L,mem_insert,mem_singleton] at hx hy
    rw [move c,move c,move c,move c] at hx
    have h1 : a+b+a = b := by rw [add_right_comm,ZModModule.add_self,zero_add]
    have h2 : a+b+b = a := by rw [add_assoc,ZModModule.add_self,add_zero]
    have h3 : a+(a+b) = b := by rw [← add_assoc,ZModModule.add_self,zero_add]
    have h4 : b+(a+b) = a := by rw [add_comm,h2]
    rcases hy with q|q|q|q <;> rw [q] at hx <;>
      simp only [add_zero,zero_add,ZModModule.add_self,h1,h2,h3,h4,add_comm b a] at hx <;> grind
  have all : L ∪ T = univ := eq_univ_of_card _ (by rw [card_union_of_disjoint dis,
    show T.card = L.card from card_map _,four,size])
  have out : d ∉ L := by simp [L,hd]
  obtain ⟨y,hy,e⟩ := mem_map.mp ((mem_union.mp (show d ∈ L ∪ T by rw [all]; simp)).resolve_left out)
  change c+y = d at e
  rw [← e,← add_assoc,ZModModule.add_self,zero_add]
  simp only [L,mem_insert,mem_singleton] at hy
  exact hy.resolve_left fun z => cd (by simpa [z] using e)

end InverseFamily

end Cutoff
end CubicBentDuals
