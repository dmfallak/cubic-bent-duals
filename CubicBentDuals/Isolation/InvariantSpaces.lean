import CubicBentDuals.Isolation.BlockFloor

/-!
# Invariant spaces over the binary field
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

variable {ι : Type*} {A : ι → Module.End 𝔽 V} {M : Submodule 𝔽 V} {f g : Module.End 𝔽 V}

def Stable (f : Module.End 𝔽 V) (M : Submodule 𝔽 V) : Prop := ∀ ⦃v⦄, v ∈ M → f v ∈ M
def ClosedFor (A : ι → Module.End 𝔽 V) (M : Submodule 𝔽 V) : Prop := ∀ i, Stable (A i) M
def Simple (A : ι → Module.End 𝔽 V) : Prop := ∀ M, ClosedFor A M → M ≠ ⊥ → M = ⊤

theorem Stable.add (h : Stable f M) (k : Stable g M) : Stable (f + g) M :=
  fun _ hv => add_mem (h hv) (k hv)

theorem Stable.mul (h : Stable f M) (k : Stable g M) : Stable (f * g) M :=
  fun _ hv => h (k hv)

theorem stable_one : Stable (1 : Module.End 𝔽 V) M := fun _ h => h

theorem Stable.pow (h : Stable f M) (n : ℕ) : Stable (f ^ n) M := by
  induction n with
  | zero => rw [pow_zero]; exact stable_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem twice {W : Type*} [AddCommGroup W] [Module 𝔽 W] (x y : W) : x + (x + y) = y := by
  rw [← add_assoc,ZModModule.add_self,zero_add]

theorem cancel {W : Type*} [AddCommGroup W] [Module 𝔽 W] {x y : W} (h : x + y = 0) :
    x = y := by rw [← twice x y,h,add_zero]

variable [Fintype V]

theorem finite_spaces : Finite ((Submodule 𝔽 V)) :=
  Finite.of_injective (fun H : Submodule 𝔽 V => (H : Set V)) SetLike.coe_injective

theorem Stable.onto (h : Stable f M) (i : Function.Injective f) {v} (hv : v ∈ M) :
    ∃ w ∈ M, f w = v := by
  let F : M → M := fun x => ⟨_,h x.property⟩
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective
    (show Function.Injective F from fun _ _ e => Subtype.ext (i (congrArg Subtype.val e)))
    ⟨v,hv⟩
  exact ⟨w,w.property,congrArg Subtype.val hw⟩

omit [Fintype V] in
theorem inj_left (h : f * g = 1) : Function.Injective g :=
  by exact (show Function.LeftInverse f g from fun x => LinearMap.congr_fun h x).injective

theorem flip_mul (h : f * g = 1) : g * f = 1 := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := Finite.surjective_of_injective (inj_left h) v
  rw [Module.End.mul_apply,← Module.End.mul_apply f g,h,Module.End.one_apply,Module.End.one_apply]

theorem Stable.inverse (h : Stable f M) (k : g * f = 1) : Stable g M := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := h.onto (inj_left k) hv
  rwa [← Module.End.mul_apply,k,Module.End.one_apply]

theorem minimal_inside (A : ι → Module.End 𝔽 V) (hm : M ≠ ⊥) (ha : ClosedFor A M) :
    ∃ N : Submodule 𝔽 V, N ≤ M ∧ Minimal (fun L => L ≠ ⊥ ∧ ClosedFor A L) N := by
  let := finite_spaces (V := V)
  obtain ⟨N,⟨hN,ne,c⟩,h⟩ :=
    (Set.toFinite {N : Submodule 𝔽 V | N ≤ M ∧ N ≠ ⊥ ∧ ClosedFor A N}).exists_minimal
      ⟨M,le_rfl,hm,ha⟩
  exact ⟨N,hN,⟨ne,c⟩,fun L hL l => h ⟨l.trans hN,hL⟩ l⟩

omit [Fintype V] in
theorem kill_min {N : Submodule 𝔽 V} (h : Minimal (fun L => L ≠ ⊥ ∧ ClosedFor A L) N)
    (comm : ∀ i, ∀ v ∈ N, f (A i v) = A i (f v))
    (z : ∃ v ∈ N, v ≠ 0 ∧ f v = 0) : ∀ v ∈ N, f v = 0 := by
  obtain ⟨v,hv,nv,k⟩ := z
  have ne : N ⊓ LinearMap.ker f ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨v,⟨hv,k⟩,nv⟩
  have sub : N ≤ N ⊓ LinearMap.ker f := h.2 ⟨ne,fun i x hx =>
    ⟨h.1.2 i hx.1,LinearMap.mem_ker.mpr (by rw [comm i x hx.1,LinearMap.mem_ker.mp hx.2,map_zero])⟩⟩
    inf_le_left
  exact fun _ hx => (sub hx).2

/-- Commuting maps on a nonzero invariant space with cube zero have
a nonzero common kernel there. Commutativity is only needed on that space. -/
theorem common_zero (A : ι → Module.End 𝔽 V) (hm : M ≠ ⊥) (ha : ClosedFor A M)
    (comm : ∀ i j, ∀ v ∈ M, A i (A j v) = A j (A i v))
    (nil : ∀ i, ∀ v ∈ M, A i (A i (A i v)) = 0) :
    ∃ v ∈ M, v ≠ 0 ∧ ∀ i, A i v = 0 := by
  obtain ⟨N,l,h⟩ := minimal_inside A hm ha
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp h.1.1
  refine ⟨v,l hv,nv,fun i => kill_min (f := A i) h (fun j x hx => comm i j x (l hx)) ?_ v hv⟩
  by_cases a : A i v = 0
  · exact ⟨v,hv,nv,a⟩
  by_cases b : A i (A i v) = 0
  · exact ⟨_,h.1.2 i hv,a,b⟩
  exact ⟨_,h.1.2 i (h.1.2 i hv),b,nil i v (l hv)⟩

end Isotropy
end CubicBentDuals
