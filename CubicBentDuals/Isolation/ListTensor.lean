import CubicBentDuals.Isolation.WordCharts

/-!
# The common third tensor at a singleton root
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Bridge

variable {n k p a m : ℕ}
  {W I : Type} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]

omit [Module 𝔽 W] in
private theorem commute (f : W → 𝔽) (a b : W) :
    diff (diff f a) b = diff (diff f b) a := by
  funext t
  unfold diff
  rw [add_right_comm t b a]
  abel

private def third (f : W → 𝔽) (u a b : W) := diff (diff (diff f u) a) b 0

private theorem tensor (f : W → 𝔽)
    (h : ∀ u a b x y, diff (diff (diff f u) a) b x = diff (diff (diff f u) a) b y)
    : ∃ T, Cubic f T := by
  have last (u a b c : W) : third f u a (b+c) = third f u a b + third f u a c := by
    unfold third
    rw [h u a c 0 b]
    let g := diff (diff f u) a
    change diff g (b+c) 0 = diff g b 0 + diff g c b
    simp only [diff,zero_add]
    rw [add_add_add_comm,add_comm (g 0),← add_assoc,add_right_comm (g b),
      ZModModule.add_self,zero_add]
  have mid (u a b c : W) : third f u (a+b) c = third f u a c + third f u b c := by
    unfold third
    rw [commute _ (a+b),commute _ a c,commute _ b c]
    exact last u c a b
  have first (u v a b : W) : third f (u+v) a b = third f u a b + third f v a b := by
    unfold third
    rw [commute f (u+v),commute f u a,commute f v a]
    exact mid a u v b
  let B := fun u => Cutoff.binaryLinear (fun a => Cutoff.binaryLinear (third f u a) (last u a))
    (by intro x y; ext z; exact mid u x y z)
  let T := Cutoff.binaryLinear B (by intro x y; ext a b; exact first x y a b)
  refine ⟨T,fun u a b => ?_⟩
  change _ = _ + third f u a b
  let g := diff f u
  change g (a+b) = g a + g b + g 0 + diff (diff g a) b 0
  simp only [diff,zero_add,add_comm b a]
  calc
    _ = g (a+b) + ((g a + g b + g 0) + (g a + g b + g 0)) := by
      rw [ZModModule.add_self,add_zero]
    _ = _ := by abel

private theorem deriv_chart (e : Word n ≃ₗ[𝔽] W) (b : Basis n → Bool) (f : W → 𝔽)
    (eq : ∀ x, bit (b x) = f (chart e x)) (u x : Basis n) :
    bit (bDeriv b u x) = diff f (chart e u) (chart e x) := by
  rw [bDeriv,bit_xor,eq,eq,chart_add,diff,add_comm]

theorem list_tensor (P : Phase n) (e : Word n ≃ₗ[𝔽] W) :
    ∃ f : W → 𝔽, ∃ T, Cubic f T ∧ ∀ x, bit (phaseBit P x) = f (chart e x) := by
  let f := fun w => bit (phaseBit P ((chart e).symm w))
  have eq (x) : bit (phaseBit P x) = f (chart e x) := by simp [f]
  refine ⟨f,?_⟩
  suffices ∃ T, Cubic f T by exact ⟨this.choose,this.choose_spec,eq⟩
  have d : Degree 3 (phaseBit P) := degree_subst (d := 1) P id degree_coord
  apply tensor
  intro u a b x y
  obtain ⟨u,rfl⟩ := (chart e).surjective u
  obtain ⟨a,rfl⟩ := (chart e).surjective a
  obtain ⟨b,rfl⟩ := (chart e).surjective b
  obtain ⟨x,rfl⟩ := (chart e).surjective x
  obtain ⟨y,rfl⟩ := (chart e).surjective y
  have h := deriv_chart e _ _ (deriv_chart e _ _ (deriv_chart e _ _ eq u) a) b
  rw [← h,← h,d u a b x y]

end Bridge
end CubicBentDuals
