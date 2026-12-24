import CubicBentDuals.Isolation.PairedChecks

/-!
# Restricting a cubic to its labeled children

A cubic is specified by its binary third difference. Its children are
restrictions along one common linear map, with the label determining
the base. This gives the ambient quadratic for each derivative, including
its constant, which is needed in the signed comparison.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Λ : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Λ] [Module 𝔽 Λ]

def Cubic (F : W → 𝔽) (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) : Prop :=
  ∀ u a b, diff F u (a+b) = diff F u a + diff F u b + diff F u 0 + U u a b

def restrictThird (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W) :
    V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V where
  toFun v := (U (i v)).comp i i
  map_add' a b := by ext x y; simp
  map_smul' c a := by ext x y; simp

def child (F : W → 𝔽) (i : V →ₗ[𝔽] W) (j : Λ →ₗ[𝔽] W) (l : Λ) (x : V) :=
  F (j l + i x)

variable {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} (h : Cubic F U)
include h

theorem Cubic.symm (u x y : W) : U u x y = U u y x := by
  have e := h u x y
  rw [add_comm x y,h,add_comm (diff F u y)] at e
  exact (add_left_cancel e).symm

theorem Cubic.flip (u v : W) : U u v = U v u := by
  ext x
  have a := second_diff (U u) (diff F u) (h u) v x 0
  have b := second_diff (U v) (diff F v) (h v) u x 0
  simp only [diff,zero_add] at a b
  rw [← a,← b, add_comm v u, add_right_comm v x u, add_right_comm u x v]
  ac_rfl

theorem Cubic.diag (u : W) : U u u = 0 := by
  ext x
  have e := second_diff (U u) (diff F u) (h u) u x 0
  simp only [diff,zero_add,ZModModule.add_self,add_right_comm u x u] at e
  change U u u x = 0
  rw [← e,add_comm u x]
  linear_combination ZModModule.add_self (F x) + ZModModule.add_self (F (x+u)) +
    ZModModule.add_self (F 0) + ZModModule.add_self (F u)

omit h in
theorem child_diff (i : V →ₗ[𝔽] W) (j : Λ →ₗ[𝔽] W) (u : V) (l : Λ) (x : V) :
    diff (child F i j l) u x = diff F (i u) (j l + i x) := by
  simp [diff,child,add_assoc]

theorem Cubic.child (i : V →ₗ[𝔽] W) (j : Λ →ₗ[𝔽] W) (l : Λ) :
    Cubic (child F i j l) (restrictThird U i) := by
  intro u a b
  simp only [child_diff,map_zero,add_zero,map_add,← add_assoc]
  change _ = _ + U (i u) (i a) (i b)
  rw [← second_diff (U (i u)) _ (h _) (i a) (i b) (j l)]
  linear_combination -ZModModule.add_self (diff F (i u) (j l+i a))
    - ZModModule.add_self (diff F (i u) (j l+i b)) - ZModModule.add_self (diff F (i u) (j l))


omit h in
theorem child_entry [Fintype V] (i : V →ₗ[𝔽] W) (j : Λ →ₗ[𝔽] W)
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (u v : V) (l : Λ) :
    coefficient J (diff (child F i j l) u) v =
      (labelSum i (diff F (i u)) (J v) (j l) : ℝ) / Fintype.card V := by
  simp [coefficient, labelSum, child_diff]

theorem Cubic.even_rank [Fintype W] (J : W ≃ₗ[𝔽] Dual 𝔽 W) (a : W) :
    Even (finrank 𝔽 (LinearMap.range (U a))) := by
  let q := diff F a
  obtain ⟨v,hv⟩ : ∃ v, labelSum LinearMap.id q (J v) 0 ≠ 0 := by
    by_contra! hz
    have n := label_norm LinearMap.id q J 0
    simp [hz] at n
    exact (by positivity : (Fintype.card W:ℤ)^2 ≠ 0) n.symm
  obtain ⟨b,hb,_⟩ := coefficient_power J q (U a) (h.symm a) (h a) v
    (div_ne_zero (by exact_mod_cast hv) (by positivity))
  exact ⟨b,by rw [hb,two_mul]⟩

end CubicBentDuals
