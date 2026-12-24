import CubicBentDuals.Isolation.VerticalRank
import CubicBentDuals.Isolation.TranslatedWidth

/-!
# Removing the residual radical from the positive-width exclusion
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

variable {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

variable {Λ : Type*} [AddCommGroup Λ] [Module 𝔽 Λ] [Fintype Λ]
  [Fintype V] [Fintype W] [FiniteDimensional 𝔽 Z]
  {i : V →ₗ[𝔽] W} {j : Λ →ₗ[𝔽] W} {τ : Equiv.Perm Λ} {d : ℕ}

omit [Fintype V] [FiniteDimensional 𝔽 Z] in
private theorem dense_pullback (C : ShearData U i j τ d Z)
    (loss : Λ → ℝ) (nn : ∀ l, 0 ≤ loss l)
    (budget : ∑ l, loss l ≤ 4 / (2:ℝ)^30 * Fintype.card Λ) :
    15 * Fintype.card W < 16 * (univ.filter fun w => loss (C.π w) < 1/4).card := by
  let G := univ.filter fun w => loss (C.π w) < 1/4
  have h : (∑ w, ((1:ℝ) - (if w ∈ G then 1 else 0))) ≤ ∑ w, 4 * loss (C.π w) := by
    apply sum_le_sum
    intro w _
    split
    · linarith only [nn (C.π w)]
    · next bad =>
      simp only [G,mem_filter,mem_univ,true_and,not_lt] at bad
      linarith only [bad]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_mem,univ_inter,
    sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h
  have e := project_sum j C.π C.section_eq loss
  have small : ∑ w, loss (C.π w) ≤ 4 / (2:ℝ)^30 * Fintype.card W := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card Λ:ℝ))
    rw [e]
    exact (mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ (Fintype.card W:ℝ))).trans_eq
      (by ring)
  have a : 15 * (Fintype.card W:ℝ) < 16 * G.card := by
    linarith only [h,small,show 0 < (Fintype.card W:ℝ) by positivity]
  exact_mod_cast a

/-- In the coordinates X + Z + E the projection p reads the E component.
The maximality condition says that a radical direction in E that also
kills the mixed and vertical blocks already belongs to the old radical,
whose intersection with E is zero. -/
theorem residual_exclusion (h : Cubic F U) (J : V ≃ₗ[𝔽] Dual 𝔽 V)
    (js : ∀ x y, J x y = J y x) (C : ShearData U i j τ d Z)
    (p : W →ₗ[𝔽] V) (unchanged : ∀ w, p (C.shear.perm w) = p w)
    (rebase : ∀ x ∈ radical U i, ∀ w t, diff F (i x) (w + i t) =
      diff F (i x) (j (C.π w) + i (p w + t)))
    (maximal : ∀ x ∈ radical U i,
      (∀ z v, U (i x) (C.shear.z z) (i v) = 0) →
      (∀ z t, U (i x) (C.shear.z z) (C.shear.z t) = 0) → x = 0)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (ev : Even (finrank 𝔽 V))
    (budget : ∑ l, pairedLoss J (child F i j l) (child F i j (τ l)) ≤
      4 / (2:ℝ)^30 * Fintype.card Λ) : finrank 𝔽 V = 0 := by
  by_contra! nz
  apply nz
  apply positive_exclusion U i F h d ev ambient J js j τ C budget
  let R := radical U i
  let D := C.shear
  let loss (l : Λ) := pairedLoss J (child F i j l) (child F i j (τ l))
  let G := univ.filter fun w => loss (C.π w) < 1/4
  have dense : 15 * Fintype.card W < 16 * G.card :=
    dense_pullback C loss (fun _ => pairedLoss_nonneg _ _ _) budget
  have bound : ∀ w ≠ 0, finrank 𝔽 V + 2 * finrank 𝔽 Z ≤ finrank 𝔽 (LinearMap.range (U w)) :=
    fun w nw => C.width.symm.le.trans (ambient w nw)
  let N := variation U i (LinearMap.id : W →ₗ[𝔽] W) J
  obtain ⟨A,sl⟩ := h.slopes i (LinearMap.id : W →ₗ[𝔽] W) J
  let M (w : W) := A + N w
  have aff (x : V) (hx : x ∈ R) (w : W) (t : V) :
      diff (child F i j (C.π w)) x t =
        (diff F (i x) w + J (M w x) (p w)) + J (M w x) t := by
    have e := rebase x hx w (p w + t)
    rw [← add_assoc,ZModModule.add_self,zero_add] at e
    rw [child_diff,← e]
    change diff F (i x) ((LinearMap.id : W →ₗ[𝔽] W) w + i (p w + t)) = _
    rw [sl x hx w,map_add (J _),← add_assoc]
    rfl
  have rev (w : W) (hw : w ∈ G) (x : V) (hx : x ∈ R) (t : V) :
      diff F (i (M w x)) (j (C.π (D.perm w)) + i t) =
        (diff F (i x) w + J (M w x) (p w)) + J x t := by
    rw [show C.π (D.perm w) = τ (C.π w) from C.acts w,← child_diff]
    exact affine_match J js (h.child i j _) ((mem_filter.mp hw).2 :
      pairedLoss J (child F i j (C.π w)) (child F i j (τ (C.π w))) < 1/4) x (M w x) _
        (aff x hx w) t
  have stable (w : W) (hw : w ∈ G) (x : V) (hx : x ∈ R) : M w x ∈ R :=
    h.radical_of_affine i j J _ _ x _ (rev w hw x hx)
  have inv (w : W) (hw : w ∈ G) (x : V) (hx : x ∈ R) : M (D.perm w) (M w x) = x := by
    apply J.injective
    ext t
    have eq (s : V) := aff _ (stable w hw x hx) (D.perm w) s
    simp_rw [child_diff,rev w hw x hx] at eq
    have base := eq 0
    rw [map_zero,map_zero,add_zero,add_zero] at base
    exact (add_left_cancel ((eq t).trans (by rw [← base]))).symm
  have alt (w : W) (x : V) (hx : x ∈ R) : J (A x + N w x) x = 0 := by
    have e := sl x hx w x
    have l : diff F (i x) (w + i x) = diff F (i x) w := by
      rw [diff,add_assoc,ZModModule.add_self,add_zero,add_comm,diff]
    rw [LinearMap.id_apply,l] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have altN (w : W) (x : V) : J (N w x) x = 0 := by
    unfold N
    rw [variation_apply,h.flip,h.symm,h.diag]
    rfl
  have adj (w : W) (x t : V) : J (N w x) t = J x (N w t) := by
    unfold N
    rw [js x,variation_apply,variation_apply,h.symm]
  have high (β : Dual 𝔽 Z) (ne : β ≠ 0) :
      2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range (D.B β)) := by
    have bx : C.X β ≠ 0 := fun e => ne (C.independent 0 β (by simp [e])).2
    unfold D
    rw [C.component]
    have := bound _ bx
    omega
  let P : ShearedPencil J R D := ⟨A,N,G,dense,stable,inv,alt,altN,adj,js,high⟩
  apply P.trivial h i C.X C.independent C.component bound
  · intro x hx v
    refine ⟨(J v + J x).comp p,?_⟩
    intro w hw eq
    change M w x = v at eq
    subst v
    have e := rev w hw x hx (p w)
    have b := rebase _ (stable w hw x hx) (D.perm w) 0
    rw [map_zero,add_zero,add_zero,unchanged] at b
    rw [b,e,LinearMap.comp_apply,LinearMap.add_apply,add_assoc]
  · intro x hx
    refine maximal x hx.1 ?_
    intro z v
    have e : N (D.z z) x = 0 := hx.2 z
    have q := variation_apply (U := U) i (LinearMap.id : W →ₗ[𝔽] W) J (D.z z) x v
    change J (N (D.z z) x) v = U (D.z z) (i x) (i v) at q
    rw [e,map_zero,LinearMap.zero_apply,h.flip] at q
    exact q.symm

end CubicBentDuals
