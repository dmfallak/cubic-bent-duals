import CubicBentDuals.Isolation.ImagePeriods
import CubicBentDuals.Isolation.MinimumRadical

/-!
# Exactness of all near-unit minimum checks

No inexact minimum can occur. The bound uses only this check and the
opposite tensor's ranks. In particular, no unit classification is used
to descend and no lower bound on the joint minimum is needed.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

theorem minimum_periods (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x) (a : W)
    (ambient : ∀ w ≠ 0,
      finrank 𝔽 (LinearMap.range (T a)) ≤ finrank 𝔽 (LinearMap.range (U w)))
    (near : 1 - 2/2^30 ≤ rowCheck J f g a) :
    rowCheck J f g a = 1 ∧
    ∀ x ∈ polarImage J (T a), ∀ w, (∀ t ∈ polarImage J (T a), diff g x (w+t) = diff g x w) ∧
      ∀ v, coefficient J (diff f a) v ≠ 0 → diff g x (w+v) = diff g x w := by
  let L := polarImage J (T a)
  let d := finrank 𝔽 L
  have rank : d = finrank 𝔽 (LinearMap.range (T a)) := image_dim _ _
  have ev : Even d := rank.symm ▸ cf.even_rank J a
  have bound (w : W) (nw : w ≠ 0) : d ≤ finrank 𝔽 (LinearMap.range (U w)) :=
    rank.le.trans (ambient w nw)
  have orth (t : L) : J a t = 0 := by
    obtain ⟨w,hw⟩ := t.property
    change J.symm (T a w) = (t:W) at hw
    rw [js,← hw,J.apply_symm_apply,cf.symm,cf.diag]
    rfl
  obtain ⟨Y,compl⟩ := L.exists_isCompl
  obtain ⟨C⟩ := image_chart J (T a) (cf.symm a) (diff f a) (cf a) L Y rfl compl.symm
  let F := C.corrected g
  have h : Cubic F U := C.cubic g cg
  have loss : ∑ y, pairedLoss C.K (child F L.subtype Y.subtype y)
      (child F L.subtype Y.subtype (y+C.b)) < (Fintype.card Y:ℝ) / 32 := by
    have e := C.loss g a orth
    change _ ≤ 2 * (1 - rowCheck J f g a) * Fintype.card Y at e
    exact e.trans_lt (by
      linarith only [mul_le_mul_of_nonneg_right near (Nat.cast_nonneg (α := ℝ) (Fintype.card Y)),
        show 0 < (Fintype.card Y:ℝ) by positivity])
  have sl := h.radical_slopes L.subtype Y.subtype C.K C.chart C.symm C.b bound loss
  have alt (x : L) : C.K x x = 0 := by
    have z := C.quad 0 0
    simp only [map_zero,ZModModule.add_self] at z
    have e := C.quad x x
    rw [ZModModule.add_self,ZModModule.add_self,zero_add,z] at e
    exact e.symm
  obtain ⟨X,E,⟨S⟩⟩ := Isotropic.axes C.K (radical U L.subtype) C.symm alt
  let Z := Dual 𝔽 X
  have : Finite Z := Module.finite_of_finite 𝔽
  have : Finite (Dual 𝔽 Z) := Module.finite_of_finite 𝔽
  let _ : Fintype Z := Fintype.ofFinite _
  let _ : Fintype (Dual 𝔽 Z) := Fintype.ofFinite _
  have width : d = finrank 𝔽 E + 2 * finrank 𝔽 Z := by
    have size : finrank 𝔽 (Z × E × Dual 𝔽 Z) = d := S.e.finrank_eq
    rw [finrank_prod,finrank_prod,show finrank 𝔽 (Dual 𝔽 Z) = finrank 𝔽 Z from Subspace.dual_finrank_eq] at size
    omega
  have even : Even (finrank 𝔽 E) := by
    obtain ⟨m,hm⟩ := ev
    exact ⟨m - finrank 𝔽 Z,by omega⟩
  obtain ⟨l,same,form⟩ := C.axes_form S F sl
  let e := C.coordinates S
  let τ := Box.labels e h l form C.b
  have split (y : Y) (z : Z) (v : E) (x : Dual 𝔽 Z) :
      child F L.subtype Y.subtype y (S.e (z,v,x)) =
      x (z+l y) + child F (Box.i e) (Box.j e) (y,z) v := by
    have a' := form (y,z) v x
    change F (e ((y,z),v,x)) = x (z+l y) + F (e ((y,z),v,0)) at a'
    rw [Box.assemble e (y,z) v 0,map_zero,add_zero] at a'
    exact a'
  obtain ⟨s,φ,mag,eq⟩ := C.isotropic_check g a orth S.J S.e.toEquiv S.pair
    (Box.i e) (Box.j e) l same τ.perm (Box.label_shift e h l form C.b) split
  obtain ⟨exactRow,zero,c,sign⟩ := Box.exact_check e h l form C.b S.J S.symm d width (C.complete S) bound even
    (rowCheck J f g a) s φ mag eq near

  have pure := Box.pure e h l form C.b d (by change 2 * finrank 𝔽 Z ≤ d; omega) bound c φ sign
  have rad := C.full_radical S h zero
    (fun x hx => h.kill_image L.subtype Y.subtype C.chart C.K x (fun y => (sl x hx y).1)) pure
  refine ⟨exactRow,?_⟩
  intro x hx w
  have p := C.periods g (fun v => sl v (rad v)) ⟨x,hx⟩ w
  exact ⟨fun t ht => p.1 ⟨t,ht⟩,p.2⟩

theorem exact_minimum_check (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x) (a : W)
    (ambient : ∀ w ≠ 0,
      finrank 𝔽 (LinearMap.range (T a)) ≤ finrank 𝔽 (LinearMap.range (U w)))
    (near : 1 - 2/2^30 ≤ rowCheck J f g a) : rowCheck J f g a = 1 :=
  (minimum_periods cf cg J js a ambient near).1

theorem near_minimum_exact (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x) (a : W)
    (ambient : ∀ w ≠ 0,
      finrank 𝔽 (LinearMap.range (T a)) ≤ finrank 𝔽 (LinearMap.range (U w)))
    (near : pairedLoss J f g ≤ 1/2^30) : rowCheck J f g a = 1 := by
  apply exact_minimum_check cf cg J js a ambient
  have lo : 1 - 2 * pairedLoss J f g ≤ rowCheck J f g a := paired_check J f g js a
  linarith only [lo,near]

end CubicBentDuals
