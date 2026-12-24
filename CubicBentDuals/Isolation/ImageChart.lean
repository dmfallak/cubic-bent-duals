import CubicBentDuals.Isolation.TranslatedGrowth
import Mathlib.LinearAlgebra.Projection

/-!
# Quadratic signs on a contraction image

Identify the polar image using an arbitrary perfect pairing. A linear
section of the polar induces a perfect pairing on the image and the
quadratic correction in the translated slice formula.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]

def polarImage (J : W ≃ₗ[𝔽] Dual 𝔽 W) (B : LinearMap.BilinForm 𝔽 W) : Submodule 𝔽 W :=
  LinearMap.range (J.symm.toLinearMap.comp B)

omit [Fintype W] in
theorem image_dim (J : W ≃ₗ[𝔽] Dual 𝔽 W) (B : LinearMap.BilinForm 𝔽 W) :
    finrank 𝔽 (polarImage J B) = finrank 𝔽 (LinearMap.range B) := by
  rw [polarImage,LinearMap.range_comp,J.symm.finrank_map_eq]

structure ImageChart (J : W ≃ₗ[𝔽] Dual 𝔽 W) (q : W → 𝔽) (L Y : Submodule 𝔽 W) where
  compl : IsCompl Y L
  b : Y
  K : L ≃ₗ[𝔽] Dual 𝔽 L
  symm : ∀ s t, K s t = K t s
  Q : L → 𝔽
  quad : ∀ s t, Q (s+t) = Q s + Q t + K s t
  mag : coefficient J q b ^ 2 * (Fintype.card L:ℝ) = 1
  row : ∀ (y : Y) (v : L), coefficient J q ((y:W)+v) =
    if y = b then (chi (Q v):ℝ) * coefficient J q b else 0

theorem image_shift (J : W ≃ₗ[𝔽] Dual 𝔽 W) (B : LinearMap.BilinForm 𝔽 W)
    (symm : ∀ x y, B x y = B y x) (q : W → 𝔽)
    (quad : ∀ x y, q (x+y) = q x + q y + q 0 + B x y)
    (x b v : W) (eq : B x = J v) :
    coefficient J q (b+v) = (chi (q x + q 0 + J b x):ℝ) * coefficient J q b := by
  have e : mixed B LinearMap.id x = J v := by
    rw [← eq]
    ext y
    exact symm y x
  have h := move_both B LinearMap.id q quad (J b) 0 x
  have mv := move_child LinearMap.id q (J b + J v) 0 x
  simp only [LinearMap.id_apply] at mv
  rw [e,mv,zero_add,
    LinearMap.add_apply,← eq] at h
  have zero : B x x = 0 := by
    have a := quad x x
    rw [ZModModule.add_self,ZModModule.add_self,zero_add] at a
    exact add_left_cancel (a.symm.trans (add_zero _).symm)
  rw [zero,add_zero,eq] at h
  have r : labelSum LinearMap.id q (J (b+v)) 0 =
      chi (q x + q 0 + J b x) * labelSum LinearMap.id q (J b) 0 := by
    rw [map_add,chi_add,mul_comm (chi (q x + q 0)),mul_assoc,← h,
      ← mul_assoc,← sq,chi_sq,one_mul]
  rw [coefficient,r,Int.cast_mul,mul_div_assoc]
  rfl

omit [Fintype W] in
theorem image_section (J : W ≃ₗ[𝔽] Dual 𝔽 W) (B : LinearMap.BilinForm 𝔽 W)
    (L : Submodule 𝔽 W) (eq : L = polarImage J B) :
    ∃ p : L →ₗ[𝔽] W, ∀ v : L, B (p v) = J v := by
  subst L
  let r := J.symm.toLinearMap.comp B
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  refine ⟨p,fun v => ?_⟩
  have e : J.symm (B (p v)) = (v:W) := congrArg Subtype.val (LinearMap.congr_fun hp v)
  exact J.symm_apply_eq.mp e

theorem image_chart (J : W ≃ₗ[𝔽] Dual 𝔽 W) (B : LinearMap.BilinForm 𝔽 W)
    (symm : ∀ x y, B x y = B y x) (q : W → 𝔽)
    (quad : ∀ x y, q (x+y) = q x + q y + q 0 + B x y)
    (L Y : Submodule 𝔽 W) (eq : L = polarImage J B) (compl : IsCompl Y L) :
    Nonempty (ImageChart J q L Y) := by
  obtain ⟨p,hp⟩ := image_section J B L eq
  have inj : Function.Injective (B.comp p p) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    change u = 0
    apply Subtype.ext
    apply J.injective
    rw [← hp,Submodule.coe_zero,map_zero]
    ext w
    let v : L := ⟨J.symm (B w),by exact eq.ge ⟨w,rfl⟩⟩
    have e : B (p v) = B w := by
      rw [hp]
      exact J.apply_symm_apply _
    rw [symm,← e,symm]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
  let K := LinearEquiv.ofInjectiveOfFinrankEq (B.comp p p) inj Subspace.dual_finrank_eq.symm
  obtain ⟨u,hu⟩ : ∃ u, labelSum LinearMap.id q (J u) 0 ≠ 0 := by
    by_contra! h
    have n := label_norm LinearMap.id q J 0
    simp [h] at n
    exact (by positivity : (Fintype.card W:ℤ)^2 ≠ 0) n.symm
  obtain ⟨⟨b,t⟩,rfl⟩ := (Y.prodEquivOfIsCompl L compl).surjective u
  have nz : coefficient J q ((b:W)+t) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (show labelSum LinearMap.id q (J ((b:W)+t)) 0 ≠ 0 from hu))
      (by positivity)
  rw [image_shift J B symm q quad _ _ _ (hp t)] at nz
  have base := (mul_ne_zero_iff.mp nz).2
  let Q (s : L) := q (p s) + q 0 + J b (p s)
  refine ⟨⟨compl,b,K,fun x y => symm (p x) (p y),Q,?_,?_,?_⟩⟩
  · intro s t
    unfold Q
    rw [map_add p,quad,map_add (J b)]
    change _ = _ + B (p s) (p t)
    abel
  · rw [binary_card,eq,image_dim,Nat.cast_pow,Nat.cast_ofNat]
    exact fixed_energy J q B symm quad _ base
  intro y v
  by_cases h : y = b
  · subst y
    rw [ite_eq_left rfl]
    exact image_shift J B symm q quad _ _ _ (hp v)
  rw [ite_eq_right h]
  by_contra ne
  have nn : labelSum LinearMap.id q (J ((y:W)+v)) 0 ≠ 0 := by simpa [coefficient] using ne
  have nb : labelSum LinearMap.id q (J b) 0 ≠ 0 := by simpa [coefficient] using base
  have mem := (allowed_frequencies B LinearMap.id q quad symm (J b) 0 nb (J ((y:W)+v))).mp
    ⟨0,nn⟩
  rw [← mixed_range] at mem
  obtain ⟨w,hw⟩ := mem
  have inL : (y:W)+v+b ∈ L := by
    apply (show polarImage J B ≤ L from eq.ge)
    refine ⟨w,?_⟩
    change J.symm (B w) = _
    apply J.symm_apply_eq.mpr
    rw [map_add,← hw]
    ext x
    exact symm w x
  rw [add_right_comm] at inL
  have zero := Submodule.disjoint_def.mp compl.disjoint _
    (Y.add_mem y.property b.property) ((L.add_mem_iff_left v.property).mp inL)
  exact h (Subtype.ext (add_right_cancel (zero.trans (ZModModule.add_self _).symm)))

end CubicBentDuals
