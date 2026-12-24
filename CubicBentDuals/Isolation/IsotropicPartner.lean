import CubicBentDuals.Isolation.Shear

/-!
# An isotropic subspace maximal inside a prescribed radical and its partner
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

namespace Isotropic

variable (K : W ≃ₗ[𝔽] Dual 𝔽 W)
    (symm : ∀ x y, K x y = K y x) (alt : ∀ x, K x x = 0)
include symm alt

theorem maximal [Fintype W] (R : Submodule 𝔽 W) :
    ∃ X : Submodule 𝔽 W, X ≤ R ∧ (∀ x y : X, K x y = 0) ∧
      ∀ v ∈ R, (∀ x : X, K v x = 0) → v ∈ X := by
  let _ : Finite (Submodule 𝔽 W) :=
    Finite.of_injective (fun S : Submodule 𝔽 W => (S : Set W)) SetLike.coe_injective
  let _ : Fintype (Submodule 𝔽 W) := Fintype.ofFinite _
  let S := univ.filter (fun T : Submodule 𝔽 W => T ≤ R ∧ ∀ x y : T, K x y = 0)
  have ne : S.Nonempty := by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _,bot_le,fun x y => ?_⟩⟩
    rw [show (x:W) = 0 from x.property,map_zero]; rfl
  obtain ⟨X,hX,best⟩ := exists_max_image S (fun T => finrank 𝔽 T) ne
  obtain ⟨sub,iso⟩ := (mem_filter.mp hX).2
  refine ⟨X,sub,iso,?_⟩
  intro v hv orth
  let B := X ⊔ (𝔽 ∙ v)
  have good : B ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,sup_le sub (by rw [span_singleton_le_iff_mem]; exact hv),?_⟩
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sup.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hy
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
    obtain ⟨q,rfl⟩ := mem_span_singleton.mp hb
    change K (s+r • v) (a+q • v) = 0
    have vs : K s v = 0 := (symm s v).trans (orth ⟨s,hs⟩)
    have va : K v a = 0 := orth ⟨a,ha⟩
    have sa : K s a = 0 := iso ⟨s,hs⟩ ⟨a,ha⟩
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,sa,va,vs,alt,
      smul_zero,add_zero]
  have eq : X = B := eq_of_le_of_finrank_le le_sup_left (best B good)
  rw [eq]
  exact (show 𝔽 ∙ v ≤ B from le_sup_right) (mem_span_singleton_self v)

omit symm alt in
private theorem triangular [FiniteDimensional 𝔽 V] (B : LinearMap.BilinForm 𝔽 V)
    (s : ∀ x y, B x y = B y x) (a : ∀ x, B x x = 0) :
    ∃ T : LinearMap.BilinForm 𝔽 V, ∀ x y, T x y + T y x = B x y := by
  let b := Module.finBasis 𝔽 V
  let T : LinearMap.BilinForm 𝔽 V := b.constr 𝔽 (fun i =>
    b.constr 𝔽 (fun j => if i < j then B (b i) (b j) else 0))
  have e : T + T.flip = B := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change T (b i) (b j) + T (b j) (b i) = B (b i) (b j)
    simp only [T,Module.Basis.constr_basis]
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.not_gt]
    · simp [a]
    simp [h,h.not_gt,s (b j) (b i)]
  exact ⟨T,fun x y => LinearMap.congr_fun (LinearMap.congr_fun e x) y⟩

theorem partner [FiniteDimensional 𝔽 W] (X : Submodule 𝔽 W)
    (iso : ∀ x y : X, K x y = 0) :
    ∃ z : Dual 𝔽 X →ₗ[𝔽] W, (∀ s x, K (z s) (X.subtype x) = s x) ∧
      ∀ s t, K (z s) (z t) = 0 := by
  let p := X.subtype.dualMap.comp K.toLinearMap
  have onto : Function.Surjective p :=
    (LinearMap.dualMap_surjective_of_injective X.subtype_injective).comp K.surjective
  obtain ⟨r,hr⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (s : Dual 𝔽 X) (x : X) : K (r s) x = s x :=
    LinearMap.congr_fun (LinearMap.congr_fun hr s) x
  obtain ⟨T,eq⟩ := triangular (LinearMap.BilinForm.comp K.toLinearMap r r)
    (fun s t => symm (r s) (r t)) (fun s => alt (r s))
  let t := (evalEquiv 𝔽 X).symm.toLinearMap.comp T
  have ev (s u : Dual 𝔽 X) : u (t s) = T s u :=
    LinearMap.congr_fun ((evalEquiv 𝔽 X).apply_symm_apply (T s)) u
  refine ⟨r + X.subtype.comp t,?_,?_⟩
  · intro s x
    change K (r s + (t s : W)) x = _
    rw [map_add,LinearMap.add_apply,right,iso,add_zero]
  intro s u
  change K (r s + (t s : W)) (r u + (t u : W)) = 0
  have E : T s u + T u s = K (r s) (r u) := eq s u
  rw [map_add K,LinearMap.add_apply,map_add,map_add,iso,add_zero,symm (t s) (r u),
    right,right,ev,ev,← E]
  linear_combination ZModModule.add_self (T s u) + ZModModule.add_self (T u s)

end Isotropic

end CubicBentDuals
