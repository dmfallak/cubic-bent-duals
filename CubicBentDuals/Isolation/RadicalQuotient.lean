import CubicBentDuals.Isolation.RadicalFamily

/-!
# Compressed radical pairings and a fixed inverse lift
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace RankZero

open Propagation Isotropy
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {R S H D Z X : Submodule 𝔽 W}
  {a b : Module.End 𝔽 W} {f g : W → 𝔽}
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}
variable {Y : Submodule 𝔽 W} {p : W →ₗ[𝔽] Y}

/-- Work with a complement Y representing R/(R ∩ Sᗮ). -/
def form (J : W ≃ₗ[𝔽] Dual 𝔽 W) (Y : Submodule 𝔽 W) (a : Module.End 𝔽 W) :
    LinearMap.BilinForm 𝔽 Y :=
  LinearMap.BilinForm.comp (J.toLinearMap ∘ₗ a) Y.subtype Y.subtype

theorem form_apply (J : W ≃ₗ[𝔽] Dual 𝔽 W) (Y : Submodule 𝔽 W) (a : Module.End 𝔽 W)
    (x y : Y) : form J Y a x y = J (a x) y := rfl

theorem form_add (J : W ≃ₗ[𝔽] Dual 𝔽 W) (Y : Submodule 𝔽 W) (a b : Module.End 𝔽 W) :
    form J Y (a+b) = form J Y a + form J Y b := by
  ext x y
  simp only [LinearMap.add_apply,form_apply,map_add,LinearMap.add_apply]

namespace Matched
variable (m : Matched J R S a b) (js : ∀ x y, J x y = J y x)
  (q : Section (R ⊓ perp J S) R Y p)
include m js q

/-- A live pairing factors through the fixed projection on both sides. -/
theorem reduce (x) (hx : x ∈ R) (y) (hy : y ∈ R) :
    form J Y a (p x) (p y) = J (a x) y := by
  have right (z) (hz : z ∈ R) (w) (hw : w ∈ R) : J (a z) (p w) = J (a z) w := by
    symm
    apply cancel
    rw [← map_add,js]
    exact (mem_perp J S _).mp (q.diff _ hw).2 _ (m.left z hz).1
  rw [form_apply,right _ (q.sub (p x).property) _ hy,m.symm _ (q.sub (p x).property) y hy,
    right _ hy _ hx,m.symm _ hy _ hx]

theorem injective : Function.Injective (form J Y a) := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  have z : (v : W) ∈ R ⊓ perp J S := by
    refine ⟨q.sub v.property,(mem_perp J S v).mpr ?_⟩
    intro s hs
    obtain ⟨r,k⟩ := m.right s hs
    have h := m.reduce js q _ (q.sub v.property) _ r
    rw [q.ret,LinearMap.mem_ker.mp hv,m.symm _ (q.sub v.property) _ r,k,js s v] at h
    exact h.symm
  exact (q.ret v).symm.trans (q.kill _ z)

variable [Fintype W]

/-- A single successful label gives a fixed lift of all functionals
on the quotient to the opposite radical. -/
theorem lift_dual :
    ∃ l : Dual 𝔽 Y →ₗ[𝔽] W, (∀ t, l t ∈ S) ∧ ∀ t (v : Y), J (l t) v = t v := by
  let e := LinearEquiv.ofInjectiveOfFinrankEq (form J Y a) (m.injective js q)
    Subspace.dual_finrank_eq.symm
  refine ⟨a ∘ₗ Y.subtype ∘ₗ e.symm.toLinearMap,
    fun t => (m.left _ (q.sub (e.symm t).property)).1,?_⟩
  intro t v
  exact LinearMap.congr_fun (e.apply_symm_apply t) v

omit [Fintype W] in
theorem inverse {l : Dual 𝔽 Y →ₗ[𝔽] W} (sub : ∀ t, l t ∈ S)
    (eval : ∀ t (v : Y), J (l t) v = t v) (t : Dual 𝔽 Y) :
    form J Y a (p (b (l t))) = t := by
  obtain ⟨r,k⟩ := m.right _ (sub t)
  ext v
  have eq := m.reduce js q _ r _ (q.sub v.property)
  rwa [q.ret,k,eval] at eq

end Matched
variable {I : Type*} [AddCommGroup I] [Module 𝔽 I] [Fintype I]
  {F : I → I} {live : I → Prop}

variable [Fintype W] {A B : I → Module.End 𝔽 W}

/-- Dense simultaneous isotropy with no constraints on the dead inverse labels. -/
theorem quotient_isotropic (js : ∀ x y, J x y = J y x)
    (q : Section (R ⊓ perp J S) R Y p)
    (tr : Triangular F) (af : Aff A) (bf : Aff B)
    (alt : ∀ i, ∀ x ∈ R, J (A i x) x = 0) (den : Dense 16 live)
    (matchings : ∀ i, live i → Matched J R S (A i) (B (F i))) :
    ∃ L : Submodule 𝔽 Y, 2 * finrank 𝔽 L = finrank 𝔽 Y ∧
      ∀ i, ∀ v ∈ L, ∀ w ∈ L, form J Y (A i) v w = 0 := by
  obtain ⟨i,hi⟩ := den.exists_mem
  obtain ⟨l,sub,ev⟩ := (matchings i hi).lift_dual js q
  let C (j : I) := p ∘ₗ B j ∘ₗ l
  have ac : Aff C := bf.post (fun b => p ∘ₗ b ∘ₗ l) (by intro c d; ext t; simp)
  apply lemma207 tr (af.post (form J Y) (form_add J Y)) ac
    (fun j x => alt j _ (q.sub x.property))
  refine (@dense_iff I _ _ ?_).mp ?_
  apply den.mono
  intro j hj v
  have m := matchings j hj
  apply m.injective js q
  exact m.inverse js q sub ev _

end RankZero
end CubicBentDuals
