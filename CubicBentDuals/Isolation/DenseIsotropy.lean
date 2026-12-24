import CubicBentDuals.Isolation.InvariantLagrangian

/-!
# Dense simultaneous isotropy
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

open Propagation
variable [Fintype V] {I : Type*} [AddCommGroup I] [Module 𝔽 I] [Fintype I]
  {π : I → I} {A : I → LinearMap.BilinForm 𝔽 V} {B : I → Dual 𝔽 V →ₗ[𝔽] V}

omit [AddCommGroup I] [Module 𝔽 I] in
theorem dense_iff (P : I → Prop) [DecidablePred P] : Dense 16 P ↔
    15 * Fintype.card I < 16 * (univ.filter P).card := by
  have e : misses P + (univ.filter P).card = Fintype.card I := by
    unfold misses
    have count : (univ.filter P).card = ∑ i, if P i then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [count,← sum_add_distrib]
    calc
      _ = ∑ _ : I, 1 := by
        apply sum_congr rfl
        intro i _
        by_cases h : P i <;> simp [h]
      _ = _ := by simp
  unfold Dense
  omega

/-- The product test need only hold on a strict 15/16
majority, in one order. The conclusion holds at *every* label.
No assumptions are imposed on the degree of the twists or offsets. -/
theorem lemma207 (tr : Triangular π) (af : Aff A) (bf : Aff B)
    (alt : ∀ i v, A i v v = 0)
    (success : 15 * Fintype.card I <
      16 * (univ.filter (fun i => ∀ v, B (π i) (A i v) = v)).card) :
    ∃ H : Submodule 𝔽 V, 2 * finrank 𝔽 H = finrank 𝔽 V ∧
      ∀ i, ∀ v ∈ H, ∀ w ∈ H, A i v w = 0 := by
  have den := (dense_iff (fun i => ∀ v, B (π i) (A i v) = v)).mpr success
  obtain ⟨j,ok⟩ := den.exists_mem
  have inj : Function.Injective (A j) :=
    (show Function.LeftInverse (B (π j)) (A j) from ok).injective
  let J := LinearEquiv.ofInjectiveOfFinrankEq (A j) inj Subspace.dual_finrank_eq.symm
  let D := fun i => J.symm.toLinearMap ∘ₗ A i
  let G := fun i => B i ∘ₗ J.toLinearMap
  have eq (i : I) (v : V) : J (D i v) = A i v := J.apply_symm_apply _
  have dj : D j = 1 := LinearMap.ext (fun v => J.symm_apply_apply v)
  have da : Aff D := af.post (fun f => J.symm.toLinearMap ∘ₗ f)
    (by intro f g; ext v; simp)
  have ga : Aff G := bf.post (fun f => f ∘ₗ J.toLinearMap) (by intros; rfl)
  have inv : Dense 16 (fun i => D i * G (π i) = 1) := by
    apply den.mono
    intro i k
    apply flip_mul
    apply LinearMap.ext
    intro v
    change B (π i) (J (D i v)) = v
    rw [eq,k]
  obtain ⟨H,cl,per⟩ := invariant_lagrangian (J := J) tr da ga inv (alt j)
    (fun i v => by rw [eq,alt]) j dj
  refine ⟨H,?_,?_⟩
  · have dim := dim_perp J H
    rwa [← per,← two_mul] at dim
  intro i v hv w hw
  rw [← eq]
  exact (mem_perp J H _).mp (per.le (cl i hv)) w hw

end Isotropy
end CubicBentDuals
