import CubicBentDuals.Isolation.InvariantInterval

/-!
# From vanishing on simple factors to an invariant Lagrangian
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
open Propagation
variable [Fintype V] {I : Type*} [AddCommGroup I] [Module 𝔽 I] [Fintype I]
  {π : I → I} {A B : I → Module.End 𝔽 V} {J : V ≃ₗ[𝔽] Dual 𝔽 V}

/-- Every minimal invariant extension of an isotropic space inside its
perpendicular is still isotropic. The restricted pairing need not be perfect. -/
theorem extend_isotropic (tr : Triangular π) (af : Aff A) (bf : Aff B)
    (den : Dense 16 (fun i => A i * B (π i) = 1))
    (alt : ∀ v, J v v = 0) (ax : ∀ i v, J (A i v) v = 0) (i : I) (ai : A i = 1)
    {H W : Submodule 𝔽 V} (ch : ClosedFor A H) (cw : ClosedFor A W)
    (le : H ≤ W) (ort : W ≤ perp J H)
    (gap : ∀ L, H < L → L ≤ W → ClosedFor A L → W ≤ L) : W ≤ perp J W := by
  obtain ⟨Y,p,s⟩ := section_exists le
  let K := LinearMap.BilinForm.comp J.toLinearMap Y.subtype Y.subtype
  have sym : ∀ v w, J v w = J w v := symmetric (J := J.toLinearMap) alt
  have eq (v) (hv : v ∈ W) (w) (hw : w ∈ W) : J v w = J (p v) w := by
    rw [sym,sym (p v)]
    apply cancel
    rw [← map_add]
    exact (mem_perp J H w).mp (ort hw) _ (s.diff v hv)
  have k : K = 0 := by
    apply tr.rigid (fun i => compress p (A i)) (fun i => compress p (B i)) K
      (af.post _ (compress_add p)) (bf.post _ (compress_add p)) _
      (s.simple ch cw le gap) (fun y => alt y) _ i (by rw [ai,s.unit])
    · apply den.mono
      intro r ok
      exact s.product (ch r) ((cw r).inverse (flip_mul ok)) ok
    intro r y
    change J (p (A r y)) y = 0
    rw [← eq _ (cw r (s.sub y.property)) _ (s.sub y.property),ax]
  intro v hv
  rw [mem_perp]
  intro w hw
  rw [eq v hv w hw,sym,eq w hw _ (s.sub (p v).property)]
  exact LinearMap.congr_fun (LinearMap.congr_fun k (p w)) (p v)

/-- Choose a maximal invariant isotropic space H. If H is strictly smaller
than its perpendicular, a minimal step above H contradicts maximality. -/
theorem invariant_lagrangian (tr : Triangular π) (af : Aff A) (bf : Aff B)
    (den : Dense 16 (fun i => A i * B (π i) = 1))
    (alt : ∀ v, J v v = 0) (ax : ∀ i v, J (A i v) v = 0) (i : I) (ai : A i = 1) :
    ∃ H : Submodule 𝔽 V, ClosedFor A H ∧ H = perp J H := by
  let := finite_spaces (V := V)
  let P := {H : Submodule 𝔽 V | ClosedFor A H ∧ H ≤ perp J H}
  have b : (⊥ : Submodule 𝔽 V) ∈ P := by
    refine ⟨?_,bot_le⟩
    intro r v hv
    rw [show v = 0 from hv,map_zero]
    exact zero_mem _
  obtain ⟨H,⟨ch,iso⟩,maxH⟩ := (Set.toFinite P).exists_maximal ⟨_,b⟩
  refine ⟨H,ch,?_⟩
  by_contra ne
  have st : ClosedFor A (perp J H) := by
    intro r v hv
    rw [mem_perp] at hv ⊢
    intro w hw
    exact (adj_of_alt (J := J.toLinearMap) (f := A r) alt (ax r) v w).trans (hv _ (ch r hw))
  let Q := {W : Submodule 𝔽 V | H < W ∧ W ≤ perp J H ∧ ClosedFor A W}
  obtain ⟨W,⟨lt,ort,cw⟩,minW⟩ := (Set.toFinite Q).exists_minimal
    ⟨_,lt_of_le_of_ne iso ne,le_rfl,st⟩
  have iw := extend_isotropic tr af bf den alt ax i ai ch cw lt.le ort
    (fun L h l c => minW ⟨h,l.trans ort,c⟩ l)
  exact lt.not_ge (maxH ⟨cw,iw⟩ lt.le)

end Isotropy
end CubicBentDuals
