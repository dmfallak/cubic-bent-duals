import CubicBentDuals.Isolation.Multiplicity

/-!
# Functionals on the span of opposite images
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

open Width

def hull (J : W ≃ₗ[𝔽] Dual 𝔽 W) (f : W → 𝔽)
    (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (a : W) : Submodule 𝔽 W :=
  Submodule.span 𝔽 {z | covered J f U a z}

theorem into_hull {J : W ≃ₗ[𝔽] Dual 𝔽 W} {a v : W}
    (nv : coefficient J (diff f a) v ≠ 0) : polarImage J (U v) ≤ hull J f U a := by
  intro z hz
  exact Submodule.subset_span (show covered J f U a z from ⟨v,nv,hz⟩)

def perp (F : Submodule 𝔽 W) := F.dualAnnihilator.comap J.toLinearMap

omit [Fintype W] in
theorem mem_perp (F : Submodule 𝔽 W) (x : W) :
    x ∈ perp J F ↔ ∀ y ∈ F, J x y = 0 :=
  mem_dualAnnihilator _

theorem dim_perp (F : Submodule 𝔽 W) :
    finrank 𝔽 F + finrank 𝔽 (perp J F) = finrank 𝔽 W := by
  rw [← J.finrank_map_eq (perp J F),perp,map_comap_eq_of_surjective J.surjective]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [Fintype W] in
theorem perp_anti {F H : Submodule 𝔽 W} (h : F ≤ H) : perp J H ≤ perp J F := by
  intro x hx
  exact (mem_perp J F x).mpr fun y hy => (mem_perp J H x).mp hx y (h hy)

omit [Fintype W] in
theorem perp_sup (F H : Submodule 𝔽 W) :
    perp J (F ⊔ H) = perp J F ⊓ perp J H := by
  rw [perp,dualAnnihilator_sup_eq,comap_inf]
  rfl

omit [Fintype W] in
theorem perp_image (cg : Cubic g U) (js : ∀ x y, J x y = J y x) (v : W) :
    perp J (polarImage J (U v)) = LinearMap.ker (U v) := by
  ext x
  rw [mem_perp,LinearMap.mem_ker]
  constructor
  · intro h
    ext y
    have e := h _ (show J.symm (U v y) ∈ polarImage J (U v) from ⟨y,rfl⟩)
    rw [js,J.apply_symm_apply,cg.symm] at e
    exact e
  intro h y hy
  obtain ⟨z,hz⟩ := hy
  change J.symm (U v z) = y at hz
  rw [js,← hz,J.apply_symm_apply,cg.symm,h]
  rfl

theorem detected (cg : Cubic g U) (js : ∀ x y, J x y = J y x) (a x : W) :
    x ∉ perp J (hull J f U a) ↔ visible J f U a x := by
  constructor
  · intro n
    by_contra! missed
    apply n
    rw [mem_perp]
    have sub : hull J f U a ≤ LinearMap.ker (J x) := by
      apply Submodule.span_le.mpr
      rintro z ⟨v,hv,hz⟩
      have k : x ∈ perp J (polarImage J (U v)) := by
        rw [perp_image J cg js]
        exact LinearMap.mem_ker.mpr (of_not_not fun e => missed ⟨v,hv,e⟩)
      exact (mem_perp _ _ _).mp k _ hz
    exact fun _ hy => sub hy
  rintro ⟨v,hv,n⟩ k
  have e := perp_anti J (into_hull (U := U) hv) k
  rw [perp_image J cg js] at e
  exact n e

noncomputable def probes (F H : Submodule 𝔽 W) :=
  pts (perp J F) \ pts (perp J H)

theorem probes_size {F H : Submodule 𝔽 W} (sub : F ≤ H) :
    (probes J F H).card + 2^finrank 𝔽 (perp J H) = 2^finrank 𝔽 (perp J F) := by
  have le : pts (perp J H) ⊆ pts (perp J F) := by
    intro x hx
    exact (mem_pts _ _).mpr (perp_anti J sub ((mem_pts _ _).mp hx))
  rw [probes,← size_pts,← size_pts]
  exact card_sdiff_add_card_eq_card le

theorem probe_strict {F G H : Submodule 𝔽 W} {s : ℕ} (fg : F ≤ G) (gh : G < H)
    (small : finrank 𝔽 G ≤ finrank 𝔽 F + s) :
    (probes J F H).card < 2^(s+1) * (probes J G H).card := by
  have e := probes_size J (fg.trans gh.le)
  have r := probes_size J gh.le
  have l := dim_perp J F
  have m := dim_perp J G
  have b := dim_perp J H
  have p := finrank_lt_finrank_of_lt gh
  have c := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show finrank 𝔽 (perp J H)+1 ≤ finrank 𝔽 (perp J G) by omega)
  rw [pow_succ] at c
  have k := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show finrank 𝔽 (perp J F) ≤ s + finrank 𝔽 (perp J G) by omega)
  rw [pow_add] at k
  rw [pow_succ,mul_assoc]
  have pos : 0 < 2^finrank 𝔽 (perp J H) := by positivity
  have lt : (probes J F H).card < 2^finrank 𝔽 (perp J F) := by omega
  exact lt.trans_le (k.trans (Nat.mul_le_mul_left _ (by omega)))

end Propagation
end CubicBentDuals
