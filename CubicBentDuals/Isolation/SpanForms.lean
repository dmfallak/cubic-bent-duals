import CubicBentDuals.Isolation.ImageQuotient

/-!
# Symmetric forms vanishing on every image vanish on their span
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

omit [Fintype W] in
theorem inside_dim {H G : Submodule 𝔽 W} (sub : G ≤ H) :
    finrank 𝔽 (G.comap H.subtype) = finrank 𝔽 G := by
  rw [← finrank_map_subtype_eq,map_comap_subtype,inf_eq_right.mpr sub]

namespace ExactRows
variable {J} {d s : ℕ} {a : W} (h : ExactRows J f g T U d)
include h

theorem forms (ha : a ∈ minima T d) (lo : floorRank U (polarImage J (T a)) s)
    (cap : finrank 𝔽 (hull J f U a) ≤ d+s)
    (B : LinearMap.BilinForm 𝔽 (hull J f U a)) (sym : ∀ x y, B x y = B y x)
    (iso : ∀ v, coefficient J (diff f a) v ≠ 0 → ∀ x y : hull J f U a,
      (x:W) ∈ polarImage J (U v) → (y:W) ∈ polarImage J (U v) → B x y = 0) : B = 0 := by
  let H := hull J f U a
  let F := (LinearMap.ker B).map H.subtype
  have sub : F ≤ H := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have zero (x : H) (hx : (x:W) ∈ F) : B x = 0 := by
    obtain ⟨y,hy,e⟩ := hx
    have : y = x := Subtype.ext e
    exact this ▸ LinearMap.mem_ker.mp hy
  have big (v : W) (nv : coefficient J (diff f a) v ≠ 0) (x y : H)
      (hx : (x:W) ∈ F ⊔ polarImage J (U v)) (hy : (y:W) ∈ F ⊔ polarImage J (U v)) :
      B x y = 0 := by
    have decomp (t : H) (ht : (t:W) ∈ F ⊔ polarImage J (U v)) :
        ∃ b c : H, B b = 0 ∧ (c:W) ∈ polarImage J (U v) ∧ b+c = t := by
      obtain ⟨b,hb,c,hc,e⟩ := mem_sup.mp ht
      exact ⟨⟨b,sub hb⟩,⟨c,into_hull nv hc⟩,zero _ hb,hc,Subtype.ext e⟩
    obtain ⟨b,c,zb,hc,rfl⟩ := decomp x hx
    obtain ⟨p,q,zp,hq,rfl⟩ := decomp y hy
    rw [map_add B,zb,zero_add,map_add,sym c p,zp,iso v nv c q hc hq]
    rfl
  have small (v : W) (nv : coefficient J (diff f a) v ≠ 0) :
      finrank 𝔽 ↥(F ⊔ polarImage J (U v)) ≤ finrank 𝔽 F + s := by
    let G := F ⊔ polarImage J (U v)
    have gh : G ≤ H := sup_le sub (into_hull nv)
    have c := isotropic_cost B (G.comap H.subtype) (fun x hx y hy => big v nv x y hx hy)
    rw [inside_dim gh] at c
    have lower : d ≤ finrank 𝔽 G := by
      rw [← ((mem_minima _ _ _).mp (h.matched ha nv).1).2,← image_dim J]
      exact finrank_mono le_sup_right
    have dim : finrank 𝔽 (LinearMap.range B) + finrank 𝔽 F = finrank 𝔽 H := by
      rw [show finrank 𝔽 F = finrank 𝔽 (LinearMap.ker B) from finrank_map_subtype_eq _ _]
      exact B.finrank_range_add_finrank_ker
    change finrank 𝔽 G ≤ _
    change finrank 𝔽 H ≤ _ at cap
    change _ ≤ 2*finrank 𝔽 H at c
    omega
  obtain ⟨v,nv,full⟩ := h.quotient_full ha lo F sub small
  ext x y
  exact big v nv x y (by rw [full]; exact x.property) (by rw [full]; exact y.property)

end ExactRows

end Propagation
end CubicBentDuals
