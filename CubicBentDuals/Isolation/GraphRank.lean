import CubicBentDuals.Isolation.GraphCubic

/-!
# Every derivative of a least counterexample graph has rank at least four
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

universe u
variable {V : Type u} [AddCommGroup V] [Module 𝔽 V] (K : V ≃ₗ[𝔽] Dual 𝔽 V)

namespace Graph

open Propagation
variable [Fintype V] {n : ℕ} {e : Equiv.Perm V}

theorem derivative_rank (ih : Below.{u} n) (dim : finrank 𝔽 V = n)
    (P : Quad (⇑e)) (low : P.Lower 4) (back : Floor (⇑e.symm) 4) {h : V} (nh : h ≠ 0) :
    2 ≤ finrank 𝔽 (LinearMap.range (P.pol h)) := by
  obtain ⟨Q,r⟩ := back
  let b := e h + e 0
  have nb : b ≠ 0 := fun z =>
    nh (e.injective (add_right_cancel (z.trans (ZModModule.add_self _).symm)))
  obtain ⟨y,ny⟩ : ∃ y, Q.pol b y ≠ 0 := by
    by_contra! all
    apply ih.no_step dim e.symm ⟨Q,r⟩ ⟨P,low⟩ nb (b := e.symm b + e.symm 0)
    intro x
    have f := Q.diff x b
    rw [all,add_zero] at f
    apply add_right_cancel (b := e.symm x)
    rw [f,add_comm _ (e.symm b + _),add_assoc,ZModModule.add_self,add_zero]
  obtain ⟨c,nc⟩ := Module.Projective.exists_dual_ne_zero 𝔽 ny
  have nz : c.comp (Q.pol b) ≠ 0 := fun m => nc (LinearMap.congr_fun m y)
  let H := LinearMap.ker (P.pol h)
  have k (x : V) (hx : x ∈ H) : Q.pol b (e x) = h + (e.symm b + e.symm 0) := by
    have f : e (x+h) = e x + b := by
      apply add_right_cancel (b := e x)
      rw [P.diff,LinearMap.mem_ker.mp hx,add_zero,add_comm (e x),add_assoc,
        ZModModule.add_self,add_zero]
    have g := Q.diff (e x) b
    rw [← f,e.symm_apply_apply,e.symm_apply_apply,add_comm x,add_assoc,ZModModule.add_self,
      add_zero] at g
    rw [g,add_comm _ (Q.pol b _),add_assoc,ZModModule.add_self,add_zero]
  have iso : ∀ x ∈ H, ∀ y ∈ H, P.component (c.comp (Q.pol b)) x y = 0 := by
    intro x hx y hy
    rw [Quad.apply_component,LinearMap.comp_apply,← P.square 0,face,zero_add,zero_add,
      map_add (Q.pol b),map_add (Q.pol b),map_add (Q.pol b),k _ (H.add_mem hx hy),k _ hx,k _ hy,k _ H.zero_mem,
      ZModModule.add_self,zero_add,ZModModule.add_self,map_zero]
  have := isotropic_cost _ H iso
  have := low _ nz
  have l := (P.pol h).finrank_range_add_finrank_ker
  unfold H at *
  omega

theorem mixed_rank (P : Quad (⇑e)) (h : V) :
    2 * finrank 𝔽 (LinearMap.range (P.pol h)) ≤
      finrank 𝔽 (LinearMap.range (tensor K P (h,0))) := by
  let A := LinearMap.ker (P.pol h)
  let B := perp K (LinearMap.range (P.pol h))
  have sub : LinearMap.ker (tensor K P (h,0)) ≤ A.prod B := by
    rintro ⟨x,u⟩ hx
    have eq (y v : V) : K u (P.pol h y) + K v (P.pol h x) = 0 := by
      have q : entry K P (h,0) (x,u) (y,v) = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (y,v)
      simpa [entry] using q
    refine ⟨separates K (fun t => by simpa using eq 0 t),?_⟩
    apply (mem_perp K _ u).mpr
    rintro _ ⟨y,rfl⟩
    simpa using eq y 0
  have l := finrank_mono sub
  rw [(A.prodEquiv B).finrank_eq,finrank_prod] at l
  have k := (tensor K P (h,0)).finrank_range_add_finrank_ker
  have h1 := (P.pol h).finrank_range_add_finrank_ker
  have h2 := dim_perp K (LinearMap.range (P.pol h))
  rw [finrank_prod] at k
  unfold A B at l
  omega

theorem lower (ih : Below.{u} n) (dim : finrank 𝔽 V = n)
    (P : Quad (⇑e)) (low : P.Lower 4) (back : Floor (⇑e.symm) 4) :
    ∀ a ≠ 0, 4 ≤ finrank 𝔽 (LinearMap.range (tensor K P a)) := by
  rintro ⟨h,c⟩ na
  by_cases z : c = 0
  · subst c
    have b := derivative_rank ih dim P low back (h := h) (fun q => na (by simp [q]))
    exact le_trans (by omega) (mixed_rank K P h)
  let i := LinearMap.inl 𝔽 V V
  have eq : (tensor K P (h,c)).comp i i = P.component (K c) := by
    ext x y
    change entry K P (h,c) (x,0) (y,0) = _
    simp [entry]
  have l := pull_rank (tensor K P (h,c)) i
  rw [eq] at l
  exact (low _ (by simpa using z)).trans l

end Graph

end Cutoff
end CubicBentDuals
