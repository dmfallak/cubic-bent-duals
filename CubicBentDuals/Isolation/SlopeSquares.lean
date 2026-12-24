import CubicBentDuals.Isolation.CubicRows

/-!
# The radical slopes on a minimal polar image

On the radical R the slopes A + N(y) have inverse A + N(y+b).
Take a direction x of least positive variation. Either all its variations
are in the common kernel or the square map y ↦ N(y)² x has the same
rank. In either case the pairing gives a strict half-width bound.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V Y : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup Y] [Module 𝔽 Y]

structure SlopePencil (J : V ≃ₗ[𝔽] Dual 𝔽 V) (R : Submodule 𝔽 V) (b : Y) where
  A : V →ₗ[𝔽] V
  N : Y →ₗ[𝔽] V →ₗ[𝔽] V
  stable : ∀ y x, x ∈ R → A x + N y x ∈ R
  inv : ∀ y x, x ∈ R → (A + N (y+b)) ((A + N y) x) = x
  alt : ∀ y x, x ∈ R → J (A x + N y x) x = 0
  altN : ∀ y x, J (N y x) x = 0
  adj : ∀ y x z, J (N y x) z = J x (N y z)
  symm : ∀ x y, J x y = J y x

namespace SlopePencil

variable {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {b : Y} (P : SlopePencil J R b)

theorem stableN (s : Y) {x : V} (hx : x ∈ R) : P.N s x ∈ R := by
  have h : P.A x ∈ R := by simpa using P.stable 0 x hx
  exact (R.add_mem_iff_right h).mp (P.stable s x hx)

theorem relation (s : Y) {x : V} (hx : x ∈ R) :
    P.N s (P.A x) = P.A (P.N s x) + P.N s (P.N s x) + P.N b (P.N s x) := by
  have h := P.inv s x hx
  have e := P.inv 0 x hx
  simp only [map_zero,zero_add,add_zero,LinearMap.add_apply] at e
  simp only [map_add,LinearMap.add_apply] at h
  have eq := h.trans e.symm
  have rearrange : P.N s (P.A x) +
      (P.A (P.N s x) + P.N s (P.N s x) + P.N b (P.N s x)) = 0 := by
    apply add_left_cancel (a := P.A (P.A x) + P.N b (P.A x))
    conv_rhs => rw [add_zero, ← eq]
    abel
  exact add_right_cancel (rearrange.trans (ZModModule.add_self _).symm)

theorem commute (s t : Y) {x : V} (hx : x ∈ R) :
    P.N s (P.N t x) = P.N t (P.N s x) := by
  have h := P.relation (s+t) hx
  simp only [map_add,LinearMap.add_apply,P.relation s hx,P.relation t hx] at h
  have e : P.N s (P.N t x) + P.N t (P.N s x) = 0 := by
    apply add_left_cancel (a := P.N s (P.A x) + P.N t (P.A x))
    rw [add_zero,P.relation s hx,P.relation t hx]
    conv_rhs => rw [h]
    abel
  exact add_right_cancel (e.trans (ZModModule.add_self _).symm)

def squares (x : V) (hx : x ∈ R) : Y →ₗ[𝔽] V where
  toFun s := P.N s (P.N s x)
  map_add' s t := by
    simp only [map_add, LinearMap.add_apply]
    rw [P.commute s t hx, add_assoc, ← add_assoc (P.N t (P.N s x)),
      ZModModule.add_self, zero_add]
  map_smul' c s := by
    rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) c with rfl | rfl <;> simp

theorem perpendicular {x : V} (hx : x ∈ R) (s t : Y) :
    J (P.squares x hx s) (P.N t x) = 0 := by
  change J (P.N s (P.N s x)) (P.N t x) = 0
  rw [P.adj,P.commute s t hx,P.symm,P.altN]

theorem perpendicular_base {x : V} (hx : x ∈ R) (s : Y) :
    J (P.squares x hx s) (P.A x) = 0 := by
  change J (P.N s (P.N s x)) (P.A x) = 0
  rw [P.adj,P.relation s hx,P.symm,map_add,LinearMap.add_apply,P.altN,add_zero]
  exact P.alt s (P.N s x) (P.stableN s hx)


variable [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 Y]

private theorem half_of_extra (J : V ≃ₗ[𝔽] Dual 𝔽 V) (M L : Y →ₗ[𝔽] V)
    (dim : finrank 𝔽 (LinearMap.range L) = finrank 𝔽 (LinearMap.range M))
    (v : V) (extra : v ∉ LinearMap.range M)
    (perp : ∀ s t, J (L s) (M t) = 0) (base : ∀ s, J (L s) v = 0) :
    2 * finrank 𝔽 (LinearMap.range M) < finrank 𝔽 V := by
  let H := LinearMap.range M ⊔ (𝔽 ∙ v)
  have lt : LinearMap.range M < H := by
    refine ⟨le_sup_left,fun h => extra (h ?_)⟩
    exact (show (𝔽 ∙ v) ≤ H from le_sup_right) (mem_span_singleton_self v)
  have sub : (LinearMap.range L).map J.toLinearMap ≤ H.dualAnnihilator := by
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    rw [mem_dualAnnihilator]
    intro w hw
    obtain ⟨_,⟨t,rfl⟩,y,hy,rfl⟩ := mem_sup.mp hw
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
    change J (L s) (M t + a • v) = 0
    rw [map_add,map_smul,perp,base,smul_zero,add_zero]
  have le := finrank_mono sub
  rw [J.finrank_map_eq,dim] at le
  rw [two_mul, ← Subspace.finrank_add_finrank_dualAnnihilator_eq H]
  exact Nat.add_lt_add_of_lt_of_le (finrank_lt_finrank_of_lt lt) le

/-- Least positive variation is strictly below half the width. -/
theorem small {x : V} (hx : x ∈ R) (move : P.N.flip x ≠ 0)
    (least : ∀ z ∈ R, P.N.flip z ≠ 0 →
      finrank 𝔽 (LinearMap.range (P.N.flip x)) ≤ finrank 𝔽 (LinearMap.range (P.N.flip z))) :
    2 * finrank 𝔽 (LinearMap.range (P.N.flip x)) < finrank 𝔽 V := by
  by_cases stop : ∀ t, P.N.flip (P.N t x) = 0
  · apply half_of_extra J _ (P.N.flip x) rfl x
    · rintro ⟨t,rfl'⟩
      change P.N t x = x at rfl'
      exact move (rfl' ▸ stop t)
    · intro s t
      change J (P.N s x) (P.N t x) = 0
      rw [P.adj, show P.N s (P.N t x) = 0 from LinearMap.congr_fun (stop t) s, map_zero]
    · exact fun s => P.altN s x
  push Not at stop
  obtain ⟨t,ht⟩ := stop
  have same (s : Y) (hs : P.N.flip (P.N s x) ≠ 0) :
      LinearMap.ker (P.N.flip x) = LinearMap.ker (P.N.flip (P.N s x)) := by
    apply eq_of_le_of_finrank_le
    · intro y hy
      change P.N y x = 0 at hy
      change P.N y (P.N s x) = 0
      rw [P.commute y s hx,hy,map_zero]
    have h := least _ (P.stableN s hx) hs
    have a := (P.N.flip x).finrank_range_add_finrank_ker
    have c := (P.N.flip (P.N s x)).finrank_range_add_finrank_ker
    omega
  have ke : LinearMap.ker (P.squares x hx) = LinearMap.ker (P.N.flip x) := by
    ext s
    constructor
    · intro hs
      by_cases hn : P.N.flip (P.N s x) = 0
      · rw [same t ht]
        change P.N s (P.N t x) = 0
        rw [P.commute s t hx]
        exact LinearMap.congr_fun hn t
      rw [same s hn]
      exact hs
    · intro hs
      change P.N s x = 0 at hs
      change P.N s (P.N s x) = 0
      rw [hs,map_zero]
  apply half_of_extra J _ (P.squares x hx) _ (P.A x) _ (P.perpendicular hx)
    (P.perpendicular_base hx)
  · have a := (P.N.flip x).finrank_range_add_finrank_ker
    have c := (P.squares x hx).finrank_range_add_finrank_ker
    rw [ke] at c
    omega
  · rintro ⟨s,he⟩
    change P.N s x = P.A x at he
    have inv := P.inv s x hx
    rw [LinearMap.add_apply P.A (P.N s), he, ZModModule.add_self, map_zero] at inv
    exact move (by rw [← inv,map_zero])

/-- If every moving direction requires at least half the width in
variation, there are no moving directions. -/
theorem rigid [Fintype V]
    (large : ∀ x ∈ R, ∀ y, P.A x + P.N y x ≠ x →
      finrank 𝔽 V ≤ 2 * finrank 𝔽 (LinearMap.range (P.N.flip x))) :
    ∀ x ∈ R, ∀ y, P.A x + P.N y x = x := by
  intro x hx y
  by_contra bad
  let S := univ.filter fun z => z ∈ R ∧ P.N.flip z ≠ 0
  have nz : P.N.flip x ≠ 0 := by
    intro eq
    have h := large x hx y bad
    rw [eq,LinearMap.range_zero,finrank_bot] at h
    have := (finrank_zero_iff.mp (show finrank 𝔽 V = 0 by omega))
    exact bad (Subsingleton.elim _ _)
  obtain ⟨u,hu,least⟩ := exists_min_image S
    (fun z => finrank 𝔽 (LinearMap.range (P.N.flip z)))
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx,nz⟩⟩
  obtain ⟨h,hn⟩ := (mem_filter.mp hu).2
  have small := P.small h hn (fun z hz ne => least z (mem_filter.mpr ⟨mem_univ _,hz,ne⟩))
  have fixed (t : Y) : P.A u + P.N t u = u := by
    by_contra ne
    exact small.not_ge (large u h t ne)
  have base : P.A u = u := by simpa using fixed 0
  apply hn
  ext t
  exact add_left_cancel ((fixed t).trans (by simp [base]))

end SlopePencil
end CubicBentDuals
