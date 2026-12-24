import CubicBentDuals.Isolation.SlicePlanes

/-!
# Two neighbors of a rank-two row determine a three-dimensional space
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

namespace Slice
variable (S : Slice G V) (Q : Quad G)
 (J : V ≃ₗ[𝔽] Dual 𝔽 V)
open Propagation

variable [Fintype V]

def D (t : Y) (a : V) : Submodule 𝔽 V := Submodule.span 𝔽 {u | S.C J t a u ≠ 0}

theorem into {t : Y} {a u : V} (hu : S.C J t a u ≠ 0) : u ∈ S.D J t a :=
  Submodule.subset_span hu

theorem outside {t : Y} {a v : V} (na : a ≠ 0) (hv : S.C J t a v ≠ 0) :
    v ∉ S.E Q J a := by
  intro mem
  have e := (S.coset Q J t hv v).mpr mem
  rw [ZModModule.add_self,S.balanced J t na] at e
  exact e rfl

theorem inside (t : Y) (a : V) : S.E Q J a ≤ S.D J t a := by
  obtain ⟨v,nv⟩ := S.hit J t a
  intro u hu
  have k := S.into J ((S.coset Q J t nv u).mpr hu)
  simpa [add_assoc,ZModModule.add_self] using (S.D J t a).add_mem k (S.into J nv)

theorem larger (t : Y) {a : V} (na : a ≠ 0) :
    finrank 𝔽 (S.E Q J a) < finrank 𝔽 (S.D J t a) := by
  obtain ⟨v,hv⟩ := S.hit J t a
  exact finrank_lt_finrank_of_lt (lt_of_le_not_ge (S.inside Q J t a)
    fun e => S.outside Q J na hv (e (S.into J hv)))

variable {t : Y} {v w a : V}

theorem meet (hv : S.C J t v a ≠ 0) (hw : S.C J t w a ≠ 0) (n : v+w ≠ 0) :
    0 < finrank 𝔽 ↥(S.E Q J v ⊓ S.E Q J w) := by
  by_contra! bad
  have e := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
  have p := S.product J t v w 0
  rw [S.balanced J t n,sum_eq_single a] at p
  · rw [zero_add] at p
    exact mul_ne_zero hv hw p
  · intro u _ h
    rw [zero_add]
    by_contra nz
    obtain ⟨l,r⟩ := mul_ne_zero_iff.mp nz
    have m : u+a ∈ S.E Q J v ⊓ S.E Q J w :=
      ⟨S.between Q J t l hv,S.between Q J t r hw⟩
    rw [e,Submodule.mem_bot] at m
    exact h (add_right_cancel (m.trans (ZModModule.add_self a).symm))
  simp

theorem sum_inside (hv : S.C J t v a ≠ 0) (hw : S.C J t w a ≠ 0) :
    S.D J t (v+w) ≤ S.E Q J v ⊔ S.E Q J w := by
  apply Submodule.span_le.mpr
  intro z hz
  change S.C J t (v+w) z ≠ 0 at hz
  rw [← S.product] at hz
  obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp hu
  refine mem_sup.mpr ⟨_,S.between Q J t l hv,_,S.between Q J t r hw,?_⟩
  abel_nf
  simp [two_smul,ZModModule.add_self]

variable (low : (S.quad Q 0).Lower 1)
include low

theorem pair (ha : finrank 𝔽 (S.E Q J a) = 2)
    (hv : S.C J t v a ≠ 0) (hw : S.C J t w a ≠ 0) (n : v+w ≠ 0) :
    finrank 𝔽 (S.E Q J (v+w)) = 2 ∧ finrank 𝔽 (S.D J t (v+w)) = 3 ∧
      S.D J t (v+w) = S.E Q J v ⊔ S.E Q J w := by
  have sub := S.sum_inside Q J hv hw
  have dim := finrank_sup_add_finrank_inf_eq (S.E Q J v) (S.E Q J w)
  rw [S.matched Q J t hv,S.matched Q J t hw,ha] at dim
  have := S.meet Q J hv hw n
  have := S.positive Q J low n
  have := S.larger Q J t n
  have := finrank_mono sub
  exact ⟨by omega,by omega,eq_of_le_of_finrank_le sub (by omega)⟩

theorem neighbor {u : V} (ha : finrank 𝔽 (S.E Q J a) = 2)
    (hu : u ∈ S.E Q J a) (nu : u ≠ 0) (hv : S.C J t a v ≠ 0) :
    finrank 𝔽 (S.E Q J u) = 2 ∧ finrank 𝔽 (S.D J (t+S.b) u) = 3 ∧
      S.E Q J v ≤ S.D J (t+S.b) u := by
  have hw := (S.coset Q J t hv u).mpr hu
  rw [S.transpose] at hv hw
  have e : v+(u+v) = u := by rw [add_comm u v,← add_assoc,ZModModule.add_self,zero_add]
  have p := S.pair Q J low ha hv hw (by rwa [e])
  rw [e] at p
  exact ⟨p.1,p.2.1,by rw [p.2.2]; exact le_sup_left⟩

end Slice

end Cutoff
end CubicBentDuals
