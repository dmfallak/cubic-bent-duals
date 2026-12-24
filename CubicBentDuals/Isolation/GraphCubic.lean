import CubicBentDuals.Isolation.SmallerWidth

/-!
# Cubic phases of the graphs of quadratic permutations
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

universe u
variable {V : Type u} [AddCommGroup V] [Module 𝔽 V] (K : V ≃ₗ[𝔽] Dual 𝔽 V)

namespace Graph

def phase (F : V → V) (a : V × V) := K a.2 (F a.1)

variable {F : V → V} (P : Quad F)

def entry (a x y : V × V) : 𝔽 :=
  K a.2 (P.pol x.1 y.1) + K x.2 (P.pol a.1 y.1) + K y.2 (P.pol a.1 x.1)

def form (a x : V × V) : Dual 𝔽 (V × V) :=
  binaryLinear (entry K P a x) (by intro y z; simp [entry]; abel)

def matrix (a : V × V) : LinearMap.BilinForm 𝔽 (V × V) :=
  binaryLinear (form K P a) (by
    intro x z
    apply LinearMap.ext
    intro y
    change entry K P a (x+z) y = entry K P a x y + entry K P a z y
    simp [entry]
    abel)

def tensor : V × V →ₗ[𝔽] LinearMap.BilinForm 𝔽 (V × V) :=
  binaryLinear (matrix K P) (by
    intro a b
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change entry K P (a+b) x y = entry K P a x y + entry K P b x y
    simp [entry]
    abel)

theorem diff_eq (a x : V × V) :
    diff (phase K F) a x = K a.2 (F (a.1+x.1)) +
      K x.2 (F a.1 + F 0 + P.pol a.1 x.1) := by
  rw [← P.diff,add_comm a.1 x.1]
  simp only [diff,phase,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
  abel

theorem cubic : Cubic (phase K F) (tensor K P) := by
  intro a x y
  rw [diff_eq K P,diff_eq K P,diff_eq K P,diff_eq K P]
  change _ = _ + entry K P a x y
  have h := congrArg (K a.2) (P.square a.1 x.1 y.1)
  simp only [face,entry,Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,
    map_zero,LinearMap.zero_apply,map_add,LinearMap.add_apply,add_zero,add_assoc] at h ⊢
  linear_combination h - ZModModule.add_self (K a.2 (F (a.1+x.1))) -
    ZModModule.add_self (K a.2 (F (a.1+y.1))) - ZModModule.add_self (K a.2 (F a.1))

def cross : V × V →ₗ[𝔽] Dual 𝔽 (V × V) :=
  binaryLinear (fun a => binaryLinear (fun x => K a.2 x.1 + K x.2 a.1)
    (by intro x y; simp; abel)) (by
      intro a b
      apply LinearMap.ext
      intro x
      change K (a+b).2 x.1 + K x.2 (a+b).1 = K a.2 x.1 + K x.2 a.1 + (K b.2 x.1 + K x.2 b.1)
      simp
      abel)

theorem separates {v : V} (e : ∀ t, K t v = 0) : v = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff 𝔽]
  intro c
  obtain ⟨t,rfl⟩ := K.surjective c
  exact e t

variable [Fintype V]

noncomputable def pairing : (V × V) ≃ₗ[𝔽] Dual 𝔽 (V × V) := by
  refine LinearEquiv.ofInjectiveOfFinrankEq (cross K) ?_ Subspace.dual_finrank_eq.symm
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  rintro ⟨x,u⟩ h
  have eq (y v : V) : K u y + K v x = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp h) (y,v)
  have a := separates K (v := x) (fun t => by simpa using eq 0 t)
  have b : u = 0 := K.injective (by ext t; simpa using eq t 0)
  exact show (x,u) = 0 by simp [a,b]

theorem pair (a x : V × V) : pairing K a x = K a.2 x.1 + K x.2 a.1 := rfl

theorem sym (a x : V × V) : pairing K a x = pairing K x a := add_comm _ _

theorem walsh (e : Equiv.Perm V) (a : V × V) :
    raw (pairing K) (phase K e.symm) a = chi (phase K e a) * Fintype.card V := by
  rw [raw_eq,Fintype.sum_prod_type]
  have term (y v : V) : chi (phase K e.symm (y,v) + pairing K a (y,v)) =
      chi (K a.2 y) * chi (K v (e.symm y + a.1)) := by
    rw [← chi_add,pair,phase,map_add]
    congr 1
    dsimp only
    abel
  have z (y : V) : e.symm y + a.1 = 0 ↔ y = e a.1 := by
    rw [← e.symm_apply_eq]
    exact ⟨fun h => add_right_cancel (h.trans (ZModModule.add_self _).symm),
      fun h => by rw [h,ZModModule.add_self]⟩
  simp only [term,← mul_sum,orthogonal_sum,z,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

theorem unit (e : Equiv.Perm V) : pairedLoss (pairing K) (phase K e) (phase K e.symm) = 0 := by
  have s (a : V × V) : signedWalsh (pairing K) (phase K e) (phase K e.symm) a =
      Fintype.card V := by rw [signedWalsh,walsh,← mul_assoc,← sq,chi_sq,one_mul]
  simp only [pairedLoss,pairedSum,s,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp
  ring

end Graph

end Cutoff
end CubicBentDuals
