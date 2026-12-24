import CubicBentDuals.Isolation.PermutationBlock

/-!
# Commuting differences of a translated inverse pencil
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
  {D : Submodule 𝔽 (End 𝔽 V)} {A δ S T : End 𝔽 V}

structure Regular (D : Submodule 𝔽 (End 𝔽 V)) (A δ : End 𝔽 V) : Prop where
  mem : δ ∈ D
  unit : ∀ S ∈ D, S ≠ 0 → Function.Bijective S
  comm : ∀ S ∈ D, ∀ T ∈ D, Commute S T
  rule : ∀ S ∈ D, A*S + S*A = S*S + S*δ

theorem bracket_prod (A S T : End 𝔽 V) :
    A*(S*T)+(S*T)*A = (A*S+S*A)*T + S*(A*T+T*A) := by
  rw [add_mul,mul_add,← mul_assoc S A,← mul_assoc S T,← mul_assoc A S]
  rw [add_assoc,← add_assoc (S*A*T),ZModModule.add_self,zero_add]

namespace Regular
variable (p : Regular D A δ)
include p

theorem bracket (s : S ∈ D) (t : T ∈ D) :
    A*(S*T)+(S*T)*A = S*T*(S+T) := by
  rw [bracket_prod,p.rule _ s,p.rule _ t,add_mul,mul_add S, mul_add (S*T)]
  have e : S*δ*T = S*(T*δ) := by rw [mul_assoc,(p.comm _ p.mem _ t).eq]
  rw [e,mul_assoc S T S,(p.comm _ t _ s).eq,← mul_assoc S S,← mul_assoc S T T,
    add_assoc,add_comm (S*(T*δ)),add_assoc (S*T*T),
    ZModModule.add_self,add_zero]

theorem square (s : S ∈ D) : Commute A (S^2) := by
  have e := p.bracket s s
  rw [ZModModule.add_self,mul_zero] at e
  rw [sq]
  exact add_right_cancel (e.trans (ZModModule.add_self _).symm)

theorem unique (s : S ∈ D) (t : T ∈ D) (ns : S ≠ 0) (nt : T ≠ 0)
    (c : Commute A (S*T)) : S = T := by
  have e := p.bracket s t
  rw [c.eq,ZModModule.add_self] at e
  ext x
  have z := LinearMap.congr_fun e.symm x
  change S (T (S x + T x)) = 0 at z
  rw [← map_zero S] at z
  have q := (p.unit S s ns).1 z
  rw [← map_zero T] at q
  exact add_right_cancel (((p.unit T t nt).1 q).trans (ZModModule.add_self _).symm)

theorem split [Finite V] (s : S ∈ D) (ns : S ≠ 0) (diff : S ≠ δ) :
    ∃ R : End 𝔽 V, (∀ T ∈ D, Commute T R) ∧ R ≠ 1 ∧ R * R = 1 := by
  have bad : ¬Commute A S := by
    intro c
    have e := p.rule _ s
    rw [c.eq,ZModModule.add_self,← mul_add] at e
    apply diff
    ext x
    have z : S (S x + δ x) = 0 := LinearMap.congr_fun e.symm x
    rw [← map_zero S] at z
    exact add_right_cancel (((p.unit S s ns).1 z).trans (ZModModule.add_self _).symm)
  have : Finite (End 𝔽 V) := Finite.of_injective (fun f : End 𝔽 V => (f : V → V))
    (fun _ _ e => LinearMap.ext (congrFun e))
  have : Finite (End 𝔽 V)ˣ := Finite.of_injective (fun u : (End 𝔽 V)ˣ => (u : End 𝔽 V)) Units.val_injective
  have pos := orderOf_pos_iff.mpr ((Module.End.isUnit_iff S).mpr (p.unit S s ns)).isOfFinOrder
  have e := pow_orderOf_eq_one S
  rcases Nat.even_or_odd (orderOf S) with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,pow_add] at e
    refine ⟨S^k,fun T t => (p.comm T t _ s).pow_right _,?_,e⟩
    intro one
    have dvd := orderOf_dvd_of_pow_eq_one one
    have := Nat.le_of_dvd (show 0 < k by omega) dvd
    omega
  apply False.elim
  apply bad
  have eq : (S^2)^(k+1) = S := by
    rw [← pow_mul,show 2*(k+1) = orderOf S+1 by omega,pow_succ,e,one_mul]
  exact eq ▸ (p.square s).pow_right (k+1)

end Regular

end Cutoff
end CubicBentDuals
