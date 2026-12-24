import CubicBentDuals.Isolation.TripleProduct

/-!
# Seven binary identities force every variation to vanish
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

namespace InverseFamily
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

local notation "E" => End 𝔽 V
local notation "Trip" => E × E × E

local infixl:70 " ⋆ " => mul

def Table (u v w r s t : E) : Prop :=
  u*r = u+r ∧ v*(r+t) = v+(r+t) ∧ w*(r+s+t) = w+(r+s+t) ∧
  (u+v)*(s+t) = u+v+(s+t) ∧ (v+w)*(r+s) = v+w+(r+s) ∧
  (u+v+w)*t = u+v+w+t ∧ (u+w)*s = u+w+s

variable {u v w r s t : End 𝔽 V}

private theorem three (a : E) : (3:ℤ) • a = a := by
  rw [show (3:ℤ) = 2+1 by norm_num,add_smul,two_smul,ZModModule.add_self,one_smul,zero_add]

private theorem four (a : E) : (4:ℤ) • a = 0 := by
  rw [show (4:ℤ) = 3+1 by norm_num,add_smul,three,one_smul,ZModModule.add_self]

private theorem five (a : E) : (5:ℤ) • a = a := by
  rw [show (5:ℤ) = 4+1 by norm_num,add_smul,four,one_smul,zero_add]

private theorem six (a : E) : (6:ℤ) • a = 0 := by
  rw [show (6:ℤ) = 5+1 by norm_num,add_smul,five,one_smul,ZModModule.add_self]

private theorem eight (a : E) : (8:ℤ) • a = 0 := by
  rw [show (8:ℤ) = 4+4 by norm_num,add_smul,four,add_zero]

theorem row (h : Table u v w r s t) :
    rot (u,w,v) ⋆ (r,t,s) = (u,w,v) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  have p := congrArg₂ (· + ·) (congrArg₂ (· + ·) a b) (congrArg₂ (· + ·) c e)
  have q := congrArg₂ (· + ·) (congrArg₂ (· + ·) c d) (congrArg₂ (· + ·) e g)
  have l := congrArg₂ (· + ·) (congrArg₂ (· + ·) b c) (congrArg₂ (· + ·) d f)
  simp only [rot,mul,Prod.mk.injEq]
  simp only [mul_add,add_mul] at p q l ⊢
  abel_nf at p q l ⊢
  simp only [two_smul,three,four,ZModModule.add_self,add_zero,zero_add] at p q l ⊢
  exact ⟨p,q,l⟩

theorem constant (h : Table u v w r s t) (k : Table r s t u v w) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  apply (show (u,w,v) = (0:Trip) → _ from fun z => by
    have e := Prod.mk.inj z
    have f := Prod.mk.inj e.2
    exact ⟨e.1,f.2,f.1⟩)
  apply rigid _ _ (row h) (row k)
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  have p := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) a b)
    (congrArg₂ (· + ·) c d)) (congrArg₂ (· + ·) (congrArg₂ (· + ·) e f) g)
  change _ = ((0:E),0,0)
  simp only [rot,mul,Prod.mk_add_mk,Prod.mk.injEq]
  simp only [mul_add,add_mul] at p ⊢
  abel_nf at p ⊢
  simp only [two_smul,three,four,five,six,eight,ZModModule.add_self,add_zero,zero_add] at p ⊢
  exact ⟨p,by rw [show (12:ℤ) = 6+6 by norm_num,add_smul,six,add_zero],trivial⟩

end InverseFamily

end Cutoff
end CubicBentDuals
