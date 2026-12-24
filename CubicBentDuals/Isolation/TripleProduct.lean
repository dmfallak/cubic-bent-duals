import CubicBentDuals.Isolation.SharedBlock

/-!
# The coefficient identities for a three-bit inverse family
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

/-- Multiply triples of operators using t³ = t+1, with t central.
The scalar variable is only a way to organize binary equations. -/
def mul (a b : Trip) : Trip :=
  let (x,y,z) := a
  let (r,s,t) := b
  (x*r+y*t+z*s,x*s+y*r+y*t+z*s+z*t,x*t+y*s+z*r+z*t)

local infixl:70 " ⋆ " => mul

def rot (a : Trip) : Trip := (a.1,a.2.2,a.2.1+a.2.2)

theorem assoc (a b c : Trip) : (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨r,s,t⟩
  rcases c with ⟨f,g,h⟩
  simp only [mul,add_mul,mul_add,mul_assoc,Prod.mk.injEq]
  exact ⟨by abel,by abel,by abel⟩

theorem distribute (a b c : Trip) : (a+b) ⋆ c = a ⋆ c + b ⋆ c := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨r,s,t⟩
  rcases c with ⟨f,g,h⟩
  simp only [mul,Prod.mk_add_mk,add_mul,Prod.mk.injEq]
  exact ⟨by abel,by abel,by abel⟩

theorem zero_left (a : Trip) : (0:Trip) ⋆ a = 0 := by
  rcases a with ⟨x,y,z⟩
  simp [mul]

theorem rotate (a b : Trip) : rot (a ⋆ b) = rot a ⋆ rot b := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨r,s,t⟩
  simp only [mul,rot,add_mul,mul_add,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> abel_nf <;> simp [two_smul,ZModModule.add_self]
  rw [show (3:E) = 1 by rw [show (3:E) = 1+1+1 by norm_num,ZModModule.add_self,zero_add],
    one_mul]

theorem cube (a : Trip) : rot (rot (rot a)) = a := by
  rcases a with ⟨x,y,z⟩
  simp [rot,← add_assoc,ZModModule.add_self,add_comm z y]
  rw [add_assoc,ZModModule.add_self,add_zero]

theorem rigid (a d : Trip)
    (first : rot a ⋆ d = a) (second : rot d ⋆ a = d)
    (trace : a ⋆ d + rot a ⋆ rot d + rot (rot a) ⋆ rot (rot d) = 0) :
    a = 0 := by
  have f := congrArg rot first
  have g := congrArg rot second
  rw [rotate] at f g
  have h := congrArg rot f
  have i := congrArg rot g
  rw [rotate,cube] at h i
  have ac : (a ⋆ d) ⋆ rot (rot a) = rot (rot a) := by rw [assoc,i,h]
  have ba : (rot a ⋆ rot d) ⋆ a = a := by rw [assoc,second,first]
  have cb : (rot (rot a) ⋆ rot (rot d)) ⋆ rot a = rot a := by rw [assoc,g,f]
  have bc : (rot a ⋆ rot d) ⋆ rot (rot a) = rot (rot a) := by rw [← h,← assoc,ba]
  have ca : (rot (rot a) ⋆ rot (rot d)) ⋆ a = a := by
    conv_lhs => rhs; rw [← first]
    rw [← assoc,cb,first]
  have cc : (rot (rot a) ⋆ rot (rot d)) ⋆ rot (rot a) = rot (rot a) := by
    conv_lhs => rhs; rw [← h]
    rw [← assoc,ca,h]
  have z := congrArg (fun s => s ⋆ rot (rot a)) trace
  rw [distribute,distribute,ac,bc,cc,ZModModule.add_self,zero_add,zero_left] at z
  have y := congrArg rot z
  rw [cube] at y
  exact y.trans (by simp [rot])

end InverseFamily

end Cutoff
end CubicBentDuals
