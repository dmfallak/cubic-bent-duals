import CubicBentDuals.Isolation.AffineFactor

/-!
# Excluding every nontrivial affine quotient of the translated inverse family
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {I : Submodule 𝔽 Y} {b : Y} {Q : Quad G}

namespace Factor
variable (D : Factor Q I b V)

theorem law (inv : Function.LeftInverse G F) (x : X) :
    D.N (F x) (D.L x) =
      D.L (G b + G 0) + D.L (Q.pol b (F x)) + (D.L x + D.A (D.L x)) := by
  have h := congrArg D.L (Q.diff (F x) b)
  rw [map_add,D.carry,inv x,LinearMap.add_apply,map_add D.L (G b + G 0)] at h
  rw [← h]
  abel_nf
  simp [two_smul,ZModModule.add_self]

theorem degree (P : Quad F) (inv : Function.LeftInverse G F) (a x y : X) :
    face (fun w => D.N (F w) (D.L w)) a x y = face (fun w => D.N (F w) (D.L w)) 0 x y := by
  simp_rw [D.law inv]
  rw [face_add,face_add,face_const,face_map (fun t => Q.pol b (F t)) D.L,
    face_map F (Q.pol b),P.square,face_add,face_map (fun t => t) D.L,
    face_map (fun t => D.L t) D.A,face_map (fun t => t) D.L,face_id,map_zero,map_zero]
  simp only [face_add,face_const,face_map (fun t => Q.pol b (F t)) D.L,
    face_map F (Q.pol b),P.square,face_map (fun t => t) D.L,
    face_map (fun t => D.L t) D.A,face_id,map_zero]

theorem small [FiniteDimensional 𝔽 Y] [Nontrivial V] (zero : D.N = 0) :
    ∃ c : Dual 𝔽 X, c ≠ 0 ∧
      finrank 𝔽 (LinearMap.range (Q.component c)) + finrank 𝔽 I ≤ finrank 𝔽 Y := by
  obtain ⟨u,nu⟩ := exists_ne (0:V)
  obtain ⟨φ,nφ⟩ := Module.Projective.exists_dual_ne_zero 𝔽 nu
  obtain ⟨x,rfl⟩ := D.onto u
  let c := φ.comp D.L
  have inc : I ≤ LinearMap.ker (Q.component c) := by
    intro z hz
    obtain ⟨v,e⟩ := D.mix z hz
    apply LinearMap.mem_ker.mpr
    ext t
    change φ (D.L (Q.pol z t)) = 0
    rw [Q.sym,e,zero]
    exact map_zero _
  exact ⟨c,fun k => nφ (LinearMap.congr_fun k x),by
    have := finrank_mono inc
    have := (Q.component c).finrank_range_add_finrank_ker
    omega⟩

universe u
variable [FiniteDimensional 𝔽 X] [FiniteDimensional 𝔽 Y] {d : ℕ}

theorem obstruction (P : Quad F) (inv : Function.LeftInverse G F)
    (low : P.Lower d) (high : 2 < d) (n : ℕ) :
    ∀ {Z : Type u} [AddCommGroup Z] [Module 𝔽 Z] [Finite Z] [Nontrivial Z],
      Factor Q I b Z → finrank 𝔽 Z = n →
      ∃ c : Dual 𝔽 X, c ≠ 0 ∧
        finrank 𝔽 (LinearMap.range (Q.component c)) + finrank 𝔽 I ≤ finrank 𝔽 Y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Z _ _ _ _ E size
    by_cases reg : ∀ s, E.N s ≠ 0 → Function.Bijective (E.N s)
    · exact E.small (rigid_product P E.N E.L (E.regular reg) E.onto low high (E.degree P inv))
    push Not at reg
    obtain ⟨s,ns,bad⟩ := reg
    let K := LinearMap.ker (E.N s)
    have nt : K ≠ ⊤ := fun e => ns (LinearMap.ker_eq_top.mp e)
    have ne : K ≠ ⊥ := fun e => bad ⟨LinearMap.ker_eq_bot.mp e,
      LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp e)⟩
    have : Nontrivial (Z ⧸ K) := by
      obtain ⟨z,nz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr nt)
      exact ⟨K.mkQ z,0,fun e => nz.2 ((Submodule.Quotient.mk_eq_zero K).mp e)⟩
    have drop : finrank 𝔽 (Z ⧸ K) < n := by
      have := K.finrank_quotient_add_finrank
      have := mt Submodule.finrank_eq_zero.mp ne
      omega
    have : Finite (Z ⧸ K) := Finite.of_surjective K.mkQ K.mkQ_surjective
    exact ih _ drop (E.quotient s) rfl

theorem exclude [Finite V] [Nontrivial V] (P : Quad F) (inv : Function.LeftInverse G F)
    (low : P.Lower d) (high : 2 < d) (back : Q.Lower d)
    (wide : finrank 𝔽 Y < finrank 𝔽 I + d) (E : Factor Q I b V) : False := by
  obtain ⟨c,nc,e⟩ := obstruction P inv low high _ E rfl
  have := back c nc
  omega

end Factor

end Cutoff
end CubicBentDuals
