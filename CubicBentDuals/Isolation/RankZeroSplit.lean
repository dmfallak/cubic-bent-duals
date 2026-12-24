import CubicBentDuals.Isolation.SubspaceCoordinates

/-!
# The simultaneous rank-zero split for unit isolation
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace RankZero

open Propagation Isotropy
universe u
variable {W I : Type u} [AddCommGroup W] [Module 𝔽 W]
  [AddCommGroup I] [Module 𝔽 I]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {F : I → I} {live : I → Prop}
  {f g : I → W → 𝔽} {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

/-- All coordinates are shared by the family. The translated linear
control maps are defined even for the labels excluded by the budget. -/
structure Split (J : W ≃ₗ[𝔽] Dual 𝔽 W)
    (T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W)
    (f g : I → W → 𝔽) (F : I → I) (live : I → Prop) where
  H : Submodule 𝔽 W
  D : Submodule 𝔽 W
  Z : Submodule 𝔽 W
  X : Submodule 𝔽 W
  C : Submodule 𝔽 W
  radical : H ≤ LinearMap.ker T
  contains : LinearMap.ker T ⊓ perp J (LinearMap.ker U) ≤ H
  opposite : D = LinearMap.ker U ⊓ perp J H
  pos : 0 < finrank 𝔽 H
  equal : finrank 𝔽 H = finrank 𝔽 D
  ort : H ≤ perp J D
  axes : Axes J H D Z X C
  L : I → Z ≃ₗ[𝔽] X
  c : I → X
  laws : ∀ i, live i → Laws J (f i) (g (F i)) H D (translate (L i) (c i))

variable [Fintype I] [Fintype W]

/-- The rank-zero branch in paired coordinates. Either radical can
supply the zero minimum. Only the live pairs require a loss bound. -/
theorem rank_zero_split (js : ∀ x y, J x y = J y x) (tr : Triangular F)
    (cf : ∀ i, Cubic (f i) T) (cg : ∀ i, Cubic (g i) U)
    (af : AffineQuadratics f) (ag : AffineQuadratics g)
    (nz : LinearMap.ker T ≠ ⊥ ∨ LinearMap.ker U ≠ ⊥)
    (den : Dense 16 live)
    (loss : ∀ i, live i → pairedLoss J (f i) (g (F i)) < 1/4) :
    Nonempty (Split J T U f g F live) := by
  obtain ⟨A,aa,sf⟩ := family_slopes J cf af
  obtain ⟨B,ab,sg⟩ := family_slopes J cg ag
  obtain ⟨H,D,inc,sub,opp,pos,eq,ort,all⟩ := subspaces js tr aa ab
    (fun i => (sf i).alt) den
    (fun i hi => matched js (cf i) (cg (F i)) (sf i) (sg (F i)) (loss i hi)) nz
  obtain ⟨Z,X,C,⟨q⟩⟩ := paired_axes js ort
  have atLive (i : I) (h : live i) :=
    permutation js (cg (F i)) (sf i) sub ort (all i h) (loss i h) q.cz q.cx
  obtain ⟨j,hj⟩ := den.exists_mem
  have total (i : I) : ∃ (L : Z ≃ₗ[𝔽] X) (c : X),
      live i → Laws J (f i) (g (F i)) H D (translate L c) := by
    by_cases h : live i
    · obtain ⟨L,c,l⟩ := atLive i h
      exact ⟨L,c,fun _ => l⟩
    obtain ⟨L,c,_⟩ := atLive j hj
    exact ⟨L,c,fun e => (h e).elim⟩
  choose L c e using total
  exact ⟨⟨H,D,Z,X,C,sub,inc,opp,pos,eq,ort,q,L,c,e⟩⟩

namespace Split
variable (s : Split J T U f g F live)
include s
omit [AddCommGroup I] [Module 𝔽 I]

omit [Fintype I] [Fintype W] in
theorem splits (i : I) (h : live i) :
    Cutoff.Splits J (f i) (g (F i)) s.H s.D s.Z s.X := (s.laws i h).splits

omit [Fintype I] in
theorem widths (js : ∀ x y, J x y = J y x) :
    finrank 𝔽 s.Z = finrank 𝔽 s.H ∧ finrank 𝔽 s.X = finrank 𝔽 s.H ∧
    2 * finrank 𝔽 s.H + finrank 𝔽 s.C = finrank 𝔽 W ∧ finrank 𝔽 s.C < finrank 𝔽 W := by
  have := finrank_add_eq_of_isCompl s.axes.cz
  have := finrank_add_eq_of_isCompl s.axes.cx
  have := dim_perp J s.D
  have := dim_perp J s.H
  have := s.equal
  have := s.pos
  obtain ⟨L,_,_,_,_⟩ := s.axes.coordinates js s.ort
  have e := L.finrank_eq
  rw [finrank_prod,finrank_prod] at e
  omega
end Split

end RankZero
end CubicBentDuals
