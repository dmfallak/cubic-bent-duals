import CubicBentDuals.Isolation.VerticalSigns

/-!
# No residual radical survives a maximal isotropic removal
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

variable {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

namespace ShearedPencil
variable [Fintype W] (P : ShearedPencil J R D)

variable [Fintype V] [FiniteDimensional 𝔽 Z] (h : Cubic F U)
  (i : V →ₗ[𝔽] W) (X : Dual 𝔽 Z →ₗ[𝔽] W)
  (independent : ∀ v β, i v + X β = 0 → v = 0 ∧ β = 0)
  (component : ∀ β, D.B β = U (X β))
  (ambient : ∀ w ≠ 0, finrank 𝔽 V + 2 * finrank 𝔽 Z ≤ finrank 𝔽 (LinearMap.range (U w)))
  (sign : ∀ x ∈ R, ∀ v, ∃ φ : Dual 𝔽 W, ∀ w ∈ P.G, P.A x + P.N w x = v →
    diff F (i x) w + φ w = diff F (i v) (D.perm w))

include h independent component ambient sign

omit [Fintype V] in
theorem large (x : V) (hx : x ∈ P.K) (y : W) (move : P.A x + P.N y x ≠ x) :
    finrank 𝔽 V ≤ 2 * finrank 𝔽 (LinearMap.range (P.N.flip x)) := by
  by_contra! small
  let H := LinearMap.ker (P.N.flip x)
  obtain ⟨w,moved,dense⟩ := P.moving_coset x y move H
  let v := P.A x + P.N w x
  have dims : finrank 𝔽 (LinearMap.range (P.N.flip x)) + finrank 𝔽 H = finrank 𝔽 W :=
    (P.N.flip x).finrank_range_add_finrank_ker
  have high (β : Dual 𝔽 Z) (nz : β ≠ 0) :
      2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range ((D.B β).restrict H)) := by
    have ne : X β ≠ 0 := fun e => nz (independent 0 β (by rw [map_zero,zero_add,e])).2
    rw [component]
    have := ambient _ ne
    have := LabelRank.restore (U (X β)) H
    omega
  obtain ⟨φ,agree⟩ := sign x hx.1 v
  have same (s : W) (hs : s-w ∈ H) : P.A x + P.N s x = v := by
    have e : P.N (s-w) x = 0 := hs
    rw [map_sub,LinearMap.sub_apply] at e
    rw [sub_eq_zero.mp e]
  obtain ⟨β,eq⟩ := (D.signs h (i x) (i v) φ H (fun t => hx.2 t) high P.G w dense
    (fun s hs mem => agree s hs (same s mem))).1
  have zero : (U (i (x+v) + X β)).restrict H = 0 := by
    rw [component] at eq
    rw [map_add i,map_add U,map_add U]
    change (U (i x)).restrict H + (U (i v)).restrict H + (U (X β)).restrict H = 0
    rw [eq]
    ext r s
    exact ZModModule.add_self (U (X β) r s)
  have nz : i (x+v) + X β ≠ 0 := by
    intro e
    exact moved (add_left_cancel ((independent _ _ e).1.trans (ZModModule.add_self x).symm))
  have bound := LabelRank.restore (U (i (x+v) + X β)) H
  rw [zero,LinearMap.range_zero,finrank_bot] at bound
  have := ambient _ nz
  omega

/-- A fixed direction lies in the old radical. Its mixed entries
vanish by membership in K and its vertical block by sign comparison. -/
theorem trivial
    (maximal : ∀ x ∈ P.K, (∀ s t, U (i x) (D.z s) (D.z t) = 0) → x = 0) :
    R = ⊥ := by
  by_contra ne
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (P.nonzero ne)
  have fixed : ∀ w, P.A x + P.N w x = x :=
    P.translated.rigid (P.large h i X independent component ambient sign) x hx
  obtain ⟨φ,agree⟩ := sign x hx.1 x
  have high (β : Dual 𝔽 Z) (nz : β ≠ 0) :
      2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range ((D.B β).restrict ⊤)) := by
    have := P.high β nz
    have := LabelRank.restore (D.B β) ⊤
    rw [finrank_top] at this
    omega
  have dense : 7 * Fintype.card (⊤ : Submodule 𝔽 W) < 8 *
      (univ.filter fun s : (⊤ : Submodule 𝔽 W) => (0:W) + (s:W) ∈ P.G).card := by
    have eq : (univ.filter fun s : (⊤ : Submodule 𝔽 W) => (s:W) ∈ P.G).card = P.G.card := by
      rw [Finset.card_filter]
      refine (Equiv.sum_comp (Submodule.topEquiv (R := 𝔽) (M := W)).toEquiv
        (fun w => if w ∈ P.G then 1 else 0)).trans ?_
      simp
    simp only [zero_add,eq]
    rw [binary_card,finrank_top,← binary_card]
    exact P.cubes
  exact nx (maximal x hx (D.signs h (i x) (i x) φ ⊤ (fun _ => mem_top) high P.G 0
    dense (fun w hw _ => agree w hw (fixed w))).2)

end ShearedPencil

end CubicBentDuals
