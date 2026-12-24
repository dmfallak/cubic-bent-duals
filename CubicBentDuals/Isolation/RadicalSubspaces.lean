import CubicBentDuals.Isolation.RadicalQuotient

/-!
# Lifting the common half-space to fixed nonzero subspaces
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace RankZero

open Propagation Isotropy
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {R S H D Z X : Submodule 𝔽 W}
  {a b : Module.End 𝔽 W} {f g : W → 𝔽}
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

/-- The two restrictions are inverse on the subspaces. -/
def Maps (H D : Submodule 𝔽 W) (a b : Module.End 𝔽 W) : Prop :=
  Cutoff.InverseFamily.Acts H D a b ∧ Cutoff.InverseFamily.Acts D H b a

theorem Maps.equiv (h : Maps H D a b) : Nonempty (H ≃ₗ[𝔽] D) := by
  let l : H →ₗ[𝔽] D := (a ∘ₗ H.subtype).codRestrict D fun u => (h.1 _ u.property).1
  have inv : Function.Bijective l := by
    constructor
    · intro x y e
      have eq : a x = a y := congrArg Subtype.val e
      exact Subtype.ext (by rw [← (h.1 _ x.property).2,eq,(h.1 _ y.property).2])
    intro y
    exact ⟨⟨_,(h.2 _ y.property).1⟩,Subtype.ext (h.2 _ y.property).2⟩
  exact ⟨LinearEquiv.ofBijective l inv⟩

variable [Fintype W]
variable {Y : Submodule 𝔽 W} {p : W →ₗ[𝔽] Y}

/-- A half-dimensional isotropic subspace for a nonsingular pairing is
its own perpendicular. Apply this separately at each live label. -/
theorem Matched.full (m : Matched J R S a b) (js : ∀ x y, J x y = J y x)
    (q : Section (R ⊓ perp J S) R Y p)
    {L : Submodule 𝔽 Y} (size : 2 * finrank 𝔽 L = finrank 𝔽 Y)
    (iso : ∀ v ∈ L, ∀ w ∈ L, form J Y a v w = 0)
    (v : Y) (k : ∀ w ∈ L, form J Y a v w = 0) : v ∈ L := by
  let e := LinearEquiv.ofInjectiveOfFinrankEq (form J Y a) (m.injective js q)
    Subspace.dual_finrank_eq.symm
  have eq : L = perp e L := by
    have := dim_perp e L
    apply eq_of_le_of_finrank_le _ (by omega)
    intro x hx
    exact (mem_perp e L x).mpr (iso x hx)
  exact eq.ge ((mem_perp e L v).mpr k)

theorem Matched.lift (m : Matched J R S a b) (js : ∀ x y, J x y = J y x)
    (q : Section (R ⊓ perp J S) R Y p)
    {L : Submodule 𝔽 Y} (size : 2 * finrank 𝔽 L = finrank 𝔽 Y)
    (iso : ∀ v ∈ L, ∀ w ∈ L, form J Y a v w = 0) :
    Maps (R ⊓ L.comap p) (S ⊓ perp J (R ⊓ L.comap p)) a b := by
  let M := R ⊓ L.comap p
  constructor
  · intro x hx
    obtain ⟨sub,inv⟩ := m.left _ hx.1
    refine ⟨⟨sub,(mem_perp J M _).mpr ?_⟩,inv⟩
    intro y hy
    rw [← m.reduce js q _ hx.1 _ hy.1]
    exact iso _ hx.2 _ hy.2
  intro y hy
  obtain ⟨sub,inv⟩ := m.right _ hy.1
  refine ⟨⟨sub,m.full js q size iso (p (b y)) ?_⟩,inv⟩
  intro w hw
  have inc : (w : W) ∈ M := ⟨q.sub w.property,show p w ∈ L by rwa [q.ret]⟩
  have e := m.reduce js q _ sub _ inc.1
  rw [q.ret,inv] at e
  exact e.trans ((mem_perp J M y).mp hy.2 w inc)
variable {I : Type*} [AddCommGroup I] [Module 𝔽 I] [Fintype I]
  {F : I → I} {live : I → Prop}

/-- Simultaneous subspaces, even if the radical pairing has rank zero.
The left one contains R ∩ Sᗮ. The right one is exactly S ∩ Hᗮ. -/
theorem subspaces (js : ∀ x y, J x y = J y x) (tr : Triangular F)
    {A B : I → Module.End 𝔽 W} (af : Aff A) (bf : Aff B)
    (alt : ∀ i, ∀ x ∈ R, J (A i x) x = 0) (den : Dense 16 live)
    (matchings : ∀ i, live i → Matched J R S (A i) (B (F i)))
    (nz : R ≠ ⊥ ∨ S ≠ ⊥) :
    ∃ H D : Submodule 𝔽 W, R ⊓ perp J S ≤ H ∧ H ≤ R ∧ D = S ⊓ perp J H ∧
      0 < finrank 𝔽 H ∧ finrank 𝔽 H = finrank 𝔽 D ∧ H ≤ perp J D ∧
      ∀ i, live i → Maps H D (A i) (B (F i)) := by
  obtain ⟨Y,p,q⟩ := section_exists (show R ⊓ perp J S ≤ R from inf_le_left)
  obtain ⟨L,size,iso⟩ := quotient_isotropic js q tr af bf alt den matchings
  let H := R ⊓ L.comap p
  let D := S ⊓ perp J H
  have law (i : I) (hi : live i) : Maps H D (A i) (B (F i)) :=
    (matchings i hi).lift js q size (iso i)
  obtain ⟨j,hj⟩ := den.exists_mem
  obtain ⟨e⟩ := (law j hj).equiv
  have inc : R ⊓ perp J S ≤ H := by
    intro x hx
    exact ⟨hx.1,show p x ∈ L by rw [q.kill x hx]; exact zero_mem _⟩
  refine ⟨H,D,inc,inf_le_left,rfl,?_,e.finrank_eq,?_,law⟩
  · by_contra! bad
    have h0 := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
    have d0 : D = ⊥ := Submodule.finrank_eq_zero.mp (by rw [← e.finrank_eq,h0]; simp)
    have s0 : S = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      refine d0.le ⟨hx,(mem_perp J H x).mpr ?_⟩
      intro w hw
      rw [show w = 0 from h0.le hw,map_zero]
    have r0 : R = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      refine h0.le (inc ⟨hx,(mem_perp J S x).mpr ?_⟩)
      intro w hw
      rw [show w = 0 from s0.le hw,map_zero]
    exact nz.elim (· r0) (· s0)
  intro x hx
  rw [mem_perp]
  intro d hd
  rw [js]
  exact (mem_perp J H d).mp hd.2 _ hx

end RankZero
end CubicBentDuals
