import CubicBentDuals.Isolation.InvariantComplement

/-!
# From linear kernel transport to the dimension cutoff

A k-dimensional linear family R with T(x,R(u)x,-)=0 is enough.
When all nonzero contraction kernels have dimension at most k,
the evaluations of R give all of them. One binary functional builds
a complement respecting these kernels.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {V E : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
  [AddCommGroup E] [Module 𝔽 E] [FiniteDimensional 𝔽 E]

theorem operator_cutoff (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V)
    (symm : ∀ x y z, T x y z = T x z y) (flip : ∀ x y, T x y = T y x)
    (diag : ∀ x, T x x = 0)
    (k : ℕ) (pos : 0 < k) (bound : ∀ x ≠ 0, finrank 𝔽 (LinearMap.ker (T x)) ≤ k)
    (dim : finrank 𝔽 E = k) (R : E →ₗ[𝔽] Module.End 𝔽 V) (inj : Function.Injective R)
    (moves : ∀ u x, T x (R u x) = 0) : finrank 𝔽 V ≤ 3*k := by
  by_contra! lt
  let K (x : V) := LinearMap.ker (T x)
  have shift (u : E) (x y : V) : T x (R u y) = T y (R u x) := by
    have e := moves u (x+y)
    rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,moves,moves,
      zero_add,add_zero] at e
    exact add_right_cancel (e.trans (ZModModule.add_self _).symm)
  have move (u : E) (x y z : V) : T (R u x) y z = T x y (R u z) := by
    rw [symm,flip,shift,symm]
  have free (u : E) (hu : u ≠ 0) : Function.Injective (R u) := by
    obtain ⟨x,hx⟩ : ∃ x, R u x ≠ 0 := by
      by_contra! h
      exact hu (inj (by ext x; simp [h]))
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    change y = 0
    by_contra ny
    have z := LinearMap.mem_ker.mp hy
    have small : LinearMap.range (R u) ≤ K y := by
      rintro _ ⟨w,rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [shift,z,map_zero])
    have ker : LinearMap.ker (R u) ≤ K (R u x) := by
      intro w hw
      apply LinearMap.mem_ker.mpr
      rw [flip,shift,LinearMap.mem_ker.mp hw,map_zero]
    have := (finrank_mono small).trans (bound y ny)
    have := (finrank_mono ker).trans (bound _ hx)
    have := (R u).finrank_range_add_finrank_ker
    omega
  have orbit (x : V) (nx : x ≠ 0) :
      LinearMap.range (R.flip x) = K x ∧ finrank 𝔽 (K x) = k := by
    have sub : LinearMap.range (R.flip x) ≤ K x := by
      rintro _ ⟨u,rfl⟩
      exact LinearMap.mem_ker.mpr (moves u x)
    have fi : Function.Injective (R.flip x) := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro u hu
      change u = 0
      by_contra nz
      exact nx (free u nz ((LinearMap.mem_ker.mp hu).trans (map_zero (R u)).symm))
    have rk := LinearMap.finrank_range_of_inj fi
    have e := eq_of_le_of_finrank_le sub (by rw [rk,dim]; exact bound x nx)
    exact ⟨e,by rw [← e,rk,dim]⟩
  have lines (x : V) (nx : x ≠ 0) (y : V) (ny : y ≠ 0) (hy : y ∈ K x) : K y = K x := by
    rw [← (orbit x nx).1] at hy
    obtain ⟨u,rfl⟩ := hy
    apply Eq.symm
    apply eq_of_le_of_finrank_le _ (by rw [(orbit _ ny).2,(orbit x nx).2])
    intro z hz
    apply LinearMap.mem_ker.mpr
    ext w
    change T (R u x) z w = 0
    rw [move,LinearMap.mem_ker.mp hz]
    rfl
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := 𝔽) (by omega)
  obtain ⟨a,na⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero 𝔽 na
  let B : V →ₗ[𝔽] Dual 𝔽 E := {
    toFun x := φ.comp (R.flip x)
    map_add' x y := by ext u; simp
    map_smul' c x := by ext u; simp }
  let H := LinearMap.ker B
  have mem (x : V) (nx : x ≠ 0) : x ∈ H ↔ ∀ z ∈ K x, φ z = 0 := by
    rw [← (orbit x nx).1]
    constructor
    · rintro hx _ ⟨u,rfl⟩
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) u
    intro h
    apply LinearMap.mem_ker.mpr
    ext u
    exact h _ ⟨u,rfl⟩
  have out : a ∉ H := fun h => hφ ((mem a na).mp h a (LinearMap.mem_ker.mpr (diag a)))
  have stable (x : V) (hx : x ∈ H) (nx : x ≠ 0) : K x ≤ H := by
    intro y hy
    by_cases ny : y = 0
    · rw [ny]; exact H.zero_mem
    rw [mem y ny,lines x nx y ny hy]
    exact (mem x nx).mp hx
  have trans (y : V) (hy : y ∉ H) : H ⊓ K y = ⊥ := by
    apply eq_bot_iff.mpr
    rintro z ⟨hz,h⟩
    change z = 0
    by_contra ne
    exact hy (stable z hz ne (LinearMap.mem_ker.mpr ((flip z y).trans (LinearMap.mem_ker.mp h))))
  have size : finrank 𝔽 H + k = finrank 𝔽 V := by
    have e := finrank_sup_add_finrank_inf_eq H (K a)
    rw [trans a out,finrank_bot,(orbit a na).2] at e
    have := (H ⊔ K a).finrank_le
    have hi := (LinearMap.range B).finrank_le
    rw [Subspace.dual_finrank_eq,dim] at hi
    have eq := B.finrank_range_add_finrank_ker
    unfold H at *
    omega
  have outside (y : V) (hy : y ∉ H) : H ⊔ K y = ⊤ := by
    have ny : y ≠ 0 := by rintro rfl; exact hy H.zero_mem
    have e := finrank_sup_add_finrank_inf_eq H (K y)
    rw [trans y hy,finrank_bot,(orbit y ny).2,add_zero,size] at e
    exact eq_top_of_finrank_eq e
  have transport (x : V) (_ : x ∈ H) (_ : x ≠ 0) (b : V) (hb : b ∈ K a) :
      ∃ z ∈ K x, T a z = T x b := by
    rw [← (orbit a na).1] at hb
    obtain ⟨u,rfl⟩ := hb
    exact ⟨R u x,LinearMap.mem_ker.mpr (moves u x),shift u a x⟩
  have reverse (x : V) (_ : x ∈ H) (nx : x ≠ 0) (z : V) (hz : z ∈ K x) :
      ∃ b ∈ K a, T a z = T x b := by
    rw [← (orbit x nx).1] at hz
    obtain ⟨u,rfl⟩ := hz
    exact ⟨R u a,LinearMap.mem_ker.mpr (moves u a),shift u a x⟩
  let C : KernelChart T k := ⟨H,a,out,size,symm,flip,fun x nx => (orbit x nx).2,stable,
    outside,transport,reverse⟩
  exact (not_le.mpr lt) (C.cutoff pos)

end CubicBentDuals
