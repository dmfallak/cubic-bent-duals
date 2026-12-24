import CubicBentDuals.Isolation.PencilParity

/-!
# The dimension cutoff on an invariant complement

Work entirely over the binary field. A hyperplane over the recovered
scalar algebra is used only through two properties of the contraction
kernels. No construction of the extension field is needed.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

structure KernelChart (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V) (k : ℕ) where
  H : Submodule 𝔽 V
  a : V
  out : a ∉ H
  dim : finrank 𝔽 H + k = finrank 𝔽 V
  symm : ∀ u v w, T u v w = T u w v
  flip : ∀ u v, T u v = T v u
  nullity : ∀ x ≠ 0, finrank 𝔽 (LinearMap.ker (T x)) = k
  inside : ∀ x ∈ H, x ≠ 0 → LinearMap.ker (T x) ≤ H
  outside : ∀ y ∉ H, H ⊔ LinearMap.ker (T y) = ⊤
  transport : ∀ x ∈ H, x ≠ 0 → ∀ b ∈ LinearMap.ker (T a),
    ∃ z ∈ LinearMap.ker (T x), T a z = T x b
  reverse : ∀ x ∈ H, x ≠ 0 → ∀ z ∈ LinearMap.ker (T x),
    ∃ b ∈ LinearMap.ker (T a), T a z = T x b

namespace KernelChart
variable {T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V} {k : ℕ} (C : KernelChart T k)

/-- A vector orthogonal to H under T_x is in H. Otherwise its own kernel
completes H to the entire space and makes the vector radical for T_x. -/
theorem orth (x : V) (hx : x ∈ C.H) (ne : x ≠ 0) :
    (T x).orthogonal C.H ≤ C.H := by
  intro y hy
  by_contra out
  apply out
  apply C.inside x hx ne
  apply LinearMap.mem_ker.mpr
  ext w
  obtain ⟨v,hv,z,hz,rfl⟩ := mem_sup.mp
    (show w ∈ C.H ⊔ LinearMap.ker (T y) by rw [C.outside y out]; trivial)
  rw [map_add,C.symm x y v,LinearMap.BilinForm.mem_orthogonal_iff.mp hy v hv,
    C.flip x y,C.symm y x z,LinearMap.mem_ker.mp hz,zero_add]
  rfl

theorem injective : Function.Injective ((T C.a).restrict C.H) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have z := LinearMap.mem_ker.mp hx
  have e : T C.a x = 0 := by
    ext w
    obtain ⟨v,hv,b,hb,rfl⟩ := mem_sup.mp
      (show w ∈ C.H ⊔ LinearMap.ker (T C.a) by rw [C.outside _ C.out]; trivial)
    have eq : T C.a x v = 0 := LinearMap.congr_fun z ⟨v,hv⟩
    rw [map_add,eq,C.symm C.a _ b,LinearMap.mem_ker.mp hb,zero_add]
    rfl
  change x = 0
  by_contra ne
  apply C.out
  apply C.inside x x.property (by exact_mod_cast ne)
  exact LinearMap.mem_ker.mpr ((C.flip _ _).trans e)

variable [FiniteDimensional 𝔽 V]

theorem null (x : C.H) (ne : (x:V) ≠ 0)
    (P : Module.End 𝔽 C.H) (eq : ∀ y z : C.H, T C.a (P y) z = T x y z) :
    finrank 𝔽 (LinearMap.ker P) = 2*k := by
  have ker : LinearMap.ker P = ((T x).orthogonal C.H).comap C.H.subtype := by
    ext y
    rw [LinearMap.mem_ker,mem_comap,LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h v hv
      change T x v y = 0
      rw [C.symm,← eq y ⟨v,hv⟩,h]
      simp
    intro h
    apply C.injective
    rw [map_zero]
    ext v
    change T C.a (P y) v = 0
    rw [eq,C.symm]
    exact h v v.property
  have dim := (equivMapOfInjective C.H.subtype C.H.subtype_injective (LinearMap.ker P)).finrank_eq
  rw [ker,map_comap_subtype,inf_eq_right.mpr (C.orth x x.property ne)] at dim
  have rank := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := T x) C.H
  rw [inf_eq_right.mpr (C.inside x x.property ne),C.nullity x ne] at rank
  rw [ker,dim]
  have := C.dim
  omega

omit [FiniteDimensional 𝔽 V] in
theorem direct (x : C.H) (ne : (x:V) ≠ 0)
    (P : Module.End 𝔽 C.H) (eq : ∀ y z : C.H, T C.a (P y) z = T x y z) :
    Disjoint (LinearMap.range P) (LinearMap.ker P) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨y,rfl⟩ hy
  have vanish (v : C.H) : T x (P y) v = 0 := by
    rw [← eq,LinearMap.mem_ker.mp hy]
    simp
  have rad : (P y : V) ∈ LinearMap.ker (T x) := by
    apply LinearMap.mem_ker.mpr
    ext w
    obtain ⟨v,hv,b,hb,rfl⟩ := mem_sup.mp
      (show w ∈ C.H ⊔ LinearMap.ker (T C.a) by rw [C.outside _ C.out]; trivial)
    obtain ⟨z,hz,matchZ⟩ := C.transport x x.property ne b hb
    let s : C.H := ⟨z,C.inside x x.property ne hz⟩
    have e : T x (P y) b = 0 := by
      rw [C.symm,← matchZ,C.symm]
      change T C.a (P y) s = 0
      rw [eq,C.symm]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hz) y
    rw [map_add,vanish ⟨v,hv⟩,e,add_zero]
    rfl
  obtain ⟨b,hb,matchB⟩ := C.reverse x x.property ne _ rad
  have mem : (y:V) + b ∈ (T x).orthogonal C.H := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    rw [C.symm,map_add,LinearMap.add_apply,← matchB,eq y ⟨v,hv⟩,ZModModule.add_self]
  have inside : b ∈ C.H := (C.H.add_mem_iff_right y.property).mp (C.orth x x.property ne mem)
  have bot : b = 0 := by
    by_contra nz
    apply C.out
    exact C.inside b inside nz (LinearMap.mem_ker.mpr ((C.flip _ _).trans (LinearMap.mem_ker.mp hb)))
  apply C.injective
  ext v
  rw [map_zero]
  change T C.a (P y) v = 0
  rw [matchB,bot,map_zero]
  rfl

include C in
theorem cutoff (pos : 0 < k) : finrank 𝔽 V ≤ 3*k := by
  by_contra! lt
  have dim := C.dim
  let J := LinearEquiv.ofInjectiveOfFinrankEq ((T C.a).restrict C.H) C.injective
    Subspace.dual_finrank_eq.symm
  let P : C.H →ₗ[𝔽] Module.End 𝔽 C.H := {
    toFun x := J.symm.toLinearMap.comp ((T x).restrict C.H)
    map_add' x y := by apply LinearMap.ext; intro z; apply J.injective; ext v; simp
    map_smul' c x := by apply LinearMap.ext; intro z; apply J.injective; ext v; simp }
  have eq (x y z : C.H) : T C.a (P x y) z = T x y z := by
    change J (J.symm _) z = _
    rw [J.apply_symm_apply]
    rfl
  have : Finite C.H := Module.finite_of_finite 𝔽
  let _ := Fintype.ofFinite C.H
  apply pencil_parity P (finrank 𝔽 C.H-2*k) (by omega) (by omega)
  · intro x hx
    have := C.null x (by exact_mod_cast hx) (P x) (eq x)
    have := (P x).finrank_range_add_finrank_ker
    omega
  · exact fun x hx => C.direct x (by exact_mod_cast hx) (P x) (eq x)

end KernelChart
end CubicBentDuals
