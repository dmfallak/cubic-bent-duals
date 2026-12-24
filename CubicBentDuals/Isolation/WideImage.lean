import CubicBentDuals.Isolation.PairedAlignment

/-!
# The common functional for an actual near-unit pair

Every minimum above half width supplies a common nonzero point in its
kernel. This statement uses only the parent pair and its third tensors.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

omit [Fintype W] in
theorem mem_polarImage (J : W ≃ₗ[𝔽] Dual 𝔽 W) (B : LinearMap.BilinForm 𝔽 W)
    (x : W) : x ∈ polarImage J B ↔ J x ∈ LinearMap.range B := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,(J.apply_symm_apply _).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,J.symm_apply_eq.mpr hy⟩

theorem wide_image (cf : Cubic f T) (cg : Cubic g U)
    (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x) (a : W) (na : a ≠ 0)
    (d : ℕ) (dim : finrank 𝔽 (LinearMap.range (T a)) = d)
    (wide : finrank 𝔽 W < 2*d)
    (ambient : ∀ v ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U v)))
    (near : pairedLoss J f g ≤ 4/2^30) :
    let L := polarImage J (T a)
    26 ≤ d ∧
    (∀ v ∈ L, v ≠ 0 → 3 * finrank 𝔽 ↥(L ⊓ LinearMap.ker (U v)) ≤ d) ∧
    ∃ c ∈ LinearMap.ker (T a), c ≠ 0 ∧
      999 * 2^d < 1000 * (univ.filter fun t : L => c ∈ polarImage J (U t)).card := by
  intro L
  have size : finrank 𝔽 L = d := (image_dim _ _).trans dim
  have large := wide_rank cf cg J js a na d dim wide ambient near
  have ev : Even (finrank 𝔽 L) := by rw [size,← dim]; exact cf.even_rank J a
  have bound (w : W) (hw : w ≠ 0) : finrank 𝔽 L ≤ finrank 𝔽 (LinearMap.range (U w)) :=
    size.le.trans (ambient w hw)
  obtain ⟨Y,D,h,loss⟩ := slice_check cf cg J js a L rfl
  have step : 1 - 2 * pairedLoss J f g ≤ rowCheck J f g a := paired_check J f g js a
  have budget := loss.trans (mul_le_mul_of_nonneg_right
    (show 2 * (1 - rowCheck J f g a) ≤ 16 / (2:ℝ)^30 by linarith only [near,step]) (by positivity))
  refine ⟨large,?_,?_⟩
  · intro v hv nv
    let t : L := ⟨v,hv⟩
    let B := restrictThird U L.subtype t
    have hi : 2 * finrank 𝔽 L ≤ 3 * finrank 𝔽 (LinearMap.range B) :=
      h.translated_growth D.chart D.proj (by omega) ev bound D.K D.symm D.b
        (budget.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
        t (fun e => nv (congrArg Subtype.val e))
    let K := (LinearMap.ker (U v)).comap L.subtype
    have sub : K ≤ LinearMap.ker B := by
      intro x hx
      apply LinearMap.mem_ker.mpr
      ext y
      change U v x y = 0
      rw [LinearMap.mem_ker.mp (show (x:W) ∈ LinearMap.ker (U v) from hx)]
      rfl
    have le := finrank_mono sub
    have eq := (equivMapOfInjective L.subtype L.subtype_injective K).finrank_eq
    unfold K at eq le
    rw [map_comap_subtype] at eq
    have := B.finrank_range_add_finrank_ker
    omega
  obtain ⟨φ,nφ,kill,dense⟩ := dominant_cell h D.chart D.proj (by omega) ev
    (by omega) bound D.K D.symm D.b budget
  let c := J.symm φ
  have eq : J c = φ := J.apply_symm_apply _
  have nc : c ≠ 0 := fun hz => nφ (eq.symm.trans (by rw [hz,map_zero]))
  have ker : c ∈ LinearMap.ker (T a) := by
    apply LinearMap.mem_ker.mpr
    ext w
    let x := J.symm (T a w)
    have mem : x ∈ L := ⟨w,rfl⟩
    have zero : φ x = 0 := kill ⟨x,mem⟩
    rw [cf.symm,← J.apply_symm_apply (T a w),js,eq]
    exact zero
  refine ⟨c,ker,nc,?_⟩
  rw [binary_card,size] at dense
  simp only [mem_polarImage,eq]
  exact dense

end CubicBentDuals
