import CubicBentDuals.Isolation.WidthVariance

/-!
# Counting the solutions inside and outside a subspace
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Width
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}
  {d k : ℕ}

variable (J : W ≃ₗ[𝔽] Dual 𝔽 W)

noncomputable def hit (J : W ≃ₗ[𝔽] Dual 𝔽 W) (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W)
    (c t w : W) : ℝ := if U t w = J c then 1 else 0

theorem row (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (c t : W) :
    ∑ w, hit J U c t w = Fintype.card W * uniform (images J U t) c := by
  rw [weighted,mem_polarImage]
  split
  · next h =>
    obtain ⟨y,hy⟩ := h
    have e (w : W) : hit J U c t (w+y) = if w ∈ LinearMap.ker (U t) then 1 else 0 := by
      simp [hit,map_add,hy,LinearMap.mem_ker]
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    simp only [Equiv.coe_addRight,e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change ((pts _).card:ℝ) = _
    rw [size_pts,Nat.cast_pow,Nat.cast_ofNat,u]
  · next h =>
    exact sum_eq_zero fun w _ => ite_eq_right (fun e => h ⟨w,e⟩)

theorem inner (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (c t : W) (L : Submodule 𝔽 W) :
    ∑ w ∈ pts L, hit J U c t w ≤ (2:ℝ)^finrank 𝔽 ↥(L ⊓ LinearMap.ker (U t)) := by
  let A := (pts L).filter fun w => U t w = J c
  let H := L ⊓ LinearMap.ker (U t)
  have le : A.card ≤ (pts H).card := by
    by_cases ne : A.Nonempty
    · obtain ⟨y,hy⟩ := ne
      obtain ⟨my,ey⟩ := mem_filter.mp hy
      apply card_le_card_of_injOn (fun w => w-y) _ (fun _ _ _ _ e => sub_left_inj.mp e)
      intro w hw
      obtain ⟨mw,ew⟩ := mem_filter.mp hw
      exact (mem_pts _ _).mpr ⟨L.sub_mem ((mem_pts _ _).mp mw) ((mem_pts _ _).mp my),
        LinearMap.mem_ker.mpr (by rw [map_sub,ew,ey,sub_self])⟩
    simp [not_nonempty_iff_eq_empty.mp ne]
  rw [size_pts] at le
  unfold hit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast le

theorem outside (cg : Cubic g U) (c : W) (L : Submodule 𝔽 W) :
    (∑ t ∈ pts L, ((∑ w, hit J U c t w) + ∑ w ∈ (pts L)ᶜ, hit J U c t w)) ≤
      Fintype.card W * load univ (images J U) c := by
  rw [sum_add_distrib,sum_comm (s := pts L) (t := (pts L)ᶜ)]
  have h (w : W) : ∑ t ∈ pts L, hit J U c t w ≤ ∑ t, hit J U c w t := by
    simp_rw [show ∀ t, hit J U c t w = hit J U c w t by intro t; unfold hit; rw [cg.flip]]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
      unfold hit; split <;> norm_num)
  refine (add_le_add le_rfl (sum_le_sum (fun w _ => h w))).trans ?_
  rw [sum_add_sum_compl]
  simp_rw [row]
  rw [← mul_sum,load]

theorem fits (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (dim : d + k = finrank 𝔽 W) (a t : W) (mt : t ∈ minima U d)
    (rank : 3 * finrank 𝔽 ↥(polarImage J (T a) ⊓ LinearMap.ker (U t)) ≤ d)
    (full : k ≤ finrank 𝔽 ↥(polarImage J (T a) ⊓ LinearMap.ker (U t))) :
    3*k ≤ d ∧ a ∈ polarImage J (U t) := by
  have size : finrank 𝔽 (LinearMap.ker (U t)) = k := by
    have := (U t).finrank_range_add_finrank_ker
    have := ((mem_minima U d t).mp mt).2
    omega
  have eq := eq_of_le_of_finrank_le (inf_le_right :
    polarImage J (T a) ⊓ LinearMap.ker (U t) ≤ LinearMap.ker (U t)) (size.le.trans full)
  refine ⟨by omega,(annihilator J cg t a).mpr ?_⟩
  rw [mem_dualAnnihilator]
  intro y hy
  have mem : y ∈ polarImage J (T a) := (show y ∈
      polarImage J (T a) ⊓ LinearMap.ker (U t) from eq.symm ▸ hy).1
  rw [js]
  have e := (annihilator J cf a y).mp mem
  rw [mem_dualAnnihilator] at e
  exact e a (LinearMap.mem_ker.mpr (cf.diag a))

noncomputable def edge (J : W ≃ₗ[𝔽] Dual 𝔽 W) (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W)
    (d k : ℕ) (a t : W) : ℝ :=
  if t ∈ minima U d ∧ 3*k ≤ d ∧ a ∈ polarImage J (U t) then 1 else 0

noncomputable def good (J : W ≃ₗ[𝔽] Dual 𝔽 W) (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W)
    (d : ℕ) (c t : W) : ℝ :=
  if t ∈ minima U d ∧ c ∈ polarImage J (U t) then 1 else 0

theorem row_capacity (cf : Cubic f T) (cg : Cubic g U) (js : ∀ x y, J x y = J y x)
    (dim : d + k = finrank 𝔽 W) (a c t : W)
    (rank : t ≠ 0 → 3 * finrank 𝔽 ↥(polarImage J (T a) ⊓ LinearMap.ker (U t)) ≤ d) :
    3 * 2^k * good J U d c t ≤
      2 * ((∑ w, hit J U c t w) + ∑ w ∈ (images J T a)ᶜ, hit J U c t w) +
      2^k * edge J U d k a t := by
  let L := polarImage J (T a)
  have nonneg (w : W) : 0 ≤ hit J U c t w := by unfold hit; split <;> norm_num
  have out := sum_nonneg (s := (images J T a)ᶜ) (fun w _ => nonneg w)
  unfold good edge
  split
  · next h =>
    obtain ⟨mt,mc⟩ := h
    obtain ⟨nt,rt⟩ := (mem_minima U d t).mp mt
    have e : ∑ w, hit J U c t w = (2:ℝ)^k := by
      rw [row,weighted,ite_eq_left mc,u]
      have := (U t).finrank_range_add_finrank_ker
      congr 1
      omega
    rw [e]
    split
    · linarith only [out]
    · next bad =>
      have lt : finrank 𝔽 ↥(L ⊓ LinearMap.ker (U t)) < k :=
        lt_of_not_ge (fun ge => bad ⟨mt,fits J cf cg js dim a t mt (rank nt) ge⟩)
      have p := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) lt
      rw [pow_succ] at p
      have add := sum_add_sum_compl (images J T a) (hit J U c t)
      change (∑ w ∈ images J T a, hit J U c t w) + _ = _ at add
      have bound : ∑ w ∈ images J T a, hit J U c t w ≤
          (2:ℝ)^finrank 𝔽 ↥(L ⊓ LinearMap.ker (U t)) := inner J U c t L
      linarith only [add,p,e,bound]
  · have lo := sum_nonneg (s := univ) (fun w _ => nonneg w)
    rw [mul_zero]
    split <;> positivity

end Width
end CubicBentDuals
