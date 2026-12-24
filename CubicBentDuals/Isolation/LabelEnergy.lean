import CubicBentDuals.Isolation.LabelSum
import CubicBentDuals.Isolation.Rows

/-!
# Uniform squared mass from the two ranks

The actual label space may be smaller than the ambient space. The
coverage hypothesis allows omitted child coordinates and any further
coordinates in the kernel of the mixed map. Only squares are averaged
here. Adding child translations to a signed check could alter its signs.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Λ : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
  [AddCommGroup Λ] [Module 𝔽 Λ] [Fintype Λ]

theorem chi_sq (a : 𝔽) : chi a ^ 2 = 1 := by unfold chi; split <;> decide

theorem orthogonal_sum (J : V ≃ₗ[𝔽] Dual 𝔽 V) (t : V) :
    ∑ v, chi (J v t) = if t = 0 then (Fintype.card V:ℤ) else 0 := by
  by_cases h : t = 0
  · simp [h,chi]
  obtain ⟨w,hw⟩ : ∃ w, J w t ≠ 0 := by
    by_contra! hz
    exact h ((Module.forall_dual_apply_eq_zero_iff 𝔽 t).mp fun f =>
      by simpa only [J.apply_symm_apply] using hz (J.symm f))
  have e := Equiv.sum_comp (Equiv.addLeft w) (fun v => chi (J v t))
  simp only [Equiv.coe_addLeft, map_add, LinearMap.add_apply, chi_add, ← mul_sum,
    show chi (J w t) = -1 by simp [chi,hw]] at e
  rw [ite_eq_right h]
  linarith

omit [FiniteDimensional 𝔽 W] in
theorem label_norm (i : V →ₗ[𝔽] W) (Q : W → 𝔽) (J : V ≃ₗ[𝔽] Dual 𝔽 V) (y : W) :
    ∑ v, labelSum i Q (J v) y ^ 2 = (Fintype.card V:ℤ)^2 := by
  let f (x : V) := Q (y+i x)
  let b (v x : V) := chi (f x + J v x)
  have orth (x z : V) : ∑ v, b v x * b v z =
      if x = z then (Fintype.card V:ℤ) else 0 := by
    have eq (v : V) : b v x * b v z = chi (f x + f z) * chi (J v (x+z)) := by
      unfold b
      rw [← chi_add, ← chi_add, map_add, add_add_add_comm]
    simp_rw [eq]
    rw [← mul_sum, orthogonal_sum J]
    by_cases h : x = z
    · subst x; simp [ZModModule.add_self, chi]
    have hz : x+z ≠ 0 := fun h₁ => h (add_right_cancel (h₁.trans (ZModModule.add_self z).symm))
    simp [h,hz]
  change ∑ v, (∑ x, b v x)^2 = _
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  have row (x : V) : ∑ v, ∑ z, b v x * b v z = (Fintype.card V:ℤ) := by
    rw [sum_comm]
    simp [orth]
  simp_rw [row]
  simp

variable (U : LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W) (j : Λ →ₗ[𝔽] W)
  (Q : W → 𝔽) (J : V ≃ₗ[𝔽] Dual 𝔽 V)
  (quad : ∀ a b, Q (a+b) = Q a + Q b + Q 0 + U a b)
  (symm : ∀ a b, U a b = U b a)
  (cover : ∀ z, ∃ l t, mixed U i z = mixed U i (j l + i t))
include quad symm cover

omit symm in
theorem equal_columns (v w : V) (diff : J (w-v) ∈ ((LinearMap.ker U).comap i).dualAnnihilator) :
    ∑ l, labelSum i Q (J w) (j l)^2 = ∑ l, labelSum i Q (J v) (j l)^2 := by
  rw [← mixed_range] at diff
  obtain ⟨z,hz⟩ := diff
  obtain ⟨a,t,ha⟩ := cover z
  have e (l : Λ) : labelSum i Q (J w) (j (l+a))^2 = labelSum i Q (J v) (j l)^2 := by
    have h := move_both U i Q quad (J v) (j l) (j a + i t)
    rw [← ha, hz, map_sub, add_sub_cancel, ← add_assoc, ← map_add, move_child] at h
    have h₂ := congrArg (· ^ 2) h
    simp only [mul_pow, chi_sq, one_mul] at h₂
    exact h₂
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun l => labelSum i Q (J w) (j l)^2)]
  exact sum_congr rfl fun l _ => e l


/-- The frequency support and energy hypotheses of exclusion, with
the actual label distribution. -/
theorem label_energy :
    ∃ S : Finset V, Parallel J S ((LinearMap.ker U).comap i) ∧
      ∀ w, ∑ l, ((labelSum i Q (J w) (j l):ℝ) / Fintype.card V)^2 =
        Fintype.card Λ * uniform S w := by
  let D := ((LinearMap.ker U).comap i).dualAnnihilator
  let B (w : V) (l : Λ) := labelSum i Q (J w) (j l)
  obtain ⟨v,hv⟩ : ∃ v, labelSum i Q (J v) 0 ≠ 0 := by
    by_contra! h
    have norm := label_norm i Q J 0
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at norm
    exact (by positivity : (Fintype.card V:ℤ)^2 ≠ 0) norm.symm
  let S := univ.filter (fun w => J (w-v) ∈ D)
  have mem (w : V) : w ∈ S ↔ J (w-v) ∈ D := by simp [S]
  have size : S.card = 2^finrank 𝔽 D := by
    let _ : Fintype (Dual 𝔽 V) := Fintype.ofEquiv V J.toEquiv
    let e := (Equiv.subRight v).trans J.toEquiv
    have eq : S.image e = univ.filter (fun φ => φ ∈ D) := by
      ext φ
      rw [mem_image, mem_filter, and_iff_right (mem_univ _)]
      constructor
      · rintro ⟨w,h,rfl⟩
        exact (mem w).mp h
      · obtain ⟨w,rfl⟩ := e.surjective φ
        exact fun h => ⟨w, (mem w).mpr h, rfl⟩
    rw [← card_image_of_injective S e.injective, eq, ← binary_card D, Fintype.card_subtype]
  have sp : (0:ℤ) < S.card := by rw [size]; positivity
  refine ⟨S, ⟨size,?_⟩, ?_⟩
  · intro x hx y hy
    have diff := D.sub_mem ((mem x).mp hx) ((mem y).mp hy)
    rw [← map_sub, sub_sub_sub_cancel_right] at diff
    exact diff
  have outside (w : V) (hn : w ∉ S) (l : Λ) : B w l = 0 := by
    by_contra bad
    have e := (allowed_frequencies U i Q quad symm (J v) 0 hv (J w)).mp ⟨j l,bad⟩
    apply hn
    rw [mem, map_sub, sub_eq_add_neg, show -J v = J v from
      neg_eq_of_add_eq_zero_left (ZModModule.add_self _)]
    exact e
  let E (w : V) := ∑ l, B w l^2
  have inside (w : V) (hw : w ∈ S) : E w = E v :=
    equal_columns U i j Q J quad cover v w ((mem w).mp hw)
  have total : (S.card:ℤ) * E v = Fintype.card Λ * (Fintype.card V:ℤ)^2 := by
    calc
      _ = ∑ w ∈ S, E w := by rw [sum_eq_card_nsmul inside, nsmul_eq_mul]
      _ = ∑ w, E w := sum_subset (subset_univ _) (fun w _ hn => by simp [E, outside w hn])
      _ = _ := by
        unfold E B
        rw [sum_comm]
        simp_rw [label_norm i Q J]
        rw [sum_const, card_univ, nsmul_eq_mul]
  intro w
  change ∑ l, ((B w l:ℝ) / Fintype.card V)^2 = _
  unfold uniform
  split
  · rename_i hw
    rw [← inside w hw] at total
    have h : (S.card:ℝ) * (∑ l, (B w l:ℝ)^2) =
        Fintype.card Λ * (Fintype.card V:ℝ)^2 := by exact_mod_cast total
    simp only [div_pow, ← sum_div]
    have pos : (0:ℝ) < S.card := by exact_mod_cast sp
    field_simp
    linarith
  · rename_i hn
    simp [outside w hn]

end CubicBentDuals
