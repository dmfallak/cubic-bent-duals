import CubicBentDuals.Isolation.Cubes
import CubicBentDuals.Isolation.LabelEnergy

/-!
# Positive products of two rows

A near-maximal signed score puts almost all the energy of *each* row on
positive products. For a quadratic sign on an affine support, this counts
points. The two supports need not have the same size or magnitude a priori.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]

/-- From any nonzero base, the support is a translate of H and relative
signs are quadratic with polar C. The zero function is allowed. -/
def SignedFlat (H : Submodule 𝔽 W) (C : LinearMap.BilinForm 𝔽 H) (f : W → ℝ) : Prop :=
  ∀ p, f p ≠ 0 → (∀ s, f (p+s) ≠ 0 ↔ s ∈ H) ∧
    ∃ q : H → 𝔽, Polar q C ∧ ∀ s : H, f (p+s) = (chi (q s) : ℝ) * f p

variable [Fintype W]

theorem translate_count (H : Submodule 𝔽 W) (T : Finset W) (p : W)
    (sub : ∀ w ∈ T, w-p ∈ H) :
    (univ.filter fun s : H => p+s ∈ T).card = T.card := by
  refine card_bij (fun (s : H) _ => p+s) (fun _ h => (mem_filter.mp h).2) ?_ ?_
  · exact fun _ _ _ _ h => Subtype.ext (add_left_cancel h)
  · intro w hw
    refine ⟨⟨w-p,sub w hw⟩, ?_, add_sub_cancel _ _⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa using hw⟩

theorem SignedFlat.count {H : Submodule 𝔽 W} {C : LinearMap.BilinForm 𝔽 H} {f : W → ℝ}
    (h : SignedFlat H C f) (T : Finset W) (sub : ∀ w ∈ T, f w ≠ 0)
    (mass : 98 * ∑ w, f w ^ 2 < 100 * ∑ w ∈ T, f w ^ 2) :
    98 * Fintype.card H < 100 * T.card := by
  have ne : T.Nonempty := by
    by_contra! empty
    rw [empty, sum_empty, mul_zero] at mass
    exact (not_lt_of_ge (by positivity)) mass
  obtain ⟨p,hp⟩ := ne
  obtain ⟨coset,q,_,law⟩ := h p (sub p hp)
  have diff (w : W) (hw : f w ≠ 0) : w-p ∈ H := (coset _).mp (by simpa using hw)
  have uniform (S : Finset W) (hs : ∀ w ∈ S, f w ≠ 0) :
      ∑ w ∈ S, f w ^ 2 = S.card * f p ^ 2 := by
    rw [← nsmul_eq_mul]
    apply sum_eq_card_nsmul
    intro w hw
    have a := law ⟨w-p,diff w (hs w hw)⟩
    simp only [add_sub_cancel] at a
    rw [a, mul_pow, ← Int.cast_pow, chi_sq, Int.cast_one, one_mul]
  let S := univ.filter fun w => f w ≠ 0
  have size : Fintype.card H = S.card := by
    have e := translate_count H S p (fun w hw => diff w (mem_filter.mp hw).2)
    simpa [S, coset] using e
  have all : ∑ w ∈ S, f w ^ 2 = ∑ w, f w ^ 2 :=
    sum_filter_of_ne (fun _ _ hn => by contrapose! hn; simp [hn])
  rw [← all, uniform S (fun _ hw => (mem_filter.mp hw).2), uniform T sub, ← size,
    ← mul_assoc, ← mul_assoc] at mass
  exact_mod_cast lt_of_mul_lt_mul_right mass (sq_nonneg _)

omit [AddCommGroup W] [Module 𝔽 W] in
theorem positive_products (f g : W → ℝ) (σ : Equiv.Perm W)
    (good : 99/100 * ∑ w, f w ^ 2 < ∑ w, f w * g (σ w))
    (rev : ∑ w, g w ^ 2 ≤ ∑ w, f w ^ 2) :
    ∃ T : Finset W, (∀ w ∈ T, 0 < f w * g (σ w)) ∧
      98 * ∑ w, f w ^ 2 < 100 * ∑ w ∈ T, f w ^ 2 ∧
      98 * ∑ w, g w ^ 2 < 100 * ∑ w ∈ T.map σ.toEmbedding, g w ^ 2 := by
  let T := univ.filter fun w => 0 < f w * g (σ w)
  refine ⟨T,fun _ h => (mem_filter.mp h).2,?_⟩
  have bound : 2 * ∑ w, f w * g (σ w) ≤
      (∑ w ∈ T, f w ^ 2) + ∑ w ∈ T.map σ.toEmbedding, g w ^ 2 := by
    rw [mul_sum, sum_map]
    unfold T
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro w _
    simp only [Equiv.toEmbedding_apply]
    split <;> nlinarith [sq_nonneg (f w - g (σ w))]
  have le (a : W → ℝ) (S : Finset W) : ∑ w ∈ S, a w ^ 2 ≤ ∑ w, a w ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  constructor
  · linarith only [good,rev,bound,le g (T.map σ.toEmbedding)]
  · linarith only [good,rev,bound,le f T]

end CubicBentDuals
