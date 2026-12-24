import CubicBentDuals.LabelRank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# The boundary in the signed label argument

Count disjoint nonzero images directly. This avoids importing a
Pfaffian theorem. All ranks here are ranks of linear maps over F₂.
-/

namespace CubicBentDuals
open Module Submodule Finset

local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
  [FiniteDimensional 𝔽 W]

theorem binary_card (V : Type*) [AddCommGroup V] [Module 𝔽 V] [Fintype V] :
    Fintype.card V = 2 ^ finrank 𝔽 V := by
  rw [Module.card_eq_pow_finrank (K := 𝔽), ZMod.card]

theorem ranges_disjoint (P Q : V →ₗ[𝔽] W) (r : ℕ)
    (hp : finrank 𝔽 (LinearMap.range P) ≤ r)
    (hq : finrank 𝔽 (LinearMap.range Q) ≤ r)
    (h : 2*r ≤ finrank 𝔽 (LinearMap.range (P+Q))) :
    Disjoint (LinearMap.range P) (LinearMap.range Q) := by
  have hd := finrank_sup_add_finrank_inf_eq (LinearMap.range P) (LinearMap.range Q)
  rw [LabelRank.full_sum P Q r hp hq h] at h
  rw [disjoint_iff]
  exact eq_of_le_of_finrank_le bot_le (by rw [finrank_bot]; omega) |>.symm

/-- Count the nonzero vectors only, since all images contain zero. -/
theorem pack {ι : Type*} (A : Finset ι) (S : ι → Submodule 𝔽 W)
    (T : Submodule 𝔽 W) (r : ℕ)
    (dim : ∀ i ∈ A, finrank 𝔽 (S i) = r)
    (sub : ∀ i ∈ A, S i ≤ T)
    (disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (S i) (S j)) :
    A.card * (2^r-1) ≤ 2^finrank 𝔽 T - 1 := by
  classical
  have : Finite W := Module.finite_of_finite 𝔽
  let _ : Fintype W := Fintype.ofFinite W
  let points (U : Submodule 𝔽 W) := (univ.filter fun w => w ∈ U).erase 0
  have size (U : Submodule 𝔽 W) : (points U).card = 2^finrank 𝔽 U - 1 := by
    have eq : (univ.filter fun w => w ∈ U).card = Fintype.card U := by
      rw [Fintype.card_subtype]
    unfold points
    rw [card_erase_of_mem (by simp), eq, binary_card]
  have pair : (A : Set ι).PairwiseDisjoint (fun i => points (S i)) := by
    intro i hi j hj h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [points, mem_erase, mem_filter, mem_univ, true_and] at hx hy
    exact hx.1 (Submodule.disjoint_def.mp (disj i hi j hj h) x hx.2 hy.2)
  have inc : A.biUnion (fun i => points (S i)) ⊆ points T := by
    intro x hx
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
    simp only [points, mem_erase, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨h.1, sub i hi h.2⟩
  have b := Finset.card_le_card inc
  rw [card_biUnion pair, size, sum_congr rfl
    (show ∀ i ∈ A, (points (S i)).card = 2^r-1 from fun i hi => by rw [size, dim i hi]),
    sum_const, smul_eq_mul] at b
  exact b

variable {G : Type*} [AddCommGroup G] [Module 𝔽 G] [Fintype G]

/-- If equal-rank remainders have a dense set of indices and attain
the upper rank bound at all their nonzero sums, then m ≤ r. -/
theorem dense_le (A : Finset G) (P B : G → V →ₗ[𝔽] W) (r : ℕ)
    (hr : 2 ≤ r) (dense : 3 * Fintype.card G < 4 * A.card)
    (small : ∀ v ∈ A, finrank 𝔽 (LinearMap.range (P v)) = r)
    (lower : ∀ s ≠ 0, 2*r ≤ finrank 𝔽 (LinearMap.range (B s)))
    (pair : ∀ v ∈ A, ∀ s, v + s ∈ A → B s = P v + P (v+s)) :
    finrank 𝔽 G ≤ r := by
  by_contra! h
  have big : 2*2^r ≤ Fintype.card G := by
    rw [binary_card, mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  have huge : 4 ≤ 2^r := Nat.pow_le_pow_right (n := 2) (by decide) hr
  have ex : ∃ t : G, t ≠ 0 := by
    by_contra! h0
    have : Subsingleton G := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨t, ht⟩ := ex
  have large (s : G) (hs : s ≠ 0) : finrank 𝔽 (LinearMap.range (B s)) = 2*r := by
    obtain ⟨v,hv,hw,_⟩ := LabelRank.square A dense s s
    apply le_antisymm _ (lower s hs)
    rw [pair v hv s hw]
    have := finrank_mono (LinearMap.range_add_le (P v) (P (v+s)))
    have := finrank_sup_add_finrank_inf_eq (LinearMap.range (P v)) (LinearMap.range (P (v+s)))
    rw [small v hv, small _ hw] at this
    omega
  have p (v w : G) (hv : v ∈ A) (hw : w ∈ A) (hne : v ≠ w) :
      v+w ≠ 0 ∧ B (v+w) = P v + P w := by
    have e : v+(v+w) = w := by rw [← add_assoc, ZModModule.add_self, zero_add]
    exact ⟨fun hz => hne (by simpa [hz] using e), by rw [pair v hv _ (by rwa [e]), e]⟩
  have disj (v : G) (hv : v ∈ A) (w : G) (hw : w ∈ A) (hne : v ≠ w) :
      Disjoint (LinearMap.range (P v)) (LinearMap.range (P w)) := by
    obtain ⟨hn, eq⟩ := p v w hv hw hne
    exact ranges_disjoint _ _ r (small v hv).le (small w hw).le (by rw [← eq]; exact lower _ hn)
  have inside (v : G) (hv : v ∈ A) : LinearMap.range (P v) ≤ LinearMap.range (B t) := by
    obtain ⟨w,hw,hn⟩ : ∃ w ∈ A, w ≠ v := by
      by_contra! hh
      have : A ⊆ {v} := fun u hu => mem_singleton.mpr (hh u hu)
      have z := Finset.card_le_card this
      rw [card_singleton] at z
      omega
    obtain ⟨hs,eq⟩ := p v w hv hw (Ne.symm hn)
    rw [LabelRank.common_image A P B r dense (fun i hi => (small i hi).le)
      large pair t (v+w) ht hs, eq, LabelRank.full_sum _ _ r (small v hv).le
        (small w hw).le (by rw [← eq]; exact lower _ hs)]
    exact le_sup_left
  have count := pack A (fun v => LinearMap.range (P v)) (LinearMap.range (B t))
    r small inside disj
  rw [large t ht, two_mul, pow_add] at count
  have extra : 2^r + 1 < A.card := by omega
  have cost := Nat.mul_lt_mul_of_pos_right extra (show 0 < 2^r-1 by omega)
  have eq : (2^r+1)*(2^r-1) = 2^r*2^r-1 := by
    rw [Nat.mul_sub, mul_one, add_mul, one_mul]
    omega
  omega

end CubicBentDuals
