import Mathlib.Tactic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Signed label fibers and the common quotient

Selected implications in LABEL-RANK.md and UNIT-ISOLATION.md. In the
common-image argument we coordinatize the affine support by a group G.
A parallelogram in the dense set compares any two nonzero sums.
-/

namespace CubicBentDuals.LabelRank

open Module Submodule Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A dense set contains a parallelogram of any given shape. -/
theorem square (A : Finset G) (dense : 3 * Fintype.card G < 4 * A.card) (s t : G) :
    ∃ v ∈ A, v + s ∈ A ∧ v + t ∈ A ∧ v + s + t ∈ A := by
  classical
  let f (v : G) : ℕ := if v ∈ A then 1 else 0
  have mass : ∑ v, f v = A.card := by simp [f]
  have shift (w : G) : ∑ v, f (v + w) = A.card :=
    (Equiv.sum_comp (Equiv.addRight w) f).trans mass
  by_contra! bad
  have bound : ∑ v, (f v + f (v+s) + f (v+t) + f (v+(s+t))) ≤ ∑ _ : G, 3 := by
    apply sum_le_sum
    intro v _
    have h := bad v
    simp only [f, ← add_assoc]
    split_ifs <;> first | decide | grind
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, mass, shift, shift, shift] at bound
  simp only [sum_const, card_univ, smul_eq_mul] at bound
  omega

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Equality of the rank bound forces the sum to use the whole sum of images. -/
theorem full_sum (P Q : V →ₗ[K] W) (r : ℕ)
    (hp : finrank K (LinearMap.range P) ≤ r)
    (hq : finrank K (LinearMap.range Q) ≤ r)
    (h : 2*r ≤ finrank K (LinearMap.range (P+Q))) :
    LinearMap.range (P+Q) = LinearMap.range P ⊔ LinearMap.range Q := by
  apply eq_of_le_of_finrank_le (LinearMap.range_add_le P Q)
  have := finrank_sup_add_finrank_inf_eq (LinearMap.range P) (LinearMap.range Q)
  omega

/-- A dense family of rank-r remainders whose differences attain rank 2r
forces a *single* image for the entire punctured parameter space. -/
theorem common_image (A : Finset G) (P B : G → V →ₗ[K] W) (r : ℕ)
    (dense : 3 * Fintype.card G < 4 * A.card)
    (small : ∀ v ∈ A, finrank K (LinearMap.range (P v)) ≤ r)
    (large : ∀ s ≠ 0, finrank K (LinearMap.range (B s)) = 2*r)
    (pair : ∀ v ∈ A, ∀ s, v + s ∈ A → B s = P v + P (v+s))
    (s t : G) (hs : s ≠ 0) (ht : t ≠ 0) :
    LinearMap.range (B s) = LinearMap.range (B t) := by
  obtain ⟨v, h, hx, hy, hxy⟩ := square A dense s t
  have spans (u a : G) (hu : u ∈ A) (ha : a ≠ 0) (hua : u+a ∈ A) :
      LinearMap.range (B a) = LinearMap.range (P u) ⊔ LinearMap.range (P (u+a)) := by
    rw [pair u hu a hua]
    apply full_sum _ _ r (small u hu) (small _ hua)
    rw [← pair u hu a hua, large a ha]
  apply eq_of_le_of_finrank_le _ (by rw [large s hs, large t ht])
  rw [spans v s h hs hx]
  apply sup_le
  · rw [spans v t h ht hy]
    exact le_sup_left
  · rw [spans (v+s) t hx ht hxy]
    exact le_sup_left

/-- Bound the rank cost of restoring missing coordinates to a restriction. -/
theorem restore [FiniteDimensional K V] (F : LinearMap.BilinForm K V)
    (H : Submodule K V) :
    finrank K (LinearMap.range F) + 2*finrank K H ≤
      finrank K (LinearMap.range (F.restrict H)) + 2*finrank K V := by
  let D := (LinearMap.ker (F.restrict H)).map H.subtype
  have rh : H ≤ F.orthogonal D := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨u, hu, rfl⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hu) ⟨x, hx⟩
  have h₁ := finrank_mono rh
  have h₂ := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := F) D
  have h₃ := finrank_mono (inf_le_right (a := D) (b := LinearMap.ker F))
  have h₄ := F.finrank_range_add_finrank_ker
  have h₅ := (F.restrict H).finrank_range_add_finrank_ker
  have h₆ : finrank K D = finrank K (LinearMap.ker (F.restrict H)) := by
    unfold D
    rw [finrank_map_subtype_eq]
  omega

/-- If the least rank with a free ambient argument is no more than half
the residual width, there was no isotropic removal. -/
theorem squeeze (d e k m r h : ℕ) (size : d = e + 2*k) (fiber : m = r+h)
    (half : 2*m ≤ e) (ambient : d ≤ 2*r+2*h) :
    k = 0 ∧ d = e ∧ 2*m = e := by omega

/-- A quadratic shear cannot hide a nonconstant linear coefficient on a
fiber: the common kernel would have too small a codimension. -/
theorem shear_rank (d e k m r h : ℕ) (size : d = e + 2*k) (fiber : m = r+h)
    (half : 2*m ≤ e) (pos : 0 < r) : 2*h+2*k < d := by omega

/-- Signed sparse character matrix, with separate row and column bounds. -/
theorem sparse {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (x : κ → ℝ) (R C : ℝ) (hR : 0 ≤ R)
    (row : ∀ i, ∑ j, |A i j| ≤ R) (col : ∀ j, ∑ i, |A i j| ≤ C) :
    ∑ i, (∑ j, A i j * x j)^2 ≤ R*C * ∑ j, x j^2 := by
  have one (i : ι) : (∑ j, A i j * x j)^2 ≤ R * ∑ j, |A i j| * x j^2 := by
    have cs := sum_mul_sq_le_sq_mul_sq univ
      (fun j => Real.sqrt |A i j|) (fun j => Real.sqrt |A i j| * |x j|)
    simp only [← mul_assoc, ← sq, Real.sq_sqrt (abs_nonneg _), mul_pow, sq_abs] at cs
    calc
      _ = |∑ j, A i j * x j|^2 := (sq_abs _).symm
      _ ≤ (∑ j, |A i j| * |x j|)^2 := by
        gcongr
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => A i j*x j) univ
      _ ≤ _ := cs.trans (mul_le_mul_of_nonneg_right (row i) (by positivity))
  refine (sum_le_sum (fun i _ => one i)).trans ?_
  rw [← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hR
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

/-- The minimum set cannot be both small and almost closed. -/
theorem escape (δ p : ℝ) (small : δ ≤ 1/50)
    (stay : 1 - 16/(2:ℝ)^30 ≤ p) (norm : (p-δ)^2 ≤ (1-δ)/2) : False := by
  nlinarith [show (9:ℝ)/10 ≤ p-δ by linarith]

/-- Two descendants leave room for the constants in the half-width argument. -/
theorem lookahead (d d' n'' d'' k'' : ℕ)
    (first : d' < d) (second : n'' ≤ d') (dim : n'' = d''+k'')
    (gap : 22 ≤ d'') (codim : 6 ≤ k'') : 28 ≤ d' ∧ 28 < d := by omega

/-- The cost of discarding labels with large deficits can be paid only once. -/
theorem discard {ι : Type*} (s : Finset ι) (a : ι → ℝ) (η : ℝ) :
    ∑ i ∈ s, (if a i > η then η else a i) ≤ ∑ i ∈ s, a i := by
  apply sum_le_sum
  intro i _
  split <;> linarith

/-- Signed branch averaging pays for the sum of absolute deficits. -/
theorem branch_deficit {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ s, (1 - |a i|) ≤ (s.card : ℝ) - |∑ i ∈ s, a i| := by
  rw [sum_sub_distrib]
  simpa using sub_le_sub_left (abs_sum_le_sum_abs a s) (s.card : ℝ)

/-- A live rank-two block has eight children, each in the rank-zero
matching regime even if the other seven are perfect. -/
theorem eight_children (x : ℝ) (bound : 8*(1-1/(2:ℝ)^12) ≤ 7+x) :
    1-x^2 < 1/4 := by
  nlinarith [show 9/10 ≤ x by linarith]

/-- The degree-six test at the root forces equality. -/
theorem isolate (a : ℝ) (loss : 1 - a^2 ≤ 1/(2:ℝ)^30)
    (gap : |a| = 1 ∨ |a| ≤ 31/32) : |a| = 1 := by
  rcases gap with h | h
  · exact h
  · nlinarith [sq_abs a, abs_nonneg a]

end CubicBentDuals.LabelRank
