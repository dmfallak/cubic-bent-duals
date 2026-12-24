import CubicBentDuals.Isolation.WideImage

/-!
# Affine support loads for two independent minima
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Width
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}
  {d k : ℕ}

noncomputable def pts (H : Submodule 𝔽 W) := univ.filter fun x => x ∈ H

@[simp] theorem mem_pts (x : W) (H : Submodule 𝔽 W) : x ∈ pts H ↔ x ∈ H := by
  simp [pts]

theorem size_pts (H : Submodule 𝔽 W) : (pts H).card = 2^finrank 𝔽 H := by
  rw [← binary_card, Fintype.card_subtype]; rfl

noncomputable def load (A : Finset W) (S : W → Finset W) (v : W) : ℝ :=
  ∑ a ∈ A, uniform (S a) v

theorem second (J : W ≃ₗ[𝔽] Dual 𝔽 W) (K : W → Submodule 𝔽 W)
    (A : Finset W) (S : W → Finset W) (par : ∀ a ∈ A, Parallel J (S a) (K a)) :
    Fintype.card W * (∑ v, load A S v ^ 2) ≤
      ∑ a ∈ A, ∑ b ∈ A, (2:ℝ)^finrank 𝔽 ↥(K a ⊓ K b) := by
  simp only [load,sq,sum_mul_sum]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro a ha
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun b hb => collision J _ _ _ _ (par a ha) (par b hb)

omit [Fintype W] in
theorem swap (cf : Cubic f T) (x y : W) :
    x ∈ LinearMap.ker (T y) ↔ y ∈ LinearMap.ker (T x) := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker,cf.flip]

theorem reciprocal (cf : Cubic f T) (dim : d + k = finrank 𝔽 W)
    (bound : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a)))
    (a : W) (ha : a ∈ minima T d) :
    (∑ b ∈ minima T d, (2:ℝ)^finrank 𝔽 ↥(LinearMap.ker (T a) ⊓ LinearMap.ker (T b))) ≤
      (minima T d).card + ((2:ℝ)^k)^2 := by
  have hi (x : W) (nx : x ≠ 0) : finrank 𝔽 (LinearMap.ker (T x)) ≤ k := by
    have := bound x nx
    have := (T x).finrank_range_add_finrank_ker
    omega
  have e : finrank 𝔽 (LinearMap.ker (T a)) = k := by
    have := ((mem_minima T d a).mp ha).2
    have := (T a).finrank_range_add_finrank_ker
    omega
  have h := incidence (fun x => LinearMap.ker (T x)) (minima T d) a k (swap cf) hi
  rw [e,pow_add,← sq] at h
  exact_mod_cast h

theorem cap (J : W ≃ₗ[𝔽] Dual 𝔽 W) (cf : Cubic f T) (dim : d + k = finrank 𝔽 W)
    (bound : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a)))
    (S : W → Finset W) (par : ∀ a ∈ minima T d, Parallel J (S a) (LinearMap.ker (T a))) :
    Fintype.card W * (∑ v, load (minima T d) S v ^ 2) ≤
      (minima T d).card * ((minima T d).card + ((2:ℝ)^k)^2) := by
  refine (second J _ _ S par).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (reciprocal cf dim bound)

theorem aligned (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x)
    (cf : Cubic f T) (cg : Cubic g U)
    (bound : ∀ v ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U v)))
    (near : pairedLoss J f g ≤ 4/2^30) (a : W) (ha : a ∈ minima T d) :
    ∃ S, Parallel J S (LinearMap.ker (T a)) ∧
      1 - 16/2^30 ≤ ∑ v ∈ minima U d, uniform S v := by
  obtain ⟨na,dim⟩ := (mem_minima T d a).mp ha
  obtain ⟨S,par,energy⟩ := label_energy (T a) LinearMap.id (0 : W →ₗ[𝔽] W) (diff f a) J
    (cf a) (cf.symm a) (fun z => ⟨0,z,by simp⟩)
  refine ⟨S,par,?_⟩
  have size : S.card = 2^d := by
    have := (T a).finrank_range_add_finrank_ker
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker (T a))
    rw [par.1]
    change 2 ^ finrank 𝔽 (LinearMap.ker (T a)).dualAnnihilator = _
    congr 1
    omega
  let A := minima U d
  let B := missed J f g U a d
  have sub : S ⊆ (A ∩ S) ∪ B := by
    intro v hv
    by_cases ok : v ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨ok,hv⟩)
    have eq : coefficient J (diff f a) v ^ 2 = uniform S v := by
      have h := energy v
      simp only [LinearMap.zero_apply,sum_const,card_univ,nsmul_eq_mul] at h
      exact mul_left_cancel₀ (by positivity : (Fintype.card W:ℝ) ≠ 0) h
    rw [uniform,ite_eq_left hv,size] at eq
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_,fun h =>
      ok ((mem_minima U d v).mpr ⟨h.1,h.2.1⟩)⟩)
    intro zero
    rw [zero,zero_pow (by decide)] at eq
    exact (by positivity : (0:ℝ) < 1 / ↑(2^d:ℕ)).ne eq
  have h : (S.card:ℝ) ≤ (A ∩ S).card + (B.card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have m : (B.card:ℝ) ≤ 4 * pairedLoss J f g * 2^d :=
    alignment_count cf cg J js a na d dim bound
  rw [size,Nat.cast_pow,Nat.cast_ofNat] at h
  unfold uniform
  rw [sum_ite_mem,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,size,Nat.cast_pow,
    Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  change _ ≤ ((A ∩ S).card:ℝ)
  linarith only [h,m,mul_le_mul_of_nonneg_right near (by positivity : (0:ℝ) ≤ 2^d)]

/-- Orient from the larger set of minima. The rectangular Cauchy bound
then gives a lower bound for the smaller one. -/
theorem density (J : W ≃ₗ[𝔽] Dual 𝔽 W) (js : ∀ x y, J x y = J y x)
    (cf : Cubic f T) (cg : Cubic g U) (dim : d + k = finrank 𝔽 W)
    (left : ∀ v ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T v)))
    (right : ∀ v ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U v)))
    (near : pairedLoss J f g ≤ 4/2^30)
    (ne : (minima T d).Nonempty) (order : (minima U d).card ≤ (minima T d).card) :
    (1-16/2^30)^2 * (Fintype.card W:ℝ) ≤ (minima U d).card + ((2:ℝ)^k)^2 := by
  let A := minima T d
  let B := minima U d
  let p : ℝ := 1-16/2^30
  choose! S par dense using aligned J js cf cg right near
  let L := load A S
  have mass : (A.card:ℝ) * p ≤ ∑ v ∈ B, L v := by
    unfold L load
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum dense
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) L
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have lower : ((A.card:ℝ) * p)^2 ≤ B.card * ∑ v, L v^2 :=
    (pow_le_pow_left₀ (by unfold p; norm_num) mass 2).trans (cs.trans
      (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (by positivity)))
  have ap : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have le : (B.card:ℝ) ≤ A.card := by exact_mod_cast order
  have upper : Fintype.card W * (∑ v, L v^2) ≤ A.card * (A.card + ((2:ℝ)^k)^2) :=
    cap J cf dim left S par
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ap)
  change _ * (p^2 * _) ≤ _ * ((B.card:ℝ) + _)
  linarith only [mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α := ℝ) (Fintype.card W)),
    mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := ℝ) B.card),
    mul_le_mul_of_nonneg_right le (show 0 ≤ (A.card:ℝ) * ((2:ℝ)^k)^2 by positivity)]

end Width
end CubicBentDuals
