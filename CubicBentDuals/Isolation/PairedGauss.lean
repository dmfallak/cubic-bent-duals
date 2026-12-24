import CubicBentDuals.Isolation.LabelEnergy

/-!
# A single quadratic row in an arbitrary pairing

Apply label energy with a constant label map. The remaining support
size is the size of the image of the polar. Integrality of the raw
Walsh sum then forces the dyadic spacing between distinct magnitudes.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

noncomputable def coefficient (J : V ≃ₗ[𝔽] Dual 𝔽 V) (q : V → 𝔽) (v : V) : ℝ :=
  (labelSum LinearMap.id q (J v) 0 : ℝ) / Fintype.card V

theorem fixed_energy (J : V ≃ₗ[𝔽] Dual 𝔽 V) (q : V → 𝔽)
    (T : LinearMap.BilinForm 𝔽 V) (symm : ∀ a b, T a b = T b a)
    (quad : ∀ a b, q (a+b) = q a + q b + q 0 + T a b)
    (v : V) (nz : coefficient J q v ≠ 0) :
    coefficient J q v ^ 2 * 2 ^ finrank 𝔽 (LinearMap.range T) = 1 := by
  obtain ⟨S,par,energy⟩ := label_energy T LinearMap.id (0 : V →ₗ[𝔽] V) q J quad symm
    (fun z => ⟨0,z,by simp⟩)
  have card : S.card = 2 ^ finrank 𝔽 (LinearMap.range T) := by
    have a := T.finrank_range_add_finrank_ker
    have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker T)
    rw [par.1]
    change 2 ^ finrank 𝔽 (LinearMap.ker T).dualAnnihilator = _
    congr 1
    omega
  have h := energy v
  simp only [LinearMap.zero_apply, sum_const, card_univ, nsmul_eq_mul] at h
  have eq : coefficient J q v ^ 2 = uniform S v :=
    mul_left_cancel₀ (by positivity : (Fintype.card V:ℝ) ≠ 0) h
  unfold uniform at eq
  split at eq
  · rw [eq, card, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by positivity)]
  · exact absurd eq (pow_ne_zero 2 nz)

theorem coefficient_power (J : V ≃ₗ[𝔽] Dual 𝔽 V) (q : V → 𝔽)
    (T : LinearMap.BilinForm 𝔽 V) (symm : ∀ a b, T a b = T b a)
    (quad : ∀ a b, q (a+b) = q a + q b + q 0 + T a b)
    (v : V) (nz : coefficient J q v ≠ 0) :
    ∃ k : ℕ, finrank 𝔽 (LinearMap.range T) = 2*k ∧ |coefficient J q v| = 1 / 2^k := by
  have e := fixed_energy J q T symm quad v nz
  let n := finrank 𝔽 V
  let r := finrank 𝔽 (LinearMap.range T)
  let a := labelSum LinearMap.id q (J v) 0
  have h : (a:ℤ)^2 * 2^r = (2:ℤ)^(2*n) := by
    have eq := e
    rw [coefficient, binary_card, div_pow, div_mul_eq_mul_div,
      div_eq_iff (by positivity), one_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm _ 2] at eq
    exact_mod_cast eq
  have hh : a.natAbs^2 * 2^r = 2^(2*n) := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (2:ℤ).natAbs = 2 from rfl] using congrArg Int.natAbs h
  have dvd : a.natAbs ∣ 2^(2*n) := by rw [← hh, sq, mul_assoc]; exact dvd_mul_right _ _
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  rw [hb, ← pow_mul, ← pow_add] at hh
  have deg := Nat.pow_right_injective (by decide : 2 ≤ 2) hh
  have er : finrank 𝔽 (LinearMap.range T) = 2*(n-b) := by change r = _; omega
  refine ⟨n-b,er,?_⟩
  rw [er, Nat.mul_comm, pow_mul, ← mul_pow] at e
  rw [eq_div_iff (by positivity)]
  have he := congrArg (fun x : ℝ => Real.sqrt x) e
  simpa only [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(n-b)),
    Real.sqrt_one] using he


/-- The full set of nonzero minima. -/
noncomputable def minima (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V) (g : ℕ) : Finset V :=
  univ.filter fun u => u ≠ 0 ∧ finrank 𝔽 (LinearMap.range (T u)) = g

theorem mem_minima (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V) (g : ℕ) (u : V) :
    u ∈ minima T g ↔ u ≠ 0 ∧ finrank 𝔽 (LinearMap.range (T u)) = g := by
  simp [minima]

theorem minimum_drop (J : V ≃ₗ[𝔽] Dual 𝔽 V)
    (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V) (g : ℕ)
    (symm : ∀ u x y, T u x y = T u y x)
    (bound : ∀ c ≠ 0, g ≤ finrank 𝔽 (LinearMap.range (T c)))
    (u v : V) (hu : u ∈ minima T g) (q q' : V → 𝔽)
    (quad : ∀ a b, q (a+b) = q a + q b + q 0 + T u a b)
    (quad' : ∀ a b, q' (a+b) = q' a + q' b + q' 0 + T v a b)
    (nz : coefficient J q v ≠ 0) (origin : v = 0 → coefficient J q' u = 0) :
    |coefficient J q' u| ≤ (if v ∈ minima T g then 1 else 1/2) * |coefficient J q v| := by
  by_cases rev : coefficient J q' u = 0
  · rw [rev,abs_zero]; split <;> positivity
  have hv : v ≠ 0 := fun e => rev (origin e)
  obtain ⟨a,ra,ea⟩ := coefficient_power J q (T u) (symm u) quad v nz
  obtain ⟨b,rb,eb⟩ := coefficient_power J q' (T v) (symm v) quad' u rev
  have minU := ((mem_minima T g u).mp hu).2
  have lo := bound v hv
  simp only [ea,eb,mem_minima, and_iff_right hv]
  split
  · rw [show b = a by omega, one_mul]
  · rw [div_mul_div_comm, one_mul, mul_comm (2:ℝ), ← pow_succ]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

end CubicBentDuals
