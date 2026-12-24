import CubicBentDuals.Isolation.ResidualRadical
import CubicBentDuals.Isolation.IsotropicCheck

/-!
# Every near-unit check with a maximal isotropic splitting is exact
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

variable {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

variable {Λ : Type*} [AddCommGroup Λ] [Module 𝔽 Λ] [Fintype Λ]
  [Fintype V] [Fintype W] [FiniteDimensional 𝔽 Z]

omit [AddCommGroup Λ] [Module 𝔽 Λ] in
private theorem label_budget (J : V ≃ₗ[𝔽] Dual 𝔽 V)
    (f g : Λ → V → 𝔽) (s : ℝ) (φ : Λ → 𝔽) (b : ℝ)
    (mag : s^2 * (Fintype.card V:ℝ)^3 = 1)
    (eq : (Fintype.card Λ:ℝ) * b =
        ∑ r, s * (chi (φ r):ℝ) * pairedSum J (f r) (g r))
    (near : 1 - 2/2^30 ≤ b) :
    (∑ r, pairedLoss J (f r) (g r)) ≤ 4/2^30 * Fintype.card Λ := by
  let c (r : Λ) := s * (chi (φ r):ℝ) * pairedSum J (f r) (g r)
  have each (r) : pairedLoss J (f r) (g r) ≤ 2 * (1-c r) := by
    have a : (chi (φ r):ℝ)^2 = 1 := by exact_mod_cast chi_sq (φ r)
    have e : pairedLoss J (f r) (g r) = 1 - c r^2 := by
      unfold pairedLoss c
      rw [mul_pow,mul_pow,a,mul_one,(eq_div_iff (by positivity)).mpr mag]
      ring
    rw [e]
    nlinarith [sq_nonneg (1-c r)]
  refine (sum_le_sum (s := univ) (fun r _ => each r)).trans ?_
  unfold c
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← eq]
  linarith only [mul_le_mul_of_nonneg_right near (Nat.cast_nonneg (α := ℝ) (Fintype.card Λ))]

theorem residual_check (h : Cubic F U) (J : V ≃ₗ[𝔽] Dual 𝔽 V)
    (js : ∀ x y, J x y = J y x)
    (i : V →ₗ[𝔽] W) (j : Λ →ₗ[𝔽] W) (τ : Shear Λ Z) (d : ℕ)
    (C : ShearData U i j τ.perm d Z)
    (p : W →ₗ[𝔽] V) (unchanged : ∀ w, p (C.shear.perm w) = p w)
    (rebase : ∀ x ∈ radical U i, ∀ w t, diff F (i x) (w + i t) =
      diff F (i x) (j (C.π w) + i (p w + t)))
    (maximal : ∀ x ∈ radical U i,
      (∀ z v, U (i x) (C.shear.z z) (i v) = 0) →
      (∀ z t, U (i x) (C.shear.z z) (C.shear.z t) = 0) → x = 0)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (ev : Even (finrank 𝔽 V))
    (b s : ℝ) (φ : Dual 𝔽 Λ)
    (mag : s^2 * (Fintype.card V:ℝ)^3 = 1)
    (eq : (Fintype.card Λ:ℝ) * b = ∑ r, s * (chi (φ r):ℝ) *
      pairedSum J (child F i j r) (child F i j (τ.perm r)))
    (near : 1 - 2/2^30 ≤ b) :
    b = 1 ∧ finrank 𝔽 V = 0 ∧
      ∃ c, ∀ l, c + φ l + F (j l) + F (j (τ.perm l)) = 0 := by
  have budget := label_budget J (child F i j) (fun r => child F i j (τ.perm r)) s φ b mag eq near
  have dim := residual_exclusion h J js C p unchanged rebase maximal ambient ev budget
  have : Subsingleton V := finrank_zero_iff.mp dim
  let _ : Unique V := { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  have one : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨0,fun x => Subsingleton.elim x 0⟩
  rw [one,Nat.cast_one,one_pow,mul_one] at mag
  obtain ⟨c,hc⟩ : ∃ c : 𝔽, s = (chi c:ℝ) := by
    rcases sq_eq_one_iff.mp mag with l|l
    · exact ⟨0,by simp [l,chi]⟩
    exact ⟨1,by simp [l,chi]⟩
  suffices formula : (Fintype.card Λ:ℝ) * b =
      ∑ l, (chi (c + φ l + F (j l) + F (j (τ.perm l))):ℝ) by
    obtain ⟨one,all⟩ := zero_residual h j τ φ c b formula (by linarith only [near])
    exact ⟨one,dim,c,all⟩
  rw [eq]
  apply sum_congr rfl
  intro r _
  have val (l : Λ) : child F i j l 0 = F (j l) := by simp [child]
  simp only [pairedSum,signedWalsh,raw_eq,Fintype.sum_unique,show (default : V) = 0 from
    Subsingleton.elim _ _,val,map_zero,chi_add,Int.cast_mul,hc,show chi 0 = 1 from rfl,Int.cast_one]
  ring

end CubicBentDuals
