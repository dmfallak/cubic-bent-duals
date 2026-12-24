import CubicBentDuals.Isolation.WidthLoads

/-!
# An off-origin variance bound for the number of solutions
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

theorem annihilator (cf : Cubic f T) (a x : W) :
    x ∈ polarImage J (T a) ↔ J x ∈ (LinearMap.ker (T a)).dualAnnihilator := by
  rw [mem_polarImage]
  have eq : mixed (T a) LinearMap.id = T a := by
    ext u v
    exact cf.symm a v u
  rw [← eq]
  rw [mixed_range,eq]
  rfl

noncomputable def images (J : W ≃ₗ[𝔽] Dual 𝔽 W)
    (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (a : W) := pts (polarImage J (T a))

theorem parallel_images (cf : Cubic f T) (a : W) :
    Parallel J (images J T a) (LinearMap.ker (T a)) := by
  constructor
  · rw [images,size_pts,image_dim]
    have := (T a).finrank_range_add_finrank_ker
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker (T a))
    congr 1
    omega
  intro v hv w hw
  exact (annihilator J cf _ _).mp (sub_mem ((mem_pts _ _).mp hv) ((mem_pts _ _).mp hw))

theorem total (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (A : Finset W) :
    ∑ c, load A (images J T) c = (A.card:ℝ) := by
  unfold load
  rw [sum_comm]
  have e (t : W) : ∑ c, uniform (images J T t) c = 1 :=
    uniform_sum _ ⟨0,(mem_pts _ _).mpr (zero_mem _)⟩
  simp [e]

noncomputable def u (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (x : W) : ℝ :=
  2^finrank 𝔽 (LinearMap.ker (T x))

theorem weighted (T : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (a c : W) :
    Fintype.card W * uniform (images J T a) c =
      if c ∈ polarImage J (T a) then u T a else 0 := by
  rw [uniform,images]
  simp only [mem_pts]
  split
  · rw [size_pts,image_dim,binary_card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      ← mul_div_assoc,mul_one,div_eq_iff (by positivity),u,← pow_add,add_comm,
      (T a).finrank_range_add_finrank_ker]
  rw [mul_zero]

theorem kernel_moment (cf : Cubic f T) :
    (∑ a, ∑ b, (2:ℝ)^finrank 𝔽 ↥(LinearMap.ker (T a) ⊓ LinearMap.ker (T b))) =
      ∑ z, u T z ^ 2 := by
  let p (z a : W) : ℝ := if a ∈ LinearMap.ker (T z) then 1 else 0
  have mass (z : W) : ∑ a, p z a = u T z := by
    simp only [p,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change ((pts _).card:ℝ) = _
    rw [size_pts,Nat.cast_pow,Nat.cast_ofNat,u]
  have pair (a b : W) :
      (2:ℝ)^finrank 𝔽 ↥(LinearMap.ker (T a) ⊓ LinearMap.ker (T b)) =
        ∑ z, p z a * p z b := by
    let H := LinearMap.ker (T a) ⊓ LinearMap.ker (T b)
    have e (z : W) : p z a * p z b = if z ∈ H then 1 else 0 := by
      simp only [p,H,Submodule.mem_inf,swap cf a z,swap cf b z]
      split_ifs <;> simp_all only [one_mul,mul_zero,zero_mul] <;> tauto
    simp_rw [e]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change _ = ((pts H).card:ℝ)
    rw [size_pts,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [pair]
  rw [sum_comm (s := univ) (t := univ) (f := fun a b => ∑ z, p z a * p z b)]
  simp_rw [show ∀ b, ∑ a, ∑ z, p z a * p z b =
      ∑ z, ∑ a, p z a * p z b from fun _ => sum_comm]
  rw [sum_comm]
  simp only [← sum_mul,← mul_sum,mass,sq]

/-- Removing the origin on the solution side amounts to replacing the
kernel size at zero by zero before centering. -/
theorem off_origin (cf : Cubic f T) (dim : d + k = finrank 𝔽 W)
    (bound : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a))) :
    let F := load univ (images J T)
    (Fintype.card W:ℝ) * (∑ c ∈ univ.erase 0, (F c - 1)^2) ≤
      ((minima T d)ᶜ.card:ℝ) * ((2:ℝ)^k)^2 := by
  intro F
  let N : ℝ := Fintype.card W
  let q : ℝ := 2^k
  let r (x : W) := if x = 0 then (0:ℝ) else u T x
  have h0 : u T 0 = N := by
    unfold u N
    rw [map_zero,LinearMap.ker_zero,finrank_top,binary_card,Nat.cast_pow,Nat.cast_ofNat]
  have sumF : ∑ c, F c = N := by unfold F N; rw [total,card_univ]
  have h := second J (fun a => LinearMap.ker (T a)) univ (images J T)
    (fun a _ => parallel_images J cf a)
  rw [kernel_moment cf] at h
  have h1 : ∑ x, r x = N * F 0 - N := by
    have e (x : W) : r x = u T x - (if x = 0 then N else 0) := by
      by_cases hx : x = 0 <;> simp [r,hx,h0]
    simp_rw [e]
    unfold F load N
    rw [sum_sub_distrib,mul_sum]
    simp [weighted]
  have h2 : ∑ x, (u T x)^2 = (∑ x, r x ^ 2) + N^2 := by
    have e (x : W) : u T x ^ 2 = r x ^ 2 + (if x = 0 then N^2 else 0) := by
      by_cases hx : x = 0 <;> simp [r,hx,h0]
    simp_rw [e]
    simp [sum_add_distrib]
  have norm : (∑ c ∈ univ.erase 0, (F c-1)^2) + (F 0 - 1)^2 =
      (∑ c, (F c)^2) - N := by
    rw [sum_erase_add _ _ (mem_univ 0)]
    simp only [sub_sq,one_pow,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,sumF,
      sum_const,card_univ,nsmul_eq_mul]
    unfold N
    ring
  have cmp : N * (∑ c ∈ univ.erase 0, (F c-1)^2) ≤ ∑ x, (r x - q)^2 := by
    conv_rhs => simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,h1,
      sum_const,card_univ,nsmul_eq_mul]
    change N * (∑ c, F c ^ 2) ≤ _ at h
    have z := mul_nonneg (show 0 ≤ N by unfold N; positivity) (sq_nonneg (F 0 - 1 - q))
    change _ ≤ _ + N * q^2
    linarith only [h,h2,congrArg (N * ·) norm,z]
  refine cmp.trans ?_
  have e : ((minima T d)ᶜ.card:ℝ) * q^2 =
      ∑ x, if x ∈ (minima T d)ᶜ then q^2 else 0 := by
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  change _ ≤ _ * q^2
  rw [e]
  apply sum_le_sum
  intro x _
  have rk := (T x).finrank_range_add_finrank_ker
  by_cases hx : x ∈ minima T d
  · obtain ⟨nx,m⟩ := (mem_minima T d x).mp hx
    simp [hx,r,nx,u,show finrank 𝔽 (LinearMap.ker (T x)) = k by omega,q]
  rw [ite_eq_left (mem_compl.mpr hx)]
  have hi : r x ≤ q := by
    by_cases nx : x = 0
    · simp [r,nx,q]
    have := bound x nx
    unfold r
    rw [ite_eq_right nx]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega :
      finrank 𝔽 (LinearMap.ker (T x)) ≤ k)
  have lo : 0 ≤ r x := by unfold r u; split <;> positivity
  nlinarith

end Width
end CubicBentDuals
