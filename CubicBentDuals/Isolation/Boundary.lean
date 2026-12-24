import CubicBentDuals.Isolation.Spread

/-!
# Ruling out the half-rank boundary

At equality the label polar has no missing coordinates. Differences of
good neighbors exhaust the support direction Q. Alternation forces each
ambient kernel in Q to contain Q. The restricted tensor would then give
too many independent linear functionals annihilating Q and a fixed point.
-/

namespace CubicBentDuals

open Module Submodule Finset
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]

/-- A linear family with common kernel Q in its own parameter space
has strictly less than half the dimension when the forms are alternating. -/
theorem null_parameter (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V)
    (Q : Submodule 𝔽 V) (proper : Q ≠ ⊤)
    (symm : ∀ s x y, T s x y = T s y x) (alt : ∀ s t, T s t t = 0)
    (kernel : ∀ s ∈ Q, s ≠ 0 → LinearMap.ker (T s) = Q) :
    2 * finrank 𝔽 Q < finrank 𝔽 V := by
  obtain ⟨t, ht⟩ : ∃ t, t ∉ Q := by
    by_contra! h
    exact proper (eq_top_iff.mpr (fun x _ => h x))
  let f := (T.flip t).comp Q.subtype
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro s h
    change s = 0
    by_contra hn
    apply ht
    rw [← kernel s s.property (by exact_mod_cast hn)]
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp h)
  let U := Q ⊔ (𝔽 ∙ t)
  have lt : Q < U := by
    refine ⟨le_sup_left, fun h => ht (h ?_)⟩
    exact (show (𝔽 ∙ t) ≤ U from le_sup_right) (mem_span_singleton_self t)
  have inc : LinearMap.range f ≤ U.dualAnnihilator := by
    rintro _ ⟨s, rfl⟩
    rw [mem_dualAnnihilator]
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hu
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    change T (s : V) t (x + c • t) = 0
    rw [map_add, map_smul, alt, smul_zero, add_zero, symm]
    by_cases hz : (s : V) = 0
    · simp [hz]
    rw [← kernel s s.property hz] at hx
    rw [LinearMap.mem_ker.mp hx]
    rfl
  have bound := finrank_mono inc
  rw [LinearMap.finrank_range_of_inj inj] at bound
  rw [two_mul, ← Subspace.finrank_add_finrank_dualAnnihilator_eq U]
  exact Nat.add_lt_add_of_lt_of_le (finrank_lt_finrank_of_lt lt) bound

variable {L : Type*} [AddCommGroup L] [Module 𝔽 L]
variable (Q : Submodule 𝔽 V) [Fintype Q] (i : V →ₗ[𝔽] L)

omit [FiniteDimensional 𝔽 V] [Fintype Q] in
/-- A good pair at separation t has both remainder maps killing t. -/
theorem kills_step (A : Finset Q) (P B : Q → L →ₗ[𝔽] W) (r : ℕ)
    (small : ∀ v ∈ A, finrank 𝔽 (LinearMap.range (P v)) ≤ r)
    (large : ∀ t ≠ 0, 2*r ≤ finrank 𝔽 (LinearMap.range (B t)))
    (pair : ∀ v ∈ A, ∀ t, v+t ∈ A → B t = P v + P (v+t))
    (alt : ∀ t, B t (i t) = 0)
    (v t : Q) (hv : v ∈ A) (hvt : v+t ∈ A) : P v (i t) = 0 := by
  by_cases ht : t = 0
  · simp [ht]
  have eq := pair v hv t hvt
  have hd := ranges_disjoint (P v) (P (v+t)) r (small _ hv) (small _ hvt)
    (by rw [← eq]; exact large t ht)
  have h := alt t
  rw [eq, LinearMap.add_apply] at h
  refine Submodule.disjoint_def.mp hd _ ⟨i t, rfl⟩ ⟨i t, ?_⟩
  exact add_left_cancel (h.trans (ZModModule.add_self (P v (i t))).symm)

omit [FiniteDimensional 𝔽 V] in
/-- A whole parallelogram in the good set forces B_s(t) = 0.
No rank information about the exceptional neighbors is needed. -/
theorem kills_plane (A : Finset Q) (P B : Q → L →ₗ[𝔽] W) (r : ℕ)
    (dense : 3 * Fintype.card Q < 4 * A.card)
    (small : ∀ v ∈ A, finrank 𝔽 (LinearMap.range (P v)) ≤ r)
    (large : ∀ t ≠ 0, 2*r ≤ finrank 𝔽 (LinearMap.range (B t)))
    (pair : ∀ v ∈ A, ∀ t, v+t ∈ A → B t = P v + P (v+t))
    (alt : ∀ t, B t (i t) = 0) (s t : Q) : B s (i t) = 0 := by
  obtain ⟨v,h,hs,ht,hst⟩ := LabelRank.square A dense s t
  rw [pair v h s hs, LinearMap.add_apply,
    kills_step Q i A P B r small large pair alt v t h ht,
    kills_step Q i A P B r small large pair alt (v+s) t hs hst, add_zero]

/-- Apply this after the packing argument to *every* minimizer. B_s
is ambient and i embeds the child. On the child
the full kernel D_s lies in the kernel of the child contraction T_s. -/
theorem no_boundary (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V)
    (symm : ∀ s x y, T s x y = T s y x) (alt : ∀ s t, T s t t = 0)
    (D : V → Submodule 𝔽 V) (m : ℕ)
    (positive : 0 < m) (size : finrank 𝔽 V = 2*m) (dim : finrank 𝔽 Q = m)
    (tight : ∀ s ≠ 0, m ≤ finrank 𝔽 (D s) → finrank 𝔽 (LinearMap.range (T s)) = m)
    (sub : ∀ s, D s ≤ LinearMap.ker (T s))
    (A : Finset Q) (P B : Q → L →ₗ[𝔽] W)
    (dense : 3 * Fintype.card Q < 4 * A.card)
    (small : ∀ v ∈ A, finrank 𝔽 (LinearMap.range (P v)) ≤ m)
    (large : ∀ t ≠ 0, 2*m ≤ finrank 𝔽 (LinearMap.range (B t)))
    (pair : ∀ v ∈ A, ∀ t, v+t ∈ A → B t = P v + P (v+t))
    (diag : ∀ t, B t (i t) = 0) (ambient : ∀ t : Q, ∀ x, B t (i x) = 0 → x ∈ D t) :
    False := by
  have ker (s : V) (hs : s ∈ Q) (nz : s ≠ 0) : LinearMap.ker (T s) = Q := by
    have h : Q ≤ D s := by
      exact fun x hx => ambient ⟨s,hs⟩ x
        (kills_plane Q i A P B m dense small large pair diag ⟨s,hs⟩ ⟨x,hx⟩)
    have hr := tight s nz (dim ▸ finrank_mono h)
    have := (T s).finrank_range_add_finrank_ker
    exact (eq_of_le_of_finrank_le (h.trans (sub s)) (by omega)).symm
  have proper : Q ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at dim
    omega
  have := null_parameter T Q proper symm alt ker
  omega

end CubicBentDuals
