import CubicBentDuals.Isolation.KernelTransport

/-!
# Selecting two directions from the addition estimate

The error averaged over a,b,t is at most five pair errors plus
the probability of hitting a nontrivial intersection with K_a + K_b.
The base pair itself must be good. Charge the whole space for its failure.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

omit [Module 𝔽 V] in
private theorem choose_pair (e : V → V → ℕ)
    (few : 41 * (∑ a, ∑ b, e a b) < Fintype.card V * Fintype.card V) :
    ∃ a b, e a b = 0 ∧ 8 * (∑ t, (e (a+b) t + e (a+t) b + e (b+t) a + e a t + e b t)) <
      Fintype.card V := by
  let N := Fintype.card V
  let r (a : V) := ∑ b, e a b
  let c (a : V) := ∑ b, e b a
  have same : ∑ a, c a = ∑ a, r a := sum_comm
  have shift (a : V) : ∑ b, r (a+b) = ∑ b, r b := Equiv.sum_comp (Equiv.addLeft a) r
  have total :
      ∑ a, ∑ b, (N * e a b + 8 * (r (a+b) + c b + c a + r a + r b)) =
        41 * N * ∑ a, r a := by
    simp only [sum_add_distrib,← mul_sum,shift,same,sum_const,card_univ,smul_eq_mul]
    unfold N r
    ring
  by_contra! h
  have lower (a b : V) : N ≤ N * e a b + 8 * (r (a+b) + c b + c a + r a + r b) := by
    by_cases he : e a b = 0
    · have k := h a b he
      have move (x y : V) : ∑ t, e (x+t) y = c y :=
        Equiv.sum_comp (Equiv.addLeft x) (fun t => e t y)
      simp only [sum_add_distrib,move] at k
      rw [he,mul_zero,zero_add]
      exact k
    exact le_add_right (Nat.le_mul_of_pos_right N (by omega))
  have le := sum_le_sum (s := univ) (fun a _ =>
    sum_le_sum (s := univ) (fun b _ => lower a b))
  rw [total] at le
  simp only [sum_const,card_univ,smul_eq_mul] at le
  have strict := Nat.mul_lt_mul_of_pos_left few (Fintype.card_pos (α := V))
  unfold N r at le
  nlinarith only [le,strict]

variable (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V)

def regularPair (k : ℕ) (a b : V) : Prop :=
  finrank 𝔽 (LinearMap.ker (T a)) = k ∧ finrank 𝔽 (LinearMap.ker (T b)) = k ∧
  finrank 𝔽 (LinearMap.ker (T (a+b))) = k ∧ Disjoint (LinearMap.ker (T a)) (LinearMap.ker (T b)) ∧
  LinearMap.ker (T (a+b)) ≤ LinearMap.ker (T a) ⊔ LinearMap.ker (T b)

private theorem projections {k : ℕ} {a b : V} (h : regularPair T k a b) : kernelPair T a b := by
  obtain ⟨ha,hb,hc,dis,le⟩ := h
  let K (x : V) := LinearMap.ker (T x)
  have d : K (a+b) ⊓ K b = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,hy⟩
    have e := LinearMap.mem_ker.mp hx
    rw [map_add,LinearMap.add_apply,LinearMap.mem_ker.mp hy,add_zero] at e
    exact Submodule.disjoint_def.mp dis x (LinearMap.mem_ker.mpr e) hy
  have eq : K (a+b) ⊔ K b = K a ⊔ K b := by
    apply eq_of_le_of_finrank_le (sup_le le le_sup_right)
    have p := finrank_sup_add_finrank_inf_eq (K (a+b)) (K b)
    have q := finrank_sup_add_finrank_inf_eq (K a) (K b)
    rw [d,finrank_bot] at p
    unfold K at *
    omega
  exact ⟨le,show K a ≤ K (a+b) ⊔ K b by rw [eq]; exact le_sup_left⟩

private theorem bad_third (flip : ∀ x y, T x y = T y x) (k : ℕ)
    (bound : ∀ x ≠ 0, finrank 𝔽 (LinearMap.ker (T x)) ≤ k)
    (H : Submodule 𝔽 V) (dim : finrank 𝔽 H ≤ 2*k) :
    ∑ t, (if Disjoint H (LinearMap.ker (T t)) then 0 else 1) ≤ 2^(3*k) := by
  let K (x : V) := LinearMap.ker (T x)
  have eq (t : V) :
      (if Disjoint H (K t) then 0 else 1) ≤
        ∑ z : H, if (z:V) ≠ 0 ∧ t ∈ K z then 1 else 0 := by
    split
    · exact Nat.zero_le _
    next h =>
      rw [Submodule.disjoint_def] at h
      push Not at h
      obtain ⟨z,hz,ht,ne⟩ := h
      have e : t ∈ K z := LinearMap.mem_ker.mpr ((flip z t).trans (LinearMap.mem_ker.mp ht))
      rw [← card_filter]
      exact card_pos.mpr ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_univ _,ne,e⟩⟩
  refine (sum_le_sum (fun t _ => eq t)).trans ?_
  rw [sum_comm]
  have size (z : H) : (∑ t, if (z:V) ≠ 0 ∧ t ∈ K z then 1 else 0) ≤ 2^k := by
    by_cases nz : (z:V) = 0
    · simp [nz]
    simp only [nz,ne_eq,not_false_eq_true,true_and]
    rw [← card_filter,← Fintype.card_subtype,binary_card]
    exact Nat.pow_le_pow_right (by decide) (bound _ nz)
  refine (sum_le_sum (fun z _ => size z)).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,binary_card,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The addition estimate already contradicts the width
in its small-codimension regime. The error threshold here is 1/41. -/
theorem kernel_density_cutoff (symm : ∀ x y z, T x y z = T x z y) (flip : ∀ x y, T x y = T y x)
    (diag : ∀ x, T x x = 0)
    (k : ℕ) (pos : 0 < k) (bound : ∀ x ≠ 0, finrank 𝔽 (LinearMap.ker (T x)) ≤ k)
    (few : 41 * (∑ a, ∑ b, if regularPair T k a b then 0 else 1) <
      Fintype.card V * Fintype.card V) : finrank 𝔽 V < 3*k+3 := by
  by_contra! wide
  let e (a b : V) := if regularPair T k a b then 0 else 1
  obtain ⟨a,b,hab,small⟩ := choose_pair e few
  have good (u v : V) (h : e u v = 0) : regularPair T k u v := by
    by_contra ne
    simp [e,ne] at h
  have base := good a b hab
  let K (x : V) := LinearMap.ker (T x)
  let H := K a ⊔ K b
  have dim : finrank 𝔽 H ≤ 2*k := by
    have h := finrank_sup_add_finrank_inf_eq (K a) (K b)
    unfold H K at *
    rw [base.1,base.2.1] at h
    omega
  have bad := bad_third T flip k bound H dim
  let f (t : V) := e (a+b) t + e (a+t) b + e (b+t) a + e a t + e b t
  let A := univ.filter (fun t => f t = 0 ∧ Disjoint H (K t))
  have dense : 3 * Fintype.card V < 4 * A.card := by
    have cost (t : V) : 1 ≤ (if f t = 0 ∧ Disjoint H (K t) then 1 else 0) +
        (f t + if Disjoint H (K t) then 0 else 1) := by
      by_cases h₀ : f t = 0 <;> by_cases hi : Disjoint H (K t) <;> simp [h₀,hi] ; omega
    have tot := sum_le_sum (s := univ) (fun t _ => cost t)
    rw [sum_const,card_univ,smul_eq_mul,mul_one,sum_add_distrib,← card_filter,
      sum_add_distrib] at tot
    have pow : 8 * 2^(3*k) ≤ Fintype.card V := by
      rw [binary_card,show 8 = 2^3 by decide,← pow_add,add_comm]
      exact Nat.pow_le_pow_right (by decide) wide
    change 8 * (∑ t, f t) < Fintype.card V at small
    change Fintype.card V ≤ A.card + ((∑ t, f t) +
      ∑ t, if Disjoint H (LinearMap.ker (T t)) then 0 else 1) at tot
    omega
  have le := transport_cutoff T symm flip diag k pos bound a b base.2.2.1
    (projections T base) base.2.2.2.1 A dense
    (fun t ht => (mem_filter.mp ht).2.2) (by
      intro t ht
      have h := (mem_filter.mp ht).2.1
      unfold f at h
      refine ⟨projections T (good _ _ ?_),projections T (good _ _ ?_),
        projections T (good _ _ ?_),projections T (good _ _ ?_),projections T (good _ _ ?_)⟩ <;>
        omega)
  omega

end CubicBentDuals
