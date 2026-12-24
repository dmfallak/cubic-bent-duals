import CubicBentDuals.Isolation.Spread
import CubicBentDuals.LargeIntersections

/-!
# One double count for both kernel families

For minimum rank at least four, count pairs at one minimum separation.
At rank two, the strict contribution of the diagonal forces a larger
separation, where disjoint images put every pair in one kernel.
-/

namespace CubicBentDuals
open Finset Module Submodule
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]

theorem incidence (K : V → Submodule 𝔽 V) (A : Finset V) (u : V) (k : ℕ)
    (swap : ∀ a b, a ∈ K b ↔ b ∈ K a)
    (dim : ∀ c ≠ 0, finrank 𝔽 (K c) ≤ k) :
    ∑ w ∈ A, 2^finrank 𝔽 ↥(K u ⊓ K w) ≤ A.card + 2^(finrank 𝔽 (K u) + k) := by
  classical
  let S (H : Submodule 𝔽 V) := univ.filter fun c => c ∈ H
  have card (H : Submodule 𝔽 V) : (S H).card = 2^finrank 𝔽 H := by
    rw [← binary_card, Fintype.card_subtype]
  have eq (w : V) : 2^finrank 𝔽 ↥(K u ⊓ K w) =
      ∑ c ∈ S (K u), if w ∈ K c then 1 else 0 := by
    rw [← card, ← Finset.card_filter]
    congr 1
    ext c
    simp [S, swap w c]
  have cost (c : V) : (∑ w ∈ A, if w ∈ K c then 1 else 0) ≤
      (if c = 0 then A.card else 0) + 2^k := by
    rw [← Finset.card_filter]
    by_cases h : c = 0
    · rw [ite_eq_left h]
      exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
    rw [ite_eq_right h, zero_add]
    exact (card_le_card (show (A.filter fun w => w ∈ K c) ⊆ S (K c) from
      filter_subset_filter _ (subset_univ _))).trans
      ((card (K c)).le.trans (Nat.pow_le_pow_right (by decide) (dim c h)))
  simp_rw [eq]
  rw [sum_comm]
  refine (sum_le_sum (fun c _ => cost c)).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, card, pow_add]
  simp [S]

/-- If the minimum is two, the diagonal term rules out constant rank.
The strict inequality is needed in dimension four. -/
private theorem larger_rank (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V)
    (width : 4 ≤ finrank 𝔽 V)
    (even : ∀ c, Even (finrank 𝔽 (LinearMap.range (T c))))
    (bound : ∀ c ≠ 0, 2 ≤ finrank 𝔽 (LinearMap.range (T c)))
    (s : V) (hs : finrank 𝔽 (LinearMap.range (T s)) = 2)
    (symm : ∀ a x y, T a x y = T a y x) (flip : ∀ a x, T a x = T x a) :
    ∃ t, 4 ≤ finrank 𝔽 (LinearMap.range (T t)) := by
  classical
  by_contra! h
  let n := finrank 𝔽 V
  let K (u : V) := LinearMap.ker (T u)
  have rank (c : V) : finrank 𝔽 (LinearMap.range (T c)) + finrank 𝔽 (K c) = n :=
    (T c).finrank_range_add_finrank_ker
  have small (c : V) (hc : c ≠ 0) : finrank 𝔽 (K c) ≤ n-2 := by
    have := bound c hc
    have := rank c
    omega
  have big (c : V) : n-2 ≤ finrank 𝔽 (K c) := by
    obtain ⟨b,hb⟩ := even c
    have := rank c
    have := h c
    omega
  have exactK : finrank 𝔽 (K s) = n-2 := by have := rank s; omega
  let j := n-3
  have lower (x : V) (_ : x ∈ (univ : Finset V)) :
      2^j ≤ 2^finrank 𝔽 ↥(K s ⊓ K x) := by
    have hit : K s ⊓ K (x+s) ≤ K s ⊓ K x := by
      rintro c ⟨hc,hd⟩
      have e := LinearMap.mem_ker.mp hd
      rw [map_add, LinearMap.add_apply, LinearMap.mem_ker.mp hc, add_zero] at e
      exact ⟨hc,LinearMap.mem_ker.mpr e⟩
    have ineq := LargeIntersections.triple_rank T symm K
      (fun a u hu v => by rw [LinearMap.mem_ker.mp hu]; rfl) s x (x+s)
      (by rw [← add_assoc,ZModModule.add_self,zero_add])
    have := finrank_mono hit
    have := big x
    have := big (x+s)
    apply Nat.pow_le_pow_right (by decide)
    unfold j n at *
    omega
  have diag : 2^j < 2^finrank 𝔽 ↥(K s ⊓ K s) := by
    rw [inf_idem, exactK]
    exact Nat.pow_lt_pow_right (by decide) (by unfold j n; omega)
  have up := incidence K univ s (n-2)
    (by intro a b; simp only [K, LinearMap.mem_ker, flip b a]) small
  have count := lt_of_lt_of_le (sum_lt_sum lower ⟨s, mem_univ _, diag⟩) up
  rw [sum_const,smul_eq_mul,card_univ,binary_card,exactK] at count
  have cap : 2 * 2^((n-2)+(n-2)) = 2^n * 2^j := by
    rw [← pow_succ', ← pow_add]
    congr 1
    unfold j n
    omega
  have lo : 2^n * 2 ≤ 2^n * 2^j :=
    Nat.mul_le_mul_left _ (by exact Nat.le_self_pow (by unfold j n; omega) _)
  change 2^n * 2^j < 2^n + _ at count
  omega


theorem minimum_density (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V)
    (symm : ∀ a x y, T a x y = T a y x) (flip : ∀ a x, T a x = T x a)
    (diag : ∀ t, T t t = 0) (even : ∀ c, Even (finrank 𝔽 (LinearMap.range (T c))))
    (A : Finset V) (ne : A.Nonempty) (g : ℕ)
    (large : 2 ≤ g) (width : 3*g < 2 * finrank 𝔽 V) (ev : Even (finrank 𝔽 V))
    (bound : ∀ c ≠ 0, g ≤ finrank 𝔽 (LinearMap.range (T c)))
    (minimum : ∀ c ∈ A, finrank 𝔽 (LinearMap.range (T c)) = g) :
    3 * A.card ≤ 2 * Fintype.card V := by
  classical
  let n := finrank 𝔽 V
  let k := n-g
  let K (u : V) := LinearMap.ker (T u)
  have rank (c : V) : finrank 𝔽 (LinearMap.range (T c)) + finrank 𝔽 (K c) = n :=
    (T c).finrank_range_add_finrank_ker
  have small (c : V) (hc : c ≠ 0) : finrank 𝔽 (K c) ≤ k := by
    have := bound c hc
    have := rank c
    unfold k
    omega
  have exactK (c : V) (hc : c ∈ A) : finrank 𝔽 (K c) = k := by
    have := minimum c hc
    have := rank c
    unfold k
    omega
  obtain ⟨s, hs⟩ := ne
  by_cases two : g = 2
  · subst g
    obtain ⟨t,ht⟩ := larger_rank T (by omega) even bound s (minimum s hs) symm flip
    let B := A.image (t + ·)
    have same : B.card = A.card := card_image_of_injective _ (add_right_injective t)
    have sub : A ∩ B ⊆ univ.filter fun a => a ∈ K t := by
      intro x hx
      obtain ⟨hx,hb⟩ := mem_inter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      have eq : T (t+y) + T y = T t := by
        rw [← map_add,add_assoc,ZModModule.add_self,add_zero]
      have dis := ranges_disjoint (T (t+y)) (T y) 2 (minimum _ hx).le (minimum _ hy).le
        (by rw [eq]; exact ht)
      have h := diag t
      rw [← eq,LinearMap.add_apply] at h
      refine mem_filter.mpr ⟨mem_univ _, LinearMap.mem_ker.mpr ?_⟩
      rw [flip]
      exact Submodule.disjoint_def.mp dis _ ⟨t,rfl⟩ ⟨t,
        add_left_cancel (h.trans (ZModModule.add_self (T (t+y) t)).symm)⟩
    have size : 4 * (A ∩ B).card ≤ Fintype.card V := by
      refine (Nat.mul_le_mul_left 4 (card_le_card sub)).trans ?_
      rw [← Fintype.card_subtype, binary_card, binary_card, show 4 = 2^2 by decide, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have := rank t
      unfold n at *
      omega
    have := card_union_add_card_inter A B
    have := card_le_univ (A ∪ B)
    omega
  have four : 4 ≤ g := by
    obtain ⟨r,hr⟩ := even s
    have := minimum s hs
    omega
  let B := A.image (s + ·)
  have same : B.card = A.card := card_image_of_injective _ (add_right_injective s)
  let j := k - g/2
  have kg : (2 ≤ j ∧ 2 + (k+k) ≤ n+j) ∨ (1 ≤ j ∧ 3 + (k+k) ≤ n+j) := by
    obtain ⟨d,hd⟩ := ev
    unfold j k n
    omega
  have lower (x : V) (hx : x ∈ A ∩ B) : 2^j ≤ 2^finrank 𝔽 ↥(K s ⊓ K x) := by
    obtain ⟨h, h'⟩ := mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h'
    have sum : s = s+y+y := by rw [add_assoc, ZModModule.add_self, add_zero]
    have hit : K s ⊓ K y ≤ K s ⊓ K (s+y) := by
      rintro c ⟨hc, hd⟩
      refine ⟨hc, LinearMap.mem_ker.mpr ?_⟩
      rw [map_add, LinearMap.add_apply, LinearMap.mem_ker.mp hc, LinearMap.mem_ker.mp hd,
        add_zero]
    have ineq := LargeIntersections.triple_rank T symm K
      (fun a u hu v => by rw [LinearMap.mem_ker.mp hu]; rfl) s (s+y) y sum
    rw [minimum _ hs, exactK _ hs, exactK _ h, exactK _ hy] at ineq
    have := finrank_mono hit
    apply Nat.pow_le_pow_right (by decide)
    unfold j k n at *
    omega
  have up := incidence K (A ∩ B) s k
    (by intro a b; simp only [K, LinearMap.mem_ker, flip b a]) small
  rw [exactK _ hs] at up
  have down := (sum_le_sum lower).trans up
  rw [sum_const, smul_eq_mul] at down
  have cap (a : ℕ) (h : a + (k+k) ≤ n+j) : 2^a * 2^(k+k) ≤ Fintype.card V * 2^j := by
    rw [binary_card, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  have mass : 3 * (A ∩ B).card ≤ Fintype.card V := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^j by positivity)
    rw [mul_assoc]
    rcases kg with kg|kg
    · have := Nat.mul_le_mul_left (A ∩ B).card (show 4 ≤ 2^j from
        Nat.pow_le_pow_right (by decide : 0 < 2) kg.1)
      have b : 4 * 2^(k+k) ≤ Fintype.card V * 2^j := cap 2 kg.2
      omega
    · have := Nat.mul_le_mul_left (A ∩ B).card (show 2 ≤ 2^j from
        Nat.pow_le_pow_right (by decide : 0 < 2) kg.1)
      have b : 8 * 2^(k+k) ≤ Fintype.card V * 2^j := cap 3 kg.2
      omega
  have := card_union_add_card_inter A B
  have := card_le_univ (A ∪ B)
  omega

end CubicBentDuals
