import CubicBentDuals.Isolation.Boundary

/-!
# From the polar identities to a strict bound

The input is the local decomposition on more than three quarters of one
affine support. The forms act on a common subspace of the *ambient* space.
The correction x is allowed while the child has lost isotropic directions.
-/

namespace CubicBentDuals
open Finset Module Submodule
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]

/-- Consequences of (4) and (6) in LABEL-RANK.md.
In the coordinates there H includes the X and E summands. -/
structure Fiber (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W)
    (d m r : ℕ) where
  Q : Submodule 𝔽 V
  dim : finrank 𝔽 Q = m
  points : Fintype Q
  A : Finset Q
  H : Submodule 𝔽 W
  codim : finrank 𝔽 H + m = finrank 𝔽 W + r
  P : Q → LinearMap.BilinForm 𝔽 H
  x : Q → W
  zero : d = finrank 𝔽 V → ∀ v, x v = 0
  nz : ∀ v s : Q, s ≠ 0 → i s + x v + x (v+s) ≠ 0
  small : ∀ v ∈ A, finrank 𝔽 (LinearMap.range (P v)) = r
  pair : ∀ v ∈ A, ∀ s, v+s ∈ A →
    (U (i s + x v + x (v+s))).restrict H = P v + P (v+s)

variable {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {i : V →ₗ[𝔽] W} {d m r : ℕ}

omit [Fintype V] in
theorem Fiber.squeeze (F : Fiber U i d m r)
    (density : 3 * 2^m < 4 * F.A.card)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (size : finrank 𝔽 V ≤ d) (half : 2*m ≤ finrank 𝔽 V) (pos : 2 ≤ r) :
    d = finrank 𝔽 V ∧ finrank 𝔽 V = 2*m ∧ r = m ∧ F.H = ⊤ := by
  let _ := F.points
  have codim := F.codim
  have dim := F.dim
  have le := finrank_le F.H
  have dense : 3 * Fintype.card F.Q < 4 * F.A.card := by rwa [binary_card, dim]
  obtain ⟨s,hs⟩ : ∃ s : F.Q, s ≠ 0 := by
    by_contra! h
    have : Subsingleton F.Q := ⟨fun x y => (h x).trans (h y).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this
    rw [binary_card, dim] at this
    have : 2^2 ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨v,hv,hw,_⟩ := LabelRank.square F.A dense s s
  have low := ambient _ (F.nz v s hs)
  have res := LabelRank.restore (U (i s + F.x v + F.x (v+s))) F.H
  rw [F.pair v hv s hw] at res
  have := finrank_mono (LinearMap.range_add_le (F.P v) (F.P (v+s)))
  have sup := finrank_sup_add_finrank_inf_eq (LinearMap.range (F.P v))
    (LinearMap.range (F.P (v+s)))
  rw [F.small v hv, F.small _ hw] at sup
  have eq : d = finrank 𝔽 V := by omega
  have lower (t : F.Q) (ht : t ≠ 0) :
      2*r ≤ finrank 𝔽 (LinearMap.range ((U (i t)).restrict F.H)) := by
    have h := F.nz v t ht
    rw [F.zero eq, F.zero eq, add_zero, add_zero] at h
    have := ambient _ h
    have := LabelRank.restore (U (i t)) F.H
    omega
  have pair (a : F.Q) (ha : a ∈ F.A) (t : F.Q) (hb : a+t ∈ F.A) :
      (U (i t)).restrict F.H = F.P a + F.P (a+t) := by
    simpa only [F.zero eq, add_zero] using F.pair a ha t hb
  have := dense_le F.A F.P (fun t => (U (i t)).restrict F.H) r pos dense F.small lower pair
  refine ⟨eq, by omega, by omega, eq_of_le_of_finrank_le le_top ?_⟩
  rw [finrank_top]
  omega


/-- Apply the squeeze to every maximizer of the kernel dimension. An
ambient evaluation at a child vector tests membership in D, whereas the
child tensor T tests the weaker condition of annihilating the child. -/
theorem strict_kernel (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V) (D : V → Submodule 𝔽 V)
    (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W) (d : ℕ)
    (symm : ∀ s x y, T s x y = T s y x) (alt : ∀ s t, T s t t = 0)
    (diag : ∀ z, U z z = 0)
    (test : ∀ s t, U (i s) (i t) = 0 → t ∈ D s)
    (sub : ∀ s, D s ≤ LinearMap.ker (T s))
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (size : finrank 𝔽 V ≤ d)
    (pos : ∀ u ≠ 0, 2 ≤ finrank 𝔽 (LinearMap.range (T u)))
    (fibers : ∀ u ≠ 0, (∀ v ≠ 0, finrank 𝔽 (D v) ≤ finrank 𝔽 (D u)) →
      finrank 𝔽 V ≤ 2 * finrank 𝔽 (D u) →
      ∃ F : Fiber U i d (finrank 𝔽 V - finrank 𝔽 (D u))
        (finrank 𝔽 (LinearMap.range (T u))),
        3 * 2^(finrank 𝔽 V - finrank 𝔽 (D u)) < 4 * F.A.card) :
    ∀ u ≠ 0, 2 * finrank 𝔽 (D u) < finrank 𝔽 V := by
  classical
  intro a ha
  by_contra! bad
  obtain ⟨u, hu, top⟩ := exists_max_image (univ.erase 0)
    (fun x => finrank 𝔽 (D x)) ⟨a, by simp [ha]⟩
  have nz := (mem_erase.mp hu).1
  have maxD (v : V) (h : v ≠ 0) : finrank 𝔽 (D v) ≤ finrank 𝔽 (D u) :=
    top v (by simp [h])
  have := maxD a ha
  have big : finrank 𝔽 V ≤ 2 * finrank 𝔽 (D u) := by omega
  let b := finrank 𝔽 V - finrank 𝔽 (D u)
  have half : 2*b ≤ finrank 𝔽 V := by unfold b; omega
  obtain ⟨F, high⟩ := fibers u nz maxD big
  obtain ⟨de, width, rank, allH⟩ := F.squeeze high ambient size half (pos u nz)
  have le := finrank_le (D u)
  have eq : finrank 𝔽 (D u) = b := by unfold b at *; omega
  have tight (s : V) (hs : s ≠ 0) (h : b ≤ finrank 𝔽 (D s)) :
      finrank 𝔽 (LinearMap.range (T s)) = b := by
    have he : finrank 𝔽 (D s) = finrank 𝔽 (D u) := le_antisymm (maxD s hs) (eq.le.trans h)
    obtain ⟨G, hg⟩ := fibers s hs (by rw [he]; exact maxD) (by rwa [he])
    rw [← show finrank 𝔽 V - finrank 𝔽 (D s) = b from by rw [he]]
    exact (G.squeeze hg ambient size (by rwa [he]) (pos s hs)).2.2.1
  let j := i.codRestrict F.H (fun _ => by rw [allH]; trivial)
  let _ : Fintype F.Q := F.points
  apply no_boundary F.Q j T symm alt D b (by have := pos u nz; omega)
    width F.dim tight sub F.A F.P (fun t => (U (i t)).restrict F.H) (by rwa [binary_card, F.dim])
  · intro v hv
    exact ((F.small v hv).trans rank).le
  · intro t ht
    have h := F.nz 0 t ht
    rw [F.zero de, F.zero de, add_zero, add_zero] at h
    have := ambient _ h
    have := LabelRank.restore (U (i t)) F.H
    have he : finrank 𝔽 F.H = finrank 𝔽 W := by rw [allH, finrank_top]
    omega
  · intro v hv t ht
    simpa only [F.zero de, add_zero] using F.pair v hv t ht
  · intro t
    ext x
    change U (i t) (i t) x = 0
    rw [diag]
    rfl
  · intro t x hx
    apply test
    ext w
    exact LinearMap.congr_fun hx (⟨w, by rw [allH]; trivial⟩ : F.H)

end CubicBentDuals
