import CubicBentDuals.Isolation.WidthCutoff

/-!
# Width and the positive-dimensional end of the descent

At squared loss at most four times the isolation threshold, any two
cubics have joint minimum below two-thirds width. Apply this to one
label, then use the averaged signed checks on all labels.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {V W Λ : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  {T U : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V} {f g : V → 𝔽}

theorem pairedLoss_swap (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x)
    (f g : V → 𝔽) : pairedLoss J f g = pairedLoss J g f := by
  have eq : pairedSum J f g = pairedSum J g f := by
    simp only [pairedSum,signedWalsh,raw_eq,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [js y x,chi_add,chi_add]
    ring
  rw [pairedLoss,pairedLoss,eq]

theorem translated_width (cf : Cubic f T) (cg : Cubic g U)
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x)
    (d : ℕ) (left : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (T a)))
    (right : ∀ a ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U a)))
    (attain : ∃ a ≠ 0, finrank 𝔽 (LinearMap.range (T a)) = d)
    (near : pairedLoss J f g ≤ 4/2^30) : 3*d < 2 * finrank 𝔽 V := by
  obtain ⟨a,na,ra⟩ := attain
  have ne : (minima T d).Nonempty := ⟨a,(mem_minima T d a).mpr ⟨na,ra⟩⟩
  let k := finrank 𝔽 (LinearMap.ker (T a))
  have dim : d + k = finrank 𝔽 V := ra ▸ (T a).finrank_range_add_finrank_ker
  have pos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro zero
    have h := LinearMap.mem_ker.mpr (cf.diag a)
    rw [Submodule.finrank_eq_zero.mp zero] at h
    exact na h
  by_contra! wide
  rcases le_total (minima U d).card (minima T d).card with h|h
  · exact Width.oriented cf cg J js dim pos (by omega) left right near ne h
  rw [pairedLoss_swap J js] at near
  exact Width.oriented cg cf J js dim pos (by omega) right left near
    (card_pos.mp ((card_pos.mpr ne).trans_le h)) h

theorem positive_exclusion [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    [AddCommGroup Λ] [Module 𝔽 Λ] [Fintype Λ]
    {Z : Type*} [AddCommGroup Z] [Module 𝔽 Z] [FiniteDimensional 𝔽 Z]
    (S : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W)
    (F : W → 𝔽) (cubic : Cubic F S) (d : ℕ)
    (ev : Even (finrank 𝔽 V))
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (S w)))
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x)
    (j : Λ →ₗ[𝔽] W) (τ : Equiv.Perm Λ) (coords : ShearData S i j τ d Z)
    (budget : ∑ l, pairedLoss J (child F i j l) (child F i j (τ l)) ≤
      4 / (2:ℝ)^30 * Fintype.card Λ)
    (zero : radical S i = ⊥) : finrank 𝔽 V = 0 := by
  by_contra! nz
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := 𝔽) (Nat.pos_of_ne_zero nz)
  obtain ⟨x,nx⟩ := exists_ne (0:V)
  let r (a : V) := finrank 𝔽 (LinearMap.range (restrictThird S i a))
  obtain ⟨u,hu,least⟩ := exists_min_image (univ.erase 0) r ⟨x,mem_erase.mpr ⟨nx,mem_univ _⟩⟩
  have nu := (mem_erase.mp hu).1
  have pos : 0 < r u := by
    by_contra! small
    have e : LinearMap.range (restrictThird S i u) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero small)
    have hz : u ∈ radical S i := LinearMap.mem_ker.mpr (LinearMap.range_eq_bot.mp e)
    rw [zero] at hz
    exact nu hz
  have bound (a : V) (na : a ≠ 0) : r u ≤ r a := least a (mem_erase.mpr ⟨na,mem_univ _⟩)
  obtain ⟨l,hl⟩ : ∃ l, pairedLoss J (child F i j l) (child F i j (τ l)) ≤ 4 / 2^30 := by
    by_contra! all
    have h := sum_lt_sum_of_nonempty (univ_nonempty (α := Λ)) (fun l _ => all l)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
    exact h.not_ge budget
  have width := translated_width (cubic.child i j l) (cubic.child i j (τ l)) J js (r u)
    bound bound ⟨u,nu,rfl⟩ hl
  obtain ⟨v,hv⟩ := (cubic.child i j l).even_rank J u
  change r u = v+v at hv
  exact exclusion S i F cubic d (r u) ev (by omega) width ambient bound ⟨u,nu,rfl⟩ J js j τ
    coords (budget.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

end CubicBentDuals
