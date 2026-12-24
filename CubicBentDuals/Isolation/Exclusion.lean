import CubicBentDuals.Isolation.CubicRows
import CubicBentDuals.Isolation.GoodFiber

/-!
# High-rank exclusion after labeled descent

We exclude large minimum rank using the coordinates of the descent
and the rank and loss bounds. The signed checks,
the drop away from minima and the comparison of the sign polars
all follow from restricting one ambient cubic.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Λ : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
  [AddCommGroup Λ] [Module 𝔽 Λ] [Fintype Λ]

theorem exclusion {Z : Type*} [AddCommGroup Z] [Module 𝔽 Z] [FiniteDimensional 𝔽 Z]
    (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W)
    (F : W → 𝔽) (cubic : Cubic F U)
    (d g : ℕ) (ev : Even (finrank 𝔽 V))
    (large : 2 ≤ g) (width : 3*g < 2 * finrank 𝔽 V)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (bound : ∀ c ≠ 0, g ≤ finrank 𝔽 (LinearMap.range (restrictThird U i c)))
    (attain : ∃ c ≠ 0, finrank 𝔽 (LinearMap.range (restrictThird U i c)) = g)
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x)
    (j : Λ →ₗ[𝔽] W) (τ : Equiv.Perm Λ) (coords : ShearData U i j τ d Z)
    (budget : ∑ l, pairedLoss J (child F i j l) (child F i j (τ l)) ≤
      1 / (2:ℝ)^12 * Fintype.card Λ) : False := by
  let T := restrictThird U i
  let M := minima T g
  have ne : M.Nonempty := by
    obtain ⟨c,hc,h⟩ := attain
    exact ⟨c,(mem_minima T g c).mpr ⟨hc,h⟩⟩
  have nz (u : V) (hu : u ∈ M) := ((mem_minima T g u).mp hu).1
  have minimum (u : V) (hu : u ∈ M) := ((mem_minima T g u).mp hu).2
  let f := child F i j
  let A (u v : V) (l : Λ) := coefficient J (diff (f l) u) v
  let Q (u : V) := diff F (i u)
  have quad (u : V) := cubic (i u)
  have entries (u v : V) (l : Λ) :
      A u v l = (labelSum i (Q u) (J v) (j l) : ℝ) / Fintype.card V :=
    child_entry i j J u v l
  have origin (u : V) (hu : u ≠ 0) (l : Λ) : A 0 u l = 0 := zero_diff J _ _ hu
  have symm := cubic.symm
  have flip := cubic.flip
  have diag := cubic.diag
  have res (a x y : V) : T a x y = U (i a) (i x) (i y) := rfl
  have : Finite W := Module.finite_of_finite 𝔽
  let _ : Fintype W := Fintype.ofFinite W
  have size : finrank 𝔽 V ≤ d := by rw [coords.width]; omega
  let D := ambientKer U i
  choose S prop using fun u => label_energy (U (i u)) i j (Q u) J (quad u)
    (symm _) (coords.cover symm u)
  have aff (u : V) : Parallel J (S u) (D u) := (prop u).1
  have energy (u v : V) : ∑ l, (A u v l)^2 = Fintype.card Λ * uniform (S u) v := by
    simp_rw [entries]
    exact (prop u).2 v
  have ts (a x y : V) : T a x y = T a y x := by rw [res, res, symm]
  have tf (a x : V) : T a x = T x a := by ext y; rw [res, res, flip]
  have ta (a t : V) : T a t t = 0 := by rw [res, flip, symm, diag]; rfl
  have swap (a b : V) : a ∈ D b ↔ b ∈ D a := by
    change U (i b) (i a) = 0 ↔ U (i a) (i b) = 0
    rw [flip]
  have near (u : V) (hu : u ≠ 0) : 1 - 2 / (2:ℝ)^12 ≤ ∑ v, score A τ u v := by
    unfold score
    rw [← sum_div, le_div_iff₀ (by positivity), sum_comm]
    refine le_trans ?_ (sum_le_sum (fun l _ => paired_check J (f l) (f (τ l)) js u))
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    unfold f
    linarith only [budget]
  have card (u : V) :
      (S u).card = 2^(finrank 𝔽 V - finrank 𝔽 (D u)) := by
    rw [(aff u).1]
    have h : finrank 𝔽 (D u) + finrank 𝔽 (D u).dualAnnihilator = finrank 𝔽 V :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq (D u)
    change 2^finrank 𝔽 (D u).dualAnnihilator = _
    rw [← h, Nat.add_sub_cancel_left]
  have nonempty (u : V) : (S u).Nonempty :=
    card_pos.mp (by rw [card u]; positivity)
  have td (a : V) : T a a = 0 := by ext t; rw [res,diag]; rfl
  have even := (cubic.child i j 0).even_rank J
  apply no_retention J S D M ne nz (minimum_density T ts tf td even M ne g large width ev bound minimum)
    swap ev _ (fun u _ => aff u)
  · intro u hu
    exact retention A τ u (S u) M (nonempty u) (energy u)
      (fun v l hv => minimum_drop J T g ts bound u v hu _ _
        (cubic.child i j l u) (cubic.child i j (τ l) v) hv
        (fun hz => by subst v; exact origin _ (nz _ hu) _))
      (near _ (nz _ hu))
  apply strict_kernel T D U i d ts ta diag (fun _ _ h => h) _ ambient size
    (fun c hc => le_trans (by omega : 2 ≤ g) (bound c hc))
  · intro u hu best half
    have least (v : V) (hv : v ≠ 0) : (S u).card ≤ (S v).card := by
      rw [card u, card v]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (best v hv) _)
    have reverse (v : V) : ∑ l, (A v u l)^2 ≤ Fintype.card Λ * (1 / (S u).card : ℝ) := by
      by_cases hv : v = 0
      · subst v
        simp only [origin _ hu, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sum_const_zero]
        positivity
      rw [energy v]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold uniform
      split
      · exact one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr (nonempty u))
          (by exact_mod_cast least v hv)
      · positivity
    have pos : 0 < finrank 𝔽 (LinearMap.range (T u)) :=
      lt_of_lt_of_le (by omega : 0 < g) (bound u hu)
    have exists_fiber := coords.good_fiber J symm ambient Q quad A entries S card energy
      u (aff u) (origin u hu) best half pos
    obtain ⟨F,count⟩ := exists_fiber
    refine ⟨F, ?_⟩
    rw [count, ← card u]
    exact dense_scores A τ u (S u) (nonempty u) (energy u) reverse (near u hu)
  · intro u x hx
    change U (i u) (i x) = 0 at hx
    apply LinearMap.mem_ker.mpr
    ext y
    rw [res, hx]
    rfl

end CubicBentDuals
