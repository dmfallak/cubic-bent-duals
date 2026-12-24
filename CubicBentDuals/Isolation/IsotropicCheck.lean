import CubicBentDuals.Isolation.IsotropicSum

/-!
# The signed identity after isotropic removal
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

variable [Fintype V] [Fintype W] [Fintype Z] [Fintype (Dual 𝔽 Z)]

namespace ImageChart
variable {L Y : Submodule 𝔽 W} {q : W → 𝔽} {K : W ≃ₗ[𝔽] Dual 𝔽 W}

theorem isotropic_check (D : ImageChart K q L Y) (g : W → 𝔽) (a : W)
    (orth : ∀ t : L, K a t = 0)
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (e : (Z × V × Dual 𝔽 Z) ≃ L)
    (pair : ∀ z v x t u y, D.K (e (z,v,x)) (e (t,u,y)) = x t + y z + J v u)
    (i : V →ₗ[𝔽] W) (j : (Y × Z) →ₗ[𝔽] W)
    (l : Y → Z) (same : ∀ y, l (y+D.b) = l y)
    (τ : Equiv.Perm (Y × Z)) (shift : ∀ y z, τ (y,z) = (y+D.b,z+l y))
    (form : ∀ y z v x, child (D.corrected g) L.subtype Y.subtype y (e (z,v,x)) =
      x (z+l y) + child (D.corrected g) i j (y,z) v) :
    ∃ (s : ℝ) (φ : Dual 𝔽 (Y × Z)), s^2 * (Fintype.card V:ℝ)^3 = 1 ∧
      (Fintype.card (Y × Z):ℝ) * (∑ v, coefficient K q v * coefficient K (diff g v) a) =
        ∑ r, s * (chi (φ r):ℝ) * pairedSum J (child (D.corrected g) i j r)
          (child (D.corrected g) i j (τ r)) := by
  let h := child (D.corrected g) i j
  let m : ℝ := Fintype.card Z
  let n : ℝ := Fintype.card V
  let s := coefficient K q D.b * m / n
  let φ := ((K a).comp Y.subtype).comp (LinearMap.fst 𝔽 Y Z)
  have dual : Fintype.card (Dual 𝔽 Z) = Fintype.card Z := by
    rw [binary_card,Subspace.dual_finrank_eq,binary_card]
  have size : (Fintype.card L:ℝ) = m * n * m := by
    rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,dual,Nat.cast_mul,
      Nat.cast_mul,mul_assoc]
  have mp : 0 < m := by unfold m; positivity
  have np : 0 < n := by unfold n; positivity
  have mag := D.mag
  rw [size] at mag
  refine ⟨s,φ,?_,?_⟩
  · change s^2 * n^3 = 1
    unfold s
    field_simp
    linarith only [mag]
  have num (y : Y) : (D.num g y:ℝ) =
      m^2 * (∑ z, (pairedSum J (h (y,z)) (h (τ (y,z))):ℝ)) := by
    have r (z : Z) (v : V) (x : Dual 𝔽 Z) :
        child (D.corrected g) L.subtype Y.subtype (y+D.b) (e (z,v,x)) =
          x (z+l y) + h (y+D.b,z) v := by rw [form,same]
    have eq : D.num g y = (Fintype.card (Dual 𝔽 Z):ℤ)^2 *
        ∑ z, pairedSum J (h (y,z)) (h (y+D.b,z+l y)) :=
      isotropic_sum D.K J e pair (l y) _ _ (fun z => h (y,z)) (fun z => h (y+D.b,z)) (form y) r
    simp_rw [shift]
    rw [eq,dual,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sum]
  rw [Fintype.card_prod,Nat.cast_mul,mul_comm _ (Fintype.card Z:ℝ),mul_assoc,
    D.check_sum g a orth,mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  change m * D.term g a y =
    ∑ z, s * (chi (K a y):ℝ) * (pairedSum J (h (y,z)) (h (τ (y,z))):ℝ)
  rw [term,num,size,← mul_sum]
  unfold s
  field_simp

end ImageChart

end CubicBentDuals
