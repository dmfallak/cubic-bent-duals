import CubicBentDuals.Isolation.ShearPolars
import CubicBentDuals.Isolation.SignedFlats

/-!
# The two directions and the sign correction

We work on the full ambient space. A shear is a translation composed
with a shift along z by a quadratic L constant in those directions.
Its components have prescribed second differences B. Neither a choice
of coordinates on the two fibers nor an extension of their signs is needed.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable (W Z : Type*) [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]

structure Shear where
  z : Z →ₗ[𝔽] W
  L : W → Z
  b : W
  B : Dual 𝔽 Z → LinearMap.BilinForm 𝔽 W
  fixed : ∀ s t, L (s+z t) = L s
  quad : ∀ β a x y, β (face L a x y) = B β x y

variable {W Z}

namespace Shear

variable (D : Shear W Z)

def perm : Equiv.Perm W where
  toFun w := w + D.z (D.L w) + D.b
  invFun w := w - D.b + D.z (D.L (w - D.b))
  left_inv w := by
    dsimp only
    rw [add_sub_cancel_right, D.fixed, add_assoc, ZModModule.add_self, add_zero]
  right_inv w := by
    dsimp only
    rw [D.fixed, add_assoc (w - _) _ _, ZModModule.add_self, add_zero, sub_add_cancel]

def shift (p s : W) := D.L (p+s) + D.L p

theorem translate (p s : W) :
    D.perm (p+s) = D.perm p + (s + D.z (D.shift p s)) := by
  change p+s+D.z (D.L (p+s))+D.b = p+D.z (D.L p)+D.b+_
  rw [shift, map_add, ← add_zero (p+s+_+D.b), ← ZModModule.add_self (D.z (D.L p))]
  abel

theorem centered (β : Dual 𝔽 Z) (p a x y : W) :
    β (face (D.shift p) a x y) = D.B β x y := by
  unfold shift
  rw [face_add, face_const, add_zero, face_shift, D.quad]

variable [Fintype W] [FiniteDimensional 𝔽 Z]

omit [FiniteDimensional 𝔽 Z] in
/-- The reverse support contains the vertical directions. Hence on
the agreeing points the shift can be dropped from its membership test. -/
theorem direction (H K : Submodule 𝔽 W) (p : W) (A : Finset H)
    (dense : 7 * Fintype.card H < 8 * A.card)
    (size : Fintype.card K < 2 * Fintype.card H)
    (high : ∀ β ≠ 0, 2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range ((D.B β).restrict H)))
    (common : ∀ s ∈ A, (s:W) + D.z (D.shift p s) ∈ K) :
    H = K ∧ ∀ t, D.z t ∈ K := by
  let L : H → Z := fun s => D.shift p s
  let f : H → W := fun s => H.subtype s + D.z (L s)
  have vert (t : Z) : D.z t ∈ K := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff K _).mp
    intro φ hφ
    rw [mem_dualAnnihilator] at hφ
    let β := φ.comp D.z
    have zero : β = 0 := by
      apply detect (fun b => (D.B b).restrict H) high ⊤ (by simp)
      intro x y
      obtain ⟨a,ha,hx,hy,hxy⟩ := LabelRank.square A (by omega) (x : H) (y : H)
      have mem : face f a (x : H) (y : H) ∈ K :=
        K.add_mem (K.add_mem (K.add_mem (common _ hxy) (common _ hx)) (common _ hy))
          (common _ ha)
      unfold f at mem
      rw [face_add, face_map (fun s => s) H.subtype, face_id, map_zero, zero_add,
        face_map] at mem
      have e : β (face L a (x : H) (y : H)) = 0 := hφ _ mem
      change β (face (D.shift p) (a:W) (x.val:W) (y.val:W)) = 0 at e
      rw [D.centered] at e
      exact e
    exact LinearMap.congr_fun zero t
  refine ⟨eq_of_le_of_finrank_le ?_ ?_, vert⟩
  · have sub (s : H) (hs : s ∈ A) : (s:W) ∈ K := by
      simpa using K.sub_mem (common _ hs) (vert (D.shift p s))
    intro x hx
    obtain ⟨a,ha,hx',_⟩ := LabelRank.square A (by omega) (⟨x,hx⟩ : H) 0
    simpa using K.sub_mem (sub _ hx') (sub _ ha)
  · rw [binary_card, binary_card, mul_comm, ← pow_succ] at size
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp size)

end Shear

private theorem relative_sign (a b : 𝔽) (x y : ℝ) (base : 0 < x * y)
    (relative : 0 < (chi a : ℝ) * x * ((chi b : ℝ) * y)) : a = b := by
  by_contra h
  have neg : chi a * chi b = -1 :=
    (show ∀ i j, i ≠ j → chi i * chi j = -1 by decide) a b h
  rw [mul_mul_mul_comm, ← Int.cast_mul, neg, Int.cast_neg, Int.cast_one, neg_one_mul] at relative
  linarith

/-- In full-fiber coordinates. The reverse energy bound
comes from minimizing the mixing rank. The rank hypothesis is (7)
after restriction to H. The case of no shear coordinates is included. -/
theorem compare_flats [Fintype W] [FiniteDimensional 𝔽 Z] (D : Shear W Z)
    {H K : Submodule 𝔽 W} {C : LinearMap.BilinForm 𝔽 H} {C' : LinearMap.BilinForm 𝔽 K}
    {f g : W → ℝ} (left : SignedFlat H C f) (right : SignedFlat K C' g)
    (good : 99/100 * ∑ w, f w ^ 2 < ∑ w, f w * g (D.perm w))
    (rev : ∑ w, g w ^ 2 ≤ ∑ w, f w ^ 2)
    (high : ∀ β ≠ 0, 2 * finrank 𝔽 Z < finrank 𝔽 (LinearMap.range ((D.B β).restrict H))) :
    ∃ e : H = K, ∃ β, C + (e.symm ▸ C' : LinearMap.BilinForm 𝔽 H) = (D.B β).restrict H := by
  obtain ⟨T,pos,mass,mass'⟩ := positive_products f g D.perm good rev
  have nz (w : W) (hw : w ∈ T) := (mul_ne_zero_iff.mp (pos w hw).ne')
  have card := left.count T (fun _ h => (nz _ h).1) mass
  have card' := right.count (T.map D.perm.toEmbedding) (by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hw
    exact (nz _ ht).2) mass'
  rw [card_map] at card'
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨coset,q,h,law⟩ := left p (nz p hp).1
  let A := univ.filter fun s : H => p+s ∈ T
  have size : A.card = T.card := translate_count H T p fun w hw =>
    (coset _).mp (by simpa using (nz w hw).1)
  have dense : 7 * Fintype.card H < 8 * A.card := by omega
  have le : T.card ≤ Fintype.card H := size ▸ card_le_univ A
  have common (s : H) (hs : s ∈ A) : (s:W) + D.z (D.shift p s) ∈ K := by
    apply ((right _ (nz p hp).2).1 _).mp
    rw [← D.translate]
    exact (nz _ (mem_filter.mp hs).2).2
  obtain ⟨eq,vert⟩ := D.direction H K p A dense (by omega) high common
  subst K
  refine ⟨rfl,?_⟩
  obtain ⟨_,q',h',law'⟩ := right _ (nz p hp).2
  let z := D.z.codRestrict H vert
  let L := fun s : H => D.shift p s
  apply shear_polars A dense z L (fun β => (D.B β).restrict H) _ _ high h h'
  · intro s hs
    have t := pos _ (mem_filter.mp hs).2
    rw [law, D.translate] at t
    change 0 < _ * g (D.perm p + ((s + z (L s) : H) : W)) at t
    rw [law'] at t
    exact relative_sign _ _ _ _ (pos _ hp) t
  · intro s t
    change D.L (p+((s:W)+D.z t)) + D.L p = D.L (p+s) + D.L p
    rw [← add_assoc, D.fixed]
  · intro β a x y
    exact D.centered β p a x y

end CubicBentDuals
