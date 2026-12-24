import CubicBentDuals.Isolation.SlopeRank

/-!
# Cubic identities from a dense set of labels

The third difference is independent of the base. Compare it on an
agreeing cube, then use the same argument for squares and edges.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Y : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Y] [Module 𝔽 Y]
  {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

def ThirdConstant (f : V → 𝔽) : Prop :=
  ∀ w a b x y, face (diff f w) a x y = face (diff f w) b x y

omit [Module 𝔽 V] in
theorem ThirdConstant.const (c : 𝔽) : ThirdConstant (fun _ : V => c) := by
  intro w a b x y
  rfl

omit [Module 𝔽 V] in
theorem ThirdConstant.add {f g : V → 𝔽} (hf : ThirdConstant f) (hg : ThirdConstant g) :
    ThirdConstant (fun s => f s + g s) := by
  intro w a b x y
  have e : diff (fun s => f s + g s) w = fun u => diff f w u + diff g w u := by
    funext u
    exact add_add_add_comm _ _ _ _
  rw [e,face_add,face_add,hf w a b,hg w a b]

theorem Cubic.composed (h : Cubic F U) (L : V →ₗ[𝔽] W) (c : W) :
    ThirdConstant (fun s => F (c+L s)) := by
  intro w a b x y
  have e (s : V) : face (diff (fun v => F (c+L v)) w) s x y = U (L w) (L x) (L y) := by
    rw [← h.polar_face (L w) (c+L s)]
    simp [face,diff,map_add,add_assoc]
  rw [e,e]

omit [Module 𝔽 V] in
theorem ThirdConstant.extend [Fintype V] (f : V → 𝔽) (h : ThirdConstant f)
    (S : Finset V) (dense : 7 * Fintype.card V < 8 * S.card)
    (zero : ∀ x ∈ S, f x = 0) : ∀ x, f x = 0 := by
  have inside (a x y : V) (ha : Inside S a x y) : face f a x y = 0 := by
    rw [ha.congr f (fun _ => 0) zero,face_const]
  have first (w a x y : V) :
      face (diff f w) a x y = face f (a+w) x y + face f a x y := by
    change face (fun s => f (s+w) + f s) a x y = _
    rw [face_add,show (fun s => f (s+w)) = fun s => f (w+s) by funext s; rw [add_comm],
      face_shift,add_comm w a]
  have squares (a x y : V) : face f a x y = 0 := by
    obtain ⟨b,hb,_⟩ := cube S dense x y 0
    obtain ⟨c,hc,hc'⟩ := cube S dense x y (a-b)
    have e := h (a-b) b c x y
    rw [first,first,add_sub_cancel,inside _ _ _ hb,inside _ _ _ hc,inside _ _ _ hc'] at e
    simpa using e
  intro x
  obtain ⟨p,hp,_⟩ := cube S dense x 0 0
  obtain ⟨q,hq,_⟩ := cube S dense (x-p) 0 0
  have e := squares p (x-p) (q-p)
  unfold face at e
  rw [add_right_comm p (x-p) (q-p),add_sub_cancel,add_sub_cancel,
    zero _ hq.2.1,zero _ hq.1,zero _ hp.1,zero_add,add_zero,add_zero] at e
  exact e

end CubicBentDuals
