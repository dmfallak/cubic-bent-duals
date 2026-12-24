import CubicBentDuals.Isolation.TwistRemoval

/-!
# Changing base and dropping the innermost label
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

variable [Fintype V]
variable {T S : Type*} [AddCommGroup T] [Module 𝔽 T] [Fintype T]
  [AddCommGroup S] [Module 𝔽 S] [Fintype S]
  {F : T → T} {R : T → S ≃ₗ[𝔽] S} {c : T → S}

def bundle (F : T → T) (R : T → S ≃ₗ[𝔽] S) (c : T → S) (z : T × S) : T × S :=
  (F z.1, R z.1 z.2 + c z.1)

/-- A rigid indexing rule forces the alternating form to vanish on
any simple normalized system. -/
def Rigid {I : Type*} [AddCommGroup I] [Fintype I] (π : I → I)
    (V : Type*) [AddCommGroup V] [Module 𝔽 V] :=
  ∀ (A B : I → Module.End 𝔽 V) (J : LinearMap.BilinForm 𝔽 V), Aff A → Aff B →
    Dense 16 (fun i => A i * B (π i) = 1) → Simple A → (∀ v, J v v = 0) →
    (∀ i v, J (A i v) v = 0) → ∀ i, A i = 1 → J = 0

variable {I : Type*} [AddCommGroup I] [Fintype I] {π : I → I}

omit [Fintype I] in
/-- The successful base for the new fibre may differ from the one that
was used to normalize the parent. -/
theorem rebase {A B : I → Module.End 𝔽 V} {J : LinearMap.BilinForm 𝔽 V}
    (af : Aff A) (bf : Aff B) (irr : Simple A)
    (ax : ∀ i v, J (A i v) v = 0) (i : I) (ai : A i = 1) (j : I)
    (ok : A j * B (π j) = 1)
    (step : ∀ (D G : I → Module.End 𝔽 V) (K : LinearMap.BilinForm 𝔽 V),
      Aff D → Aff G → (∀ r, A r * B (π r) = 1 → D r * G (π r) = 1) →
      Simple D → (∀ v, K v v = 0) → (∀ r v, K (D r v) v = 0) → D j = 1 → K = 0) :
    J = 0 := by
  let m := A j
  let n := B (π j)
  have mn : m * n = 1 := ok
  have nm := flip_mul mn
  let D := fun r => n * A r
  let G := fun r => B r * m
  have ds : Simple D := by
    intro H cl
    apply irr
    have sn : Stable n H := by simpa only [D,ai,mul_one] using cl i
    intro r
    simpa only [D,← mul_assoc,mn,one_mul] using (sn.inverse mn).mul (cl r)
  have inv (r : I) (h : A r * B (π r) = 1) : D r * G (π r) = 1 := by
    unfold D G
    rw [mul_assoc,← mul_assoc (A r),h,one_mul,nm]
  have z : J ∘ₗ m = 0 := by
    apply step D G _ (af.post (n * ·) (mul_add n)) (bf.post (· * m) (fun _ _ => add_mul _ _ _))
      inv ds (ax j) _ nm
    intro r v
    change J ((m * (n * A r)) v) v = 0
    rw [← mul_assoc,mn,one_mul,ax]
  ext v w
  have e := LinearMap.congr_fun (LinearMap.congr_fun z (n v)) w
  change J ((m*n) v) w = 0 at e
  rwa [mn,Module.End.one_apply] at e

omit [Fintype T] [Fintype S] [Fintype V] in
theorem fibre_aff {A : T × S → Module.End 𝔽 V} (a : Aff A) (t : T) (r : S ≃ₗ[𝔽] S) (v : S) :
    Aff (fun s => A (t,r s + v)) := by
  apply a.comp (k := fun s => (t,r s + v))
  intro s i j
  dsimp only
  ext <;> simp [map_add,add_left_comm,add_comm,ZModModule.add_self]

omit [Fintype V] in
theorem retain {A B : T × S → Module.End 𝔽 V} (af : Aff A) (bf : Aff B)
    (den : Dense 16 (fun z => A z * B (bundle F R c z) = 1)) :
    Dense 4 (fun t => ∀ s, A (t,s) * B (bundle F R c (t,s)) = 1) := by
  apply den.fibres.mono
  intro t h
  have a : Aff (fun s => A (t,s)) := by simpa using fibre_aff af t (LinearEquiv.refl _ _) 0
  exact h.product a (fibre_aff bf (F t) (R t) (c t)) (fun _ e => e)

theorem Rigid.bundle_rule (ih : Rigid F V) : Rigid (bundle F R c) V := by
  intro A B J af bf den irr _ ax i ai
  let P := fun t => ∀ s, A (t,s) * B (bundle F R c (t,s)) = 1
  have d : Dense 4 P := retain af bf den
  obtain ⟨e,pe⟩ := d.exists_mem
  apply rebase (π := bundle F R c) af bf irr ax i ai (e,0) (pe 0)
  intro D G K da ga ok ds alt dx de
  by_contra nk
  let a := fun t => D (t,0)
  let b := fun t => G (F t,c t)
  let x := fun s => D (0,s) + D 0
  let u := fun s => G (0,R e s) + G 0
  let L := fun t => (R t).trans (R e).symm
  have f (t : T) (s : S) : D (t,s) = a t + x s := by
    simpa only [a,x,zero_add,Prod.mk_add_mk,add_zero] using da.split (0,s) (t,0) 0
  have g (t : T) (s : S) : G (bundle F R c (t,s)) = b t + u (L t s) := by
    simpa only [b,u,L,bundle,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
      zero_add,Prod.mk_add_mk,add_zero,add_comm (c t)] using
      ga.split (0,R t s) (F t,c t) 0
  have iv (t : T) (p : P t) (s : S) : (a t+x s)*(b t+u (L t s)) = 1 := by
    rw [← f,← g]
    exact ok _ (p s)
  have ab (t : T) (p : P t) : a t * b t = 1 := by
    simpa [a,b,bundle] using ok _ (p 0)
  have be : b e = 1 := by simpa [a,de] using ab e pe
  have dir : Directions x u := by
    constructor
    · intro s r
      simpa [x] using da.linear 0 (0,s) (0,r)
    · intro s r
      simpa [u] using ga.linear 0 (0,R e s) (0,R e r)
    intro s
    simpa [L,be,a,de] using iv e pe s
  have sa : Simple (fun z : T × S => a z.1 + x z.2) := by
    simp only [← f,Prod.mk.eta]
    exact ds
  have aa : Aff a := da.comp (Aff.of_add (f := fun t : T => (t,(0 : S))) (by simp))
  obtain ⟨zx,zu⟩ := layer dir aa d ab iv sa alt
    (fun t s => by rw [← f]; exact dx _) e de nk
  have fd (t : T) (s : S) : D (t,s) = a t := by rw [f,zx,add_zero]
  have gg (t : T) (s : S) : G (t,s) = G (t,0) := by
    have z := zu ((R e).symm s)
    simp only [u,LinearEquiv.apply_symm_apply] at z
    simpa [z] using ga.split (0,s) (t,0) 0
  have bg : Aff (fun t => G (t,0)) := ga.comp (Aff.of_add (f := fun t : T => (t,(0 : S))) (by simp))
  have red : Dense 16 (fun t => a t * G (F t,0) = 1) := by
    apply Dense.drop (S := S)
    apply den.mono
    rintro ⟨t,s⟩ h
    have z := ok (t,s) h
    rw [fd,g,zu,add_zero,show b t = _ from gg (F t) (c t)] at z
    exact z
  have sim : Simple a := by
    intro H cl
    apply ds
    rintro ⟨t,s⟩
    rw [fd]
    exact cl t
  exact nk (ih a _ K aa bg red sim alt (fun t => dx (t,0)) e de)

end Isotropy
end CubicBentDuals
