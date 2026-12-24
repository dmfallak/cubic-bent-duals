import CubicBentDuals.Isolation.Box

/-!
# The nonlinear descent on the original and reduced labels
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [AddCommGroup Z] [Module 𝔽 Z]
  {J : V ≃ₗ[𝔽] Dual 𝔽 V} {R : Submodule 𝔽 V} {D : Shear W Z}

variable {Y : Type*} [AddCommGroup Y] [Module 𝔽 Y]
  {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}

namespace Box
variable (e : ((Y × Z) × V × Dual 𝔽 Z) ≃ₗ[𝔽] W)

variable (h : Cubic F U) (l : Y → Z)
  (form : ∀ (r : Y × Z) v x, F (e (r,v,x)) = x (r.2 + l r.1) + F (e (r,v,0)))
  (b : Y)

def ambientShift : Shear W Z where
  z := z e
  L w := l (π e w).1
  b := j e (b,0)
  B β := U (X e β)
  fixed := by intro s t; simp
  quad := quad e h l form

def labels : Shear (Y × Z) Z where
  z := LinearMap.inr 𝔽 Y Z
  L r := l r.1
  b := (b,0)
  B β := (U (X e β)).comp (j e) (j e)
  fixed := by intro s t; simp
  quad := by
    intro β a s t
    have E := quad e h l form β (j e a) (j e s) (j e t)
    simp only [face,← map_add (j e),section_eq] at E
    exact E

@[simp] theorem label_shift (y : Y) (t : Z) :
    (labels e h l form b).perm (y,t) = (y+b,t+l y) := by
  simp [labels,Shear.perm]

theorem keep (w : W) : p e ((ambientShift e h l form b).perm w) = p e w := by
  change p e (w+z e _+j e _) = _
  simp

def data (d : ℕ) (width : d = finrank 𝔽 V + 2 * finrank 𝔽 Z) :
    ShearData U (i e) (j e) (labels e h l form b).perm d Z where
  π := π e
  section_eq := section_eq e
  span := by
    rintro v w
    obtain ⟨⟨r,t,x⟩,rfl⟩ := e.surjective w
    refine ⟨t,?_⟩
    rw [read,assemble,map_add,kills e h l form,add_zero]
  shear := ambientShift e h l form b
  acts := by
    intro w
    change π e (w+z e (l (π e w).1)+j e (b,0)) =
      π e w + (0,l (π e w).1) + (b,0)
    rw [map_add,map_add,section_eq,shift]
  X := X e
  independent := independent e
  component := by intro; rfl
  width := width

include h form in
theorem radical_blocks (x : V) (hx : x ∈ radical U (i e))
    (mixed : ∀ t v, U (i e x) (z e t) (i e v) = 0)
    (pure : ∀ t s, U (i e x) (z e t) (z e s) = 0)
    (t : Z) (v : V) (β : Dual 𝔽 Z) (s : Z) (u : V) (γ : Dual 𝔽 Z) :
    U (i e x) (e ((0,t),v,β)) (e ((0,s),u,γ)) = 0 := by
  have ee (t : Z) (v : V) (β : Dual 𝔽 Z) : e ((0,t),v,β) = z e t + i e v + X e β :=
    assemble e (0,t) v β
  have low : U (i e x) (i e v) (i e u) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) v) u
  have sym (w : W) : U (i e x) w (X e γ) = 0 := by rw [h.symm,kills e h l form]; rfl
  rw [ee,ee,map_add (U (i e x)),map_add (U (i e x)),kills e h l form,add_zero,LinearMap.add_apply]
  rw [map_add,map_add,map_add,map_add,sym,sym,pure,mixed,low,h.symm _ (i e v),mixed]
  simp

theorem exact_check [Fintype W] [Fintype Y] [Fintype V] [Fintype Z]
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x)
    (d : ℕ) (width : d = finrank 𝔽 V + 2 * finrank 𝔽 Z)
    (maximal : ∀ x : V, (∀ t v β s u γ,
      U (i e x) (e ((0,t),v,β)) (e ((0,s),u,γ)) = 0) → x = 0)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (ev : Even (finrank 𝔽 V))
    (r s : ℝ) (φ : Dual 𝔽 (Y × Z))
    (mag : s^2 * (Fintype.card V:ℝ)^3 = 1)
    (eq : (Fintype.card (Y × Z):ℝ) * r = ∑ a, s * (chi (φ a):ℝ) *
      pairedSum J (child F (i e) (j e) a) (child F (i e) (j e) ((labels e h l form b).perm a)))
    (near : 1 - 2/2^30 ≤ r) :
    r = 1 ∧ finrank 𝔽 V = 0 ∧
      ∃ c, ∀ a, c + φ a + F (j e a) + F (j e ((labels e h l form b).perm a)) = 0 :=
  residual_check h J js _ _ _ d (data e h l form b d width) (p e) (keep e h l form b)
    (fun x _ => rebase e l form x)
    (fun x hx m p' => maximal x (radical_blocks e h l form x hx m p'))
    ambient ev r s φ mag eq near

end Box

end CubicBentDuals
