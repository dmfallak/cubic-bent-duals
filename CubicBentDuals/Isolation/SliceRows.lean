import CubicBentDuals.Isolation.WideDerivative

/-!
# The signed rows of a translated inverse pair
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

variable {X Y : Type*} [AddCommGroup X] [Module 𝔽 X] [AddCommGroup Y] [Module 𝔽 Y]
  {F : X → Y} {G : Y → X}
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

namespace Slice
variable (S : Slice G V) (Q : Quad G)
 (J : V ≃ₗ[𝔽] Dual 𝔽 V)
open Propagation

def q (t : Y) (a z : V) := J a (S.f t z)

def T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V where
  toFun a := (S.quad Q 0).component (J a)
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

def E (a : V) := polarImage J (S.T Q J a)

theorem dim (a : V) : finrank 𝔽 (S.E Q J a) =
    finrank 𝔽 (LinearMap.range (S.T Q J a)) := image_dim J _

theorem ts (a x y : V) : S.T Q J a x y = S.T Q J a y x :=
  congrArg (J a) ((S.quad Q 0).sym x y)

theorem td (a x : V) : S.T Q J a x x = 0 := by
  change J a ((S.quad Q 0).pol x x) = 0
  rw [(S.quad Q 0).diag,map_zero]

theorem quadratic (t : Y) (a x y : V) :
    S.q J t a (x+y) = S.q J t a x + S.q J t a y + S.q J t a 0 + S.T Q J a x y := by
  have e := congrArg (J a) ((S.quad Q t).diff x y)
  rw [map_add,map_add,map_add,(S.quad Q t).sym] at e
  unfold q
  apply add_right_cancel (b := J a (S.f t x))
  rw [e]
  change _ = _ + J a ((S.quad Q t).pol x y) + _
  abel_nf
  simp [two_smul,ZModModule.add_self]

variable [Fintype V]

noncomputable def C (t : Y) (a v : V) := coefficient J (S.q J t a) v

theorem transpose (t : Y) (a v : V) : S.C J t a v = S.C J (t+S.b) v a := by
  rw [C,C,expansion,expansion,← Equiv.sum_comp (S.perm t)
    (fun z => phase (S.q J (t+S.b) v z + J a z))]
  congr 1
  apply sum_congr rfl
  intro x _
  change _ = phase (J v (S.f (t+S.b) (S.f t x)) + J a (S.f t x))
  rw [S.inv,add_comm]
  rfl

theorem balanced (t : Y) {a : V} (na : a ≠ 0) : S.C J t a 0 = 0 := by
  rw [S.transpose]
  have e : S.q J (t+S.b) 0 = diff (fun _ => 0) 0 := by ext; simp [diff,q]
  rw [C,e,zero_diff J _ a na]

theorem hit (t : Y) (a : V) : ∃ v, S.C J t a v ≠ 0 := exists_entry J _

theorem energy (t : Y) {a v : V} (hv : S.C J t a v ≠ 0) :
    S.C J t a v ^ 2 * 2^finrank 𝔽 (S.E Q J a) = 1 := by
  rw [S.dim]
  exact fixed_energy J _ _ (S.ts Q J a) (S.quadratic Q J t a) v hv

theorem matched (t : Y) {a v : V} (hv : S.C J t a v ≠ 0) :
    finrank 𝔽 (S.E Q J a) = finrank 𝔽 (S.E Q J v) := by
  have h := S.energy Q J t hv
  rw [S.transpose] at h hv
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (mul_left_cancel₀ (pow_ne_zero 2 hv) (h.trans (S.energy Q J _ hv).symm))

theorem coset (t : Y) {a v : V} (hv : S.C J t a v ≠ 0) (u : V) :
    S.C J t a (u+v) ≠ 0 ↔ u ∈ S.E Q J a := by
  have nz : labelSum LinearMap.id (S.q J t a) (J v) 0 ≠ 0 := by
    simpa [C,coefficient] using hv
  have h := allowed_frequencies (S.T Q J a) LinearMap.id (S.q J t a) (S.quadratic Q J t a)
    (S.ts Q J a) (J v) 0 nz (J (u+v))
  rw [map_add,add_assoc,ZModModule.add_self,add_zero] at h
  have e : mixed (S.T Q J a) LinearMap.id = S.T Q J a := by
    ext x y
    exact S.ts Q J a y x
  rw [E,mem_polarImage,← e,mixed_range]
  refine Iff.trans ?_ h
  constructor
  · intro n
    exact ⟨0,by simpa [C,coefficient,map_add] using n⟩
  rintro ⟨z,n⟩
  have k := move_child LinearMap.id (S.q J t a) (J u + J v) 0 z
  rw [LinearMap.id_apply,zero_add] at k
  rw [k] at n
  simpa [C,coefficient,map_add] using (mul_ne_zero_iff.mp n).2

theorem between (t : Y) {a v w : V} (hv : S.C J t a v ≠ 0) (hw : S.C J t a w ≠ 0) :
    v+w ∈ S.E Q J a :=
  (S.coset Q J t hw _).mp (by rwa [add_assoc,ZModModule.add_self,add_zero])

theorem product (t : Y) (v w z : V) :
    ∑ u, S.C J t v u * S.C J t w (z+u) = S.C J t (v+w) z := by
  unfold C
  rw [convolution]
  congr 1
  ext x
  simp [q]

end Slice

end Cutoff
end CubicBentDuals
