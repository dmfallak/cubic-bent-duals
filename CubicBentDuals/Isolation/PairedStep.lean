import CubicBentDuals.Isolation.ListBranch
import CubicBentDuals.Isolation.LiveSubspaces

/-!
# Realizing both paired alternatives on the printed phase lists
-/

namespace CubicBentDuals
open Finset Submodule
open Module hiding Basis
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Bridge

variable {n k p a m : ℕ}
  {W I : Type} [AddCommGroup W] [Module 𝔽 W] [AddCommGroup I] [Module 𝔽 I]

open Propagation Isotropy
variable {A : Family n k} {H D Z X C : Submodule 𝔽 W}
  (M : FamilyForms A W I) (q : RankZero.Axes M.J H D Z X C) (π : I → Z ≃ X)

variable [Fintype W] [Fintype I]

/-- First construct the word branch and identify its loss. At this point
either alternative can supply the child's final invariant. -/
theorem realize (pos : 0 < p) (hd : finrank 𝔽 H = p) (dd : finrank 𝔽 D = p)
    (ort : H ≤ perp M.J D)
    (laws : ∀ i, M.live i → RankZero.Laws M.J (M.f i) (M.g (M.F i)) H D (π i)) :
    ∃ (G : Family (finrank 𝔽 C) (k+p)) (d : Word p ≃ₗ[𝔽] Z),
      Nonempty (Family.Branch A G) ∧
      (∀ i z, pairedLoss q.K (child (M.f (M.σ i)) C.subtype Z.subtype (chart d z))
        (child (M.g (M.F (M.σ i))) q.k X.subtype (π (M.σ i) (chart d z))) =
        1 - (G.corr (appendBasis i z))^2) ∧
      (((∃ e : Z ≃ₗ[𝔽] X, Triangular (nextLabel M π e)) ∨
        (radical M.T C.subtype = ⊥ ∧ radical M.U q.k = ⊥)) → Admissible G) := by
  obtain ⟨h,t,hx⟩ := subspace_charts M.js q.cx hd
  obtain ⟨y,d,dz⟩ := subspace_charts M.js q.cz dd
  obtain ⟨l,r,kl⟩ := dual_charts q.K (p := finrank 𝔽 C) rfl
  have pair (w v) : q.K (chart l w) (chart r v) = bit (dotB w v) :=
    (q.symm _ _).trans (kl w v)
  obtain ⟨G,s⟩ := slices M q π d l r
  have sm := q.smaller ort (hd.symm ▸ pos)
  rw [M.dim] at sm
  let e := d.symm.trans t
  refine ⟨G,d,s.branch ort sm h y t hx dz pair laws,s.loss pair e,?_⟩
  rintro (⟨e',tr⟩ | both)
  · exact .mk (s.childForms pair e') (.inl tr)
  exact .mk (s.childForms pair e) (.inr both)

def Reduces (A : Family n k) : Prop :=
  ∃ p a, ∃ G : Family a (k+p), Admissible G ∧ Nonempty (Family.Branch A G)

/-- The triangular invariant survives the simultaneous rank-zero split. -/
theorem zero_step (tr : Triangular M.F)
    (nz : LinearMap.ker M.T ≠ ⊥ ∨ LinearMap.ker M.U ≠ ⊥)
    (bad : 2^18 * (univ.filter fun i => |A.corr i| < cutoff).card ≤ Fintype.card (Basis k)) :
    Reduces A := by
  have den : Isotropy.Dense 16 M.live :=
    (RankZero.live_density (corr := A.corr) bad).reindex M.σ.symm
  obtain ⟨s⟩ := RankZero.rank_zero_split M.js tr M.cf M.cg M.af M.ag nz den
    (fun i hi => lt_trans (M.small i hi) (by norm_num))
  obtain ⟨G,_,b,_,adm⟩ := realize M s.axes s.π s.pos rfl s.equal.symm s.ort s.laws
  exact ⟨_,_,G,adm (.inl ⟨s.L 0,s.triangular tr⟩),b⟩

end Bridge
end CubicBentDuals
