import CubicBentDuals.Isolation.TriangularLayer

/-!
# Triangular permutations and simple systems
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

universe u

/-- Triangular relabelings. The two coordinate charts may be chosen
independently. Inner linear parts and offsets are arbitrary functions
of the outer label. Identity blocks may have any dimension. -/
inductive Triangular : {I : Type u} → [AddCommGroup I] → [Module 𝔽 I] → [Fintype I] →
    (I → I) → Prop where
  | identity {I : Type u} [AddCommGroup I] [Module 𝔽 I] [Fintype I] :
      Triangular (id : I → I)
  | inner {T S : Type u} [AddCommGroup T] [Module 𝔽 T] [Fintype T]
      [AddCommGroup S] [Module 𝔽 S] [Fintype S]
      {F : T → T} (p : Triangular F) (R : T → S ≃ₗ[𝔽] S) (c : T → S) :
      Triangular (bundle F R c)
  | chart {I T : Type u} [AddCommGroup I] [Module 𝔽 I] [Fintype I]
      [AddCommGroup T] [Module 𝔽 T] [Fintype T]
      {F : T → T} {π : I → I} (p : Triangular F) (e l : T ≃ₗ[𝔽] I)
      (eq : ∀ t, π (e t) = l (F t)) : Triangular π

variable {I : Type u} [AddCommGroup I] [Module 𝔽 I] [Fintype I] {π : I → I}

theorem Triangular.rigid [Fintype V] (h : Triangular π) : Rigid π V := by
  induction h with
  | identity =>
    intro A B J a b den irr alt ax i e
    have l : Dense 4 (fun r => A r * B r = 1) := by
      unfold Dense at *
      simp only [id_eq] at den
      omega
    exact affine_simple a b (l.product a b (fun _ q => q)) irr alt ax i e
  | inner _ _ _ ih => exact ih.bundle_rule
  | chart _ e l eq ih =>
    intro A B J a b den irr alt ax i k
    apply ih (fun t => A (e t)) (fun t => B (l t)) J
      (a.comp (Aff.of_add (map_add e))) (b.comp (Aff.of_add (map_add l))) _ _ alt
      (fun t => ax (e t)) (e.symm i) (by simpa using k)
    · apply (den.reindex e.toEquiv).mono
      intro t p
      simpa [eq] using p
    intro M cl
    apply irr
    intro j
    simpa using cl (e.symm j)

end Isotropy
end CubicBentDuals
