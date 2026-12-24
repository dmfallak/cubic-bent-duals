import CubicBentDuals.Isolation.BlockFloor

/-!
# Induction hypotheses and constant derivative directions
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

universe u
variable {V : Type u} [AddCommGroup V] [Module 𝔽 V] [Fintype V] {n : ℕ}

def Below (n : ℕ) : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module 𝔽 W] [Fintype W], 0 < finrank 𝔽 W →
    finrank 𝔽 W < n → ∀ e : Equiv.Perm W, Floor e 4 → Floor e.symm 4 → False

theorem Below.different (ih : Below.{u} n)
    {Y : Type u} [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]
    (pos : 0 < finrank 𝔽 V) (lt : finrank 𝔽 V < n)
    (e : V ≃ Y) (h : Floor e 4) (g : Floor e.symm 4) : False := by
  have c := Fintype.card_congr e
  rw [binary_card,binary_card] at c
  let L : V ≃ₗ[𝔽] Y := LinearEquiv.ofFinrankEq _ _ (Nat.pow_right_injective (by decide : 2 ≤ 2) c)
  let p := e.trans L.symm.toEquiv
  apply ih V pos lt p
  · exact push h LinearMap.id L.symm.toLinearMap Function.surjective_id L.symm.surjective
      (fun _ => rfl)
  exact push g L.symm.toLinearMap LinearMap.id L.symm.surjective Function.surjective_id
    (fun x => congrArg e.symm (L.apply_symm_apply x))

omit [Fintype V] in
theorem project_line (f : V → V) {h b : V} (step : ∀ x, f (x+h) = f x+b)
    {A B : Submodule 𝔽 V} (ca : IsCompl A (𝔽 ∙ h)) (cb : IsCompl B (𝔽 ∙ b)) (x : V) :
    let r := A.projectionOnto _ ca
    let s := B.projectionOnto _ cb
    s (f (r x)) = s (f x) := by
  intro r s
  obtain ⟨⟨z,y⟩,rfl⟩ := (A.prodEquivOfIsCompl _ ca).surjective x
  change s (f (r ((z:V)+y))) = s (f ((z:V)+y))
  rw [map_add,show r z = z from projectionOnto_apply_left ca z,
    show r y = 0 from projectionOnto_apply_right ca y,add_zero]
  obtain ⟨c,e⟩ := mem_span_singleton.mp y.property
  rw [← e]
  rcases (show ∀ t : 𝔽, t = 0 ∨ t = 1 by decide) c with rfl | rfl
  · simp
  rw [one_smul,step,map_add,show s b = 0 from projectionOnto_apply_right cb
    ⟨b,mem_span_singleton_self b⟩,add_zero]

theorem Below.no_step (ih : Below.{u} n) (dim : finrank 𝔽 V = n) (e : Equiv.Perm V)
    (hf : Floor e 4) (hg : Floor e.symm 4) {h b : V} (nh : h ≠ 0)
    (step : ∀ x, e (x+h) = e x+b) : False := by
  have rev (x : V) : e.symm (x+b) = e.symm x+h := by
    apply e.injective
    rw [e.apply_symm_apply,step,e.apply_symm_apply]
  obtain ⟨A,ca⟩ := (𝔽 ∙ h).exists_isCompl
  obtain ⟨B,cb⟩ := (𝔽 ∙ b).exists_isCompl
  let r := A.projectionOnto _ ca.symm
  let s := B.projectionOnto _ cb.symm
  have ra (a : A) : r a = a := projectionOnto_apply_left _ _
  have sb (b : B) : s b = b := projectionOnto_apply_left _ _
  have onto : Function.Surjective r := fun a => ⟨a,ra a⟩
  have surj : Function.Surjective s := fun a => ⟨a,sb a⟩
  have left (x : V) : s (e (r x)) = s (e x) := project_line e step ca.symm cb.symm x
  have right (x : V) : r (e.symm (s x)) = r (e.symm x) :=
    project_line e.symm rev cb.symm ca.symm x
  let p : A ≃ B := ⟨fun a => s (e a),fun b => r (e.symm b),
    fun a => by dsimp only; rw [right,e.symm_apply_apply,ra],
    fun y => by dsimp only; rw [left,e.apply_symm_apply,sb]⟩
  have size := finrank_add_eq_of_isCompl ca
  rw [finrank_span_singleton nh] at size
  have big : 4 ≤ finrank 𝔽 V := by
    obtain ⟨c,nc⟩ := Module.Projective.exists_dual_ne_zero 𝔽 nh
    obtain ⟨P,low⟩ := hf
    exact (low c (fun e => nc (LinearMap.congr_fun e h))).trans (LinearMap.finrank_range_le _)
  exact ih.different (by omega) (by omega) p (push hf r s onto surj left)
    (push hg s r surj onto right)

end Cutoff
end CubicBentDuals
