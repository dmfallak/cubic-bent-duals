import CubicBentDuals.Isolation.Fibers

/-!
# The two ranks and the mixed linear lift

Use the full ambient space for labels. The preimage H includes the child
directions and every silent coordinate. The label fiber in any chosen
complement is obtained by intersection. None of the arguments require
a nondegenerate child contraction.
-/

namespace CubicBentDuals
open Module Submodule
local notation "𝔽" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
  [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]

/-- The label-induced shift of a frequency, written in the dual of V. -/
def mixed (U : LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W) : W →ₗ[𝔽] Dual 𝔽 V :=
  ((LinearMap.comp U i).dualMap).comp (Dual.eval 𝔽 W)

variable (U : LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W)

omit [FiniteDimensional 𝔽 V] in
/-- Allowing all labels fills precisely the annihilator of the ambient
kernel on the child. -/
theorem mixed_range :
    LinearMap.range (mixed U i) = ((LinearMap.ker U).comap i).dualAnnihilator := by
  rw [mixed, LinearMap.range_comp_of_range_eq_top _ (Module.erange_coe 𝔽 W),
    LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  rfl

omit [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W] in
theorem child_map (symm : ∀ x y, U x y = U y x) :
    (mixed U i).comp i = U.comp i i := by
  ext x y
  exact symm (i y) (i x)

/-- Include V in the direction of a label fiber before choosing a
complement. Membership means that the linear shift can be absorbed
by moving the summation variable. -/
def fullFiber (U : LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W) :=
  (LinearMap.range (U.comp i i)).comap (mixed U i)

theorem fiber_codim (symm : ∀ x y, U x y = U y x) :
    finrank 𝔽 (fullFiber U i) + (finrank 𝔽 V - finrank 𝔽 ((LinearMap.ker U).comap i)) =
    finrank 𝔽 W + finrank 𝔽 (LinearMap.range (U.comp i i)) := by
  let H := fullFiber U i
  let F := mixed U i
  have incl : LinearMap.range (U.comp i i) ≤ LinearMap.range F := by
    rw [← child_map U i symm]
    exact LinearMap.range_comp_le_range _ _
  have ran : LinearMap.range (F.comp H.subtype) = LinearMap.range (U.comp i i) := by
    rw [LinearMap.range_comp, range_subtype]
    exact map_comap_eq_of_le incl
  have ker : (LinearMap.ker (F.comp H.subtype)).map H.subtype = LinearMap.ker F := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    · intro x hx
      have mem : x ∈ H := by
        change F x ∈ LinearMap.range _
        rw [LinearMap.mem_ker.mp hx]
        exact zero_mem _
      exact ⟨⟨x,mem⟩, hx, rfl⟩
  have first := (F.comp H.subtype).finrank_range_add_finrank_ker
  have second := F.finrank_range_add_finrank_ker
  rw [ran] at first
  rw [← ker, finrank_map_subtype_eq] at second
  have m : finrank 𝔽 ((LinearMap.ker U).comap i) + finrank 𝔽 (LinearMap.range F) =
      finrank 𝔽 V := by
    rw [show F = mixed U i from rfl, mixed_range]
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq _
  change finrank 𝔽 H + _ = _
  rw [← m, Nat.add_sub_cancel_left, ← first, ← second]
  ac_rfl

private theorem section_of_range {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] (A : X →ₗ[K] Y) :
    ∃ g : LinearMap.range A →ₗ[K] X, A.rangeRestrict.comp g = LinearMap.id :=
  A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict

omit [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W] in
/-- A linear lift chosen by a right inverse on the image. -/
theorem lift_exists :
    ∃ p : fullFiber U i →ₗ[𝔽] V, ∀ s, (U.comp i i) (p s) = mixed U i s := by
  let A := U.comp i i
  let H := fullFiber U i
  obtain ⟨g,hg⟩ := section_of_range A
  let f := ((mixed U i).comp H.subtype).codRestrict (LinearMap.range A) (fun s => s.property)
  refine ⟨g.comp f, fun s => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f s))

/-- A pullback cannot increase the rank of a bilinear form. -/
theorem pull_rank (F : LinearMap.BilinForm 𝔽 W) (j : V →ₗ[𝔽] W) :
    finrank 𝔽 (LinearMap.range (F.comp j j)) ≤ finrank 𝔽 (LinearMap.range F) := by
  change finrank 𝔽 (LinearMap.range (j.dualMap.comp (LinearMap.comp F j))) ≤ _
  rw [LinearMap.range_comp]
  exact (finrank_map_le _ _).trans (finrank_mono (LinearMap.range_comp_le_range _ _))


/-- The lift removes the mixed block. Its remainder has exactly the
rank of the child polar, even if the lift itself is not surjective. -/
theorem polar_decomposition (symm : ∀ x y, U x y = U y x) :
    ∃ p : fullFiber U i →ₗ[𝔽] V,
      let H := fullFiber U i
      let l := H.subtype + i.comp p
      let P := (U.comp i i).comp p p
      (∀ s t, U (l s) (i t) = 0) ∧
      U.restrict H = U.comp l l + P ∧
      finrank 𝔽 (LinearMap.range P) = finrank 𝔽 (LinearMap.range (U.comp i i)) := by
  obtain ⟨p, hp⟩ := lift_exists U i
  refine ⟨p, ?_⟩
  let H := fullFiber U i
  let l := H.subtype + i.comp p
  let P := (U.comp i i).comp p p
  have val (s : H) (t : V) : U (i (p s)) (i t) = U s (i t) :=
    (LinearMap.congr_fun (hp s) t).trans (symm _ _)
  have kill (s : H) (t : V) : U (l s) (i t) = 0 := by
    change U ((s : W) + i (p s)) (i t) = 0
    rw [map_add, LinearMap.add_apply, val, ZModModule.add_self]
  refine ⟨kill, ?_, le_antisymm (pull_rank (U.comp i i) p) ?_⟩
  · ext s t
    change U s t = U (l s) ((t : W) + i (p t)) + U (i (p s)) (i (p t))
    rw [map_add, kill, add_zero, symm (i (p s)) (i (p t)), val, symm (t : W) (i (p s))]
    change U s t = U ((s : W) + i (p s)) t + U (i (p s)) t
    rw [map_add, LinearMap.add_apply, add_assoc, ZModModule.add_self, add_zero]
  · have mem (x : V) : i x ∈ H := by
      change mixed U i (i x) ∈ LinearMap.range (U.comp i i)
      exact ⟨x, LinearMap.congr_fun (child_map U i symm).symm x⟩
    let j := i.codRestrict H mem
    have e : P.comp j j = U.comp i i := by
      ext x y
      change U (i (p (j x))) (i (p (j y))) = U (i x) (i y)
      rw [val]
      change U (i x) (i (p (j y))) = _
      rw [symm, val]
      exact symm _ _
    have := pull_rank P j
    rw [e] at this
    exact this

end CubicBentDuals
