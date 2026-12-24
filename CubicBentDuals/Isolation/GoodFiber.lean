import CubicBentDuals.Isolation.ShearData

/-!
# Building the input of the strict rank argument

Use a single forward polar for the whole affine support. After the
corrections, adding any two reverse contractions cancels
this common form. The cardinality of the good set is unchanged by
indexing its points in the direction of the support.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V W Λ Z : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
  [AddCommGroup Λ] [Module 𝔽 Λ] [AddCommGroup Z] [Module 𝔽 Z]
  [Fintype V] [Fintype W] [FiniteDimensional 𝔽 Z]

/-- Kernel on the child with the last slot still ambient. -/
def ambientKer (U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (i : V →ₗ[𝔽] W) (s : V) :=
  (LinearMap.ker (U (i s))).comap i

namespace ShearData

variable {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {i : V →ₗ[𝔽] W}
  {j : Λ →ₗ[𝔽] W} {τ : Equiv.Perm Λ} {d : ℕ} (D : ShearData U i j τ d Z)

omit [Fintype W] in
theorem assemble (J : V ≃ₗ[𝔽] Dual 𝔽 V) (S G : Finset V) (sub : G ⊆ S)
    (K : Submodule 𝔽 V) (par : Parallel J S K) (m r : ℕ) (card : S.card = 2^m)
    (H : Submodule 𝔽 W) (codim : finrank 𝔽 H + m = finrank 𝔽 W + r)
    (C : LinearMap.BilinForm 𝔽 H)
    (corrected : ∀ v ∈ G, ∃ (β : Dual 𝔽 Z) (P : LinearMap.BilinForm 𝔽 H),
      finrank 𝔽 (LinearMap.range P) = r ∧ (U (i v + D.X β)).restrict H = C + P) :
    ∃ F : Fiber U i d m r, F.A.card = G.card := by
  let Q := K.dualAnnihilator.map J.symm.toLinearMap
  have dim : finrank 𝔽 Q = m := by
    unfold Q
    rw [J.symm.finrank_map_eq]
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) (par.1.symm.trans card)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by rw [card]; positivity)
  let a (q : Q) := p + (q:V)
  let A := univ.filter fun q : Q => a q ∈ G
  have count : A.card = G.card := by
    apply translate_count
    exact fun w hw => ⟨J (w-p), par.2 _ (sub hw) _ hp, J.symm_apply_apply _⟩
  have exists_forms (q : Q) : ∃ (β : Dual 𝔽 Z) (P : LinearMap.BilinForm 𝔽 H), q ∈ A →
      finrank 𝔽 (LinearMap.range P) = r ∧ (U (i (a q) + D.X β)).restrict H = C + P := by
    by_cases h : q ∈ A
    · obtain ⟨β,P,hP⟩ := corrected (a q) (mem_filter.mp h).2
      exact ⟨β,P,fun _ => hP⟩
    · exact ⟨0,0,fun e => (h e).elim⟩
  choose β P ok using exists_forms
  let x (q : Q) := D.X (β q)
  refine ⟨⟨Q,dim,inferInstance,A,H,codim,P,x,?_,?_,fun q h => (ok q h).1,?_⟩,count⟩
  · intro eq v
    have hw := D.width
    have hz : finrank 𝔽 (Dual 𝔽 Z) = 0 := by rw [Subspace.dual_finrank_eq]; omega
    have := finrank_zero_iff.mp hz
    unfold x
    rw [Subsingleton.elim (β v) 0, map_zero]
  · intro v s hs eq
    apply hs
    apply Subtype.ext
    apply (D.independent s (β v + β (v+s)) _).1
    rw [map_add, ← add_assoc]
    exact eq
  · intro v hv s hs
    have sum : i s + x v + x (v+s) =
        (i (a v) + x v) + (i (a (v+s)) + x (v+s)) := by
      rw [add_add_add_comm, ← map_add, show a (v+s) = a v + (s : V) from
        (add_assoc p (v:V) (s:V)).symm, ← add_assoc (a v), ZModModule.add_self, zero_add,
        add_assoc (i _)]
    rw [sum,map_add]
    change (U (i (a v) + D.X (β v))).restrict H +
      (U (i (a (v+s)) + D.X (β (v+s)))).restrict H = _
    rw [(ok v hv).2, (ok _ hs).2, add_add_add_comm, ZModModule.add_self C, zero_add]

include D in
/-- The actual good set on the minimizing row, with its rank-r forms
and correction directions. No assumption about signs on pairs of
fibers or about their relative positions is needed. -/
theorem good_fiber [Fintype Λ]
    (J : V ≃ₗ[𝔽] Dual 𝔽 V)
    (symm : ∀ a x y, U a x y = U a y x)
    (ambient : ∀ w ≠ 0, d ≤ finrank 𝔽 (LinearMap.range (U w)))
    (Q : V → W → 𝔽)
    (quad : ∀ u a b, Q u (a+b) = Q u a + Q u b + Q u 0 + U (i u) a b)
    (A : V → V → Λ → ℝ)
    (entries : ∀ u v l, A u v l = (labelSum i (Q u) (J v) (j l) : ℝ) / Fintype.card V)
    (S : V → Finset V)
    (card : ∀ u, (S u).card = 2^(finrank 𝔽 V - finrank 𝔽 (ambientKer U i u)))
    (energy : ∀ u v, ∑ l, (A u v l)^2 = Fintype.card Λ * uniform (S u) v)
    (u : V) (par : Parallel J (S u) (ambientKer U i u)) (origin : ∀ l, A 0 u l = 0)
    (best : ∀ v ≠ 0, finrank 𝔽 (ambientKer U i v) ≤ finrank 𝔽 (ambientKer U i u))
    (half : finrank 𝔽 V ≤ 2 * finrank 𝔽 (ambientKer U i u))
    (pos : 0 < finrank 𝔽 (LinearMap.range ((U (i u)).comp i i))) :
    ∃ F : Fiber U i d (finrank 𝔽 V - finrank 𝔽 (ambientKer U i u))
      (finrank 𝔽 (LinearMap.range ((U (i u)).comp i i))),
      F.A.card = ((S u).filter fun v => 99/100 / (S u).card < score A τ u v).card := by
  let H (s : V) := fullFiber (U (i s)) i
  let m (s : V) := finrank 𝔽 V - finrank 𝔽 (ambientKer U i s)
  let r (s : V) := finrank 𝔽 (LinearMap.range ((U (i s)).comp i i))
  have codim (s : V) : finrank 𝔽 (H s) + m s = finrank 𝔽 W + r s :=
    fiber_codim _ _ (symm _)
  have least (v : V) (hv : v ≠ 0) : m u ≤ m v :=
    Nat.sub_le_sub_left (best v hv) _
  choose C P forms using fun s => ambient_rows (U (i s)) i (j.comp D.π)
    (symm _) (D.span s) (Q s) (quad s)
  have flat (s t : V) : SignedFlat (H s) (C s) (fun w => A s t (D.π w)) := by
    simp_rw [entries]
    exact (forms s).2.2.1 (J t)
  refine D.assemble J (S u) _ (filter_subset _ _) _ par (m u) (r u) (card u)
    (H u) (codim u) (C u) ?_
  intro v hv
  obtain ⟨mem,good⟩ := mem_filter.mp hv
  obtain ⟨eq,high,rev⟩ := good_energy A τ S m card energy u v origin least mem good
  have codim' : finrank 𝔽 (H v) + m u = finrank 𝔽 W + finrank 𝔽 (LinearMap.range (P v)) := by
    rw [← eq,(forms v).2.1]
    exact codim v
  have comparison := D.lemma204 ambient (m u) (r u) (by unfold m; omega) pos (codim u)
    (A u v) (A v u) (flat u v) (flat v u) high rev.le
  exact D.correct v (m u) (r u) (codim u) codim' (forms v).1 comparison

end ShearData
end CubicBentDuals
