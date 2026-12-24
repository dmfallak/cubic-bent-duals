import CubicBentDuals.Isolation.Transport

/-!
# Support addition and the common intersection of opposite polar images
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

namespace Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  (J : W ≃ₗ[𝔽] Dual 𝔽 W)
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {f g : W → 𝔽}

theorem exists_entry (q : W → 𝔽) : ∃ v, coefficient J q v ≠ 0 := by
  by_contra! h
  have e := coefficient_norm J q
  simp [h] at e

theorem sum_support (f : W → 𝔽) {a b v : W}
    (hv : coefficient J (diff f (a+b)) v ≠ 0) :
    ∃ w, coefficient J (diff f a) w ≠ 0 ∧ coefficient J (diff f b) (v+w) ≠ 0 := by
  have n : coefficient J (fun x => diff f a x + diff f b x) v ≠ 0 := by
    have eq : (fun x => diff f a x + diff f b x) = fun x => diff f (a+b) (a+x) := by
      funext x
      have k : a+x+(a+b) = x+b := by
        rw [add_comm a x,add_assoc,← add_assoc a,ZModModule.add_self,zero_add]
      simp only [diff]
      rw [k,add_comm a x]
      linear_combination ZModModule.add_self (f x)
    rw [eq]
    have h : labelSum LinearMap.id (diff f (a+b)) (J v) 0 ≠ 0 := by simpa [coefficient] using hv
    have e := move_child LinearMap.id (diff f (a+b)) (J v) 0 a
    rw [LinearMap.id_apply,zero_add] at e
    have k : labelSum LinearMap.id (diff f (a+b)) (J v) a ≠ 0 := by
      rw [e]
      exact mul_ne_zero (by unfold chi; split <;> norm_num) h
    have j : labelSum LinearMap.id (fun x => diff f (a+b) (a+x)) (J v) 0 ≠ 0 :=
      by simpa [labelSum] using k
    simpa [coefficient] using j
  rw [← convolution] at n
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨w,mul_ne_zero_iff.mp hw⟩

theorem in_coset (cf : Cubic f T) {a v w : W} (nv : coefficient J (diff f a) v ≠ 0)
    (nw : coefficient J (diff f a) w ≠ 0) : v+w ∈ polarImage J (T a) :=
  (support_add J cf nw _).mp (by rwa [add_assoc,ZModModule.add_self,add_zero])

theorem balanced_strict (cf : Cubic f T) {z : W} (bal : coefficient J (diff f z) 0 = 0)
    {H : Submodule 𝔽 W} (into : ∀ u, coefficient J (diff f z) u ≠ 0 → u ∈ H) :
    finrank 𝔽 (LinearMap.range (T z)) < finrank 𝔽 H := by
  obtain ⟨v,nv⟩ := exists_entry J (diff f z)
  rw [← image_dim J]
  apply finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ ?_
  · intro u hu
    have k := into _ ((support_add J cf nv u).mpr hu)
    simpa [add_assoc,ZModModule.add_self] using H.add_mem k (into _ nv)
  intro inc
  have e := (support_add J cf nv v).mpr (inc (into _ nv))
  rw [ZModModule.add_self,bal] at e
  exact e rfl

namespace ExactRows
variable {J} {d : ℕ} {a z : W} (h : ExactRows J f g T U d)
include h

theorem covered_hit (ha : a ∈ minima T d) (hz : covered J f U a z) :
    ∃ u ∈ polarImage J (T a), coefficient J (diff g u) z ≠ 0 ∧
      finrank 𝔽 (LinearMap.range (U u)) = finrank 𝔽 (LinearMap.range (T z)) := by
  obtain ⟨v,hv,hz'⟩ := id hz
  obtain ⟨m,e⟩ := h.matched ha hv
  have n : coefficient J (diff g v) a ≠ 0 := e ▸ hv
  have t : coefficient J (diff f (a+z)) v ≠ 0 := by
    rw [h.same (h.next_minimum ha hz) m,add_comm a]
    exact (support_add J h.cg n z).mpr hz'
  obtain ⟨w,nw,nz⟩ := sum_support J f t
  have hu := in_coset J h.cf hv nw
  have hit : coefficient J (diff g (v+w)) z ≠ 0 := by rwa [h.transport ha hu,ite_eq_left hz]
  exact ⟨_,hu,hit,h.transported_rank ha hu hit⟩

theorem intersection_zero (ha : a ∈ minima T d)
    (all : ∀ v, coefficient J (diff f a) v ≠ 0 → z ∈ polarImage J (U v)) : z = 0 := by
  by_contra nz
  obtain ⟨v,hv⟩ := exists_entry J (diff f a)
  have hz : covered J f U a z := ⟨v,hv,all v hv⟩
  have m := h.next_minimum ha hz
  have transfer (w : W) (nw : coefficient J (diff f a) w ≠ 0) :
      coefficient J (diff f (a+z)) w ≠ 0 := by
    obtain ⟨mw,e⟩ := h.matched ha nw
    rw [h.same m mw,add_comm a]
    exact (support_add J h.cg (show coefficient J (diff g w) a ≠ 0 from e ▸ nw) z).mpr (all _ nw)
  have inc : polarImage J (T a) ≤ polarImage J (T (a+z)) := by
    intro x hx
    exact (support_add J h.cf (transfer v hv) x).mp (transfer _ ((support_add J h.cf hv x).mpr hx))
  have eq := eq_of_le_of_finrank_le inc (by
    rw [image_dim,image_dim,((mem_minima _ _ _).mp ha).2,((mem_minima _ _ _).mp m).2])
  have lt : finrank 𝔽 (LinearMap.range (T z)) < finrank 𝔽 (polarImage J (T a)) := by
    apply balanced_strict J h.cf (h.covered_balanced ha hz nz)
    intro u nu
    have e : a+(a+z) = z := by rw [← add_assoc,ZModModule.add_self,zero_add]
    obtain ⟨w,nw,n'⟩ := sum_support J f (a := a) (b := a+z) (v := u) (by rwa [e])
    rw [eq]
    exact (support_add J h.cf (transfer _ nw) u).mp n'
  rw [image_dim,((mem_minima _ _ _).mp ha).2] at lt
  exact lt.not_ge (h.lo z nz)

end ExactRows

end Propagation
end CubicBentDuals
