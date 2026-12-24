import CubicBentDuals.Isolation.InvariantSpaces

/-!
# Alternation on a minimal module for commuting operators
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {ι : Type*} {G : ι → Module.End 𝔽 V} {N : Submodule 𝔽 V}
variable {J : LinearMap.BilinForm 𝔽 V} {f g : Module.End 𝔽 V}

def Adj (J : LinearMap.BilinForm 𝔽 V) (f : Module.End 𝔽 V) : Prop :=
  ∀ v w, J (f v) w = J v (f w)

theorem Adj.add (h : Adj J f) (k : Adj J g) : Adj J (f+g) := by
  intro v w
  simp [h v w,k v w]

theorem Adj.mul (h : Adj J f) (k : Adj J g) (c : Commute f g) : Adj J (f*g) := by
  intro v w
  rw [Module.End.mul_apply,h,k,← Module.End.mul_apply,c.eq]

theorem Adj.pow (h : Adj J f) (n : ℕ) : Adj J (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ => rfl
  | succ n ih => rw [pow_succ]; exact ih.mul h (Commute.refl f |>.pow_left _)

theorem symmetric (alt : ∀ v, J v v = 0) (v w : V) : J v w = J w v := by
  apply cancel
  rw [add_comm]
  simpa [map_add,alt] using alt (v+w)

theorem adj_of_alt (alt : ∀ v, J v v = 0) (a : ∀ v, J (f v) v = 0) : Adj J f := by
  intro v w
  rw [symmetric alt v]
  apply cancel
  rw [add_comm]
  simpa [map_add,a] using a (v+w)

variable (m : Minimal (fun L => L ≠ ⊥ ∧ ClosedFor G L) N)
  (c : ∀ i j, Commute (G i) (G j))
include m

theorem square_cancel (cf : ∀ i, Commute f (G i)) (cg : ∀ i, Commute g (G i))
    (fg : Commute f g) (sf : Stable f N) (sg : Stable g N)
    (e : ∀ v ∈ N, (f^2) v = (g^2) v) : ∀ v ∈ N, f v = g v := by
  have z (v) (hv : v ∈ N) : (f+g) ((f+g) v) = 0 := by
    rw [← Module.End.mul_apply,add_mul,mul_add,mul_add,fg.eq,add_assoc,
      ← add_assoc (g*f),ZModModule.add_self,zero_add,← sq,← sq,LinearMap.add_apply,e v hv,
      ZModModule.add_self]
  have k : ∃ v ∈ N, v ≠ 0 ∧ (f+g) v = 0 := by
    obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp m.1.1
    by_cases q : (f+g) v = 0
    · exact ⟨v,hv,nv,q⟩
    exact ⟨_,(sf.add sg) hv,q,z v hv⟩
  exact fun v hv => cancel (kill_min (f := f+g) m
    (fun i w _ => LinearMap.congr_fun ((cf i).add_left (cg i)).eq w) k v hv)

include c
variable [Fintype V]

/-- On a minimal module every generator acts as a fourth power of itself.
Cancel squarings from a collision of iterated fourth powers. -/
theorem fourth (i : ι) : ∃ n : ℕ, ∀ v ∈ N, (((G i ^ 2) ^ n) ^ 2) v = G i v := by
  let a := G i
  have step (r s : ℕ) (h : ∀ v ∈ N, (a^(r*2)) v = (a^(s*2)) v) :
      ∀ v ∈ N, (a^r) v = (a^s) v := by
    apply square_cancel m (fun j => (c i j).pow_left r) (fun j => (c i j).pow_left s)
      (((Commute.refl a).pow_left r).pow_right s) ((m.1.2 i).pow _) ((m.1.2 i).pow _)
    simpa only [pow_mul] using h
  have drop (r t : ℕ) (h : ∀ v ∈ N, (a ^ (4^(r+t+1))) v = (a ^ (4^r)) v) :
      ∀ v ∈ N, (a ^ (4^(t+1))) v = a v := by
    induction r with
    | zero => simpa using h
    | succ r ih =>
      apply ih
      apply step
      apply step
      rw [Nat.succ_add] at h
      change ∀ v ∈ N, (a^(4^((r+t+1)+1))) v = (a^(4^(r+1))) v at h
      rw [pow_succ (4 : ℕ) (r+t+1),pow_succ (4 : ℕ) r] at h
      simpa only [mul_assoc,show (2:ℕ)*2 = 4 by decide] using h
  let : Finite (Module.End 𝔽 V) := Finite.of_injective (fun f : Module.End 𝔽 V => (⇑f : V → V))
    (fun _ _ e => LinearMap.ext (congrFun e))
  obtain ⟨r,s,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ (4^n))
  obtain ⟨r,s,lt,e⟩ : ∃ r s : ℕ, r < s ∧ a ^ (4^s) = a ^ (4^r) := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨r,s,h,eq.symm⟩
    exact ⟨s,r,h,eq⟩
  let t := s-r-1
  rw [show s = r+t+1 by unfold t; omega] at e
  refine ⟨4^t,?_⟩
  have w := drop r t (fun v _ => LinearMap.congr_fun e v)
  rw [pow_succ (4 : ℕ) t] at w
  rw [← pow_mul,← pow_mul,show 2 * (4^t * 2) = 4^t * 4 by ring]
  exact w

/-- It is enough for the *squares* of the commuting generators to be
self-adjoint for the alternating form. -/
theorem minimal_isotropic (alt : ∀ v, J v v = 0) (ad : ∀ i, Adj J (G i ^ 2))
    (v : V) (hv : v ∈ N) (w : V) (hw : w ∈ N) : J v w = 0 := by
  by_cases nv : v = 0
  · simp [nv]
  let R : Set V := {z | ∃ P : Module.End 𝔽 V, Stable P N ∧ Adj J P ∧
    (∀ i, Commute P (G i)) ∧ (P^2) v = z}
  let H := Submodule.span 𝔽 R
  have sub : H ≤ N := Submodule.span_le.mpr (by
    rintro _ ⟨P,s,_,_,rfl⟩
    exact s.pow 2 hv)
  have ne : H ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨v,Submodule.subset_span
    (show v ∈ R from ⟨1,stable_one,fun _ _ => rfl,fun i => Commute.one_left _,by simp⟩),nv⟩
  have cl : ClosedFor G H := by
    intro i
    change H ≤ H.comap (G i)
    apply Submodule.span_le.mpr
    rintro _ ⟨P,s,a,q,rfl⟩
    obtain ⟨n,e⟩ := fourth m c i
    let Q := (G i ^ 2)^n
    have pq : Commute P Q := ((q i).pow_right 2).pow_right _
    apply Submodule.subset_span
    refine ⟨Q*P,(((m.1.2 i).pow 2).pow n).mul s,((ad i).pow n).mul a pq.symm,
      fun j => (((c i j).pow_left 2).pow_left n).mul_left (q j),?_⟩
    rw [pq.symm.mul_pow,Module.End.mul_apply]
    exact e _ (s.pow 2 hv)
  have le : H ≤ LinearMap.ker (J v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P,_,a,_,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,sq,Module.End.mul_apply,← a,alt]
  exact le (m.2 ⟨ne,cl⟩ sub hw)

end Isotropy
end CubicBentDuals
