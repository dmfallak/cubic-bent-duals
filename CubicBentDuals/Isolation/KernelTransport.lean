import CubicBentDuals.Isolation.KernelOperators

/-!
# Recovering kernel operators from two contractions

Fix a,b with disjoint kernels. A vector in the kernel at t is uniquely
specified by its images under both contractions. Those images depend
linearly on t on a dense set, so a single linear left inverse suffices.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  (T : V →ₗ[𝔽] LinearMap.BilinForm 𝔽 V)

private theorem extend_kernel (A : Finset V) (dense : 3 * Fintype.card V < 4 * A.card)
    (R : Module.End 𝔽 V) (zero : ∀ x ∈ A, T x (R x) = 0) (x : V) : T x (R x) = 0 := by
  let B (x y : V) := T x (R y) + T y (R x)
  have step (y : V) : T (y+x) (R (y+x)) = T y (R y) + T x (R x) + B y x := by
    simp only [B,map_add,LinearMap.add_apply]
    ac_rfl
  have pair (y : V) (hy : y ∈ A) (h : y+x ∈ A) : B y x = T x (R x) := by
    have e := step y
    rw [zero _ h,zero _ hy,zero_add] at e
    exact add_left_cancel (e.symm.trans (ZModModule.add_self _).symm)
  have vanish (z : V) : B z x = 0 := by
    obtain ⟨a,ha,hz,hx,hzx⟩ := LabelRank.square A dense z x
    have e := (pair _ hz hzx).trans (pair _ ha hx).symm
    have add : B (a+z) x = B a x + B z x := by
      simp only [B,map_add,LinearMap.add_apply]
      ac_rfl
    rw [add] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  obtain ⟨a,ha,hx,_⟩ := LabelRank.square A dense x 0
  exact (pair a ha hx).symm.trans (vanish a)

/-- Addition of kernels on a pair, in both directions used below. -/
def kernelPair (a b : V) : Prop :=
  LinearMap.ker (T (a+b)) ≤ LinearMap.ker (T a) ⊔ LinearMap.ker (T b) ∧
  LinearMap.ker (T a) ≤ LinearMap.ker (T (a+b)) ⊔ LinearMap.ker (T b)

omit [Fintype V] in
/-- For one parameter t the graph between a and b transports to
both of their graphs with t, with the same t-component. -/
private theorem transport (a b t : V)
    (disAB : Disjoint (LinearMap.ker (T a)) (LinearMap.ker (T b)))
    (ind : Disjoint (LinearMap.ker (T a) ⊔ LinearMap.ker (T b)) (LinearMap.ker (T t)))
    (ab : kernelPair T (a+b) t)
    (at' : kernelPair T (a+t) b) (bt : kernelPair T (b+t) a)
    (ac : kernelPair T a t) (bc : kernelPair T b t)
    (w u : V) (hw : w ∈ LinearMap.ker (T a)) (hu : u ∈ LinearMap.ker (T b))
    (he : w+u ∈ LinearMap.ker (T (a+b))) :
    ∃ v, T t v = 0 ∧ T a v = T t w ∧ T b v = T t u := by
  let K (x : V) := LinearMap.ker (T x)
  obtain ⟨z,hz,v,hv,eq⟩ := mem_sup.mp (ab.2 he)
  have sum : w+u+v = z := by rw [← eq,add_assoc,ZModModule.add_self,add_zero]
  have left (x y : V) (dis : Disjoint (K x) (K y)) (s r : V)
      (hs : s ∈ K x) (hr : r ∈ K y)
      (direct : Disjoint (K x ⊔ K y) (K t)) (az : s+r+v = z)
      (add : z ∈ K (x+t) ⊔ K y) (lean : K (x+t) ≤ K x ⊔ K t) : T x v = T t s := by
    obtain ⟨p,hp,q,hq,eq'⟩ := mem_sup.mp add
    obtain ⟨l,hl,m,hm,dec⟩ := mem_sup.mp (lean hp)
    have e : (s+l) + (r+q) = v+m := by
      rw [← dec] at eq'
      have sum' : s+r+v = l+m+q := az.trans eq'.symm
      rw [add_add_add_comm,← add_assoc,show s+r+l = q+(v+m) by
        have e : s+r = l+m+q+v := by rw [← sum',add_assoc,ZModModule.add_self,add_zero]
        rw [e,show l+m+q+v+l = (l+l)+(q+(v+m)) by ac_rfl,ZModModule.add_self,zero_add],
        add_right_comm,ZModModule.add_self,zero_add]
    have el := (K x).add_mem hs hl
    have er := (K y).add_mem hr hq
    have zero := Submodule.disjoint_def.mp direct _ (mem_sup.mpr
      ⟨_,el,_,er,rfl⟩) (e.symm ▸ (K t).add_mem hv hm)
    have eql : s+l = r+q := add_right_cancel (zero.trans (ZModModule.add_self _).symm)
    have zl := Submodule.disjoint_def.mp dis _ el (eql.symm ▸ er)
    have ls : l = s := add_left_cancel (zl.trans (ZModModule.add_self _).symm)
    have mv : m = v := add_left_cancel ((e.symm.trans zero).trans (ZModModule.add_self _).symm)
    rw [← dec,ls,mv] at hp
    have e' := LinearMap.mem_ker.mp hp
    rw [map_add T,LinearMap.add_apply,map_add,map_add,LinearMap.mem_ker.mp hs,
      LinearMap.mem_ker.mp hv,zero_add,add_zero] at e'
    exact add_right_cancel (e'.trans (ZModModule.add_self _).symm)
  refine ⟨v,LinearMap.mem_ker.mp hv,?_,?_⟩
  · apply left a b disAB w u hw hu ind sum _ ac.1
    · exact at'.1 (by rw [add_right_comm]; exact hz)
  · apply left b a disAB.symm u w hu hw (by rw [sup_comm]; exact ind)
      (by rw [add_comm u]; exact sum) _ bc.1
    · exact bt.1 (by rw [add_comm _ a,← add_assoc]; exact hz)

/-- Two fixed transverse directions and dense third directions suffice.
No majority correction or singular-line theorem is assumed. -/
theorem transport_cutoff (symm : ∀ x y z, T x y z = T x z y) (flip : ∀ x y, T x y = T y x)
    (diag : ∀ x, T x x = 0)
    (k : ℕ) (pos : 0 < k) (bound : ∀ x ≠ 0, finrank 𝔽 (LinearMap.ker (T x)) ≤ k)
    (a b : V) (dim : finrank 𝔽 (LinearMap.ker (T (a+b))) = k)
    (base : kernelPair T a b) (dis : Disjoint (LinearMap.ker (T a)) (LinearMap.ker (T b)))
    (A : Finset V) (dense : 3 * Fintype.card V < 4 * A.card)
    (ind : ∀ t ∈ A, Disjoint (LinearMap.ker (T a) ⊔ LinearMap.ker (T b)) (LinearMap.ker (T t)))
    (pairs : ∀ t ∈ A, kernelPair T (a+b) t ∧ kernelPair T (a+t) b ∧ kernelPair T (b+t) a ∧
      kernelPair T a t ∧ kernelPair T b t) : finrank 𝔽 V ≤ 3*k := by
  let K (x : V) := LinearMap.ker (T x)
  let E := K (a+b)
  let f := (T a).prod (T b)
  obtain ⟨L,hL⟩ := f.exists_leftInverse_of_injective (by
    apply eq_bot_iff.mpr
    intro y hy
    have e : (T a y,T b y) = (0,0) := LinearMap.mem_ker.mp hy
    exact Submodule.disjoint_def.mp dis y (LinearMap.mem_ker.mpr (congrArg Prod.fst e))
      (LinearMap.mem_ker.mpr (congrArg Prod.snd e)))
  let g : (K a × K b) →ₗ[𝔽] V :=
    ((K a).subtype.comp (LinearMap.fst 𝔽 _ _)) + ((K b).subtype.comp (LinearMap.snd 𝔽 _ _))
  obtain ⟨D,hD⟩ := g.exists_leftInverse_of_injective (by
    apply eq_bot_iff.mpr
    rintro ⟨x,y⟩ h
    have e : (x:V) + (y:V) = 0 := LinearMap.mem_ker.mp h
    have same : (x:V) = (y:V) := add_right_cancel (e.trans (ZModModule.add_self _).symm)
    have hz := Submodule.disjoint_def.mp dis _ x.property (same.symm ▸ y.property)
    exact Prod.ext (Subtype.ext hz) (Subtype.ext (same.symm.trans hz)))
  let p : E →ₗ[𝔽] V := (K a).subtype.comp ((LinearMap.fst 𝔽 _ _).comp (D.comp E.subtype))
  let q : E →ₗ[𝔽] V := (K b).subtype.comp ((LinearMap.snd 𝔽 _ _).comp (D.comp E.subtype))
  have dec (e : E) : p e + q e = (e:V) := by
    obtain ⟨x,hx,y,hy,h⟩ := mem_sup.mp (base.1 e.property)
    let v : K a × K b := (⟨x,hx⟩,⟨y,hy⟩)
    change g (D e) = (e:V)
    rw [show (e:V) = g v from h.symm,show D (g v) = v from LinearMap.congr_fun hD v]
  let R : E →ₗ[𝔽] Module.End 𝔽 V := {
    toFun e := L.comp ((T.flip (p e)).prod (T.flip (q e)))
    map_add' e e' := by
      apply LinearMap.ext
      intro t
      simp only [LinearMap.comp_apply,LinearMap.prod_apply,
        map_add,LinearMap.add_apply]
      exact map_add L (T t (p e),T t (q e)) (T t (p e'),T t (q e'))
    map_smul' c e := by
      apply LinearMap.ext
      intro t
      simp only [LinearMap.comp_apply,LinearMap.prod_apply,
        map_smul,LinearMap.smul_apply,RingHom.id_apply]
      exact map_smul L c (T t (p e),T t (q e)) }
  have good (e : E) (t : V) (ht : t ∈ A) :
      T t (R e t) = 0 ∧ T (a+b) (R e t) = T t e := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pairs t ht
    obtain ⟨v,hv,hp,hq⟩ := transport T a b t dis (ind t ht) h₁ h₂ h₃ h₄ h₅
      (p e) (q e) (D e).1.property (D e).2.property (by rw [dec]; exact e.property)
    have e' : R e t = v := by
      change L (T t (p e),T t (q e)) = v
      rw [← hp,← hq]
      exact LinearMap.congr_fun hL v
    rw [e']
    refine ⟨hv,?_⟩
    rw [map_add,LinearMap.add_apply,hp,hq,← map_add,dec]
  by_contra! lt
  have inj : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro e he
    change e = 0
    by_contra ne
    have van (t : V) (ht : t ∈ A) : T e t = 0 := by
      rw [flip,← (good e t ht).2,LinearMap.mem_ker.mp he,LinearMap.zero_apply,map_zero]
    have all : K (e:V) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      obtain ⟨v,hv,hvx,_⟩ := LabelRank.square A dense x 0
      have z := van _ hvx
      rw [map_add,van _ hv,zero_add] at z
      exact LinearMap.mem_ker.mpr z
    have hi : finrank 𝔽 (K (e:V)) ≤ k := bound _ (by exact_mod_cast ne)
    rw [all,finrank_top] at hi
    omega
  exact (not_le.mpr lt) (operator_cutoff T symm flip diag k pos bound dim R inj
    (fun e => extend_kernel T A dense _ (fun t ht => (good e t ht).1)))

end CubicBentDuals
