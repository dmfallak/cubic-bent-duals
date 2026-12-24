import CubicBentDuals.Isolation.Triangular

/-!
# Compression between consecutive invariant subspaces
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Isotropy

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- A linear representative for the quotient W/H, extended to the entire
space so that even the exceptional inverse candidates can be compressed. -/
structure Section (H W Y : Submodule 𝔽 V) (p : V →ₗ[𝔽] Y) : Prop where
  sub : Y ≤ W
  ret : ∀ y : Y, p y = y
  kill : ∀ v ∈ H, p v = 0
  diff : ∀ v ∈ W, v + (p v : V) ∈ H

variable {H W Y : Submodule 𝔽 V} {p : V →ₗ[𝔽] Y}

theorem section_exists (le : H ≤ W) : ∃ (Y : Submodule 𝔽 V) (p : V →ₗ[𝔽] Y), Section H W Y p := by
  obtain ⟨C,h⟩ := H.exists_isCompl
  let Y := C ⊓ W
  obtain ⟨D,k⟩ := Y.exists_isCompl
  let p := (Y.projectionOnto D k) ∘ₗ C.subtype ∘ₗ C.projectionOnto H h.symm
  have ret (y : Y) : p y = y := by
    simp only [p,LinearMap.comp_apply,projectionOnto_apply_of_mem_left h.symm y.property.1,
      Submodule.subtype_apply,projectionOnto_apply_left]
  have kill (v) (hv : v ∈ H) : p v = 0 := by
    simp [p,projectionOnto_apply_of_mem_right h.symm hv]
  refine ⟨Y,p,inf_le_right,ret,kill,?_⟩
  intro v hv
  have eq : H ⊔ Y = W := by
    rw [show Y = C ⊓ W from rfl,← sup_inf_assoc_of_le C le,h.sup_eq_top,top_inf_eq]
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (eq.ge hv)
  rw [map_add,kill _ hx,zero_add,show p y = ⟨y,hy⟩ from ret ⟨y,hy⟩]
  change x+y+y ∈ H
  rwa [add_assoc,ZModModule.add_self,add_zero]

def compress (p : V →ₗ[𝔽] Y) (f : Module.End 𝔽 V) : Module.End 𝔽 Y := p ∘ₗ f ∘ₗ Y.subtype

theorem compress_add (p : V →ₗ[𝔽] Y) (f g : Module.End 𝔽 V) :
    compress p (f+g) = compress p f + compress p g := by
  ext y
  simp [compress]

variable {I : Type*} {A : I → Module.End 𝔽 V}
namespace Section
variable (s : Section H W Y p)
include s

theorem descend {f : Module.End 𝔽 V} (sf : Stable f H) (v : V) (hv : v ∈ W) :
    p (f v) = compress p f (p v) := by
  apply cancel
  change p (f v) + p (f (p v)) = 0
  rw [← map_add,← map_add]
  exact s.kill _ (sf (s.diff v hv))

theorem unit : compress p 1 = 1 := LinearMap.ext s.ret

theorem product {f g : Module.End 𝔽 V} (sf : Stable f H) (sg : Stable g W) (eq : f * g = 1) :
    compress p f * compress p g = 1 := by
  apply LinearMap.ext
  intro y
  change compress p f (p (g y)) = y
  rw [← s.descend sf _ (sg (s.sub y.property)),← Module.End.mul_apply,eq,
    Module.End.one_apply,s.ret]

theorem simple (ch : ClosedFor A H) (cw : ClosedFor A W) (le : H ≤ W)
    (gap : ∀ L, H < L → L ≤ W → ClosedFor A L → W ≤ L) :
    Simple (fun i => compress p (A i)) := by
  intro M cm nm
  let L := W ⊓ M.comap p
  have hl : H ≤ L := fun v hv => ⟨le hv,show p v ∈ M by rw [s.kill v hv]; exact zero_mem _⟩
  have lt : H < L := by
    apply lt_of_le_not_ge hl
    intro l
    obtain ⟨y,hy,ny⟩ := (Submodule.ne_bot_iff _).mp nm
    have h : (y : V) ∈ L :=
      ⟨s.sub y.property,show p y ∈ M by rwa [s.ret]⟩
    exact ny ((s.ret y).symm.trans (s.kill _ (l h)))
  have c : ClosedFor A L := by
    intro i v hv
    refine ⟨cw i hv.1,show p (A i v) ∈ M from ?_⟩
    rw [s.descend (ch i) v hv.1]
    exact cm i hv.2
  apply eq_top_iff.mpr
  intro y _
  have a : p y ∈ M := (gap L lt inf_le_left c (s.sub y.property)).2
  rwa [s.ret] at a
end Section

end Isotropy
end CubicBentDuals
