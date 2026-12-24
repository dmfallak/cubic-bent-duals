import CubicBentDuals.Isolation.TensorSpan

/-!
# The two direction spaces are determined by the third tensors
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2
namespace Cutoff

open Propagation
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Fintype W]
  {J : W ≃ₗ[𝔽] Dual 𝔽 W} {f g : W → 𝔽}
  {T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W} {d : ℕ}

def directions (J : W ≃ₗ[𝔽] Dual 𝔽 W)
    (T U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W) (a : W) :=
  imagesOf J U (polarImage J (T a))

variable {a : W} (h : ExactRows J f g T U 2) (ha : a ∈ minima T 2)
include h ha

theorem hull_fixed :
    hull J f U a = directions J T U a ∧ finrank 𝔽 (directions J T U a) = 3 := by
  have dim := (three_bit_block h ha (by decide)).2.1
  have high := span_lower J h.cg h.hi (L := polarImage J (T a))
    (by rw [image_dim,((mem_minima _ _ _).mp ha).2])
  change 3 ≤ finrank 𝔽 (directions J T U a) at high
  have sub : directions J T U a ≤ hull J f U a := by
    apply images_le.mpr
    intro u hu
    obtain ⟨v,hv⟩ := exists_entry J (diff f a)
    have hw := (support_add J h.cf hv u).mpr hu
    rintro _ ⟨x,rfl⟩
    have l : J.symm (U v x) ∈ hull J f U a := into_hull hv ⟨x,rfl⟩
    have r : J.symm (U (u+v) x) ∈ hull J f U a := into_hull hw ⟨x,rfl⟩
    rw [map_add,LinearMap.add_apply,map_add] at r
    exact (Submodule.add_mem_iff_left _ l).mp r
  have eq := eq_of_le_of_finrank_le sub (by omega)
  exact ⟨eq.symm,eq.symm ▸ dim⟩

theorem period_fixed {X : Submodule 𝔽 W} (D : Labels J f (hull J f U a) X) :
    stabilizer D.l = perp J (imagesOf J T (directions J T U a)) ∧
    finrank 𝔽 (imagesOf J T (directions J T U a)) = 3 := by
  let H := hull J f U a
  let R := stabilizer D.l
  have size : finrank 𝔽 H = 3 := (three_bit_block h ha (by decide)).2.1
  have le : imagesOf J T H ≤ perp J R := by
    apply images_le.mpr
    intro b hb z hz
    rw [mem_perp]
    intro u hu
    have k : u ∈ LinearMap.ker (T b) := by
      rw [LinearMap.mem_ker]
      ext x
      have e (w : W) : diff f b (w+u) = diff f b w := by
        rw [D.rep _ b hb,D.rep w b hb,show D.l (w+u) = D.l w from hu w]
      change T b u x = 0
      rw [h.cf.symm,← second_diff _ _ (h.cf b) x u 0,zero_add,e x,e 0,
        ZModModule.add_self,zero_add,ZModModule.add_self]
    rw [← perp_image J h.cf h.js,mem_perp] at k
    rw [h.js]
    exact k _ hz
  have big := span_lower J h.cf h.lo (L := H) (by omega)
  have l := dim_perp J R
  have d := dim_perp J H
  have m := finrank_add_eq_of_isCompl D.compl
  have p := h.period_bound ha (by decide) D
  change finrank 𝔽 X + finrank 𝔽 (perp J H) = _ at m
  change _ ≤ finrank 𝔽 X + finrank 𝔽 R at p
  have sub := finrank_mono le
  have eq := eq_of_le_of_finrank_le le (by omega)
  rw [← (hull_fixed h ha).1]
  change R = perp J (imagesOf J T H) ∧ finrank 𝔽 (imagesOf J T H) = 3
  rw [eq,double_perp h.js]
  exact ⟨rfl,by omega⟩

end Cutoff
end CubicBentDuals
