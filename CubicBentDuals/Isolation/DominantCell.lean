import CubicBentDuals.Isolation.TranslatedGrowth

/-!
# A common image point from the signs of translated children

In the translated case compare the actual sign polars at any mixing
rank. Their kernels contain the ambient radical and the child space.
A level set of this kernel retains almost all its row mass and hence
has high density by the collision bound.
-/

namespace CubicBentDuals
open Finset Module Submodule
open scoped Classical
local notation "𝔽" => ZMod 2

variable {V W Y : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
  [AddCommGroup W] [Module 𝔽 W] [Fintype W] [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]

omit [Fintype W] in
private theorem translated_kernel {H K : Submodule 𝔽 W}
    {C : LinearMap.BilinForm 𝔽 H} {C' : LinearMap.BilinForm 𝔽 K}
    (e : H = K) (eq : C + (e.symm ▸ C' : LinearMap.BilinForm 𝔽 H) = 0) :
    polarKernel C = polarKernel C' := by
  subst K
  have h : C = C' := by
    ext x y
    have e : C x y + C' x y = 0 := LinearMap.congr_fun (LinearMap.congr_fun eq x) y
    exact add_right_cancel (e.trans (ZModModule.add_self _).symm)
  rw [h]

private theorem proper_kernel {H : Submodule 𝔽 W}
    (C P : LinearMap.BilinForm 𝔽 H) (B : LinearMap.BilinForm 𝔽 W)
    (dec : B.restrict H = C + P)
    (lt : finrank 𝔽 (LinearMap.range P) < finrank 𝔽 (LinearMap.range B)) :
    polarKernel C < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro top
  have eq := (equivMapOfInjective H.subtype H.subtype_injective (LinearMap.ker C)).finrank_eq
  change _ = finrank 𝔽 (polarKernel C) at eq
  rw [top,finrank_top] at eq
  have := (LinearMap.ker C).finrank_le
  have := H.finrank_le
  have zero := LinearMap.ker_eq_top.mp (eq_top_of_finrank_eq
    (show finrank 𝔽 (LinearMap.ker C) = finrank 𝔽 H by omega))
  have le := LabelRank.restore B H
  rw [dec,zero,zero_add] at le
  omega

private theorem cell_density (J : V ≃ₗ[𝔽] Dual 𝔽 V) (S : V → Finset V)
    (K : V → Submodule 𝔽 V) (swap : ∀ a b, a ∈ K b ↔ b ∈ K a)
    (large : 26 ≤ finrank 𝔽 V) (ev : Even (finrank 𝔽 V))
    (small : ∀ a ≠ 0, 3 * finrank 𝔽 (K a) ≤ finrank 𝔽 V)
    (A : Finset V) (ne : A.Nonempty) (nz : ∀ u ∈ A, u ≠ 0)
    (aff : ∀ u ∈ A, Parallel J (S u) (K u))
    (retain : ∀ u ∈ A, 99999/100000 ≤ ∑ v ∈ A, uniform (S u) v) :
    999 * Fintype.card V < 1000 * A.card := by
  by_contra! short
  apply load_bound A ne (99999/100000) (999/1000+1/1024)
    (by norm_num) (by norm_num) (fun u => uniform (S u)) retain
  intro u hu
  let k := finrank 𝔽 V / 3
  have inc := incidence K A u k swap (fun c hc => by have := small c hc; unfold k; omega)
  have cap : 1024 * 2^(finrank 𝔽 (K u) + k) ≤ Fintype.card V := by
    rw [binary_card,show 1024 = 2^10 by decide,← pow_add]
    have := small u (nz u hu)
    obtain ⟨d,hd⟩ := ev
    apply Nat.pow_le_pow_right (by decide)
    unfold k
    by_cases h : 30 ≤ finrank 𝔽 V
    · omega
    have : d = 13 ∨ d = 14 := by omega
    rcases this with rfl|rfl <;> omega
  refine (sum_le_sum (fun w hw => collision J (S u) (S w) (K u) (K w)
    (aff u hu) (aff w hw))).trans ?_
  have nat : 128000 * (∑ w ∈ A, 2^finrank 𝔽 ↥(K u ⊓ K w)) ≤ 127997 * Fintype.card V := by omega
  have cast : 128000 * (∑ w ∈ A, (2:ℝ)^finrank 𝔽 ↥(K u ⊓ K w)) ≤
      127997 * Fintype.card V := by exact_mod_cast nat
  linarith

omit [Fintype V] [AddCommGroup V] [Module 𝔽 V] in
private theorem good_mass (S A : Finset V) (G : V → Prop) [DecidablePred G] (ne : S.Nonempty)
    (dense : (1 - 100*(32/(2:ℝ)^30)) * S.card ≤ ((S.filter G).card:ℝ))
    (sub : S.filter G ⊆ A) :
    99999/100000 ≤ ∑ v ∈ A, uniform S v := by
  have sp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => by
    unfold uniform; split <;> positivity))
  rw [sum_congr rfl (g := fun _ => (1:ℝ) / S.card)
    (fun v hv => by simp [uniform,(mem_filter.mp hv).1]),sum_const,nsmul_eq_mul,
    ← mul_div_assoc,mul_one,le_div_iff₀ sp]
  linarith


/-- The common point needed in the capacity count. No reflection or
spectral mixing assumption on the induced transition is used. -/
theorem dominant_cell {F : W → 𝔽} {U : W →ₗ[𝔽] LinearMap.BilinForm 𝔽 W}
    {i : V →ₗ[𝔽] W} {j : Y →ₗ[𝔽] W} (cubic : Cubic F U)
    (chart : Chart i j) (proj : ∀ y, chart.π (j y) = y)
    (wide : finrank 𝔽 W < 2 * finrank 𝔽 V) (ev : Even (finrank 𝔽 V))
    (large : 26 ≤ finrank 𝔽 V)
    (ambient : ∀ w ≠ 0, finrank 𝔽 V ≤ finrank 𝔽 (LinearMap.range (U w)))
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (js : ∀ x y, J x y = J y x) (b : Y)
    (budget : ∑ y, pairedLoss J (child F i j y) (child F i j (y+b)) ≤
      16 / (2:ℝ)^30 * Fintype.card Y) :
    ∃ c : Dual 𝔽 W, c ≠ 0 ∧ (∀ v, c (i v) = 0) ∧
      999 * Fintype.card V < 1000 * (univ.filter fun x => c ∈ LinearMap.range (U (i x))).card := by
  let coords := chart.translated proj U b
  let τ := Equiv.addRight b
  let T := restrictThird U i
  have growth := cubic.translated_growth chart proj wide ev ambient J js b
    (budget.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  let f := child F i j
  let A (u v : V) (l : Y) := coefficient J (diff (f l) u) v
  let Q (u : V) := diff F (i u)
  have quad (u : V) := cubic (i u)
  have entries (u v : V) (l : Y) :
      A u v l = (labelSum i (Q u) (J v) (j l) : ℝ) / Fintype.card V :=
    child_entry i j J u v l
  have origin (u : V) (hu : u ≠ 0) (l : Y) : A 0 u l = 0 := zero_diff J _ _ hu
  have symm := cubic.symm
  have flip := cubic.flip
  let D := ambientKer U i
  choose S prop using fun u => label_energy (U (i u)) i j (Q u) J (quad u)
    (symm _) (coords.cover symm u)
  have aff (u : V) : Parallel J (S u) (D u) := (prop u).1
  have energy (u v : V) : ∑ l, (A u v l)^2 = Fintype.card Y * uniform (S u) v := by
    simp_rw [entries]
    exact (prop u).2 v
  have swap (a b : V) : a ∈ D b ↔ b ∈ D a := by
    change U (i b) (i a) = 0 ↔ U (i a) (i b) = 0
    rw [flip]
  have near (u : V) (hu : u ≠ 0) : 1 - 32 / (2:ℝ)^30 ≤ ∑ v, score A τ u v := by
    unfold score
    rw [← sum_div, le_div_iff₀ (by positivity), sum_comm]
    refine le_trans ?_ (sum_le_sum (fun l _ => paired_check J (f l) (f (τ l)) js u))
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    unfold f τ
    simp only [Equiv.coe_addRight]
    linarith only [budget]
  have card (u : V) :
      (S u).card = 2^(finrank 𝔽 V - finrank 𝔽 (D u)) := by
    rw [(aff u).1]
    have h : finrank 𝔽 (D u) + finrank 𝔽 (D u).dualAnnihilator = finrank 𝔽 V :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq (D u)
    change 2^finrank 𝔽 (D u).dualAnnihilator = _
    rw [← h, Nat.add_sub_cancel_left]
  have nonempty (u : V) : (S u).Nonempty :=
    card_pos.mp (by rw [card u]; positivity)
  have small (a : V) (ha : a ≠ 0) : 3 * finrank 𝔽 (D a) ≤ finrank 𝔽 V := by
    have sub : D a ≤ LinearMap.ker (T a) := by
      intro v hv
      apply LinearMap.mem_ker.mpr
      ext w
      change U (i a) (i v) (i w) = 0
      change U (i a) (i v) = 0 at hv
      rw [hv]
      rfl
    have hi := finrank_mono sub
    have := (T a).finrank_range_add_finrank_ker
    have lo : 2 * finrank 𝔽 V ≤ 3 * finrank 𝔽 (LinearMap.range (T a)) := growth a ha
    omega
  let H (s : V) := fullFiber (U (i s)) i
  let m (s : V) := finrank 𝔽 V - finrank 𝔽 (D s)
  choose C P forms using fun s => ambient_rows (U (i s)) i (j.comp coords.π)
    (symm _) (coords.span s) (Q s) (quad s)
  have flat (s t : V) : SignedFlat (H s) (C s) (fun w => A s t (coords.π w)) := by
    simp_rw [entries]
    exact (forms s).2.2.1 (J t)
  let tag := fun u => polarKernel (C u)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := 𝔽) (by omega)
  obtain ⟨x,nx⟩ := exists_ne (0:V)
  obtain ⟨s,hs,low⟩ := exists_min_image (univ.erase 0) m ⟨x,mem_erase.mpr ⟨nx,mem_univ _⟩⟩
  have ns := (mem_erase.mp hs).1
  let B := univ.filter (fun u => u ≠ 0 ∧ m u = m s ∧ tag u = tag s)
  have ne : B.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,ns,rfl,rfl⟩⟩
  have closed (u : V) (mem : u ∈ B) : 99999/100000 ≤ ∑ v ∈ B, uniform (S u) v := by
    obtain ⟨hu,hm,ht⟩ := (mem_filter.mp mem).2
    have least (v : V) (hv : v ≠ 0) : m u ≤ m v := by
      rw [hm]
      exact low _ (mem_erase.mpr ⟨hv,mem_univ _⟩)
    have reverse (v : V) : ∑ l, (A v u l)^2 ≤ Fintype.card Y * (1 / (S u).card : ℝ) := by
      by_cases hv : v = 0
      · subst v
        simp only [origin _ hu, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sum_const_zero]
        positivity
      rw [energy v]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold uniform
      split
      · have le : (S u).card ≤ (S v).card := by
          rw [card,card]
          exact Nat.pow_le_pow_right (by decide) (least v hv)
        exact one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr (nonempty u))
          (by exact_mod_cast le)
      · positivity
    apply good_mass (S u) B _ (nonempty u)
      (score_fraction _ A τ u (S u) (nonempty u) (energy u) reverse (near u hu))
    intro v hv
    obtain ⟨memV,good⟩ := mem_filter.mp hv
    have nz : v ≠ 0 := by
      rintro rfl
      simp [score,origin u hu] at good
      exact (not_lt_of_ge (by positivity)) good
    obtain ⟨eq,high,rev⟩ := good_energy A τ S m card energy u v (origin u hu) least memV good
    refine mem_filter.mpr ⟨mem_univ _,nz,eq.trans hm,Eq.trans ?_ ht⟩
    obtain ⟨score,le⟩ := project_score j coords.π coords.section_eq coords.shear.perm τ coords.acts
      (A u v) (A v u) high rev.le
    obtain ⟨e,β,hβ⟩ := compare_flats coords.shear (flat u v) (flat v u) score le
      (fun β h => (h (Subsingleton.elim _ _)).elim)
    have zero : (coords.shear.B β).restrict (H u) = 0 := by ext; rfl
    exact (translated_kernel e (hβ.trans zero)).symm
  have density := cell_density J S D swap large ev small B ne
    (fun u hu => (mem_filter.mp hu).2.1) (fun u _ => aff u) closed
  have strict : tag s < ⊤ := by
    apply proper_kernel (C s) (P s) (U (i s)) (forms s).1
    rw [(forms s).2.1]
    have lt : finrank 𝔽 (LinearMap.range (T s)) < finrank 𝔽 V := by
      have sub : LinearMap.ker (T s) ≠ ⊥ := by
        intro he
        have e : s ∈ LinearMap.ker (T s) := by
          apply LinearMap.mem_ker.mpr
          ext v
          change U (i s) (i s) (i v) = 0
          rw [cubic.diag]
          rfl
        rw [he] at e
        exact ns e
      have := (T s).finrank_range_add_finrank_ker
      have := mt Submodule.finrank_eq_zero.mp sub
      omega
    exact lt.trans_le (ambient _ (fun e => ns (chart.inj (e.trans (map_zero i).symm))))
  obtain ⟨c,nc,hc⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top strict inferInstance
  have vanish (w : W) (hw : w ∈ tag s) : c w = 0 := by
    have mem : c w ∈ (tag s).map c := ⟨w,hw,rfl⟩
    rw [hc] at mem
    exact mem
  refine ⟨c,nc,fun v => vanish (i v) ((forms s).2.2.2.1 ⟨v,rfl⟩),density.trans_le
    (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro u hu
  have eq := (mem_filter.mp hu).2.2.2
  have ker : LinearMap.ker (U (i u)) ≤ tag s := eq ▸ (forms u).2.2.2.2
  have ck : c ∈ (LinearMap.ker (U (i u))).dualAnnihilator :=
    by rw [mem_dualAnnihilator]; exact fun w hw => vanish w (ker hw)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have e : mixed (U (i u)) LinearMap.id = U (i u) := by
    ext x y
    exact symm _ y x
  rw [← e,mixed_range]
  exact ck

end CubicBentDuals
