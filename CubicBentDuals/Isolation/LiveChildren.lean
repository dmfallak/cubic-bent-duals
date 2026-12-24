import CubicBentDuals.Isolation.Induction

/-!
# All eight children of a live three-bit split permit affine matching
-/

namespace CubicBentDuals
open Finset
open scoped Classical
variable {n a k : ℕ}

theorem Family.Branch.child_loss {F : Family n k} {G : Family a (k+3)}
    (s : Family.Branch F G) (i : Basis k) (live : cutoff ≤ |F.corr i|) (z : Basis 3) :
    1 - (G.corr (appendBasis i z))^2 < 1/4 := by
  have size : Fintype.card (Basis 3) = 8 := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    decide
  let b (t : Basis 3) := G.corr (appendBasis i t)
  have h := abs_sum_le_sum_abs b univ
  have avg : ∑ t, b t = Fintype.card (Basis 3) * F.corr i := s.average i live
  rw [avg,abs_mul,Nat.abs_cast,size,← sum_erase_add _ _ (mem_univ z)] at h
  have small : ∑ t ∈ univ.erase z, |b t| ≤ ∑ _t ∈ univ.erase z, (1:ℝ) :=
    sum_le_sum fun _ _ => correlation_bound _ _
  rw [sum_const,card_erase_of_mem (mem_univ z),card_univ,size] at small
  norm_num [cutoff] at h small live
  have big : (511:ℝ)/512 ≤ |b z| := by linarith
  change 1 - (b z)^2 < _
  nlinarith [sq_abs (b z)]

end CubicBentDuals
