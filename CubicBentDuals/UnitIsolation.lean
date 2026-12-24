import CubicBentDuals.Isolation.FamilySplitting

/-!
# Unit isolation and the gap for a single signed check

The family induction applies to any two explicit binary cubic lists.
The doubled pair transfers isolation to each check independently of the
magnitude of the original pair.
-/

namespace CubicBentDuals
open Finset
variable {n : ℕ}

/-- Unit isolation, including dimension zero and the boundary of the interval. -/
theorem unit_isolation (f g : Phase n)
    (loss : 1 - (walshCorrelation f g)^2 ≤ 1/(2:ℝ)^30) :
    |walshCorrelation f g| = 1 :=
  Bridge.splitting.isolation f g loss

/-- Isolation for a signed check in any direction. -/
theorem signed_check_gap (f g : Phase n) (u : Basis n) :
    check f g u = 1 ∨ check f g u = -1 ∨ 1 - (check f g u)^2 > 1/(2:ℝ)^30 :=
  check_gap unit_isolation f g u

/-- Every parity holding on this much mass holds on the whole support. -/
theorem support_parity (f g : Phase n) (S : Finset (Basis n))
    (mass : 1 - 1/(2:ℝ)^32 ≤ ∑ c ∈ S, weight f g c)
    (u : Basis n) (b : Bool) (h : ∀ c ∈ S, dotB u c = b) :
    ∀ c, weight f g c ≠ 0 → dotB u c = b :=
  extend_parity unit_isolation f g S mass u b h

/-- An affine flat carrying this much mass contains the entire support. -/
theorem exact_concentration (f g : Phase n) (S U : Finset (Basis n)) (b : Basis n → Bool)
    (flat : ∀ c, c ∈ S ↔ ∀ u ∈ U, dotB u c = b u)
    (mass : 1 - 1/(2:ℝ)^32 ≤ ∑ c ∈ S, weight f g c) :
    ∀ c, weight f g c ≠ 0 → c ∈ S :=
  concentration unit_isolation f g S U b flat mass

end CubicBentDuals
