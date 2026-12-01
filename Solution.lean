module

public import Erdos348

/-!
# Proved solution

This module imports the full proof development. Comparator checks that the declaration
below has exactly the same statement as its counterpart in `Challenge.lean` and uses only
the permitted axioms.
-/

public section

namespace Erdos348

theorem erdos_348 :
    { (m, n) | (m) (n) (_ : m < n) (a : ℕ → ℕ) (_ : Monotone a)
      (_ : ∀ s, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
        (_ : ∀ t, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) } =
    erdos_348.answer := by
  sorry -- scaffold: to be replaced by the proof

end Erdos348
