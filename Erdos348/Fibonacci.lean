module

public import Erdos348.Deletion
public import Mathlib.Data.Nat.Fib.Basic

/-!
# The pair `(1, n)`: Fibonacci numbers

The sequence `1, 1, 2, 3, 5, 8, …` (`a i = Nat.fib (i + 1)`, indexed from `0`) stays complete
after deleting any single term, but becomes incomplete after deleting any two terms.

*Status:* statement only (scaffold).
-/

@[expose] public section

namespace Erdos348

/-- **The case `m = 1`.** The Fibonacci numbers `1, 1, 2, 3, 5, …` witness the pair `(1, 2)`. -/
theorem isWitness_fib : IsWitness 1 2 (fun i ↦ Nat.fib (i + 1)) := by
  sorry

end Erdos348
