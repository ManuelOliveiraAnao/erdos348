module

public import Erdos348.Deletion

/-!
# The case `m ≥ 2` is impossible

Geneson's theorem: if a monotone sequence of naturals stays complete after deleting any `m`
terms and becomes incomplete after deleting any `n > m` terms, then `m ≤ 1`.

Proof outline (to be developed):
1. Reduce to `m = 2` with `complete_of_card_le`.
2. Bounded sequences: eventually constant, so deleting late copies changes nothing.
3. Unbounded sequences: Lemma 3 (slack), Theorem 2 (central interval), Lemma 4 (gaps after
   deletion), Proposition 5 (extension). Iterating Proposition 5 yields a set of `n` indices
   whose deletion keeps the sequence complete, a contradiction.

*Status:* statement only (scaffold).
-/

@[expose] public section

namespace Erdos348

/-- **The case `m ≥ 2`.** Only `m ≤ 1` admits a witness. -/
theorem le_one_of_isWitness {m n : ℕ} {a : ℕ → ℕ} (hmn : m < n) (h : IsWitness m n a) :
    m ≤ 1 := by
  sorry

end Erdos348
