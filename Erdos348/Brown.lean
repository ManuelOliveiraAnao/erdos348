module

public import Erdos348.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Brown's criterion

If every term of a sequence is at most one more than the sum of all previous terms, then every
integer between `0` and the sum of the first `k` terms is a subset sum of those `k` terms.

Proof by induction on `k`: if `[0, S]` is covered by the first `k` terms and the next term `c`
satisfies `c ≤ S + 1`, then `[0, S] ∪ [c, c + S] = [0, S + c]` is covered by the first `k + 1`.

No monotonicity is needed: only the inequality at each step, in the order of the indices.
-/

@[expose] public section

namespace Erdos348

open Finset

/-- **Brown's criterion**, with an explicit subset of the first `k` indices. -/
theorem exists_subset_range_sum_eq_of_brown {b : ℕ → ℕ}
    (hb : ∀ k, b k ≤ ∑ i ∈ range k, b i + 1) :
    ∀ k x, x ≤ ∑ i ∈ range k, b i → ∃ B ⊆ range k, x = ∑ i ∈ B, b i := by
  intro k
  induction k with
  | zero =>
    intro x hx
    refine ⟨∅, empty_subset _, ?_⟩
    simpa using hx
  | succ k ih =>
    intro x hx
    rw [sum_range_succ] at hx
    by_cases h : x ≤ ∑ i ∈ range k, b i
    · -- `x` is already covered by the first `k` terms.
      obtain ⟨B, hB, rfl⟩ := ih x h
      refine ⟨B, fun i hi ↦ ?_, rfl⟩
      have := mem_range.1 (hB hi)
      exact mem_range.2 (by omega)
    · -- `x` is large: use the `k`-th term and cover `x - b k` with the first `k` terms.
      obtain ⟨B, hB, hsum⟩ := ih (x - b k) (by omega)
      have hk : k ∉ B := fun h ↦ by simpa using hB h
      refine ⟨insert k B, fun i hi ↦ ?_, ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · exact mem_range.2 (by omega)
        · have := mem_range.1 (hB hi)
          exact mem_range.2 (by omega)
      · rw [sum_insert hk, ← hsum]
        have := hb k
        omega

/-- **Brown's criterion.** Under the step condition, every integer up to the sum of the first
`k` terms is a subset sum of the sequence. -/
theorem mem_subseqSums'_of_brown {b : ℕ → ℕ} (hb : ∀ k, b k ≤ ∑ i ∈ range k, b i + 1)
    (k : ℕ) {x : ℕ} (hx : x ≤ ∑ i ∈ range k, b i) : x ∈ subseqSums' b :=
  let ⟨B, _, hB⟩ := exists_subset_range_sum_eq_of_brown hb k x hx
  ⟨B, hB⟩

end Erdos348
