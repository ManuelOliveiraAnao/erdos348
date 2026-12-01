module

public import Erdos348.Deletion
public import Mathlib.Combinatorics.Colex
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The pair `(0, n)`: powers of two

The sequence `1, 2, 4, 8, …` (`a i = 2 ^ i`) is complete, since every natural number has a
binary expansion. After deleting a single term `2 ^ j` it is no longer complete: every
remaining term is either `< 2 ^ j` (and these sum to `< 2 ^ j`) or a multiple of `2 ^ (j + 1)`,
so no subset sum is `≡ 2 ^ j (mod 2 ^ (j + 1))`, and there are infinitely many such numbers.
-/

@[expose] public section

namespace Erdos348

open Finset Function

/-- Every natural number is a sum of distinct powers of two (its binary expansion). -/
theorem mem_subseqSums'_two_pow (k : ℕ) : k ∈ subseqSums' (fun i ↦ 2 ^ i) :=
  ⟨k.bitIndices.toFinset, (sum_toFinset_bitIndices_two_pow k).symm⟩

/-- A sum of distinct powers of two that avoids `2 ^ j` has remainder `< 2 ^ j` modulo
`2 ^ (j + 1)`: the powers below `j` contribute less than `2 ^ j`, and the powers above `j` are
multiples of `2 ^ (j + 1)`. -/
theorem sum_two_pow_mod_lt {C : Finset ℕ} {j : ℕ} (hj : j ∉ C) :
    (∑ i ∈ C, 2 ^ i) % 2 ^ (j + 1) < 2 ^ j := by
  rw [← sum_filter_add_sum_filter_not C (· < j)]
  have hlow : ∑ i ∈ C.filter (· < j), 2 ^ i < 2 ^ j :=
    Nat.geomSum_lt le_rfl fun k hk ↦ (mem_filter.1 hk).2
  obtain ⟨q, hq⟩ : 2 ^ (j + 1) ∣ ∑ i ∈ C.filter (¬· < j), 2 ^ i := by
    refine dvd_sum fun i hi ↦ pow_dvd_pow 2 ?_
    obtain ⟨hiC, hij⟩ := mem_filter.1 hi
    have : i ≠ j := fun h ↦ hj (h ▸ hiC)
    omega
  rw [hq, Nat.add_mul_mod_self_left]
  exact (Nat.mod_le _ _).trans_lt hlow

/-- After deleting the term `2 ^ j`, every subset sum has remainder `< 2 ^ j` modulo
`2 ^ (j + 1)`. -/
theorem mod_lt_of_mem_subseqSums'_delete {j x : ℕ}
    (hx : x ∈ subseqSums' (updateFinset (fun i ↦ 2 ^ i) {j} 0)) :
    x % 2 ^ (j + 1) < 2 ^ j := by
  obtain ⟨B, rfl⟩ := hx
  rw [sum_updateFinset_zero]
  exact sum_two_pow_mod_lt (by simp)

/-- Deleting any single power of two destroys completeness: the numbers
`2 ^ j + 2 ^ (j + 1) * N` are never subset sums. -/
theorem not_isAddCompleteNatSeq'_two_pow_delete (j : ℕ) :
    ¬IsAddCompleteNatSeq' (updateFinset (fun i ↦ 2 ^ i) {j} 0) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  have hle : N ≤ 2 ^ j + 2 ^ (j + 1) * N :=
    (Nat.le_mul_of_pos_left N (Nat.two_pow_pos _)).trans (Nat.le_add_left _ _)
  have hx := mod_lt_of_mem_subseqSums'_delete (hN _ hle)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))]
    at hx
  exact lt_irrefl _ hx

/-- **The case `m = 0`.** The powers of two witness the pair `(0, 1)`. -/
theorem isWitness_two_pow : IsWitness 0 1 (fun i ↦ 2 ^ i) := by
  refine ⟨fun i j h ↦ Nat.pow_le_pow_right Nat.two_pos h, ?_, ?_⟩
  · intro s hs
    obtain rfl := card_eq_zero.1 hs
    rw [updateFinset_empty]
    exact Filter.Eventually.of_forall mem_subseqSums'_two_pow
  · intro t ht
    obtain ⟨j, rfl⟩ := card_eq_one.1 ht
    exact not_isAddCompleteNatSeq'_two_pow_delete j

end Erdos348
