module

public import Erdos348.Deletion
public import Erdos348.Brown
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The pair `(1, n)`: Fibonacci numbers

The sequence `1, 1, 2, 3, 5, 8, …` (`a i = Nat.fib (i + 1)`, indexed from `0`) stays complete
after deleting any single term, but becomes incomplete after deleting any two terms.

* **One deletion.** Deleting `fib (j + 1)`, the terms before index `k > j` sum to
  `fib (k + 2) - 1 - fib (j + 1)`, so Brown's criterion asks `fib (j + 1) ≤ fib k`, which holds
  since `k ≥ j + 1`. Hence every natural number is still a subset sum.
* **Two deletions.** Deleting the terms with indices `i < j`, for every `t` and every
  `1 ≤ d ≤ fib (i + 1)` the number `fib (j + 2 * t + 2) - d` is not a subset sum. For `t = 0`
  the usable terms are too small; for the inductive step the largest usable term is forced, and
  removing it gives the case `t - 1`.
-/

@[expose] public section

namespace Erdos348

open Finset Function Nat

/-- The partial sums of `1, 1, 2, 3, 5, …`: `F₁ + ⋯ + Fₙ = F_{n+2} - 1`. -/
theorem sum_range_fib_succ (n : ℕ) : ∑ k ∈ range n, fib (k + 1) + 1 = fib (n + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ]
    have h : fib (n + 1 + 2) = fib (n + 1) + fib (n + 2) := fib_add_two
    omega

/-- Every natural number `n` is at most `fib (n + 2)`. -/
theorem le_fib_add_two (n : ℕ) : n ≤ fib (n + 2) :=
  fib_add_two_strictMono.id_le n

/-- A set of indices `C ⊆ {0, …, n-1}` avoiding some `i < n` has sum at most
`fib (n + 2) - 1 - fib (i + 1)`. -/
theorem sum_fib_add_le {C : Finset ℕ} {n i : ℕ} (hC : C ⊆ range n) (hi : i ∉ C) (hin : i < n) :
    ∑ k ∈ C, fib (k + 1) + fib (i + 1) + 1 ≤ fib (n + 2) := by
  have hsub : insert i C ⊆ range n := insert_subset (mem_range.2 hin) hC
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun k ↦ fib (k + 1)) hsub
    (fun _ _ _ ↦ Nat.zero_le _)
  rw [sum_insert hi] at hle
  have := sum_range_fib_succ n
  omega

/-- If the indices in `C` have sum `< fib (n + 1)`, then all of them are `< n`. -/
theorem subset_range_of_sum_fib_lt {C : Finset ℕ} {n : ℕ}
    (h : ∑ k ∈ C, fib (k + 1) < fib (n + 1)) : C ⊆ range n := by
  intro k hk
  rw [mem_range]
  by_contra hkn
  have h1 : fib (n + 1) ≤ fib (k + 1) := fib_mono (by omega)
  have h2 : fib (k + 1) ≤ ∑ k ∈ C, fib (k + 1) :=
    single_le_sum (f := fun k ↦ fib (k + 1)) (fun _ _ ↦ Nat.zero_le _) hk
  omega

/-- For `k > j`, the terms with indices `< k` other than `j` sum to
`fib (k + 2) - 1 - fib (j + 1)`. -/
theorem sum_range_sdiff_fib {j k : ℕ} (hjk : j < k) :
    ∑ i ∈ range k \ {j}, fib (i + 1) + fib (j + 1) + 1 = fib (k + 2) := by
  have h := sum_sdiff (f := fun i ↦ fib (i + 1)) (singleton_subset_iff.2 (mem_range.2 hjk))
  rw [sum_singleton] at h
  rw [h, sum_range_fib_succ]

/-! ### One deletion keeps the sequence complete -/

/-- After deleting any single term, every natural number is still a subset sum. -/
theorem mem_subseqSums'_fib_delete_one (j x : ℕ) :
    x ∈ subseqSums' (updateFinset (fun k ↦ fib (k + 1)) {j} 0) := by
  have hsum : ∀ k, ∑ i ∈ range k, updateFinset (fun k ↦ fib (k + 1)) {j} 0 i =
      ∑ i ∈ range k \ {j}, fib (i + 1) := fun k ↦ sum_updateFinset_zero _ _ _
  refine mem_subseqSums'_of_brown (fun k ↦ ?_) (x + j + 2) ?_
  · -- Brown's step condition.
    rw [hsum, updateFinset_zero_apply]
    split_ifs with hk
    · exact Nat.zero_le _
    · have hkj : k ≠ j := by simpa using hk
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (by simp; omega)]
        have h1 := sum_range_fib_succ k
        have h2 : fib (k + 1) ≤ fib (k + 2) := fib_mono (by omega)
        omega
      · have h1 := sum_range_sdiff_fib hgt
        have h2 : fib (k + 2) = fib k + fib (k + 1) := fib_add_two
        have h3 : fib (j + 1) ≤ fib k := fib_mono (by omega)
        omega
  · -- The partial sums eventually exceed `x`.
    rw [hsum]
    have h1 := sum_range_sdiff_fib (show j < x + j + 2 by omega)
    have h2 : fib (x + j + 2 + 2) = fib (x + j + 2) + fib (x + j + 2 + 1) := fib_add_two
    have h3 : fib (j + 1) ≤ fib (x + j + 2) := fib_mono (by omega)
    have h4 : x + j + 1 ≤ fib (x + j + 2 + 1) := le_fib_add_two (x + j + 1)
    omega

/-! ### Two deletions destroy completeness -/

/-- **The missing numbers.** Delete the terms with indices `i < j`. For every `t` and every
`1 ≤ d ≤ fib (i + 1)`, no set `C` of remaining indices has sum `fib (j + 2 * t + 2) - d`. -/
theorem sum_fib_add_ne {i j : ℕ} (hij : i < j) {d : ℕ} (hd₁ : 1 ≤ d) (hd : d ≤ fib (i + 1))
    (t : ℕ) : ∀ C : Finset ℕ, i ∉ C → j ∉ C → ∑ k ∈ C, fib (k + 1) + d ≠ fib (j + 2 * t + 2) := by
  induction t with
  | zero =>
    -- Only indices `< j` can be used, and they (without `i`) sum to less than `fib (j + 2) - d`.
    intro C hi hj h
    rw [Nat.mul_zero, Nat.add_zero] at h
    have hfj : fib (j + 1 + 1) = fib (j + 2) := rfl
    have hC₁ : C ⊆ range (j + 1) := subset_range_of_sum_fib_lt (by omega)
    have hC : C ⊆ range j := fun k hk ↦ by
      have := mem_range.1 (hC₁ hk)
      have : k ≠ j := fun h ↦ hj (h ▸ hk)
      exact mem_range.2 (by omega)
    have := sum_fib_add_le hC hi hij
    omega
  | succ t ih =>
    intro C hi hj h
    -- `s` is the index of the largest term that may be used.
    obtain ⟨s, hs⟩ : ∃ s, s = j + 2 * t + 2 := ⟨_, rfl⟩
    rw [show j + 2 * (t + 1) + 2 = s + 2 by omega] at h
    rw [← hs] at ih
    have hfs : fib (s + 1 + 1) = fib (s + 2) := rfl
    have hC : C ⊆ range (s + 1) := subset_range_of_sum_fib_lt (by omega)
    have hfib : fib (s + 2) = fib s + fib (s + 1) := fib_add_two
    by_cases hsC : s ∈ C
    · -- The term with index `s` is used; removing it gives a representation for `t`.
      have hsum := add_sum_erase C (fun k ↦ fib (k + 1)) hsC
      refine ih (C.erase s) (fun h' ↦ hi (mem_of_mem_erase h'))
        (fun h' ↦ hj (mem_of_mem_erase h')) ?_
      omega
    · -- Without the term with index `s`, the sum is too small.
      have hC' : C ⊆ range s := fun k hk ↦ by
        have := mem_range.1 (hC hk)
        have : k ≠ s := fun h ↦ hsC (h ▸ hk)
        exact mem_range.2 (by omega)
      have := sum_fib_add_le hC' hi (by omega)
      omega

/-- Deleting the terms with indices `i < j` destroys completeness: the numbers
`fib (j + 2 * t + 2) - 1` are never subset sums. -/
theorem not_isAddCompleteNatSeq'_fib_delete_two {i j : ℕ} (hij : i < j) :
    ¬IsAddCompleteNatSeq' (updateFinset (fun k ↦ fib (k + 1)) {i, j} 0) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  have hgrow := le_fib_add_two (j + 2 * N)
  have hfib : 1 ≤ fib (i + 1) := fib_pos.2 (Nat.succ_pos i)
  obtain ⟨B, hB⟩ := hN (fib (j + 2 * N + 2) - 1) (by omega)
  rw [sum_updateFinset_zero] at hB
  exact sum_fib_add_ne hij le_rfl hfib N (B \ {i, j}) (by simp) (by simp) (by omega)

/-- **The case `m = 1`.** The Fibonacci numbers `1, 1, 2, 3, 5, …` witness the pair `(1, 2)`. -/
theorem isWitness_fib : IsWitness 1 2 (fun i ↦ fib (i + 1)) := by
  refine ⟨fun a b h ↦ fib_mono (Nat.add_le_add_right h 1), ?_, ?_⟩
  · intro s hs
    obtain ⟨j, rfl⟩ := card_eq_one.1 hs
    exact Filter.Eventually.of_forall (mem_subseqSums'_fib_delete_one j)
  · intro t ht
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 ht
    rcases lt_or_gt_of_ne hxy with h | h
    · exact not_isAddCompleteNatSeq'_fib_delete_two h
    · rw [pair_comm]
      exact not_isAddCompleteNatSeq'_fib_delete_two h

end Erdos348
