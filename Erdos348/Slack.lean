module

public import Erdos348.Compress
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 3: the prefix slack tends to infinity

For a sequence `b` (indexed from `0`), the sum of the first `k` terms is
`S k = ∑ j ∈ range k, b j`, the next term is `b k`, and the *prefix slack* is `S k - b k`.
"The slack tends to infinity" is stated over `ℕ` as: for every `M`, eventually `b k + M ≤ S k`.

Geneson's Lemma 3 says that a nondecreasing positive sequence which stays complete after every
single deletion has slack tending to infinity, and that this persists after any finite deletion.
In the paper the second part (needed for `B = A \ D` in Proposition 5) is a one-line index-shift
assertion.

We prove instead a version **with tolerance `C`**, which covers both parts at once and avoids any
reindexing: it only asks that, after deleting any single term, every large integer lies at most
`C` above some subset sum.

*Proof idea.* Fix `M`, pick a term `b i ≥ M + C + 1`, and take `k > i` large. If
`b k + M > S k`, consider `y = S k - b i + C + 1`. A subset sum `z` of `b` without `b i` with
`z ≤ y ≤ z + C` cannot use an index `≥ k` (those terms are `≥ b k > y`), so `z ≤ S k - b i`,
hence `y ≤ S k - b i + C < y`, a contradiction.
-/

@[expose] public section

namespace Erdos348

open Finset Function Filter

/-- **Lemma 3 with tolerance `C`.** Let `b` be monotone and unbounded. Suppose that for every
index `i`, every sufficiently large integer `y` satisfies `z ≤ y ≤ z + C` for some subset sum `z`
of `b` with the term `b i` deleted. Then the prefix slack of `b` tends to infinity. -/
theorem eventually_add_le_sum_range {b : ℕ → ℕ} (hb : Monotone b)
    (hunb : ¬BddAbove (Set.range b)) (C : ℕ)
    (h : ∀ i, ∀ᶠ y in atTop, ∃ z ∈ subseqSums' (updateFinset b {i} 0), z ≤ y ∧ y ≤ z + C)
    (M : ℕ) : ∀ᶠ k in atTop, b k + M ≤ ∑ j ∈ range k, b j := by
  classical
  -- An unbounded sequence has a term above any given bound.
  have hbig : ∀ N, ∃ i, N < b i := by
    intro N
    by_contra hN
    push Not at hN
    exact hunb ⟨N, by rintro _ ⟨i, rfl⟩; exact hN i⟩
  -- Step 1: a large term `b i ≥ M + C + 1`, and the threshold `Y` for deleting it.
  obtain ⟨i, hi⟩ := hbig (M + C)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (h i)
  -- Step 2: a term `b j > b i + Y`; every prefix sum `S k` with `k > j` is at least `b j`.
  obtain ⟨j, hj⟩ := hbig (b i + Y)
  rw [eventually_atTop]
  refine ⟨max (i + 1) (j + 1), fun k hk ↦ ?_⟩
  have hik : i < k := lt_of_lt_of_le (Nat.lt_succ_self i) (le_of_max_le_left hk)
  have hjk : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) (le_of_max_le_right hk)
  have hSi : b i ≤ ∑ l ∈ range k, b l :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.2 hik)
  have hSj : b j ≤ ∑ l ∈ range k, b l :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.2 hjk)
  -- `S k = (S k without b i) + b i`.
  have hsplit : ∑ l ∈ (range k).erase i, b l + b i = ∑ l ∈ range k, b l :=
    sum_erase_add _ _ (mem_range.2 hik)
  -- Step 3: suppose the slack at `k` is below `M`, and look at `y = S k - b i + C + 1`.
  by_contra hlt
  push Not at hlt
  set S := ∑ l ∈ range k, b l with hS
  obtain ⟨z, ⟨B, rfl⟩, hzy, hyz⟩ := hY (S - b i + C + 1) (by omega)
  rw [sum_updateFinset_zero] at hzy hyz
  -- Step 4: the subset sum `z` cannot use an index `≥ k`: those terms exceed `y ≥ z`.
  have hsub : B \ {i} ⊆ (range k).erase i := by
    intro l hl
    have hli : l ≠ i := by simpa using (mem_sdiff.1 hl).2
    refine mem_erase.2 ⟨hli, mem_range.2 ?_⟩
    by_contra hlk
    push Not at hlk
    have h1 : b l ≤ ∑ x ∈ B \ {i}, b x := single_le_sum (fun _ _ ↦ Nat.zero_le _) hl
    have h2 : b k ≤ b l := hb hlk
    omega
  -- Step 5: so `z ≤ S k - b i`, and then `y ≤ z + C < y`.
  have hle : ∑ x ∈ B \ {i}, b x ≤ ∑ l ∈ (range k).erase i, b l :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  omega

/-- **Lemma 3** (tolerance `0`). A monotone unbounded sequence that stays complete after every
single deletion has prefix slack tending to infinity. -/
theorem eventually_add_le_sum_range_of_complete {b : ℕ → ℕ} (hb : Monotone b)
    (hunb : ¬BddAbove (Set.range b))
    (h1 : ∀ i, IsAddCompleteNatSeq' (updateFinset b {i} 0)) (M : ℕ) :
    ∀ᶠ k in atTop, b k + M ≤ ∑ j ∈ range k, b j :=
  eventually_add_le_sum_range hb hunb 0
    (fun i ↦ Filter.Eventually.mono (h1 i) fun y hy ↦ ⟨y, hy, le_rfl, le_rfl⟩) M

/-- **Lemma 3 after a finite deletion.** If `a` is monotone, unbounded and stays complete after
every single deletion, then for every finite `D` the compression `compress a D` (the sequence
`A \ D`) also has prefix slack tending to infinity. Here the tolerance is `C = ∑ j ∈ D, a j`. -/
theorem eventually_add_le_sum_range_compress {a : ℕ → ℕ} (ha : Monotone a)
    (hunb : ¬BddAbove (Set.range a))
    (h1 : ∀ i, IsAddCompleteNatSeq' (updateFinset a {i} 0)) (D : Finset ℕ) (M : ℕ) :
    ∀ᶠ k in atTop, compress a D k + M ≤ ∑ j ∈ range k, compress a D j := by
  classical
  refine eventually_add_le_sum_range (Monotone.compress ha D) ?_ (∑ j ∈ D, a j) ?_ M
  · -- The compression is unbounded: its `i`-th term is `a (compressIdx D i) ≥ a i`.
    rintro ⟨N, hN⟩
    refine hunb ⟨N, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (ha ((compressIdx_strictMono D).id_le i)).trans (hN ⟨i, rfl⟩)
  · -- Deleting the `i`-th term of the compression is deleting `D ∪ {e}` from `a`, where
    -- `e = compressIdx D i`. A subset sum `y` of `a` without `e` drops by at most `∑ D`
    -- when we also remove the indices in `D`.
    intro i
    refine Filter.Eventually.mono (h1 (compressIdx D i)) ?_
    rintro y ⟨T, rfl⟩
    rw [subseqSums'_updateFinset_compress]
    refine ⟨_, ⟨T, rfl⟩, ?_, ?_⟩ <;> rw [sum_updateFinset_zero, sum_updateFinset_zero]
    · exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff subset_rfl (by simp))
        fun _ _ _ ↦ Nat.zero_le _
    · have hsub : T \ {compressIdx D i} ⊆
          (T \ (D ∪ ({i} : Finset ℕ).map (compressIdx D))) ∪ D := by
        intro l hl
        by_cases hlD : l ∈ D
        · exact mem_union_right _ hlD
        · simp_all
      have hle := sum_le_sum_of_subset_of_nonneg (f := a) hsub (fun _ _ _ ↦ Nat.zero_le _)
      have hun := sum_union_inter (s₁ := T \ (D ∪ ({i} : Finset ℕ).map (compressIdx D)))
        (s₂ := D) (f := a)
      omega

end Erdos348
