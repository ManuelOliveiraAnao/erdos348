module

public import Erdos348.Deletion
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Group.Embedding

/-!
# The bounded case

A monotone bounded sequence of naturals is eventually constant, say equal to `c` from index `N`
on. Deleting terms with indices `≥ N` then loses no subset sum: any subset sum that used a
deleted copy of `c` can use a fresh, undeleted copy of `c` further along instead.

Consequently, if such a sequence is complete, then for every `n` it stays complete after deleting
the `n` terms with indices `N, N + 1, …, N + n - 1`.

Geneson's paper asserts the first fact without proof; here it is proved.
-/

@[expose] public section

namespace Erdos348

open Finset Function

/-- A monotone sequence of naturals that is bounded above is eventually constant. -/
theorem exists_eventually_const_of_bddAbove {a : ℕ → ℕ} (ha : Monotone a)
    (hb : BddAbove (Set.range a)) : ∃ N, ∀ i, N ≤ i → a i = a N := by
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty a) hb
  refine ⟨N, fun i hi ↦ le_antisymm ?_ (ha hi)⟩
  rw [hN]
  exact le_csSup hb ⟨i, rfl⟩

/-- **Swapping in fresh copies.** If `a` is constant from index `N` on and all deleted indices
are `≥ N`, the deletion loses no subset sum: each deleted index `i` used by a subset sum is
replaced by the fresh index `i + M`, where `M` exceeds every index involved. -/
theorem subseqSums'_subset_updateFinset_of_const {a : ℕ → ℕ} {N : ℕ}
    (hN : ∀ i, N ≤ i → a i = a N) {t : Finset ℕ} (ht : ∀ i ∈ t, N ≤ i) :
    subseqSums' a ⊆ subseqSums' (updateFinset a t 0) := by
  rintro x ⟨B, rfl⟩
  -- `M` is larger than every index in `B` and in `t`.
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ B ∪ t, i < M :=
    ⟨(B ∪ t).sup id + 1, fun i hi ↦ Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
  -- The shifted copies of the deleted indices used by `B`.
  set F := (B ∩ t).map (addRightEmbedding M) with hF
  have hFt : ∀ i ∈ F, i ∉ t := by
    intro i hi hit
    obtain ⟨k, -, rfl⟩ := mem_map.1 hi
    have := hM _ (mem_union_right _ hit)
    rw [addRightEmbedding_apply] at this
    omega
  have hdisj : Disjoint (B \ t) F := by
    refine disjoint_left.2 fun i hi hiF ↦ ?_
    obtain ⟨k, -, rfl⟩ := mem_map.1 hiF
    have := hM _ (mem_union_left _ (mem_sdiff.1 hi).1)
    rw [addRightEmbedding_apply] at this
    omega
  have hsd : (B \ t ∪ F) \ t = B \ t ∪ F := by
    refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun i hi hit ↦ ?_)
    rcases mem_union.1 hi with hi | hi
    · exact (mem_sdiff.1 hi).2 hit
    · exact hFt i hi hit
  refine ⟨B \ t ∪ F, ?_⟩
  rw [sum_updateFinset_zero, hsd, sum_union hdisj, hF, sum_map]
  conv_lhs => rw [← sdiff_union_inter B t, sum_union (disjoint_sdiff_inter B t)]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hNi := ht i (mem_inter.1 hi).2
  simp only [addRightEmbedding_apply]
  rw [hN i hNi, hN (i + M) (by omega)]

/-- **The bounded case.** A complete, monotone, bounded sequence stays complete after deleting a
suitable set of `n` terms, for every `n`. -/
theorem exists_complete_deletion_of_bddAbove {a : ℕ → ℕ} (ha : Monotone a)
    (hb : BddAbove (Set.range a)) (hc : IsAddCompleteNatSeq' a) (n : ℕ) :
    ∃ t : Finset ℕ, t.card = n ∧ IsAddCompleteNatSeq' (updateFinset a t 0) := by
  obtain ⟨N, hN⟩ := exists_eventually_const_of_bddAbove ha hb
  refine ⟨Ico N (N + n), by simp, ?_⟩
  exact hc.mono fun x hx ↦
    subseqSums'_subset_updateFinset_of_const hN (fun i hi ↦ (mem_Ico.1 hi).1) hx

end Erdos348
