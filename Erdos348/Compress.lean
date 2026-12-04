module

public import Erdos348.Deletion
public import Mathlib.Data.Nat.Nth
public import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

/-!
# Compressing a sequence after deletions

In the formal statement, deleting the terms with indices in a finite set `D` replaces them by `0`.
The resulting sequence `updateFinset a D 0` is in general neither monotone nor positive, while
Geneson's lemmas are about nondecreasing sequences of positive integers.

The **compression** `compress a D` lists the remaining terms in order, closing up the gaps:
`compress a D i = a (compressIdx D i)`, where `compressIdx D i` is the `i`-th natural number
(counting from `0`) that is not in `D`. For example, if `D = {1, 3}` then
`compressIdx D = 0, 2, 4, 5, 6, …` and `compress a D = a 0, a 2, a 4, a 5, a 6, …`.

Main facts:
* `subseqSums'_compress`: the compression has the same subset sums as `updateFinset a D 0`;
* `subseqSums'_updateFinset_compress`: deleting the terms with indices in `E` from the
  compression is the same as deleting `D ∪ compressIdx D '' E` from `a`;
* the compression of a monotone sequence is monotone (`Monotone.compress`), and it is positive
  as soon as every term outside `D` is positive (`compress_pos`).
-/

@[expose] public section

namespace Erdos348

open Finset Function

/-- The indices outside a finite set form an infinite set. -/
theorem infinite_ofPred_notMem (D : Finset ℕ) : (Set.ofPred (· ∉ D)).Infinite :=
  D.finite_toSet.infinite_compl

/-- `compressIdx D i` is the `i`-th natural number (counting from `0`) that is not in `D`. -/
noncomputable def compressIdx (D : Finset ℕ) : ℕ ↪ ℕ :=
  ⟨Nat.nth (· ∉ D), Nat.nth_injective (infinite_ofPred_notMem D)⟩

theorem compressIdx_notMem (D : Finset ℕ) (i : ℕ) : compressIdx D i ∉ D :=
  Nat.nth_mem_of_infinite (infinite_ofPred_notMem D) i

theorem compressIdx_strictMono (D : Finset ℕ) : StrictMono (compressIdx D) :=
  Nat.nth_strictMono (infinite_ofPred_notMem D)

/-- Every index outside `D` is reached by `compressIdx D`. -/
theorem mem_range_compressIdx {D : Finset ℕ} {x : ℕ} (hx : x ∉ D) :
    x ∈ Set.range (compressIdx D) := by
  change x ∈ Set.range (Nat.nth (· ∉ D))
  rw [Nat.range_nth_of_infinite (infinite_ofPred_notMem D)]
  exact hx

/-- The sequence `a` with the terms of index in `D` removed and the gaps closed up. -/
noncomputable def compress (a : ℕ → ℕ) (D : Finset ℕ) (i : ℕ) : ℕ :=
  a (compressIdx D i)

/-- Pointwise comparison: on the index `compressIdx D i`, deleting `D ∪ compressIdx D '' E` from
`a` agrees with deleting `E` from the compression. -/
theorem updateFinset_union_map_compressIdx (a : ℕ → ℕ) (D E : Finset ℕ) (i : ℕ) :
    updateFinset a (D ∪ E.map (compressIdx D)) 0 (compressIdx D i) =
      updateFinset (compress a D) E 0 i := by
  rw [updateFinset_zero_apply, updateFinset_zero_apply]
  simp [compressIdx_notMem, compress]

/-- **Deleting from the compression.** Deleting the terms with indices in `E` from
`compress a D` gives the same subset sums as deleting `D ∪ compressIdx D '' E` from `a`. -/
theorem subseqSums'_updateFinset_compress (a : ℕ → ℕ) (D E : Finset ℕ) :
    subseqSums' (updateFinset (compress a D) E 0) =
      subseqSums' (updateFinset a (D ∪ E.map (compressIdx D)) 0) := by
  ext x
  constructor
  · -- Push a set of indices of the compression forward to indices of `a`.
    rintro ⟨B, rfl⟩
    refine ⟨B.map (compressIdx D), ?_⟩
    rw [sum_map]
    exact sum_congr rfl fun i _ ↦ (updateFinset_union_map_compressIdx a D E i).symm
  · -- Pull a set of indices of `a` back; the indices in `D` contribute `0` anyway.
    rintro ⟨C, rfl⟩
    have hinj : Set.InjOn (compressIdx D) (compressIdx D ⁻¹' ↑C) :=
      (compressIdx D).injective.injOn
    refine ⟨C.preimage (compressIdx D) hinj, ?_⟩
    have hg : ∀ y ∈ C, y ∉ Set.range (compressIdx D) →
        updateFinset a (D ∪ E.map (compressIdx D)) 0 y = 0 := by
      intro y _ hy
      have hyD : y ∈ D := by
        by_contra h
        exact hy (mem_range_compressIdx h)
      rw [updateFinset_zero_apply]
      simp [hyD]
    rw [← sum_preimage (compressIdx D) C hinj _ hg]
    exact sum_congr rfl fun i _ ↦ updateFinset_union_map_compressIdx a D E i

/-- **The compression has the same subset sums as the deletion.** -/
theorem subseqSums'_compress (a : ℕ → ℕ) (D : Finset ℕ) :
    subseqSums' (compress a D) = subseqSums' (updateFinset a D 0) := by
  have h := subseqSums'_updateFinset_compress a D ∅
  have hD : D ∪ (∅ : Finset ℕ).map (compressIdx D) = D := by simp
  rw [updateFinset_empty, hD] at h
  exact h

/-- The compression is complete exactly when the deletion is. -/
theorem isAddCompleteNatSeq'_compress_iff (a : ℕ → ℕ) (D : Finset ℕ) :
    IsAddCompleteNatSeq' (compress a D) ↔ IsAddCompleteNatSeq' (updateFinset a D 0) := by
  unfold IsAddCompleteNatSeq'
  rw [subseqSums'_compress]

/-- Deleting `E` from the compression is complete exactly when deleting
`D ∪ compressIdx D '' E` from `a` is. -/
theorem isAddCompleteNatSeq'_updateFinset_compress_iff (a : ℕ → ℕ) (D E : Finset ℕ) :
    IsAddCompleteNatSeq' (updateFinset (compress a D) E 0) ↔
      IsAddCompleteNatSeq' (updateFinset a (D ∪ E.map (compressIdx D)) 0) := by
  unfold IsAddCompleteNatSeq'
  rw [subseqSums'_updateFinset_compress]

/-- The two deleted sets are disjoint, so the total number of deleted terms adds up. -/
theorem card_union_map_compressIdx (D E : Finset ℕ) :
    (D ∪ E.map (compressIdx D)).card = D.card + E.card := by
  rw [card_union_of_disjoint, card_map]
  refine disjoint_right.2 fun x hx hxD ↦ ?_
  obtain ⟨i, -, rfl⟩ := mem_map.1 hx
  exact compressIdx_notMem D i hxD

/-- The compression of a monotone sequence is monotone. -/
theorem Monotone.compress {a : ℕ → ℕ} (ha : Monotone a) (D : Finset ℕ) :
    Monotone (compress a D) :=
  ha.comp (compressIdx_strictMono D).monotone

/-- If every term outside `D` is positive, the compression is positive. -/
theorem compress_pos {a : ℕ → ℕ} {D : Finset ℕ} (h : ∀ i, i ∉ D → 0 < a i) (i : ℕ) :
    0 < compress a D i :=
  h _ (compressIdx_notMem D i)

/-! ### Zero terms -/

/-- Deleting terms that are already `0` changes nothing. -/
theorem updateFinset_zero_of_forall_eq_zero {a : ℕ → ℕ} {s : Finset ℕ}
    (hs : ∀ i ∈ s, a i = 0) : updateFinset a s 0 = a := by
  funext i
  rw [updateFinset_zero_apply]
  split_ifs with hi
  · exact (hs i hi).symm
  · rfl

/-- In a monotone sequence that is not identically `0`, the zero terms form an initial segment
`0, 1, …, z - 1`, and all later terms are positive. -/
theorem exists_zero_segment {a : ℕ → ℕ} (ha : Monotone a) (h : ∃ i, 0 < a i) :
    ∃ z, (∀ i, i < z → a i = 0) ∧ ∀ i, z ≤ i → 0 < a i := by
  classical
  refine ⟨Nat.find h, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exact Nat.eq_zero_of_not_pos (Nat.find_min h hi)
  · exact (Nat.find_spec h).trans_le (ha hi)

end Erdos348
