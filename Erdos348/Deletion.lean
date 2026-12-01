module

public import Erdos348.Defs
public import Mathlib.Data.Fintype.EquivFin

/-!
# Deleting terms of a sequence

In the formal statement, "deleting the terms with indices in `s`" means replacing them by `0`,
i.e. passing from `a` to `Function.updateFinset a s 0`. This file sets up the basic API:

* a subset sum of the deleted sequence over `B` is a subset sum of `a` over `B \ s`;
* deleting more terms can only shrink the set of subset sums (`subseqSums'_updateFinset_mono`);
* consequently, surviving every deletion of `m` terms implies surviving every deletion of
  `m' ≤ m` terms, and being destroyed by every deletion of `n` terms implies being destroyed
  by every deletion of `n' ≥ n` terms.

We also introduce `IsWitness m n a`, which says that `a` witnesses the pair `(m, n)` in
Erdős Problem 348.
-/

@[expose] public section

namespace Erdos348

open Finset Function

/-- Pointwise description of a deletion: deleted terms become `0`. -/
theorem updateFinset_zero_apply (a : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) :
    updateFinset a s 0 i = if i ∈ s then 0 else a i := by
  simp [updateFinset_def]

/-- Summing the deleted sequence over `B` is summing the original sequence over `B \ s`. -/
theorem sum_updateFinset_zero (a : ℕ → ℕ) (s B : Finset ℕ) :
    ∑ i ∈ B, updateFinset a s 0 i = ∑ i ∈ B \ s, a i := by
  rw [sdiff_eq_filter, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [updateFinset_zero_apply]
  split_ifs <;> rfl

/-- **Monotonicity under deletion.** If `s ⊆ t`, every subset sum of the sequence with the
terms of `t` deleted is also a subset sum of the sequence with only the terms of `s` deleted. -/
theorem subseqSums'_updateFinset_mono {a : ℕ → ℕ} {s t : Finset ℕ} (hst : s ⊆ t) :
    subseqSums' (updateFinset a t 0) ⊆ subseqSums' (updateFinset a s 0) := by
  rintro x ⟨B, rfl⟩
  refine ⟨B \ t, ?_⟩
  have hB : (B \ t) \ s = B \ t := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hs ↦ h.2 (hst hs)⟩⟩
  rw [sum_updateFinset_zero, sum_updateFinset_zero, hB]

/-- If the sequence stays complete after deleting the terms of `t`, it stays complete after
deleting the terms of any `s ⊆ t`. -/
theorem IsAddCompleteNatSeq'.of_updateFinset_subset {a : ℕ → ℕ} {s t : Finset ℕ} (hst : s ⊆ t)
    (h : IsAddCompleteNatSeq' (updateFinset a t 0)) :
    IsAddCompleteNatSeq' (updateFinset a s 0) :=
  h.mono fun _ hk ↦ subseqSums'_updateFinset_mono hst hk

/-- Surviving every deletion of `m` terms implies surviving every deletion of `m' ≤ m` terms
(extend the `m'` deleted indices to `m` indices). -/
theorem complete_of_card_le {a : ℕ → ℕ} {m m' : ℕ} (hm : m' ≤ m)
    (h : ∀ s : Finset ℕ, s.card = m → IsAddCompleteNatSeq' (updateFinset a s 0)) :
    ∀ s : Finset ℕ, s.card = m' → IsAddCompleteNatSeq' (updateFinset a s 0) := by
  intro s hs
  obtain ⟨t, hst, ht⟩ := Infinite.exists_superset_card_eq s m (hs ▸ hm)
  exact (h t ht).of_updateFinset_subset hst

/-- Being destroyed by every deletion of `n` terms implies being destroyed by every deletion of
`n' ≥ n` terms (any `n'` deleted indices contain `n` deleted indices). -/
theorem not_complete_of_le_card {a : ℕ → ℕ} {n n' : ℕ} (hn : n ≤ n')
    (h : ∀ t : Finset ℕ, t.card = n → ¬IsAddCompleteNatSeq' (updateFinset a t 0)) :
    ∀ t : Finset ℕ, t.card = n' → ¬IsAddCompleteNatSeq' (updateFinset a t 0) := by
  intro t ht hc
  obtain ⟨u, hut, hu⟩ := exists_subset_card_eq (ht ▸ hn)
  exact h u hu (hc.of_updateFinset_subset hut)

/-- `IsWitness m n a`: the monotone sequence `a` stays complete after deleting any `m` terms
and becomes incomplete after deleting any `n` terms. The pair `(m, n)` (with `m < n`) belongs
to the set in Erdős Problem 348 exactly when such an `a` exists. -/
def IsWitness (m n : ℕ) (a : ℕ → ℕ) : Prop :=
  Monotone a ∧
    (∀ s : Finset ℕ, s.card = m → IsAddCompleteNatSeq' (updateFinset a s 0)) ∧
    (∀ t : Finset ℕ, t.card = n → ¬IsAddCompleteNatSeq' (updateFinset a t 0))

/-- A witness for `(m, n)` is also a witness for `(m, n')` whenever `n ≤ n'`. -/
theorem IsWitness.mono_right {m n n' : ℕ} {a : ℕ → ℕ} (h : IsWitness m n a) (hn : n ≤ n') :
    IsWitness m n' a :=
  ⟨h.1, h.2.1, not_complete_of_le_card hn h.2.2⟩

end Erdos348
