module

public import Erdos348.Bounded

/-!
# The case `m ≥ 2` is impossible

Geneson's theorem: if a monotone sequence of naturals stays complete after deleting any `m`
terms and becomes incomplete after deleting any `n` terms, then `m ≤ 1`.

The whole direction rests on one statement, `exists_complete_deletion_of_forall_card_two`:
*if a monotone sequence stays complete after deleting any two terms, then for every `n` some
deletion of `n` terms keeps it complete.* Given it, `m ≥ 2` is impossible: surviving any `m`
deletions implies surviving any two (`complete_of_card_le`), and then some `n`-deletion keeps
the sequence complete, contradicting the hypothesis that every `n`-deletion destroys it.
(The hypothesis `m < n` is not needed for this.)

That statement splits into:
* the **bounded** case, proved in `Erdos348/Bounded.lean`;
* the **unbounded** case: remove the leading zeros, then iterate Geneson's Proposition 5
  (which uses Lemma 3, Theorem 2 and Lemma 4). *Status:* `sorry`.
-/

@[expose] public section

namespace Erdos348

open Function

/-- **The unbounded case** (Geneson, Proposition 5 iterated). -/
theorem exists_complete_deletion_of_not_bddAbove {a : ℕ → ℕ} (ha : Monotone a)
    (hb : ¬BddAbove (Set.range a))
    (h2 : ∀ s : Finset ℕ, s.card = 2 → IsAddCompleteNatSeq' (updateFinset a s 0)) (n : ℕ) :
    ∃ t : Finset ℕ, t.card = n ∧ IsAddCompleteNatSeq' (updateFinset a t 0) := by
  sorry

/-- **Core statement.** If a monotone sequence stays complete after deleting any two terms, then
for every `n` some deletion of `n` terms keeps it complete. -/
theorem exists_complete_deletion_of_forall_card_two {a : ℕ → ℕ} (ha : Monotone a)
    (h2 : ∀ s : Finset ℕ, s.card = 2 → IsAddCompleteNatSeq' (updateFinset a s 0)) (n : ℕ) :
    ∃ t : Finset ℕ, t.card = n ∧ IsAddCompleteNatSeq' (updateFinset a t 0) := by
  by_cases hb : BddAbove (Set.range a)
  · -- Deleting nothing: the sequence itself is complete.
    have hc := complete_of_card_le (Nat.zero_le 2) h2 ∅ rfl
    rw [updateFinset_empty] at hc
    exact exists_complete_deletion_of_bddAbove ha hb hc n
  · exact exists_complete_deletion_of_not_bddAbove ha hb h2 n

/-- **The case `m ≥ 2`.** Only `m ≤ 1` admits a witness. -/
theorem le_one_of_isWitness {m n : ℕ} {a : ℕ → ℕ} (h : IsWitness m n a) : m ≤ 1 := by
  by_contra hm
  obtain ⟨ha, hm', hn⟩ := h
  have h2 := complete_of_card_le (m' := 2) (by omega) hm'
  obtain ⟨t, ht, hc⟩ := exists_complete_deletion_of_forall_card_two ha h2 n
  exact hn t ht hc

end Erdos348
