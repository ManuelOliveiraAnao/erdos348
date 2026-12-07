# Roadmap for the direction `m ≥ 2` is impossible

Source: J. Geneson, *Deletion thresholds and exponential examples for complete sequences*,
arXiv:2609.25107v1 (20 Sep 2026), Section 2 (exclusion of `m ≥ 2`) and Section 4 (proof of
Theorem 2).

## Logical structure

```
le_one_of_isWitness                         (m ≥ 2 impossible)            ✅ proved from ↓
└─ exists_complete_deletion_of_forall_card_two
   "survives every 2-deletion ⇒ for every n, some n-deletion survives"  ✅ proved from ↓
   ├─ bounded case: exists_complete_deletion_of_bddAbove                ✅ proved
   └─ unbounded case: exists_complete_deletion_of_not_bddAbove          ⏳ sorry
      ├─ (R) remove leading zeros / compress deletions to a positive monotone sequence
      └─ Proposition 5 (extension), iterated n times from D = ∅
         ├─ Lemma 3 (slack δ_j → ∞, also after any finite deletion)           ✅ Slack.lean
         ├─ Theorem 2 (central interval [T, S_N − T] ⊆ P_N for large N)
         │  ├─ Lemma 6 (missing x in the central interval is S_j − u, 0 ≤ u < T)
         │  ├─ Lemma 7, Lemma 8 (states, labels)
         │  └─ potential argument (bounded Φ strictly increases)
         └─ Lemma 4 (a deletion-minimal sequence has a pair whose deletion leaves long gaps)
```

Remarks:
* The hypothesis `m < n` is not needed for the impossibility direction.
* Deleting terms of `a` produces neither a monotone nor a positive sequence in our encoding (deleted
  terms become `0`). Lemma 3, Theorem 2 and Lemma 4 are about nondecreasing *positive*
  sequences, so we need a **compression** operation: given `a` and a finite set `D` of indices,
  list the remaining terms in order (via `Nat.nth (· ∉ D)`), and prove that the compressed sequence
  has the same subset sums as `updateFinset a D 0`, is monotone, and is positive once `D`
  contains the (finitely many, initial) zero terms. This single tool handles both the "leading
  zeros" reduction and the passage from `A` to `B = A \ D` in Proposition 5.

## Order of work

1. **Compression** (`Erdos348/Compress.lean`): definition, same subset sums, monotone, positive. ✅
2. **Lemma 3** (`Erdos348/Slack.lean`). ✅ Proved in a version *with tolerance `C`*: it is
   enough that, after deleting any single term, every large `y` lies at most `C` above a subset
   sum. With `C = 0` this is the paper's Lemma 3; with `C = ∑_{j∈D} a_j` it applies to the
   compression `A \ D`, which replaces the paper's one-line index-shift argument.
3. **Theorem 2** (`Erdos348/CentralInterval.lean`): first a complete paper proof in
   `notes/central_interval.md`, reviewed before any Lean. The paper's bounded sub-case is to be
   rewritten.
4. **Lemma 4** (`Erdos348/Gaps.lean`).
5. **Proposition 5** and its iteration (`Erdos348/Extension.lean`), closing the last `sorry`.

## Points where the paper is terse (to be checked carefully)

* The bounded case ("eventually a positive constant") is asserted without proof. Done here in
  `Erdos348/Bounded.lean`.
* Lemma 3: the index shift under a finite deletion, and why the missing integers tend to
  infinity, are compressed.
* Theorem 2: several "sufficiently large" thresholds (`J_1`, `J`) are not quantified.
  "Central interval" is never formally defined (it means `[T, S_N − T]`).
