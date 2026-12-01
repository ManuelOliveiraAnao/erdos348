module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Update
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Erdős Problem 348

*Question.* For what values of `0 ≤ m < n` is there a complete sequence
`A = {a₁ ≤ a₂ ≤ ⋯}` of integers such that
1. `A` remains complete after removing any `m` elements, but
2. `A` is not complete after removing any `n` elements?

*Answer* (Geneson, arXiv:2609.25107, Theorem 1): exactly the pairs with `m ≤ 1`.

The statement below is copied from `FormalConjectures/ErdosProblems/348.lean` in
`google-deepmind/formal-conjectures`, together with the two definitions it uses (from
`FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean`), so that this file
imports only Mathlib.

Conventions of the formal statement:
* sequences are indexed from `0` and take values in `ℕ`;
* "removing" the terms with indices in a finite set `s` means setting them to `0`
  (`Function.updateFinset a s 0`), which does not change the set of subset sums;
* completeness allows finitely many exceptions (`∀ᶠ k in Filter.atTop`).
-/

@[expose] public section

namespace Erdos348

variable {M : Type*} [AddCommMonoid M]

/-- The set of subset sums of a sequence `ℕ → M`, where repetition is allowed. -/
def subseqSums' (A : ℕ → M) : Set M :=
  {n | ∃ B : Finset ℕ, n = ∑ i ∈ B, A i}

/-- A sequence `A` is complete if every sufficiently large element of `M` is a sum of
(not necessarily distinct) terms of `A`. -/
def IsAddCompleteNatSeq' [Preorder M] (A : ℕ → M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subseqSums' A

/-- The answer to Erdős Problem 348: the pairs `m < n` with `m ≤ 1`. -/
def erdos_348.answer : Set (ℕ × ℕ) := {(m, n) : ℕ × ℕ | m < n ∧ m ≤ 1}

/--
For what values of $0 \leq m < n$ is there a complete sequence
$A = \{a_1 \leq a_2 \leq \cdots\}$ of integers such that
 1. $A$ remains complete after removing any $m$ elements, but
 2. $A$ is not complete after removing any $n$ elements?

Geneson [Ge26, Theorem 1] proved that the pairs are exactly those with $m \leq 1$.
Completeness allows finitely many exceptions, and deletions remove indexed occurrences.
-/
theorem erdos_348 :
    { (m, n) | (m) (n) (_ : m < n) (a : ℕ → ℕ) (_ : Monotone a)
      (_ : ∀ s, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
        (_ : ∀ t, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) } =
    erdos_348.answer := by
  sorry

end Erdos348
