module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Update
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Definitions for Erdős Problem 348

These definitions must stay *syntactically identical* to the ones in `Challenge.lean`:
Comparator checks that the theorem proved in `Solution.lean` has exactly the statement
advertised in `Challenge.lean`, including every definition it mentions.

The definitions are copied from `FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean`
in `google-deepmind/formal-conjectures`, moved into the `Erdos348` namespace.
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

end Erdos348
