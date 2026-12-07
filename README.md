# Erdős Problem 348 in Lean 4

A formal verification, in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4), of the solution of
[Erdős Problem #348](https://www.erdosproblems.com/348).

**Status: work in progress.** The constructions (the cases `m = 0` and `m = 1`) are fully
proved. The impossibility of `m ≥ 2`, the heart of the problem, is still open in this
repository (one `sorry`, in `Erdos348/Impossibility.lean`).

## The problem

Think of a sequence of positive integers `a₁ ≤ a₂ ≤ a₃ ≤ …` as a collection of coins. The
sequence is **complete** if every sufficiently large integer can be paid exactly, using each
coin at most once.

Erdős and Graham asked: for which `0 ≤ m < n` is there a complete sequence that

1. stays complete after removing **any** `m` of its terms, but
2. is no longer complete after removing **any** `n` of its terms?

In other words, can a sequence have "robustness" exactly `m`?

* `m = 0` works: the powers of two `1, 2, 4, 8, …`. Every integer has a binary expansion,
  but after removing `2ʲ` no subset sum is congruent to `2ʲ` modulo `2ʲ⁺¹`.
* `m = 1` works: the Fibonacci numbers `1, 1, 2, 3, 5, 8, …`. Removing one term keeps the
  sequence complete (by Brown's criterion), while removing two terms leaves infinitely many
  gaps.
* The case `(m, n) = (2, 3)` was the first open case.

J. Geneson ([arXiv:2609.25107](https://arxiv.org/abs/2609.25107), 2026) proved that the answer
is **exactly `m ≤ 1`**: if a sequence survives the removal of any two terms, then for every `n`
some well-chosen set of `n` terms can be removed without destroying completeness. The proof
is long and recent; the goal of this repository is to check it completely in Lean.

## The formal statement

The statement is taken verbatim from Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/348.lean)
repository. It lives in [`Challenge.lean`](Challenge.lean), which imports only Mathlib:

```lean
theorem erdos_348 :
    { (m, n) | (m) (n) (_ : m < n) (a : ℕ → ℕ) (_ : Monotone a)
      (_ : ∀ s, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
        (_ : ∀ t, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) } =
    erdos_348.answer
```

where `erdos_348.answer = {(m, n) | m < n ∧ m ≤ 1}`. Conventions: sequences are indexed from
`0`; "removing" the terms with indices in a finite set `s` means setting them to `0`; and
completeness allows finitely many exceptions.

## Repository map

| File | Content |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it uses (Mathlib only). |
| [`Solution.lean`](Solution.lean) | The same theorem, proved from the library below. |
| [`Erdos348/Defs.lean`](Erdos348/Defs.lean) | Copies of the definitions, identical to `Challenge.lean`. |
| [`Erdos348/Deletion.lean`](Erdos348/Deletion.lean) | Deleting terms: monotonicity, `IsWitness`. |
| [`Erdos348/Brown.lean`](Erdos348/Brown.lean) | Brown's completeness criterion. |
| [`Erdos348/PowersOfTwo.lean`](Erdos348/PowersOfTwo.lean) | The case `m = 0`. |
| [`Erdos348/Fibonacci.lean`](Erdos348/Fibonacci.lean) | The case `m = 1`. |
| [`Erdos348/Bounded.lean`](Erdos348/Bounded.lean) | `m ≥ 2`: the bounded case. |
| [`Erdos348/Compress.lean`](Erdos348/Compress.lean) | Closing up the gaps left by deleted terms. |
| [`Erdos348/Slack.lean`](Erdos348/Slack.lean) | Geneson's Lemma 3: the prefix slack tends to infinity. |
| [`Erdos348/Impossibility.lean`](Erdos348/Impossibility.lean) | The case `m ≥ 2` (in progress). |
| [`Erdos348/Main.lean`](Erdos348/Main.lean) | Assembles the main theorem from the three cases. |

The repository follows the [Palomar](https://palomar-registry.org/) template, so that the
finished proof can be checked by `lake comparator` and submitted to the Palomar registry.

## Building

```sh
lake exe cache get
lake build
```

## Use of AI

This formalization is developed by Manuel Oliveira Anão with the assistance of Claude
(Anthropic), which wrote much of the Lean code under his direction and review. Correctness does
not rely on trust in either: every proof is checked by the Lean kernel, and the final result
will be verified with `#print axioms` (only `propext`, `Classical.choice`, `Quot.sound`) and
with `lake comparator`.

## License

Apache License 2.0, see [`LICENSE`](LICENSE). The statement and definitions are adapted from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache 2.0).
