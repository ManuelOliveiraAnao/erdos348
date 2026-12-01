module

public import Erdos348.PowersOfTwo
public import Erdos348.Fibonacci
public import Erdos348.Impossibility

/-!
# Erdős Problem 348: assembling the proof

The set of pairs `(m, n)` with `m < n` admitting a witness equals `{(m, n) | m < n ∧ m ≤ 1}`:
* `⊆` is `le_one_of_isWitness`;
* `⊇` uses the powers of two for `m = 0` and the Fibonacci numbers for `m = 1`, together with
  `IsWitness.mono_right` to pass from `n = m + 1` to any `n > m`.
-/

@[expose] public section

namespace Erdos348

/-- The main theorem, with the same statement as `Erdos348.erdos_348` in `Challenge.lean`. -/
theorem erdos_348_main :
    { (m, n) | (m) (n) (_ : m < n) (a : ℕ → ℕ) (_ : Monotone a)
      (_ : ∀ s, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
        (_ : ∀ t, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) } =
    erdos_348.answer := by
  ext ⟨m, n⟩
  constructor
  · rintro ⟨m, n, hmn, a, ha, h₁, h₂, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hmn, le_one_of_isWitness hmn ⟨ha, h₁, h₂⟩⟩
  · rintro ⟨hmn, hm⟩
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · obtain ⟨ha, h₁, h₂⟩ := isWitness_two_pow.mono_right hmn
      exact ⟨0, n, hmn, _, ha, h₁, h₂, rfl⟩
    · obtain ⟨ha, h₁, h₂⟩ := isWitness_fib.mono_right hmn
      exact ⟨1, n, hmn, _, ha, h₁, h₂, rfl⟩

end Erdos348
