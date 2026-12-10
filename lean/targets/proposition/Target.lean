import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  let a (n : ℕ) : ℕ :=
    ∑ k ∈ Finset.range (n + 1), ∏ j ∈ Finset.range 6, (n + j * k).choose k
  ∃ b : ℕ → ℤ,
    b 0 = 1 ∧
    ∀ n : ℕ,
      ((n + 1 : ℕ) : ℤ) * b (n + 1) =
        ∑ k ∈ Finset.range (n + 1), (a (k + 1) : ℤ) * b (n - k)
