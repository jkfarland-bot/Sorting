import Mathlib

/-!
# Shared lemmas

`no_prime_eq_mul`: a prime is not a product of two integers of absolute value at least 2 — the
final step of every forced-exception proof.  `cassini'`: Cassini's identity for Fibonacci numbers.
-/

/-- A prime is never `a * b` with `2 ≤ a` and `2 ≤ b`. -/
lemma no_prime_eq_mul (p : ℕ) (hp : p.Prime) (a b : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : (p : ℤ) = a * b) : False := by
  lift a to ℕ using by omega
  lift b to ℕ using by omega
  have h' : p = a * b := by exact_mod_cast h
  rw [h', Nat.prime_mul_iff] at hp
  rcases hp with ⟨_, hb1⟩ | ⟨_, ha1⟩ <;> omega

/-- Cassini's identity, in the form used by the Fibonacci families. -/
lemma cassini' (n : ℕ) :
    (Nat.fib n : ℤ) ^ 2 + Nat.fib (n + 1) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2
      = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination (-1 : ℤ) * ih
