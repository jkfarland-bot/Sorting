import Mathlib
import Exotic.Common

/-!
# Theorem 3 / Theorem 18 ("if" half): every Pell solution gives an exotic factorization

For `f = X(X²+5aX+b)²`, every integer solution of `x² − 5y² = 4(b − 5a²)` yields an integer `n` with
`f(X) − n = (X² + uX + w)(X³ + (10a−u)X² + pX + q)` over `ℤ`, where `u = y + 3a`.
-/

/-- Solutions of `x² − 5y² = 4N` have `x ≡ y (mod 2)`. -/
lemma pell_parity (x y N : ℤ) (h : x ^ 2 - 5 * y ^ 2 = 4 * N) : ∃ t, x = y + 2 * t := by
  have h2 : (2 : ℤ) ∣ (x - y) * (x + y) := ⟨2 * N + 2 * y ^ 2, by linear_combination h⟩
  rcases Int.prime_two.dvd_mul.mp h2 with h3 | h3
  · obtain ⟨t, ht⟩ := h3; exact ⟨t, by linarith⟩
  · obtain ⟨t, ht⟩ := h3; exact ⟨t - y, by linarith⟩

theorem pell_gives_factorization (a b x y : ℤ) (h : x ^ 2 - 5 * y ^ 2 = 4 * (b - 5 * a ^ 2)) :
    ∃ u w p q n : ℤ, u = y + 3 * a ∧ ∀ X : ℤ,
      X * (X ^ 2 + 5 * a * X + b) ^ 2 - n
        = (X ^ 2 + u * X + w) * (X ^ 3 + (10 * a - u) * X ^ 2 + p * X + q) := by
  obtain ⟨t, rfl⟩ := pell_parity x y _ h
  have h' : y * t + t ^ 2 - y ^ 2 = b - 5 * a ^ 2 := by linarith
  set u := y + 3 * a
  set w := -4 * a ^ 2 - 2 * a * t - 2 * a * y + b + t * y + 2 * y ^ 2
  set p := 25 * a ^ 2 - 10 * a * u + 2 * b + u ^ 2 - w
  set q := 10 * a * b - 10 * a * w - p * u + u * w
  refine ⟨u, w, p, q, -q * w, rfl, fun X => ?_⟩
  simp only [u, w, p, q]
  linear_combination (X * (y - 2 * a) ^ 2) * h'

/-- The unit `φ² = (3+√5)/2` acts on solutions: `(x, y) = (y + 2t, y) ↦ (4y + 3t, 2y + t)`. -/
lemma pell_step (y t N : ℤ) (h : (y + 2 * t) ^ 2 - 5 * y ^ 2 = 4 * N) :
    (4 * y + 3 * t) ^ 2 - 5 * (2 * y + t) ^ 2 = 4 * N := by
  linear_combination h

#print axioms pell_gives_factorization
#print axioms pell_step
