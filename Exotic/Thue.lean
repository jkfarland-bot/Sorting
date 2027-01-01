import Mathlib
import Exotic.Common

/-!
# Theorem 28: `2d⁵` is never `p + k³(k+d)²`  (d ≥ 2, k ≥ 0)

`X³(X+d)² − 2d⁵ = (X² + d²)(X³ + 2dX² − 2d³)`.  A representation needs the cubic factor to be `−1`, i.e. a solution of the
Thue equation `k³ + 2k²d − 2d³ = −1`.  PARI/GP `thue(thueinit(x^3+2*x^2-2, 1), -1)` (unconditional) gives exactly
`(−1,−1), (−1,0), (−1,1), (47,56)`; we take that list as the hypothesis `hthue`.  At `(47,56)` the other factor is
`47² + 56² = 5345 = 5 · 1069`, so it is not prime either.
-/

theorem two_d5
    (hthue : ∀ k d : ℤ, 0 ≤ k → 1 ≤ d → k ^ 3 + 2 * d * k ^ 2 - 2 * d ^ 3 = -1 → k = 47 ∧ d = 56)
    (d k : ℤ) (hd : 2 ≤ d) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k ^ 3 * (k + d) ^ 2 ≠ 2 * d ^ 5 := by
  intro h
  have key : (p : ℤ) = (k ^ 2 + d ^ 2) * (-(k ^ 3 + 2 * d * k ^ 2 - 2 * d ^ 3)) := by
    linear_combination h
  have hQ : 4 ≤ k ^ 2 + d ^ 2 := by nlinarith
  set C := k ^ 3 + 2 * d * k ^ 2 - 2 * d ^ 3 with hC
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hCneg : C < 0 := by
    by_contra hc
    push Not at hc
    have : (k ^ 2 + d ^ 2) * (-C) ≤ 0 := by nlinarith
    linarith
  rcases lt_or_eq_of_le (show C ≤ -1 by omega) with hlt | heq
  · exact no_prime_eq_mul p hp _ _ (by linarith) (by linarith) key
  · obtain ⟨rfl, rfl⟩ := hthue k d hk (by linarith) heq
    have h5345 : (p : ℤ) = 5345 := by rw [key, heq]; norm_num
    have : p = 5345 := by exact_mod_cast h5345
    rw [this] at hp
    norm_num at hp

#print axioms two_d5
