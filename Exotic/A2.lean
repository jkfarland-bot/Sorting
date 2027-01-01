import Mathlib
import Exotic.Common

/-!
# An `a ≠ 0` family: prime + k(k+3)²(k+7)²  (a = 2, b = 21, Pell s² − 5y² = 4)

Here `f(k) = k(k² + 10k + 21)²`.  Writing `F = F_{2j}`, `H = F_{2j+1}` (so `H² − HF − F² = 1`), the two
positive Pell branches give the exceptions
  `n₁ = (F+4)²(F+2H−2)(F²+FH+4H+5)`   (j ≥ 2: 26411, 1036800, 70470000, 6658843191, ...)
  `n₂ = (F−4)²(2H−3F−2)(2F²−FH−4F+4H+5)` (j ≥ 4: 195075, 37079856, 5193843200, 668455715175, ...).
The root of the cubic factor sits at `H − 1 + θ` resp. `H − F − 6 + θ'` with `θ, θ'` bounded away from `0, 1`:
the golden-ratio offset law `‖2φ‖` of Theorem 5' made explicit.
-/

theorem a2_branch1 (F H : ℤ) (hcas : H ^ 2 - H * F - F ^ 2 - 1 = 0) (hF : 3 ≤ F) (hH : 0 < H)
    (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k ^ 2 + 10 * k + 21) ^ 2 ≠
      (F + 4) ^ 2 * (F + 2 * H - 2) * (F ^ 2 + F * H + 4 * H + 5) := by
  intro h
  set Q := k ^ 2 + (6 - F) * k + (F ^ 2 + F * H + 4 * H + 5) with hQdef
  set C := k ^ 3 + (14 + F) * k ^ 2 + (-F * H + 8 * F - 4 * H + 53) * k
      + (-F ^ 3 - 2 * F ^ 2 * H - 6 * F ^ 2 - 16 * F * H - 32 * H + 32) with hCdef
  have key : (p : ℤ) = Q * (-C) := by
    simp only [hQdef, hCdef]
    linear_combination h - k * (F + 4) ^ 2 * hcas
  have hHF : F < H := by nlinarith
  have hQ : 2 ≤ Q := by simp only [hQdef]; nlinarith [sq_nonneg (2 * k + 6 - F)]
  set S0 := k ^ 2 + (F + H + 13) * k + (7 * F + H ^ 2 + 8 * H + 40) with hS0
  set S1 := k ^ 2 + (F + H + 14) * k + (8 * F + H ^ 2 + 10 * H + 53) with hS1
  have hC0 : C = (k - (H - 1)) * S0 + (-F ^ 3 - 2 * F ^ 2 * H - 6 * F ^ 2 - 9 * F * H - 7 * F
      + H ^ 3 + 7 * H ^ 2 - 8) := by simp only [hCdef, hS0]; ring
  have hC1 : C = (k - H) * S1 + (-F ^ 3 - 2 * F ^ 2 * H - 6 * F ^ 2 - 8 * F * H + H ^ 3
      + 10 * H ^ 2 + 21 * H + 32) := by simp only [hCdef, hS1]; ring
  have hR0 : -F ^ 3 - 2 * F ^ 2 * H - 6 * F ^ 2 - 9 * F * H - 7 * F + H ^ 3 + 7 * H ^ 2 - 8
      = F ^ 2 - 2 * F * H - 6 * F + H - 1 := by linear_combination (F + H + 7) * hcas
  have hR1 : -F ^ 3 - 2 * F ^ 2 * H - 6 * F ^ 2 - 8 * F * H + H ^ 3 + 10 * H ^ 2 + 21 * H + 32
      = 4 * F ^ 2 + 2 * F * H + F + 22 * H + 42 := by linear_combination (F + H + 10) * hcas
  have hS0pos : 0 ≤ S0 := by
    simp only [hS0]; have : 0 ≤ (F + H + 13) * k := mul_nonneg (by linarith) hk
    nlinarith [sq_nonneg k, sq_nonneg H]
  have hS1pos : 0 ≤ S1 := by
    simp only [hS1]; have : 0 ≤ (F + H + 14) * k := mul_nonneg (by linarith) hk
    nlinarith [sq_nonneg k, sq_nonneg H]
  rcases le_or_gt k (H - 1) with hk2 | hk2
  · have h1 : (k - (H - 1)) * S0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS0pos
    have hneg : C ≤ -2 := by rw [hC0, hR0]; nlinarith
    exact no_prime_eq_mul p hp _ _ hQ (by linarith) key
  · have h1 : 0 ≤ (k - H) * S1 := mul_nonneg (by linarith) hS1pos
    have hpos : 0 < C := by rw [hC1, hR1]; nlinarith
    have : (p : ℤ) < 0 := by rw [key]; nlinarith
    have : (0 : ℤ) ≤ p := by positivity
    linarith

theorem a2_branch2 (F H : ℤ) (hcas : H ^ 2 - H * F - F ^ 2 - 1 = 0) (hF : 21 ≤ F) (hH : 0 < H)
    (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k ^ 2 + 10 * k + 21) ^ 2 ≠
      (F - 4) ^ 2 * (2 * H - 3 * F - 2) * (2 * F ^ 2 - F * H - 4 * F + 4 * H + 5) := by
  intro h
  set Q := k ^ 2 + (F + 6) * k + (2 * F ^ 2 - F * H - 4 * F + 4 * H + 5) with hQdef
  set C := k ^ 3 + (14 - F) * k ^ 2 + (-F ^ 2 + F * H - 4 * F - 4 * H + 53) * k
      + (3 * F ^ 3 - 2 * F ^ 2 * H - 22 * F ^ 2 + 16 * F * H + 32 * F - 32 * H + 32) with hCdef
  have key : (p : ℤ) = Q * (-C) := by
    simp only [hQdef, hCdef]
    linear_combination h - k * (F - 4) ^ 2 * hcas
  have hup : 50 * H < 81 * F := by nlinarith
  have hlo : 323 * F < 200 * H := by nlinarith
  have hQ : 2 ≤ Q := by
    simp only [hQdef]; have : 0 ≤ (F + 6) * k := mul_nonneg (by linarith) hk
    nlinarith [sq_nonneg k]
  set S0 := k ^ 2 + (-2 * F + H + 8) * k + (F ^ 2 - 2 * F * H + H ^ 2 - 2 * H + 5) with hS0
  set S1 := k ^ 2 + (-2 * F + H + 9) * k + (F ^ 2 - 2 * F * H - 3 * F + H ^ 2 + 8) with hS1
  have hC0 : C = (k - (H - F - 6)) * S0 + (2 * F ^ 3 + F ^ 2 * H - 28 * F ^ 2 - 3 * F * H ^ 2
      + 30 * F * H + 27 * F + H ^ 3 - 8 * H ^ 2 - 15 * H + 2) := by simp only [hCdef, hS0]; ring
  have hC1 : C = (k - (H - F - 5)) * S1 + (2 * F ^ 3 + F ^ 2 * H - 24 * F ^ 2 - 3 * F * H ^ 2
      + 23 * F * H + 39 * F + H ^ 3 - 5 * H ^ 2 - 24 * H - 8) := by simp only [hCdef, hS1]; ring
  have hR0 : 2 * F ^ 3 + F ^ 2 * H - 28 * F ^ 2 - 3 * F * H ^ 2 + 30 * F * H + 27 * F + H ^ 3
      - 8 * H ^ 2 - 15 * H + 2 = -36 * F ^ 2 + 22 * F * H + 25 * F - 14 * H - 6 := by
    linear_combination (-2 * F + H - 8) * hcas
  have hR1 : 2 * F ^ 3 + F ^ 2 * H - 24 * F ^ 2 - 3 * F * H ^ 2 + 23 * F * H + 39 * F + H ^ 3
      - 5 * H ^ 2 - 24 * H - 8 = -29 * F ^ 2 + 18 * F * H + 37 * F - 23 * H - 13 := by
    linear_combination (-2 * F + H - 5) * hcas
  have hS0pos : 0 ≤ S0 := by
    simp only [hS0]; nlinarith [sq_nonneg (2 * k + (-2 * F + H + 8))]
  have hS1pos : 0 ≤ S1 := by
    simp only [hS1]; nlinarith [sq_nonneg (2 * k + (-2 * F + H + 9))]
  rcases le_or_gt k (H - F - 6) with hk2 | hk2
  · have h1 : (k - (H - F - 6)) * S0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS0pos
    have hneg : C ≤ -2 := by rw [hC0, hR0]; nlinarith
    exact no_prime_eq_mul p hp _ _ hQ (by linarith) key
  · have h1 : 0 ≤ (k - (H - F - 5)) * S1 := mul_nonneg (by linarith) hS1pos
    have hpos : 0 < C := by rw [hC1, hR1]; nlinarith
    have : (p : ℤ) < 0 := by rw [key]; nlinarith
    have : (0 : ℤ) ≤ p := by positivity
    linarith

/-- **Theorem 22.** With `F = F_{2j}`, `H = F_{2j+1}`: for `j ≥ 2`, `(F+4)²(F+2H−2)(F²+FH+4H+5)`, and for
`j ≥ 4`, `(F−4)²(2H−3F−2)(2F²−FH−4F+4H+5)`, are never `p + k(k+3)²(k+7)²` (p prime, k ≥ 0). -/
theorem a2_family (j : ℕ) (k p : ℕ) (hp : p.Prime) :
    let F : ℤ := Nat.fib (2 * j)
    let H : ℤ := Nat.fib (2 * j + 1)
    (2 ≤ j → (p : ℤ) + k * (k ^ 2 + 10 * k + 21) ^ 2 ≠
        (F + 4) ^ 2 * (F + 2 * H - 2) * (F ^ 2 + F * H + 4 * H + 5)) ∧
    (4 ≤ j → (p : ℤ) + k * (k ^ 2 + 10 * k + 21) ^ 2 ≠
        (F - 4) ^ 2 * (2 * H - 3 * F - 2) * (2 * F ^ 2 - F * H - 4 * F + 4 * H + 5)) := by
  intro F H
  have hcas : H ^ 2 - H * F - F ^ 2 - 1 = 0 := by
    have h := cassini' (2 * j)
    have hm : ((-1 : ℤ)) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hm] at h; simp only [F, H]; linarith
  have hH : (0 : ℤ) < H := by simp only [H]; exact_mod_cast Nat.fib_pos.mpr (by omega)
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have h3 : (3 : ℕ) ≤ Nat.fib (2 * j) := by
      have : Nat.fib 4 ≤ Nat.fib (2 * j) := Nat.fib_mono (by omega)
      simpa [Nat.fib] using this
    exact a2_branch1 F H hcas (by simp only [F]; exact_mod_cast h3) hH k (by positivity) p hp
  · have h21 : (21 : ℕ) ≤ Nat.fib (2 * j) := by
      have : Nat.fib 8 ≤ Nat.fib (2 * j) := Nat.fib_mono (by omega)
      simpa [Nat.fib] using this
    exact a2_branch2 F H hcas (by simp only [F]; exact_mod_cast h21) hH k (by positivity) p hp

#print axioms a2_family
