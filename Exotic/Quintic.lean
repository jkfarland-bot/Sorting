import Mathlib
import Exotic.Common

/-!
# Fibonacci forced exceptions for prime + k(k²+1)²

Abstract form of Theorem 1 of PROOFS.md: if `G² + F·G − F² = −1` (Cassini),
`F ≥ 5` and `0 < G < F`, then neither `n_A = F²(F³−F−G)` nor `n_B = F²(F³+G)`
is `p + k(k²+1)²` with `p` prime and `k ≥ 0`.  Instantiated with consecutive
Fibonacci numbers `F = F_m`, `G = F_{m-1}` (m odd, m ≥ 5) at the end.
-/

theorem exoticA (F G : ℤ) (hcas : G ^ 2 + F * G - F ^ 2 + 1 = 0) (hF : 5 ≤ F) (hG : 0 < G)
    (hGF : G < F) (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k ^ 2 + 1) ^ 2 ≠ F ^ 2 * (F ^ 3 - F - G) := by
  intro h
  have key : (p : ℤ) = (k ^ 2 - G * k + F ^ 2) *
      (-(k ^ 3 + G * k ^ 2 + (1 - F * G) * k + (G + F - F ^ 3))) := by
    linear_combination h + (-k * (k ^ 2 - F * k + 1)) * hcas
  have hQ : 2 ≤ k ^ 2 - G * k + F ^ 2 := by nlinarith [sq_nonneg (2 * k - G)]
  have hS : F ^ 2 + 1 ≤ k ^ 2 + (F + G) * k + F ^ 2 + 1 := by nlinarith
  have hC : k ^ 3 + G * k ^ 2 + (1 - F * G) * k + (G + F - F ^ 3)
      = (k - F) * (k ^ 2 + (F + G) * k + F ^ 2 + 1) + (2 * F + G) := by ring
  rcases le_or_gt F k with hkF | hkF
  · have h1 : 0 ≤ (k - F) * (k ^ 2 + (F + G) * k + F ^ 2 + 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h2 : 0 < (k ^ 2 - G * k + F ^ 2) *
        (k ^ 3 + G * k ^ 2 + (1 - F * G) * k + (G + F - F ^ 3)) :=
      mul_pos (by linarith) (by rw [hC]; linarith)
    have : (p : ℤ) < 0 := by rw [key]; nlinarith
    have : (0 : ℤ) ≤ p := by positivity
    linarith
  · have h1 : (k - F) * (k ^ 2 + (F + G) * k + F ^ 2 + 1) ≤
        -(k ^ 2 + (F + G) * k + F ^ 2 + 1) := by nlinarith
    exact no_prime_eq_mul p hp _ _ hQ (by rw [hC]; nlinarith) key

theorem exoticB (F G : ℤ) (hcas : G ^ 2 + F * G - F ^ 2 + 1 = 0) (hF : 5 ≤ F) (hG : 0 < G)
    (hGF : G < F) (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k ^ 2 + 1) ^ 2 ≠ F ^ 2 * (F ^ 3 + G) := by
  intro h
  have key : (p : ℤ) = (k ^ 2 + (F + G) * k + F ^ 2) *
      (-(k ^ 3 - (F + G) * k ^ 2 + (F ^ 2 + F * G + 1) * k - (F ^ 3 + G))) := by
    linear_combination h + (-k * (k ^ 2 - F * k + 1)) * hcas
  have hQ : 2 ≤ k ^ 2 + (F + G) * k + F ^ 2 := by nlinarith
  have hR : F ^ 2 + 1 - G ^ 2 ≤ k ^ 2 - G * k + F ^ 2 + 1 := by nlinarith [sq_nonneg (k - G)]
  have hC : k ^ 3 - (F + G) * k ^ 2 + (F ^ 2 + F * G + 1) * k - (F ^ 3 + G)
      = (k - F) * (k ^ 2 - G * k + F ^ 2 + 1) + (F - G) := by ring
  have hRpos : 0 < k ^ 2 - G * k + F ^ 2 + 1 := by nlinarith [sq_nonneg (2 * k - G)]
  rcases le_or_gt F k with hkF | hkF
  · have h1 : 0 ≤ (k - F) * (k ^ 2 - G * k + F ^ 2 + 1) :=
      mul_nonneg (by linarith) hRpos.le
    have h2 : 0 < (k ^ 2 + (F + G) * k + F ^ 2) *
        (k ^ 3 - (F + G) * k ^ 2 + (F ^ 2 + F * G + 1) * k - (F ^ 3 + G)) :=
      mul_pos (by linarith) (by rw [hC]; linarith)
    have : (p : ℤ) < 0 := by rw [key]; nlinarith
    have : (0 : ℤ) ≤ p := by positivity
    linarith
  · have h1 : (k - F) * (k ^ 2 - G * k + F ^ 2 + 1) ≤ -(k ^ 2 - G * k + F ^ 2 + 1) := by
      nlinarith
    have h4 : 4 * (k ^ 2 - G * k + F ^ 2 + 1) ≥ 4 * F ^ 2 + 4 - G ^ 2 := by
      nlinarith [sq_nonneg (2 * k - G)]
    exact no_prime_eq_mul p hp _ _ hQ (by rw [hC]; nlinarith) key

/-- **Theorem 1 (Fibonacci family).** For odd `m = 2j+1 ≥ 5`, with `F = F_m`, `G = F_{m-1}`,
neither `F²(F³−F−G)` nor `F²(F³+G)` is a prime plus `k(k²+1)²` for any natural `k`. -/
theorem fibonacci_family (j : ℕ) (hj : 2 ≤ j) (k : ℕ) (p : ℕ) (hp : p.Prime) :
    let F : ℤ := Nat.fib (2 * j + 1)
    let G : ℤ := Nat.fib (2 * j)
    (p : ℤ) + k * (k ^ 2 + 1) ^ 2 ≠ F ^ 2 * (F ^ 3 - F - G) ∧
    (p : ℤ) + k * (k ^ 2 + 1) ^ 2 ≠ F ^ 2 * (F ^ 3 + G) := by
  intro F G
  have hcas : G ^ 2 + F * G - F ^ 2 + 1 = 0 := by
    have h := cassini' (2 * j)
    have hm : ((-1 : ℤ)) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hm] at h
    simp only [F, G]; linarith
  have h5 : (5 : ℕ) ≤ Nat.fib (2 * j + 1) := by
    have : Nat.fib 5 ≤ Nat.fib (2 * j + 1) := Nat.fib_mono (by omega)
    simpa [Nat.fib] using this
  have hF : (5 : ℤ) ≤ F := by simp only [F]; exact_mod_cast h5
  have hG : (0 : ℤ) < G := by
    simp only [G]; exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hGF : G < F := by
    simp only [F, G]
    have : Nat.fib (2 * j) < Nat.fib (2 * j + 1) := Nat.fib_lt_fib_succ (by omega)
    exact_mod_cast this
  exact ⟨exoticA F G hcas hF hG hGF k (by positivity) p hp,
    exoticB F G hcas hF hG hGF k (by positivity) p hp⟩

/-! ## Theorem 13: squares of the Fibonacci family are never prime + k(k+1)⁴ -/

theorem squaredA (F G : ℤ) (hcas : G ^ 2 + F * G - F ^ 2 + 1 = 0) (hF : 5 ≤ F) (hG : 0 < G)
    (hGF : G < F) (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k + 1) ^ 4 ≠ (F ^ 2 * (F ^ 3 - F - G)) ^ 2 := by
  intro h
  set Qt := k ^ 2 + (2 * F ^ 2 - G ^ 2) * k + F ^ 4 with hQt
  set Ct := k ^ 3 + (-2 * F * G - G ^ 2 + 2) * k ^ 2
      + (2 * F ^ 3 * G + F ^ 2 * G ^ 2 - 4 * F * G - 2 * G ^ 2 + 1) * k
      + (-F ^ 6 + 2 * F ^ 4 + 2 * F ^ 3 * G - F ^ 2 - 2 * F * G - G ^ 2) with hCt
  have key : (p : ℤ) = Qt * (-Ct) := by
    simp only [hQt, hCt]
    linear_combination h + (k * (2 * F ^ 6 + F ^ 4 * k - 2 * F ^ 4 - F ^ 3 * G * k - 2 * F ^ 3 * G
      - F ^ 2 * G ^ 2 * k - F ^ 2 * k ^ 2 - 3 * F ^ 2 * k - F ^ 2 + F * G * k ^ 2 + 2 * F * G * k
      + F * G + G ^ 2 * k ^ 2 + 2 * G ^ 2 * k + G ^ 2 - 2 * k ^ 3 - 5 * k ^ 2 - 4 * k - 1)) * hcas
  have hG2 : G ^ 2 = F ^ 2 - F * G - 1 := by linarith
  have hQ : 2 ≤ Qt := by
    have : 0 ≤ (2 * F ^ 2 - G ^ 2) * k := mul_nonneg (by nlinarith) hk
    nlinarith [sq_nonneg k, pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 5) hF 4]
  -- below the root: k ≤ F² - 2
  set S0 := k ^ 2 + (F ^ 2 - 2 * F * G - G ^ 2) * k + (F ^ 4 - 2 * F ^ 2 + 1) with hS0
  have hC0 : Ct = (k - (F ^ 2 - 2)) * S0 + (-2 * F ^ 4 + 2 * F ^ 3 * G + 4 * F ^ 2 - 2 * F * G - G ^ 2 - 2) := by
    simp only [hCt, hS0]; ring
  set S1 := k ^ 2 + (F ^ 2 - 2 * F * G - G ^ 2 + 1) * k + (F ^ 4 - 2 * F * G - G ^ 2) with hS1
  have hC1 : Ct = (k - (F ^ 2 - 1)) * S1 + (F ^ 4 - F ^ 2 * G ^ 2 - F ^ 2) := by
    simp only [hCt, hS1]; ring
  have hFG : F * G < F ^ 2 := by nlinarith
  have hS0pos : 0 ≤ S0 := by
    simp only [hS0]
    nlinarith [sq_nonneg (2 * k + (1 - F * G)), sq_nonneg (F ^ 2 - 1), mul_pos hG (by linarith : (0:ℤ) < F)]
  have hS1pos : 0 ≤ S1 := by
    simp only [hS1]
    nlinarith [sq_nonneg (2 * k + (2 - F * G)), mul_pos hG (by linarith : (0:ℤ) < F)]
  rcases le_or_gt k (F ^ 2 - 2) with hk2 | hk2
  · have h1 : (k - (F ^ 2 - 2)) * S0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS0pos
    have hR : -2 * F ^ 4 + 2 * F ^ 3 * G + 4 * F ^ 2 - 2 * F * G - G ^ 2 - 2
        = -(2 * F ^ 2 - 1) * G ^ 2 := by linear_combination (2 * F ^ 2 - 2) * hcas
    have hneg : Ct ≤ -2 := by
      rw [hC0, hR]; nlinarith [mul_pos hG hG, sq_nonneg F]
    exact no_prime_eq_mul p hp _ _ hQ (by linarith) key
  · have h1 : 0 ≤ (k - (F ^ 2 - 1)) * S1 := mul_nonneg (by linarith) hS1pos
    have hR : F ^ 4 - F ^ 2 * G ^ 2 - F ^ 2 = F ^ 3 * G := by linear_combination (-F ^ 2) * hcas
    have hpos : 0 < Ct := by
      rw [hC1, hR]; have := mul_pos (pow_pos (by linarith : (0:ℤ) < F) 3) hG; linarith
    have : (p : ℤ) < 0 := by rw [key]; nlinarith
    have : (0 : ℤ) ≤ p := by positivity
    linarith

theorem squaredB (F G : ℤ) (hcas : G ^ 2 + F * G - F ^ 2 + 1 = 0) (hF : 5 ≤ F) (hG : 0 < G)
    (hGF : G < F) (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k + 1) ^ 4 ≠ (F ^ 2 * (F ^ 3 + G)) ^ 2 := by
  intro h
  set Qt := k ^ 2 + (F ^ 2 - 2 * F * G - G ^ 2) * k + F ^ 4 with hQt
  set Ct := k ^ 3 + (F ^ 2 - G ^ 2 + 2) * k ^ 2
      + (-F ^ 4 + F ^ 2 * G ^ 2 + 2 * F ^ 2 - 2 * G ^ 2 + 1) * k
      + (-F ^ 6 - 2 * F ^ 3 * G - G ^ 2) with hCt
  have key : (p : ℤ) = Qt * (-Ct) := by
    simp only [hQt, hCt]
    linear_combination h + (k * (2 * F ^ 6 + F ^ 4 * k - F ^ 3 * G * k + 2 * F ^ 3 * G
      - F ^ 2 * G ^ 2 * k - F ^ 2 * k ^ 2 - 3 * F ^ 2 * k - F ^ 2 + F * G * k ^ 2 + 2 * F * G * k
      + F * G + G ^ 2 * k ^ 2 + 2 * G ^ 2 * k + G ^ 2 - 2 * k ^ 3 - 5 * k ^ 2 - 4 * k - 1)) * hcas
  have hFG : F * G < F ^ 2 := by nlinarith
  have hQ : 2 ≤ Qt := by
    simp only [hQt]
    nlinarith [sq_nonneg (2 * k + (1 - F * G)), mul_pos hG (by linarith : (0:ℤ) < F),
      pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 5) hF 4]
  set S0 := k ^ 2 + (2 * F ^ 2 - G ^ 2 + 1) * k + (F ^ 4 + F ^ 2 - G ^ 2) with hS0
  have hC0 : Ct = (k - (F ^ 2 - 1)) * S0 + (-2 * F ^ 3 * G - F ^ 2 * G ^ 2 - F ^ 2) := by
    simp only [hCt, hS0]; ring
  set S1 := k ^ 2 + (2 * F ^ 2 - G ^ 2 + 2) * k + (F ^ 4 + 4 * F ^ 2 - 2 * G ^ 2 + 1) with hS1
  have hC1 : Ct = (k - F ^ 2) * S1 + (4 * F ^ 4 - 2 * F ^ 3 * G - 2 * F ^ 2 * G ^ 2 + F ^ 2 - G ^ 2) := by
    simp only [hCt, hS1]; ring
  have hG2 : G ^ 2 < F ^ 2 := by nlinarith
  have hS0pos : 0 ≤ S0 := by
    simp only [hS0]; have : 0 ≤ (2 * F ^ 2 - G ^ 2 + 1) * k := mul_nonneg (by nlinarith) hk
    nlinarith [sq_nonneg k]
  have hS1pos : 0 ≤ S1 := by
    simp only [hS1]; have : 0 ≤ (2 * F ^ 2 - G ^ 2 + 2) * k := mul_nonneg (by nlinarith) hk
    nlinarith [sq_nonneg k]
  rcases le_or_gt k (F ^ 2 - 1) with hk2 | hk2
  · have h1 : (k - (F ^ 2 - 1)) * S0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS0pos
    have hneg : Ct ≤ -2 := by
      rw [hC0]; nlinarith [mul_pos (pow_pos (by linarith : (0:ℤ) < F) 3) hG, sq_nonneg (F * G)]
    exact no_prime_eq_mul p hp _ _ hQ (by linarith) key
  · have h1 : 0 ≤ (k - F ^ 2) * S1 := mul_nonneg (by linarith) hS1pos
    have hR : 4 * F ^ 4 - 2 * F ^ 3 * G - 2 * F ^ 2 * G ^ 2 + F ^ 2 - G ^ 2
        = 2 * F ^ 4 + 2 * F ^ 2 + F * G + 1 := by linear_combination (-2 * F ^ 2 - 1) * hcas
    have hpos : 0 < Ct := by
      rw [hC1, hR]; nlinarith [mul_pos hG (by linarith : (0:ℤ) < F), sq_nonneg (F ^ 2)]
    have : (p : ℤ) < 0 := by rw [key]; nlinarith
    have : (0 : ℤ) ≤ p := by positivity
    linarith

/-- **Theorem 13 (squared Fibonacci family).** For odd `m = 2j+1 ≥ 5`, with `F = F_m`,
`G = F_{m-1}`, neither `(F²(F³−F−G))²` nor `(F²(F³+G))²` is a prime plus `k(k+1)⁴`. -/
theorem squared_fibonacci_family (j : ℕ) (hj : 2 ≤ j) (k : ℕ) (p : ℕ) (hp : p.Prime) :
    let F : ℤ := Nat.fib (2 * j + 1)
    let G : ℤ := Nat.fib (2 * j)
    (p : ℤ) + k * (k + 1) ^ 4 ≠ (F ^ 2 * (F ^ 3 - F - G)) ^ 2 ∧
    (p : ℤ) + k * (k + 1) ^ 4 ≠ (F ^ 2 * (F ^ 3 + G)) ^ 2 := by
  intro F G
  have hcas : G ^ 2 + F * G - F ^ 2 + 1 = 0 := by
    have h := cassini' (2 * j)
    have hm : ((-1 : ℤ)) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hm] at h
    simp only [F, G]; linarith
  have h5 : (5 : ℕ) ≤ Nat.fib (2 * j + 1) := by
    have : Nat.fib 5 ≤ Nat.fib (2 * j + 1) := Nat.fib_mono (by omega)
    simpa [Nat.fib] using this
  have hF : (5 : ℤ) ≤ F := by simp only [F]; exact_mod_cast h5
  have hG : (0 : ℤ) < G := by
    simp only [G]; exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hGF : G < F := by
    simp only [F, G]
    have : Nat.fib (2 * j) < Nat.fib (2 * j + 1) := Nat.fib_lt_fib_succ (by omega)
    exact_mod_cast this
  exact ⟨squaredA F G hcas hF hG hGF k (by positivity) p hp,
    squaredB F G hcas hF hG hGF k (by positivity) p hp⟩


/-! ## Theorem 16: explicit EVEN forced exceptions for p + k(k²+5k+1)²

Here `f(k) = k(k²+5k+1)²` takes odd and even values, so no parity block applies to even `n`. -/

theorem evenP (F H : ℤ) (hcas : H ^ 2 - H * F - F ^ 2 - 1 = 0) (hF : 3 ≤ F) (hH : 0 < H)
    (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k ^ 2 + 5 * k + 1) ^ 2 ≠
      4 * (2 * F + 1) ^ 2 * (2 * F ^ 3 + 3 * F ^ 2 - 5 * F * H + 6 * F - 2 * H + 2) := by
  intro h
  set Q := k ^ 2 + (2 * H + 3) * k + (2 * F + 1) ^ 2 with hQdef
  set C := k ^ 3 + (7 - 2 * H) * k ^ 2 + (4 * F * H - 4 * F - 8 * H + 9) * k
      + (-8 * F ^ 3 - 12 * F ^ 2 + 20 * F * H - 24 * F + 8 * H - 8) with hCdef
  have key : (p : ℤ) = Q * (-C) := by
    simp only [hQdef, hCdef]
    linear_combination h + 4 * k * (2 * F * k + 10 * F - k ^ 2 - 4 * k + 4) * hcas
  have hQ : 2 ≤ Q := by
    simp only [hQdef]; have : 0 ≤ (2 * H + 3) * k := mul_nonneg (by linarith) hk
    nlinarith [sq_nonneg k]
  have hHF : F < H := by nlinarith
  have hH7 : 4 * H < 7 * F := by nlinarith
  have hH4 : 3 * H > 4 * F := by nlinarith
  set S0 := k ^ 2 + (2 * F - 2 * H + 4) * k + (4 * F ^ 2 - 2 * F - 2 * H - 3) with hS0
  set S1 := k ^ 2 + (2 * F - 2 * H + 5) * k + (4 * F ^ 2 + 2 * F - 4 * H - 1) with hS1
  have hC0 : C = (k - (2 * F - 3)) * S0 + (-28 * F ^ 2 + 16 * F * H - 24 * F + 14 * H + 1) := by
    simp only [hCdef, hS0]; ring
  have hC1 : C = (k - (2 * F - 2)) * S1 + (-16 * F ^ 2 + 12 * F * H - 30 * F + 16 * H - 6) := by
    simp only [hCdef, hS1]; ring
  have hS0pos : 0 ≤ S0 := by
    simp only [hS0]; nlinarith [sq_nonneg (2 * k + (2 * F - 2 * H + 4))]
  have hS1pos : 0 ≤ S1 := by
    simp only [hS1]; nlinarith [sq_nonneg (2 * k + (2 * F - 2 * H + 5))]
  rcases le_or_gt k (2 * F - 3) with hk2 | hk2
  · have h1 : (k - (2 * F - 3)) * S0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS0pos
    have hneg : C ≤ -2 := by rw [hC0]; nlinarith
    exact no_prime_eq_mul p hp _ _ hQ (by linarith) key
  · have h1 : 0 ≤ (k - (2 * F - 2)) * S1 := mul_nonneg (by linarith) hS1pos
    have hpos : 0 < C := by rw [hC1]; nlinarith
    have : (p : ℤ) < 0 := by rw [key]; nlinarith
    have : (0 : ℤ) ≤ p := by positivity
    linarith

theorem evenN (F H : ℤ) (hcas : H ^ 2 + F * H - F ^ 2 - 1 = 0) (hF : 3 ≤ F) (hH : 0 < H)
    (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k ^ 2 + 5 * k + 1) ^ 2 ≠
      4 * (2 * F + 1) ^ 2 * (2 * F ^ 3 + 3 * F ^ 2 + 5 * F * H + 6 * F + 2 * H + 2) := by
  intro h
  set Q := k ^ 2 + (3 - 2 * H) * k + (2 * F + 1) ^ 2 with hQdef
  set C := k ^ 3 + (7 + 2 * H) * k ^ 2 + (-4 * F * H - 4 * F + 8 * H + 9) * k
      + (-8 * F ^ 3 - 12 * F ^ 2 - 20 * F * H - 24 * F - 8 * H - 8) with hCdef
  have key : (p : ℤ) = Q * (-C) := by
    simp only [hQdef, hCdef]
    linear_combination h + 4 * k * (2 * F * k + 10 * F - k ^ 2 - 4 * k + 4) * hcas
  have hHF : H < F := by nlinarith
  have hQ : 2 ≤ Q := by
    simp only [hQdef]; nlinarith [sq_nonneg (2 * k + 3 - 2 * H)]
  set S0 := k ^ 2 + (2 * F + 2 * H + 6) * k + (4 * F ^ 2 + 6 * F + 6 * H + 3) with hS0
  set S1 := k ^ 2 + (2 * F + 2 * H + 7) * k + (4 * F ^ 2 + 10 * F + 8 * H + 9) with hS1
  have hC0 : C = (k - (2 * F - 1)) * S0 + (-4 * F ^ 2 - 8 * F * H - 24 * F - 14 * H - 11) := by
    simp only [hCdef, hS0]; ring
  have hC1 : C = (k - 2 * F) * S1 + (8 * F ^ 2 - 4 * F * H - 6 * F - 8 * H - 8) := by
    simp only [hCdef, hS1]; ring
  have hS0pos : 0 ≤ S0 := by
    simp only [hS0]; have : 0 ≤ (2 * F + 2 * H + 6) * k := mul_nonneg (by linarith) hk
    nlinarith [sq_nonneg k]
  have hS1pos : 0 ≤ S1 := by
    simp only [hS1]; have : 0 ≤ (2 * F + 2 * H + 7) * k := mul_nonneg (by linarith) hk
    nlinarith [sq_nonneg k]
  rcases le_or_gt k (2 * F - 1) with hk2 | hk2
  · have h1 : (k - (2 * F - 1)) * S0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS0pos
    have hneg : C ≤ -2 := by rw [hC0]; nlinarith
    exact no_prime_eq_mul p hp _ _ hQ (by linarith) key
  · have h1 : 0 ≤ (k - 2 * F) * S1 := mul_nonneg (by linarith) hS1pos
    have hHF' : H ≤ F - 1 := by linarith
    have hpos : 0 < C := by rw [hC1]; nlinarith
    have : (p : ℤ) < 0 := by rw [key]; nlinarith
    have : (0 : ℤ) ≤ p := by positivity
    linarith

/-- **Theorem 16.** For `j ≥ 2`, with `F = F_{2j}`, `H = F_{2j+1}`, `H' = F_{2j-1}`, the even numbers
`4(2F+1)²(2F³+3F²−5FH+6F−2H+2)` and `4(2F+1)²(2F³+3F²+5FH'+6F+2H'+2)` are never a prime plus
`k(k²+5k+1)²` (k ≥ 0). -/
theorem even_family (j : ℕ) (hj : 2 ≤ j) (k : ℕ) (p : ℕ) (hp : p.Prime) :
    let F : ℤ := Nat.fib (2 * j)
    let H : ℤ := Nat.fib (2 * j + 1)
    let H' : ℤ := Nat.fib (2 * j - 1)
    (p : ℤ) + k * (k ^ 2 + 5 * k + 1) ^ 2 ≠
      4 * (2 * F + 1) ^ 2 * (2 * F ^ 3 + 3 * F ^ 2 - 5 * F * H + 6 * F - 2 * H + 2) ∧
    (p : ℤ) + k * (k ^ 2 + 5 * k + 1) ^ 2 ≠
      4 * (2 * F + 1) ^ 2 * (2 * F ^ 3 + 3 * F ^ 2 + 5 * F * H' + 6 * F + 2 * H' + 2) := by
  intro F H H'
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e1 : 2 * (i + 1) = (2 * i + 1) + 1 := by ring
  have e2 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  have hP : H ^ 2 - H * F - F ^ 2 - 1 = 0 := by
    have h := cassini' (2 * (i + 1))
    have hm : ((-1 : ℤ)) ^ (2 * (i + 1) + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hm] at h; simp only [F, H]; linarith
  have hN : H' ^ 2 + F * H' - F ^ 2 - 1 = 0 := by
    have h := cassini' (2 * i + 1)
    have hm : ((-1 : ℤ)) ^ (2 * i + 1 + 1) = 1 := by
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, pow_mul]; norm_num
    rw [hm] at h; simp only [F, H', e2]; rw [e1]; linarith
  have h3 : (3 : ℕ) ≤ Nat.fib (2 * (i + 1)) := by
    have : Nat.fib 4 ≤ Nat.fib (2 * (i + 1)) := Nat.fib_mono (by omega)
    simpa [Nat.fib] using this
  have hF : (3 : ℤ) ≤ F := by simp only [F]; exact_mod_cast h3
  have hH : (0 : ℤ) < H := by simp only [H]; exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hH' : (0 : ℤ) < H' := by simp only [H']; exact_mod_cast Nat.fib_pos.mpr (by omega)
  exact ⟨evenP F H hP hF hH k (by positivity) p hp, evenN F H' hN hF hH' k (by positivity) p hp⟩

#print axioms fibonacci_family
#print axioms squared_fibonacci_family
#print axioms even_family
