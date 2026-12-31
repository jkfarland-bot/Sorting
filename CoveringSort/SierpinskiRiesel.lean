/-
Copyright (c) 2026 J.S. Released under Apache 2.0 license as described in the file LICENSE.

# Sierpiński and Riesel numbers from covering certificates

The checker `free_of_cert` in `Powers.lean` certifies classes free of `p + 2^k`.  This file adds
the three sibling checkers and the dualities that link them.

* `sierpinski_of_cert`: `k * 2^n + 1` is composite for every `n ≥ 1`.
* `riesel_of_cert`: `k * 2^n - 1` is composite for every `n ≥ 1`.
* `not_prime_add_pow2_of_cert`: `m + 2^k` is composite for every `k`, so `m` is never `p - 2^k`.
* `riesel_cover_of_pow2_cover`: a covering for `a - 2^k` is a covering for `a * 2^r - 1`
  (de Polignac side to Riesel side).
* `add_pow2_cover_of_sierpinski_cover`: a covering for `k * 2^r + 1` is a covering for `k + 2^r`
  (Sierpiński side to "never `p - 2^k`").

Instances: Selfridge's Sierpiński number 78557 (primes 3, 5, 7, 13, 19, 37, 73, period 36) and
Riesel's 509203 (primes 3, 5, 7, 13, 17, 241, period 24, the same primes as Erdős's progression).
509203 is also never `p + 2^k`, and 78557 is never `p - 2^k`, from the same certificates.
-/
import CoveringSort.Powers

namespace CoveringSort

open Nat

/-- `k` is a Sierpiński number: `k * 2^n + 1` is not prime for any `n ≥ 1`. -/
def IsSierpinski (k : ℕ) : Prop := ∀ n, 1 ≤ n → ¬ (k * 2 ^ n + 1).Prime

/-- `k` is a Riesel number: `k * 2^n - 1` is not prime for any `n ≥ 1`. -/
def IsRiesel (k : ℕ) : Prop := ∀ n, 1 ≤ n → ¬ (k * 2 ^ n - 1).Prime

theorem mul_pow_modEq_mod {q P : ℕ} (k : ℕ) (hq : 2 ^ P ≡ 1 [MOD q]) (n : ℕ) :
    k * 2 ^ n ≡ k * 2 ^ (n % P) [MOD q] :=
  Nat.ModEq.mul_left k (pow_modEq_mod hq n)

theorem two_mul_le_mul_pow (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : k * 2 ≤ k * 2 ^ n := by
  apply Nat.mul_le_mul_left k
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

/-- **Sierpiński certificate.**  If every exponent class `r mod P` has a prime `q ∈ L` with
`q ∣ k * 2^r + 1`, `2^P ≡ 1` modulo each `q`, and each `q < 2k + 1`, then `k` is Sierpiński. -/
theorem sierpinski_of_cert (k P : ℕ) (L : List ℕ) (hP : 0 < P) (hL : ∀ q ∈ L, q.Prime)
    (hper : ∀ q ∈ L, 2 ^ P ≡ 1 [MOD q])
    (hcov : ∀ r < P, ∃ q ∈ L, k * 2 ^ r + 1 ≡ 0 [MOD q])
    (hsmall : ∀ q ∈ L, q < 2 * k + 1) : IsSierpinski k := by
  intro n hn hprime
  obtain ⟨q, hqL, hq⟩ := hcov (n % P) (Nat.mod_lt _ hP)
  have hdiv : q ∣ k * 2 ^ n + 1 :=
    (Nat.modEq_zero_iff_dvd).1
      ((Nat.ModEq.add_right 1 (mul_pow_modEq_mod k (hper q hqL) n)).trans hq)
  have h2 := two_mul_le_mul_pow k hn
  have hs := hsmall q hqL
  rcases hprime.eq_one_or_self_of_dvd q hdiv with h | h
  · exact (hL q hqL).one_lt.ne' h
  · generalize k * 2 ^ n = x at h h2
    omega

/-- **Riesel certificate.**  If every exponent class `r mod P` has a prime `q ∈ L` with
`k * 2^r ≡ 1 (mod q)`, `2^P ≡ 1` modulo each `q`, and each `q + 1 < 2k`, then `k` is Riesel. -/
theorem riesel_of_cert (k P : ℕ) (L : List ℕ) (hP : 0 < P) (hL : ∀ q ∈ L, q.Prime)
    (hper : ∀ q ∈ L, 2 ^ P ≡ 1 [MOD q])
    (hcov : ∀ r < P, ∃ q ∈ L, k * 2 ^ r ≡ 1 [MOD q])
    (hsmall : ∀ q ∈ L, q + 1 < 2 * k) : IsRiesel k := by
  intro n hn hprime
  obtain ⟨q, hqL, hq⟩ := hcov (n % P) (Nat.mod_lt _ hP)
  have hs := hsmall q hqL
  have hmod : 1 ≡ k * 2 ^ n [MOD q] := ((mul_pow_modEq_mod k (hper q hqL) n).trans hq).symm
  have h2 := two_mul_le_mul_pow k hn
  have hk1 : 1 ≤ k * 2 ^ n := by
    generalize k * 2 ^ n = x at h2 ⊢
    omega
  have hdiv : q ∣ k * 2 ^ n - 1 := (Nat.modEq_iff_dvd' hk1).1 hmod
  rcases hprime.eq_one_or_self_of_dvd q hdiv with h | h
  · exact (hL q hqL).one_lt.ne' h
  · generalize k * 2 ^ n = x at h h2
    omega

/-- **Never `p - 2^k`.**  If every exponent class `r mod P` has a prime `q ∈ L` with
`q ∣ m + 2^r`, `2^P ≡ 1` modulo each `q`, and each `q ≤ m`, then `m + 2^k` is never prime. -/
theorem not_prime_add_pow2_of_cert (m P : ℕ) (L : List ℕ) (hP : 0 < P) (hL : ∀ q ∈ L, q.Prime)
    (hper : ∀ q ∈ L, 2 ^ P ≡ 1 [MOD q])
    (hcov : ∀ r < P, ∃ q ∈ L, m + 2 ^ r ≡ 0 [MOD q])
    (hsmall : ∀ q ∈ L, q ≤ m) : ∀ k, ¬ (m + 2 ^ k).Prime := by
  intro k hprime
  obtain ⟨q, hqL, hq⟩ := hcov (k % P) (Nat.mod_lt _ hP)
  have hdiv : q ∣ m + 2 ^ k :=
    (Nat.modEq_zero_iff_dvd).1 ((Nat.ModEq.add_left m (pow_modEq_mod (hper q hqL) k)).trans hq)
  have hpos : 0 < 2 ^ k := by positivity
  have hs := hsmall q hqL
  rcases hprime.eq_one_or_self_of_dvd q hdiv with h | h
  · exact (hL q hqL).one_lt.ne' h
  · generalize 2 ^ k = x at h hpos
    omega

/-- **De Polignac to Riesel.**  A covering of the exponents for `a - 2^k` (each class `r` has a
prime `q` with `2^r ≡ a mod q`) is a covering for `a * 2^r - 1`. -/
theorem riesel_cover_of_pow2_cover {a P : ℕ} {L : List ℕ} (hP : 0 < P)
    (hper : ∀ q ∈ L, 2 ^ P ≡ 1 [MOD q])
    (hcov : ∀ r < P, ∃ q ∈ L, 2 ^ r ≡ a [MOD q]) :
    ∀ r < P, ∃ q ∈ L, a * 2 ^ r ≡ 1 [MOD q] := by
  intro r hr
  have key : ∀ r', r' < P → (r' + r = P ∨ r' + r = 0) → ∃ q ∈ L, a * 2 ^ r ≡ 1 [MOD q] := by
    intro r' hr' hsum
    obtain ⟨q, hqL, hq⟩ := hcov r' hr'
    refine ⟨q, hqL, (Nat.ModEq.mul_right _ hq.symm).trans ?_⟩
    rw [← pow_add]
    rcases hsum with h | h
    · rw [h]; exact hper q hqL
    · rw [h, pow_zero]
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · exact key 0 hP (Or.inr (by omega))
  · exact key (P - r) (by omega) (Or.inl (by omega))

/-- **Sierpiński to "never `p - 2^k`".**  A covering for `k * 2^r + 1` is a covering for
`k + 2^r`. -/
theorem add_pow2_cover_of_sierpinski_cover {k P : ℕ} {L : List ℕ} (hP : 0 < P)
    (hper : ∀ q ∈ L, 2 ^ P ≡ 1 [MOD q])
    (hcov : ∀ r < P, ∃ q ∈ L, k * 2 ^ r + 1 ≡ 0 [MOD q]) :
    ∀ r < P, ∃ q ∈ L, k + 2 ^ r ≡ 0 [MOD q] := by
  intro r hr
  have key : ∀ r', r' < P → (r' + r = P ∨ r' + r = 0) → ∃ q ∈ L, k + 2 ^ r ≡ 0 [MOD q] := by
    intro r' hr' hsum
    obtain ⟨q, hqL, hq⟩ := hcov r' hr'
    refine ⟨q, hqL, ?_⟩
    -- multiply `k * 2^r' + 1 ≡ 0` by `2^r`, and use `2^(r' + r) ≡ 1`
    have h1 : (k * 2 ^ r' + 1) * 2 ^ r ≡ 0 * 2 ^ r [MOD q] := Nat.ModEq.mul_right _ hq
    have h2 : 2 ^ (r' + r) ≡ 1 [MOD q] := by
      rcases hsum with h | h
      · rw [h]; exact hper q hqL
      · rw [h, pow_zero]
    have e : (k * 2 ^ r' + 1) * 2 ^ r = k * 2 ^ (r' + r) + 2 ^ r := by ring
    rw [e, zero_mul] at h1
    have h3 : k * 2 ^ (r' + r) + 2 ^ r ≡ k * 1 + 2 ^ r [MOD q] :=
      Nat.ModEq.add_right _ (Nat.ModEq.mul_left k h2)
    simpa using h3.symm.trans h1
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · exact key 0 hP (Or.inr (by omega))
  · exact key (P - r) (by omega) (Or.inl (by omega))

/-! ### Selfridge's Sierpiński number 78557 -/

def selfridgeL : List ℕ := [3, 5, 7, 13, 19, 37, 73]

theorem selfridgeL_prime : ∀ q ∈ selfridgeL, q.Prime := by
  simp only [selfridgeL, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

theorem selfridge_per : ∀ q ∈ selfridgeL, 2 ^ 36 ≡ 1 [MOD q] := by decide

theorem selfridge_cov : ∀ r < 36, ∃ q ∈ selfridgeL, 78557 * 2 ^ r + 1 ≡ 0 [MOD q] := by decide

/-- **78557 is a Sierpiński number** (Selfridge 1962). -/
theorem sierpinski_78557 : IsSierpinski 78557 :=
  sierpinski_of_cert 78557 36 selfridgeL (by norm_num) selfridgeL_prime selfridge_per
    selfridge_cov (by decide)

/-- **78557 is never a prime minus a power of 2**, from the same certificate by duality. -/
theorem not_prime_78557_add_pow2 : ∀ k, ¬ (78557 + 2 ^ k).Prime :=
  not_prime_add_pow2_of_cert 78557 36 selfridgeL (by norm_num) selfridgeL_prime selfridge_per
    (add_pow2_cover_of_sierpinski_cover (by norm_num) selfridge_per selfridge_cov) (by decide)

/-! ### Riesel's 509203, the same primes as Erdős's progression -/

/-- The de Polignac covering for 509203: every `509203 - 2^r` has a factor in Erdős's primes. -/
theorem riesel509203_pow2_cov : ∀ r < 24, ∃ q ∈ chenL, 2 ^ r ≡ 509203 [MOD q] := by decide

theorem chenL_per : ∀ q ∈ chenL, 2 ^ 24 ≡ 1 [MOD q] := by decide

/-- **509203 is a Riesel number** (Riesel 1956), with the certificate obtained by duality from
the de Polignac covering. -/
theorem riesel_509203 : IsRiesel 509203 :=
  riesel_of_cert 509203 24 chenL (by norm_num) chenL_prime chenL_per
    (riesel_cover_of_pow2_cover (by norm_num) chenL_per riesel509203_pow2_cov) (by decide)

/-- **509203 is never a prime plus a power of 2**: the whole class `509203 mod 11184810`
avoids `p + 2^k`. -/
theorem not_rep_509203 : ∀ n, n ≡ 509203 [MOD 11184810] → ¬ Rep Pow2 n :=
  free_of_cert _ _ 24 chenL (by norm_num) chenL_prime chenL_dvd chenL_per
    riesel509203_pow2_cov (by decide) (by decide)

end CoveringSort
