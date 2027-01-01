/-
Copyright (c) 2026 J.S. Released under Apache 2.0 license as described in the file LICENSE.

# The coupled side: `p + 2^k`

* `free_of_cert`: a covering certificate (primes `q`, a common period `P` of `2^k mod q`, and a
  table showing every `k mod P` is caught) proves that a whole residue class contains no `p + 2^k`.
* Chen's classes `992077` and `3292241 mod 11184810` contain no `p + 2^k`, and no single prime
  blocks them, so the powers of 2 are not locally independent.
* `blocks_pow2_covering`: every class blocking `p + 2^k` comes from a covering of the exponents,
  one class mod `ord_q(2)` for each prime `q` of the modulus (Chen, Dai and Li's question with
  repeated moduli allowed).
* `no_cdl`: the class `233331351899 mod 259606912110` contains no `p + 2^k`, but it lies in no
  CDL arithmetic progression (covering with *distinct* moduli and distinct primes).
-/
import CoveringSort.Sorting
import Mathlib.Tactic.NormNum.Prime

namespace CoveringSort

open Nat

/-- The powers of two `2^k`, `k ≥ 0`. -/
def Pow2 : Set ℕ := Set.range (2 ^ ·)

theorem pow_modEq_mod {q P : ℕ} (hq : 2 ^ P ≡ 1 [MOD q]) (k : ℕ) :
    2 ^ k ≡ 2 ^ (k % P) [MOD q] := by
  conv_lhs => rw [← Nat.mod_add_div k P, pow_add, pow_mul]
  simpa using Nat.ModEq.mul_left (2 ^ (k % P)) (hq.pow (k / P))

theorem pow_congr {p d x y : ℕ} (hd : 2 ^ d ≡ 1 [MOD p]) (hxy : x ≡ y [MOD d]) :
    2 ^ x ≡ 2 ^ y [MOD p] := by
  have := (pow_modEq_mod hd x).trans ((show x % d = y % d from hxy) ▸ (pow_modEq_mod hd y).symm)
  exact this

theorem pow_period_M {M P : ℕ} (hM : 2 ^ (P + 1) ≡ 2 [MOD M]) (x t : ℕ) :
    2 ^ (x + 1 + P * t) ≡ 2 ^ (x + 1) [MOD M] := by
  induction t with
  | zero => simp only [mul_zero, add_zero]; exact Nat.ModEq.refl _
  | succ t ih =>
    have e : x + 1 + P * (t + 1) = (x + P * t) + (P + 1) := by ring
    rw [e, pow_add]
    refine (Nat.ModEq.mul_left _ hM).trans ?_
    rw [← pow_succ]
    have e2 : x + P * t + 1 = x + 1 + P * t := by ring
    rw [e2]; exact ih

theorem pow_reduce_M {M P k : ℕ} (_hP : 0 < P) (hM : 2 ^ (P + 1) ≡ 2 [MOD M]) (hk : 1 ≤ k) :
    2 ^ k ≡ 2 ^ ((k - 1) % P + 1) [MOD M] := by
  have e : k = (k - 1) % P + 1 + P * ((k - 1) / P) := by
    have := Nat.mod_add_div (k - 1) P; omega
  conv_lhs => rw [e]
  exact pow_period_M hM _ _

/-- **Covering certificate.**  If every exponent class `r mod P` is caught by a prime `q ∈ L`
(`2^r ≡ a mod q`), `2^P ≡ 1` modulo each `q`, `2^(P+1) ≡ 2 (mod M)`, and no `q + 2^j` lands in the
class, then no member of the class `a mod M` is a prime plus a power of 2. -/
theorem free_of_cert (a M P : ℕ) (L : List ℕ) (hP : 0 < P) (hL : ∀ q ∈ L, q.Prime)
    (hLM : ∀ q ∈ L, q ∣ M) (hper : ∀ q ∈ L, 2 ^ P ≡ 1 [MOD q])
    (hcov : ∀ r < P, ∃ q ∈ L, 2 ^ r ≡ a [MOD q]) (hMper : 2 ^ (P + 1) ≡ 2 [MOD M])
    (hsmall : ∀ q ∈ L, ∀ j ≤ P, ¬ q + 2 ^ j ≡ a [MOD M]) :
    ∀ n, n ≡ a [MOD M] → ¬ Rep Pow2 n := by
  rintro n hn ⟨p, s, hp, ⟨k, rfl⟩, rfl⟩
  obtain ⟨q, hqL, hqk⟩ := hcov (k % P) (Nat.mod_lt _ hP)
  have h2k : 2 ^ k ≡ a [MOD q] := (pow_modEq_mod (hper q hqL) k).trans hqk
  have h1 : p + 2 ^ k ≡ 0 + 2 ^ k [MOD q] := by
    have := (hn.of_dvd (hLM q hqL)).trans h2k.symm
    simpa using this
  have hqp : q ∣ p := (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' _ h1)
  have hpq : p = q := ((Nat.prime_dvd_prime_iff_eq (hL q hqL) hp).1 hqp).symm
  subst hpq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hsmall p hqL 0 (Nat.zero_le _) (by simpa using hn)
  · have hj := pow_reduce_M hP hMper hk
    refine hsmall p hqL ((k - 1) % P + 1) (by have := Nat.mod_lt (k - 1) hP; omega) ?_
    exact (Nat.ModEq.add_left p hj.symm).trans (by simpa using hn)

/-- **Every class blocking `p + 2^k` comes from a covering of the exponents** by one class per
prime of the modulus.  (Each prime `q ∣ d` catches the exponents `k` with `2^k ≡ a mod q`, a
single class modulo `ord_q(2)` or nothing.) -/
theorem blocks_pow2_covering {d a : ℕ} (hd : 0 < d) (h : Blocks Pow2 d a) :
    ∀ k, ∃ q, q.Prime ∧ q ∣ d ∧ 2 ^ k ≡ a [MOD q] := fun k =>
  h.obstructed hd _ ⟨k, rfl⟩

/-- **Odd classes.** For a class of odd numbers blocking `p + 2^k`, every exponent `k ≥ 1` is
caught by an *odd* prime of the modulus (the prime 2 catches nothing there), so each catching
prime contributes one class of `k` modulo its order of 2.  For even classes this fails: with
exponents `k ≥ 1` the class `0 mod 4` is blocked by the prime 2 alone. -/
theorem blocks_pow2_covering_odd {d a : ℕ} (hd : 0 < d) (h : Blocks Pow2 d a) (ha : a % 2 = 1) :
    ∀ k, 1 ≤ k → ∃ q, q.Prime ∧ q ∣ d ∧ q ≠ 2 ∧ 2 ^ k ≡ a [MOD q] := by
  intro k hk
  obtain ⟨q, hq, hqd, hqk⟩ := blocks_pow2_covering hd h k
  refine ⟨q, hq, hqd, ?_, hqk⟩
  rintro rfl
  have h2 : 2 ^ k % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]
  have : 2 ^ k % 2 = a % 2 := hqk
  omega

/-- A prime dividing a product of primes is one of them. -/
theorem mem_of_dvd_prod {l : List ℕ} (hl : ∀ x ∈ l, x.Prime) {q : ℕ} (hq : q.Prime)
    (h : q ∣ l.prod) : q ∈ l := by
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx]

/-! ### Chen's classes modulo 11184810 -/

def chenL : List ℕ := [3, 5, 7, 13, 17, 241]

theorem chenL_prime : ∀ q ∈ chenL, q.Prime := by
  simp only [chenL, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

theorem chenL_dvd : ∀ q ∈ chenL, q ∣ 11184810 := by decide

theorem chen_free (a : ℕ) (ha : a = 992077 ∨ a = 3292241) :
    ∀ n, n ≡ a [MOD 11184810] → ¬ Rep Pow2 n := by
  rcases ha with rfl | rfl
  · exact free_of_cert _ _ 24 chenL (by norm_num) chenL_prime chenL_dvd (by decide) (by decide)
      (by decide) (by decide)
  · exact free_of_cert _ _ 24 chenL (by norm_num) chenL_prime chenL_dvd (by decide) (by decide)
      (by decide) (by decide)

/-- **`p + 2^k` is blockable** (Erdős 1950; these classes are Chen's). -/
theorem chen_blocks : Blocks Pow2 11184810 992077 ∧ Blocks Pow2 11184810 3292241 :=
  ⟨blocks_of_forall (chen_free _ (Or.inl rfl)), blocks_of_forall (chen_free _ (Or.inr rfl))⟩

/-- Infinitely many powers of 2 avoid the class of `a` mod `q`, from one exponent `x + 1 ≤ P`. -/
theorem pow2_avoid_infinite {M P q a x : ℕ} (hP : 0 < P) (hM : 2 ^ (P + 1) ≡ 2 [MOD M])
    (hqM : q ∣ M) (hx : ¬ 2 ^ (x + 1) ≡ a [MOD q]) :
    {s | s ∈ Pow2 ∧ ¬ s ≡ a [MOD q]}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun t => 2 ^ (x + 1 + P * t)) ?_ ?_
  · intro t t' h
    have := Nat.pow_right_injective (le_refl 2) h
    exact Nat.eq_of_mul_eq_mul_left hP (by omega)
  · intro t
    refine ⟨⟨_, rfl⟩, fun h => hx ?_⟩
    exact ((pow_period_M hM x t).of_dvd hqM).symm.trans h

/-- **The powers of 2 are not locally independent**: Chen's class needs several primes. -/
theorem pow2_not_locallyIndependent : ¬ LocallyIndependent Pow2 := by
  intro hLI
  obtain ⟨q, hq, hqd, hfin⟩ := sort_independent hLI (by norm_num) chen_blocks.1
  have hmem : q ∈ [2, 3, 5, 7, 13, 17, 241] := by
    refine mem_of_dvd_prod (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) hq ?_
    have hprod : [2, 3, 5, 7, 13, 17, 241].prod = 11184810 := by norm_num
    rwa [hprod]
  have hM : 2 ^ (24 + 1) ≡ 2 [MOD 11184810] := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pow2_avoid_infinite (x := 0) (by norm_num) hM hqd (by decide) hfin
  · exact pow2_avoid_infinite (x := 0) (by norm_num) hM hqd (by decide) hfin
  · exact pow2_avoid_infinite (x := 1) (by norm_num) hM hqd (by decide) hfin
  · exact pow2_avoid_infinite (x := 1) (by norm_num) hM hqd (by decide) hfin
  · exact pow2_avoid_infinite (x := 0) (by norm_num) hM hqd (by decide) hfin
  · exact pow2_avoid_infinite (x := 0) (by norm_num) hM hqd (by decide) hfin
  · exact pow2_avoid_infinite (x := 0) (by norm_num) hM hqd (by decide) hfin

/-! ### A class free of `p + 2^k` with no distinct-moduli (CDL) covering -/

/-- The class `a mod M` lies inside a CDL arithmetic progression (Chen, Dai and Li): distinct
primes `p i`, distinct moduli `d i` with `2^(d i) ≡ 1 (mod p i)`, exponent classes `r i mod d i`
covering every `k`, and every member of the class is `≡ 2^(r i) (mod p i)`. -/
def CDLCovers (a M : ℕ) {n : ℕ} (p d r : Fin n → ℕ) : Prop :=
  Function.Injective p ∧ Function.Injective d ∧
  (∀ i, (p i).Prime ∧ 0 < d i ∧ 2 ^ d i ≡ 1 [MOD p i]) ∧
  (∀ k, ∃ i, k ≡ r i [MOD d i]) ∧
  (∀ i t, a + M * t ≡ 2 ^ r i [MOD p i])

def cdlL : List ℕ := [3, 5, 7, 13, 17, 19, 37, 73, 109]

theorem cdlL_prime : ∀ q ∈ cdlL, q.Prime := by
  simp only [cdlL, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- The class `233331351899 mod 259606912110` contains no prime plus a power of 2. -/
theorem cdl_example_free :
    ∀ n, n ≡ 233331351899 [MOD 259606912110] → ¬ Rep Pow2 n :=
  free_of_cert _ _ 72 cdlL (by norm_num) cdlL_prime (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem cdl_example_blocks : Blocks Pow2 259606912110 233331351899 :=
  blocks_of_forall cdl_example_free

/-- **No CDL covering for the example class.**  Its exponent covering needs the two primes 37
and 109, which both have order 36, so the moduli cannot be distinct. -/
theorem no_cdl {n : ℕ} (p d r : Fin n → ℕ) :
    ¬ CDLCovers 233331351899 259606912110 p d r := by
  rintro ⟨hpinj, hdinj, hpd, hcov, hcont⟩
  have hmem : ∀ i, p i ∈ 2 :: cdlL := by
    intro i
    have h0 := hcont i 0
    have h1 := hcont i 1
    simp only [mul_zero, add_zero, mul_one] at h0 h1
    have : 259606912110 + 233331351899 ≡ 0 + 233331351899 [MOD p i] := by
      simpa [add_comm] using h1.trans h0.symm
    have hdvd : p i ∣ 259606912110 :=
      (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' _ this)
    refine mem_of_dvd_prod (by
      simp only [cdlL, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
      (hpd i).1 ?_
    have hprod : (2 :: cdlL).prod = 259606912110 := by norm_num [cdlL]
    rwa [hprod]
  have hne2 : ∀ i, p i ≠ 2 := by
    intro i h
    have := (hpd i).2.2
    rw [h] at this
    have hd := (hpd i).2.1
    obtain ⟨e, he⟩ : ∃ e, d i = e + 1 := ⟨d i - 1, by omega⟩
    rw [he, pow_succ] at this
    exact absurd this (by unfold Nat.ModEq; omega)
  have key : ∀ i k, k ≡ r i [MOD d i] → 233331351899 ≡ 2 ^ k [MOD p i] := fun i k hk =>
    (show 233331351899 ≡ 2 ^ r i [MOD p i] by simpa using hcont i 0).trans
      (pow_congr (hpd i).2.2 hk.symm)
  -- which primes can catch the exponents 0, 36, 12, 48
  have which : ∀ k ∈ [0, 36, 12, 48], ∀ q ∈ 2 :: cdlL, q ≠ 2 → 233331351899 ≡ 2 ^ k [MOD q] →
      q = if k % 36 = 0 then 37 else 109 := by decide
  have ord37 : ∀ e ≤ 36, 0 < e → 2 ^ e ≡ 1 [MOD 37] → e = 36 := by decide
  have ord109 : ∀ e ≤ 36, 0 < e → 2 ^ e ≡ 1 [MOD 109] → e = 36 := by decide
  -- the index catching two exponents `k₁, k₂` with the same prime has modulus dividing `k₂ - k₁`
  have catch36 : ∀ k₁ k₂ (Pr : ℕ), k₁ ∈ [0, 36, 12, 48] → k₂ ∈ [0, 36, 12, 48] → k₁ < k₂ →
      k₂ - k₁ = 36 → (if k₁ % 36 = 0 then 37 else 109) = Pr →
      (if k₂ % 36 = 0 then 37 else 109) = Pr →
      (∀ e ≤ 36, 0 < e → 2 ^ e ≡ 1 [MOD Pr] → e = 36) → ∃ i, p i = Pr ∧ d i = 36 := by
    intro k₁ k₂ Pr hk₁ hk₂ hlt hdiff hP1 hP2 hord
    obtain ⟨i, hi⟩ := hcov k₁
    obtain ⟨j, hj⟩ := hcov k₂
    have hpi := which k₁ hk₁ (p i) (hmem i) (hne2 i) (key i k₁ hi)
    have hpj := which k₂ hk₂ (p j) (hmem j) (hne2 j) (key j k₂ hj)
    have hij : i = j := hpinj (by rw [hpi, hpj, hP1, hP2])
    subst hij
    have hdk : d i ∣ k₂ - k₁ := (Nat.modEq_iff_dvd' hlt.le).1 (hi.trans hj.symm)
    rw [hdiff] at hdk
    refine ⟨i, by rw [hpi, hP1], hord _ (Nat.le_of_dvd (by norm_num) hdk) (hpd i).2.1 ?_⟩
    have := (hpd i).2.2; rwa [hpi, hP1] at this
  obtain ⟨i, hpi, hdi⟩ := catch36 0 36 37 (by simp) (by simp) (by norm_num) rfl rfl rfl ord37
  obtain ⟨j, hpj, hdj⟩ := catch36 12 48 109 (by simp) (by simp) (by norm_num) rfl rfl rfl ord109
  have : i = j := hdinj (hdi.trans hdj.symm)
  subst this
  rw [hpi] at hpj
  norm_num at hpj

end CoveringSort
