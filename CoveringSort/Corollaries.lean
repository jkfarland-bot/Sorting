/-
Copyright (c) 2026 J.S. Released under Apache 2.0 license as described in the file LICENSE.

# Corollaries of the sorting theorem: the independent side

* The primes are locally independent (Dirichlet plus the Chinese remainder theorem).
* Goldbach (`p + q`): a class blocks the primes exactly when it is odd and some prime factor of
  the modulus divides `a - 2`.  In particular no class containing an even number blocks.
* Lemoine (`p + 2q`) and Goldbach's other conjecture (`p + 2b²`): a blocking class consists of
  even numbers.  No class containing an odd number blocks.
* Powers `g^k` whose periods modulo the primes of `d` are pairwise coprime: only single-prime
  blocks.
-/
import CoveringSort.Sorting

namespace CoveringSort

open Nat

/-- A unit residue mod a prime `q` avoiding a given class (for `q = 2` we need `b` even). -/
theorem exists_coprime_not_modEq {q b : ℕ} (hq : q.Prime) (h2 : q = 2 → ¬ 1 ≡ b [MOD 2]) :
    ∃ c, c.Coprime q ∧ ¬ c ≡ b [MOD q] := by
  by_cases h1 : 1 ≡ b [MOD q]
  · have hq2 : q ≠ 2 := fun h => h2 h (h ▸ h1)
    refine ⟨2, (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2), fun h => ?_⟩
    have h21 : 1 ≡ 2 [MOD q] := h1.trans h.symm
    have : q ∣ 1 := by simpa using (Nat.modEq_iff_dvd' (by norm_num)).1 h21
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  · exact ⟨1, Nat.coprime_one_left q, h1⟩

/-- Primes in prescribed unit classes modulo finitely many primes (Dirichlet plus CRT). -/
theorem primes_in_classes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (c : ℕ → ℕ)
    (hc : ∀ q ∈ Q, (c q).Coprime q) :
    {p | p.Prime ∧ ∀ q ∈ Q, p ≡ c q [MOD q]}.Infinite := by
  have hne : ∀ q ∈ Q, id q ≠ 0 := fun q hq => (hQ q hq).ne_zero
  have hpw : Set.Pairwise (Q : Set ℕ) (Function.onFun Nat.Coprime id) := fun q hq r hr hqr =>
    (Nat.coprime_primes (hQ q hq) (hQ r hr)).2 hqr
  let x := Nat.chineseRemainderOfFinset c id Q hne hpw
  have hm : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have hx : (x : ℕ).Coprime (∏ q ∈ Q, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have := (x.2 q hq).gcd_eq
    simp only [id] at this
    exact this.trans (hc q hq)
  refine (Nat.infinite_setOfPred_prime_and_modEq hm hx).mono ?_
  rintro p ⟨hp, hpx⟩
  refine ⟨hp, fun q hq => ?_⟩
  exact (hpx.of_dvd (Finset.dvd_prod_of_mem id hq)).trans (x.2 q hq)

/-- The set of primes. -/
def Primes : Set ℕ := {p | p.Prime}

/-- Infinitely many primes avoid one class mod `q` (for `q = 2`, the class must be even). -/
theorem primes_avoid_infinite {q b : ℕ} (hq : q.Prime) (h2 : q = 2 → ¬ 1 ≡ b [MOD 2]) :
    {s | s ∈ Primes ∧ ¬ s ≡ b [MOD q]}.Infinite := by
  obtain ⟨c, hc, hcb⟩ := exists_coprime_not_modEq hq h2
  refine (Nat.infinite_setOfPred_prime_and_modEq hq.ne_zero hc).mono ?_
  rintro p ⟨hp, hpc⟩
  exact ⟨hp, fun h => hcb (hpc.symm.trans h)⟩

/-- **The primes are locally independent.** -/
theorem primes_locallyIndependent : LocallyIndependent Primes := by
  intro Q b hQ hinf
  have h2 : ∀ q ∈ Q, q = 2 → ¬ 1 ≡ b q [MOD 2] := by
    rintro q hq rfl h1
    obtain ⟨s, ⟨hs, hsb⟩, hs2⟩ := (hinf 2 hq).exists_gt 2
    have hodd : s % 2 = 1 := (hs.eq_two_or_odd).resolve_left (by omega)
    exact hsb (show s % 2 = b 2 % 2 by rw [hodd]; exact h1)
  have hc : ∀ q ∈ Q, ∃ c, c.Coprime q ∧ ¬ c ≡ b q [MOD q] := fun q hq =>
    exists_coprime_not_modEq (hQ q hq) (h2 q hq)
  choose! c hcop hcb using hc
  refine (primes_in_classes Q hQ c hcop).mono ?_
  rintro p ⟨hp, hpc⟩
  exact ⟨hp, fun q hq h => hcb q hq ((hpc q hq).symm.trans h)⟩

/-- **Goldbach, exact sorting.** For `d > 0`, the class `a mod d` blocks `p + q` if and only if
it is a class of odd numbers (`d` even, `a` odd) and some prime factor of `d` divides `a - 2`.
(For odd `n`, `n = p + q` forces `2 ∈ {p, q}`, so `n - 2` must be prime.) -/
theorem goldbach_blocks_iff {d a : ℕ} (hd : 0 < d) :
    Blocks Primes d a ↔ 2 ∣ d ∧ a % 2 = 1 ∧ ∃ q, q.Prime ∧ q ∣ d ∧ 2 ≡ a [MOD q] := by
  constructor
  · intro h
    obtain ⟨q, hq, hqd, hfin⟩ := sort_independent primes_locallyIndependent hd h
    have hq2 : q = 2 ∧ a % 2 = 1 := by
      by_contra hne
      refine (primes_avoid_infinite (b := a) hq fun hq2 h1 => hne ⟨hq2, ?_⟩) hfin
      have : 1 % 2 = a % 2 := h1
      omega
    obtain ⟨q', hq', hq'd, h2q'⟩ := h.obstructed hd 2 Nat.prime_two
    exact ⟨hq2.1 ▸ hqd, hq2.2, q', hq', hq'd, h2q'⟩
  · rintro ⟨h2d, ha, q', hq', hq'd, h2q'⟩
    rw [blocks_iff hd]
    refine ⟨fun s hs => ?_, fun p hp hpd => ?_⟩
    · rcases (show s.Prime from hs).eq_two_or_odd with rfl | hodd
      · exact ⟨q', hq', hq'd, h2q'⟩
      · exact ⟨2, Nat.prime_two, h2d, show s % 2 = a % 2 by omega⟩
    · rcases hp.eq_two_or_odd with rfl | hpodd
      · refine (Set.finite_singleton q').subset ?_
        rintro s ⟨hs, hmod⟩
        have h1 : 2 + s ≡ 2 + 0 [MOD q'] := (hmod.of_dvd hq'd).trans (by simpa using h2q'.symm)
        have : q' ∣ s := (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' 2 h1)
        exact ((Nat.prime_dvd_prime_iff_eq hq' hs).1 this).symm
      · refine (Set.finite_singleton 2).subset ?_
        rintro s ⟨hs, hmod⟩
        have h1 : (p + s) % 2 = a % 2 := hmod.of_dvd h2d
        have hseven : s % 2 = 0 := by omega
        rcases (show s.Prime from hs).eq_two_or_odd with h | h
        · exact h
        · omega

/-- **Goldbach, even numbers.** No residue class containing an even number blocks `p + q`. -/
theorem goldbach_not_blocks {d a : ℕ} (hd : 0 < d) (h : ¬ (2 ∣ d ∧ a % 2 = 1)) :
    ¬ Blocks Primes d a := fun hb =>
  h ⟨((goldbach_blocks_iff hd).1 hb).1, ((goldbach_blocks_iff hd).1 hb).2.1⟩

/-- Lemoine's second summands `2q`. -/
def Lemoine : Set ℕ := {s | ∃ q, q.Prime ∧ s = 2 * q}

/-- `4 ≢ 2` modulo an odd prime. -/
theorem not_four_modEq_two {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ 4 ≡ 2 [MOD r] := by
  intro h
  have : r ∣ 2 := by simpa using (Nat.modEq_iff_dvd' (by norm_num)).1 h.symm
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 this)

/-- **Lemoine.** A class blocking `p + 2q` consists of even numbers; no class containing an odd
number blocks. -/
theorem lemoine_blocks {d a : ℕ} (hd : 0 < d) (h : Blocks Lemoine d a) :
    2 ∣ d ∧ a % 2 = 0 := by
  by_contra H
  let c : ℕ → ℕ := fun r => if r = 2 then 1 else if 2 ≡ a [MOD r] then 2 else 1
  have hc : ∀ r ∈ d.primeFactors, (c r).Coprime r := by
    intro r hr
    have hr' := Nat.prime_of_mem_primeFactors hr
    by_cases hr2 : r = 2
    · simp [c, hr2]
    · simp only [c, hr2, ite_false]
      split_ifs
      · exact (Nat.coprime_primes Nat.prime_two hr').2 (Ne.symm hr2)
      · exact Nat.coprime_one_left r
  obtain ⟨p, hp, hpc⟩ := (primes_in_classes d.primeFactors
    (fun r hr => Nat.prime_of_mem_primeFactors hr) c hc).nonempty
  obtain ⟨r, hr, hrd, hmod⟩ := h.obstructed hd (2 * p) ⟨p, hp, rfl⟩
  have hrm : r ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrd, hd.ne'⟩
  by_cases hr2 : r = 2
  · subst hr2
    have : (2 * p) % 2 = a % 2 := hmod
    apply H ⟨hrd, by omega⟩
  · have h2p : 2 * p ≡ 2 * c r [MOD r] := Nat.ModEq.mul_left 2 (hpc r hrm)
    have hmod' := h2p.symm.trans hmod
    simp only [c, hr2, ite_false] at hmod'
    split_ifs at hmod' with h2a
    · exact not_four_modEq_two hr hr2 (hmod'.trans h2a.symm)
    · exact h2a (by simpa using hmod')

/-- The second summands `2b²` (`b ≥ 1`) of Goldbach's other conjecture. -/
def TwiceSquares : Set ℕ := {s | ∃ b, 0 < b ∧ s = 2 * b ^ 2}

/-- **Goldbach's other conjecture.** A class blocking `p + 2b²` consists of even numbers; no
class containing an odd number blocks.  (So 5777 and 5993 cannot be the start of a progression
of exceptions.) -/
theorem twiceSquares_blocks {d a : ℕ} (hd : 0 < d) (h : Blocks TwiceSquares d a) :
    2 ∣ d ∧ a % 2 = 0 := by
  by_contra H
  let e : ℕ → ℕ := fun r => if 0 ≡ a [MOD r] then 1 else 0
  have hne : ∀ r ∈ d.primeFactors, id r ≠ 0 := fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero
  have hpw : Set.Pairwise (d.primeFactors : Set ℕ) (Function.onFun Nat.Coprime id) := fun q hq r hr hqr =>
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hr)).2 hqr
  let x := Nat.chineseRemainderOfFinset e id d.primeFactors hne hpw
  set m := ∏ r ∈ d.primeFactors, r
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 hne)
  set b := (x : ℕ) + m
  have hb : 0 < b := by omega
  obtain ⟨r, hr, hrd, hmod⟩ := h.obstructed hd (2 * b ^ 2) ⟨b, hb, rfl⟩
  have hrm : r ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrd, hd.ne'⟩
  by_cases hr2 : r = 2
  · subst hr2
    have : (2 * b ^ 2) % 2 = a % 2 := hmod
    apply H ⟨hrd, by omega⟩
  · have hbe : b ≡ e r [MOD r] := by
      have h1 : b ≡ (x : ℕ) [MOD r] := by
        have : r ∣ m := Finset.dvd_prod_of_mem id hrm
        simpa [b] using Nat.ModEq.add_left (x : ℕ) ((Nat.modEq_zero_iff_dvd).2 this)
      exact h1.trans (x.2 r hrm)
    have hmod' := (Nat.ModEq.mul_left 2 (hbe.pow 2)).symm.trans hmod
    simp only [e] at hmod'
    split_ifs at hmod' with h0
    · have : 2 ≡ 0 [MOD r] := by simpa using hmod'.trans h0.symm
      have : r ∣ 2 := (Nat.modEq_zero_iff_dvd).1 this
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 this)
    · exact h0 (by simpa using hmod')

/-- **Powers with coprime periods.** Let `T q` be `1` if `q ∣ g` and the multiplicative order of
`g` mod `q` otherwise.  If these periods are pairwise coprime over the primes of `d`, then a class
blocking `p + g^k` is blocked by a single prime `q ∣ d` with `g^k ≡ a (mod q)` for all large `k`.
So a genuine covering for `p + g^k` needs two primes whose periods share a factor. -/
theorem powers_sort {g d a : ℕ} (hd : 0 < d)
    (hcop : Set.Pairwise (d.primeFactors : Set ℕ)
      (Function.onFun Nat.Coprime fun q => if q ∣ g then 1 else orderOf (g : ZMod q)))
    (h : Blocks (Set.range (g ^ ·)) d a) :
    ∃ q, q.Prime ∧ q ∣ d ∧ ∃ K, ∀ k ≥ K, g ^ k ≡ a [MOD q] := by
  refine sort_periodic (K := 1) (g ^ ·) (fun q => if q ∣ g then 1 else orderOf (g : ZMod q))
    hd ?_ ?_ hcop h
  · intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    split_ifs with hqg
    · exact one_pos
    · have := Fact.mk hq'
      have hg0 : (g : ZMod q) ≠ 0 := by
        rwa [Ne, ZMod.natCast_eq_zero_iff]
      exact orderOf_pos_iff.2 ((isOfFinOrder_iff_pow_eq_one).2
        ⟨q - 1, by have := hq'.two_le; omega, ZMod.pow_card_sub_one_eq_one hg0⟩)
  · intro q hq k hk
    have hq' := Nat.prime_of_mem_primeFactors hq
    split_ifs with hqg
    · have h1 : q ∣ g ^ (k + 1) := Dvd.dvd.pow hqg (by omega)
      have h2 : q ∣ g ^ k := Dvd.dvd.pow hqg (by omega)
      exact ((Nat.modEq_zero_iff_dvd).2 h1).trans ((Nat.modEq_zero_iff_dvd).2 h2).symm
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [pow_add, pow_orderOf_eq_one, mul_one]

end CoveringSort
