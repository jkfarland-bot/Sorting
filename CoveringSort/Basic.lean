/-
Copyright (c) 2026 J.S. Released under Apache 2.0 license as described in the file LICENSE.

# The Dirichlet criterion for "prime + S" problems

For a set `S` of natural numbers and a residue class `a mod d`, we ask whether the class
eventually avoids the numbers `p + s` (`p` prime, `s ∈ S`).  The criterion says this happens
exactly when every `s ∈ S` shares a prime factor of `d` with `a - s`, and each prime `p ∣ d`
produces only finitely many `p + s` in the class.
-/
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder

namespace CoveringSort

open Nat

/-- `n` is a prime plus an element of `S`. -/
def Rep (S : Set ℕ) (n : ℕ) : Prop := ∃ p s, p.Prime ∧ s ∈ S ∧ n = p + s

/-- The members of the class `a mod d` that are a prime plus an element of `S`. -/
def Hits (S : Set ℕ) (d a : ℕ) : Set ℕ := {n | n ≡ a [MOD d] ∧ Rep S n}

/-- The class `a mod d` blocks `S`: only finitely many of its members are `p + s`. -/
def Blocks (S : Set ℕ) (d a : ℕ) : Prop := (Hits S d a).Finite

/-- Local obstruction: each `s ∈ S` lies in the class of `a` modulo some prime factor of `d`. -/
def Obstructed (S : Set ℕ) (d a : ℕ) : Prop :=
  ∀ s ∈ S, ∃ q, q.Prime ∧ q ∣ d ∧ s ≡ a [MOD q]

/-- The obstruction is carried by one prime: a single prime `q ∣ d` has `s ≡ a (mod q)` for all
but finitely many `s ∈ S`. -/
def SinglePrime (S : Set ℕ) (d a : ℕ) : Prop :=
  ∃ q, q.Prime ∧ q ∣ d ∧ {s | s ∈ S ∧ ¬ s ≡ a [MOD q]}.Finite

/-- Dirichlet step: if `s` is in no class `a mod q` for primes `q ∣ d`, infinitely many primes
`p` have `p + s ≡ a (mod d)`. -/
theorem infinite_primes_add_modEq {d a s : ℕ} (hd : 0 < d)
    (hs : ∀ q, q.Prime → q ∣ d → ¬ s ≡ a [MOD q]) :
    {p | p.Prime ∧ p + s ≡ a [MOD d]}.Infinite := by
  set c := a + (d - 1) * s with hc
  have hcs : c + s ≡ a [MOD d] := by
    have : c + s = a + d * s := by
      rw [hc]; obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [this]; exact Nat.modEq_iff_dvd' (by omega) |>.2 (by simp)  |>.symm
  have hcop : c.Coprime d := by
    apply Nat.coprime_of_dvd
    intro k hk hkc hkd
    apply hs k hk hkd
    have h1 : c + s ≡ a [MOD k] := hcs.of_dvd hkd
    have h2 : c + s ≡ 0 + s [MOD k] := Nat.ModEq.add_right s ((Nat.modEq_zero_iff_dvd).2 hkc)
    simpa using h2.symm.trans h1
  refine (Nat.infinite_setOfPred_prime_and_modEq hd.ne' hcop).mono ?_
  rintro p ⟨hp, hpc⟩
  exact ⟨hp, (Nat.ModEq.add_right s hpc).trans hcs⟩

/-- **Criterion, necessity.** A blocking class is locally obstructed. -/
theorem Blocks.obstructed {S : Set ℕ} {d a : ℕ} (hd : 0 < d) (h : Blocks S d a) :
    Obstructed S d a := by
  intro s hs
  by_contra hne
  push Not at hne
  have hinf := infinite_primes_add_modEq (a := a) (s := s) hd hne
  apply (hinf.image (f := fun p => p + s) (fun _ _ _ _ h => by simpa using h))
  refine h.subset ?_
  rintro _ ⟨p, ⟨hp, hmod⟩, rfl⟩
  exact ⟨hmod, p, s, hp, hs, rfl⟩

/-- **Criterion, structure.** In an obstructed class, every representation `n = p + s` uses a
prime `p` dividing `d`. -/
theorem Obstructed.prime_dvd {S : Set ℕ} {d a : ℕ} (h : Obstructed S d a) {n p s : ℕ}
    (hn : n ≡ a [MOD d]) (hp : p.Prime) (hs : s ∈ S) (hnps : n = p + s) : p ∣ d := by
  obtain ⟨q, hq, hqd, hsq⟩ := h s hs
  have h1 : p + s ≡ 0 + s [MOD q] := by
    rw [← hnps]; exact (hn.of_dvd hqd).trans (by simpa using hsq.symm)
  have h2 : q ∣ p := (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' s h1)
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).1 h2] at hqd

/-- **The Dirichlet criterion (exact form).** For `d > 0`, the class `a mod d` blocks `S` if and
only if it is locally obstructed and each prime `p ∣ d` contributes only finitely many `p + s`
to the class. -/
theorem blocks_iff {S : Set ℕ} {d a : ℕ} (hd : 0 < d) :
    Blocks S d a ↔ Obstructed S d a ∧
      ∀ p, p.Prime → p ∣ d → {s | s ∈ S ∧ p + s ≡ a [MOD d]}.Finite := by
  constructor
  · intro h
    refine ⟨h.obstructed hd, fun p hp _ => ?_⟩
    have := h.subset (t := (fun s => p + s) '' {s | s ∈ S ∧ p + s ≡ a [MOD d]}) ?_
    · exact Set.Finite.of_finite_image this (fun _ _ _ _ h => by simpa using h)
    · rintro _ ⟨s, ⟨hs, hmod⟩, rfl⟩
      exact ⟨hmod, p, s, hp, hs, rfl⟩
  · rintro ⟨hob, hfin⟩
    refine (Set.Finite.biUnion (d.primeFactors.finite_toSet)
      (t := fun p => (fun s => p + s) '' {s | s ∈ S ∧ p + s ≡ a [MOD d]})
      (fun p hp => ((hfin p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)).image _))).subset ?_
    rintro n ⟨hn, p, s, hp, hs, rfl⟩
    have hpd := hob.prime_dvd hn hp hs rfl
    exact Set.mem_biUnion (Nat.mem_primeFactors.2 ⟨hp, hpd, hd.ne'⟩) ⟨s, ⟨hs, hn⟩, rfl⟩

/-- If the class contains no `p + s` at all, it blocks `S`. -/
theorem blocks_of_forall {S : Set ℕ} {d a : ℕ} (h : ∀ n, n ≡ a [MOD d] → ¬ Rep S n) :
    Blocks S d a := by
  refine Set.finite_empty.subset ?_
  rintro n ⟨hn, hr⟩
  exact (h n hn hr).elim

end CoveringSort
