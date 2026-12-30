/-
Copyright (c) 2026 J.S. Released under Apache 2.0 license as described in the file LICENSE.

# The sorting theorem

Two halves.

* `sort_independent`: if `S` is *locally independent* (residues modulo different primes can be
  avoided jointly, as for the primes or for values of a polynomial), every blocking class is
  blocked by a single prime.
* `sort_periodic`: if `S = {f k}` and `f k mod q` is eventually periodic in `k` with period `T q`,
  and the periods for the primes of `d` are pairwise coprime, every blocking class is again
  blocked by a single prime.

So a genuine covering (one needing two or more primes) can only exist for a set `S` that is not
locally independent, and for a periodic set only when two periods share a factor.
-/
import CoveringSort.Basic

namespace CoveringSort

open Nat

/-- `S` is locally independent: if, for each prime `q` of a finite set `Q`, infinitely many
elements of `S` avoid the class `b q mod q`, then infinitely many elements avoid all of these
classes at once. -/
def LocallyIndependent (S : Set ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (b : ℕ → ℕ), (∀ q ∈ Q, q.Prime) →
    (∀ q ∈ Q, {s | s ∈ S ∧ ¬ s ≡ b q [MOD q]}.Infinite) →
    {s | s ∈ S ∧ ∀ q ∈ Q, ¬ s ≡ b q [MOD q]}.Infinite

/-- **Sorting theorem, independent half.** -/
theorem sort_independent {S : Set ℕ} {d a : ℕ} (hS : LocallyIndependent S) (hd : 0 < d)
    (h : Blocks S d a) : SinglePrime S d a := by
  by_contra hne
  have hinf : ∀ q ∈ d.primeFactors, {s | s ∈ S ∧ ¬ s ≡ a [MOD q]}.Infinite := by
    intro q hq hfin
    exact hne ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, hfin⟩
  obtain ⟨s, hsS, hs⟩ := (hS d.primeFactors (fun _ => a)
    (fun q hq => Nat.prime_of_mem_primeFactors hq) hinf).nonempty
  obtain ⟨q, hq, hqd, hsq⟩ := h.obstructed hd s hsS
  exact hs q (Nat.mem_primeFactors.2 ⟨hq, hqd, hd.ne'⟩) hsq

/-- Iterating an eventual period. -/
theorem modEq_of_period {f : ℕ → ℕ} {q T K : ℕ}
    (hper : ∀ k ≥ K, f (k + T) ≡ f k [MOD q]) {k k' : ℕ} (hk : K ≤ k) (hk' : K ≤ k')
    (hkk : k ≡ k' [MOD T]) : f k ≡ f k' [MOD q] := by
  have key : ∀ x ≥ K, ∀ m, f (x + T * m) ≡ f x [MOD q] := by
    intro x hx m
    induction m with
    | zero => simp only [mul_zero, add_zero]; exact Nat.ModEq.refl _
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hper _ (by omega)).trans ih
  rcases le_total k' k with hle | hle
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).1 hkk.symm
    have : k = k' + T * m := by omega
    rw [this]; exact key k' hk' m
  · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).1 hkk
    have : k' = k + T * m := by omega
    rw [this]; exact (key k hk m).symm

/-- **Sorting theorem, periodic half.** Let `f k mod q` be periodic for `k ≥ K` with period
`T q`, for each prime `q ∣ d`.  If these periods are pairwise coprime, a class `a mod d` that
blocks `{f k}` is blocked by a single prime: some prime `q ∣ d` has `f k ≡ a (mod q)` for all
large `k`. -/
theorem sort_periodic {d a K : ℕ} (f : ℕ → ℕ) (T : ℕ → ℕ) (hd : 0 < d)
    (hT : ∀ q ∈ d.primeFactors, 0 < T q)
    (hper : ∀ q ∈ d.primeFactors, ∀ k ≥ K, f (k + T q) ≡ f k [MOD q])
    (hcop : Set.Pairwise (d.primeFactors : Set ℕ) (Function.onFun Nat.Coprime T))
    (h : Blocks (Set.range f) d a) :
    ∃ q, q.Prime ∧ q ∣ d ∧ ∃ K', ∀ k ≥ K', f k ≡ a [MOD q] := by
  by_contra hne
  push Not at hne
  -- for each prime of `d`, a witness `k ≥ K` with `f k` outside the class of `a`
  have hw : ∀ q ∈ d.primeFactors, ∃ k ≥ K, ¬ f k ≡ a [MOD q] := fun q hq =>
    hne q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq) K
  choose! g hgK hg using hw
  let x := Nat.chineseRemainderOfFinset g T d.primeFactors (fun q hq => (hT q hq).ne') hcop
  set P := ∏ q ∈ d.primeFactors, T q
  have hP : 0 < P := Finset.prod_pos hT
  set k := (x : ℕ) + K * P
  have hkK : K ≤ k := le_add_left (Nat.le_mul_of_pos_right K hP)
  obtain ⟨q, hq, hqd, hkq⟩ := h.obstructed hd (f k) ⟨k, rfl⟩
  have hqm : q ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqd, hd.ne'⟩
  apply hg q hqm
  have hkx : k ≡ g q [MOD T q] := by
    have h1 : k ≡ (x : ℕ) [MOD T q] := by
      have : T q ∣ K * P := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem T hqm) K
      simpa [k] using (Nat.ModEq.add_left (x : ℕ) ((Nat.modEq_zero_iff_dvd).2 this))
    exact h1.trans (x.2 q hqm)
  exact (modEq_of_period (hper q hqm) (hgK q hqm) hkK hkx.symm).trans hkq

end CoveringSort
