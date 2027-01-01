import Mathlib

namespace GoldbachSorting

lemma coprime_prime_iff {a : ℤ} {p : ℕ} (hp : p.Prime) : IsCoprime a (p:ℤ) ↔ ¬ (p:ℤ) ∣ a := by
  rw [isCoprime_comm]; exact Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)

/-- For even `n` and `P ≠ 0` there is `a` with `a` and `n - a` both coprime to `P`. -/
lemma good_residue (n : ℤ) (hn : Even n) : ∀ P : ℕ, P ≠ 0 →
    ∃ a : ℤ, IsCoprime a (P:ℤ) ∧ IsCoprime (n - a) (P:ℤ) := by
  intro P
  induction P using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd rfl h
  | one => intro _; exact ⟨1, by simp [isCoprime_one_left], by simp [isCoprime_one_right]⟩
  | prime_pow p k hp hk =>
    intro _
    have hp' : p.Prime := hp
    suffices h : ∃ a : ℤ, IsCoprime a (p:ℤ) ∧ IsCoprime (n - a) (p:ℤ) by
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, by push_cast; exact h1.pow_right, by push_cast; exact h2.pow_right⟩
    by_cases h1 : (p:ℤ) ∣ n - 1
    · refine ⟨-1, ?_, ?_⟩
      · rw [coprime_prime_iff hp']; intro h
        have h1' : (p:ℤ) ∣ 1 := by simpa using h
        have : p ∣ 1 := by exact_mod_cast h1'
        exact hp'.one_lt.ne' (Nat.dvd_one.mp this)
      · rw [coprime_prime_iff hp']; intro h
        have h2 : (p:ℤ) ∣ 2 := by
          have := dvd_sub h h1
          have e : n - -1 - (n - 1) = 2 := by ring
          rwa [e] at this
        have hp2 : p ∣ 2 := by exact_mod_cast h2
        have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp hp2
        subst this
        obtain ⟨m, hm⟩ := hn
        have : (2:ℤ) ∣ n - 1 := h1
        omega
    · exact ⟨1, isCoprime_one_left, (coprime_prime_iff hp').mpr h1⟩
  | coprime A B hA hB hAB ihA ihB =>
    intro _
    obtain ⟨a1, h11, h12⟩ := ihA (by omega)
    obtain ⟨a2, h21, h22⟩ := ihB (by omega)
    have hcop : IsCoprime (A:ℤ) (B:ℤ) := Nat.isCoprime_iff_coprime.mpr hAB
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨a1 + A * (u * (a2 - a1)), ?_, ?_⟩
    · push_cast
      refine IsCoprime.mul_right ?_ ?_
      · exact h11.add_mul_left_left _
      · have : a1 + A * (u * (a2 - a1)) = a2 + B * (v * (a1 - a2)) := by linear_combination (a2 - a1) * huv
        rw [this]; exact h21.add_mul_left_left _
    · push_cast
      refine IsCoprime.mul_right ?_ ?_
      · have : n - (a1 + A * (u * (a2 - a1))) = (n - a1) + A * (-(u * (a2 - a1))) := by ring
        rw [this]; exact h12.add_mul_left_left _
      · have : n - (a1 + A * (u * (a2 - a1))) = (n - a2) + B * (-(v * (a1 - a2))) := by
          linear_combination (a1 - a2) * huv
        rw [this]; exact h22.add_mul_left_left _

/-- A congruence certificate for `n` in the two-prime problem `n = p + q`: a modulus `M ≠ 0` and, for each
residue `r` coprime to `M`, a prime `ℓ` dividing `n - q` for every prime `q ≡ r (mod M)`. -/
def Certificate (n : ℤ) : Prop :=
  ∃ M : ℕ, M ≠ 0 ∧ ∀ r : ℤ, IsCoprime r (M:ℤ) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ∀ q : ℕ, q.Prime → (q:ℤ) ≡ r [ZMOD M] → (ℓ:ℤ) ∣ n - q

/-- Even numbers have no congruence certificate (Dirichlet's theorem plus `good_residue`). -/
theorem even_no_certificate (n : ℤ) (hn : Even n) : ¬ Certificate n := by
  classical
  rintro ⟨M, hM, cert⟩
  let ℓf : ℕ → ℕ := fun r => if h : IsCoprime (r:ℤ) (M:ℤ) then Classical.choose (cert r h) else 1
  have hℓf : ∀ r, ℓf r ≠ 0 := by
    intro r; simp only [ℓf]; split_ifs with h
    · exact (Classical.choose_spec (cert r h)).1.ne_zero
    · exact one_ne_zero
  let P : ℕ := M * ∏ r ∈ Finset.range M, ℓf r
  have hP : P ≠ 0 := mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr (fun r _ => hℓf r))
  obtain ⟨a, ha1, ha2⟩ := good_residue n hn P hP
  obtain ⟨q, -, hqp, hqa⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 hP ha1
  obtain ⟨k, hk⟩ : (P:ℤ) ∣ a - q := hqa.dvd
  have hPM : (P:ℤ) = M * (∏ r ∈ Finset.range M, ℓf r : ℕ) := by simp [P]
  -- q is coprime to M
  have haM : IsCoprime a (M:ℤ) := by rw [hPM] at ha1; exact ha1.of_mul_right_left
  have hqM : IsCoprime (q:ℤ) (M:ℤ) := by
    have : (q:ℤ) = a + M * (-( (∏ r ∈ Finset.range M, ℓf r : ℕ) * k)) := by
      have := hk; rw [hPM] at this; linear_combination -this
    rw [this]; exact haM.add_mul_left_left _
  set r0 : ℕ := q % M with hr0
  have hqr : (q:ℤ) ≡ (r0:ℤ) [ZMOD M] := by
    have e : ((q % M : ℕ) : ℤ) = (q:ℤ) % (M:ℤ) := Int.natCast_emod q M
    rw [hr0, e]; exact (Int.mod_modEq _ _).symm
  have hr0M : IsCoprime (r0:ℤ) (M:ℤ) := by
    obtain ⟨j, hj⟩ : (M:ℤ) ∣ (r0:ℤ) - q := hqr.dvd
    have : (r0:ℤ) = q + M * j := by linear_combination hj
    rw [this]; exact hqM.add_mul_left_left _
  have hmem : r0 ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hM))
  have hspec := Classical.choose_spec (cert r0 hr0M)
  have hℓ : ℓf r0 = Classical.choose (cert r0 hr0M) := by simp only [ℓf, dite_eq_left hr0M]
  set ℓ := Classical.choose (cert r0 hr0M)
  have hdiv : (ℓ:ℤ) ∣ n - q := hspec.2 q hqp hqr
  have hℓP : (ℓ:ℤ) ∣ (P:ℤ) := by
    have : ℓ ∣ P := by rw [← hℓ]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) _
    exact_mod_cast this
  have hcop : IsCoprime (n - q) (P:ℤ) := by
    have : n - q = (n - a) + P * k := by linear_combination hk
    rw [this]; exact ha2.add_mul_left_left _
  have hunit : IsUnit (ℓ:ℤ) := hcop.isUnit_of_dvd' hdiv hℓP
  exact (Nat.prime_iff_prime_int.mp hspec.1).not_isUnit hunit

/-- Odd numbers have one: modulus 2, prime 2. -/
theorem odd_certificate (n : ℤ) (hn : Odd n) : Certificate n := by
  refine ⟨2, by norm_num, fun r hr => ⟨2, Nat.prime_two, fun q hq hqr => ?_⟩⟩
  have hr2 : ¬ (2:ℤ) ∣ r := by
    intro h; have := hr.isUnit_of_dvd' h (by norm_num); norm_num [Int.isUnit_iff] at this
  have hq2 : ¬ (2:ℤ) ∣ q := by
    intro h; exact hr2 ((Int.ModEq.dvd_iff hqr).mp h)
  obtain ⟨m, hm⟩ := hn
  push_cast
  omega

/-- **The only congruence obstruction to binary Goldbach is parity**: `n` has a certificate iff `n` is odd. -/
theorem certificate_iff_odd (n : ℤ) : Certificate n ↔ Odd n := by
  constructor
  · intro h; by_contra ho; exact even_no_certificate n (Int.not_odd_iff_even.mp ho) h
  · exact odd_certificate n

/-- No algebraic obstruction either: `n - X` is irreducible (degree one), so it never splits into two
nonconstant factors, unlike `n - f(X)` for the split quintics of `Exotic.Split`. -/
theorem linear_irreducible (n : ℤ) : Irreducible (Polynomial.C n - Polynomial.X : Polynomial ℤ) := by
  have : (Polynomial.C n - Polynomial.X : Polynomial ℤ) = -(Polynomial.X - Polynomial.C n) := by ring
  rw [this]
  exact (Associated.neg_right (Associated.refl _)).irreducible (Polynomial.irreducible_X_sub_C n)

end GoldbachSorting
