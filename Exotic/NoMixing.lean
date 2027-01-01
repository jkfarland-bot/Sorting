import Mathlib
import Exotic.Common

open Polynomial

/-!
# Theorem 17: no mixed obstructions for prime + polynomial

A *structural certificate* for `n` and `f ∈ ℤ[X]` is a modulus `M > 0` such that every residue
`r < M` is handled either by a prime `q_r` dividing `n - f(k)` for all `k ≡ r (mod M)`, or by a
factorization of `n - f(M X + r)` into two nonconstant polynomials over `ℤ`.  Then either one prime
divides `n - f(k)` for every `k`, or `n - f` is reducible over `ℚ`.
-/

/-- Algebraic half: a factorization on one residue class gives a factorization over `ℚ`. -/
lemma reducible_of_class (f : ℤ[X]) (n : ℤ) (M : ℕ) (hM : 0 < M) (r : ℤ) (A B : ℤ[X])
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree)
    (h : C n - f.comp (C (M : ℤ) * X + C r) = A * B) :
    ∃ A' B' : ℚ[X], 0 < A'.natDegree ∧ 0 < B'.natDegree ∧
      C (n : ℚ) - f.map (Int.castRingHom ℚ) = A' * B' := by
  set φ := Int.castRingHom ℚ
  set L : ℚ[X] := C ((M : ℚ)⁻¹) * (X - C (r : ℚ)) with hL
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hLdeg : L.natDegree = 1 := by
    rw [hL, natDegree_C_mul (inv_ne_zero hMq), natDegree_X_sub_C]
  have hcan : ((M : ℤ) : ℚ) * (M : ℚ)⁻¹ = 1 := by push_cast; exact mul_inv_cancel₀ hMq
  have hinv : ((C (M : ℤ) * X + C r).map φ).comp L = X := by
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_X, add_comp, mul_comp,
      C_comp, X_comp, hL]
    rw [← mul_assoc, ← C_mul]
    simp only [φ, eq_intCast, hcan, map_one, one_mul]
    simp
  refine ⟨(A.map φ).comp L, (B.map φ).comp L, ?_, ?_, ?_⟩
  · rw [natDegree_comp, natDegree_map_eq_of_injective (RingHom.injective_int φ), hLdeg]; simpa
  · rw [natDegree_comp, natDegree_map_eq_of_injective (RingHom.injective_int φ), hLdeg]; simpa
  · rw [← mul_comp, ← Polynomial.map_mul, ← h, Polynomial.map_sub, map_C, Polynomial.map_comp,
      sub_comp, C_comp, comp_assoc, hinv, comp_X]
    simp [φ]

/-- Congruence half: if each prime of a finite set misses some residue, one `k` avoids them all. -/
lemma exists_avoiding (f : ℤ[X]) (n : ℤ) (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (hmiss : ∀ q ∈ P, ∃ x : ℤ, ¬ (q : ℤ) ∣ n - f.eval x) :
    ∃ k : ℕ, ∀ q ∈ P, ¬ (q : ℤ) ∣ n - f.eval (k : ℤ) := by
  classical
  choose! x hx using hmiss
  let a : ℕ → ℕ := fun q => ((x q) % (q : ℤ)).toNat
  have hs : ∀ q ∈ P, (id q) ≠ 0 := fun q hq => (hP q hq).ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro q1 h1 q2 h2 hne
    exact (Nat.coprime_primes (hP q1 h1) (hP q2 h2)).mpr hne
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id P hs pp
  refine ⟨k, fun q hq hdiv => hx q hq ?_⟩
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (hP q hq).pos
  have hmod : (k : ℤ) ≡ x q [ZMOD q] := by
    have h1 : (k : ℤ) ≡ (a q : ℤ) [ZMOD q] := by
      have := hk q hq; simp only [id] at this; exact_mod_cast this
    have h2 : ((a q : ℕ) : ℤ) = x q % q := by
      simp only [a]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
    rw [h2] at h1
    exact h1.trans (Int.mod_modEq _ _)
  have hd : (q : ℤ) ∣ f.eval (k : ℤ) - f.eval (x q) :=
    (Int.ModEq.dvd hmod.symm).trans (sub_dvd_eval_sub _ _ f)
  have := dvd_add hdiv hd
  simpa using this

/-- **Theorem 17 (sorting theorem for prime + polynomial).** -/
theorem no_mixed_obstruction (f : ℤ[X]) (n : ℤ) (M : ℕ) (hM : 0 < M)
    (cert : ∀ r < M,
      (∃ q : ℕ, q.Prime ∧ ∀ k : ℤ, k ≡ r [ZMOD M] → (q : ℤ) ∣ n - f.eval k) ∨
      (∃ A B : ℤ[X], 0 < A.natDegree ∧ 0 < B.natDegree ∧
        C n - f.comp (C (M : ℤ) * X + C (r : ℤ)) = A * B)) :
    (∃ q : ℕ, q.Prime ∧ ∀ k : ℤ, (q : ℤ) ∣ n - f.eval k) ∨
    (∃ A B : ℚ[X], 0 < A.natDegree ∧ 0 < B.natDegree ∧
      C (n : ℚ) - f.map (Int.castRingHom ℚ) = A * B) := by
  classical
  by_cases hR : ∃ r < M, ∃ A B : ℤ[X], 0 < A.natDegree ∧ 0 < B.natDegree ∧
      C n - f.comp (C (M : ℤ) * X + C (r : ℤ)) = A * B
  · obtain ⟨r, -, A, B, hA, hB, h⟩ := hR
    exact Or.inr (reducible_of_class f n M hM r A B hA hB h)
  · push_neg at hR
    have hC : ∀ r < M, ∃ q : ℕ, q.Prime ∧ ∀ k : ℤ, k ≡ r [ZMOD M] → (q : ℤ) ∣ n - f.eval k := by
      intro r hr
      rcases cert r hr with h | ⟨A, B, hA, hB, h⟩
      · exact h
      · exact absurd h (hR r hr A B hA hB)
    choose! q hqp hqd using hC
    by_contra hcon
    push_neg at hcon
    obtain ⟨hno, -⟩ := hcon
    let P := (Finset.range M).image q
    have hP : ∀ p ∈ P, p.Prime := by
      intro p hp; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      exact hqp r (Finset.mem_range.mp hr)
    have hmiss : ∀ p ∈ P, ∃ x : ℤ, ¬ (p : ℤ) ∣ n - f.eval x := by
      intro p hp; exact hno p (hP p hp)
    obtain ⟨k, hk⟩ := exists_avoiding f n P hP hmiss
    have hr : k % M < M := Nat.mod_lt _ hM
    have hkr : (k : ℤ) ≡ ((k % M : ℕ) : ℤ) [ZMOD M] := by
      rw [Int.natCast_emod]; exact (Int.mod_modEq _ _).symm
    exact hk (q (k % M)) (Finset.mem_image.mpr ⟨k % M, Finset.mem_range.mpr hr, rfl⟩)
      (hqd _ hr _ hkr)

#print axioms no_mixed_obstruction
