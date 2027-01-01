import Mathlib
import Exotic.Common

/-!
# Theorems 29-30 (template): a ray of forced exceptions from one Thue equation

If `F(X) - N = Q(X) * C(X)` with `Q(k) ≥ 2` for all `k ≥ 0`, then `N = p + F(k)` (`k ≥ 0`, `p` prime) forces `C(k) = -1`
and `Q(k) = p`.  So once the Thue solutions of `C = -1` are listed and their `Q`-values are composite, `N` is a forced
exception.  Specialised to the ray `F = X(X+gc)²(X+gd)²`, `N = g⁵n`, this is Theorem 30.
-/

theorem ray_template (F Q C : ℤ → ℤ) (N : ℤ) (hfac : ∀ X, F X - N = Q X * C X)
    (hQ : ∀ k, 0 ≤ k → 2 ≤ Q k) (k : ℤ) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime)
    (h : (p : ℤ) + F k = N) : C k = -1 ∧ (p : ℤ) = Q k := by
  have key : (p : ℤ) = Q k * (-C k) := by have := hfac k; linarith
  have hQk := hQ k hk
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hCneg : C k < 0 := by
    by_contra hc; push Not at hc
    have : Q k * (-C k) ≤ 0 := by nlinarith
    linarith
  by_contra hne
  have hC2 : C k ≤ -2 := by
    rcases lt_or_eq_of_le (show C k ≤ -1 by omega) with h1 | h1
    · omega
    · exact absurd ⟨h1, by rw [key, h1]; ring⟩ hne
  lift Q k to ℕ using (by linarith) with q hq
  have hm : (p : ℤ) = (q : ℤ) * ((-C k).toNat : ℕ) := by
    rw [key]; congr 1; omega
  have hm' : p = q * (-C k).toNat := by exact_mod_cast hm
  rw [hm', Nat.prime_mul_iff] at hp
  rcases hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

/-- Theorem 30 for the whole Theorem 27 family: scaling by `g` keeps the factorization (pure `ring`). -/
theorem split_ray (x y z v g X : ℤ) :
    let t := z * v - x * y
    let c := x * z - t
    let d := y * v - t
    X * (X + g * c) ^ 2 * (X + g * d) ^ 2 - g ^ 5 * ((v * z * t) ^ 2 * (-(v + x) * (y + z))) =
      (X ^ 2 + g * (v * y - v * z + x * y + x * z) * X + g ^ 2 * (v * z) ^ 2) *
      (X ^ 3 + g * (v * y - 3 * v * z + 3 * x * y + x * z) * X ^ 2
        + g ^ 2 * (-2 * v ^ 2 * y * z + 2 * v ^ 2 * z ^ 2 + 2 * v * x * y ^ 2 - 4 * v * x * y * z
            - 2 * v * x * z ^ 2 + 3 * x ^ 2 * y ^ 2 + 2 * x ^ 2 * y * z) * X
        + g ^ 3 * (v ^ 3 * y * z ^ 2 + v ^ 3 * z ^ 3 - 2 * v ^ 2 * x * y ^ 2 * z - v ^ 2 * x * y * z ^ 2
            + v ^ 2 * x * z ^ 3 + v * x ^ 2 * y ^ 3 - v * x ^ 2 * y ^ 2 * z - 2 * v * x ^ 2 * y * z ^ 2
            + x ^ 3 * y ^ 3 + x ^ 3 * y ^ 2 * z)) := by
  intro t c d
  simp only [t, c, d]
  ring

#print axioms ray_template
