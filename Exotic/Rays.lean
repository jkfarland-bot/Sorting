import Mathlib
import Exotic.Common

/-!
# Theorems 29 and 31: whole rays of forced exceptions (modulo PARI Thue lists)

`ray_core`: if `F(k) − N = Q(k)·C(k)` with `Q(k) ≥ 2`, then `N = p + F(k)` forces `C(k) = −1` and `p = Q(k)`.
The Thue lists (PARI `thue(thueinit(P,1),-1)`, unconditional) enter as hypotheses named `hthue`.
-/

theorem ray_core (Fk Qk Ck N : ℤ) (hfac : Fk - N = Qk * Ck) (hQ : 2 ≤ Qk) (p : ℕ) (hp : p.Prime)
    (h : (p : ℤ) + Fk = N) : Ck = -1 ∧ (p : ℤ) = Qk := by
  have key : (p : ℤ) = Qk * (-Ck) := by linear_combination h - hfac
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hCneg : Ck < 0 := by
    by_contra hc; push Not at hc
    have : Qk * (-Ck) ≤ 0 := by nlinarith
    linarith
  by_contra hne
  have hC2 : Ck ≤ -2 := by
    rcases lt_or_eq_of_le (show Ck ≤ -1 by omega) with h1 | h1
    · omega
    · exact absurd ⟨h1, by rw [key, h1]; ring⟩ hne
  lift Qk to ℕ using (by linarith) with q hq
  have hm : (p : ℤ) = (q : ℤ) * ((-Ck).toNat : ℕ) := by rw [key]; congr 1; omega
  have hm' : p = q * (-Ck).toNat := by exact_mod_cast hm
  rw [hm', Nat.prime_mul_iff] at hp
  rcases hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

/-- The seed identity of Corollary 27.2 on the ray `c = rg`, `d = sg`. -/
theorem seed_identity (r s g X : ℤ) :
    X * (X + r * g) ^ 2 * (X + s * g) ^ 2 - 2 * g ^ 5 * (s - r) ^ 2 * (s - 2 * r) ^ 2 * (s - 3 * r) =
      (X ^ 2 + 2 * r * g * X + (s - 2 * r) ^ 2 * g ^ 2) *
      (X ^ 3 + 2 * s * g * X ^ 2 + (4 * r * s - 3 * r ^ 2) * g ^ 2 * X
        + (6 * r ^ 3 - 14 * r ^ 2 * s + 10 * r * s ^ 2 - 2 * s ^ 3) * g ^ 3) := by ring

/-- **Theorem 29, generic ray.** On the ray `c : d = r : s` the seed `2g⁵(s−r)²(s−2r)²(s−3r)` is never
`p + k(k+rg)²(k+sg)²`, provided every solution of the Thue equation `C(k,g) = −1` has composite `Q`. -/
theorem seed_ray (r s g k : ℤ) (hr : 0 ≤ r) (hg : 1 ≤ g) (hk : 0 ≤ k) (h2 : 2 ≤ (s - 2 * r) * g)
    (hthue : k ^ 3 + 2 * s * g * k ^ 2 + (4 * r * s - 3 * r ^ 2) * g ^ 2 * k
        + (6 * r ^ 3 - 14 * r ^ 2 * s + 10 * r * s ^ 2 - 2 * s ^ 3) * g ^ 3 = -1 →
        ¬ (k ^ 2 + 2 * r * g * k + (s - 2 * r) ^ 2 * g ^ 2).toNat.Prime)
    (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k + r * g) ^ 2 * (k + s * g) ^ 2 ≠
      2 * g ^ 5 * (s - r) ^ 2 * (s - 2 * r) ^ 2 * (s - 3 * r) := by
  intro h
  have hQ : 2 ≤ k ^ 2 + 2 * r * g * k + (s - 2 * r) ^ 2 * g ^ 2 := by
    have : 0 ≤ 2 * r * g * k := by positivity
    nlinarith [sq_nonneg k]
  obtain ⟨hC, hpQ⟩ := ray_core _ _ _ _ (seed_identity r s g k) hQ p hp h
  apply hthue hC
  have : (k ^ 2 + 2 * r * g * k + (s - 2 * r) ^ 2 * g ^ 2).toNat = p := by omega
  rw [this]; exact hp

/-- **Theorem 29 instance, ray 2 : 15.** PARI: the only solution of `C(k,g) = −1` with `k ≥ 0`, `g ≥ 1`
is `(k,g) = (23,3)`, where `Q = 1894` is even. So `2g⁵·13²·11²·9` is never `p + k(k+2g)²(k+15g)²`. -/
theorem ray_2_15
    (hthue : ∀ k g : ℤ, 0 ≤ k → 1 ≤ g →
      k ^ 3 + 2 * 15 * g * k ^ 2 + (4 * 2 * 15 - 3 * 2 ^ 2) * g ^ 2 * k
        + (6 * 2 ^ 3 - 14 * 2 ^ 2 * 15 + 10 * 2 * 15 ^ 2 - 2 * 15 ^ 3) * g ^ 3 = -1 → k = 23 ∧ g = 3)
    (g k : ℤ) (hg : 1 ≤ g) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k + 2 * g) ^ 2 * (k + 15 * g) ^ 2 ≠
      2 * g ^ 5 * (15 - 2) ^ 2 * (15 - 2 * 2) ^ 2 * (15 - 3 * 2) := by
  refine seed_ray 2 15 g k (by norm_num) hg hk (by nlinarith) ?_ p hp
  intro hC
  obtain ⟨rfl, rfl⟩ := hthue k g hk hg hC
  norm_num

/-- **Theorem 31, first ray.** `k(k²+1)² − 2925 = (k² − 3k + 25)(k³ + 3k² − 14k − 117)`; scaled by `g`.
PARI: `C_g(k) = −1` has no solution with `k ≥ 0`, `g ≥ 1`. So `2925·g⁵` is never `p + k(k²+g²)²`. -/
theorem fib_ray_2925
    (hthue : ∀ k g : ℤ, 0 ≤ k → 1 ≤ g → k ^ 3 + 3 * g * k ^ 2 - 14 * g ^ 2 * k - 117 * g ^ 3 ≠ -1)
    (g k : ℤ) (hg : 1 ≤ g) (hk : 0 ≤ k) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) + k * (k ^ 2 + g ^ 2) ^ 2 ≠ 2925 * g ^ 5 := by
  intro h
  have hfac : k * (k ^ 2 + g ^ 2) ^ 2 - 2925 * g ^ 5 =
      (k ^ 2 - 3 * g * k + 25 * g ^ 2) * (k ^ 3 + 3 * g * k ^ 2 - 14 * g ^ 2 * k - 117 * g ^ 3) := by ring
  have hQ : 2 ≤ k ^ 2 - 3 * g * k + 25 * g ^ 2 := by nlinarith [sq_nonneg (2 * k - 3 * g)]
  obtain ⟨hC, _⟩ := ray_core _ _ _ _ hfac hQ p hp h
  exact hthue k g hk hg hC

#print axioms seed_ray
#print axioms ray_2_15
#print axioms fib_ray_2925
