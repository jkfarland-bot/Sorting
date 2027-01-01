import Mathlib
import Exotic.Common

/-!
# Theorem 27, converse direction: every exotic fibre of a split quintic is in the 4-parameter family

For `f = X(X+c)²(X+d)²` (so `A = c+d`, `B = cd`) the exotic fibres are the integer points `(t, s)` of
`s² = 5t² + 4At + 4B`, i.e. `s² − t² = 4(t+c)(t+d)` (Theorem 3 of PROOFS.md).
We show every such point with `t + c ≠ 0` comes from parameters `x y z v` with
`t = zv − xy`, `s = zv + xy`, `c = xz − t`, `d = yv − t`, and that the constant term `w` of the
quadratic factor is then `(vz)²`.
-/

/-- The four-number lemma. -/
lemma four_number (a b c e : ℤ) (ha : a ≠ 0) (h : a * b = c * e) :
    ∃ x y z v : ℤ, a = x * y ∧ b = z * v ∧ c = x * z ∧ e = y * v := by
  have hg : 0 < Int.gcd a c := Int.gcd_pos_of_ne_zero_left c ha
  obtain ⟨g, y, z, hg0, hyz, rfl, rfl⟩ := Int.exists_gcd_one' hg
  have hcop : IsCoprime y z := Int.isCoprime_iff_gcd_eq_one.mpr hyz
  have hy : y ≠ 0 := by rintro rfl; simp at ha
  have hg0' : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  have h2 : y * b = z * e := by
    have : (g : ℤ) * (y * b) = (g : ℤ) * (z * e) := by linear_combination h
    exact mul_left_cancel₀ hg0' this
  have hdvd : y ∣ e := hcop.dvd_of_dvd_mul_left ⟨b, by linarith⟩
  obtain ⟨v, rfl⟩ := hdvd
  have hb : b = z * v := by
    have : y * b = y * (z * v) := by linear_combination h2
    exact mul_left_cancel₀ hy this
  exact ⟨g, y, z, v, by ring, hb, by ring, rfl⟩

/-- Parity: `s² − t² ≡ 0 (mod 4)` forces `s ≡ t (mod 2)`. -/
lemma parity_of_conic (s t K : ℤ) (h : s ^ 2 - t ^ 2 = 4 * K) : ∃ α, s - t = 2 * α := by
  rcases Int.even_or_odd s with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases Int.even_or_odd t with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨a - b, by omega⟩
  · exfalso; subst ha hb; have : (4 : ℤ) ∣ 1 := ⟨a ^ 2 - b ^ 2 - b - K, by linear_combination (-1 : ℤ) * h⟩; omega
  · exfalso; subst ha hb; have : (4 : ℤ) ∣ 1 := ⟨K - a ^ 2 - a + b ^ 2, by linear_combination h⟩; omega
  · exact ⟨a - b, by omega⟩

/-- **Theorem 27 (converse).** Every point of the split conic `s² − t² = 4(t+c)(t+d)` with `t + c ≠ 0`
is given by the four parameters, and the quadratic factor's constant term `w` is the square `(vz)²`. -/
theorem split_converse (c d t s : ℤ) (hconic : s ^ 2 - t ^ 2 = 4 * ((t + c) * (t + d)))
    (hne : t + c ≠ 0) :
    ∃ x y z v : ℤ, t = z * v - x * y ∧ s = z * v + x * y ∧ c = x * z - t ∧ d = y * v - t ∧
      -- the Theorem 3 formula for 2w, with A = c + d, B = cd, u = t + A:
      (c + d) ^ 2 - 4 * (c + d) * (t + (c + d)) + 2 * (c * d) + 3 * (t + (c + d)) ^ 2
        + t * s = 2 * (v * z) ^ 2 := by
  obtain ⟨α, hα⟩ := parity_of_conic s t _ hconic
  have hprod : (t + c) * (t + d) = α * (α + t) := by
    have hs : s = t + 2 * α := by linarith
    subst hs; nlinarith
  obtain ⟨x, y, z, v, h1, h2, h3, h4⟩ := four_number (t + c) (t + d) α (α + t) hne hprod
  -- paper names: x' = x, y' = z, z' = y, v' = v
  refine ⟨x, z, y, v, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · have ht : t = y * v - x * z := by linarith
    have hs : s = y * v + x * z := by linarith
    have hc : c = x * y - t := by linarith
    have hd : d = z * v - t := by linarith
    subst ht; subst hs
    rw [hc, hd]; ring

#print axioms split_converse

/-- With the parameters, the Theorem 3 fibre `n = −q w` is `(vz·t)² · (−(v+x)(y+z))`. -/
theorem split_fibre_value (x y z v : ℤ) :
    let t := z * v - x * y
    let c := x * z - t
    let d := y * v - t
    let A := c + d
    let B := c * d
    let u := t + A
    let w := (v * z) ^ 2
    let p := A ^ 2 - 2 * A * u + 2 * B + u ^ 2 - w
    let q := 2 * A * B - 2 * A * w - p * u + u * w;
    -q * w = (v * z * t) ^ 2 * (-(v + x) * (y + z)) := by
  intro t c d A B u w p q
  simp only [t, c, d, A, B, u, w, p, q]
  ring
