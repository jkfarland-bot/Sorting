import Mathlib

/-!
# Conjecture 24.1 is false, and the unit reduction behind the search

Split quintic `f(X) = X (X + c)^2 (X + d)^2`, a point `k ≥ 0`, and `a = k`, `b = k + c`, `e = k + d`.

* `counter_*`: an explicit represented exotic fibre. For `c = 915`, `d = 1261` and `n = 72569776718241`,
  `f - n` is a quadratic times a cubic, the cubic is `-1` at `k = 46`, and `n - f(46) = 780707` is prime.
  (That `f - n` has no linear factor, so that `n` is not a value of `f`, was checked by exact
  factorization over `ℚ` outside Lean.)
* `unit_square`: if `f(k + Y) - f(k) - q = (Y^2 + α Y + q)(Y^3 + β Y^2 + γ Y - 1)` coefficientwise
  (i.e. the cubic factor is a unit `-1` at `k`), then `(G3 - 2)^2 = K (L1 L2)^2`. So `K` is a square
  whenever `L1 L2 ≠ 0`.
* `unit_reduced`: with `K = j^2` and `G3 + j L1 L2 = 2`, the adapted coordinates
  `L = α - b - e`, `W = 2a - 2L`, `V = W - 2(b + e)` and `t = j - L` satisfy
  `V W^2 = (W + 2L) t^2 + 4 L W t + 8`: the equation that the C search scans.
-/

namespace Counter

/-- The factorization of `f - n` for the counterexample. -/
theorem counter_factor (X : ℤ) :
    X * (X + 915)^2 * (X + 1261)^2 - 72569776718241
      = (X^2 + 1477*X + 843^2) * (X^3 + 2875*X^2 + 2085582*X - 102117609) := by
  ring

/-- The cubic factor is `-1` at `k = 46`. -/
theorem counter_unit : (46:ℤ)^3 + 2875*46^2 + 2085582*46 - 102117609 = -1 := by norm_num

/-- `n = 780707 + f(46)` with `780707` prime: a represented exotic fibre. -/
theorem counter_rep :
    (72569776718241 : ℕ) = 780707 + 46 * (46 + 915)^2 * (46 + 1261)^2 ∧ Nat.Prime 780707 :=
  ⟨by norm_num, by norm_num⟩

/-- The quadratic factor has negative discriminant. -/
theorem counter_disc : (1477:ℤ)^2 - 4 * 843^2 = -661067 := by norm_num

/-- Coefficients of `f(k+Y) - f(k)` in `Y^1, ..., Y^4` (with `a = k, b = k + c, e = k + d`). -/
def E1 (a b e : ℤ) : ℤ := 2*a*b^2*e + 2*a*b*e^2 + b^2*e^2
def E2 (a b e : ℤ) : ℤ := a*b^2 + 4*a*b*e + a*e^2 + 2*b^2*e + 2*b*e^2
def E3 (a b e : ℤ) : ℤ := 2*a*b + 2*a*e + b^2 + 4*b*e + e^2
def E4 (a b e : ℤ) : ℤ := a + 2*b + 2*e

def G3 (a b e α : ℤ) : ℤ :=
  -2*a^2*α + 2*a^2*b + 2*a^2*e + 5*a*α^2 - 8*a*α*b - 8*a*α*e + 3*a*b^2 + 4*a*b*e + 3*a*e^2 - 4*α^3
  + 10*α^2*b + 10*α^2*e - 8*α*b^2 - 16*α*b*e - 8*α*e^2 + 2*b^3 + 6*b^2*e + 6*b*e^2 + 2*e^3
def K (a b e α : ℤ) : ℤ := (2*a + b + e - 2*α)^2 + (α - b - e)^2 - (b - e)^2
def L1 (b e α : ℤ) : ℤ := b + e - α
def L2 (a b e α : ℤ) : ℤ := a - 2*α + 2*b + 2*e

/-- The unit condition forces `(G3 - 2)^2 = K (L1 L2)^2`. -/
theorem unit_square (a b e α β γ q : ℤ)
    (h4 : α + β = E4 a b e) (h3 : γ + α*β + q = E3 a b e)
    (h2 : α*γ + β*q = 1 + E2 a b e) (h1 : q*γ = α + E1 a b e) :
    (G3 a b e α - 2)^2 = K a b e α * (L1 b e α * L2 a b e α)^2 := by
  unfold E1 E2 E3 E4 at *
  unfold G3 K L1 L2
  have hβ : β = a + 2*b + 2*e - α := by linarith
  subst hβ
  have hγ : γ = 2*a*b + 2*a*e + b^2 + 4*b*e + e^2 - α*(a + 2*b + 2*e - α) - q := by linarith
  subst hγ
  -- Δ = E4 - 2α, S = E3 - α(E4 - α), R = 1 + E2 - α S, X = qΔ - R (= 0 by h2)
  linear_combination (-4) * (((a + 2*b + 2*e) - 2*α)^2 * h1
    - (((a + 2*b + 2*e) - 2*α) * (2*a*b + 2*a*e + b^2 + 4*b*e + e^2 - α*(a + 2*b + 2*e - α))
        - (q*((a + 2*b + 2*e) - 2*α) - ((1 + (a*b^2 + 4*a*b*e + a*e^2 + 2*b^2*e + 2*b*e^2))
              - α*(2*a*b + 2*a*e + b^2 + 4*b*e + e^2 - α*(a + 2*b + 2*e - α))))
        - 2*((1 + (a*b^2 + 4*a*b*e + a*e^2 + 2*b^2*e + 2*b*e^2))
              - α*(2*a*b + 2*a*e + b^2 + 4*b*e + e^2 - α*(a + 2*b + 2*e - α)))) * h2)

/-- With `K = j^2` and `G3 + j L1 L2 = 2`, the adapted coordinates satisfy the reduced equation. -/
theorem unit_reduced (a b e α j : ℤ) (hK : K a b e α = j^2)
    (hrel : G3 a b e α + j * L1 b e α * L2 a b e α = 2) :
    let L := α - b - e; let W := 2*a - 2*L; let V := W - 2*(b + e); let t := j - L;
    V * W^2 = (W + 2*L) * t^2 + 4*L*W*t + 8 := by
  intro L W V t
  unfold G3 K L1 L2 at *
  simp only [L, W, V, t]
  linear_combination 4 * hrel + 2*a * hK

end Counter
