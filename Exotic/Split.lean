import Mathlib
import Exotic.Common

/-!
# Theorem 27: every exotic fibre of a split quintic, in four integer parameters

For integers `x y z v`, put `t = zv − xy`, `c = xz − t`, `d = yv − t`. Then
`X(X+c)²(X+d)² − n = Q · C` with `n = (vz·t)² · (−(v+x)(y+z))`, `Q = X² + uX + (vz)²`,
`u = vy − vz + xy + xz`, and the cubic `C` below.
-/

theorem split_param (x y z v X : ℤ) :
    let t := z * v - x * y
    let c := x * z - t
    let d := y * v - t
    X * (X + c) ^ 2 * (X + d) ^ 2 - (v * z * t) ^ 2 * (-(v + x) * (y + z)) =
      (X ^ 2 + (v * y - v * z + x * y + x * z) * X + (v * z) ^ 2) *
      (X ^ 3 + (v * y - 3 * v * z + 3 * x * y + x * z) * X ^ 2
        + (-2 * v ^ 2 * y * z + 2 * v ^ 2 * z ^ 2 + 2 * v * x * y ^ 2 - 4 * v * x * y * z
            - 2 * v * x * z ^ 2 + 3 * x ^ 2 * y ^ 2 + 2 * x ^ 2 * y * z) * X
        + (v ^ 3 * y * z ^ 2 + v ^ 3 * z ^ 3 - 2 * v ^ 2 * x * y ^ 2 * z - v ^ 2 * x * y * z ^ 2
            + v ^ 2 * x * z ^ 3 + v * x ^ 2 * y ^ 3 - v * x ^ 2 * y ^ 2 * z - 2 * v * x ^ 2 * y * z ^ 2
            + x ^ 3 * y ^ 3 + x ^ 3 * y ^ 2 * z)) := by
  intro t c d
  simp only [t, c, d]
  ring

/-- The discriminant of the quadratic factor. -/
theorem split_disc (x y z v : ℤ) :
    4 * (v * z) ^ 2 - (v * y - v * z + x * y + x * z) ^ 2 =
      -(v + x) * (y + z) * (v * y - 3 * v * z + x * y + x * z) := by ring

#print axioms split_param
