# Sorting: which "prime + S" problems a covering congruence can block

Built 2026-12-30 with Lean 4.38.0-rc2 and Mathlib master at commit 8a6aa27d13628b69413247dd3bd62da3d08a8963.
`lake build` compiles everything with no `sorry` and no `native_decide`; every main theorem
uses only the standard axioms (propext, Classical.choice, Quot.sound).

Files
- CoveringSort/Basic.lean: definitions (Rep, Hits, Blocks, Obstructed, SinglePrime) and the
  exact Dirichlet criterion `blocks_iff`.
- CoveringSort/Sorting.lean: `sort_independent` (locally independent S) and `sort_periodic`
  (eventually periodic S with pairwise coprime periods).
- CoveringSort/Corollaries.lean: primes are locally independent; `goldbach_blocks_iff`,
  `goldbach_not_blocks`, `lemoine_blocks`, `twiceSquares_blocks`, `powers_sort`.
- CoveringSort/Powers.lean: covering certificate `free_of_cert`; Chen's classes
  (`chen_blocks`); `pow2_not_locallyIndependent`; `blocks_pow2_covering` and its odd-class form
  `blocks_pow2_covering_odd`; the class
  233331351899 mod 259606912110 (`cdl_example_blocks`) and `no_cdl`.
- CoveringSort/SierpinskiRiesel.lean: certificate checkers `sierpinski_of_cert`,
  `riesel_of_cert` and `not_prime_add_pow2_of_cert` (never p − 2^k), the dualities
  `riesel_cover_of_pow2_cover` and `add_pow2_cover_of_sierpinski_cover`, and the instances
  `sierpinski_78557`, `not_prime_78557_add_pow2`, `riesel_509203`, `not_rep_509203`.

Mathlib's prebuilt cache was not reachable from the machine that built this, so the needed
Mathlib modules were compiled from source; on a normal machine `lake exe cache get` then
`lake build` is enough.

Also here
- NOTE.md: the one-page note (statements and proof sketches).
- scripts/: Python used to find and check the example class 233331351899 mod 259606912110
  (`cdl_search.py`, `cdl_example.py`) and the earlier p + 2^k pilot census.

## Exotic obstructions: prime + polynomial (added 1 Jan 2027)

A second library, `Exotic`, in `Exotic/`, covers the third kind of structural obstruction for
"prime + S" when S is the value set of a polynomial: the exotic reducible fibres of Koenig's
solution of the Hilbert-Siegel problem, where `n - f(X)` splits as a quadratic times a cubic over Z.
`lake build Exotic` compiles it; no `sorry`, standard axioms only.

- `Exotic/Common.lean`: `no_prime_eq_mul` (a prime is not a product of two integers >= 2 in absolute
  value) and Cassini's identity `cassini'`.
- `Exotic/Quintic.lean`: `fibonacci_family` (2925, 372645, 5582918825, ... are never p + k(k^2+1)^2),
  `squared_fibonacci_family` (p + k(k+1)^4) and `even_family` (p + k(k^2+5k+1)^2).
- `Exotic/NoMixing.lean`: `no_mixed_obstruction` - polynomial S admits no mixed covering-plus-algebraic
  obstruction, unlike 2^k.
- `Exotic/Pell.lean`: `pell_gives_factorization`, `pell_parity`, `pell_step` - the Pell orbit that
  carries the exotic fibres of X(X^2+5aX+b)^2.
- `Exotic/A2.lean`: `a2_family` - p + k(k+3)^2(k+7)^2 (26411, 195075, 1036800, ...).
- `Exotic/Split.lean`, `Exotic/Converse.lean`: every exotic fibre of a split quintic X(X+c)^2(X+d)^2
  is `(vz t)^2 (-(v+x)(y+z))` for integers x, y, z, v with t = zv - xy, c = xz - t, d = yv - t
  (`split_param` forward, `split_converse` backward, via the four-number lemma `four_number`).
- `Exotic/Thue.lean`: `two_d5` - for d >= 2, 2d^5 is never p + k^3(k+d)^2.
- `Exotic/Ray.lean`, `Exotic/Rays.lean`: every exotic fibre spawns a ray g^5 n, and each ray's
  represented members solve one Thue equation (`ray_core`, `seed_ray`, `ray_2_15`, `fib_ray_2925`).

Three theorems take the complete solution list of a Thue equation as an explicit hypothesis, since
Mathlib has no Thue solver; the lists come from PARI/GP `thue(thueinit(P, 1), -1)` (flag 1 =
unconditional). `docs/EXOTIC_LEAN_README.md` says exactly which, and `docs/EXOTIC_PROOFS.md` is the
working note with the full statements, the computer-assisted parts and the open problems
(`docs/EXOTIC_PAPER_DRAFT.md` is an unrefereed paper-style draft, not for submission).
