# Lean formalization: exotic forced exceptions for prime + polynomial

Lean 4.38.0-rc2 + Mathlib (master, Dec 2026). Built as the `Exotic` library of this repository: `lake build Exotic`. The shared lemmas (`no_prime_eq_mul`, `cassini'`) are in `Exotic/Common.lean`.
No `sorry`; every theorem uses only the standard axioms propext, Classical.choice, Quot.sound.

| File | Main theorems | PROOFS.md |
|---|---|---|
| Exotic/Quintic.lean | `fibonacci_family`, `squared_fibonacci_family`, `even_family` | Thms 1, 13, 16 |
| Exotic/NoMixing.lean | `no_mixed_obstruction` | Thm 17 |
| Exotic/Pell.lean | `pell_gives_factorization`, `pell_parity`, `pell_step` | Thm 18 ("if") |
| Exotic/A2.lean | `a2_family` (p + k(k+3)^2(k+7)^2) | Thm 22 |
| Exotic/Split.lean | `split_param`, `split_disc` (4-parameter identity) | Thm 27 (forward) |
| Exotic/Converse.lean | `four_number`, `parity_of_conic`, `split_converse`, `split_fibre_value` | Thm 27 (converse: every split fibre is in the family; w = (vz)^2; n = (vz t)^2 m) |
| Exotic/Thue.lean | `two_d5`: 2d^5 is never p + k^3(k+d)^2, d >= 2 | Thm 28 |
| Exotic/Ray.lean | `split_ray` (scaled identity), `ray_template` | Thm 30 |
| Exotic/Rays.lean | `ray_core`, `seed_identity`, `seed_ray` (generic ray), `ray_2_15`, `fib_ray_2925` | Thms 29, 31 |
| Exotic/Counter.lean | `counter_factor`, `counter_unit`, `counter_rep` (Nat.Prime 780707), `counter_disc`, `unit_square`, `unit_reduced` | Thm 32 (Conjecture 24.1 is false; unit reduction) |
| Exotic/GoldbachSorting.lean | `good_residue`, `Certificate`, `even_no_certificate`, `odd_certificate`, `certificate_iff_odd`, `linear_irreducible` | Thm 34 (binary Goldbach: only the parity obstruction; uses Mathlib Dirichlet) |

## Hypotheses that are NOT proved in Lean
The Thue theorems take the complete solution list of one Thue equation as an explicit hypothesis `hthue`.
The lists come from PARI/GP `thue(thueinit(P, 1), -1)` (flag 1 = unconditional, no GRH), which uses Baker's
method and lattice reduction; Mathlib has no Thue solver.
- `two_d5`: k^3 + 2k^2 d - 2d^3 = -1 with k >= 0, d >= 1 only at (47, 56).
- `ray_2_15`: k^3 + 30gk^2 + 108g^2 k - 3042g^3 = -1 with k >= 0, g >= 1 only at (23, 3).
- `fib_ray_2925`: k^3 + 3gk^2 - 14g^2 k - 117g^3 = -1 has no solution with k >= 0, g >= 1.
`seed_ray` is the generic statement for any ray r : s; its hypothesis is that each Thue solution has composite Q.
Everything else (factorizations, the four-number lemma, the certificates) is fully proved.

Theorem 32 (1 Jan 2027). `counter_rep` and `counter_factor` give a represented exotic fibre, n = 72569776718241 = 780707 + f(46)
for f = X(X+915)^2(X+1261)^2, so Conjecture 24.1 is false. Not proved in Lean: that f - n has no linear factor (exact
factorization over Q in sympy). `unit_square` and `unit_reduced` are the reduction that `scripts/unit_search.c` scans.
`scripts/k5_tail_hunt.c` is the Computation 33 hunter (chance exceptions of p + k(k^2+1)^2); it has no Lean part.
