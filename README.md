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
  (`chen_blocks`); `pow2_not_locallyIndependent`; `blocks_pow2_covering`; the class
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
