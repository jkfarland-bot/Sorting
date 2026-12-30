# A sorting theorem for “prime + S” problems

Dec 30, 2026 · @J.S.

For a set S of natural numbers and d ≥ 1, the class a mod d **blocks** S if only finitely many n ≡ a (mod d) are p + s with p prime and s in S. Everything below is proved in Lean 4 on Mathlib (covering\_congruences/lean, no sorry).

**Theorem 1 (Dirichlet criterion).** The class a mod d blocks S if and only if (i) every s in S has s ≡ a (mod q) for some prime q dividing d, and (ii) for each prime p dividing d, only finitely many s in S have p + s ≡ a (mod d).

*Proof.* If (i) fails at s, Dirichlet gives infinitely many primes p ≡ a − s (mod d). Under (i), any p + s in the class has p | d.

**Theorem 2 (sorting).** Suppose a mod d blocks S.

(a) If S is *locally independent* (classes to avoid modulo finitely many primes can be avoided jointly, infinitely often), one prime q | d has s ≡ a (mod q) for all but finitely many s in S.

(b) If S = {f(k)} with f(k) mod q eventually periodic of period T\_q, and the T\_q for q | d are pairwise coprime, one prime q | d has f(k) ≡ a (mod q) for all large k.

*Proof.* Otherwise independence, or the Chinese remainder theorem on the periods, gives an element of S avoiding a mod every q | d, against (i). So a genuine covering, with two or more primes sharing the work, needs S not locally independent, and periods with a common factor.

1. *Goldbach.* a mod d blocks the primes iff d is even, a odd and a prime factor of d divides a − 2. No class containing an even number blocks.
2. *Lemoine (p + 2q), p + 2b².* A blocking class has d and a even; no class containing an odd number blocks.
3. *p + 2^k.* Chen’s classes 992077 and 3292241 mod 11184810 contain no p + 2^k, and no single prime blocks them.

**Theorem 3 (Chen, Dai and Li’s question).** They found every class mod 11184810 free of p + 2^k comes from a covering with distinct moduli d\_i and distinct primes p\_i | 2^(d\_i) − 1, and asked if this holds in general. By Theorem 1 it does if moduli may repeat: each prime q | d catches one class of k mod ord\_q(2).

**Theorem 4.** With distinct moduli it fails. The class 233331351899 mod 259606912110 = 2·3·5·7·13·17·19·37·73·109 contains no p + 2^k. Its exponents are covered mod 72 by 1 (2), 1 (3), 2 (4), 1 (8), 1 (9), 8 (12), 6 (18), 0 (36) via 37 and 12 (36) via 109. Only 37 catches k ≡ 0 and only 109 catches k ≡ 12 (mod 36), both of order 36, so the modulus 36 must repeat.
