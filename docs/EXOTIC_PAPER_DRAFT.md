# Exotic obstructions for primes plus polynomial values

Draft, 31 Dec 2026. Author line to be set by J.S. (Farland, Joseph S.). Not for submission yet: the 11 Dec rule
(no new Zenodo publications for a while) stands. Working proofs, data and history are in PROOFS.md (same folder);
Lean sources are in lean/.

## Abstract

For a polynomial f with integer coefficients, call n an exception if n is not p + f(k) with p prime and k >= 0.
The known structural exceptions are of two kinds: a single prime q that divides n - f(k) for every k, and the
"value" kind, where n = h(r) for a left factor h of f, so that n - f(k) has the algebraic factor r - g(k). We show
that there is exactly one further kind. It comes from the exotic reducible fibres in König's recent solution of
the Hilbert-Siegel problem over Q: n - f(X) splits as a quadratic times a cubic. We prove the following.
For f(k) = k(k^2+1)^2 and odd m >= 5, with F = F_m and G = F_{m-1} Fibonacci numbers, the numbers
F^2(F^3 - F - G) and F^2(F^3 + G) (2925, 372645, 5582918825, 686727674009, ...) are never p + f(k), although no
congruence blocks them and they are not values of f. More generally, f = X(X^2+5aX+b)^2 has infinitely many such
forced exceptions if and only if b - 5a^2 is a norm from Z[(1+sqrt5)/2], and then there are
r(b - 5a^2) log X / (5 log phi) + O(1) of them up to X. Via König's classification, this quintic family is the only
polynomial source of infinitely many positive exotic exceptions; the reason is the odd pole order 5 of its Siegel
function. We also show that, unlike p + 2^k, prime + polynomial admits no mixed (partial covering plus algebraic)
obstructions. For split quintics f = X(X+c)^2(X+d)^2 all exotic fibres form one 4-parameter polynomial family, and on each
ray c : d = r : s the representation problem for the seed fibres reduces to a Thue equation; e.g. 2d^5 is never p + k^3(k+d)^2 for d >= 2, the only
near-miss being d = 56, k = 47, where n - f(k) = 5345 = 5 x 1069. The main explicit families and the no-mixing theorem are
formalized in Lean 4 with Mathlib.

## 1. Introduction

Problems of the form n = p + s, s in S, sort their exceptions by cause. For S = {2^k} the causes are covering
systems (Erdős, Sierpiński) and coverings mixed with algebraic factorizations (Filaseta, Finch and Kozek 2008:
l^2 - 2^{2u} = (l - 2^u)(l + 2^u)). For S = f(Z>=0) with f a polynomial, Bateman-Horn and Hardy-Littlewood predict
that n is represented once n - f(X) is irreducible with no fixed prime divisor. The classical cause of failure is the
value case: for f = k^2, n = r^2 needs 2r - 1 prime (Conjecture H excludes squares); for f = k^3 the exceptions r^3
are exactly those with 3r^2 - 3r + 1 composite (OEIS A356295, A045911).

Hilbert's irreducibility theorem says n - f(X) is irreducible for most n, and the Hilbert-Siegel problem asks for the
exceptional set exactly. König (arXiv 2611.02434, Cor. 1.2) answered it over Q: apart from a finite set, the
reducible fibres are the values of left factors of f together with the values of at most two extra Siegel functions,
which occur only for a few explicit shapes. As far as we could find, these extra ("exotic") fibres have never been
used as an obstruction for additive prime problems. This note does that.

## 2. Main results

Notation: F_m Fibonacci, phi = (1+sqrt5)/2, ||x|| distance to the nearest integer.

**Theorem A (Fibonacci family; Lean).** Let m >= 5 be odd, F = F_m, G = F_{m-1}, f(k) = k(k^2+1)^2. Then
n_A = F^2(F^3 - F - G) and n_B = F^2(F^3 + G) are not of the form p + f(k), k >= 0. Moreover f(F-1) < n < f(F),
and for odd n no prime blocks n (f takes all residues mod 3, three mod 5, at least two mod q >= 7).

Proof. Cassini for odd m gives G^2 + FG - F^2 = -1. Modulo this relation,
f(X) - n_A = (X^2 - GX + F^2)(X^3 + GX^2 + (1 - FG)X + G + F - F^3),
f(X) - n_B = (X^2 + (F+G)X + F^2)(X^3 - (F+G)X^2 + (F^2 + FG + 1)X - F^3 - G).
The quadratics are at least 2 on k >= 0. The cubics satisfy
C_A = (X - F)(X^2 + (F+G)X + F^2 + 1) + (2F + G), C_B = (X - F)(X^2 - GX + F^2 + 1) + (F - G),
with positive quadratic cofactors, so C <= -2 for k <= F - 1 (then n - f(k) is a product of two integers >= 2)
and C > 0 for k >= F (then n - f(k) < 0). []

**Theorem B (all quintics).** Let a, b be integers, N = b - 5a^2 != 0, f = X(X^2+5aX+b)^2.
(i) (Parametrization.) f(X) - n = (X^2 + uX + w)(X^3 + (10a - u)X^2 + pX + q) over Z iff s^2 - 5(u - 3a)^2 = 4N for
an integer s; then w, p, q, n are explicit polynomials in a, b, u, s (Lean: every solution gives a factorization).
(ii) (Norm criterion.) Exotic fibres exist iff N is a norm from Z[phi], i.e. every prime = +-2 (mod 5) divides N to
an even power; then there are infinitely many, on Pell orbits under phi^2.
(iii) (Forced exceptions.) In each orbit all but finitely many fibres n satisfy: n - f(k) is negative or a product of
two integers >= 2 for every k >= 0. The real root of the cubic factor sits at distance
||a phi|| + o(1) (a != 0), resp. of order 1/|u| times |b| (a = 0), from the integers, and
min over k of |C(k)| ~ (5 +- 2sqrt5) ||a phi|| u^2.
(iv) (Counting.) The number of factorizations with 0 < n <= X is r(N) log X / (5 log phi) + O(1), r(N) the number of
ideals of Z[phi] of norm |N|: each ideal gives two classes of generators, hence four orbit ends, and exactly two ends
carry positive n because n ~ kappa(sigma) u^5 with kappa(+), kappa(-) nonzero. A non-value n has at most one 2+3
factorization (two distinct monic quadratic factors would leave a linear factor), so this counts the exceptions n.
(Constant checked numerically on 14 cases.)

**Remark (relation to König).** B(ii) is the integral form of König's existence condition for the quintic's Siegel
function (his footnote to Cor. 1.2; his Remark 7.3 obtains integral values from convergents). What is new here is B(i) with
integrality, the count B(iv), and the prime-theoretic consequences.

**Theorem B' (effective; computer-assisted, exact arithmetic).** For all 1069 pairs a in {0,...,10}, |b| <= 200 with
b - 5a^2 a nonzero norm, every positive exotic fibre is a forced exception except 39 represented ones (k in Z; 17 with k >= 0), all <= 330625; the 17 each use a unit value of Q or C at a small k (Lemma 25). Method: a
per-member certificate (an integer c with C(c) <= -2 < 1 <= C(c+1) and nonnegative quotient quadratics, the template of the
Lean proofs), exact checks up to |u| = 10^14, and exact real-root isolation for the tail (no sign change beyond |u| = 4051).

**Theorem C (only the quintic).** Let f in Z[X] have positive leading coefficient. If f has infinitely many positive
exotic fibres, then f = mu o X(X^2+5aX+b)^2 o g for a linear mu and some g, with a, b rational and the Pell orbit
non-empty. (From König's list: the (2,2) quartic shapes give finitely many; the octic Siegel functions have even pole
order 8 and negative leading sign at both poles, so their large values are negative; the degree-20 shape reduces to
the quintic. The quintic's Siegel function has odd pole order 5 and takes large values of both signs.)

**Theorem D (no mixed obstructions; Lean).** Suppose that for some M > 0 every residue r mod M is handled either by
a prime q_r dividing n - f(k) for all k = r (mod M), or by a factorization of n - f(MX + r) into two nonconstant
polynomials over Z. Then either one prime divides n - f(k) for all k, or n - f(X) is reducible over Q.
Proof: a factorization on one class pulls back to Q[X] under X -> (X - r)/M; if all classes are of the first kind,
CRT over the finitely many q_r produces a k avoiding all of them unless one q_r divides every n - f(k). []
So for prime + polynomial the structural obstructions are exactly: one prime, value-type, exotic.

**Further explicit families (Lean).**
- (squares) For odd m >= 5, n_A(m)^2 and n_B(m)^2 are never p + k(k+1)^4. (F(Y) = Y(Y+1)^4 satisfies F(X^2) = f(X)^2.)
- (even) For j >= 2, F = F_{2j}, H = F_{2j+1}, H' = F_{2j-1}: 4(2F+1)^2(2F^3 + 3F^2 - 5FH + 6F - 2H + 2) and
  4(2F+1)^2(2F^3 + 3F^2 + 5FH' + 6F + 2H' + 2) (3136, 26460, 832320, 1706256, ...) are never p + k(k^2+5k+1)^2;
  here f(k) = k (mod 2), so even n are not blocked by parity.
- (a = 2) With F = F_{2j}, H = F_{2j+1}: (F+4)^2(F+2H-2)(F^2+FH+4H+5) (j >= 2) and (F-4)^2(2H-3F-2)(2F^2-FH-4F+4H+5)
  (j >= 4) (26411, 195075, 1036800, ...) are never p + k(k+3)^2(k+7)^2: the golden offset ||2 phi|| made explicit.
- (split) For k(k+c)^2(k+d)^2 with c, d odd <= 11 (21 polynomials), every exotic fibre with |u| <= 10^40 is a forced
  exception (4100 exact certificates; 13 small ones by brute force), unlike Theorem B', where 17 small fibres are represented (k >= 0).
- (split quintics, Theorem E) For f = X(X+c)^2(X+d)^2 every exotic fibre (with (t+c)(t+d) != 0) is
  n = (vz t)^2 * (-(v+x)(y+z)) for integers x, y, z, v, where t = zv - xy, c = xz - t, d = yv - t; then f - n = Q C with
  Q = X^2 + (vy - vz + xy + xz)X + (vz)^2. Proof: s^2 - t^2 = 4(t+c)(t+d) and the four-number lemma. The identity is
  Lean-checked (lean/Split.lean). So these fibres form a 4-parameter polynomial family, and n/m is always a perfect square.
- (Thue rays, Theorems F and G) X^3(X+d)^2 - 2d^5 = (X^2+d^2)(X^3+2dX^2-2d^3), so 2d^5 = p + k^3(k+d)^2 forces the Thue equation
  k^3 + 2k^2 d - 2d^3 = -1, whose only solution with k >= 0, d >= 2 is (47, 56) (PARI, unconditional), with 47^2 + 56^2 = 5 x 1069.
  Hence 2d^5 is never p + k^3(k+d)^2 for d >= 2 (Lean, modulo the Thue list). The same works on every ray c = rg, d = sg: the seed
  2g^5(s-r)^2(s-2r)^2(s-3r) is a forced exception for all g, checked for 56 rays (r <= 6, s <= 24); only two Thue solutions occur.
- (rays, Theorems H and I) Scaling: if f - n = QC for f = X(X^2+AX+B)^2, then X(X^2+gAX+g^2B)^2 - g^5 n = Q_g C_g. So every exotic
  fibre spawns a ray of exotic fibres, and on each ray the represented members are given by one Thue equation C_g(k) = -1.
  Examples: for the ten smallest Fibonacci fibres n of Theorem A the Thue equations have no admissible solution, so g^5 n is never
  p + k(k^2 + g^2)^2 for any g >= 1 (e.g. 32 * 2925 = 93600 is never p + k(k^2+4)^2).
- (anatomy) Every represented exotic fibre n = p + f(k) uses a unit value Q(k) = +-1 or C(k) = -1 at a small k; for the
  quadratic factor this needs 4w - u^2 = (s - A)(s + 2t + A) <= 4, so only the first orbit members can be represented.
- (parity) Odd exotic fibres need a even and b odd; for a odd every exotic fibre is even.

## 3. Numerical picture (heuristic, not part of the theorems)

For f = k(k^2+1)^2, R(n) = #{k : n - f(k) prime}. Direct samples give the share of odd n with R = 0 as 3.8e-3, 6.7e-4,
1.1e-4, 2e-5 at 10^9..10^12. A Hardy-Littlewood Poisson model with the exact singular-series distribution fits within
a factor 2.5 and predicts the last chance exception near 10^17; after that, the odd exceptions should be exactly the
Fibonacci family. The members n_A(17), n_B(19), n_A(23) have R = 0 while their odd neighbours have R between 46 and 1371.

## 4. Formalization

lean/Exotic.lean: `fibonacci_family` (Theorem A), `squared_fibonacci_family`, `even_family`, with abstract versions
for any integers satisfying the Cassini relation. lean/Sorting.lean: `no_mixed_obstruction` (Theorem D).
lean/Pell.lean: `pell_gives_factorization`, `pell_parity`, `pell_step` (Theorem B(i), "if" direction of B(ii)).
lean/A2.lean: `a2_family` (the a = 2 family).
lean/Split.lean: `split_param`, `split_disc` (Theorem E identity).
lean/Thue.lean: `two_d5` (Theorem F, from the PARI Thue solution list as a hypothesis).
lean/Ray.lean: `split_ray` (scaled Theorem E identity), `ray_template` (Q >= 2 forces C(k) = -1).
Lean 4.38.0-rc2 with Mathlib master (31 Dec 2026); no sorry; axioms propext, Classical.choice, Quot.sound.
Not formalized: Theorem B(iii)-(iv) and Theorem C (they rest on König's classification and on asymptotics).

## 5. Related work and status

- König, arXiv 2611.02434 (Hilbert-Siegel over Q); Behajaina-König-Neftin, arXiv 2001.03630; Müller, math/0109071;
  Bilu-Tichy (Siegel's theorem for f(x) = g(y)). None applies reducible fibres to additive prime problems.
- Filaseta-Finch-Kozek, J. Number Theory 128 (2008): mixed algebraic + covering obstructions for 2^k.
- Value-type exceptions: folklore (OEIS A356295, A045911 for p + k^3; Conjecture H for p + k^2).
- Still to check: Dèbes-Fried (1999), not reachable from here. OEIS (31 Dec, control query answered): no match for
  2925,372645,5582918825; 3136,26460,832320; 8555625,138864296025.

## 6. Open questions

1. Make Theorem B(iii) effective for ALL (a, b) uniformly (done here for 1069 pairs by Theorem B', and in Lean for three orbits).
2. Make the O(1) in B(iv) explicit (the finitely many orbit fibres that are values of f).
3. Is the last chance exception for k(k^2+1)^2 really near 10^17? A distributed search to 10^15 would test the model.
4. Over F_q[T] there are only finitely many exotic fibres (PROOFS.md Prop 21); what replaces the forced exceptions there?
5. (Conjecture 24.1) For a split quintic k(k+c)^2(k+d)^2 no exotic fibre n > 2 is p + f(k), k >= 0. Checked for all
   c <= d <= 80 (3320 polynomials, 415,353 fibres, |u| <= 10^20; to 10^30 for d <= 31) and for 2.27 million fibres from the
   Theorem E parameters up to 45. Since 4w - u^2 = (s - A)(s + 2t + A) (Lemma 26), the quadratic factor never
   takes a unit value beyond the first orbit members; what remains is to show C(k) != +-1 for k >= 0.
