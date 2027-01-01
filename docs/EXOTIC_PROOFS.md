# Exotic exceptions for prime + polynomial: proofs (3-hour run, 31 Dec 2026)

## Main results (summary, 31 Dec ~12:30 UTC)
1. Theorem 1 (Lean-proved): for odd m >= 5, F = F_m, G = F_{m-1}, the numbers F^2(F^3-F-G) and F^2(F^3+G)
   (2925, 372645, 5582918825, ...) are never p + k(k^2+1)^2, though no congruence blocks them and they are not values.
   Cause: f(X) - n splits as quadratic x cubic over Z (an "exotic" reducible fibre in the sense of König's Hilbert-Siegel theorem).
2. Theorem 5': for every quintic X(X^2+5aX+b)^2, all but finitely many fibres in each Pell orbit are forced exceptions;
   the near-miss size is governed by ||a phi|| (golden-ratio law).
3. Theorems 7, 12, 14: by König's classification, the quintic family (a, b rational) is the ONLY source of infinitely many
   positive exotic fibres for any polynomial; the reason is the odd pole order 5 of its Siegel function (octics have order 8).
4. Theorem 18 (Lean-proved "if" half): k(k^2+5ak+b)^2 has exotic fibres iff b - 5a^2 is a norm from Z[phi]
   (primes = +-2 mod 5 to even powers); otherwise none. Density zero among (a, b). (This is the integral form of König's existence condition; see Cor. 18.1: not new.)
5. Theorem 19: up to X there are r(N) log X / (5 log phi) + O(1) of them (r(N) = ideals of norm |N| in Z[phi]).
6. Theorem 13 (Lean-proved for every odd m >= 5): the squares of the Fibonacci family are never p + k(k+1)^4.
7. Theorem 16 (Lean-proved): explicit EVEN forced exceptions for p + k(k^2+5k+1)^2 (3136, 26460, 832320, ...), where f takes
   both parities, so even n form an open class.
8. Theorem 17 (Lean-proved): for polynomial S there are no mixed (partial covering + algebraic) obstructions, unlike 2^k.
   So for prime + polynomial the structural obstructions are exactly: one prime, value-type, exotic.
9. Theorem 20 (computer-assisted, exact): for all 1069 admissible quintics with a in 0..10, |b| <= 200, every positive exotic
   fibre is a forced exception except 39 small represented ones (n <= 330625; 17 if k >= 0): the exceptional families are completely determined.
10. Lemma 15 (parity), Corollary 10 (propagation through inner composition), calibrated exception model (chance exceptions
   for k(k^2+1)^2 predicted to stop near 10^17).
11. Theorem 22 (Lean-proved): an a != 0 family, p + k(k+3)^2(k+7)^2 (26411, 195075, 1036800, ...), with the golden offset explicit.
12. Theorem 24 + Conjecture 24.1 (computer-assisted): split quintics k(k+c)^2(k+d)^2 have essentially NO represented exotic fibres:
   all 3320 with c <= d <= 80 (415,353 fibres, |u| <= 10^20), all 527 with d <= 31 to |u| <= 10^30, and 2.27 million fibres from
   the Theorem 27 parameters up to 45 (d up to 5985): only n = 2 represented.
   ** 1 Jan 2027: Conjecture 24.1 is FALSE (Theorem 32): n = 72569776718241 = 780707 + f(46) for f = k(k+915)^2(k+1261)^2,
   with 780707 prime and f - n = quadratic x cubic. Found by a new reduction of C(k) = -1 to V W^2 = (W+2L)t^2 + 4LWt + 8 plus one square test. ** BUT near-misses exist (C(k) = -1 with a composite
   cofactor, Remark 24.2), so the conjecture is not structural; Theorem 30 reduces it to one Thue equation per ray.
13. Lemmas 25-26: a represented exotic fibre needs a unit value of a cofactor; 4w - u^2 = (s - A)(s + 2t + A), so the quadratic
   factor has unit values only at the first orbit members.
14. Theorem 27 (identity Lean-checked): every exotic fibre of every split quintic is n = (vz t)^2 * (-(v+x)(y+z)) with
   t = zv - xy, c = xz - t, d = yv - t: a 4-parameter polynomial family; w = (vz)^2 is always a square.
15. Theorem 28 (Lean-proved modulo a PARI Thue solution): for every d >= 2, 2d^5 is never p + k^3(k+d)^2; the one near-miss is
   d = 56, k = 47 (Thue solution of k^3 + 2k^2 d - 2d^3 = -1), where n - f(k) = 5345 = 5 x 1069.
16. Theorem 29 (unconditional, Thue + PARI): on each of 56 rays c : d = r : s (r <= 6, s <= 24, s > 3r) the seeds
   2g^5(s-r)^2(s-2r)^2(s-3r) are never p + k(k+rg)^2(k+sg)^2, for every g; the only unit cases are two Thue solutions (Q composite).
16'. Theorem 30: every exotic fibre n of any quintic spawns a ray g^5 n of exotic fibres (of X(X^2+gAX+g^2B)^2); the represented
   members of a ray are the solutions of one Thue equation. At least 5,985 split rays solved: no counterexample to Conjecture 24.1.
17. Theorem 31: for every g >= 1 and the 13 smallest Fibonacci fibres n (m <= 15, and n_A(17)), g^5 n is never p + k(k^2+g^2)^2 (Thue, no unit solutions).
Lean: lean/Exotic.lean (Thms 1, 13, 16), lean/Sorting.lean (Thm 17), lean/Pell.lean (Thm 18 "if"), lean/A2.lean (Thm 22), lean/Split.lean (Thm 27 identity), lean/Thue.lean (Thm 28), lean/Ray.lean (Thm 30), lean/Converse.lean (Thm 27 converse), lean/Rays.lean (Thms 29, 31 rays); see lean/README.md (Lean 4.38.0-rc2 + Mathlib master, sorry-free, axioms propext/choice/Quot.sound only).
Prior art: nothing found on reducible fibres of n - f(X) as an obstruction for prime + f(k) (see Prior-art status). Theorems 27-31
(added after the prior-art passes) were not searched separately.

Notation: f(k) = k(k^2+1)^2 = k^5 + 2k^3 + k.  F_m Fibonacci, L_m Lucas.
"n is represented" means n = p + f(k) with p prime and k >= 0 an integer.

## Theorem 1 (the Fibonacci family)
Let m >= 5 be odd, F = F_m, G = F_{m-1}. Put
  n_A(m) = F^2 (F^3 - F - G),      n_B(m) = F^2 (F^3 + G).
Then neither n_A(m) nor n_B(m) is represented. Moreover:
 (a) f(F-1) < n < f(F), so n is not a value of f;
 (b) f(X) - n_A = (X^2 - G X + F^2) * C_A(X),  C_A = X^3 + G X^2 + (1 - FG) X + (G + F - F^3);
     f(X) - n_B = (X^2 + (F+G) X + F^2) * C_B(X), C_B = X^3 - (F+G) X^2 + (F^2 + FG + 1) X - (F^3 + G);
 (c) n_A is odd iff m = 5 (mod 6); n_B is odd iff m = 1 (mod 6);
 (d) for odd n no prime q blocks n: the singular series of n = p + f(k) is positive.
First odd members: 2925 (A, m=5), 372645 (B, m=7), 5582918825 (A, m=11), 686727674009 (B, m=13).

Proof. Cassini for odd m: F_{m+1}F_{m-1} - F_m^2 = -1, i.e. G^2 + FG - F^2 = -1 (*).
(b) Multiply out and reduce with (*): both products equal f(X) - n identically (checked by computer algebra,
remainder 0 after reduction by (*); also verified numerically for every odd m <= 81).
Write Q for the quadratic factor and C for the cubic. Using (*):
  branch A: C(F) = 2F + G = F_{m+2},  C(F+1) = 3F^2 + FG + 5F + 2G + 2,  C(F-1) = -(3F^2 + FG - 5F - 2G + 2),
            Q(F-1) = 2F^2 - FG - 2F + G + 1;
  branch B: C(F) = F - G = F_{m-2},   C(F+1) = 2F^2 - FG + 3F - 2G + 2,  C(F-1) = -(2F^2 - FG - 3F + 2G + 2),
            Q(F-1) = 3F^2 + FG - 3F - G + 1.
Use 0 < G < F and F >= 5 (m >= 5).
Step 1 (Q is large). Q(x) = x^2 + u x + F^2 with |u| <= F + G < 2F, so Q(x) >= F^2 - u^2/4 > 0 for all real x,
and at integers Q(k) >= 2 (F^2 - (F+G)^2/4 >= F^2(1 - (1.62)^2/4) > 0.34 F^2 >= 8.5).
Step 2 (k = F). |C(F)| = F_{m+-2} >= F_3 = 2.
Step 3 (k >= F+1). g(x) = f(x) - n - 2Q(x) has g'(x) = (x^2+1)(5x^2+1) - 4x - 2u > 0 for x >= 1 (as |u| < 2F <= 2x... for
x >= F; for the range x >= F+1 this is immediate), and g(F+1) = Q(F+1)(C(F+1) - 2) > 0 since C(F+1) > 2.
So f(k) - n >= 2Q(k), i.e. C(k) >= 2, for all integers k >= F+1.
Step 4 (0 <= k <= F-1). f is increasing on [0, inf), so n - f(k) >= n - f(F-1) = Q(F-1)|C(F-1)|.
Q is convex, so on [0, F-1] it is at most max(Q(0), Q(F-1)) = max(F^2, Q(F-1)) <= 4F^2.
With G < 0.62F: |C(F-1)| >= 1.38F^2 - 3F and Q(F-1) >= 1.38F^2 - 2F in both branches, so for F >= 5
Q(F-1)|C(F-1)| >= (1.38F^2 - 3F)(1.38F^2 - 2F) >= 8F^2 (F = 5: 19.5 x 24.5 = 478 >= 200; the left side grows like F^4).
Hence |C(k)| = (n - f(k))/Q(k) >= 8F^2/(4F^2) = 2.
(Independent brute-force check: every k with f(k) < n, every odd m <= 23, both branches: |Q|, |C| >= 2.)
(Symbolic check, 31 Dec 10:40 UTC: both identities in (b) and all eight values C(F), C(F+-1), Q(F-1) quoted above reduce to 0
modulo G^2 + FG - F^2 + 1, sympy remainder in G. So (b) and Steps 2-4 hold as polynomial identities under Cassini.)
Conclusion: for every integer k >= 0, n - f(k) = -Q(k) C(k) with |Q(k)| >= 2 and |C(k)| >= 2, so it is not prime
(and not 0, since C has no integer root). []
LEAN (31 Dec 10:45 UTC): Theorem 1 is formalized, sorry-free, standard axioms only (lean/Exotic.lean, `fibonacci_family`;
abstract form `exoticA`/`exoticB` for any integers with G^2+FG-F^2 = -1, F >= 5, 0 < G < F). The Lean proof is
simpler than Steps 3-4: C_A = (k-F)(k^2+(F+G)k+F^2+1) + (2F+G) and C_B = (k-F)(k^2-Gk+F^2+1) + (F-G), with the
quadratic cofactors positive, so C <= -2 for k <= F-1 and C > 0 (n - f(k) < 0) for k >= F.
(a) C(F-1) < 0 < C(F) and Q > 0 give f(F-1) < n < f(F).
(c) F_m is even iff 3 | m. Branch B: n odd iff F odd and F^3 + G odd iff 3 does not divide m and G = F_{m-1} even,
i.e. 3 | m-1; with m odd: m = 1 (mod 6). Branch A: F odd, F^3 - F even, so need G odd: m = 5 (mod 6).
(d) f(k) is always even (k even: k*(...) even; k odd: k^2+1 even). For odd n, n - f(k) is odd. Mod 3, f takes
all three residues (f(0)=0, f(1)=4, f(2)=50); mod 5 it takes {0,1,4}; mod q >= 7, f is nonconstant of degree
5 < q, so takes at least two values. Hence for every q some k has q not dividing n - f(k). []

## Theorem 2 (completeness for f = k(k^2+1)^2)
For a positive integer n that is not a value of f, f(X) - n is reducible over Q iff n = n_A(m) or n_B(m) for some
odd m >= 3 (including small degenerate members such as 20, 36).
Proof. Degree 5 with no linear factor (n not a value; monic, so rational roots are integers) leaves only the
split 2 + 3. Write f(X) - n = (X^2 + uX + w)(X^3 - uX^2 + pX + q) with integers (Gauss). Comparing coefficients
of X^4..X^1 gives w = (3u^2 + us + 2)/2, p = -(u^2 + us - 2)/2, q = u^2(2u + s) where s^2 = 5u^2 + 4, and then
n = -u^2(11u^3 + 5u^2 s + 8u + 2s)/2. So s is an integer with s^2 - 5u^2 = 4, whose solutions are
(u, s) = (+-F_{2i}, +-L_{2i}). Substituting (u = -F_{m-1}, s = L_{m-1}) and (u = F_{m+1}, s = -L_{m+1}) for odd m
gives n_A, n_B; the other sign choices give n <= 0 or the same numbers. []
Consequence: the exotic set of f is exactly a Lucas sequence family; it has about log N / (5 log phi) = 0.4156 log N members up to N (two per odd m, n ~ F_m^5 ~ phi^{5m}).

## Theorem 3 (the whole quintic family: where the exotic fibres are)
Let f = X(X^2 + 5aX + b)^2 with integers a, b. Then f(X) - n = (X^2 + uX + w)(X^3 + (10a-u)X^2 + pX + q)
with integers u, w, p, q iff, writing t = u - 5a,
   s^2 = 5t^2 + 20at + 4b   for an integer s   (equivalently  s^2 - 5(u-3a)^2 = 4(b - 5a^2)),
and then  w = [25a^2 - 20au + 2b + 3u^2 + e(u-5a)s]/2  (e = +-1),  p = 25a^2 - 10au + 2b + u^2 - w,
          q = 10ab - 10aw - pu + uw,   n = -q w.
Proof. Compare coefficients: X^3, X^2 are linear in p, q; X^1 gives p w + q u = b^2, a quadratic in w with
leading coefficient -1, middle 25a^2 - 20au + 2b + 3u^2 and constant -(u^2 - 5au + b)^2; its discriminant is
(u-5a)^2 (25a^2 - 30au + 4b + 5u^2). The X^0 coefficient gives n. []
So exotic fibres = integer points on the norm-form equation N(s + r sqrt5) = 4(b - 5a^2), r = u - 3a: empty or one
or more orbits under the units of Z[phi]. This matches Koenig's Corollary 1.2(b) (degree-5 S5 case, condition
b = 5a^2 + y^2 - 5x^2): the Siegel function's integral values come from a Pell equation, hence only
O(log N) exotic n up to N.

## Proposition 4 (near-miss structure; computer algebra, a = 0)
For a = 0 put k* = (-e s - u)/2. Then, using s^2 = 5u^2 + 4b,
   C(k*) = -e b (s + 2e u)   (e = +1: -b(s + 2u);  e = -1: b(s - 2u)),
so f(k*) - n = Q(k*) C(k*) has size about u^3 while n has size about u^5: every exotic n lies within O(n^(3/5)) of
the value f(k*). (For general a, C(k*) is an explicit expression with an a*s*u term; k* = (-e s - u)/2 + a.)

## Theorem 5 (forced exceptions, a = 0, all large orbit members)
Let a = 0, b != 0. For all exotic n of Theorem 3 with |u| large enough (explicitly once the four inequalities below
hold), n is not of the form p + f(k), k >= 0.
Proof (same four steps as Theorem 1). Q(x) >= w - u^2/4 >= ((3 - sqrt5)/2 - 1/4)u^2 - O(1) = 0.132u^2 - O(1) >= 2.
|C(k*)| = |b| |s +- 2u| >= |b|(sqrt5 - 2)|u| - O(1) >= 2. C'(k*) has order u^2 and C''(k*) order u, so
C(k*+1) > 2 and C(k* - 1) < -2 with margins of order u^2, and Steps 3-4 of Theorem 1 go through
(f increasing, Q convex). []
Numerical confirmation (all a, not only a = 0): 40 admissible (a, b) with 0 <= a <= 1, -29 <= b <= 59, every exotic
n > 10^4 with |u| <= 2*10^5 (about 1200 numbers): |Q(k)|, |C(k)| >= 2 at every k checked (all k when f(k*) <= 2*10^4,
else k*-3..k*+3), i.e. none of them is p + f(k).

## Theorem 5' (forced exceptions for every admissible (a, b), all but finitely many orbit members)
For f = X(X^2 + 5aX + b)^2 and the exotic fibres n of Theorem 3, put k* = (-e s - u)/2 + a.
Since s^2 - 5(u - 3a)^2 = 4(b - 5a^2), s = u + a (mod 2), so k* is an integer for a even and a half-integer for a odd.
As |u| -> infinity along an orbit (computer algebra, limits in u):
   C'(k*) / u^2 -> 5 + 2 sqrt5  or  5 - 2 sqrt5   (never 0),
   C(k*) / u^2  -> -+ (sqrt5/2) a,
so the real root of C sits at k* + rho + o(1), rho = a(sqrt5/2 - 1) or -a(sqrt5/2 + 1).
In both branches k* + rho = a*phi (mod 1) up to sign, phi = (1+sqrt5)/2, because rho + a/2 = a/phi or -a*phi. Hence

   min over integers k of |C(k)|  ~  (5 +- 2 sqrt5) * ||a phi|| * u^2,     ||.|| = distance to the nearest integer.

 - a != 0: ||a phi|| > 0 (phi irrational), so |C(k)| -> infinity uniformly in k near the root; far from the root
   |C(k)| is large by monotonicity as in Theorem 1, Steps 3-4 (f increasing, Q convex).
 - a = 0: ||0|| = 0 and Proposition 4 takes over: |C(k*)| = |b| |s +- 2u| ~ |b| (sqrt5 -+ 2)|u| -> infinity, while
   |C(k* +- 1)| ~ |C'(k*)| ~ u^2.
RIGOROUS VERSION (exact Taylor expansion, sympy, reduced with the Pell relation s^2 = 5(u-5a)^2 + 20a(u-5a) + 4b):
with y = k - k*, C(k* + y) = y^3 + C2 y^2 + C1 y + C0 exactly, where for e = +1 (e = -1: replace s by -s, a by -a where it
multiplies s or u in the odd terms, as printed in the run log)
   C0 = -(412a^3 - 53a^2 s - 95a^2 u - 72ab + 4asu + 8bs + 16bu)/8,
   C1 = 5u^2 + 2su - 75au/2 - 21as/2 + 217a^2/4 + 4b,
   C2 = 13a - 3s/2 - 5u/2.
Since s = sigma sqrt5 |u| (1 + O(1/u)), C1 = (5 +- 2sqrt5) u^2 + O(u), C0 = -+(sqrt5/2) a u^2 + O(u), C2 = O(u).
(i) Far range. y^2 + C2 y + C1 has discriminant C2^2 - 4C1 = -(37.9 - 34.3) u^2 + O(u) or -(2.11 - 0.73) u^2 + O(u) < 0,
    so y^2 + C2 y + C1 >= kappa u^2 for all real y, kappa = 0.34 (|u| >= u0). Then |C(k* + y)| >= |y| kappa u^2 - |C0|
    >= kappa u^2 once |y| >= Y0 := (sqrt5 |a|/2 + 1)/kappa + 1.
(ii) Near range |y| <= Y0. |C(k* + y)| >= |C1| |y - rho_u| - |C2| Y0^2 - Y0^3, rho_u = -C0/C1 = rho + O(1/u), and over integers k,
    min |y - rho_u| = ||k* + rho_u|| >= ||a phi|| - O(1/u). For a != 0 this gives |C(k)| >= (5 -+ 2sqrt5) ||a phi|| u^2 / 2 for |u| >= u1.
    (For a = 0 use Proposition 4: |C(k*)| ~ |b| (sqrt5 -+ 2)|u| and |C(k* +- j)| >= c u^2 for j >= 1.)
(iii) Q(k) = k^2 + uk + w >= w - u^2/4 = (0.132 + o(1)) u^2 on the branch with n > 0 (the other branch has w - u^2/4 ~ 2.37u^2).
So for |u| large, n - f(k) = -Q(k) C(k) with |Q(k)|, |C(k)| >= 2 for EVERY integer k: n is never p + f(k), k in Z. []
Q(k) = k^2 + uk + w is positive definite with minimum of order u^2. Hence for all but finitely many exotic n,
n - f(k) is a product of two integers of absolute value >= 2 for every k >= 0: n is not p + f(k). []
Numerical check (exact integers, orbits to 60 digits): a = 1, b = 6: min|C|/u^2 = 0.2016 and 3.618 on the two branches,
= (5 -+ 2 sqrt5)*||phi|| = 0.528*0.382, 9.472*0.382. a = 2, b = 21: 0.1246 and 2.2361 = 0.528*0.236, 9.472*0.236 = (5 -+ 2sqrt5)||2 phi||.
Brute check (every k with f(k) < n, sympy isprime): for f = k(k+3)^2(k+7)^2 (a = 2, b = 21) the odd exotic fibres
26411, 195075, 6658843191, 668455715175 have R(n) = 0; for a = 1, b = 6 (f = k(k+2)^2(k+3)^2, always even) every exotic
fibre is even, so that family is absorbed by the parity block. All 14 smallest positive fibres of a = 0, b = 1 have R = 0.
(The golden ratio enters twice: through the Pell orbit s^2 - 5v^2 = 4 and through the offset ||a phi|| of the cubic root.)

## Proposition 6 (quartics give no large exotic fibres)
Let f in Q[X] be a quartic with positive leading coefficient L. If f(X) - n splits over Q into two quadratics, and
the split is not of the form (g - r1)(g - r2) with g a right composition factor of f, then n <= C_f (a constant).
Proof. Such a split forces f to be decomposable (Koenig, Cor. 1.2: indecomposable quartics have j = 0; for f
indecomposable a 2+2 split of f - n for infinitely many n would need an extra Siegel function); write
f = L[(Z^2 + d)^2] + K with Z = X + alpha (after completing squares in the composition h(g), g quadratic). Then
f - n = L[(Z^2 + d)^2 - M], M = (n - K)/L. A split (Z^2 + cZ + e1)(Z^2 + c2 Z + e2): the Z^3 and Z^1 coefficients give
c2 = -c and c(e2 - e1) = 0. If c = 0 the split is in Z^2 = g-type (trivial). Otherwise e1 = e2 = e, and the Z^2 and
Z^0 coefficients give e = d + c^2/2 and M = d^2 - e^2 = -c^2 d - c^4/4 <= d^2. Hence n <= K + L d^2. []
(Generalizes Vahlen-Capelli for X^4: the exotic values -4m^4 are negative.)
Search check: all monic X^4 + c3 X^3 + c2 X^2 + c1 X with |ci| <= 7: no exotic n > 1000 (|u| <= 3000); 37 of the
|ci| <= 5 quartics have >= 4 exotic NEGATIVE n.

## Theorem 7 (degree <= 7: the quintic family is the only source)
Let f in Z[X] have degree d <= 7 and positive leading coefficient. Suppose infinitely many positive integers n have
f(X) - n reducible over Q although n is not a value h(r) (r rational) of a non-linear left composition factor h of f.
Then f = mu o f1 o lambda with mu, lambda linear over Q and f1 = X(X^2 + 5aX + b)^2, b = 5a^2 + y^2 - 5x^2
((x, y) != (0, 0)); in particular d = 5.
Proof. By Koenig's Corollary 1.2 the reducible values outside the left-factor value sets lie, up to a finite set,
in the value sets of extra Siegel functions, which exist only if f has a left factor of one of the listed shapes:
(2,2)-quartic, (4,2)/(2,4)-octic, the S5 quintic, or the degree-8/20 shapes of case c). For d <= 7 only the quartic
(d = 4) and the quintic (d = 5) can occur as left factors, and a quartic left factor with d <= 7 means f itself is
that quartic (up to mu). Proposition 6 rules out infinitely many positive exotic n for the quartic. []
Consequence for primes: for every polynomial of degree <= 7 other than these quintics, the deterministic
(non-congruence) exceptions to n = p + f(k) lie among values of left factors. The quintic family is the first and
(below degree 8) only place where a "hidden" algebraic obstruction appears.

## Proposition 9 (the octic families of König Thms 7.2 and 7.4 give no large positive exotic fibres)
König (arXiv 2611.02434, Sec 7) gives every minimally reducible pair (f, g) with Mon(f) = C2 wr S4
(Thm 7.2: f = f1(cX^2), f1 = X(X-4)(X+s)^2, s = ca^2 - 2cb^2 - 2) or C2 wr C2 wr C2
(Thm 7.4: f = (aX^2)^2 (aX^2+4)^2 up to the inner composition), up to simultaneous composition with linears.
In both, the Siegel function is g = g1 o (...) with g1 = -Y^2, so every exotic fibre value is n = g(y) <= 0.
Take f-tilde = lambda f + mu, g-tilde = lambda g + mu. A prime + f-tilde(k) problem needs f-tilde -> +infinity, i.e.
lambda > 0 (the leading coefficient of f is c^4 > 0 or a^4 > 0). Then every exotic fibre is <= mu.
So these families contribute at most finitely many positive exotic n (those in [1, mu]), and the sole
infinite positive source in degree 8 can only be Thm 7.5 (S4 wr C2, f = Q^2) - checked numerically below.
(If lambda < 0, f-tilde -> -infinity and n = p + f(k) has infinitely many k to try: a different problem.)
This matches the computed degree-8 data (a^2 X^4 (aX^2+4)^2: only sporadic small splits, Sec. degree-8 test). []

## Proposition 11 (the S4 wr C2 octics, König Thm 7.5: positive exotic fibres are bounded)
f = Q^2, Q = X^4 + 2sX^2 + (8s+32)X + s^2 - 4s - 24, s = a^2 - 2b^2 - 4. König's Siegel partner (Remark 7.6) is
   g(Y) = -2^6 gamma1(Y)^2 gamma2(Y) / (Y - 2/Y)^8,
with poles only at Y = +-sqrt2 (order 8). Computer algebra (sympy, exact):
   gamma2(+-sqrt2) = (12 +- 8 sqrt2) (a +- sqrt2 b)^2 > 0,        gamma1(+-sqrt2) = +-8(1 +- sqrt2)(a +- sqrt2 b)^3 != 0
for rational (a, b) != (0, 0) (the null lines have irrational slope +-1/sqrt2). Hence g -> -infinity at both poles.
Away from a delta-neighbourhood of the poles g is bounded (finite limits at Y = 0 and Y = infinity, computed), say by M.
So any fibre value g(y) > M comes from y near a pole, where g < 0: impossible. Every positive exotic fibre is <= M,
and after the left composition lambda f + mu (lambda > 0) every positive exotic fibre is <= lambda M + mu. []
Data: at the Pell convergents y = p/q of sqrt2 (where g(y) is an integer) the fibres for (a,b) = (1,0),(0,2),(2,1),(1,1),
(3,1),(0,1) are negative from the second convergent on (e.g. -12582912, -1756490158080, ...), the splits are 2+6, and the
only non-negative values are 0, 46656 = 216^2 (a square, i.e. a left-factor value), 512 and 192.
Search |n| <= 2*10^6 (s = -3) and |n| <= 3*10^5-ish (s = -12): no positive non-square reducible fibre.

## Corollary 10 (forced exceptions propagate through inner composition)
If n - h(Y) = A(Y) B(Y) with |A(y)|, |B(y)| >= 2 for every integer y >= 0, then for every G in Z[X] with G(k) >= 0
for k >= 0, n - h(G(k)) = A(G(k)) B(G(k)) is never prime. So every forced exception of Theorems 1 and 5' for
h = X(X^2+5aX+b)^2 is also an exception for f = h o G, e.g. f(k) = k^2 (k^4+1)^2 (G = k^2) or f(k) = (2k+1)((2k+1)^2+1)^2.
By König's Cor. 1.2 the non-left-factor reducible values of any f come only from left-composition factors of the
shapes (2,2), (4,2), (2,4), the quintic, a^2X^4(aX^2+4)^2 and X^4(X^4+c)^4; Props 6 and 9 dispose of (2,2), (4,2) and
a^2X^4(aX^2+4)^2 for large positive n. Prop 11 disposes of (2,4) = Thm 7.5. Remaining unchecked for positive n: X^4(X^4+c)^4 (see Sec. degree 20). []

## Theorem 12 (where infinitely many forced algebraic exceptions can come from)
Let f in Z[X] have positive leading coefficient and degree >= 2. Call n "algebraically forced" if n - f(X) is reducible
over Q. By König's Cor. 1.2 the forced n are, up to a finite set, of two kinds:
 (V) left-factor values: f = h o g with h indecomposable of degree >= 2 and n = h(r), r in Q (then
     n - f(k) = (r - g(k)) H(r, g(k)));
 (E) exotic values: n = phi(y) for one of the extra Siegel functions of Cor. 1.2 b), c).
(V): if r in Z, n - f(k) can be prime only when |r - g(k)| = 1 (times the leading coefficient), so n = h(r) is an
exception unless r - 1 or r + 1 lies in g(Z>=0) and the cofactor H(r, r -+ 1) = (h(r) - h(r -+ 1)) is prime.
For f = k^2 this is the classical fact behind Conjecture H (n = r^2 needs 2r - 1 prime).
(E): by Props 6, 9, 11 the shapes (2,2), (4,2), (2,4) and a^2X^4(aX^2+4)^2 have only finitely many positive exotic values.
The quintic shape X(X^2+5aX+b)^2 (composed with any G) has infinitely many positive exotic values whenever its Pell
orbit is non-empty, and by Theorem 5' and Corollary 10 all but finitely many of them are exceptions.
So (with Theorem 13(e) for X^4(X^4+c)^4) the ONLY infinite source of non-value algebraic exceptions to
p + f(k) is a left factor of the form mu o X(X^2 + 5aX + b)^2, a, b in Q, b = 5a^2 + y^2 - 5x^2 (x, y in Q). []
(Whether the family survives as odd n depends on parity: a = 1, b = 6 gives f always even and only even exotic n.)

## Theorem 13 (the simplest member: prime + k(k+1)^4, and the "squaring" link)
F(Y) = Y(Y+1)^4 is in the quintic family with RATIONAL parameters: (Y+1)^2 = Y^2 + 5aY + b with a = 2/5, b = 1, and
b - 5a^2 = 1/5 = y^2 - 5x^2 with (y, x) = (1, 2/5). (König's family allows a, b in Q; Theorem 12 must be read that way.)
(a) Parametrization (sympy): F(Y) - n = (Y^2 + uY + w)(Y^3 + (4-u)Y^2 + pY + q) iff s^2 = 5u^2 - 12u + 8 for an integer s,
    i.e. v^2 - 5s^2 = -4 with v = 5u - 6 (a Lucas-Fibonacci Pell equation), w = (6 - 8u + 3u^2 -+ (2 - u)s)/2.
(b) Squaring link. Let g(X) = X(X^2+1)^2, so F(X^2) = g(X)^2. If g(X) - m = A(X)B(X) (2+3), then g(X) + m = -A(-X)B(-X),
    so F(X^2) - m^2 = -[A(X)A(-X)][B(X)B(-X)] and both brackets are polynomials in X^2: m^2 is an exotic fibre of F.
    Data (|u| <= 10^6, all orbit members): the positive exotic fibres of F are EXACTLY m^2 for the positive exotic fibres m of
    g (the Theorem 1-2 list): 400 = 20^2, 1296 = 36^2, 8555625 = 2925^2, 10240000 = 3200^2, 135235649536 = 367744^2,
    138864296025 = 372645^2, ..., 471594898249811374132081 = 686727674009^2.
(c) Forced exceptions. Along the orbit min_k |C(k)| / u^2 -> sqrt5 - 2 = 0.2361 or sqrt5 + 2 = 4.2361 (computed to |u| = 6*10^5:
    0.2231, 0.2341, 0.2358, 0.2360, 0.2361 and 4.349, 4.252, 4.238, 4.2364, 4.2361), and min_k Q(k) grows like u^2. The proof of
    Theorem 5' applies verbatim with a = 2/5 (k* + rho is irrational; here ||k* + rho|| -> 1/sqrt5, since (5 -+ 2sqrt5)/sqrt5 = sqrt5 -+ 2).
    Hence: for all but finitely many odd m in the Fibonacci family of Theorem 1, m^2 is NOT of the form p + k(k+1)^4.
    UPGRADE (31 Dec 10:47 UTC, Lean-proved, `squared_fibonacci_family`): this holds for EVERY odd m >= 5, both branches.
    Explicitly, F(Y) - n_A^2 = Qt_A(Y) Ct_A(Y) with Qt_A = Y^2 + (2F^2 - G^2)Y + F^4 >= F^4 and
    Ct_A = Y^3 + (2 - 2FG - G^2)Y^2 + (2F^3G + F^2G^2 - 4FG - 2G^2 + 1)Y + (-F^6 + 2F^4 + 2F^3G - F^2 - 2FG - G^2);
    under Cassini Ct_A(F^2-2) = -(2F^2-1)G^2 < 0 and Ct_A(F^2-1) = F^3 G > 0, and Ct_A = (Y - c)S_c(Y) + Ct_A(c) with
    S_c >= 0 on Y >= 0 for c = F^2-2, F^2-1. Branch B: Qt_B = Y^2 + (F^2-2FG-G^2)Y + F^4,
    Ct_B = Y^3 + (F^2-G^2+2)Y^2 + (-F^4+F^2G^2+2F^2-2G^2+1)Y - (F^6+2F^3G+G^2), Ct_B(F^2-1) = -F^3(F+G),
    Ct_B(F^2) = 2F^4+2F^2+FG+1. So the real root of Ct lies in (F^2-2, F^2-1) resp. (F^2-1, F^2), and m^2 - F(k) =
    Qt(k)(-Ct(k)) is negative or a product of two factors >= 2.
    Brute check (every k): 8555625 = 2925^2 and 138864296025 = 372645^2 have no representation; neither do the even members.
(d) Scaling: Y(Y+c)^4 = c^5 F(Y/c), so its exotic fibres are c^5 m^2 (c = 3: 243, 2079016875 = 3^5 * 2925^2, ... all R = 0).
(f) General b (31 Dec ~11:15 UTC). The squaring link holds for every b: Y(Y+b)^4 at Y = X^2 equals (X(X^2+b)^2)^2, so every
    exotic fibre m of X(X^2+b)^2 gives the exotic fibre m^2 of Y(Y+b)^4. By Theorem 18 (a = 0, N = b) Y(Y+b)^4 therefore has
    infinitely many exotic fibres whenever b is a norm from Z[phi] (b = 1, 4, 5, 9, 11, -1, -4, ...). Forced-exception status for
    general b is the a = 2/5-type analysis of (c); proved here (Lean) only for b = 1.
(e) Degree-20 shape of König c): X^4(X^4+c)^4 = F_c(X^4) = (X^2(X^4+c)^2)^2. Its extra fibres are those of F_c (c^5 m^2,
    squares, hence also left-factor values of X^2) and the Sophie Germain fibres -4w^4 of the X^4 left factor (negative).
    Scan c = 1, -1, |n| <= 3*10^5: every other reducible fibre is a value of a left factor. So the degree-20 shape adds no new
    positive source, and Theorem 12 is complete: the only infinite source of positive non-value algebraic exceptions is the
    quintic family X(X^2 + 5aX + b)^2 with a, b rational (b - 5a^2 = y^2 - 5x^2), through any left/right composition.

## Theorem 14 (sign principle: why the quintic and only the quintic)
Setting. An extra Siegel function phi of König's Cor. 1.2 is a rational function over Q with exactly two poles, real and
conjugate (x0 +- sqrt d), each of the same order e; König (proof of Thm 4.2, Cases Ib/IIc: "deg(psi2) = 2e with e in {5, 8}",
"the only possible pole orders for such functions are 5 and 8") shows e = 5 (the quintic) or e = 8 (the octics).
Integral values of phi of large size occur only at y close to a pole (Siegel; phi is bounded away from its poles).
Near a pole, phi(y) ~ c (y - y0)^(-e).
 (i) e even (octics): phi has the sign of c on BOTH sides of the pole, so large integral values all have one sign.
     König's octic families have c < 0 at both poles (Props 9, 11: g = -Y^2 o ... and gamma2(+-sqrt2) > 0), so their
     positive fibres are bounded; after mu(t) = lambda t + mu with lambda > 0 this stays true.
 (ii) e = 5 (odd): phi changes sign across each pole. Integral points approach a pole of Q(sqrt5) from both sides (the
     Pell orbit), so phi takes arbitrarily large integral values of BOTH signs. Concretely, for a = 0, b = 1:
     n ~ -u^5 (11 + 5 sqrt5)/2 on one branch and n ~ +u^5 (5 sqrt5 - 11)/2 on the other, so positive fibres arise from
     u < 0 on the first and u > 0 on the second (data: u = 41 and u = -103 both give positive odd fibres of k(k+1)^4).
 Hence: an f in Z[X] with positive leading coefficient has infinitely many positive exotic fibres iff it has a left
 factor mu o X(X^2+5aX+b)^2 with a non-empty integral Pell orbit; and by Theorem 5' almost all of them are exceptions.
 The odd pole order 5 is the structural reason the phenomenon exists; the golden ratio enters because the poles lie in Q(sqrt5).
 Status: (i)-(ii) rigorous given König's classification and the explicit families; "integral points approach from both
 sides" holds because (s, v) -> (s, -v) maps solutions of s^2 - 5v^2 = 4(b - 5a^2), v = u - 3a, to solutions, so every
 orbit has members with u -> +infinity and u -> -infinity.

## Lemma 15 (parity of the exotic fibres)
For f = X(X^2 + 5aX + b)^2 with a, b integers, reduce mod 2:
 - a even, b odd: f - 1 = X(X^2+1)^2 - 1 = X^5 + X + 1 = (X^2+X+1)(X^3+X^2+1) over F_2: odd n can split 2+3.
 - a even, b even: f - 1 = X^5 + 1 = (X+1)(X^4+X^3+X^2+X+1), quartic irreducible over F_2: no 2+3 split, so every exotic n is EVEN.
 - a odd, b even: f - 1 = X^5 + X^3 + 1, irreducible over F_2: every exotic n is EVEN.
 - a odd, b odd: f - 1 = X^5 + X^3 + X + 1 = (X+1)(X^4+X^3+1), quartic irreducible over F_2: every exotic n is EVEN.
(A 2+3 split over Z reduces to a 2+3 split mod 2, since both factors are monic.)
So odd exotic fibres need a even and b odd (matches the catalogue). When a is odd and b is odd, f(k) = k (mod 2) takes odd
values, so EVEN n are an open class and the even exotic fibres are genuine forced exceptions there. Example f = k(k^2+5k+1)^2
(b - 5a^2 = -4 = 1 - 5): exotic fibres 720, 3136, 26460, 832320, 1706256, 120813660, 158008144 all have R = 0 (every k,
gmpy2), and no prime blocks them (f mod 3 takes 0 and 1). Same for (a,b) = (1,9): 108, 400, 3600, 71148, ...; (3,41):
4800, 105300, 433200, ...; (1,-11): 9900, 164268, ... (its first member 108 has R = 1). When a is odd and b even, f is always
even and the even fibres fall inside the parity block (the a = 1, b = 6 case).

## Theorem 16 (explicit EVEN forced exceptions: prime + k(k^2+5k+1)^2) [Lean-proved, `even_family`]
Let f(k) = k(k^2+5k+1)^2 (a = b = 1; f(k) = k mod 2 takes both parities, so nothing blocks even n). For j >= 2 put
F = F_{2j}, H = F_{2j+1}, H' = F_{2j-1}, and
   n_P(j) = 4(2F+1)^2 (2F^3 + 3F^2 - 5FH + 6F - 2H + 2),    n_N(j) = 4(2F+1)^2 (2F^3 + 3F^2 + 5FH' + 6F + 2H' + 2).
Then neither n_P(j) nor n_N(j) is p + f(k) with p prime, k >= 0.
Values: n_P = 3136, 832320, 120813660, 15647867136, 1960009356544, ...; n_N = 26460, 1706256, 158008144, 17327022300,
2037678541200, ... (these are exactly the orbit members found in the Lemma 15 scan, all with R = 0 by brute force).
Proof. The Pell orbit of Theorem 3 for (a, b) = (1, 1) has w = (2F_{2j}+1)^2 and u = 2F_{2j+1} + 3 (branch P) or
u = 3 - 2F_{2j-1} (branch N) (found from the scan: sqrt(w) - 1 = 2F_{2j}, u - 3 = +-2F_{odd}). Then f(X) - n = Q(X)C(X) with
  P: Q = X^2 + (2H+3)X + (2F+1)^2,  C = X^3 + (7-2H)X^2 + (4FH-4F-8H+9)X + (-8F^3-12F^2+20FH-24F+8H-8);
  N: Q = X^2 + (3-2H')X + (2F+1)^2, C = X^3 + (7+2H')X^2 + (-4FH'-4F+8H'+9)X + (-8F^3-12F^2-20FH'-24F-8H'-8);
both identities hold modulo Cassini (H^2 - HF - F^2 = 1, resp. H'^2 + FH' - F^2 = 1) with multiplier -4X(2FX+10F-X^2-4X+4).
Q >= 2 on k >= 0. The real root of C lies in (2F-3, 2F-2) (P) resp. (2F-1, 2F) (N):
  P: C = (X-(2F-3))S0 + (-28F^2+16FH-24F+14H+1),  C = (X-(2F-2))S1 + (-16F^2+12FH-30F+16H-6),
  N: C = (X-(2F-1))S0 + (-4F^2-8FH'-24F-14H'-11), C = (X-2F)S1 + (8F^2-4FH'-6F-8H'-8),
with quadratics S0, S1 >= 0 on X >= 0; the constants have the right signs because 4F/3 < H < 7F/4 and H' <= F-1.
So for k at or left of the root C(k) <= -2 and n - f(k) = Q(k)(-C(k)) is composite; to the right n - f(k) < 0. []
Remark. This is the parity-complementary partner of Theorem 1: Lemma 15 forces exotic fibres to be even when a is odd,
and here the even class is open, so these are genuine forced exceptions (no congruence or parity obstruction).

## Theorem 18 (which quintics carry exotic fibres: a norm criterion)
Let a, b be integers with N = b - 5a^2 != 0 and f = X(X^2 + 5aX + b)^2. Then f has infinitely many exotic fibres
(n with f(X) - n = quadratic x cubic over Z) iff N is a norm from Z[phi], phi = (1+sqrt5)/2, i.e. iff every prime
p = 2, 3 (mod 5) (2 included) divides N to an EVEN power. Otherwise f has none.
Proof. By Theorem 3 the exotic fibres correspond to integer solutions of s^2 - 5y^2 = 4N, y = u - 3a, with w integral.
(1) x^2 - 5y^2 = 4N forces x = y (mod 2), so (x + y sqrt5)/2 lies in Z[phi] and has norm N; conversely every element
of Z[phi] of norm N gives such (x, y). Z[phi] is a PID with a unit of norm -1, so N is a norm iff each inert prime
(p = +-2 mod 5) occurs to an even power (split primes and 5 are norms of primes; -1 is a norm).
(2) Integrality of w: the numerator 25a^2 - 20au + 2b + 3u^2 + e(u-5a)s is = (a+u)(1+s) (mod 2), and s = u + a (mod 2)
by (1), so it is = (a+u)(1+a+u) = 0 (mod 2). So EVERY solution gives an integral factorization.
(3) A solution generates the orbit (x + y sqrt5)/2 * phi^{2t}, infinite, with |u| -> infinity on both signs (Theorem 14),
giving infinitely many distinct n (|n| ~ |u|^5). f has prime degree 5, so it is indecomposable and its only left factor
is f itself; the non-exotic reducible fibres are the values f(r), and König's Cor. 1.2(b) separates the Siegel family from
them, so all but finitely many orbit fibres are not values. []
LEAN (31 Dec ~11:10 UTC, lean/Pell.lean): `pell_gives_factorization` proves steps (1)-(2): every integer solution of
x^2 - 5y^2 = 4(b - 5a^2) gives integers u = y + 3a, w, p, q, n with X(X^2+5aX+b)^2 - n = (X^2+uX+w)(X^3+(10a-u)X^2+pX+q)
(explicitly x = y + 2t, w = -4a^2 - 2at - 2ay + b + ty + 2y^2); `pell_parity` (x = y mod 2) and `pell_step` (the unit
phi^2 maps (y+2t, y) to (4y+3t, 2y+t)). Sorry-free, standard axioms. The "only if" half is Theorem 3's coefficient comparison.
Check: all 324 pairs a in [0,3], b in [-40,40], |u| <= 3000: the criterion predicts the existence of non-value exotic
fibres exactly, except the 3 degenerate pairs N = 0 (b = 5a^2), excluded in the statement.
Consequences. (i) Integers represented by x^2 + xy - y^2 have density zero (Landau-Bernays: ~ C X / sqrt(log X)), so for
almost all (a, b) the quintic has no exotic fibres at all; the phenomenon is rare but infinite in extent.
(ii) Combined with Theorem 5' and Lemma 15: p + k(k^2+5ak+b)^2 has infinitely many forced exceptions iff N is a norm;
they are odd when a is even and b odd (open class), even when a and b are odd (open class, Theorem 16 for (1,1)).
(iii) Examples: N = 1 (b = 5a^2 + 1: a = 0, b = 1 is Theorem 1), N = -4 = 1 - 5 (a = b = 1), N = 4, 5, 9, 11, -1, -5, -11, ...;
no exotic fibres when N = 2, 3, 6, 7, 8, 12, 13, ... (e.g. k(k^2+2)^2, k(k^2+3)^2, k(k^2+5k+7)^2).

## Corollary 18.1 (relation to König; CORRECTED 31 Dec ~11:20 UTC after reading his Sec. 7 in full)
König (2611.02434, after Cor. 1.2) leaves open "when precisely the associated Siegel functions have infinitely many integral
values", but adds that they have infinitely many rational values of bounded denominator, that one integral value gives
infinitely many, and in Remark 7.3 shows for the octic family of his Thm 7.2 with a, b, c in Z that the convergents of sqrt2
give integral values, "analogously for the other families". His existence condition for the quintic's Siegel function is
exactly that b - 5a^2 is a norm from Q(sqrt5), which for integral a, b is our Theorem 18 condition. So Theorem 18 is NOT a
new answer to his question: it is the explicit integral form of what his footnote and Remark 7.3 already indicate.
What is ours: the explicit parametrization with integrality (Theorem 3, Lean), the exact orbit count r(N) log X/(5 log phi)
(Theorem 19), uniqueness of the 2+3 split for non-values, and everything about primes (Theorems 1, 5', 13, 16, 17, 20).

## Theorem 20 (effective version of Theorem 5' for 99 quintics; computer-assisted, exact arithmetic)
For every a in {0,1,2,3} and every b in [-40, 40] with N = b - 5a^2 a nonzero norm from Z[phi] (99 pairs), EVERY positive
exotic fibre n of f = X(X^2+5aX+b)^2 is a forced exception (not p + f(k) for any integer k), except these 12, which are
represented (a, b, n, number of representations): (0,-20,512,2), (0,-20,288,1), (0,-11,100,1), (0,-5,9,1), (0,-1,3,2),
(0,4,32,1), (1,-39,1296,1), (1,-31,320,1), (1,-11,108,1), (2,-25,169,1), (2,-21,363,1), (2,-16,1600,1).
Proof (computer-assisted; method in data/README_effective.txt). A member (u, s) is CERTIFIED if 4w - u^2 >= 8 (so Q >= 2 on R),
and some integer c has C(c) <= -2, C(c+1) >= 1, and both quotients (C(X) - C(c'))/(X - c'), c' = c, c+1, are nonnegative on R
(discriminant <= 0). Then for k <= c, C(k) <= C(c) <= -2 and n - f(k) = Q(k)(-C(k)) is a product of two integers >= 2; for
k >= c+1, C(k) >= 1 and n - f(k) < 0. (This is the Lean template of Theorems 1, 13, 16.)
(1) All positive members with 55 < |u| <= 10^14 are certified by exact integer checks.
(2) Tail: on each of the branches (sign s, sign u) carrying positive n, c = k* + d with a constant offset d, so each certificate
condition is a polynomial P(u, s) = A(u) + s B(u) (after s^2 -> 5(u-3a)^2 + 4N). Any sign change of P along the branch for real
u forces a real root of A^2 - (5(u-3a)^2+4N) B^2; exact Sturm counts show none with |u| > 300 on any branch. So every
condition keeps the sign it has at the certified members with |u| > 1000, for ALL |u| > 300: every member beyond is certified.
(3) The 122 uncertified members (|u| <= 55) were tested by brute force: 110 have R(n) = 0, the 12 above are represented. []
So Theorem 5' is now fully effective for these 99 quintics, and the exceptional sets are completely determined.
EXTENSION (31 Dec ~11:11 UTC): same method for a in {0,...,10}, b in [-200, 200], N a nonzero norm: 1069 pairs. All positive
members with T < |u| <= 10^14 certified (T = max(300, 40(a+1) + 12 sqrt|N| + 50)); the tail polynomials have no real root with
|u| > 4051 (exact interval isolation; Sturm count 0 beyond 10^13), every branch has certified members in (10^13, 10^14]; members
with |u| <= T brute-forced. Result: every positive exotic fibre of all 1069 quintics is a forced exception except 39 represented
ones, the largest n = 330625 (a = 4, b = -21, u = 45); others include 16928, 18432, 19881, 28125, 32768, 36992, 41472, 64009, 124416.
Runs: run_2tzrj3n4wepppc9h60ad3rgy3n, run_z49tj1ws1fvanzr9jh1659v60h (claude-science work folder).
Note that all 12 represented fibres are small (n <= 1600) and come from the first orbit members.
Count convention: the 12 and 39 above allow k in Z (negative k too). For the natural problem (k >= 0) the 1069 quintics have
only 17 represented exotic fibres: 3, 32, 108, 363, 1296, 1600, 2187, 2601, 3888, 6561, 7803, 9747, 19881, 32768, 41472, 64009, 330625.

## Lemma 25 (anatomy of the represented exotic fibres; run_3cmjsyketw3qzczh8j3w3m707f)
Each of the 19 representations n = p + f(k), k >= 0, of the 17 fibres above uses a unit cofactor: Q(k) = 1 (9 times), Q(k) = -1 (6),
or C(k) = -1 (4). (Trivially necessary, since n - f(k) = Q(k)(-C(k)).) The Q-units come from four small quadratics only:
X^2 - X + 1 (u = -1, 4w - u^2 = 3; n = 3, 108, 363, 3888, 7803, all at k = 1), X^2 - 7X + 9 (Q(2) = Q(5) = -1; n = 1296, 2601, 6561, 19881),
X^2 - 9X + 9 (Q(1) = 1; n = 2187, 9747) and X^2 - 16X + 16 (Q(1) = 1; n = 32768). The C-units occur at the root of C itself
(n = 32, 1600, 64009, 330625, with p = Q(k) = 7, 13, 61, 953). So the finite exceptions to Theorem 5' are exactly "a unit value of
a small cofactor at a small k"; once 4w - u^2 >= 8 and the root of C stays off the integers by more than the Theorem 5' margin,
no representation is possible. This is why every represented fibre is among the first orbit members.


## Theorem 19 (counting law for the forced exceptions)
For integers a, b with N = b - 5a^2 != 0, let E(X) be the number of positive exotic, non-value fibres n <= X of
f = X(X^2+5aX+b)^2 (by Theorem 5', all but O(1) of them are exceptions to n = p + f(k)). Then
     E(X) = r(N) * log X / (5 log phi) + O(1),   1/(5 log phi) = 0.41562...,
where r(N) = number of ideals of Z[phi] of norm |N| (multiplicative: r(5^e) = 1, r(p^e) = e+1 for p = +-1 mod 5,
r(p^e) = 1 or 0 for p = +-2 mod 5 as e is even or odd).
Proof. Count factorizations, i.e. solutions (s, y) of s^2 - 5y^2 = 4N taken with e = +1 (e = -1 with s gives the same
factorization as e = +1 with -s, and distinct (s, y) give distinct (u, w), since w is affine in s with slope (u-5a)/2 != 0
for u != 5a).
(1) Classes. alpha = (s + y sqrt5)/2 ranges over elements of norm N. Each of the r(N) ideals of norm |N| is principal; its
generators are +-phi^k alpha_0 with norm (-1)^k N(alpha_0), so those of norm N form exactly two classes +-alpha_0 phi^{2t}.
(2) Ends. Write alpha phi^{2t} = (s_t + y_t sqrt5)/2. As t -> +inf, s_t ~ sqrt5 y_t with sign(y_t) = sign(c), c = alpha's
real embedding coefficient; as t -> -inf the conjugate dominates, s_t ~ -sqrt5 y_t with sign(y_t) = -sign(c'), c' the conjugate.
So the four ends of the two classes +-alpha phi^{2t} realize (sigma, sign y) = (+, +), (+, -), (-, +), (-, -) exactly once each,
where sigma = sign(s y).
(3) Sign of n. w, p, q are quadratic in (u, s) and n = -q w is quintic; its leading part depends only on sigma:
n = kappa(sigma) u^5 (1 + O(1/u)) with kappa(+) and kappa(-) nonzero (for a = 0, b = 1: -(11 + 5 sqrt5)/2 and
(5 sqrt5 - 11)/2; the leading part is independent of a, b by homogeneity). Hence for each sigma exactly one sign of u gives
n > 0: exactly two of the four ends are positive.
(4) Rate. Along an end |u| ~ C phi^{2|t|}, so n ~ C' phi^{10|t|} and the end contributes log X / (10 log phi) + O(1) fibres
up to X. Two positive ends per ideal give r(N) log X / (5 log phi) + O(1) factorizations with 0 < n <= X.
(5) Values and coincidences. If a non-value n had two different 2+3 factorizations with quadratics Q1 != Q2, then either
some Qi is reducible (a rational, hence integer, root of the monic f - n: n is a value) or Q1, Q2 are distinct irreducibles,
hence coprime, and Q1 Q2 | f - n leaves a linear factor (again a value). So non-value n have a unique 2+3 factorization,
and the count of factorizations equals the count of n up to the values. Only finitely many orbit fibres are values: a value
n = f(r) in the orbit means Q(r)C(r) = 0, impossible once |u| is large, since Theorem 5' gives |Q(k)|, |C(k)| >= 2 at every
integer k for |u| >= u1. []
Check: orbit generation, positive non-value fibres in (10^20, 10^40], 14 pairs (a, b): count * 5 log(phi) / log(10^20) =
1.045 (N = 1, -4, 5, 9; r = 1), 0.940 (N = 4, -1; r = 1), 1.88-2.09 (N = 11, 19, 29, 31, -11; r = 2), 2.93 (N = 121; r = 3).
Integer counts fluctuate by +-1 at the window ends. For k(k^2+1)^2 this is the 0.42 log X of the Fibonacci family.
Consequence. Unlike the value-type candidates (n = f(r): about X^{1/5} of them up to X, one per r), the exotic exceptions are
logarithmically rare, which is why they are invisible in small tables and appear first at 2925, 372645, 5582918825.

## Proposition 21 (the function-field contrast: why Z is special)
Over F_q[T] (q odd, 5 not dividing q), take a, b in F_q[T], N = b - 5a^2 != 0, f = X(X^2+5aX+b)^2. The coefficient comparison
of Theorem 3 is characteristic-free (only 2 is inverted), so 2+3 factorizations of f - n correspond to solutions
(s, y) in F_q[T]^2 of s^2 - 5y^2 = 4N. If 5 = r^2 in F_q, then (s - ry)(s + ry) = 4N, and s - ry = cD with D | N monic and
c in F_q^*: finitely many choices. If 5 is not a square, s - y sqrt5 lies in F_{q^2}[T] with norm 4N; it is c D with D a
monic divisor of N in F_{q^2}[T] and c in F_{q^2}^*: again finitely many. So f has only FINITELY many exotic fibres over
F_q[T]. The infinite families over Z exist because Z[phi] has the infinite unit group <-1, phi>; over F_q[T] the units
of F_q[T][sqrt5] are constants. (The same contrast as Pell's equation over Z versus over F_q[T] with constant discriminant.)
Consequence: in the F_q[T] analogue of prime + polynomial, exotic exceptions are finite in number for each quintic; the
golden-ratio families are an arithmetic feature of Z.

## What this adds to J.S.'s sorting theorem (polynomial side, summary)
For S = f(Z>=0), f in Z[X]: every n with a structural obstruction falls in exactly one of three classes (Theorem 17):
 (P) one prime q divides n - f(k) for all k (Theorem 2(b) of the note: no coverings);
 (V) n is a value of a left factor of f (classical; for f = k^2 the squares, for k^3 the cubes, A356295);
 (E) n is an exotic fibre: f - n = quadratic x cubic. Infinitely many positive (E) exist iff f has a left factor
     mu o X(X^2+5aX+b)^2 with b - 5a^2 a norm from Z[phi] (Theorems 12, 14, 18), and then about r(N) log X / (5 log phi)
     of them lie below X (Theorem 19), all but finitely many being forced exceptions (Theorems 5', 20; Lean for 3 orbits).
For S = {2^k} the note's covering class exists and mixes with algebra (FFK 2008); for polynomials it cannot (Theorem 17).

## Theorem 22 (an a != 0 family in closed form; Lean-proved, lean/A2.lean `a2_family`)
f(k) = k(k+3)^2(k+7)^2 = k(k^2+10k+21)^2 (a = 2, b = 21, N = 1). With F = F_{2j}, H = F_{2j+1}:
  n1(j) = (F+4)^2 (F+2H-2)(F^2+FH+4H+5),  j >= 2:  26411, 1036800, 70470000, 6658843191, 735466227200, ...
  n2(j) = (F-4)^2 (2H-3F-2)(2F^2-FH-4F+4H+5), j >= 4: 195075, 37079856, 5193843200, 668455715175, ...
are never p + f(k). Branch 1: u = 6 - F, Q = X^2 + (6-F)X + F^2+FH+4H+5, cubic root in (H-1, H) with
C(H-1) = F^2 - 2FH - 6F + H - 1 < 0 < C(H) = 4F^2 + 2FH + F + 22H + 42 (mod Cassini).
Branch 2: u = F + 6, Q = X^2 + (F+6)X + 2F^2-FH-4F+4H+5, root at H - F - 6 + 0.76..., C(H-F-6) = -36F^2 + 22FH + 25F - 14H - 6,
C(H-F-5) = -29F^2 + 18FH + 37F - 23H - 13; the signs need 1.615 F < H < 1.62 F, which Cassini gives for F >= 21.
This is the golden-ratio offset law of Theorem 5' (||2 phi|| = 0.236) made explicit: the root's fractional part tends to a
constant (0.764 = 1 - 0.236 on branch 2), never to an integer. The odd members (26411, 6658843191, 195075, 668455715175)
are exactly the R = 0 fibres found in the Theorem 5' brute check.

## Observation 23 (split polynomials k(k+c)^2(k+d)^2; computed 11:20 UTC, |u| <= 2e5)
For f = k(k+c)^2(k+d)^2 (5a = c+d, b = cd), positive non-value exotic fibres exist for every pair tried, but most are
killed by a single prime (k(k+1)(k+2) is even, etc.). After removing every n with a one-prime block (primes < 60), forced
exotic exceptions remain only when c+d is even and cd odd (the parity rule of Thm B):
  (1,1) = Thm 13: 8555625, 138864296025, ...
  (1,3) k(k+1)^2(k+3)^2: 405, 11991572775, 187511901301725, ...  (R = 0 checked for the first two)
  (3,5) k(k+3)^2(k+5)^2: 81, 4375, 136353375, 82199735625, 2429106793113, ... (R = 0 checked for all five)
  (3,7) = Thm 22.
Pairs (1,2),(2,3),(1,4),(2,5),(3,4),(1,5),(0,1),(2,7),(1,6): every positive exotic fibre is already blocked by one prime.
So a split quintic gives "honest" exotic exceptions exactly in the parity class predicted by Theorem B; the Lean template of
Theorem 22 applies verbatim to (1,3) and (3,5) (not formalized).

## Theorem 24 (split quintics: no represented exotic fibre; computer-assisted, exact, |u| <= 10^40)
For all 21 polynomials f = k(k+c)^2(k+d)^2 with c <= d odd, c, d <= 11 (A = c+d, B = cd, so 5 | A only for (1,9),(3,7),(5,5),(9,11)):
every positive exotic fibre n (not a value of f) with |u| <= 10^40 is a forced exception, i.e. never p + f(k).
Method (claude-science run run_bvnr1je1dws5bzjjrceq8bzrf1): orbits from all seeds |u| <= 2*10^4 of (5(u-A)+2A)^2 - 5s^2 = 4A^2 - 20B,
moved by the unit 161 + 72 sqrt5 (it preserves the class mod 5); for each fibre the certificate of Theorem 20 step 2
(4w - u^2 >= 8; C has one real root; c with C(c) <= -2, C(c+1) >= 1; both depressed quadratics have discriminant <= 0),
all in exact integers. Fibres per polynomial 94-378, 4100 in all; uncertified: 13 small ones (n <= 7203), all with R(n) = 0 by brute force.
So, up to 10^40 in u (n up to about 10^200), the exceptional sets are: 1, 405, 576, 3920 (two), 243, 81, 6400, 1875, 625, 7203,
plus the certified orbit members. Beyond 10^40, Theorem 5' (with a = A/5, as noted under Theorem 13) gives all but finitely many,
non-effectively; the Theorem 20 Sturm tail argument would make it effective and was not run here.
EXTENSION (run_9e66mtrq4x471h010saz6s9w6x, ~11:25 UTC): all 527 split quintics k(k+c)^2(k+d)^2 with 0 <= c <= d <= 31
(any parity), |u| <= 10^30: 84,255 positive non-value exotic fibres, 103 uncertified (brute-forced). The ONLY represented one is
n = 2 = 2 + f(0) for c = 0, d = 1. So split quintics have essentially no represented exotic fibres at all (for c, d not both odd
most fibres are also blocked by a single prime, but even those are not represented).
FURTHER (run_0xx405mzvwgwzbyd9kkfwtecyp): all 3320 split quintics with 0 <= c <= d <= 80, |u| <= 10^20 (seeds |u| <= 1500 + 40d):
415,353 positive non-value exotic fibres, 324 uncertified and brute-forced; again the ONLY represented one is n = 2 (c = 0, d = 1).
THIRD CHECK via Theorem 27 (runs run_a1qtzt9w26yyjxzjy0jspq2pvm, run_2hyp7g5bz9yfgwbr3krsd4dqnp): all parameters |x|,|y|,|z|,|v| <= 45 with
0 <= c <= d and n > 0: 2,266,910 distinct non-value fibres (d up to 5985, n up to about 5e16 among uncertified ones); 9267 uncertified,
all brute-forced (k up to 1444). Only represented fibre: n = 2.
CONJECTURE 24.1: for every split quintic k(k+c)^2(k+d)^2 (0 <= c <= d, d >= 1) no exotic fibre n > 2 is p + f(k), k >= 0.
Remark 24.2 (NEAR-MISSES: Conjecture 24.1 is in doubt; run_wps36hn9mvnjajpwn6fwf5j4jb). In the Theorem 27 family the cubic factor DOES take
the value -1 at an admissible k (k >= 0, f(k) < n): among the 2.27 million fibres with parameters <= 45 there are 4 such cases,
(c, d, n, k, Q(k)) = (6, 45, 89443926, 23, 1894), (0, 56, 1101463552, 47, 5345), (9, 92, 2847768300, 47, 7468),
(141, 155, 463163274721, 108, 180469). Then n - f(k) = Q(k), and n is represented iff Q(k) is prime. Here Q(k) is even (forced by
parity) in two cases and composite by chance (5345 = 5 x 1069; 180469 composite) in the other two. No local obstruction exists:
C and Q take both values +-1 modulo 2, 3, 4, 5, 7, 8, 9, 16 (run_xew6dqma0y4yr8sb06525syva3). Heuristic: f is weighted-homogeneous
(weights k: 2, x, y, z, v: 1), C has weight 6, and there are about B^4 parameter tuples of height B with a k-window of length
about B^-4 around the root, so unit values occur about once per dyadic range of B, and a counterexample needs the other factor
to be prime (probability about 2/log Q in the honest parity classes). The expected number of counterexamples up to height B
therefore grows like log log B: Conjecture 24.1 is probably FALSE, with extremely sparse counterexamples. TARGETED SEARCH (runs run_8wacevmbyk91frb1ps9ses25w4, run_8qyqrbkfq04bq9z150xwsev1dw, run_0qrbwn3km6fyezkw4bzhwsnces, run_9wzyv2v0sy876vv0zepaghkpfq):
all parameter tuples with max(|x|,|y|,|z|,v) in 46..75 (16.6 million fibre instances): the ONLY unit value of C or Q at an
admissible k is again (c, d) = (0, 56) (another parametrization of the same fibre). So unit values are much rarer than the naive
count predicts. Theorem 28 shows why on one slice: there the unit equation is a Thue equation, with finitely many solutions.
Conjecture 24.1 stands, but the near-misses show it is not "structural": it can only hold because unit values are confined to
Thue-type curves and, on the few points found, the cofactor happens to be composite.
Contrast with Theorem 20 (integer a, 1069 pairs): there 39 small exotic fibres ARE represented. For split polynomials with odd
roots none is. Any representation n = p + f(k) of an exotic fibre needs |Q(k)| = 1 or |C(k)| = 1 at some k >= 0, and the
certificate excludes that from the smallest orbit members on; why odd c, d already exclude it at the very first members
(where Theorem 20's polynomials fail) is not explained. (Note f(k) is always even when c, d are odd.)

## Lemma 26 (discriminant of the quadratic factor; sympy-verified, run_v5775w7cne3e703tbpzqgd3npm)
For f = X(X^2 + AX + B)^2 (A = 5a) and an exotic fibre with parameters (u, s), t = u - A, s^2 = 5t^2 + 4At + 4B:
     4w - u^2 = (s - A)(s + 2t + A),     and     s^2 = (2t + A)^2 + t^2 - (A^2 - 4B).
For a split quintic, A^2 - 4B = (d - c)^2, so the Pell conic is (2t+A)^2 + t^2 - s^2 = (d-c)^2.
Consequences. (i) Q = X^2 + uX + w can take the value +-1 only if (s - A)(s + 2t + A) <= 4, i.e. only at the first orbit members;
(ii) among the 7364 positive non-value fibres of the 527 split quintics with |u| <= 3000, 4w - u^2 < 8 happens 3 times
(two of them are n = 1 and n = 2) and C(k) = +-1 at k >= 0 with f(k) < n happens once (n = 1). So for split quintics both
escape routes of Lemma 25 are closed from the start, which is the mechanism behind Conjecture 24.1. A proof of 24.1 needs:
C(k) != +-1 for k >= 0 on every positive orbit member (open in general; true for all 84,255 fibres checked).

## Theorem 27 (all exotic fibres of all split quintics in four parameters; identity Lean-checked, lean/Split.lean `split_param`)
Let f = X(X+c)^2(X+d)^2. For integers x, y, z, v put
     t = zv - xy,   c = xz - t,   d = yv - t,   u = vy - vz + xy + xz,
     n = (vz t)^2 * m,   m = -(v + x)(y + z).
Then f(X) - n = Q(X) C(X) with Q = X^2 + uX + (vz)^2 and an explicit monic cubic C (lean/Split.lean; `ring`).
Conversely, every exotic fibre of every split quintic with (t+c)(t+d) != 0 arises this way.
Proof of the converse. For f = X(X^2+AX+B)^2, A = c+d, B = cd, the exotic fibres are the (u, s) with s^2 = 5t^2 + 4At + 4B,
t = u - A (Theorem 3). For a split quintic this reads
     s^2 - t^2 = 4(t + c)(t + d),
so s = t (mod 2) and ((s - t)/2)((s + t)/2) = (t + c)(t + d). By the four-number lemma (ab = ce with ce != 0 gives
a = xy, b = zv, c = xz, e = yv: take x = gcd(a, c) with signs, then y = a/x, z = c/x, and y | ze forces y | e as gcd(y, z) = 1),
write (s - t)/2 = xy, (s + t)/2 = zv, t + c = xz, t + d = yv. Then t = zv - xy, s = zv + xy, and substituting into the
formulas of Theorem 3 gives w = (vz)^2 and n = -qw = (vz t)^2 * (-(v+x)(y+z)) (sympy, run_v2ss5ws1qncxzh2kkv94s4yndp). []
Consequences.
 (a) For a split quintic, n / m is a perfect square and the constant term w of Q is a perfect square, for EVERY exotic fibre.
     Example (Theorem 22, c = 3, d = 7): w = F^2 + FH + 4H + 5 = 49, 225, ... = (vz)^2, and 26411 = 7^2 * 7^2 * 11.
 (b) 4w - u^2 = -(v + x)(y + z)(vy - 3vz + xy + xz) = m (vy - 3vz + xy + xz)  (Lean `split_disc`).
 (c) At the roots of f: Q(-c) = -v(y+z)(xy - vz), C(-c) = -v z^2 (v+x)(xy - vz); Q(-d) = -z(v+x)(xy - vz),
     C(-d) = -v^2 z (y+z)(xy - vz). So n has the three factorizations w(-q) = Q(-c)(-C(-c)) = Q(-d)(-C(-d)), all visible
     in the parameters.
 (d) n is prime only if vz t = +-1 and m is prime (n = 2 for c = 0, d = 1 is the only such fibre seen in the checks).
We did not find this in König (who works with the Siegel function over Q, not with integral fibre values) or elsewhere: the integer
exotic fibres of split quintics form a 4-parameter POLYNOMIAL family, and the Pell orbits of Theorem 3 are its slices at fixed (c, d).
Remark 27.1 (why split quintics are special). For a general quintic X(X^2+AX+B)^2 the fibre equation reads
s^2 - t^2 = 4(t^2 + At + B). When X^2 + AX + B splits over Z the right side factors over Z and the four-number lemma gives a
polynomial family with 4 free parameters. When it is irreducible (e.g. k(k^2+1)^2: s^2 - t^2 = 4(t+i)(t-i)) the same lemma in
the ring of integers of Q(sqrt(A^2-4B)) forces a norm condition (the "imaginary part" of the product must be 1), which cuts the
family back to Pell orbits: Theorem 1's Fibonacci family is that orbit. So "many exotic fibres in a polynomial family" is a
split-quintic phenomenon.
Corollary 27.2 (a universal seed; sympy run_p8fsqy9986p61p4x9hkh6z3b7t). Parameters (x, y, z, v) = (1, c, 2c - d, 1) give, for EVERY c, d,
     X(X+c)^2(X+d)^2 - 2(d-c)^2 (d-2c)^2 (d-3c)  is divisible by  X^2 + 2cX + (d-2c)^2.
So for d not in {c, 2c, 3c}, n0 = 2(d-c)^2(d-2c)^2(d-3c) != 0 is a quadratic x cubic fibre of every split quintic (positive when d > 3c;
it may occasionally be a value of f, which we did not exclude in general): e.g. (0,1): 2, (1,4): 72,
(1,5): 576, (2,7): 450, (3,10): 1568. Hence every such split quintic has an integral reducible fibre and (Theorem 3) a whole Pell orbit of them.
(For c = 0, d = 1 this seed n0 = 2 = 2 + f(0) is the unique represented fibre found in all checks.)
It reduces Conjecture 24.1 to: for k >= 0 with f(k) < n, Q(k) and C(k) are never +-1, a question about values of explicit
polynomials in (x, y, z, v, k).

## Theorem 28 (2d^5 is never p + k^3(k+d)^2; [1 Jan: Thm 27 converse Lean-proved in lean/Converse.lean `split_converse`] Lean-proved modulo PARI's Thue solution, lean/Thue.lean `two_d5`)
For every integer d >= 2, n = 2d^5 is not p + k^3(k+d)^2 with p prime and k >= 0.
Proof. This is Corollary 27.2 with c = 0: X^3(X+d)^2 - 2d^5 = (X^2 + d^2)(X^3 + 2dX^2 - 2d^3). For k >= 0, Q(k) = k^2 + d^2 >= 4.
If C(k) >= 0 then n - f(k) <= 0. If C(k) <= -2, n - f(k) = Q(k)(-C(k)) is composite. If C(k) = -1, then (k, d) solves the Thue equation
     k^3 + 2k^2 d - 2d^3 = -1,
whose complete integer solution set (PARI/GP 2.x, thue(thueinit(x^3+2x^2-2, 1), -1), flag 1 = unconditional; run_cekfx206y7y4h87mj25wyfr06k) is
(-1,-1), (-1,0), (-1,1), (47,56). The only one with k >= 0, d >= 2 is (47, 56), where Q(47) = 47^2 + 56^2 = 5345 = 5 * 1069. []
Remarks. (i) For odd d, f(k) is always even and n is even, so the prime 2 blocks every representation except n - f(k) = 2; for EVEN d the class is
open (f(k) is odd at odd k) and 2d^5 is an honest forced exception: 2 * 2^5 = 64, 2 * 4^5 = 2048, 2 * 6^5 = 15552, ...
(ii) d = 56 is a genuine near-miss: n = 2 * 56^5 = 1101463552 and k = 47 give n - f(47) = 5345, which fails to be prime only by
the factor 5. The Thue solution (47, 56) is sporadic (the only nontrivial one).
(iii) The Lean file proves the theorem from the hypothesis "the Thue solutions with k >= 0, d >= 1 are only (47, 56)"
(Thue solving is not in Mathlib); axioms propext/choice/Quot.sound.

## Theorem 29 (whole rays of forced exceptions via Thue; PARI run_0nb5f4tv9723m6v5jj0e2tgbby)
Let r >= 0, s >= 1 be coprime with s > 3r. For g >= 1 put c = rg, d = sg and
     n(g) = 2 g^5 (s - r)^2 (s - 2r)^2 (s - 3r)   (the seed of Corollary 27.2 on the ray c : d = r : s).
Then f - n(g) = Q C with Q = X^2 + 2cX + (d - 2c)^2 and C = X^3 + 2sgX^2 + (4rs - 3r^2)g^2 X + (6r^3 - 14r^2 s + 10rs^2 - 2s^3)g^3,
a BINARY cubic form in (X, g). For k >= 0, Q(k) >= (s - 2r)^2 g^2 >= 2 unless (r, s, g) = (0, 1, 1). As in Theorem 28, n(g) = p + f(k)
forces C(k) = -1, a Thue equation C(k, g) = -1 with finitely many solutions. Solving all of them (PARI thue, unconditional) for the
56 coprime pairs with r <= 6, s <= 24, s > 3r (all forms irreducible), the solutions with k >= 0, g >= 1, f(k) < n(g) are exactly:
     (r, s) = (0, 1): g = 56, k = 47, Q = 5345 = 5 x 1069;     (r, s) = (2, 15): g = 3 (c = 6, d = 45), k = 23, Q = 1894 (even).
Neither Q is prime. Hence, for each of these 56 rays, EVERY n(g) (g >= 1; g >= 2 on the ray (0,1)) is never p + k(k+rg)^2(k+sg)^2.
For g even, c and d are even, f(k) is odd at odd k, so n(g) lies in an open residue class: infinitely many honest forced exceptions on
every ray, proved unconditionally (Baker's method inside PARI's thue). Both near-misses found by the blind search of Remark 24.2 at
(c, d) = (0, 56) and (6, 45) are exactly these two Thue solutions.
This explains the "Conjecture 24.1 data": on each homogeneous slice the unit equation is a Thue equation, so unit values are finite
per slice, and the few that exist happened to give composite cofactors.

## Theorem 30 (every exotic fibre spawns a ray; each ray is a Thue problem)
Let f = X(X+c)^2(X+d)^2 and let n be an exotic fibre: f - n = Q C, Q = X^2 + uX + w, C = X^3 + a2 X^2 + a1 X + a0. For every g >= 1,
     f_g(X) := X(X+gc)^2(X+gd)^2,    f_g(X) - g^5 n = (X^2 + g u X + g^2 w)(X^3 + g a2 X^2 + g^2 a1 X + g^3 a0)
(substitute X -> X/g and multiply by g^5). So g^5 n is an exotic fibre of f_g. If Q is positive definite (4w > u^2) then
Q_g(k) = k^2 + guk + g^2 w >= g^2 (4w - u^2)/4, so Q_g(k) >= 2 once g^2 (4w - u^2) > 4 (a definite binary form takes the value 1
only finitely often anyway), and apart from those finitely many cases g^5 n = p + f_g(k) with k >= 0 forces the
THUE equation  k^3 + a2 k^2 g + a1 k g^2 + a0 g^3 = -1  (when C is irreducible over Q). Hence each ray {(gc, gd, g^5 n) : g >= 1}
contains only finitely many represented members, and they can be listed by solving one Thue equation.
Computation (PARI thue, flag 1 = unconditional): all 9069 primitive fibres (gcd(c, d) = 1) with Theorem 27 parameters up to 14
(1496 smallest done in run_jpdc5v5gx6mkvrb12wj21np86w) and the larger sweep below. Unit solutions found: only (c, d, n, g, k) =
(1, 1, 1, 1, 0) (trivial), (0, 1, 2, 56, 47) and (2, 15, 368082, 3, 23), the two near-misses of Theorems 28-29; no prime cofactor.
So Conjecture 24.1 reduces, ray by ray, to a finite check, and the rays checked so far have no counterexample.
Larger sweep (run_f7vw4jmpw43beet4faqvgkmqf6): of the 90,055 primitive fibres with parameters up to 25, 5985 irreducible rays were
solved before the 40-minute cap, with NO admissible unit solution. 30 fibres had a REDUCIBLE cubic factor (e.g. (c, d, n) =
(11, 18, 2624400), (13, 87, 917632800)): then f - n splits into three factors, C = L * Q2, and C(k) = -1 needs L(k) = +-1 and
Q2(k) = -+1 at once, a finite problem not handled here.
Lean (lean/Ray.lean): `split_ray` (the scaled factorization for the whole Theorem 27 family, by `ring`) and `ray_template`
(a factorization with Q >= 2 forces C(k) = -1 and p = Q(k)), so each ray result is Lean-proved modulo its PARI Thue list.

## Theorem 31 (rays through the Fibonacci family: p + k(k^2 + g^2)^2; PARI run_t6hhd6gqf0e01mqpzm5jqdebn3)
Theorem 30's scaling works for every quintic: if f - n = QC for f = X(X^2+AX+B)^2, then X(X^2+gAX+g^2B)^2 - g^5 n = Q_g C_g.
For the ten Fibonacci fibres of Theorem 1 with m = 5, 7, 9, 11, 13 (n = 2925, 3200, 367744, 372645, ..., 686727674009) the Thue
equations C_g(k) = -1 have NO solution with k >= 0, g >= 1, f_g(k) < g^5 n, and 4w - u^2 >= 91 makes Q_g >= 2. Hence
     for every g >= 1, g^5 * n is never p + k(k^2 + g^2)^2   (each of the ten n; brute force agrees for g = 2..6).
Extended (run_avvnvy9943pedkvgwt6x86207e): also both fibres for m = 15 (84459262837300, 84459770381700) and the first for m = 17
(10387817359190901): no admissible Thue solution, so the statement holds for these 13 fibres. (Larger m: PARI's Thue step slows
sharply; the second m = 17 fibre took over 4 minutes and was not finished in this run.)
E.g. 32 * 2925 = 93600 is never p + k(k^2+4)^2, and 243 * 372645 is never p + k(k^2+9)^2. This is a two-parameter family (m, g)
of forced exceptions, each ray proved by one unconditional Thue computation (Lean template: lean/Ray.lean `ray_template`).

## Theorem 17 (sorting theorem for prime + polynomial: no mixed obstructions)
Setting. f in Z[X] nonconstant, n an integer. A STRUCTURAL CERTIFICATE for n is a modulus M >= 1 and, for each residue
r mod M, either (C) a prime q_r with q_r | n - f(k) for all k = r (mod M), or (R) a factorization
n - f(MX + r) = A_r(X) B_r(X) in Z[X] with deg A_r, deg B_r >= 1 (the 2^k analogue of (R) is FFK's l^2 - 2^{2u}).
Claim. If n has a structural certificate, then either (i) one prime q divides n - f(k) for EVERY k, or
(ii) n - f(X) is reducible in Q[X] (hence, by Gauss, in Z[X] when f is monic): a value-type or exotic fibre.
Proof. If some residue r is of type (R), substitute X = (Y - r)/M: n - f(Y) = A_r((Y-r)/M) B_r((Y-r)/M) with both
factors nonconstant in Q[Y], so (ii). Otherwise every residue is of type (C). Let P = {q_r} (finite) and for q in P let
U_q = {x mod q : q does not divide n - f(x)}; whether q | n - f(k) depends only on k mod q. If every U_q is nonempty,
CRT gives k with k mod q in U_q for all q in P; its residue r mod M has q_r | n - f(k), contradicting k mod q_r in U_{q_r}.
So some U_q is empty: (i). []
Meaning. For polynomial S the obstruction types are exactly: single prime, value-type, exotic (and the exotic ones are
infinite only for the quintic family, Theorem 12). Partial coverings mixed with algebra, which exist for 2^k (FFK 2008)
and pure coverings (Sierpinski/Erdos), cannot occur: residues of k modulo distinct primes are independent, whereas
2^k mod q depends on k mod ord_q(2), and the orders share factors, which is what lets coverings close up. A linear
substitution k = Mj + r never creates new reducible fibres. Any other exception is "chance" (Conjecture 8).
Status: elementary and complete as stated; the (C) half is the polynomial case of Theorem 2(b) of J.S.'s sorting note.
LEAN (31 Dec ~11:05 UTC): proved in lean/Sorting.lean, `no_mixed_obstruction` (f : Z[X], any M > 0; conclusion: a prime dividing
n - f(k) for all k, or n - f = A'B' over Q with both factors nonconstant), sorry-free, standard axioms only.

## Conjecture 8 (exception law for prime + polynomial)
For f in Z[X] with positive leading coefficient, all but finitely many n that are not p + f(k) (k >= 0) lie in
 (i) a residue class blocked by a single prime (no coverings: Theorem 2(b) of the sorting note), or
 (ii) the reducible-fibre set R_f (left-factor values + at most two Koenig/Siegel families), where n - f(k) splits
      for every k and the finitely many "unit factor" candidates all fail.
Evidence: 14 quadratics up to 10^7: exceptions = blocked classes + rational values of f + a short finite sporadic list
(k^2: last 21679 = Hardy-Littlewood; 2k^2: 5777, 5993 = Goldbach's other conjecture; 5k^2: last 270086 below 10^7;
3k^2: last 1588; 4k^2+1: last 21680). For the quintic, sporadic exceptions are still dense at 10^8
(expected count n^(1/5)/log n is small there) but the forced ones are distinguished by R(n) = 0 against neighbour
means 8-17 at 10^10-10^12.

### Conjecture 8 for f = k(k^2+1)^2: where the chance exceptions stop (T5, heuristic)
R(n) = #{k : n - f(k) prime} for all odd n <= 10^8 (numpy, 40 shifts). By decade (mean R, share of odd n with R = 0):
[10^3,10^4) 1.442, 0.190; [10^4,10^5) 1.727, 0.150; [10^5,10^6) 2.220, 0.101; [10^6,10^7) 2.947, 0.060; [10^7,10^8) 4.022, 0.029.
Fit ln(share) = -0.688 * mean - 0.774 on the last three decades; mean R ~ n^{1/5}/log n. Extrapolated expected number of
chance exceptions per decade: 4.3e6 at 10^8, 1.3e5 at 10^12, 0.05 at 10^14, 1.5e-8 at 10^15. [SUPERSEDED by the calibrated model below: ~10^17.] So, heuristically, from about
10^15 on (later if very small singular series matter more than this fit allows), the ONLY odd exceptions to p + k(k^2+1)^2
should be the Fibonacci family n_A(m), n_B(m) of Theorem 1, which has about 0.42 log N members below N.
Chance probability that all four odd members below 10^12 (2925, 372645, 5582918825, 686727674009) have R = 0 by accident,
using the decade shares (0.19, 0.10, and extrapolated ~10^-2, ~10^-4): about 10^-8. (The theorem makes this moot.)

### Calibrated model (replaces the crude fit above; 31 Dec ~10:45 UTC)
Direct samples (gmpy2 primality, all k), odd n uniform in each decade: zero share 3.8e-3 (10^9, 2e5 samples), 6.7e-4 (10^10),
1.1e-4 (10^11, 1e5), 2e-5 (10^12, 1e5). Mean R: 7.92, 11.35, 16.41, 23.86. The crude exponential fit above is WRONG
(it predicted 5e-7 at 10^11); low singular series dominate the tail.
Hardy-Littlewood Poisson model: P(R(n) = 0) = exp(-S(n) T(n)), T(n) = sum_k 1/log(n - f(k)),
S(n) = prod_q (1 - nu_q(n)/q)/(1 - 1/q), nu_q(n) = #{k mod q : f(k) = n mod q}, q < 3000. Distribution of log S over odd n
computed exactly by convolution (residues independent by CRT). Model shares 7.6e-3, 1.9e-3, 2.9e-4, 2.3e-5 at 10^9..10^12:
within a factor 2.5 of the data and on the high side. Expected odd chance exceptions per decade:
10^12: 1.0e8, 10^14: 3.5e6, 10^15: 8.3e4, 10^16: 290, 10^17: 0.09, 10^18: 1e-6.
PREDICTION: the last chance exception lies near 10^17. After that, the odd exceptions to p + k(k^2+1)^2 should be exactly the
Fibonacci family: n_B(19) = 1277617503656951325, n_A(23) = 19326518089935714478225, n_B(25) = 2377004590983796653120625, ...
Direct check: R = 0 for n_A(17) = 10387817359190901, n_B(19) and n_A(23), while their odd neighbours n +- 2, n +- 4 have
R = 109, 82, 143, 46 / 210, 155, 273, 184 / 1371, 1048, 982, 1191.

## Prior-art status (31 Dec, ~10:40 UTC)
- Reducible fibres themselves: König arXiv 2611.02434 (complete Hilbert-Siegel classification over Q, used here),
  Behajaina-König-Neftin arXiv 2001.03630, Müller math/0109071. None applies them to additive prime problems.
- Bateman-Horn / Hardy-Littlewood for n - f(k) assume n - f(X) irreducible. The exotic n are exactly the
  non-trivial failures of that hypothesis; the classical case is Conjecture H for p + k^2, which excludes squares
  (the "left-factor" analogue: n = w^m for f = h^m). Nothing found that names the non-left-factor failures or proves
  them to be exceptions. Searches (31 Dec): "prime plus polynomial" + reducible / Hilbert irreducibility / Schinzel /
  Bateman-Horn additive: no match. Kowalski's "geometric interpretation of additive problems" note: not about this.
- OEIS (31 Dec ~11:12 UTC, control query 2,3,5,...,23 answered A000040): no match for 3136,26460,832320 nor 8555625,138864296025
  (odd Fibonacci family checked earlier: no match). Further queries were rate-limited.
- Unread: Dèbes-Fried 1999 (Pacific J. Math., host blocked here). Flag as the one source still to check.
- Second pass (31 Dec ~11:05 UTC, arXiv API): König 2611.02434's own applications are newly reducible iterates and simultaneous
  reducible values (no prime problems). Nearest hits, none on our question: 2611.09386 (Goldbach numbers 2phi(n) among polynomial
  values), 1005.4528 (Schinzel H over PAC fields), 2009.07254 (Hilbert-Schinzel specialization), 2107.02914 (quantitative HIT).

## Consequence for J.S.'s sorting note (p + 2^k side)
The note sorts obstructions into single-prime and covering. This run shows a third kind for polynomial S (algebraic:
left-factor values and the quintic Pell families). For S = {2^k} the third kind also exists, mixed with coverings: for a
square n = l^2, l^2 - 2^{2u} = (l - 2^u)(l + 2^u) disposes of all even k at once, so only the odd k need a covering
(a "partial covering"). This is PRIOR ART: Filaseta, Finch, Kozek, "On powers associated with Sierpinski numbers, Riesel
numbers and Polignac's conjecture", J. Number Theory 128 (2008) (square Riesel numbers l^2 have |l^2 - 2^n| composite for
all n; also l^4 - 2^n and l^6 - 2^n via coverings + Darmon-Granville). The note should cite it and add the algebraic class
to its sorting theorem.

## Catalogue: odd forced exceptions across the quintic family (integer a in [0,3], b in [-30,30])
For each f = k(k^2 + 5ak + b)^2 with a non-empty Pell orbit (|u| <= 2*10^5), the first odd positive exotic fibres
(non-values of f), and a brute check of every k for those below 10^13 (sympy isprime). 142 checks; R(n) = 0 in 138.
The 4 with R > 0 are each the SMALLEST member of its family (n = 9 for b = -5; n = 3 for b = -1; n = 169 for (2,-25);
n = 363 for (2,-21)), as "all but finitely many" allows. No odd a gives an odd exotic fibre in this range.
| (a, b) | first odd forced exceptions |
| --- | --- |
| (0, 1) | 2925, 372645, 5582918825, 686727674009 |
| (0, -1) | 225, 4099095, 503181525, 7615732744347 |
| (0, 5) | 63, 17787, 228505587, 28158805863 |
| (0, -5) | 171941, 20435459, 312143358609 |
| (0, 9) | 243, 710775, 90552735, 1356649274475 |
| (0, -9) | 729, 54675, 996080085, 122273110575 |
| (0, 11) | 45, 3675, 46575, 6517809, 28100601 |
| (0, -11) | 45, 2025, 23275, 2428447, 70247497 |
| (0, 19) | 275, 7497, 174845, 1474767, 2061123975 |
| (0, -19) | 75, 441, 1573605, 14958351, 183450825 |
| (0, 25) | 3125, 9140625, 1164515625 |
| (0, -25) | 9375, 703125, 12809671875 |
| (0, 29) | 225, 68445, 273273, 39767013, 593023725 |
| (0, -29) | 175, 8281, 479115, 51740325, 425201139 |
| (2, 1) | 81, 3492675, 25590789, 157755735, 1641465225 |
| (2, 9) | 1323, 111537, 1607445, 105336855, 8030106315 |
| (2, 11) | 8575, 14641, 1273360075, 117672308701 |
| (2, 21) | 26411, 195075, 6658843191, 668455715175 |
| (2, -9) | 3645, 1254825, 42300731, 567347825, 49521403971 |
| (2, -11) | 18225, 38025, 336743, 6986007, 3778119045 |
| (2, 29) | 25, 1807117, 76070293, 1440491657137 |
(Further rows: (2,-29), (2,-25), (2,-21), (2,-5), (2,15), (2,19), (2,25): see the run log.) OEIS (31 Dec): 2925,372645,5582918825 / 45,2025,23275,2428447 / 63,17787,228505587 / 26411,195075,6658843191 /
8555625,138864296025: no match.

## Theorem 32 (Conjecture 24.1 is FALSE; unit reduction; 1 Jan 2027)
COUNTEREXAMPLE. Let f(X) = X(X+915)^2(X+1261)^2 and n = 72569776718241. Then
     f(X) - n = (X^2 + 1477X + 843^2)(X^3 + 2875X^2 + 2085582X - 102117609),
a quadratic times a cubic with no linear factor over Q (so n is an exotic fibre and not a value of f), the cubic is -1 at X = 46,
and n - f(46) = Q(46) = 780707 is PRIME. So n = 780707 + 46(46+915)^2(46+1261)^2 is a represented exotic fibre of a split quintic
with 0 <= c <= d, contradicting Conjecture 24.1. It is the only representation of n (all k with f(k) < n checked).
Lean: lean/Counter.lean (`counter_factor` by ring, `counter_unit`, `counter_rep` incl. Nat.Prime 780707 by norm_num); the
absence of a linear factor (n not a value) was checked by exact factorization over Q in sympy, not in Lean.

REDUCTION (how it was found; all identities sympy-verified). Put a = k, b = k + c, e = k + d and write Q(k+Y) = Y^2 + alpha Y + q,
C(k+Y) = Y^3 + beta Y^2 + gamma Y - 1 (the unit condition C(k) = -1). Matching coefficients of f(k+Y) - f(k) - q = Q(k+Y)C(k+Y)
in Y^4, Y^3, Y^2 is linear in (beta, gamma, q) once alpha is fixed, and the Y^1 coefficient leaves ONE equation G(a, b, e, alpha) = 0
(degree 6, G = G6 + G3 - 1 with G6, G3 homogeneous of degrees 6, 3). Key identity:
     4G = (L1 L2)^2 K - (G3 - 2)^2,   L1 = b + e - alpha,  L2 = a - 2alpha + 2b + 2e,
     K = (2a + b + e - 2alpha)^2 + (alpha - b - e)^2 - (b - e)^2.
So a unit value forces K = j^2 to be a perfect square and G3 + j L1 L2 = 2. In the coordinates
     P = b + e, D = b - e, L = alpha - P, W = 2a - 2L, V = W - 2P, A1 = (W + V)/2, t = j - L
the unit condition becomes the pair
     V W^2 = (W + 2L) t^2 + 4 L W t + 8,        D^2 = A1^2 - t (t + 2L),
with k = W/2 + L >= 0 and admissibility (c, d >= 0) equivalent to -(V + W + 4L) >= 2|D|. For fixed (t, W) the first equation is a
LINEAR congruence for L modulo W^2, so the search over (t, W, L) costs about one step per pair (t, W) (conj24/usearch.c, C, 128-bit).
SEARCH (|t|, |W| <= 30000, |L| <= 20000; 5 min): 17 nontrivial admissible unit points (table conj24/unit_solutions.csv, every one
verified by exact factorization of f - n). They include the four near-misses of Remark 24.2 and 13 new ones, with d up to 13131.
The cofactor q = Q(k) is prime exactly once, at (k, c, d) = (46, 915, 1261). The other 16 have q composite (even in 9 cases).
The box of side 6000 gave 10 nontrivial points and the box of side 30000 gave 17: the growth is slow, consistent with the log-type
heuristic of Remark 24.2.
Why earlier checks missed it: Theorem 24's exhaustive range was c <= d <= 80, and the Theorem 27 sweeps used parameters <= 75;
this fibre has c, d near 1000 (w = 843^2, so vz = 843 = 3 * 281).
Status after Theorem 32. Theorems 24, 28, 29, 30, 31 stand (they are finite or per-ray statements). Conjecture 24.1 is false. What
remains true is a counting statement: represented exotic fibres of split quintics are extremely sparse (one among 17 unit points in
the searched box, against about 2.27 million fibres in the Theorem 27 sweep). A corrected conjecture would be quantitative
(e.g. "the number of represented exotic fibres with n <= X is O((log log X)^C)"), which we have not tried to prove.

## Computation 33 (where the chance exceptions of p + k(k^2+1)^2 stop; 1 Jan 2027)
What cannot be settled. An exhaustive list of the odd n that are not p + k(k^2+1)^2 would need a proof that every large odd n
is so represented, a Goldbach-strength statement. What we can do is test the calibrated model of Conjecture 8 where it matters.
Method (k5_tail/hunt.c, C, deterministic 12-base Miller-Rabin, valid below 3.3e24). Chance exceptions concentrate where the
singular series S(n) = prod_q (1 - nu_q(n)/q)/(1 - 1/q) is small. The worst local factors are n = 0 mod 5 (0.5), +-1 mod 7 (5/6),
3 or 8 mod 11 (0.9), 0 mod 13 (5/6), 0 mod 17 (7/8), +-1 mod 19 (8/9) and 3 or 20 mod 23 (10/11). Together with n odd they give
16 classes mod M = 74364290 with fixed factor 0.4419. For each n in a class the hunter adds log S over the other primes q < 3000
(a strided sum), predicts P0 = exp(-S T) with T = sum_k 1/log(n - f(k)), and tests R(n) = 0 exactly when P0 exceeds a threshold.
Results (found / model expectation):
  near 10^10, all odd n = 0 mod 5, 2e6 numbers: 20677 / 34124;  all odd n, 2e6 numbers: 4350 / 7458   (model high by 1.7x)
  worst class, 2e6 consecutive members from 10^12: 583 / 3053;  from 10^14: 54 / 227;  from 10^15: 5 / 8.3
     (largest of these: 1128690377304295);  from 10^16: 0 / 0.037;  from 10^17: 0 / 0.0002
  8 of the 16 worst classes, 10^8 members each in [1e16, 1.74e16] (threshold 1e-9, covering 98% of the expected mass):
     ONE exception, n = 10539438667449315 (= 3*5*13*17*31*1069*1171*81929), against a model expectation of 7.0.
  (The other 8 classes were not finished: the run hit its 1.5-hour limit.)
Check of the find (sympy, independent): no k in 0..1601 gives a prime n - f(k), and X^5 + 2X^3 + X - n is irreducible over Q,
so this is a CHANCE exception, not an exotic or value fibre. It is the largest chance exception known for this polynomial.
Reading. The model over-predicts, and by more as n grows (1.7x at 1e10, 5x at 1e12 to 1e14, about 7x at 1.0e16, small counts).
Corrected by that trend, the expected number of chance exceptions in [1e16, 1e17) drops from 290 to a few dozen, all near the
bottom of the decade, and the expected number beyond 1e17 is well below 0.01. So the revised prediction is that the last chance
exception lies between 1.05e16 (the largest found) and a few times 1e16. Beyond that, the odd exceptions should be exactly the
Fibonacci family of Theorem 1: n_A(17) = 10387817359190901 (which lies just BELOW the largest chance exception),
n_B(19) = 1277617503656951325, n_A(23), ....
Status: heuristic plus exact finds; the "list from 1e17 on = Fibonacci family" statement remains conjectural (Conjecture 8).

## Theorem 34 (sorting theorem for prime + g(prime); binary Goldbach has only the parity obstruction; 1 Jan 2027)
Setting. g in Z[X], n an integer, and the problem n = p + g(q) with p, q both prime. A STRUCTURAL CERTIFICATE is a modulus M >= 1
and, for every residue r coprime to M, either (C) a prime l_r with l_r | n - g(q) for every prime q = r (mod M), or (R) a
factorization n - g(MX + r) = A(X)B(X) in Z[X] with both factors nonconstant. (Residues sharing a factor with M hold at most one prime q.)
Claim. If n has a structural certificate, then either (i) n - g(X) is reducible over Q, or (ii) some prime l satisfies
l | n - g(x) for EVERY x not divisible by l (a "Fermat block": every q except q = l is blocked).
Proof. If some class is of type (R), substitute as in Theorem 17: (i). Otherwise let L be the finite set of the primes l_r and
the primes dividing M. If (ii) fails, pick for each l in L a residue x_l, not 0 mod l, with l not dividing n - g(x_l). By CRT there is
a residue s modulo M * prod_{l in L, l not dividing M} l with s = x_l mod every l in L. s is coprime to that modulus, so
Dirichlet's theorem gives a prime q = s, as large as we like. Let r = q mod M (coprime to M). Its certificate prime l_r is in L
and divides n - g(q) = n - g(x_{l_r}) (mod l_r), a contradiction. []
Compare Theorem 17, where the argument k ranges over all integers, so the local condition is "l | n - g(x) for every x". For a
prime argument the residue 0 drops out, which gives the new Fermat blocks: for g = X^m, a prime l blocks exactly when (l - 1) | m
and n = 1 (mod l). Examples: p + q^2 is blocked for n even and for n = 1 (mod 3), apart from representations using p or q in {2, 3}
(this is classical for p + q^2).
COROLLARY (binary Goldbach, g = X). n - X has degree one, so it is irreducible and (i) never happens. (ii) asks for
l | n - x for all x not 0 mod l; with x = 1 and x = l - 1 (or x = 1 alone for l = 2) this forces l = 2 and n odd. So:
     the only structural obstruction to n = p + q is parity.
Lean (lean/GoldbachSorting.lean, namespace GoldbachSorting; standard axioms only):
  `certificate_iff_odd`: n has a congruence certificate iff n is odd (uses Mathlib's Dirichlet theorem
  `Nat.forall_exists_prime_gt_and_zmodEq` and a CRT lemma `good_residue`: for even n and P != 0 some a has a and n - a both
  coprime to P); `linear_irreducible`: C n - X is irreducible in Z[X].
What this explains. For prime + polynomial (Theorem 17) there are three structural obstruction types: one prime, value-type and
exotic. Exotic ones need deg f >= 4 (with deg <= 3, any factorization of n - f has a linear factor, so n is a value). Binary
Goldbach is the degree-one case, with both variables prime: no algebraic type exists, and the only congruence type is parity.
So any even counterexample to Goldbach would have to be a CHANCE exception. No hidden algebraic family of the kind found for
k(k^2+1)^2 (Theorem 1) or split quintics (Theorems 27 and 32) can exist.
Novelty: the Goldbach statement is folklore; it is the statement that Goldbach's singular series vanishes only for odd n.
What is new here is its place in the sorting hierarchy, the Fermat-block version for prime arguments, and the Lean proof.
