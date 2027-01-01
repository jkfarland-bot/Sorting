"""Reproduce the Thue solution lists that Exotic/Thue.lean and Exotic/Rays.lean assume.

Needs PARI/GP through cypari2 (pip install cypari2).  Flag 1 of thueinit makes the result
unconditional (no GRH).  Each cubic below is the cubic factor C of f - n, as a binary form in
(k, g); the solutions of C = -1 are the only candidates for a representation n = p + f(k).
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)

FORMS = {
    # Theorem 28: k^3 + 2 k^2 d - 2 d^3 = -1  (f = X^3 (X+d)^2, n = 2 d^5)
    "two_d5 (c=0, d free)": "x^3 + 2*x^2 - 2",
    # Theorem 29, ray r:s = 2:15: k^3 + 30 g k^2 + 108 g^2 k - 3042 g^3
    "ray 2:15": "x^3 + 30*x^2 + 108*x - 3042",
    # Theorem 31, first Fibonacci fibre: k(k^2+g^2)^2 - 2925 g^5
    "fib ray 2925": "x^3 + 3*x^2 - 14*x - 117",
}

for name, poly in FORMS.items():
    P = pari(poly)
    assert pari.polisirreducible(P), name
    print(name, "C = -1 solutions (k, g):", pari.thue(pari.thueinit(P, 1), -1))
