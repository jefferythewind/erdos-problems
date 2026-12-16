# A conditional restriction on the primes in the gap

This working argument depends on the [rational-square comparison and local pole estimates](../../papers/power-gaps/PowerGaps.pdf), the [joint pivot argument](../../papers/short-blocks/Blocks17Reviewed.pdf) and the bounds in [Hotta, Sections 8 and 9](https://hexagonmath.org/pdf/2612.02415v1). These analytic inputs and their extension to the reduced data below remain to be checked. The [numerical verifier](../../verification/progressions/penalties.py) checks constants, not the analytic hypotheses. No Lean certification of this comparison is claimed.

Use m, d, g, M and D as in the [main note](README.md). Set y = M²/D² and apply map P. The unit-circle test of PowerGaps §2 only requires a rational square greater than one. It is essential to use the general height comparison rather than assume the reduced entries are powerful.

At 2 and 3 use the uniform deficits 9.516 and 13.265. Indeed when the corresponding prime does not divide D, the orders of y are even and at order zero y is a unit square. The local calculations of Short Blocks §§4–7 use precisely these conditions at the prime in question. The rational unit factors have integral logarithmic coefficients. At a pole use PowerGaps §§4–5. Its factored logarithmic estimates allow any rational parameter of that pole order. The integer content is gcd(D²,64) and its credit at 2 is counted once.

For each prime p ≥ 5 retain the target gain s times the order of M², with s = 1.248 and λ as in Short Blocks §2. At p outside d no cost is needed. For p dividing d the only cases are the following.

- If p divides D with exponent e, y has a pole of order 2e. Hotta's map P has indices 6 and 18 above infinity. Section 8.3 bounds the total cost by λ times the sum of the positive parts of 6 − 2e and 18 − 2e, in units of log p. This sum is at most 20.
- If p divides g but not D, a prime dividing M exactly once gives numerator order 2. On the six simple points the scaled coefficient shortfall is 3/2 − 1 = 1/2 each. The six index-three centres cost one unit each before multiplying by λ. This totals at most 9λ. If instead p divides M² − D² only once, the twelve index-two centres cost at most 12λ. These alternatives are disjoint because gcd(M,D) = 1. Higher orders and unit data add no deficit.

Let A = 2(s − 1) = 0.496. The uniform archimedean estimate, with natural logarithms, gives

    K = log 2064 + 12 log 2 + 24 ((log 3)/4 − 0.3155)
        + 9.516 log 2 + 13.265 log 3.

The proposed comparison is A log M ≤ K plus the sum of these local costs times log p. Subtract A log D. At a pole the resulting coefficient is at most 20λ − A. At the other primes it is at most 12λ, which is smaller. Dropping any further negative terms gives, for R the product of distinct primes p ≥ 5 dividing d,

**log₂(m/d) ≤ C + B log₂ R**, where C = K/(A log 2) < 105.116 and B = 20λ/A − 1 < 12.913.

For consecutive triples, d² < 4m forces m/d > √m/2. Thus log₂ m < 2 + 2C + 2B log₂ R. A fixed finite set of gap primes bounds m. If d is 13-full, then R¹³ ≤ d < 2√m. Substitution gives log₂ m < 2(C + 2)/(1 − B/13) − 2 < 31,947 using the unrounded constants. This very large bound gives finiteness only.

For primitive triples with gcd(d,6) = 1, no consecutiveness is needed for a related calculation. The centre is a multiple of four, so the smaller deficits 2.442 and 6.364 apply. For minimum exponent a in d, divide the pole cost at e = a by a to bound its ratio to log d. Since d < m, the resulting upper bounds on log₂ m are 227, 115, 84 and 69 for a = 6, 7, 8 and 9 respectively. Those bounds concern primitive triples only.
