> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# mo-513347-lean

Standalone zero-import Lean `4.37.1` proof of exact mod-8 rigidity for both the prime `p` and every prime divisor of the reduced denominator `d` in rational fourth-power representations `p = (a / d)^4 + (b / d)^4` ([MathOverflow 513347](https://mathoverflow.net/questions/513347), [google-deepmind/formal-conjectures#12852](https://github.com/google-deepmind/formal-conjectures/pull/12852)).

## Proved theorems (ALL `p, q, a, b, d : Nat`, zero gaps)

1. **`fermat_little_nat`:** Self-contained proof of Fermat's Little Theorem (`u^(q - 1) % q = 1` for prime `q` and `q ∤ u`) via product permutation on `{1, ..., q - 1}`.
2. **`prime_mod8_of_dvd_fourth_sum`:** If a prime `q` divides `a^4 + b^4` and does not divide both `a` and `b`, then `q = 2` or `q % 8 = 1` (exact multiplicative order-8 proof).
3. **`mo513347_prime_mod8`:** Every prime `p = (a / d)^4 + (b / d)^4` in lowest terms (`gcd(gcd(a, b), d) = 1`, `a^4 + b^4 = p * d^4`) satisfies `p = 2` or `p % 8 = 1`.
4. **`mo513347_denom_prime_mod8`:** Every prime divisor `q` of the reduced denominator `d` satisfies `q % 8 = 1` (in particular, `d` is always odd and coprime to `3, 5, 7, 11, 13`; `q = 2` is ruled out modulo `16`).
5. **`mo513347_small_witnesses`:** Concrete certification of `2, 17, 97, 257, 337` as sums of two fourth powers (`0` axioms).

## Honest scope

- **Proved:** Complete mod-8 rigidity of both `p` and every prime divisor of the reduced denominator `d` for all rational representations `p = (a / d)^4 + (b / d)^4`.
- **Open:** Whether infinitely many primes have the form `x^4 + y^4` with `x, y in Q` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO513347.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms`: `mo513347_small_witnesses` uses `0` axioms; `fermat_little_nat`, `prime_mod8_of_dvd_fourth_sum`, `mo513347_prime_mod8`, `mo513347_denom_prime_mod8` all strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
