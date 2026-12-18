# Sphere packing and a strict asymptotic bound for the Hermite constant

**Local preprint v1.0.0 · December 19, 2026 · Not for release.**

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu.
The manuscript is awaiting a second independent mathematical verification. This
snapshot is not a publication, formal certificate, or public priority timestamp.

## Build and check

Run in the directory containing the source files:

```sh
tectonic main.tex
python3 verify.py
```

`main.tex` contains the entire proof and bibliography. Tectonic produces
`main.pdf`; a first build may need to fetch TeX packages. With a populated
cache, `tectonic --only-cached main.tex` builds offline. The verifier uses
Python 3.8+ and the standard library, reads no data files and makes no network
requests. It exits nonzero on a failed check. A successful run ends in `OK`.

The default includes a **120-digit** `decimal` regression for §19. Reflect
the argument of the logarithmic derivative, not the prefactor in the primitive.
Integrating the regular series on the two half-intervals checks `D(1)` against
`log(pi/2)` independently of the vertical boundary formula. Expected values:

```text
D(1) = 0.45158270528945486472619522989488...
vertical drop at s = 1, y = 0.01: 3.381777983271616670e-9
```

The rest of the default run combines exact combinatorial checks with ordinary
floating-point quadrature and finite sums. For additional precision, use an
interpreter with `mpmath` and `python-flint` installed:

```sh
python3 verify.py --mpmath --arb
```

The flags also work separately. `--mpmath` repeats the 30 strip points and
eight tangency checks using 110-digit arithmetic and direct quadrature.
`--arb` uses 300-bit balls for selected constants, finite lattice sums including
truncation tails, and small-deformation endpoint samples. A missing requested
dependency is an error. Tested with Tectonic 0.17.0, Python 3.8.10 (default),
and Python 3.13.5 with mpmath 1.3.0 and python-flint 0.9.0 (both flags).

## What is proved in the draft

- **(A)** `limsup (Δ_n^CE)^(2/n) ≤ e/(2π)`. The closed-cone argument in §9
  is essential: a bound for packings alone would not bound the LP infimum.
- **(B)** `limsup log₂(Δ_n)/n ≤ −log₂(2π/e)/2 = −0.604400544291677…`.
  The strict comparison is to the 1978 Kabatyanskii–Levenshtein exponent
  `0.599055766860310…`, not to the new endpoint. The introduction cites the
  earlier report stating this rate. No novelty or current-record claim is made.
- **(C)** `limsup γ_n/n < 1/π²` for the **ordinary** Hermite constant. The
  signed two-point identity and the dual zero mass of a near-extremal lattice
  sequence are additional inputs. No numerical saving is claimed.

The proof assumes no dual minimum bound and uses no companion theorem. It does
not establish a matching LP lower bound, a separation from the actual CE
optimum, equality of Gaussian and general infima, or a strict unrestricted
endpoint. Kernel positivity is used only on the indicated low-energy intervals.

## Independent review map

| Sections | Checkpoint |
| --- | --- |
| 1–4 | Covolume rather than Gram determinant; exact supremum normalization; strict vertical drop but degenerate endpoint. |
| 5–7 | Fix the descending grid before the dimension limit. Send the mesh to zero, then the last dilation to one. Check the half-open moving cutoff even for a continuous dual. |
| 8–9 | Periodize at fixed dimension. Control both Laplace tails separately before separating the cone. |
| 10–11 | In the near group fix the dual vector. In the far group exclude the zero primal vector. Keep the parity sign and take the square root of the contraction. |
| 12–16 | Fix the arc and profile, then the slack, then the deformation, then let dimension grow. Equation (72) is an upper limit. Bound the absolute high-energy integrand before using the low-energy sign. |
| 17–19 | Test the five finite families, parity, continuum and residue examples, saddle estimates and cancellation regression. |

Numerical agreement is not a proof of identities, uniform estimates, or the
little-oh terms. The negative high-energy sample is intentional. The `1e-6`
contour experiment is not a test of (70); the `1e-20` endpoint samples are
not a uniform certificate. The finite dilation tests use an upper bound on
the normalization constant, not the exact supremum needed in §7.

## Local release hold

The source set is `main.tex`, `verify.py`, `README.md`, `CITATION.cff` and
`.zenodo.json`; `main.pdf` is the typeset copy. Do not distribute the whole
working directory. No raw proofs, audit notes, prompts, build logs or machine
configuration are needed to reproduce the manuscript.

`CITATION.cff` gives an unpublished preferred citation. `.zenodo.json` is a
local metadata draft with closed access and the manuscript date, not a deposit.
The cited concept DOI `10.5281/zenodo.25391236` identifies only the companion
Bergé–Martinet preprint by Peiwei Wu and Qian Peng, in that order. No DOI is
assigned here to this work. Before release, obtain the second verification and
have both authors confirm the disclosure accurately covers the tools used and
their review of the final text. Confirm the metadata, access terms and date.
Do not upload, tag or publish this snapshot automatically.
