# Sphere packing and a strict asymptotic bound for the Hermite constant

**Preprint · Version 1.1.0 · Manuscript date: December 19, 2026**

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu.

This revision documents the closest prior result and strengthens the numerical
checks. The theorem statements, author order, date and disclosure are unchanged.
Use the preferred citation in `CITATION.cff`. The [original deposit](https://doi.org/10.5281/zenodo.25393914)
identifies the preceding release, **not** this revision. See the manifest below.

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

The default includes a `decimal` regression at **120 working digits** for §19. Reflect
the argument of the logarithmic derivative, not the prefactor in the primitive.
Integrating the regular series on the two half-intervals checks `D(1)` against
`log(pi/2)` independently of the vertical boundary formula. Expected values:

```text
D(1) = 0.45158270528945486472619522989488...
vertical drop at s = 1, y = 0.01: 3.381777983271616670e-9
vertical drop at s = 1, y = 0.0001: 3.38226005713e-17
scaled Leech R(3) = 6.680094792447313e-7
```

Real dilation tests use 60 decimal working digits. The script checks both
expressions for `R` against zero and the gap ceiling, reports their relative
discrepancy without a unit floor and compares the small Leech value with the
first two nonconstant shells. Other scaled errors use a unit floor. The default
mixed-sum tail comparison uses logarithms, not a possibly underflowed exponential.
The remaining checks combine exact enumeration and binary64 diagnostics.

For additional checks, use an interpreter with `mpmath` and `python-flint` installed:

```sh
python3 verify.py --mpmath --arb
```

The flags also work separately. A missing requested dependency is an error.

- `--mpmath` directly integrates **30 of 231** strip samples at 110 working
  digits: `s = 0, .1, .5, .9, 1` crossed with `y = .01, .1, .5, 1, 2.75, 5`.
  Eight gaps from `10^-2` through `10^-9` test inversion and the sign of the
  tangency excess, not the uniform asymptotic.
- `--arb` uses 300-bit balls for selected constants, lattice sums including
  truncation tails, the zero saddle and eight endpoint samples. Section 19
  derives the paired digamma image formula for the tilt and bounds the local
  primitive remainder by `10^-69`, inside the `10^-65` padding. The image and
  cotangent calculations use the same rational principal parts.

Working precision is not a guarantee of output accuracy. Tested with Tectonic
0.17.0, Python 3.8.10 (default), and Python 3.13.5 with mpmath 1.3.0 and
python-flint 0.9.0 (both flags).

## What is proved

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

### Prior result

Reference [5], *Ten Advances in Mathematics and Theoretical Computer Science*,
is a research report by the organization registered as [ROR 05wx9n238](https://ror.org/05wx9n238).
The August 6, 2026 revision, Chapter 1, Theorem 1.1 (PDF p. 6), states a
two-sided Schwartz LP rate that already implies (A). The report constructs
radial tests by Mellin inversion (§4). Here a one-sided estimate for positive
measures and closed-cone separation yield the upper direction for finite real
Gaussian sums. The strict lattice result needs the additional two-point estimate.

The [pinned source record](https://github.com/iiis-lean/ten-proofs-corpora/blob/32d3dcc05a7d9fa7e65debe2d5541ac3a80b6eba/corpora/01-cohn-elkies/README.md)
links to the original report PDF. Its SHA-256 was checked against that entry:
`ebc561ab5c53dbd240e17a8fdb6fffeb648591eca85dbfc7466f563638f8c566`.
The citation is to the report, not the reconstructed text or a formal proof.

## Independent review map

| Sections | Checkpoint |
| --- | --- |
| 1–4 | Covolume rather than Gram determinant; exact supremum normalization; strict vertical drop but degenerate endpoint. |
| 5–7 | Fix the descending grid before the dimension limit. Send the mesh to zero, then the last dilation to one. Check the half-open moving cutoff even for a continuous dual. |
| 8–9 | Periodize at fixed dimension. Control both Laplace tails separately before separating the cone. |
| 10–11 | In the near group fix the dual vector. In the far group exclude the zero primal vector. Keep the parity sign and take the square root of the contraction. |
| 12–16 | Fix the arc and profile, then the slack, then the deformation, then let dimension grow. Equation (72) is an upper limit. Bound the absolute high-energy integrand before using the low-energy sign. |
| 17–19 | Test the five finite families, parity, continuum and residue examples, saddle estimates and cancellation regression. |

The continuous test uses a square substitution at the low endpoint. At `m=3.5`
it also integrates the complex radial transform directly at two points for
each of `C=1, 1.64`; the full contour checks use the analytic transform.
Small boundary drops use the rate series, and saddle differences integrate
the phase derivative before scaling by `m`. The negative control checks the
change from `-0.1442738760` to `-0.1442903860`, not just the sign.

Numerical agreement does not prove identities or uniform estimates. The `1e-6`
contour experiment is not a test of (70). At `1e-20` the default uses an
expansion with dual **target** `-0.5`, not a direct measurement. The finite
dilation tests use an upper bound on the normalization constant, not the exact
supremum required in §7.

## Deposit provenance

Zenodo record `10.5281/zenodo.25393914` is the **1.0.0** deposit under concept
DOI `10.5281/zenodo.25393913`. The record lists Qian Peng first, then Peiwei Wu.
The archive and standalone PDF matched the checksums in the record. The five
archive sources matched the pre-revision files byte for byte; the archived PDF
matched the standalone PDF. This includes the original review labels, which do
not describe the record's public status. The corresponding author and disclosure
were checked against the deposited manuscript. These comparisons establish the
baseline, not a new deposit or a mathematical certificate.

**Original deposit only — SHA-256** (member names relative to the archive root):

```text
8a3dc76a87f456a47321bf412bf5378591553e77d28863343a6fc185a11ea9b9  strict-hermite-bound-beyond-one-over-pi-squared-v1.0.0.tar.xz
6edaa623efb411f488850282b1efbdcfad7058168249313179dca4c480a43e7f  main.tex
6fe473b09b9e65551e55a1c224622ce6a43042871ba95d74879747912c8a59b3  main.pdf
c76ed40ad4afa6490ff9c665b9f74c7afeb6d8ff506e26f61103294dce5716ac  verify.py
75c5b52d5dd89bea9ec93d137c451ec4913ee46696ff1ef5d07f43c4fa22969b  README.md
2f261d5251e4347d75c1cc8a196743d3bbc41a6ae70f82947176be2a20281e33  CITATION.cff
5ee4ace99e5cff8f000ed9c1dedf4f7d68e6a0f61c79e6a4a9a1e27724d593fa  .zenodo.json
```

The companion Bergé–Martinet preprint has a separate concept DOI,
`10.5281/zenodo.25391236`. No new version DOI is asserted here. For this
revision, package only `main.tex`, `main.pdf`, `verify.py`, `README.md`,
`CITATION.cff` and `.zenodo.json`.
