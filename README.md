# Sphere packing and a strict asymptotic bound for the Hermite constant

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-blue)](lean/lean-toolchain)
[![nanoda_bin 0.4.19](https://img.shields.io/badge/nanoda__bin-0.4.19%20PASS-brightgreen)](audit/k4_nanoda.log)
[![Axioms](https://img.shields.io/badge/axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen)](audit/audit_axioms.log)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%7C%20custom%20axiom%20%7C%20native__decide-0-brightgreen)](audit/VERIFICATION_SUMMARY.md)

**Preprint · Version 1.2.0 · Manuscript date: December 19, 2026 · Concept DOI: [10.5281/zenodo.25393913](https://doi.org/10.5281/zenodo.25393913)**

Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`) and Peiwei Wu.

Version 1.2.0 adds the machine-checked Lean 4 formalization (`lean/HermiteBeyondPiSqLean`, 22 source files, 23,557 lines) and independent kernel verification records (`audit/`) for all nine named results of the paper, while leaving all theorem statements, the author order, and the original manuscript date unchanged.

---

## Lean 4 Formalization (`lean/`)

The accompanying Lean 4 library `HermiteBeyondPiSqLean` (Lean `v4.35.0`, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`) proves the nine named mathematical results of Sections 1–16 in native Mathlib types (with no abstract theorem interfaces):

1. `HermiteBeyondPiSq.prop_oneSidedGap` — **Proposition 1** (one-sided gap bound `limsup q ≤ 2/π`)
2. `HermiteBeyondPiSq.thm_A` — **Theorem (A)** (`limsup (Δ_n^CE)^(2/n) ≤ e/(2π)`)
3. `HermiteBeyondPiSq.thm_B_rate` — **Theorem (B)**, root form (`limsup Δ_n^(2/n) ≤ e/(2π)`)
4. `HermiteBeyondPiSq.thm_B_log2` — **Theorem (B)**, logarithmic form (`limsup (log₂ Δ_n)/n ≤ −α`)
5. `HermiteBeyondPiSq.thm_C` — **Theorem (C)** (`limsup γ_n/n < 1/π²`, strict)
6. `HermiteBeyondPiSq.thm_C_eventually` — **Theorem (C)**, eventual uniform saving (`∃ δ > 0, ∀ᶠ n, γ_n ≤ (1/π² − δ)n`)
7. `HermiteBeyondPiSq.thm_CE_dominates_packing` — `Δ_n ≤ Δ_n^CE` for every `n ≥ 1`
8. `HermiteBeyondPiSq.thm_DeltaCE_scale_invariant` — radius scale invariance `V_n (r/2)^n B_CE(n, r) = Δ_n^CE` for all `n ≥ 1`, `r > 0`
9. `HermiteBeyondPiSq.thm_KL_comparison` — strict Kabatyanskii–Levenshtein comparison `−α < F(θ)` for all `θ ∈ [π/3, π/2]`

**Scope note:** The library uses the continuous real even test functions of Section 9, with decay imposed on both the function and its Fourier transform. The strict lattice saving in (C) is not quantified. Some intermediate asymptotics are replaced by sufficient inequalities; the decimal enclosures and finite computations of Sections 17–19 are separate from the Lean proofs. In `SpecGate.lean`, all nine named results are type-checked against their specifications, with six definitional equalities expanded entirely into Mathlib primitives and three retaining concrete project definitions (`NormalizedCrossingPair`, `DeltaPacking`, `DeltaCE`, `B_CE`).

### Verification summary & reproducibility

All 22 Lean source files contain **0 `sorry`**, **0 `admit`**, **0 custom `axiom`**, **0 `native_decide`**, **0 `unsafe`**, **0 `implemented_by`**, **0 `extern`**, **0 `partial`**, **0 `Lean.trustCompiler`**, and **0 `Lean.ofReduceBool`**.

| Check | Tool / Mode | Exit | Outcome | Log |
|---|---|---|---|---|
| Build & replay | Lean `v4.35.0`, `lake --wfail build` | `0` | 3,214/3,214 jobs, 0 errors, 0 warnings | `audit/k1_lake_build.log` |
| Axiom audit | `#print axioms` (26 declarations: 9 headline, 8 components, 9 SpecGates) | `0` | Strictly `[propext, Classical.choice, Quot.sound]` | `audit/audit_axioms.log` |
| Kernel check (standard) | `leanchecker --verbose --from-export` | `0` | `Lean default kernel accepts the solution` (2m44.7s) | `audit/k2_leanchecker.log` |
| Kernel check (paranoid) | `leanchecker-paranoid --verbose --from-export` | `0` | `Lean default kernel accepts the solution` (3m32.4s) | `audit/k3_leanchecker_paranoid.log` |
| Independent Rust kernel | `nanoda_bin 0.4.19` (`unpermitted_axiom_hard_error = true`) | `0` | `Checked 59612 declarations with no typechecker errors` (2m27.1s; 1 harmless post-check pretty-printer message `Unable to print axioms` preserved verbatim) | `audit/k4_nanoda.log` |
| Direct export inventory | Direct JSON inspection of exported NDJSON (`lean4export 3.1.0`) | `0` | Exactly 3 axioms (`propext`, `Quot.sound`, `Classical.choice`), all 9 headline theorems + all 9 SpecGates present | `audit/export_inventory.txt` |

The full 78 MB compressed kernel export (`hermite_beyond_pi_sq_export.ndjson.gz`, decompressing to 482 MB `hermite_export.ndjson`) is attached as a release asset on the GitHub `v1.2.0` release:

- `hermite_export.ndjson` (uncompressed, 482 MB) SHA-256: `62cd055170a3d80c9aaa018246c8905c2e07310549140e85d01b995a49d75eb0`
- `hermite_beyond_pi_sq_export.ndjson.gz` (compressed, 78 MB) SHA-256: `4d52366b849618283da4d62727c96bad07ec3d166769711d73efe9abdc165b7d`

To rebuild from source:

```sh
cd lean
lake exe cache get
lake --wfail build
```

---

## Manuscript & Python Verification (`main.tex`, `verify.py`)

Run in the repository root:

```sh
tectonic main.tex
python3 verify.py
```

`main.tex` contains the complete proof and bibliography. `verify.py` uses Python 3.8+ and the standard library only, reads no external files, makes no network requests, and exits `0` (`OK`) on success. Optional extended precision/interval checks:

```sh
python3 verify.py --mpmath --arb
```

Expected §19 reference values:

```text
D(1) = 0.45158270528945486472619522989488...
vertical drop at s = 1, y = 0.01: 3.381777983271616670e-9
vertical drop at s = 1, y = 0.0001: 3.38226005713e-17
scaled Leech R(3) = 6.680094792447313e-7
```

---

## What Is Proved

- **(A)** `limsup (Δ_n^CE)^(2/n) ≤ e/(2π)` via the one-sided gap estimate and closed-cone separation (§9).
- **(B)** `limsup log₂(Δ_n)/n ≤ −log₂(2π/e)/2 = −0.604400544291677…`, strictly improving the classical 1978 Kabatyanskii–Levenshtein exponent `0.599055766860310…`.
- **(C)** `limsup γ_n/n < 1/π²` for the **ordinary** Hermite constant via the signed two-point theta identity and analytic contour deformation (§§10–16). No numerical saving is claimed.

### Prior Result Context

Reference [5], *Ten Advances in Mathematics and Theoretical Computer Science* (ROR `05wx9n238`, revision of August 6, 2026, Chapter 1, Theorem 1.1), states a two-sided Schwartz LP rate that already implies (A) using radial auxiliary functions constructed by Mellin inversion. Here a one-sided gap estimate for positive measures and closed-cone separation prove the upper direction for finite real Gaussian sums, and a separate two-point lattice argument proves the strict inequality (C). The companion Bergé–Martinet preprint has separate concept DOI `10.5281/zenodo.25391236`.
