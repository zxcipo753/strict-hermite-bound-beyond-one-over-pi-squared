# Verification Summary — HermiteBeyondPiSqLean (v1.2.0)

- **Toolchain**: `leanprover/lean4:v4.35.0` (githash `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
- **Mathlib pin**: `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lean/lake-manifest.json`)
- **Library size**: 22 Lean source files (`HermiteBeyondPiSqLean.lean` + 21 submodules), 23,557 lines, 534 theorems and lemmas (93 `theorem`, 441 `lemma`), 127 definitions/abbreviations/structures
- **Forbidden token scan** (code after stripping comments and string literals): `0` hits for `sorry`, `sorryAx`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `trustCompiler`, `ofReduceBool`, `ofReduceNat`, `opaque`
- **Exported kernel environment** (`lean4export 3.1.0`, format `3.1.0`, hosted on the GitHub `v1.2.0` release as `hermite_beyond_pi_sq_export.ndjson.gz`):
  - Uncompressed (`hermite_export.ndjson`, 482 MB) SHA-256: `62cd055170a3d80c9aaa018246c8905c2e07310549140e85d01b995a49d75eb0`
  - Compressed (`hermite_beyond_pi_sq_export.ndjson.gz`, 78 MB) SHA-256: `4d52366b849618283da4d62727c96bad07ec3d166769711d73efe9abdc165b7d`
  - Direct export axiom inventory (`export_inventory.txt`): strictly 3 axioms (`propext`, `Quot.sound`, `Classical.choice`)
  - Declarations verified by `nanoda_bin 0.4.19`: `59,612` declarations, `0` typechecker errors (`k4_nanoda.log`; single harmless post-check pretty-printer message `Unable to print axioms` preserved verbatim)
- **Scope note**: Machine-checked proofs cover the nine named results (`prop_oneSidedGap`, `thm_A`, `thm_B_rate`, `thm_B_log2`, `thm_C`, `thm_C_eventually`, `thm_CE_dominates_packing`, `thm_DeltaCE_scale_invariant`, `thm_KL_comparison`) and the estimates required to prove them. Six `SpecGate` definitional equalities expand entirely into Mathlib primitives and three retain concrete project definitions (`NormalizedCrossingPair`, `DeltaPacking`, `DeltaCE`, `B_CE`). Some intermediate asymptotics are replaced by sufficient inequalities; the decimal enclosures and finite computations of Sections 17–19 are separate from the Lean proofs.
