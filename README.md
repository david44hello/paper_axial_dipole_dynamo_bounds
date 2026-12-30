# Maintaining an Axial Magnetic Dipole in a Uniform Axisymmetric Conductor Requires a Minimum Product of Flow and Field Asymmetry

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/FJRBL.VWZTM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25790842  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25730285  
**Hexagon Math:** https://hexagonmath.org/2612.10790

## Abstract

Cowling proved in 1933 that the motion of a conducting fluid cannot maintain a magnetic field that is symmetric about an axis. How far from symmetric must a maintained field be? For an incompressible flow in an axisymmetric conductor with uniform diffusivity, surrounded by an insulator, we prove that an axial dipole can be maintained only if the asymmetry of the flow times the asymmetry of the field is at least an explicit multiple of the dipole measured outside. This holds for every axisymmetric circulation and every differential rotation. A similar bound holds for an axisymmetric, Lipschitz continuous diffusivity if the circulation is steady. If the fluid sticks to the boundary, a steady dynamo also needs more power than the least Ohmic dissipation that its axisymmetric external field requires, and we bound the excess from below. We find the least dissipation in closed form for balls and shells with radial conductivity, and evaluate it for four planets and Ganymede. Further theorems bound the poloidal field by the radial motion, give lower bounds for the velocity in conductors of any shape, and show that a stable layer with zonal flow cannot amplify a drifting non-axisymmetric field.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_axial_dipole_dynamo_bounds/tree/main/lean (checked with Lean 4, lake comparator, and nanoda). The five main theorems of the paper (Theorems 1 to 5, which keep their numbers, parts, and statements in version 2) are proved unconditionally across 51 compared statements using only Lean's three standard axioms, with no external results assumed and no custom axioms (the minor per-theorem scope notes from version 1 are listed in lean/README.md). Not formalized: Proposition 3.1 (variable diffusivity), Remarks 2 and 5, and Conjecture 6.2 (new in version 2), as well as the planetary applications, numerical simulations, figures, tables, and open questions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_axial_dipole_dynamo_bounds/

## Contents

- `paper/axial_dipole_dynamo_bounds_v2.pdf`: the paper (v2, 39 pages).
- `paper/axial_dipole_dynamo_bounds_v2.tex`: its LaTeX source.
- `paper/fig_asymmetry.pdf, paper/fig1_planetary_dissipation_oblateness.pdf, paper/fig3_kinematic_shell_bounds.pdf, paper/fig2_stratified_skin_attenuation.pdf, paper/fig4_nonlinear_mhd_cowling.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `third_party/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `third_party/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_axial_dipole_dynamo_bounds/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_axial_dipole_dynamo_bounds/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (111 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 21:59:08 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 21:59 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_axial_dipole_dynamo_bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_axial_dipole_dynamo_bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 21:55:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982068** (`2026-12-28 22:18:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_axial_dipole_dynamo_bounds/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_axial_dipole_dynamo_bounds/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 12:37:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982308** (`2026-12-30 12:43:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
