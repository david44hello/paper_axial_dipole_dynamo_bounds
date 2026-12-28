# No Uniform Axisymmetric Conductor Can Sustain an Axial Magnetic Dipole Without a Minimum Product of Flow and Field Asymmetry

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/FJRBL.VWZTM  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25730286  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25730285

## Abstract

Cowling proved in 1933 that the motion of a conducting fluid cannot maintain a magnetic field that is symmetric about an axis. How far from symmetric must a maintained field be? We consider an incompressible flow in an axisymmetric conductor with uniform magnetic diffusivity and an insulating exterior. We prove that an axial dipole can be maintained only if the product of the non-axisymmetric velocity, in the maximum norm, and the root mean square of the non-axisymmetric field is at least an explicit multiple of the dipole measured outside. This holds for every axisymmetric circulation and every differential rotation. If the fluid is viscous and its non-axisymmetric motion either sticks to the boundary or slips freely without net equatorial angular momentum, then a steady dynamo with a nonzero axisymmetric poloidal field dissipates more power than the least Ohmic dissipation compatible with any finite set of its axisymmetric external multipoles, and we bound the excess from below. We prove four further results, under the hypotheses stated in the theorems. (1) For finitely many prescribed external multipoles, we find the least Ohmic dissipation: in closed form for balls and spherical shells whose conductivity depends only on the radius, and for the dipole of a homogeneous triaxial ellipsoid; and as a finite quadratic form for variable conductivity in general bodies. This extends results of Parker (1972) and Gubbins (1975) for the homogeneous ball. (2) In spherical shells whose diffusivity depends on the radius, the radial velocity limits the poloidal energy relative to the magnetic energy in the fluid, whatever the toroidal flow is, if the product of the radial velocity and the gradient of the diffusivity is small enough. For uniform diffusivity, we bound the axisymmetric toroidal energy that differential rotation alone can maintain. (3) In bodies of any shape with variable, possibly unbounded conductivity, every dynamo whose Ohmic dissipation has an infinite integral over time satisfies a family of lower bounds for conductivity-weighted norms of the velocity, with the constant of the sharp Sobolev inequality. (4) In a spherical shell with purely zonal flow and radial diffusivity, the radial field of a rigidly drifting mode with azimuthal wavenumber $m\neq0$ falls off outward at least as fast as a potential field of degree $|m|$. If the rotation relative to the drift has one sign and stays away from zero, then the attenuation is exponential, measured by the product of the mode and its radial derivative at the inner boundary. We evaluate the least dissipation for Earth, Jupiter, Saturn, Mercury, and Ganymede, and we compare the bounds with simulations. The proof is computer-assisted in one place: a constant of the first result is enclosed in exact rational arithmetic (Appendix A.1, Step 4).

## Contents

- `paper/axial_dipole_dynamo_bounds_v1.pdf`: the paper (v1, 32 pages).
- `paper/axial_dipole_dynamo_bounds_v1.tex`: its LaTeX source.
- `paper/fig1_planetary_dissipation_oblateness.pdf, paper/fig2_stratified_skin_attenuation.pdf, paper/fig3_kinematic_shell_bounds.pdf, paper/fig4_nonlinear_mhd_cowling.pdf`: the figures.
- [`lean/`](lean/README.md): Lean 4 (`v4.37.1`) formalization of the five main theorems (51 compared statements; scope exceptions listed in `lean/README.md`).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `third_party/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](timestamps/v1-lean/SHA256SUMS.txt) (111 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 21:59:08 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 21:59 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 21:55:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982068** (`2026-12-28 22:18:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
