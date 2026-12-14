# Applied Hodge-Jacobi Computational Physics Special Series Vol. I - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0 (`AppliedHodgeVol1` + `AppliedHodgeVol1Audit`) 100% standalone formal verification archive for *Applied Hodge--Jacobi Computational Physics Special Series --- Volume I: Gauge-Invariant Discrete Magnetic Helicity, Arnold--Woltjer Spectral Bounds, Symplectic Yee--DEC Maxwell Integrators, Hodge-1 Flow Denoising, and Native-u32 SovereignQuadKernel64 Silicon* (`v1.6-Quad-Final`):

- **Preprint DOI (Live):** https://doi.org/10.5281/zenodo.25158842
- **Companion Software DOI (Live):** https://doi.org/10.5281/zenodo.25190363
- **Upstream Live Lean Anchors:** Hodge Vol. IV https://doi.org/10.5281/zenodo.25158601 (74/74, Preprint 10.5281/zenodo.25120328, SW 10.5281/zenodo.25153342) | Hodge Vol. III https://doi.org/10.5281/zenodo.25123807 (157/157) | Hodge Vol. II https://doi.org/10.5281/zenodo.25094684 (84/84) | Hodge Vol. I https://doi.org/10.5281/zenodo.25046523 (50/50) | TriBody Vol. IV https://doi.org/10.5281/zenodo.25009624 (66/66; Vols. I--IV: 249/249) | Foundry Anchor (QdVol7Core) https://doi.org/10.5281/zenodo.24883898 (95/95; Core + QD Vols. I--VII: 562/562) | Applied Vol. VIII https://doi.org/10.5281/zenodo.24626629
- **Archive Role:** 100% standalone single-file Lean 4.36.0 verification repository (zero Mathlib, zero cross-volume imports, and zero theorem overlap with QdVol7Core, TriBodyVol1..4, or HodgeVol1..4)
- **Kernel Audit:** Audited via `lake exe applied_hodge_vol1_audit` (`63/63` `KERNEL_ONLY` theorems in `generated/proof-manifest.json`, `0 sorry`, `0 Classical.choice`, `0 SAT_LRAT_CERT`, `0 native_decide`, verified via `lake env leanchecker -v AppliedHodgeVol1`)

## Core Paper Contracts (Appendix B Blueprint & Monograph Gates)
- `AppliedHodgeVol1.helicity_gauge_invariance_step` & `AppliedHodgeVol1.helicity_fwd_back_symmetry` (`IVV-APPHODGE-V1-01`, Def. 2.1 & Thm. 2.2)
- `AppliedHodgeVol1.arnold_woltjer_cleared_inequality` (`IVV-APPHODGE-V1-01`, Thm. 2.2 & Rem. 2.3)
- `AppliedHodgeVol1.yee_dec_symplectic_energy_step` & `AppliedHodgeVol1.yee_schur_cfl_positivity` (`IVV-APPHODGE-V1-02`, Thm. 3.1 & Cor. 3.2)
- `AppliedHodgeVol1.hodge1_tikhonov_minimizer_exact` & `AppliedHodgeVol1.solenoidal_projector_idempotent_algebra` (`IVV-APPHODGE-V1-03`, Prop. 4.1)
- `AppliedHodgeVol1.solinas_folding_exact` & `AppliedHodgeVol1.t3_cfl_abi_and_chronometry_exact` (`IVV-APPHODGE-V1-04`, Sec. 4.1 & Rem. 4.2)
- `AppliedHodgeVol1.ivv_apphodge_v1_01_gate .. AppliedHodgeVol1.ivv_apphodge_v1_04_gate` & `AppliedHodgeVol1.applied_hodge_v1_master_closure` (Table 4.2 Master Gates)

## Formalized Architecture (AppliedHodgeVol1.lean + AppliedHodgeVol1Audit)
- **Cubical Helicity & Arnold--Woltjer Bounds (`IVV-APPHODGE-V1-01`, Sec. 2):** Universal cubical `d_1 d_0 = 0` and `d_2 d_1 = 0` nilpotency, forward/backward Alexander--Whitney cup pairing symmetry, discrete gauge/harmonic annihilation (`H(A + d_0 chi + h, d_1 A) = H(A, d_1 A)`), cleared Arnold--Woltjer spectral inequality, `T^3(3)` linked-loop (`H = -1`, `||B||^2 = 10`) and integer Beltrami (`H = -108`, `||B||^2 = 378`) benchmarks, and Fourier axis vs. diagonal cup ratios.
- **Symplectic Yee--DEC Maxwell & Knuth--Dekker D106 (`IVV-APPHODGE-V1-02`, Sec. 3):** Exact monopole (`d_2 B = 0`) and discrete Gauss charge invariants, staggered modified Hamiltonian balance (`E_mod^{k+1} = E_mod^k`), Liouville/symplectic step, Schur-complement CFL positivity (`Delta t^2 ||K||_2^2 < 4`), `T^3(3)` CFL bifurcation curve, anisotropic multistep witness, covariant `*_L^2 = -I_6` pairing, and Knuth `twoSum` / Dekker--Veltkamp (`2^27 + 1`) / Newton inverse-sqrt identities.
- **Weighted Hodge-1 Denoising (`IVV-APPHODGE-V1-03`, Sec. 4):** Weighted `M_1 L_1` Gram self-adjointness, 3-subspace `M_1`-orthogonality (`im d_0`, `M_1^{-1} im d_1^T`, `H^1`), grad/curl subspace invariance, Tikhonov--Euler global minimizer & harmonic fixed-point preservation, monotone spectral contraction (all 12 Fig. 4.1 points + `tau = 0.25` witness), `T^3(3)` `L_1` eigenvalues `{0,3,6,9}`, and solenoidal projector idempotency (`P_sol^2 = P_sol`).
- **Native-u32 Silicon ABI, Solinas & Chronometry (`IVV-APPHODGE-V1-04`, Sec. 4.1):** Zero-padding 64-byte WGSL Sec. 14.4 `SovereignQuadKernel64` packet (`+12 B` & `+52 B` native `u32` Morton-30 subnormals), NIST SP 800-88 branchless `select()` wipe, `+56 B` `binary32` `L_TCL` quantization exact bound, complete 3-round `F_{2^{106}-117}` and 4-round `F_{2^{64}-59}` Solinas folding proofs, frozen IAU 2024 `L_TCL = 64839/10^14`, 4-edge Sagnac (`-132023521/1000 ps`), and `1,176` upstream Foundry audit.
- **AppliedHodgeVol1Audit (`applied_hodge_vol1_audit`):** Lake executable auditing all 63 `AppliedHodgeVol1.*` theorems via `Lean.collectAxioms` into `generated/proof-manifest.json`.

## Formal Scope (Strict Scope Boundary & Governance)
- **Governance (`ZERO_PRIZE_OR_CLAY_INSTITUTE_AFFILIATION`):** Strictly finite-lattice DEC cochains, algebraic/rational symplectic identities, and exact integer modular arithmetic; zero Millennium Problem or Clay Mathematics Institute claims.
- **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** All 63 audited theorems recorded in `generated/proof-manifest.json` (`0 sorry`, `0 Classical.choice`, `0 native_decide`).
- **Outside Lean Scope (Verified Classically & Numerically):** Floating-point Knuth--Dekker D106 vs. Float64 1,000-step Yee--DEC trajectories (`+15.99` peak / `+16.43` step-1000 decades gain) and dense Hodge-1 solvers verified independently in `verify_applied_hodge_vol1.py` (Preprint DOI `10.5281/zenodo.25158842`, Live Software DOI `10.5281/zenodo.25190363`).
- **Unified Foundry Baseline:** Advances the Unified Purist Foundry from `1,176` theorems across `23` live archives to `1,239` verified theorems across `24` archives.

## Build & Verify

    sha256sum -c SHA256SUMS
    lake build && lake exe applied_hodge_vol1_audit && lake env leanchecker -v AppliedHodgeVol1
# APPLIED-HODGE-VOL-I-SOLENOIDAL-MHD-HELICITY-Lean_Formalization
