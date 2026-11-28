# Towards Moczurad--Zgliczynski at $N = 7$: Twenty Machine-Certified Equal-Mass Spatial 7-Body Central Configurations, Formal Perturbation Lower Bounds, and the Exact Centered-Octahedron Pitchfork Curve

[![Verify Spatial 7-Body Central Configurations](https://github.com/ivan-fr/spatial7-equal-mass-central-configurations-v2/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/spatial7-equal-mass-central-configurations-v2/actions/workflows/ci.yml)

**Machine-verified formal proofs in Lean 4.36.0 + Mathlib4 (19 audited theorems)**, **homotopy-free polynomial certification via `pandsysroots v0.34.0`**, and **independent 250-digit `mpmath` verification** advancing towards an equal-mass spatial $7$-body central-configuration classification beyond Moczurad and Zgliczynski's (2020) complete $N \le 6$ classifications.

---

## Main Results

### 1. Twenty Machine-Certified Equal-Mass Spatial 7-Body Central Configurations & Formal Perturbation Bounds (`Lean 4`)

Moczurad and Zgliczynski (*Celestial Mechanics and Dynamical Astronomy* 131:46, 2019; 132:56, 2020) proved complete equal-mass classifications in the plane up to $N = 7$ and in three dimensions for $N = 4$ ($1$ class), $N = 5$ ($4$ classes), and $N = 6$ ($9$ classes), leaving spatial $N = 7$ open.

In [`lean/Spatial7/TwentyEqualMassCertified.lean`](lean/Spatial7/TwentyEqualMassCertified.lean), we formally prove (`twenty_equal_mass_non_similar_3D_7body_central_configurations`) the existence of **20 pairwise non-similar** (modulo uniform scaling $s > 0$, arbitrary orthogonal isometries $O(3)$, translations, and arbitrary body relabelings $S_7$), **strictly three-dimensional** (non-coplanar, via nonzero signed tetrahedron volumes), and **14-dimensionally nondegenerate** equal-mass spatial 7-body Newtonian central configurations (`P01`--`P20`) satisfying all 21 exact Cartesian equations (`IsNewtonian7CC`):

- **Point-group distribution (9 groups, all achiral):** $1\,O_h$, $1\,D_{5h}$, $1\,C_{6v}$, $2\,D_{3h}$, $2\,C_{5v}$, $1\,C_{4v}$, $4\,C_{3v}$, $5\,C_{2v}$, $3\,C_s$.
- **Global minimum of $U\sqrt{I}$ (Morse index 0):** `P01` ($D_{5h}$ pentagonal bipyramid, $U\sqrt{I} \approx 38.2355925634$).
- **Lowest transition state (Morse index 1):** `P02` ($C_{2v}$ capped trigonal prism, $U\sqrt{I} \approx 38.2515985812$).
- **Stacked 6+1 configurations:** `P07` ($O_h$ centered regular octahedron), `P08` ($D_{3h}$ centered triangular prism), and `P12` ($C_{6v}$ regular hexagonal pyramid).
- **Formally verified perturbation lower bounds near equal masses (`lean/Spatial7/Perturbation20475.lean`):** Rather than invoking the implicit function theorem only in prose, we formally prove inside Lean 4.36.0's kernel—via weighted 14-to-21 reconstruction (`gauge14_reconstruction_21eq_M`), $(3/4)$-contractive Banach--Krawczyk continuation (`continue_cert_near_equal_mass`), rigid-action faithfulness (`areLabeledSimilarO3_of_rigid`, `areLabeledSimilarSO3_of_rigid`), and kernel-verified backtracking stabilizer upper bounds (`6,724` interval comparisons + `176` definite-sign `tetDet6Ivl` checks)—that there exists $\eta > 0$ such that for every mass vector $m$ with $|m_i - 1| < \eta$, there exist at least:
  - **$20$ unlabeled similarity classes** (`perturbation_20_non_similar_near_equal_mass`),
  - **$\sum_{k=1}^{20} 7!/|G_k| = 20{,}475$ labeled spatial 7-body central configurations modulo $O(3)$** (`perturbation_20475_labeled_O3_near_equal_mass`), and
  - **$\sum_{k=1}^{20} 7!/|G_k \cap SO(3)| = 40{,}950$ oriented labeled spatial 7-body central configurations modulo $SO(3)$** (`perturbation_40950_labeled_SO3_near_equal_mass`).

*Honest scope note:* Our Lean 4 theorems formally establish **lower bounds** ($\ge 20$ equal-mass classes, and $\ge 20{,}475$ / $\ge 40{,}950$ labeled configurations near equal masses). Unlike Moczurad and Zgliczynski's complete classifications for $N \le 6$, the statement that there are *exactly* $20$ equal-mass spatial $7$-body classes remains a numerical conjecture (supported by our 157,000-start multi-seed census, which found no 21st class). A rigorous global upper-bound completeness proof in 14 dimensions remains an open problem.

### 2. Exact $\mu$-Parameterized Centered-Octahedron $D_{4h} \to D_{2d}$ Pitchfork Curve (`Lean 4`)

For the 7-body centered square bipyramid with masses $(1, 1, 1, 1, m, m, \mu)$ ($m > 0$, $\mu \ge 0$), we formally prove in [`lean/Spatial7/CenteredOctahedronPitchfork.lean`](lean/Spatial7/CenteredOctahedronPitchfork.lean):

- **Centered regular octahedron for every $\mu \ge 0$ (`centered_regular_octahedron_is_cc`):** $(m=1, \zeta=0, z=1)$ satisfies all 21 Cartesian equations for every central mass $\mu \ge 0$.
- **Global $D_{4h}$ existence and uniqueness (`centered_d4h_exists_unique`):** For every $\mu \ge 0$ and every $m > 0$, there is a unique axial height $z > 0$ solving the centered $D_{4h}$ equation.
- **Exact $\mu$-independent transverse derivative (`centeredD2dG1_hasDerivAt_zero`):** The transverse $D_{2d}$ force derivative at $\zeta = 0$ is $(1/\sqrt{2} - 1/4) - 6 m z^2 (1 + z^2)^{-5/2}$, identically independent of $\mu$.
- **Unique global pitchfork curve, strict monotonicity, universal closed-form lower bounds, and exact $\mu \to \infty$ limit (`centered_pitchfork_exists_unique`, `centered_pitchfork_strictAnti_and_bounds`):** For every $\mu \ge 0$ there is a unique pitchfork $(z^*(\mu), m^*(\mu))$ with strict sign reversal; both $z^*(\mu)$ and $m^*(\mu)$ are strictly decreasing on $[0, \infty)$, satisfy
  $$1 < z^*(\mu) \le z^*(0) \approx 1.1397909762, \qquad \frac{4 - \sqrt{2}}{6} < m^*(\mu) \le m^*(0) \approx 0.4700258267,$$
  and converge as $\mu \to \infty$ to the exact closed-form limit $(1,\; (4 - \sqrt{2})/6) \approx (1,\; 0.4309644063)$.
- **Formal enclosure at equal central mass $\mu = 1$ (`centered_pitchfork_mu1_enclosure`):**
  $$1.05548 < z^*(1) < 1.05549, \qquad 0.44432 < m^*(1) < 0.44444.$$

### 3. Homotopy-Free Polynomial Subsystem Certification (`pandsysroots v0.34.0`)

[`src/main.rs`](src/main.rs) executes 12 homotopy-free polynomial benchmarks via `pandsysroots v0.34.0` (simultaneous sweeps of the Pandrosion rectangle step and the law of residues without homotopy) across three 7-body spatial families, with every real solution checked directly against all 21 Cartesian Newtonian equations (`max21err <= 2.66e-15`):

- **Centered generalized octahedron ($D_{2h}$, 6 variables):** achieves **complete `504/504` complex root certification** on three asymmetric mass triples (`(1, 2, 5; mu=1)` in `0.52s`, `(1, 0.3, 0.05; mu=0.5)` in `0.12s`, and `(1, 0.3, 0.05; mu=5.0)` in `0.12s` on our reference Apple M5 10-core CPU with `rustc 1.100.0 --release`; runtimes depend on hardware, whereas certification counts are deterministic), plus equal-mass `(1, 1, 1; mu=1)` (`288/360`).
- **Pentagon + 2 poles ($C_{5v}$, 4 variables):** certifies the exact `1 <-> 5` saddle-node cliff across $m_{C_{5v}}^* \approx 1.1384268451$ (recovering `P01`, `P11`, and `P13` at $m = 1$) and an asymmetric mass slice $(0.5, 0.2)$ (`102/144` partial affine bound).
- **Centered $D_{2d}$ octahedron (6 variables, $\mu = 1$):** certifies the `1 -> 3` pitchfork transition across $m^*(1) \approx 0.4443752621$ (`878--894/1200` partial affine bound).

---

## Repository Structure

```
.
|-- Cargo.toml                         # Rust crate depending on pandsysroots 0.34.0
|-- src/main.rs                        # 12 homotopy-free 7-body polynomial benchmarks
|-- verify_250digits.py                # Independent 250-digit mpmath verification
|-- lean/
|   |-- lean-toolchain                 # leanprover/lean4:v4.36.0
|   |-- lakefile.toml                  # Lean 4 package Spatial7
|   |-- Spatial7.lean                  # Root library import
|   `-- Spatial7/
|       |-- NewtonianModel7.lean       # 21-eq model, 14-to-21 reconstruction, Strictly3D7, AreSimilar7
|       |-- BanachEngine.lean          # Generic d-dim Newton-Banach contraction & nondegeneracy
|       |-- CenteredOctahedronPitchfork.lean  # Exact mu-parameterized pitchfork curve & mu=1 enclosure
|       |-- Gauge14Cert.lean           # Sound QIvl, 14x14 analytical Jacobian, AreSimilar7 cut witness
|       |-- TwentyEqualMassCertified.lean     # All 20 certificates + 190 pairwise cuts (decide +kernel)
|       |-- Perturbation20475.lean     # Formal mass-perturbation continuation & 20,475 / 40,950 bounds
|       `-- Audit.lean                 # #print axioms audit of all 19 core theorems
|-- paper/
|   |-- Spatial7_Equal_Mass_Central_Configurations.tex  # Pure-7-bit-ASCII AMS LaTeX preprint
|   `-- Spatial7_Equal_Mass_Central_Configurations.pdf  # Compiled PDF
`-- .github/workflows/ci.yml           # 4-tier CI (Lean 4, Rust, Python 250-digit, LaTeX)
```

---

## Reproducing All Four Verification Tiers

```bash
# 1. Lean 4.36.0 formal proofs & axiom audit (zero sorry/admit/native_decide)
cd lean && lake exe cache get && lake build Spatial7 && lake env lean Spatial7/Audit.lean

# 2. Rust pandsysroots v0.34.0 homotopy-free 12-benchmark suite
cargo run --release

# 3. Independent 250-digit mpmath verification
python3 verify_250digits.py

# 4. Pure-7-bit-ASCII LaTeX preprint build
cd paper && tectonic Spatial7_Equal_Mass_Central_Configurations.tex
```

## License

MIT License (see [`LICENSE`](LICENSE)).
