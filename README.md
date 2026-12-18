# Parameterized Twisted-Tower STNFS Separation & Local Smoothness Obstructions for Pairing-Friendly Curves

A complete, sorry-free **Lean 4 (`v4.35.0` + Mathlib)** formalization proving ten theorems (with no additional axioms) on defensive cryptographic parameter selection and concrete Special Tower Number Field Sieve (**STNFS**) security-margin separation across canonical pairing-friendly elliptic-curve families (`BN`, `BLS12`, `KSS18`, `KSS16`, `BLS24`, `BLS48`), focusing on why `BLS12-381` maintains a strict STNFS security margin over Ethereum `BN254` at fixed subgroup order $r \approx 2^{256}$.

Anchored to Kim and Barbulescu ([CRYPTO 2016 / ePrint 2015/1027](https://doi.org/10.1007/978-3-662-53018-4_20)), Barbulescu and Duquesne ([J. Cryptology 2019 / ePrint 2017/334](https://doi.org/10.1007/s00145-018-9280-5)), Guillevic ([PKC 2020 / ePrint 2019/885](https://doi.org/10.1007/978-3-030-45388-6_19)), and Botrel ([ePrint 2026/2831](https://eprint.iacr.org/2026/2831)), the formalization keeps **Theorems 1–9 100% unconditional** and isolates analytic smoothness strictly through explicit inline hypotheses in **Theorem 10**. (Recent machine-checked work in `kzoacn/math` (`ec-dlog-lean-v1`) proves a deterministic $L_q(1/2, c)$ general-curve ECDLP algorithm, but its existential constant satisfies $c \ge 18$ multitape / $c \ge 36$ single-tape—pushing naive crossover against Pollard-$\rho$ past $18{,}000$–$85{,}000$ bits and leaving STNFS in $\mathbb{F}_{p^k}^\times$ and Pollard-$\rho$ in $\mathbb{G}_1$ as the decisive concrete bottlenecks for deployed curves.)

- **Self-contained theorem statements:** [`Challenge.lean`](Challenge.lean) (287 lines, 18.1 KiB, Mathlib-only imports, zero custom types)
- **Full technical write-up:** [`PAPER.md`](PAPER.md)
- **Palomar metadata:** [`formalization.yaml`](formalization.yaml) & [`comparator.json`](comparator.json)

---

## Key Results at a Glance

| # | Lean Declaration (`StnfsTowerSeparation.*`) | Kind | Analytic Status | Summary |
|---|---|---|---|---|
| 1 | `pairing_family_identities` | Mixed | Unconditional | Universal $\mathbb{Q}[X]$ identities $r \mid (p+1-t)$, $r \mid \Phi_k(t-1)$, $r \mid \Phi_k(p)$, and $4p - t^2 = D y^2$ across all 6 families (`BN`, `BLS12`, `KSS18`, `KSS16`, `BLS24`, `BLS48`). |
| 2 | `deployed_curves_valid` | Formalizes | Unconditional | Concrete `BN254` and `BLS12-381` parameter certificates: exact evaluations, bit lengths ($254$/$381$/$255$), unconditional Pocklington primality of `bn254_p`, `bn254_r`, `bls12381_r`, $\mathbb{Q}(\sqrt{-2})$ inertness $(-2/p_{\mathrm{BN}}) = -1$, and exact cyclotomic orders $\operatorname{ord}_7(p_{\mathrm{BN}}) = 6$, $\operatorname{ord}_{15}(p_{\mathrm{BLS12}}) = 4$. |
| 3 | `special_pair_common_factor` | Formalizes | Unconditional | Kim–Barbulescu special polynomial pair $f = P_p \circ S$, $g = S - u$: proves $g \mid (f - p)$ in $\mathbb{Z}[X]$, $g \mid f$ in $(\mathbb{Z}/p\mathbb{Z})[X]$ and over any commutative ring $R$ annihilating $p$ (including twisted towers $S_R \in R[X]$), with exact degree formulas. |
| 4 | `tower_resultant_norm_bound` | New bound/obstruction (priority unknown where unresolved) | Unconditional | Exact bi-homogeneity $N_{c_1 f}(c_2 \phi) = c_1^{m\eta} c_2^{d_f \eta} N_f(\phi)$ and explicit closed-form Sylvester/root-product upper bounds on $|N_f(\phi) \cdot N_g(\phi)|$ for both untwisted ($f, g \in \mathbb{Z}[x]$) and twisted ($f, g \in (\mathbb{Z}[t])[x]$) STNFS towers over monic $h$ of degree $\eta$. |
| 5 | `fixed_subgroup_monotone_separation` | New bound/obstruction (priority unknown where unresolved) | Unconditional | At fixed embedding degree $k = \eta\kappa$ and fixed seed $U \ge 1$, the STNFS norm-product envelope $U^\eta E^{k(d+1)}$ is strictly increasing in $d = \deg P_p$ for all $E > 1$, yielding exact factor $E^{24}$ separating `BLS12` ($d = 6$) from `BN` ($d = 4$) across every tower split of $k = 12$. |
| 6 | `stnfs_vs_extnfs_crossover` | New bound/obstruction (priority unknown where unresolved) | Unconditional | Exact equivalence: STNFS norm product $p^{\eta/d} E^{k(d+1)}$ beats General Conjugation exTNFS $p^{\eta/2} E^{3k}$ iff $E < p^{1/(2\kappa d)}$ ($d \ge 3$); certifies `(6, 2)` crossover floors $p_{\mathrm{BN}}^{1/16} > 2^{15.8}$ and $p_{\mathrm{BLS12}}^{1/24} > 2^{15.8}$. |
| 7 | `amgm_asymptotic_constant_law` | New bound/obstruction (priority unknown where unresolved) | Unconditional | Exact real-algebraic optimality law: $3 c_B^2 = \frac{1}{\gamma} + \frac{2m}{m+1}(1 + 1/d)\gamma c_B \implies 2 c_B \ge (\frac{64}{9}\frac{m}{m+1}(1 + 1/d))^{1/3}$ with unique optimal $\gamma^*$, instantiating GNFS $(64/9)^{1/3}$, Conjugation exTNFS $(48/9)^{1/3}$, `BN` $(40/9)^{1/3}$, `BLS12` $(112/27)^{1/3}$, and strict monotone convergence to SNFS $(32/9)^{1/3}$. |
| 8 | `cm_splitting_obstruction` | New bound/obstruction (priority unknown where unresolved) | Unconditional | Exact sum-of-squares identities proving zero affine and projective roots in $\mathbb{F}_\ell$ for $P_{\mathrm{BN}}$ and $3 P_{\mathrm{BLS12}}$ at every prime $\ell \ge 5$ with $\ell \equiv 2 \pmod 3$, and for $980 P_{\mathrm{KSS16}}$ at every prime $\ell \ge 11$ with $\ell \equiv 3 \pmod 4$. |
| 9 | `bn_mod12_trichotomy_and_2adic_gap` | New bound/obstruction (priority unknown where unresolved) | Unconditional | (a) Exact `BN` mod-12 root-count trichotomy over $\mathbb{F}_\ell$ ($\ell \ge 5$ prime): $0$ for $\ell \equiv 5, 11 \pmod{12}$, **exact $2$** for $\ell \equiv 7 \pmod{12}$, $\in \{0, 4\}$ for $\ell \equiv 1 \pmod{12}$; (b) irreducibility of $3 P_{\mathrm{BLS12}} \equiv X^6 + X + 1$ over $\mathbb{F}_2$ and exact $2$-adic / $3$-adic valuation gap $v_2(F_{\mathrm{BN}}) = 2 \cdot \mathbf{1}_{2\mid b}$, $v_3(F_{\mathrm{BN}}) = 2 \cdot \mathbf{1}_{3\mid b}$ vs. $v_2(F_{3\mathrm{BLS12}}) = 0$ for all coprime $(a, b) \in \mathbb{Z}^2$. |
| 10 | `stnfs_security_separation_under_smoothness` | New bound/obstruction (priority unknown where unresolved) | Explicit inline hypotheses | (a) Under any smoothness-cost function strictly increasing in $\log N$, `BLS12` strictly exceeds `BN` at fixed seed $U \ge 1$ even after optimizing independently over arbitrary finite collections of $k = 12$ tower splits and parameter pairs $(E, \log B)$; (b) exact global minimum $c_{\mathrm{STNFS}}(d, m)$ and unique balanced optimum $c_S^* = 2 c_B^*$ of the Canfield–Erdős–Pomerance asymptotic log-cost model. |

---

## Original Highlights for Cryptographic Parameter Selection

1. **Separating Fixed-$r$ vs. Fixed-$Q$ Regimes (Theorems 5 & 7):** At fixed target field $Q = p^k$, higher polynomial degree $d = \deg P_p$ *decreases* the asymptotic STNFS constant $c_{\mathrm{STNFS}}(d, 1)$ from $(40/9)^{1/3}$ (`BN`) to $(112/27)^{1/3}$ (`BLS12`) toward SNFS $(32/9)^{1/3}$. Yet in real pairing deployments, subgroup security $r \approx U^{\varphi(k)} \approx 2^{256}$ fixes the seed magnitude $U$ rather than $Q$, causing `BLS12` to exceed `BN` by the exact norm-product factor $E^{24}$ across every tower split of $k = 12$ (and strictly in total cost under any monotone smoothness model, Theorem 10a).
2. **Twisted-Tower Generality (Theorems 2, 3 & 4):** Theorems 3 and 4 handle coefficients directly in the tower base ring $R = \mathbb{Z}[t]/(h(t))$ (covering non-coprime `(6, 2)` twisted towers such as Botrel `ePrint 2026/2831`), while Theorem 2 certifies the exact arithmetic prerequisites $p_{\mathrm{BN}} \equiv 7 \pmod 8$ ($\left(\frac{-2}{p_{\mathrm{BN}}}\right) = -1$), $\operatorname{ord}_7(p_{\mathrm{BN}}) = 6$, and $\operatorname{ord}_{15}(p_{\mathrm{BLS12}}) = 4$.
3. **CM Splitting Obstruction & Local $\ell = 2$ Smoothness Gap (Theorems 8 & 9):** Because half of all primes ($\ell \equiv 2 \pmod 3$) have zero roots for both $P_{\mathrm{BN}}$ and $3 P_{\mathrm{BLS12}}$, neither family is smoother than random integers in Murphy-$\alpha$. Nevertheless, `BN` retains a clean local smoothness edge over `BLS12`: for coprime $(a, b) \in \mathbb{Z}^2$, $v_2(F_{\mathrm{BN}}(a, b)) = 2$ whenever $2 \mid b$ (average $2/3$) and $v_3(F_{\mathrm{BN}}(a, b)) = 2$ whenever $3 \mid b$ (average $1/2$), whereas $3 P_{\mathrm{BLS12}} \equiv X^6 + X + 1 \pmod 2$ is irreducible over $\mathbb{F}_2$, forcing $v_2(F_{3\mathrm{BLS12}}(a, b)) = 0$ identically.
4. **Sieving = Linear Algebra Derived as a Theorem (Theorem 10b):** Formulating the Canfield–Erdős–Pomerance relation-collection constraint with independent sieving exponent $c_S$ and factor-base exponent $c_B$ proves that the global minimum of $\max(2 c_B, c_S)$ is $c_{\mathrm{STNFS}}(d, m)$ and is attained at a **unique** triple $(\gamma^*, c_B^*, c_S^*)$ satisfying $c_S^* = 2 c_B^*$.

---

## Scope & Transparent Boundaries

- **Machine-checked inside Lean 4 (no additional axioms):** All ten theorems in `Challenge.lean`, including unconditional Pocklington primality proofs of `bn254_p`, `bn254_r`, and `bls12381_r`, nested Mathlib `Polynomial.resultant` bounds over $\mathbb{C}$ via `IsAlgClosed.splits` and `resultant_eq_prod_eval`, quadratic-reciprocity splitting theorems, and exact CEP real optimization.
- **Outside scope (explicitly scoped in hypotheses or prose):** Primality of the 381-bit prime `bls12381_p` (certified separately in `bls12381-subgroup-pairing-lean`), elliptic-curve point-counting identities $\#E(\mathbb{F}_p) = p + 1 - t$ (we formalize the algebraic polynomial identities in $\mathbb{Q}[X]$), the analytic Canfield–Erdős–Pomerance / Dickman-$\rho$ smoothness density theorem itself (isolated as explicit inline hypotheses in Theorem 10), and end-to-end STNFS sieving / linear-algebra / individual-logarithm algorithms.

---

## Repository Layout

```text
Challenge.lean                                      # Self-contained 10-theorem specification (287 lines, Mathlib-only)
Solution.lean                                       # Complete sorry-free exports matching Challenge.lean verbatim
StnfsTowerSeparation/
  Defs.lean                                         # Exact mirror of definitions in Challenge.lean
  PairingFamilies.lean                              # Theorems 1–3 (6 pairing families, BN254/BLS12-381 certs, special pairs)
  TowerNormsAndOptimization.lean                    # Theorems 4–7 (tower resultant bounds, fixed-r separation, crossover, AM-GM)
  LocalObstructionsAndSmoothness.lean               # Theorems 8–10 (CM obstructions, mod-12 trichotomy, 2/3-adic gap, smoothness)
comparator.json                                     # Multi-kernel Palomar Comparator configuration
formalization.yaml                                  # Palomar v0.4 registry metadata
PAPER.md                                            # Full technical write-up and mathematical proofs
CITATION.cff / .zenodo.json                         # Citation and archival metadata
```

---

## Reproducing the Verification

Requires Lean 4 `v4.35.0` (see [`lean-toolchain`](lean-toolchain)):

```bash
# 1. Build all targets with warnings treated as errors
lake build --wfail

# 2. Verify axioms on all ten compared declarations (strictly [propext, Classical.choice, Quot.sound])
lake env lean --stdin << 'EOF'
import Solution
#print axioms StnfsTowerSeparation.pairing_family_identities
#print axioms StnfsTowerSeparation.deployed_curves_valid
#print axioms StnfsTowerSeparation.special_pair_common_factor
#print axioms StnfsTowerSeparation.tower_resultant_norm_bound
#print axioms StnfsTowerSeparation.fixed_subgroup_monotone_separation
#print axioms StnfsTowerSeparation.stnfs_vs_extnfs_crossover
#print axioms StnfsTowerSeparation.amgm_asymptotic_constant_law
#print axioms StnfsTowerSeparation.cm_splitting_obstruction
#print axioms StnfsTowerSeparation.bn_mod12_trichotomy_and_2adic_gap
#print axioms StnfsTowerSeparation.stnfs_security_separation_under_smoothness
EOF

# 3. Run multi-kernel Comparator locally (separate from any Palomar Registry sandboxed run)
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Locally, all ten theorems built with `lake build --wfail` (0 errors, 0 warnings), depended strictly on `[propext, Classical.choice, Quot.sound]`, and passed `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` across all six kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and `Lean default`: `Your solution is okay!`).

---

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, engineer linear-depth Pocklington primality certificates, and cross-check edge cases. All theorems are machine-checked in Lean 4 with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against `Challenge.lean` via multi-kernel `lake comparator --paranoid` (distinct from any Palomar Registry sandboxed verification).

---

## License

Apache License 2.0 — see [`LICENSE`](LICENSE).
