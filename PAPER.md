# Parameterized Twisted-Tower STNFS Separation and Local Smoothness Obstructions for Pairing-Friendly Curves

**Author:** Saurabh Kumar ([ORCID: 0009-0004-7944-3492](https://orcid.org/0009-0004-7944-3492))  
**Formalization:** Lean 4 (`v4.35.0` + Mathlib), [`Challenge.lean`](Challenge.lean) & [`Solution.lean`](Solution.lean)  
**Repository:** `sorukumar/stnfs-tower-separation-lean`

---

## Abstract

Pairing-friendly elliptic curves of the Barreto–Naehrig (`BN`), Barreto–Lynn–Scott (`BLS12`, `BLS24`, `BLS48`), and Kachisa–Schaefer–Scott (`KSS16`, `KSS18`) families underpin production zero-knowledge proof systems, consensus signatures, and verifiable computation (`BN254` on Ethereum, `BLS12-381` on Ethereum consensus / Zcash / Filecoin, and `BLS24` / `KSS18` at higher margins). Concrete target-group security in $\mathbb{F}_{p^k}^\times$ is governed by the Special Extended Tower Number Field Sieve (**STNFS**), introduced by Kim and Barbulescu (`CRYPTO 2016`), refined for concrete parameter selection by Barbulescu and Duquesne (`J. Cryptology 2019`) and Guillevic (`PKC 2020`), and sharpened for non-coprime `(6, 2)` twisted towers by Botrel (`ePrint 2026/2831`). Meanwhile, recent machine-checked work on general-curve discrete logarithms (`kzoacn/math`, `ec-dlog-lean-v1`) establishes a deterministic $L_q(1/2, c)$ algorithm over arbitrary finite fields, but with existential constant bounded below by $c \ge 18$ (multitape) / $c \ge 36$ (single-tape), placing its naive crossover against Pollard-$\rho$ past $18{,}000$–$85{,}000$ bits and leaving STNFS in $\mathbb{F}_{p^k}^\times$ and Pollard-$\rho$ in $\mathbb{G}_1$ as the decisive bottlenecks for deployed pairing-friendly curves.

We present a complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization of ten theorems (with no additional axioms) establishing defensive parameter-selection foundations and algebraic STNFS security separation across all six canonical pairing families, with particular emphasis on why `BLS12-381` maintains a strict STNFS margin over Ethereum `BN254` at fixed subgroup order $r \approx 2^{256}$:

- **Theorems 1–9 are 100% unconditional** algebraic, number-theoretic, and real-optimization results:
  1. Universal $\mathbb{Q}[X]$ identities $r \mid (p + 1 - t)$, $r \mid \Phi_k(t - 1)$, $r \mid \Phi_k(p)$, and $4p - t^2 = D y^2$ across all six families (`BN`, `BLS12`, `KSS18`, `KSS16`, `BLS24`, `BLS48`) (Theorem 1).
  2. Concrete `BN254` and `BLS12-381` parameter certificates, including exact bit-length bounds, unconditional kernel-checked Pocklington primality of `bn254_p`, `bn254_r`, and `bls12381_r`, $\mathbb{Q}(\sqrt{-2})$ inertness $(-2 / p_{\mathrm{BN}}) = -1$ for Botrel's twisted tower, and exact cyclotomic multiplicative orders modulo $7$ and $15$ (Theorem 2).
  3. The Kim–Barbulescu special polynomial pair common-factor theorem over $\mathbb{Z}[X]$, $(\mathbb{Z}/p\mathbb{Z})[X]$, and arbitrary commutative rings $R$ annihilating $p$ (covering twisted tower polynomials $S_R \in R[X]$) with exact degree formulas (Theorem 3).
  4. Exact bi-homogeneity and explicit closed-form Sylvester/root-product tower resultant norm bounds $|N_f(\phi) \cdot N_g(\phi)| \le C \cdot (M_f M_g)^{m\eta} \cdot E^{\eta(d_f + d_g)}$ for both untwisted ($f, g \in \mathbb{Z}[x]$) and twisted ($f, g \in (\mathbb{Z}[t])[x]$) STNFS towers (Theorem 4).
  5. Fixed-subgroup-order monotone separation: at fixed embedding degree $k = \eta\kappa$ and fixed seed magnitude $U \ge 1$, the STNFS norm-product envelope $U^\eta E^{k(d+1)}$ is strictly increasing in $d = \deg P_p$ for every $E > 1$, yielding an exact $E^{24}$ separation between `BLS12` ($d = 6$) and `BN` ($d = 4$) across every tower split of $k = 12$ (Theorem 5).
  6. Exact STNFS vs. General Conjugation exTNFS norm-product crossover equivalence $E < p^{1/(2\kappa d)}$, together with concrete `(6, 2)` crossover floors $p_{\mathrm{BN}}^{1/16} > 2^{15.8}$ and $p_{\mathrm{BLS12}}^{1/24} > 2^{15.8}$ (Theorem 6).
  7. An exact real-algebraic AM-GM optimality law unifying GNFS ($d = 1 \mapsto (64/9)^{1/3}$), Conjugation exTNFS ($d = 2 \mapsto (48/9)^{1/3}$), `BN` ($d = 4 \mapsto (40/9)^{1/3}$), `BLS12` ($d = 6 \mapsto (112/27)^{1/3}$), and SNFS ($(32/9)^{1/3}$ as $d \to \infty$), proving unique attainment at $\gamma^*$ and explaining mathematically why fixed-$Q$ asymptotics decrease in $d$ while fixed-$r$ concrete security strictly increases in $d$ (Theorem 7).
  8. **Original Universal CM Splitting Obstruction:** Exact sum-of-squares identities $P_{\mathrm{BN}}(x) = (6x^2 + 3x + 1)^2 + 3x^2$, $12 P_{\mathrm{BLS12}}(x) = 3(x + 1)^2 + ((x - 1)(2x^2 - 1))^2$, and $980 P_{\mathrm{KSS16}}(x) = (x^5 + x^4 + 24x + 38)^2 + (2x^4 + 7x + 41)^2$ proving zero affine and projective roots over $\mathbb{F}_\ell$ for `BN` and `BLS12` at every prime $\ell \ge 5$ with $\ell \equiv 2 \pmod 3$, and for `KSS16` at every prime $\ell \ge 11$ with $\ell \equiv 3 \pmod 4$ (Theorem 8).
  9. **Original BN Mod-12 Trichotomy and 2/3-adic Valuation Gap:** Exact root count of $P_{\mathrm{BN}}$ in $\mathbb{F}_\ell$ for every prime $\ell \ge 5$ ($0$ when $\ell \equiv 5, 11 \pmod{12}$; **exact $2$** when $\ell \equiv 7 \pmod{12}$; $\in \{0, 4\}$ when $\ell \equiv 1 \pmod{12}$), coupled with exact homogeneous valuations $v_2(F_{\mathrm{BN}}(a, b)) = 2 \cdot \mathbf{1}_{2 \mid b}$ and $v_3(F_{\mathrm{BN}}(a, b)) = 2 \cdot \mathbf{1}_{3 \mid b}$ versus $\mathbb{F}_2$-irreducibility of $3 P_{\mathrm{BLS12}} \equiv X^6 + X + 1 \pmod 2$ forcing $v_2(F_{3\mathrm{BLS12}}(a, b)) = 0$ for every coprime pair $(a, b) \in \mathbb{Z}^2$ (Theorem 9).
- **Theorem 10 isolates analytic smoothness strictly via explicit inline hypotheses** (no hidden axioms and no custom types in `Challenge.lean`), proving: (a) strict fixed-$r$ cost separation of `BLS12` over `BN` under any cost function strictly increasing in log-norm-product, preserved even when optimizing independently over arbitrary nonempty finite collections of $k = 12$ tower splits and parameter pairs $(E, \log B)$; and (b) the exact global minimum and **unique** balanced optimum $c_S^* = 2 c_B^*$ of the Canfield–Erdős–Pomerance (CEP) asymptotic relation-collection model, deriving Sieving = Linear Algebra balance as a theorem rather than an assumption.

---

## 1. Cryptographic Context: Fixed-$r$ vs. Fixed-$Q$ Security Regimes

Pairing-based protocols target a fixed elliptic-curve subgroup security level—typically $r \approx 2^{256}$ for $\approx 128$-bit Pollard-$\rho$ resistance in $\mathbb{G}_1$—while simultaneously requiring discrete logarithms in $\mathbb{F}_{p^k}^\times$ to exceed that threshold. A recurring source of confusion in pairing-curve parameter selection is the opposite sign of the degree $d = \deg P_p$ across two distinct regimes:

- **Regime B (Fixed Target Field Size $Q = p^k$, Asymptotic Medium-Prime Limit):** For fixed $Q = p^k$ and unconstrained $\kappa$, Kim and Barbulescu (`CRYPTO 2016`) showed that STNFS lowers the $L_Q(1/3, c)$ exponent constant monotonically in $d = \deg P_p$:
  $$c_{\mathrm{STNFS}}(d, m) = \left(\frac{64}{9} \cdot \frac{m}{m + 1} \cdot \left(1 + \frac{1}{d}\right)\right)^{1/3},$$
  dropping from $(64/9)^{1/3} \approx 1.9230$ (GNFS, $d = 1$) and $(48/9)^{1/3} \approx 1.7472$ (Conjugation exTNFS, $d = 2$) to $(40/9)^{1/3} \approx 1.6441$ (`BN`, $d = 4$) and $(112/27)^{1/3} \approx 1.6068$ (`BLS12`, $d = 6$), converging to the SNFS constant $(32/9)^{1/3} \approx 1.5263$ as $d \to \infty$ (Theorem 7).
- **Regime A (Fixed Subgroup Security $r \approx 2^{256}$, Deployed Curve Selection):** On an embedding-degree-$k$ family with $\deg r = \varphi(k)$ and $\rho = d / \varphi(k)$, fixing $r \approx U^{\varphi(k)}$ fixes the seed magnitude $U \approx r^{1/\varphi(k)}$ *independently of $d$*. Consequently, the prime grows as $p \approx U^d \approx r^\rho$: `BN254` ($\rho = 1, d = 4$) has a 254-bit prime ($Q = p^{12} \approx 2^{3043}$), whereas `BLS12-381` ($\rho = 3/2, d = 6$) has a 381-bit prime ($Q = p^{12} \approx 2^{4568}$). Because the coefficient factor $|u|^\eta$ in the STNFS norm product is identical for `BN` and `BLS12` at equal seed magnitude while the sieving factor scales as $E^{k(d+1)}$, `BLS12` exceeds `BN` by the exact factor $E^{24}$ for **every** tower split $(\eta, \kappa)$ of $k = 12$ and every $E > 1$ (Theorem 5).

In supplementary numerical Dickman-$\rho$ probes (external to the Lean formalization, matching Guillevic `PKC 2020` and Botrel `ePrint 2026/2831`), the optimal non-coprime `(6, 2)` tower split yields $\approx 98.4$ abstract log$_2$-ops for `BN254` (vs. Botrel's refined estimate of $95.4$ bits) compared to $\approx 119.0$ abstract log$_2$-ops for `BLS12-381` (vs. Botrel's $120.4$ bits)—a concrete $\sim 20$–$25$-bit security margin directly driven by the algebraic $E^{24}$ norm-product gap and reinforced by the local $\ell = 2$ smoothness gap proved in Theorem 9.

**Relation to `kzoacn/math` (`ec-dlog-lean-v1`):** While `ec-dlog-lean-v1` is a landmark machine-checked proof (verified by `Nanoda` and `con-leche` with standard axioms) of a uniform single-tape deterministic $L_q(1/2, c)$ ECDLP algorithm over arbitrary finite fields, its constant $c$ is existential with machine-checked lower bound $c \ge 18$ (multitape) / $c \ge 36$ (single-tape). Solving $c\sqrt{n \log_2 n} < n/2$ (ignoring lower-order $2^{O(\sqrt{n/\log n})}$ prefactors) places naive crossover against Pollard-$\rho$ past $n \ge 18{,}357$ bits ($c = 18$) and $n \ge 84{,}879$ bits ($c = 36$). Thus STNFS in $\mathbb{F}_{p^k}^\times$ and Pollard-$\rho$ in $\mathbb{G}_1$ remain the decisive security criteria for all deployed 256-bit to 512-bit pairing-friendly curves.

---

## 2. Universal Pairing Families, Concrete Certificates, and Special Pairs (Theorems 1–3)

### 2.1 Six Canonical Parameterized Families (`pairing_family_identities`)

Theorem 1 certifies all four structural polynomial identities in $\mathbb{Q}[X]$ simultaneously across all six canonical families:

| Family | $k$ | $\varphi(k)$ | CM $D$ | $\deg p$ | $\deg r$ | $\rho$ | $r(u)$ | $t(u)$ | $y(u)$ in $4p - t^2 = D y^2$ |
|---|---:|---:|---:|---:|---:|---:|---|---|---|
| **BN** | 12 | 4 | 3 | 4 | 4 | $1$ | $36u^4+36u^3+18u^2+6u+1$ | $6u^2+1$ | $6u^2+4u+1$ |
| **BLS12** | 12 | 4 | 3 | 6 | 4 | $3/2$ | $u^4-u^2+1$ | $u+1$ | $\frac{1}{3}(u-1)(2u^2-1)$ |
| **KSS18** | 18 | 6 | 3 | 8 | 6 | $4/3$ | $\frac{1}{343}(u^6+37u^3+343)$ | $\frac{1}{7}(u^4+16u+7)$ | $\frac{1}{21}(5u^4+14u^3+94u+259)$ |
| **KSS16** | 16 | 8 | 1 | 10 | 8 | $5/4$ | $\frac{1}{61250}(u^8+48u^4+625)$ | $\frac{1}{35}(2u^5+41u+35)$ | $\frac{1}{35}(u^5+5u^4+38u+120)$ |
| **BLS24** | 24 | 8 | 3 | 10 | 8 | $5/4$ | $u^8-u^4+1$ | $u+1$ | $\frac{1}{3}(u-1)(2u^4-1)$ |
| **BLS48** | 48 | 16 | 3 | 18 | 16 | $9/8$ | $u^{16}-u^8+1$ | $u+1$ | $\frac{1}{3}(u-1)(2u^8-1)$ |

**Proof strategy.** Mathlib's `Polynomial.cyclotomic k ℚ` is evaluated explicitly for $k \in \{12, 16, 18, 24, 48\}$ via `cyclotomic_six`, `cyclotomic_expand_eq_cyclotomic`, and `cyclotomic_prime_pow_eq_geom_sum`. For `KSS18`, $(t-1)^3 \equiv -u^3 - 18 \pmod{r_{18}}$ reduces $\Phi_{18}(t-1) \equiv 0 \pmod{r_{18}}$ in one quadratic step; for `KSS16`, repeated squaring $(t-1)^2 \equiv -\frac{1}{175}(4u^6 + 117u^2) \pmod{r_{16}}$ and $(t-1)^4 \equiv -\frac{1}{7}(u^4 + 24) \pmod{r_{16}}$ collapses $\Phi_{16}(t-1) = (t-1)^8 + 1$ to $1250 r_{16}$. Finally, the general congruence lemma $r \mid (a - b) \implies r \mid (f \circ a - f \circ b)$ derives $r \mid \Phi_k(p)$ from $r \mid (p + 1 - t)$ and $r \mid \Phi_k(t - 1)$ in one line for every family—avoiding degree-272 polynomial expansion on `BLS48`.

### 2.2 Concrete `BN254` and `BLS12-381` Certificates (`deployed_curves_valid`)

Evaluating `bnP`, `bnR` at Ethereum's $u_{\mathrm{BN}} = 4965661367192848881$ and `bls12P`, `bls12R` at Zcash/Ethereum's $u_{\mathrm{BLS12}} = -\texttt{0xd201000000010000}$, Theorem 2 certifies unconditionally:
- Exact polynomial evaluations and tight bit-length windows: $2^{253} < p_{\mathrm{BN}}, r_{\mathrm{BN}} < 2^{254}$, $2^{380} < p_{\mathrm{BLS12}} < 2^{381}$, and $2^{254} < r_{\mathrm{BLS12}} < 2^{255}$.
- Unconditional kernel-checked primality `Nat.Prime bn254_p`, `Nat.Prime bn254_r`, and `Nat.Prime bls12381_r` via compact Pocklington certificates backed by elaboration-time linear-depth binary modular exponentiation proof terms (zero `native_decide`). (Primality of the 381-bit prime `bls12381_p` is not re-proved in this repository; it is certified separately in `bls12381-subgroup-pairing-lean`.)
- Congruence and twisted-tower arithmetic matching Botrel (`ePrint 2026/2831`): $p_{\mathrm{BN}} \equiv 7 \pmod{12}$, $p_{\mathrm{BLS12}} \equiv 7 \pmod{12}$, $p_{\mathrm{BN}} \equiv 7 \pmod 8$, yielding $\left(\frac{-2}{p_{\mathrm{BN}}}\right) = -1$ and $\neg \mathrm{IsSquare}(-2 : \mathbb{Z}/p_{\mathrm{BN}}\mathbb{Z})$ (certifying $\mathbb{Q}(\sqrt{-2})$ inertness over $\mathbb{F}_{p_{\mathrm{BN}}}$), alongside exact multiplicative orders $\operatorname{ord}_7(p_{\mathrm{BN}}) = 6$ ($p_{\mathrm{BN}}^6 \equiv 1$, $p_{\mathrm{BN}}^2, p_{\mathrm{BN}}^3 \not\equiv 1 \pmod 7$) and $\operatorname{ord}_{15}(p_{\mathrm{BLS12}}) = 4$ ($p_{\mathrm{BLS12}}^4 \equiv 1$, $p_{\mathrm{BLS12}}^2 \not\equiv 1 \pmod{15}$).

### 2.3 Special Polynomial Pair Common Factor (`special_pair_common_factor`)

For any $P_p, S \in \mathbb{Z}[X]$ and $u \in \mathbb{Z}$ with $p = P_p(u)$, setting $f = P_p \circ S$ and $g = S - u$, Theorem 3 proves $g \mid (f - p)$ already in $\mathbb{Z}[X]$, hence $g \mid f$ in $(\mathbb{Z}/p\mathbb{Z})[X]$ and over **any** commutative ring $R$ with $(p : R) = 0$. Crucially for twisted towers (such as Botrel's `(6, 2)` construction where $R = \mathbb{F}_p[t]/(h(t))$ and $S_R \in R[X]$ has coefficients in the base extension ring rather than $\mathbb{Z}$), Theorem 3 proves $(S_R - u) \mid (P_p \circ S_R)$ in $R[X]$ for every $S_R \in R[X]$, with exact degree formulas $\deg(S_R - u) = \deg S_R$ ($\deg S_R > 0$) and $\deg(P_p \circ S_R) = \deg P_p \cdot \deg S_R$ whenever $\operatorname{lc}(P_p) \cdot \operatorname{lc}(S_R)^{\deg P_p} \ne 0$ in $R$.

---

## 3. Tower Resultant Bounds, Fixed-$r$ Separation, Crossover, and AM-GM Optimality (Theorems 4–7)

### 3.1 Bi-Homogeneity and Closed-Form Sylvester/Root-Product Bound (`tower_resultant_norm_bound`)

Let $h \in \mathbb{Z}[t]$ be monic of degree $\eta \ge 1$ with $\|h\|_\infty \le H$, and define the STNFS tower norm of $\phi(t, x) \in (\mathbb{Z}[t])[x]$ against $f(t, x) \in (\mathbb{Z}[t])[x]$ via nested Mathlib Sylvester resultants:
$$N_f(\phi) := \operatorname{Res}_t\big(h(t),\; \operatorname{Res}_x(f, \phi; d_f, m)\big) \in \mathbb{Z}.$$

Theorem 4 proves three unconditional facts:
1. **Exact bi-homogeneity:** For all $c_1, c_2 \in \mathbb{Z}$ and all $d_f, m \in \mathbb{N}$,
   $$N_{c_1 f}(c_2 \phi) = c_1^{m\eta} \cdot c_2^{d_f \eta} \cdot N_f(\phi).$$
2. **Untwisted tower norm-product bound ($f, g \in \mathbb{Z}[x]$):** Setting $B_h := \eta (1 + H)^{\eta - 1}$, for $\|f\|_\infty \le M_f$, $\|g\|_\infty \le M_g$, and $\phi(t, x) = \sum_j A_j(t) x^j$ with $\deg_t A_j < \eta$ and $\|A_j\|_\infty \le E$:
   $$|N_f(\phi) \cdot N_g(\phi)| \le \Big((d_f + m)!\,(d_g + m)!\, B_h^{d_f + d_g}\Big)^\eta \cdot (M_f M_g)^{m\eta} \cdot E^{\eta(d_f + d_g)}.$$
3. **Twisted tower norm-product bound ($f, g \in (\mathbb{Z}[t])[x]$ with $\deg_t < \eta$):**
   $$|N_f(\phi) \cdot N_g(\phi)| \le \Big((d_f + m)!\,(d_g + m)!\, B_h^{d_f + d_g + 2m}\Big)^\eta \cdot (M_f M_g)^{m\eta} \cdot E^{\eta(d_f + d_g)}.$$

*Proof sketch.* Mapping into $\mathbb{C}$ via `resultant_map_map`, monic $h$ splits over $\mathbb{C}$ (`IsAlgClosed.splits`) into $\eta$ roots $\alpha$ counted with multiplicity, and `resultant_eq_prod_eval` gives $N_f(\phi) = \prod_{\alpha} \operatorname{Res}_x(f(\alpha, x), \phi(\alpha, x); d_f, m)$. By Cauchy's root bound, every complex root satisfies $|\alpha| \le 1 + H$, so $|A_j(\alpha)| \le E B_h$. Expanding the $(d_f + m) \times (d_f + m)$ Sylvester determinant via Leibniz's formula (`Matrix.det_apply`) splits the $d_f$ columns of $\phi(\alpha, x)$ from the $m$ columns of $f(\alpha, x)$, yielding the exact bi-homogeneous exponents $(M_f M_g)^{m\eta} E^{\eta(d_f + d_g)}$. $\square$

### 3.2 Fixed-Subgroup Monotone Separation & STNFS/exTNFS Crossover (Theorems 5–6)

Specializing to linear sieving ($m = 1$) and special pair $(d_f = d\kappa, d_g = \kappa, M_f = O(1), M_g \approx U)$ over $k = \eta\kappa$ defines the norm-product envelope
$$\mathrm{stnfsNormEnvelope}(\eta, \kappa, d, U, E) = U^\eta \cdot E^{\eta\kappa(d + 1)}.$$

- **Theorem 5 (`fixed_subgroup_monotone_separation`):** For all $\eta, \kappa > 0$, $U \ge 1$, $E > 1$, and $d_1 < d_2$, the envelope ratio is identically $E^{\eta\kappa(d_2 - d_1)} > 1$ and the log-norm gap is $\eta\kappa(d_2 - d_1)\log E > 0$. In particular, for **every** tower split $\eta\kappa = 12$, `BLS12` ($d = 6$) exceeds `BN` ($d = 4$) by the exact factor $E^{24}$.
- **Theorem 6 (`stnfs_vs_extnfs_crossover`):** Comparing STNFS norm product $p^{\eta/d} E^{\eta\kappa(d+1)}$ against General Conjugation exTNFS $p^{\eta/2} E^{3\eta\kappa}$ for $p > 1$, $E > 0$, $\eta, \kappa \ge 1$, $d \ge 3$ gives the exact equivalence:
  $$p^{\eta/d} E^{\eta\kappa(d+1)} < p^{\eta/2} E^{3\eta\kappa} \iff E < p^{\frac{1}{2\kappa d}}.$$
  For the optimal `(6, 2)` tower ($\kappa = 2$), Theorem 6 certifies $p_{\mathrm{BN}}^{1/16} > 2^{79/5} = 2^{15.8}$ and $p_{\mathrm{BLS12}}^{1/24} > 2^{79/5} = 2^{15.8}$, confirming that practical sieving bounds ($E \in [2^{7.2}, 2^{9.0}]$) lie orders of magnitude inside the STNFS-dominant regime.

### 3.3 Exact AM-GM Asymptotic Constant Law (`amgm_asymptotic_constant_law`)

Let $A = \frac{2m}{m+1}(1 + \frac{1}{d})$ for $d > 0$, $m \ge 1$. Multiplying the balanced STNFS relation $3 c_B^2 = \frac{1}{\gamma} + A \gamma c_B$ by $4 A c_B \gamma > 0$ completes the square identically:
$$(2 A c_B \gamma - 3 c_B^2)^2 = c_B (9 c_B^3 - 4 A) \ge 0 \implies (2 c_B)^3 \ge \frac{32}{9} A = \frac{64}{9}\frac{m}{m + 1}\left(1 + \frac{1}{d}\right).$$
Theorem 7 proves $2 c_B \ge c_{\mathrm{STNFS}}(d, m)$ with unique attainment at $\gamma^* = \frac{3 c_B^*}{2 A}$, instantiates exact rational radicands at $m = 1$ ($64/9$, $48/9$, $40/9$, $112/27$), proves strict monotone decrease in $d$, and proves `Filter.Tendsto` convergence to the SNFS constant $(32/9)^{1/3}$ as $d \to \infty$.

---

## 4. Original Local Smoothness Theory: CM Obstructions, BN Mod-12 Trichotomy, and the 2/3-adic Valuation Gap (Theorems 8–9)

### 4.1 Universal CM Splitting Obstruction (`cm_splitting_obstruction`)

From the cleared integer polynomials $P_{\mathrm{BN}}(x) = 36x^4 + 36x^3 + 24x^2 + 6x + 1$, $3 P_{\mathrm{BLS12}}(x) = x^6 - 2x^5 + 2x^3 + x + 1$, and $980 P_{\mathrm{KSS16}}(x) = x^{10} + 2x^9 + 5x^8 + 48x^6 + 152x^5 + 240x^4 + 625x^2 + 2398x + 3125$, Theorem 8 certifies three exact sum-of-squares identities in $\mathbb{Z}[X]$:
$$\begin{aligned}
P_{\mathrm{BN}}(x) &= (6x^2 + 3x + 1)^2 + 3 x^2, \\
12 P_{\mathrm{BLS12}}(x) &= 3(x + 1)^2 + \big((x - 1)(2x^2 - 1)\big)^2, \\
980 P_{\mathrm{KSS16}}(x) &= (x^5 + x^4 + 24x + 38)^2 + (2x^4 + 7x + 41)^2.
\end{aligned}$$
By quadratic reciprocity, $\left(\frac{-3}{\ell}\right) = \left(\frac{\ell}{3}\right) = -1$ for every prime $\ell \ge 5$ with $\ell \equiv 2 \pmod 3$, obstructing all roots of $P_{\mathrm{BN}}$ and $3 P_{\mathrm{BLS12}}$ in $\mathbb{F}_\ell$ (and since their leading coefficients $36$ and $1$ are nonzero mod $\ell$, obstructing all projective roots in $\mathbb{P}^1(\mathbb{F}_\ell)$). For `KSS16`, the explicit $\mathbb{Z}[X]$ Bézout identity
$$(-2x^3 + 26x^2 - 10x + 123)(x^5 + x^4 + 24x + 38) + (x^4 - 12x^3 - 8x^2 - 60x - 16)(2x^4 + 7x + 41) = 4018 = 2 \cdot 7^2 \cdot 41$$
prevents simultaneous vanishing of both squares for every prime $\ell \ge 11$ with $\ell \equiv 3 \pmod 4$ (where $\left(\frac{-1}{\ell}\right) = -1$ and $\ell \notin \{2, 7, 41\}$).

**Cryptanalytic nuance:** Because half of all primes ($\ell \equiv 2 \pmod 3$) are completely obstructed, *neither* `BN` nor `BLS12` is smoother than random integers in Murphy-$\alpha$ (external symbolic probes over $\ell \le 97$ give $\alpha(P_{\mathrm{BN}}) \approx +0.93$ vs. $\alpha(3 P_{\mathrm{BLS12}}) \approx +2.13$, matching Botrel `ePrint 2026/2831`'s observation that CM pairing polynomials incur a positive $\alpha$ penalty). Yet `BN` remains strictly smoother than `BLS12` locally for two exact algebraic reasons certified in Theorem 9.

### 4.2 Exact BN Mod-12 Trichotomy and 2/3-adic Valuation Gap (`bn_mod12_trichotomy_and_2adic_gap`)

1. **Mod-12 Root-Count Trichotomy:** For every prime $\ell \ge 5$:
   - If $\ell \equiv 5, 11 \pmod{12}$, then $\ell \equiv 2 \pmod 3$, giving **0 roots** (Theorem 8).
   - If $\ell \equiv 1, 7 \pmod{12}$, then $\left(\frac{-3}{\ell}\right) = +1$, so choosing $s \in \mathbb{F}_\ell$ with $s^2 = -3$ factors
     $$P_{\mathrm{BN}}(x) = \big(6x^2 + (3 + s)x + 1\big)\big(6x^2 + (3 - s)x + 1\big)$$
     into two quadratics with disjoint root sets and discriminants $\Delta_\pm = (3 \pm s)^2 - 24$ satisfying
     $$\Delta_+ \cdot \Delta_- = 432 = 3 \cdot 12^2 \ne 0 \quad \text{in } \mathbb{F}_\ell.$$
     - When $\ell \equiv 7 \pmod{12}$, $\left(\frac{3}{\ell}\right) = -1$, so `quadraticChar` forces exactly one of $\Delta_+, \Delta_-$ to be a square, yielding **exact root count $2$**.
     - When $\ell \equiv 1 \pmod{12}$, $\left(\frac{3}{\ell}\right) = +1$, so $\Delta_+$ and $\Delta_-$ share the same quadratic character, yielding **root count $\in \{0, 4\}$**.
2. **Exact 2-adic / 3-adic Valuation Gap:** For every coprime integer pair $(a, b) \in \mathbb{Z}^2$ (`Int.gcd a b = 1`):
   - On `BN`, $F_{\mathrm{BN}}(a, b) = 36a^4 + 36a^3 b + 24a^2 b^2 + 6ab^3 + b^4 > 0$ satisfies $v_2(F_{\mathrm{BN}}(a, b)) = 2$ when $2 \mid b$ ($F_{\mathrm{BN}} \equiv 4 \pmod 8$) and $0$ when $2 \nmid b$, and $v_3(F_{\mathrm{BN}}(a, b)) = 2$ when $3 \mid b$ ($F_{\mathrm{BN}} \equiv 9 \pmod{27}$) and $0$ when $3 \nmid b$ (giving expected valuations $\mathbb{E}[v_2] = 2/3$ and $\mathbb{E}[v_3] = 1/2$ over primitive pairs).
   - On `BLS12`, Theorem 9 proves `Irreducible (bls12P3Int.map (Int.castRingHom (ZMod 2)))` (irreducibility of $X^6 + X + 1$ over $\mathbb{F}_2$) and $2 \nmid F_{3\mathrm{BLS12}}(a, b)$ ($v_2 = 0$) for **every** coprime pair $(a, b) \in \mathbb{Z}^2$ ($\mathbb{E}[v_2] = 0$).

---

## 5. Conditional Smoothness Separation and CEP Optimization (Theorem 10)

Theorem 10 (`stnfs_security_separation_under_smoothness`) keeps analytic smoothness assumptions strictly explicit in its type signature (no custom structures and no hidden axioms):

1. **Fixed-$r$ Separation under Monotone Smoothness Cost:** For any smoothness-cost function $\mathrm{cost} : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ strictly increasing in its first argument ($\log N$), any fixed seed $U \ge 1$, any nonempty finite set $T$ of $k = 12$ tower splits $(\eta, \kappa)$, and any nonempty finite grid $S$ of parameter pairs $(E, \log B)$ with $E > 1$, there exists a `BN` configuration $(t_1, p_1) \in T \times S$ whose cost is strictly lower than the `BLS12` cost at **every** $(t_2, p_2) \in T \times S$. Independently optimizing the tower split and sieving parameters cannot erase the $E^{24}$ norm-product gap.
2. **Exact CEP Asymptotic Minimization & Optimality of Balanced Sieving:** Under the Canfield–Erdős–Pomerance relation-collection constraint with independent sieving exponent $c_S > 0$, factor-base exponent $c_B > 0$, and tower-balance parameter $\gamma > 0$,
   $$c_B + \frac{1}{3 c_B}\left(\frac{1}{\gamma} + \frac{m}{m + 1}\left(1 + \frac{1}{d}\right)\gamma c_S\right) \le c_S,$$
   we have $3 c_B (c_S - c_B) \le \frac{3}{4} c_S^2$ (with equality iff $c_S = 2 c_B$) while $\frac{1}{\gamma} + B \gamma c_S \le 3 c_B (c_S - c_B)$ yields $\frac{9}{16} c_S^4 \ge 4 B c_S$. Thus $\max(2 c_B, c_S) \ge c_S \ge c_{\mathrm{STNFS}}(d, m)$, with **unique** optimal triple $(\gamma^*, c_B^*, c_S^*) = \big(\frac{3 c^*}{8 B},\, \frac{c^*}{2},\, c^*\big)$ automatically satisfying $c_S^* = 2 c_B^*$ (proving that balancing sieving against linear algebra is uniquely optimal in the CEP model).

*(Remark on pre-substitution pitfalls: substituting $c_S = 2 c_B$ directly into the norm term before minimizing over $c_B$ produces a spurious lower value $(3 A)^{1/3} < (32 A / 9)^{1/3}$ at $c_B = (A/9)^{1/3}$; keeping $c_S$ independent in the CEP feasibility inequality resolves this cleanly and derives $c_S^* = 2 c_B^*$ as a theorem.)*

---

## 6. Scope Boundaries & Verification

- **Machine-checked inside Lean 4 (no additional axioms):** All ten theorems in [`Challenge.lean`](Challenge.lean), proved across [`PairingFamilies.lean`](StnfsTowerSeparation/PairingFamilies.lean), [`TowerNormsAndOptimization.lean`](StnfsTowerSeparation/TowerNormsAndOptimization.lean), and [`LocalObstructionsAndSmoothness.lean`](StnfsTowerSeparation/LocalObstructionsAndSmoothness.lean), and exported by [`Solution.lean`](Solution.lean).
- **Outside scope (explicitly scoped):** Primality of the 381-bit prime `bls12381_p` (certified separately in `bls12381-subgroup-pairing-lean`), elliptic-curve point-counting identities $\#E(\mathbb{F}_p) = p + 1 - t$ (we formalize the polynomial identities in $\mathbb{Q}[X]$), the analytic Canfield–Erdős–Pomerance / Dickman-$\rho$ smoothness density theorem itself (isolated as explicit inline hypotheses in Theorem 10), and end-to-end STNFS sieving / linear-algebra / individual-logarithm algorithms.

**Methodology & Verification:** Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, engineer linear-depth Pocklington primality certificates, and cross-check edge cases. All theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against `Challenge.lean` via `lake build --wfail` and multi-kernel `lake comparator --paranoid` (distinct from any Palomar Registry sandboxed verification).

---

## References

1. P. S. L. M. Barreto, B. Lynn, and M. Scott, *Constructing Elliptic Curves with Prescribed Embedding Degrees*, SCN 2002, LNCS 2576, pp. 257–267 (2003).
2. P. S. L. M. Barreto and M. Naehrig, *Pairing-Friendly Elliptic Curves of Prime Order*, SAC 2005, LNCS 3897, pp. 319–331 (2006).
3. E. J. Kachisa, E. F. Schaefer, and M. Scott, *Constructing Brezing–Weng Pairing-Friendly Elliptic Curves Using Elements in the Cyclotomic Field*, Pairing 2008, LNCS 5209, pp. 126–135 (2008).
4. T. Kim and R. Barbulescu, *Extended Tower Number Field Sieve: A New Complexity for the Medium Prime Case*, CRYPTO 2016, LNCS 9814, pp. 543–571 (ePrint 2015/1027).
5. R. Barbulescu and S. Duquesne, *Updating Key Size Estimations for Pairings*, Journal of Cryptology 32(4), pp. 1298–1336 (2019; ePrint 2017/334).
6. A. Guillevic, *A Short-List of Pairing-Friendly Curves Resistant to Special TNFS at the 128-Bit Security Level*, PKC 2020, LNCS 12111, pp. 535–564 (ePrint 2019/885).
7. G. Botrel, *Twisted Towers* / STNFS concrete security analysis on `BN254` and `BLS12-381`, IACR Cryptology ePrint Archive 2026/2831 (2026).
8. `kzoacn/math`, `ec-dlog-lean-v1`: machine-checked Lean 4 formalization of deterministic $L_q(1/2, c)$ elliptic-curve discrete logarithms over arbitrary finite fields (2026).
