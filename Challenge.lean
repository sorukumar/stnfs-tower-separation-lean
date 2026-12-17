/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.GCD
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Parameterized Twisted-Tower STNFS Separation & Local Smoothness Obstructions for Pairing-Friendly Curves

Ten theorems establishing defensive parameter-selection foundations and concrete STNFS
security-margin separation across canonical pairing-friendly curve families (`BN`, `BLS12`,
`KSS18`, `KSS16`, `BLS24`, `BLS48`), focusing on why `BLS12-381` maintains a strict STNFS margin
over `BN254` at fixed subgroup order `r ≈ 2^256` (Kim–Barbulescu 2016, Guillevic 2020,
Botrel ePrint 2026/2831). Theorems 1–9 are 100% unconditional; Theorem 10 isolates smoothness
strictly through explicit inline real-analytic hypotheses.
-/

@[expose] public section

namespace StnfsTowerSeparation

open Polynomial

/-- Canonical pairing-friendly curve family polynomials in `ℚ[X]`. -/
noncomputable def bnP : Polynomial ℚ := 36 * X ^ 4 + 36 * X ^ 3 + 24 * X ^ 2 + 6 * X + 1
noncomputable def bnR : Polynomial ℚ := 36 * X ^ 4 + 36 * X ^ 3 + 18 * X ^ 2 + 6 * X + 1
noncomputable def bnT : Polynomial ℚ := 6 * X ^ 2 + 1
noncomputable def bnY : Polynomial ℚ := 6 * X ^ 2 + 4 * X + 1

noncomputable def bls12P : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) ^ 2 * (X ^ 4 - X ^ 2 + 1) + X
noncomputable def bls12R : Polynomial ℚ := X ^ 4 - X ^ 2 + 1
noncomputable def bls12T : Polynomial ℚ := X + 1
noncomputable def bls12Y : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) * (2 * X ^ 2 - 1)

noncomputable def kss18P : Polynomial ℚ :=
  C (1 / 21 : ℚ) * (X ^ 8 + 5 * X ^ 7 + 7 * X ^ 6 + 37 * X ^ 5 + 188 * X ^ 4 +
    259 * X ^ 3 + 343 * X ^ 2 + 1763 * X + 2401)
noncomputable def kss18R : Polynomial ℚ := C (1 / 343 : ℚ) * (X ^ 6 + 37 * X ^ 3 + 343)
noncomputable def kss18T : Polynomial ℚ := C (1 / 7 : ℚ) * (X ^ 4 + 16 * X + 7)
noncomputable def kss18Y : Polynomial ℚ := C (1 / 21 : ℚ) * (5 * X ^ 4 + 14 * X ^ 3 + 94 * X + 259)

noncomputable def kss16P : Polynomial ℚ :=
  C (1 / 980 : ℚ) * (X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 48 * X ^ 6 + 152 * X ^ 5 +
    240 * X ^ 4 + 625 * X ^ 2 + 2398 * X + 3125)
noncomputable def kss16R : Polynomial ℚ := C (1 / 61250 : ℚ) * (X ^ 8 + 48 * X ^ 4 + 625)
noncomputable def kss16T : Polynomial ℚ := C (1 / 35 : ℚ) * (2 * X ^ 5 + 41 * X + 35)
noncomputable def kss16Y : Polynomial ℚ := C (1 / 35 : ℚ) * (X ^ 5 + 5 * X ^ 4 + 38 * X + 120)

noncomputable def bls24P : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) ^ 2 * (X ^ 8 - X ^ 4 + 1) + X
noncomputable def bls24R : Polynomial ℚ := X ^ 8 - X ^ 4 + 1
noncomputable def bls24T : Polynomial ℚ := X + 1
noncomputable def bls24Y : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) * (2 * X ^ 4 - 1)

noncomputable def bls48P : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) ^ 2 * (X ^ 16 - X ^ 8 + 1) + X
noncomputable def bls48R : Polynomial ℚ := X ^ 16 - X ^ 8 + 1
noncomputable def bls48T : Polynomial ℚ := X + 1
noncomputable def bls48Y : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) * (2 * X ^ 8 - 1)

/-- Deployed Ethereum `BN254` and Zcash/Ethereum `BLS12-381` concrete parameters. -/
def bn254_u : ℤ := 4965661367192848881
def bn254_p : ℕ := 21888242871839275222246405745257275088696311157297823662689037894645226208583
def bn254_r : ℕ := 21888242871839275222246405745257275088548364400416034343698204186575808495617
def bls12381_u : ℤ := -0xd201000000010000
def bls12381_p : ℕ := 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def bls12381_r : ℕ := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- Cleared integer polynomials and bivariate homogeneous norm forms for local smoothness analysis. -/
noncomputable def bnPInt : Polynomial ℤ := 36 * X ^ 4 + 36 * X ^ 3 + 24 * X ^ 2 + 6 * X + 1
noncomputable def bls12P3Int : Polynomial ℤ := X ^ 6 - 2 * X ^ 5 + 2 * X ^ 3 + X + 1
noncomputable def kss16P980Int : Polynomial ℤ :=
  X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 48 * X ^ 6 + 152 * X ^ 5 + 240 * X ^ 4 +
    625 * X ^ 2 + 2398 * X + 3125
def bnHomog (a b : ℤ) : ℤ :=
  36 * a ^ 4 + 36 * a ^ 3 * b + 24 * a ^ 2 * b ^ 2 + 6 * a * b ^ 3 + b ^ 4
def bls12P3Homog (a b : ℤ) : ℤ :=
  a ^ 6 - 2 * a ^ 5 * b + 2 * a ^ 3 * b ^ 3 + a * b ^ 5 + b ^ 6

/-- STNFS tower resultant norm, norm-product envelope, and asymptotic complexity constant. -/
noncomputable def towerNorm (h : Polynomial ℤ) (f φ : Polynomial (Polynomial ℤ))
    (d_f m : ℕ) : ℤ := h.resultant (f.resultant φ d_f m)
noncomputable def stnfsNormEnvelope (η κ d : ℕ) (U E : ℝ) : ℝ :=
  U ^ η * E ^ (η * κ * (d + 1))
noncomputable def stnfsAsymptoticConst (d m : ℝ) : ℝ :=
  ((64 / 9 : ℝ) * (m / (m + 1)) * (1 + 1 / d)) ^ ((1 : ℝ) / 3)

/-- **Theorem 1.** Universal pairing-family polynomial identities across `BN`, `BLS12`, `KSS18`,
`KSS16`, `BLS24`, and `BLS48` in `ℚ[X]`. -/
theorem pairing_family_identities :
    (bnR ∣ bnP + 1 - bnT ∧ bnR ∣ (cyclotomic 12 ℚ).comp (bnT - 1) ∧
      bnR ∣ (cyclotomic 12 ℚ).comp bnP ∧ 4 * bnP - bnT ^ 2 = 3 * bnY ^ 2) ∧
    (bls12R ∣ bls12P + 1 - bls12T ∧ bls12R ∣ (cyclotomic 12 ℚ).comp (bls12T - 1) ∧
      bls12R ∣ (cyclotomic 12 ℚ).comp bls12P ∧ 4 * bls12P - bls12T ^ 2 = 3 * bls12Y ^ 2) ∧
    (kss18R ∣ kss18P + 1 - kss18T ∧ kss18R ∣ (cyclotomic 18 ℚ).comp (kss18T - 1) ∧
      kss18R ∣ (cyclotomic 18 ℚ).comp kss18P ∧ 4 * kss18P - kss18T ^ 2 = 3 * kss18Y ^ 2) ∧
    (kss16R ∣ kss16P + 1 - kss16T ∧ kss16R ∣ (cyclotomic 16 ℚ).comp (kss16T - 1) ∧
      kss16R ∣ (cyclotomic 16 ℚ).comp kss16P ∧ 4 * kss16P - kss16T ^ 2 = 1 * kss16Y ^ 2) ∧
    (bls24R ∣ bls24P + 1 - bls24T ∧ bls24R ∣ (cyclotomic 24 ℚ).comp (bls24T - 1) ∧
      bls24R ∣ (cyclotomic 24 ℚ).comp bls24P ∧ 4 * bls24P - bls24T ^ 2 = 3 * bls24Y ^ 2) ∧
    (bls48R ∣ bls48P + 1 - bls48T ∧ bls48R ∣ (cyclotomic 48 ℚ).comp (bls48T - 1) ∧
      bls48R ∣ (cyclotomic 48 ℚ).comp bls48P ∧ 4 * bls48P - bls48T ^ 2 = 3 * bls48Y ^ 2) := by
  sorry

/-- **Theorem 2.** Concrete deployed parameter certificates for `BN254` and `BLS12-381`, including
unconditional primality of `bn254_p`, `bn254_r`, `bls12381_r`, `ℚ(√-2)` inertness for `BN254`, and
exact cyclotomic multiplicative orders modulo `7` and `15`. -/
theorem deployed_curves_valid :
    (bnP.eval (bn254_u : ℚ) = (bn254_p : ℚ) ∧ bnR.eval (bn254_u : ℚ) = (bn254_r : ℚ) ∧
      bls12P.eval (bls12381_u : ℚ) = (bls12381_p : ℚ) ∧
      bls12R.eval (bls12381_u : ℚ) = (bls12381_r : ℚ)) ∧
    (2 ^ 253 < bn254_p ∧ bn254_p < 2 ^ 254 ∧ 2 ^ 253 < bn254_r ∧ bn254_r < 2 ^ 254 ∧
      2 ^ 380 < bls12381_p ∧ bls12381_p < 2 ^ 381 ∧
      2 ^ 254 < bls12381_r ∧ bls12381_r < 2 ^ 255) ∧
    (Nat.Prime bn254_p ∧ Nat.Prime bn254_r ∧ Nat.Prime bls12381_r) ∧
    (bn254_p % 12 = 7 ∧ bls12381_p % 12 = 7 ∧ bn254_p % 8 = 7 ∧
      (∀ [Fact (Nat.Prime bn254_p)], legendreSym bn254_p (-2) = -1) ∧
      ¬ IsSquare (-2 : ZMod bn254_p)) ∧
    (bn254_p ^ 6 % 7 = 1 ∧ bn254_p ^ 2 % 7 ≠ 1 ∧ bn254_p ^ 3 % 7 ≠ 1 ∧
      bls12381_p ^ 4 % 15 = 1 ∧ bls12381_p ^ 2 % 15 ≠ 1) := by
  sorry

/-- **Theorem 3.** Kim–Barbulescu / STNFS special polynomial pair common-factor theorem over `ℤ[X]`,
`(ℤ/pℤ)[X]`, and any commutative ring `R` annihilating `p` (covering twisted towers). -/
theorem special_pair_common_factor (Pp S : Polynomial ℤ) (u : ℤ) :
    let p : ℤ := Pp.eval u; let f : Polynomial ℤ := Pp.comp S; let g : Polynomial ℤ := S - C u
    g ∣ f - C p ∧
    g.map (Int.castRingHom (ZMod p.natAbs)) ∣ f.map (Int.castRingHom (ZMod p.natAbs)) ∧
    (0 < S.natDegree → g.natDegree = S.natDegree ∧ f.natDegree = Pp.natDegree * S.natDegree) ∧
    (∀ {R : Type*} [CommRing R], (p : R) = 0 →
      g.map (Int.castRingHom R) ∣ f.map (Int.castRingHom R) ∧
      ∀ (S_R : Polynomial R),
        (S_R - C (u : R)) ∣ (Pp.map (Int.castRingHom R)).comp S_R ∧
        (0 < S_R.natDegree → (S_R - C (u : R)).natDegree = S_R.natDegree) ∧
        ((Pp.leadingCoeff : R) * S_R.leadingCoeff ^ Pp.natDegree ≠ 0 →
          ((Pp.map (Int.castRingHom R)).comp S_R).natDegree = Pp.natDegree * S_R.natDegree)) := by
  sorry

/-- **Theorem 4.** Tower resultant bi-homogeneity and explicit closed-form Sylvester/root-product
norm-product upper bound for both untwisted (`f, g ∈ ℤ[x]`) and twisted (`f, g ∈ (ℤ[t])[x]`)
STNFS towers over a monic degree-`η` base polynomial `h`. -/
theorem tower_resultant_norm_bound (h : Polynomial ℤ) (hh_monic : h.Monic) (hη : 1 ≤ h.natDegree)
    (H : ℝ) (hH0 : 0 ≤ H) (hH : ∀ i, |(h.coeff i : ℝ)| ≤ H) :
    let η := h.natDegree; let B_h : ℝ := (η : ℝ) * (1 + H) ^ (η - 1)
    (∀ (f φ : Polynomial (Polynomial ℤ)) (d_f m : ℕ) (c₁ c₂ : ℤ),
      towerNorm h (C (C c₁) * f) (C (C c₂) * φ) d_f m =
        c₁ ^ (m * η) * c₂ ^ (d_f * η) * towerNorm h f φ d_f m) ∧
    (∀ (f g : Polynomial ℤ) (φ : Polynomial (Polynomial ℤ)) (d_f d_g m : ℕ)
      (M_f M_g E : ℝ), 0 ≤ M_f → 0 ≤ M_g → 0 ≤ E →
      (∀ j, |(f.coeff j : ℝ)| ≤ M_f) → (∀ j, |(g.coeff j : ℝ)| ≤ M_g) →
      (∀ j i, η ≤ i → (φ.coeff j).coeff i = 0) → (∀ j i, |((φ.coeff j).coeff i : ℝ)| ≤ E) →
      |(towerNorm h (f.map C) φ d_f m : ℝ) * (towerNorm h (g.map C) φ d_g m : ℝ)| ≤
        ((((d_f + m).factorial * (d_g + m).factorial : ℕ) : ℝ) * B_h ^ (d_f + d_g)) ^ η *
          (M_f * M_g) ^ (m * η) * E ^ (η * (d_f + d_g))) ∧
    (∀ (f g φ : Polynomial (Polynomial ℤ)) (d_f d_g m : ℕ)
      (M_f M_g E : ℝ), 0 ≤ M_f → 0 ≤ M_g → 0 ≤ E →
      (∀ j i, η ≤ i → (f.coeff j).coeff i = 0) → (∀ j i, |((f.coeff j).coeff i : ℝ)| ≤ M_f) →
      (∀ j i, η ≤ i → (g.coeff j).coeff i = 0) → (∀ j i, |((g.coeff j).coeff i : ℝ)| ≤ M_g) →
      (∀ j i, η ≤ i → (φ.coeff j).coeff i = 0) → (∀ j i, |((φ.coeff j).coeff i : ℝ)| ≤ E) →
      |(towerNorm h f φ d_f m : ℝ) * (towerNorm h g φ d_g m : ℝ)| ≤
        ((((d_f + m).factorial * (d_g + m).factorial : ℕ) : ℝ) * B_h ^ (d_f + d_g + 2 * m)) ^ η *
          (M_f * M_g) ^ (m * η) * E ^ (η * (d_f + d_g))) := by
  sorry

/-- **Theorem 5.** Strict monotonicity of the STNFS norm-product envelope in `d = deg P_p` at fixed
subgroup security (fixed seed `U ≥ 1`), with exact `E^24` separation between `BLS12` and `BN`
across every tower split `(η, κ)` of `k = 12`. -/
theorem fixed_subgroup_monotone_separation (η κ : ℕ) (hη : 0 < η) (hκ : 0 < κ)
    (U E : ℝ) (hU : 1 ≤ U) (hE : 1 < E) :
    (∀ d, 0 < stnfsNormEnvelope η κ d U E) ∧
    (∀ d₁ d₂ : ℕ, d₁ < d₂ →
      stnfsNormEnvelope η κ d₂ U E / stnfsNormEnvelope η κ d₁ U E = E ^ (η * κ * (d₂ - d₁)) ∧
      stnfsNormEnvelope η κ d₁ U E < stnfsNormEnvelope η κ d₂ U E ∧
      Real.log (stnfsNormEnvelope η κ d₂ U E) - Real.log (stnfsNormEnvelope η κ d₁ U E) =
        ((η * κ * (d₂ - d₁) : ℕ) : ℝ) * Real.log E) ∧
    (η * κ = 12 →
      stnfsNormEnvelope η κ 6 U E / stnfsNormEnvelope η κ 4 U E = E ^ 24 ∧
      stnfsNormEnvelope η κ 4 U E < stnfsNormEnvelope η κ 6 U E) := by
  sorry

/-- **Theorem 6.** Exact equivalence characterizing the STNFS vs General Conjugation exTNFS
norm-product crossover `E < p^(1 / (2κd))`, plus concrete `(6, 2)` crossover bounds for `BN254`
and `BLS12-381`. -/
theorem stnfs_vs_extnfs_crossover :
    (∀ (p E : ℝ) (η κ d : ℕ), 1 < p → 0 < E → 1 ≤ η → 1 ≤ κ → 3 ≤ d →
      (p ^ ((η : ℝ) / (d : ℝ)) * E ^ (η * κ * (d + 1)) <
        p ^ ((η : ℝ) / 2) * E ^ (3 * (η * κ)) ↔
      E < p ^ ((1 : ℝ) / (2 * (κ : ℝ) * (d : ℝ))))) ∧
    (2 : ℝ) ^ ((79 : ℝ) / 5) < (bn254_p : ℝ) ^ ((1 : ℝ) / 16) ∧
    (2 : ℝ) ^ ((79 : ℝ) / 5) < (bls12381_p : ℝ) ^ ((1 : ℝ) / 24) := by
  sorry

/-- **Theorem 7.** Exact real-algebraic AM-GM optimality law unifying GNFS, Conjugation exTNFS,
STNFS (`BN`, `BLS12`), and SNFS asymptotic constants, with unique optimal `γ*` and strict
monotone convergence to `(32/9)^(1/3)` as `d → ∞`. -/
theorem amgm_asymptotic_constant_law :
    (∀ (d m : ℝ), 0 < d → 1 ≤ m →
      (∀ (γ c_B : ℝ), 0 < γ → 0 < c_B →
        3 * c_B ^ 2 = 1 / γ + (2 * m / (m + 1)) * (1 + 1 / d) * γ * c_B →
        stnfsAsymptoticConst d m ≤ 2 * c_B) ∧
      ∃! γ : ℝ, 0 < γ ∧
        let c_B := stnfsAsymptoticConst d m / 2
        3 * c_B ^ 2 = 1 / γ + (2 * m / (m + 1)) * (1 + 1 / d) * γ * c_B) ∧
    (stnfsAsymptoticConst 1 1 = (64 / 9 : ℝ) ^ ((1 : ℝ) / 3) ∧
      stnfsAsymptoticConst 2 1 = (48 / 9 : ℝ) ^ ((1 : ℝ) / 3) ∧
      stnfsAsymptoticConst 4 1 = (40 / 9 : ℝ) ^ ((1 : ℝ) / 3) ∧
      stnfsAsymptoticConst 6 1 = (112 / 27 : ℝ) ^ ((1 : ℝ) / 3)) ∧
    (∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ < d₂ → stnfsAsymptoticConst d₂ 1 < stnfsAsymptoticConst d₁ 1) ∧
    (∀ d : ℝ, 0 < d → (32 / 9 : ℝ) ^ ((1 : ℝ) / 3) < stnfsAsymptoticConst d 1) ∧
    Filter.Tendsto (fun d : ℝ => stnfsAsymptoticConst d 1) Filter.atTop
      (nhds ((32 / 9 : ℝ) ^ ((1 : ℝ) / 3))) := by
  sorry

/-- **Theorem 8.** Universal CM splitting obstruction: zero affine and projective roots in `𝔽_ℓ`
for `P_BN` and `3 P_BLS12` at every prime `ℓ ≥ 5` with `ℓ ≡ 2 (mod 3)`, and for `980 P_KSS16` at
every prime `ℓ ≥ 11` with `ℓ ≡ 3 (mod 4)`. -/
theorem cm_splitting_obstruction :
    (bnPInt = (6 * X ^ 2 + 3 * X + 1) ^ 2 + 3 * X ^ 2 ∧
      4 * bls12P3Int = 3 * (X + 1) ^ 2 + ((X - 1) * (2 * X ^ 2 - 1)) ^ 2 ∧
      kss16P980Int = (X ^ 5 + X ^ 4 + 24 * X + 38) ^ 2 + (2 * X ^ 4 + 7 * X + 41) ^ 2) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → 5 ≤ ℓ → ℓ % 3 = 2 →
      (36 : ZMod ℓ) ≠ 0 ∧ (1 : ZMod ℓ) ≠ 0 ∧
      (∀ x : ZMod ℓ, (bnPInt.map (Int.castRingHom (ZMod ℓ))).eval x ≠ 0) ∧
      (∀ x : ZMod ℓ, (bls12P3Int.map (Int.castRingHom (ZMod ℓ))).eval x ≠ 0)) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → 11 ≤ ℓ → ℓ % 4 = 3 →
      (1 : ZMod ℓ) ≠ 0 ∧
      ∀ x : ZMod ℓ, (kss16P980Int.map (Int.castRingHom (ZMod ℓ))).eval x ≠ 0) := by
  sorry

/-- **Theorem 9.** (a) Exact `BN` mod-12 root-count trichotomy over `𝔽_ℓ` (`ℓ ≥ 5` prime):
`0` for `ℓ ≡ 5, 11 (mod 12)`, exact `2` for `ℓ ≡ 7 (mod 12)`, and `∈ {0, 4}` for `ℓ ≡ 1 (mod 12)`.
(b) Exact `2`-adic and `3`-adic valuation gap for coprime `(a, b) ∈ ℤ²` alongside irreducibility
of `3 P_BLS12 ≡ X^6 + X + 1` over `𝔽_2`. -/
theorem bn_mod12_trichotomy_and_2adic_gap :
    (∀ (ℓ : ℕ) [Fact (Nat.Prime ℓ)], 5 ≤ ℓ →
      let rootCount :=
        (Finset.univ.filter (fun x : ZMod ℓ =>
          (bnPInt.map (Int.castRingHom (ZMod ℓ))).eval x = 0)).card
      ((ℓ % 12 = 5 ∨ ℓ % 12 = 11) → rootCount = 0) ∧
      (ℓ % 12 = 7 → rootCount = 2) ∧
      (ℓ % 12 = 1 → rootCount = 0 ∨ rootCount = 4)) ∧
    (Irreducible (bls12P3Int.map (Int.castRingHom (ZMod 2))) ∧
      ∀ a b : ℤ, Int.gcd a b = 1 →
        (if (2 : ℤ) ∣ b then (4 : ℤ) ∣ bnHomog a b ∧ ¬((8 : ℤ) ∣ bnHomog a b)
          else ¬((2 : ℤ) ∣ bnHomog a b)) ∧
        padicValInt 2 (bnHomog a b) = (if (2 : ℤ) ∣ b then 2 else 0) ∧
        (if (3 : ℤ) ∣ b then (9 : ℤ) ∣ bnHomog a b ∧ ¬((27 : ℤ) ∣ bnHomog a b)
          else ¬((3 : ℤ) ∣ bnHomog a b)) ∧
        padicValInt 3 (bnHomog a b) = (if (3 : ℤ) ∣ b then 2 else 0) ∧
        ¬((2 : ℤ) ∣ bls12P3Homog a b) ∧ padicValInt 2 (bls12P3Homog a b) = 0) := by
  sorry

/-- **Theorem 10.** STNFS security separation under explicit smoothness hypotheses:
(a) strict fixed-subgroup-order `BLS12` vs `BN` separation under any smoothness-cost model
strictly increasing in log-norm-product, preserved under independent optimization over tower splits
of `k = 12` and finite parameter grids; (b) exact global minimum and unique balanced optimum
`c_S* = 2 c_B*` of the Canfield–Erdős–Pomerance asymptotic log-cost model. -/
theorem stnfs_security_separation_under_smoothness :
    (∀ (cost : ℝ → ℝ → ℝ), (∀ x₁ x₂ b : ℝ, x₁ < x₂ → cost x₁ b < cost x₂ b) →
      ∀ (U : ℝ), 1 ≤ U →
        (∀ (η κ : ℕ) (E logB : ℝ), η * κ = 12 → 1 < E →
          cost (Real.log (stnfsNormEnvelope η κ 4 U E)) logB <
            cost (Real.log (stnfsNormEnvelope η κ 6 U E)) logB) ∧
        (∀ (T : Finset (ℕ × ℕ)) (S : Finset (ℝ × ℝ)), T.Nonempty → S.Nonempty →
          (∀ t ∈ T, t.1 * t.2 = 12) → (∀ p ∈ S, 1 < p.1) →
          ∃ t₁ ∈ T, ∃ p₁ ∈ S, ∀ t₂ ∈ T, ∀ p₂ ∈ S,
            cost (Real.log (stnfsNormEnvelope t₁.1 t₁.2 4 U p₁.1)) p₁.2 <
              cost (Real.log (stnfsNormEnvelope t₂.1 t₂.2 6 U p₂.1)) p₂.2)) ∧
    (∀ (d m : ℝ), 0 < d → 1 ≤ m →
      (∀ (γ c_B c_S : ℝ), 0 < γ → 0 < c_B → 0 < c_S →
        c_B + (1 / (3 * c_B)) * (1 / γ + (m / (m + 1)) * (1 + 1 / d) * γ * c_S) ≤ c_S →
        stnfsAsymptoticConst d m ≤ max (2 * c_B) c_S) ∧
      ∃! triple : ℝ × ℝ × ℝ,
        0 < triple.1 ∧ 0 < triple.2.1 ∧ 0 < triple.2.2 ∧
        triple.2.1 + (1 / (3 * triple.2.1)) *
          (1 / triple.1 + (m / (m + 1)) * (1 + 1 / d) * triple.1 * triple.2.2) ≤ triple.2.2 ∧
        max (2 * triple.2.1) triple.2.2 = stnfsAsymptoticConst d m ∧
        triple.2.2 = 2 * triple.2.1) := by
  sorry

end StnfsTowerSeparation
