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
# Core Definitions (exact mirror of `Challenge.lean`)

Every definition here is textually identical to its counterpart in `Challenge.lean`, so `Challenge`
and `Solution` elaborate all ten compared theorem statements to definitionally equal terms.
-/

@[expose] public section

namespace StnfsTowerSeparation

open Polynomial

/-- BN (`k = 12, D = 3`) field prime, subgroup order, Frobenius trace, and CM witness polynomials. -/
noncomputable def bnP : Polynomial ℚ := 36 * X ^ 4 + 36 * X ^ 3 + 24 * X ^ 2 + 6 * X + 1
noncomputable def bnR : Polynomial ℚ := 36 * X ^ 4 + 36 * X ^ 3 + 18 * X ^ 2 + 6 * X + 1
noncomputable def bnT : Polynomial ℚ := 6 * X ^ 2 + 1
noncomputable def bnY : Polynomial ℚ := 6 * X ^ 2 + 4 * X + 1

/-- BLS12 (`k = 12, D = 3`) family polynomials in `ℚ[X]`. -/
noncomputable def bls12P : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) ^ 2 * (X ^ 4 - X ^ 2 + 1) + X
noncomputable def bls12R : Polynomial ℚ := X ^ 4 - X ^ 2 + 1
noncomputable def bls12T : Polynomial ℚ := X + 1
noncomputable def bls12Y : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) * (2 * X ^ 2 - 1)

/-- KSS18 (`k = 18, D = 3`) family polynomials in `ℚ[X]`. -/
noncomputable def kss18P : Polynomial ℚ :=
  C (1 / 21 : ℚ) * (X ^ 8 + 5 * X ^ 7 + 7 * X ^ 6 + 37 * X ^ 5 + 188 * X ^ 4 +
    259 * X ^ 3 + 343 * X ^ 2 + 1763 * X + 2401)
noncomputable def kss18R : Polynomial ℚ := C (1 / 343 : ℚ) * (X ^ 6 + 37 * X ^ 3 + 343)
noncomputable def kss18T : Polynomial ℚ := C (1 / 7 : ℚ) * (X ^ 4 + 16 * X + 7)
noncomputable def kss18Y : Polynomial ℚ := C (1 / 21 : ℚ) * (5 * X ^ 4 + 14 * X ^ 3 + 94 * X + 259)

/-- KSS16 (`k = 16, D = 1`) family polynomials in `ℚ[X]`. -/
noncomputable def kss16P : Polynomial ℚ :=
  C (1 / 980 : ℚ) * (X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 48 * X ^ 6 + 152 * X ^ 5 +
    240 * X ^ 4 + 625 * X ^ 2 + 2398 * X + 3125)
noncomputable def kss16R : Polynomial ℚ := C (1 / 61250 : ℚ) * (X ^ 8 + 48 * X ^ 4 + 625)
noncomputable def kss16T : Polynomial ℚ := C (1 / 35 : ℚ) * (2 * X ^ 5 + 41 * X + 35)
noncomputable def kss16Y : Polynomial ℚ := C (1 / 35 : ℚ) * (X ^ 5 + 5 * X ^ 4 + 38 * X + 120)

/-- BLS24 (`k = 24, D = 3`) family polynomials in `ℚ[X]`. -/
noncomputable def bls24P : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) ^ 2 * (X ^ 8 - X ^ 4 + 1) + X
noncomputable def bls24R : Polynomial ℚ := X ^ 8 - X ^ 4 + 1
noncomputable def bls24T : Polynomial ℚ := X + 1
noncomputable def bls24Y : Polynomial ℚ := C (1 / 3 : ℚ) * (X - 1) * (2 * X ^ 4 - 1)

/-- BLS48 (`k = 48, D = 3`) family polynomials in `ℚ[X]`. -/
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

/-- STNFS tower resultant norm `N_f(φ) = Res_t(h(t), Res_x(f, φ; d_f, m))`. -/
noncomputable def towerNorm (h : Polynomial ℤ) (f φ : Polynomial (Polynomial ℤ))
    (d_f m : ℕ) : ℤ :=
  h.resultant (f.resultant φ d_f m)

/-- STNFS norm-product envelope `U^η * E^{(η * κ) * (d + 1)}` for split `(η, κ)` of `k = η * κ`. -/
noncomputable def stnfsNormEnvelope (η κ d : ℕ) (U E : ℝ) : ℝ :=
  U ^ η * E ^ (η * κ * (d + 1))

/-- Unified STNFS asymptotic complexity constant `((64/9) * (m / (m + 1)) * (1 + 1/d))^(1/3)`. -/
noncomputable def stnfsAsymptoticConst (d m : ℝ) : ℝ :=
  ((64 / 9 : ℝ) * (m / (m + 1)) * (1 + 1 / d)) ^ ((1 : ℝ) / 3)

end StnfsTowerSeparation
