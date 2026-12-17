/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import StnfsTowerSeparation.Defs
import StnfsTowerSeparation.PairingFamilies
import StnfsTowerSeparation.TowerNormsAndOptimization
import StnfsTowerSeparation.LocalObstructionsAndSmoothness

/-!
# Complete Machine-Checked Proofs for `stnfs-tower-separation-lean`

Exports all ten theorems from `Challenge.lean` with complete kernel-checked proofs containing
no placeholders or unverified reductions, relying strictly on standard foundations
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace StnfsTowerSeparation

open Polynomial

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
      bls48R ∣ (cyclotomic 48 ℚ).comp bls48P ∧ 4 * bls48P - bls48T ^ 2 = 3 * bls48Y ^ 2) :=
  pairing_family_identities_proof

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
      bls12381_p ^ 4 % 15 = 1 ∧ bls12381_p ^ 2 % 15 ≠ 1) :=
  deployed_curves_valid_proof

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
          ((Pp.map (Int.castRingHom R)).comp S_R).natDegree = Pp.natDegree * S_R.natDegree)) :=
  special_pair_common_factor_proof Pp S u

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
          (M_f * M_g) ^ (m * η) * E ^ (η * (d_f + d_g))) :=
  tower_resultant_norm_bound_proof h hh_monic hη H hH0 hH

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
      stnfsNormEnvelope η κ 4 U E < stnfsNormEnvelope η κ 6 U E) :=
  fixed_subgroup_monotone_separation_proof η κ hη hκ U E hU hE

/-- **Theorem 6.** Exact equivalence characterizing the STNFS vs General Conjugation exTNFS
norm-product crossover `E < p^(1 / (2κd))`, plus concrete `(6, 2)` crossover bounds for `BN254`
and `BLS12-381`. -/
theorem stnfs_vs_extnfs_crossover :
    (∀ (p E : ℝ) (η κ d : ℕ), 1 < p → 0 < E → 1 ≤ η → 1 ≤ κ → 3 ≤ d →
      (p ^ ((η : ℝ) / (d : ℝ)) * E ^ (η * κ * (d + 1)) <
        p ^ ((η : ℝ) / 2) * E ^ (3 * (η * κ)) ↔
      E < p ^ ((1 : ℝ) / (2 * (κ : ℝ) * (d : ℝ))))) ∧
    (2 : ℝ) ^ ((79 : ℝ) / 5) < (bn254_p : ℝ) ^ ((1 : ℝ) / 16) ∧
    (2 : ℝ) ^ ((79 : ℝ) / 5) < (bls12381_p : ℝ) ^ ((1 : ℝ) / 24) :=
  stnfs_vs_extnfs_crossover_proof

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
      (nhds ((32 / 9 : ℝ) ^ ((1 : ℝ) / 3))) :=
  amgm_asymptotic_constant_law_proof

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
      ∀ x : ZMod ℓ, (kss16P980Int.map (Int.castRingHom (ZMod ℓ))).eval x ≠ 0) :=
  cm_splitting_obstruction_proof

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
        ¬((2 : ℤ) ∣ bls12P3Homog a b) ∧ padicValInt 2 (bls12P3Homog a b) = 0) :=
  bn_mod12_trichotomy_and_2adic_gap_proof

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
        triple.2.2 = 2 * triple.2.1) :=
  stnfs_security_separation_under_smoothness_proof

end StnfsTowerSeparation
