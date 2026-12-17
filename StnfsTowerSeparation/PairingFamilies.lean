/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import StnfsTowerSeparation.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic
meta import Lean

/-!
# Theorems 1–3: Pairing-Friendly Curve Families, Concrete Certificates, and Special Polynomial Pairs

Proves:
- `pairing_family_identities_proof` (Theorem 1): all four universal `ℚ[X]` identities across
  `BN`, `BLS12`, `KSS18`, `KSS16`, `BLS24`, and `BLS48`.
- `deployed_curves_valid_proof` (Theorem 2): concrete `BN254` and `BLS12-381` evaluations,
  bit-length bounds, unconditional Pocklington primality of `bn254_p`, `bn254_r`, `bls12381_r`,
  `ℚ(√-2)` inertness for `BN254`, and exact cyclotomic multiplicative orders modulo `7` and `15`.
- `special_pair_common_factor_proof` (Theorem 3): Kim–Barbulescu / STNFS special polynomial pair
  common factor over `ℤ[X]`, `(ℤ/pℤ)[X]`, and any commutative ring `R` annihilating `p`
  (covering both untwisted and twisted towers), with exact degree formulas.
-/

@[expose] public section

namespace StnfsTowerSeparation

open Polynomial

/-! ## Theorem 1: Universal Pairing-Family Identities in `ℚ[X]` -/

private lemma dvd_comp_sub_comp {R : Type*} [CommRing R] {r a b : R[X]}
    (h : r ∣ a - b) (f : R[X]) : r ∣ f.comp a - f.comp b := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (p + q).comp a - (p + q).comp b = (p.comp a - p.comp b) + (q.comp a - q.comp b) := by
      simp only [add_comp]; ring
    rw [heq]
    exact dvd_add hp hq
  | monomial n c =>
    have heq : (monomial n c).comp a - (monomial n c).comp b = C c * (a ^ n - b ^ n) := by
      simp only [monomial_comp]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_trans h (sub_dvd_pow_sub_pow a b n)) (C c)

private lemma dvd_comp_of_dvd_sub {R : Type*} [CommRing R] {r a b : R[X]}
    (hsub : r ∣ a - b) (f : R[X]) (hb : r ∣ f.comp b) : r ∣ f.comp a := by
  have hdiff := dvd_comp_sub_comp hsub f
  have heq : f.comp a = (f.comp a - f.comp b) + f.comp b := by ring
  rw [heq]
  exact dvd_add hdiff hb

private lemma cyclotomic_12_rat : cyclotomic 12 ℚ = X ^ 4 - X ^ 2 + 1 := by
  have h := (cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 6) ℚ).symm
  rw [show (6 * 2 : ℕ) = 12 from rfl, cyclotomic_six ℚ] at h
  rw [h]; simp only [map_add, map_sub, map_pow, map_one, expand_X]; ring

private lemma cyclotomic_24_rat : cyclotomic 24 ℚ = X ^ 8 - X ^ 4 + 1 := by
  have h := (cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 12) ℚ).symm
  rw [show (12 * 2 : ℕ) = 24 from rfl, cyclotomic_12_rat] at h
  rw [h]; simp only [map_add, map_sub, map_pow, map_one, expand_X]; ring

private lemma cyclotomic_48_rat : cyclotomic 48 ℚ = X ^ 16 - X ^ 8 + 1 := by
  have h := (cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 24) ℚ).symm
  rw [show (24 * 2 : ℕ) = 48 from rfl, cyclotomic_24_rat] at h
  rw [h]; simp only [map_add, map_sub, map_pow, map_one, expand_X]; ring

private lemma cyclotomic_18_rat : cyclotomic 18 ℚ = X ^ 6 - X ^ 3 + 1 := by
  have h := (cyclotomic_expand_eq_cyclotomic Nat.prime_three (by decide : 3 ∣ 6) ℚ).symm
  rw [show (6 * 3 : ℕ) = 18 from rfl, cyclotomic_six ℚ] at h
  rw [h]; simp only [map_add, map_sub, map_pow, map_one, expand_X]; ring

private lemma cyclotomic_16_rat : cyclotomic 16 ℚ = X ^ 8 + 1 := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (p := 2) (n := 3) Nat.prime_two
  rw [show (2 ^ (3 + 1) : ℕ) = 16 from rfl, show (2 ^ 3 : ℕ) = 8 from rfl] at h
  rw [h]
  simp [Finset.sum_range_succ]
  ring

private lemma ofNat_eq_C (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Polynomial ℚ) = C (OfNat.ofNat n : ℚ) := (map_ofNat C n).symm

private lemma neg_ofNat_eq_C (n : ℕ) [n.AtLeastTwo] :
    (-OfNat.ofNat n : Polynomial ℚ) = C (-OfNat.ofNat n : ℚ) := by
  rw [map_neg, map_ofNat]

theorem pairing_family_identities_proof :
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
  have hC : ∀ a b : ℚ, C a * C b = C (a * b) := fun a b => (map_mul C a b).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- BN
    have h1 : bnR ∣ bnP + 1 - bnT := ⟨1, by simp only [bnP, bnR, bnT]; ring⟩
    have h2 : bnR ∣ (cyclotomic 12 ℚ).comp (bnT - 1) := by
      rw [cyclotomic_12_rat]
      refine ⟨36 * X ^ 4 - 36 * X ^ 3 + 18 * X ^ 2 - 6 * X + 1, ?_⟩
      simp only [bnR, bnT, add_comp, sub_comp, pow_comp, X_comp, one_comp]; ring
    have h3 : bnR ∣ (cyclotomic 12 ℚ).comp bnP :=
      dvd_comp_of_dvd_sub (by simpa [sub_sub_eq_add_sub, add_sub_assoc] using h1) _ h2
    have h4 : 4 * bnP - bnT ^ 2 = 3 * bnY ^ 2 := by simp only [bnP, bnT, bnY]; ring
    exact ⟨h1, h2, h3, h4⟩
  · -- BLS12
    have h1 : bls12R ∣ bls12P + 1 - bls12T :=
      ⟨C (1 / 3 : ℚ) * (X - 1) ^ 2, by simp only [bls12P, bls12R, bls12T]; ring⟩
    have h2 : bls12R ∣ (cyclotomic 12 ℚ).comp (bls12T - 1) := by
      rw [cyclotomic_12_rat]
      have : bls12T - 1 = X := by simp only [bls12T]; ring
      rw [this, comp_X]; exact dvd_refl _
    have h3 : bls12R ∣ (cyclotomic 12 ℚ).comp bls12P :=
      dvd_comp_of_dvd_sub (by simpa [sub_sub_eq_add_sub, add_sub_assoc] using h1) _ h2
    have h4 : 4 * bls12P - bls12T ^ 2 = 3 * bls12Y ^ 2 := by
      simp only [bls12P, bls12T, bls12Y]
      have h31 : (3 : Polynomial ℚ) * (C (1 / 3 : ℚ)) ^ 2 = C (1 / 3 : ℚ) := by
        rw [sq, ofNat_eq_C 3, hC, hC]; norm_num
      have h13 : (C (1 / 3 : ℚ) : Polynomial ℚ) * 3 = 1 := by
        rw [ofNat_eq_C 3, hC]; norm_num
      calc 4 * (C (1 / 3 : ℚ) * (X - 1) ^ 2 * (X ^ 4 - X ^ 2 + 1) + X) - (X + 1) ^ 2
          = C (1 / 3 : ℚ) * (4 * (X - 1) ^ 2 * (X ^ 4 - X ^ 2 + 1)) -
            (C (1 / 3 : ℚ) * 3) * (X - 1) ^ 2 := by rw [h13]; ring
        _ = (3 * C (1 / 3 : ℚ) ^ 2) * ((X - 1) ^ 2 * (2 * X ^ 2 - 1) ^ 2) := by rw [h31]; ring
        _ = 3 * (C (1 / 3 : ℚ) * (X - 1) * (2 * X ^ 2 - 1)) ^ 2 := by ring
    exact ⟨h1, h2, h3, h4⟩
  · -- KSS18
    have h1 : kss18R ∣ kss18P + 1 - kss18T := by
      refine ⟨C (49 / 3 : ℚ) * (X ^ 2 + 5 * X + 7), ?_⟩
      simp only [kss18P, kss18R, kss18T]
      have hm1 : C (1 / 343 : ℚ) * C (49 / 3 : ℚ) = C (1 / 21 : ℚ) := by rw [hC]; norm_num
      have hm2 : C (1 / 7 : ℚ) = C (1 / 21 : ℚ) * 3 := by rw [ofNat_eq_C 3, hC]; norm_num
      have hm3 : (C (1 / 21 : ℚ) : Polynomial ℚ) * 21 = 1 := by rw [ofNat_eq_C 21, hC]; norm_num
      calc C (1 / 21 : ℚ) * (X ^ 8 + 5 * X ^ 7 + 7 * X ^ 6 + 37 * X ^ 5 + 188 * X ^ 4 +
              259 * X ^ 3 + 343 * X ^ 2 + 1763 * X + 2401) + 1 -
              C (1 / 7 : ℚ) * (X ^ 4 + 16 * X + 7)
          = C (1 / 21 : ℚ) * (X ^ 8 + 5 * X ^ 7 + 7 * X ^ 6 + 37 * X ^ 5 + 188 * X ^ 4 +
              259 * X ^ 3 + 343 * X ^ 2 + 1763 * X + 2401) + (C (1 / 21 : ℚ) * 21) -
              (C (1 / 21 : ℚ) * 3) * (X ^ 4 + 16 * X + 7) := by rw [hm2, hm3]
        _ = (C (1 / 343 : ℚ) * C (49 / 3 : ℚ)) * ((X ^ 6 + 37 * X ^ 3 + 343) * (X ^ 2 + 5 * X + 7)) := by
            rw [hm1]; ring
        _ = C (1 / 343 : ℚ) * (X ^ 6 + 37 * X ^ 3 + 343) * (C (49 / 3 : ℚ) * (X ^ 2 + 5 * X + 7)) := by
            ring
    have h2 : kss18R ∣ (cyclotomic 18 ℚ).comp (kss18T - 1) := by
      rw [cyclotomic_18_rat]
      have hred : kss18R ∣ (kss18T - 1) ^ 3 - (-X ^ 3 - 18) := by
        refine ⟨X ^ 6 + 11 * X ^ 3 + 18, ?_⟩
        simp only [kss18R, kss18T]
        have hsub : C (1 / 7 : ℚ) * (X ^ 4 + 16 * X + 7) - 1 = C (1 / 7 : ℚ) * (X ^ 4 + 16 * X) := by
          have : (C (1 / 7 : ℚ) : Polynomial ℚ) * 7 = 1 := by rw [ofNat_eq_C 7, hC]; norm_num
          linear_combination this
        rw [hsub]
        have hpow : (C (1 / 7 : ℚ)) ^ 3 = C (1 / 343 : ℚ) := by rw [pow_three, hC, hC]; norm_num
        have h343 : (C (1 / 343 : ℚ) : Polynomial ℚ) * 343 = 1 := by rw [ofNat_eq_C 343, hC]; norm_num
        calc (C (1 / 7 : ℚ) * (X ^ 4 + 16 * X)) ^ 3 - (-X ^ 3 - 18)
            = C (1 / 7 : ℚ) ^ 3 * (X ^ 4 + 16 * X) ^ 3 + (C (1 / 343 : ℚ) * 343) * (X ^ 3 + 18) := by
              rw [h343]; ring
          _ = C (1 / 343 : ℚ) * (X ^ 6 + 37 * X ^ 3 + 343) * (X ^ 6 + 11 * X ^ 3 + 18) := by
              rw [hpow]; ring
      have hbase : kss18R ∣ (X ^ 2 - X + 1 : Polynomial ℚ).comp (-X ^ 3 - 18) := by
        refine ⟨C (343 : ℚ), ?_⟩
        simp only [kss18R, add_comp, sub_comp, pow_comp, X_comp, one_comp]
        have : C (1 / 343 : ℚ) * C (343 : ℚ) = 1 := by rw [hC]; norm_num
        calc (-X ^ 3 - 18) ^ 2 - (-X ^ 3 - 18) + 1
            = (C (1 / 343 : ℚ) * C (343 : ℚ)) * (X ^ 6 + 37 * X ^ 3 + 343) := by rw [this]; ring
          _ = C (1 / 343 : ℚ) * (X ^ 6 + 37 * X ^ 3 + 343) * C 343 := by ring
      have hcomp := dvd_comp_of_dvd_sub hred (X ^ 2 - X + 1) hbase
      simpa only [add_comp, sub_comp, pow_comp, X_comp, one_comp, ← pow_mul] using hcomp
    have h3 : kss18R ∣ (cyclotomic 18 ℚ).comp kss18P :=
      dvd_comp_of_dvd_sub (by simpa [sub_sub_eq_add_sub, add_sub_assoc] using h1) _ h2
    have h4 : 4 * kss18P - kss18T ^ 2 = 3 * kss18Y ^ 2 := by
      simp only [kss18P, kss18T, kss18Y]
      have hc1 : (4 : Polynomial ℚ) * C (1 / 21 : ℚ) = C (1 / 147 : ℚ) * 28 := by
        rw [ofNat_eq_C 4, ofNat_eq_C 28, hC, hC]; norm_num
      have hc2 : (C (1 / 7 : ℚ)) ^ 2 = C (1 / 147 : ℚ) * 3 := by
        rw [sq, ofNat_eq_C 3, hC, hC]; norm_num
      have hc3 : (3 : Polynomial ℚ) * (C (1 / 21 : ℚ)) ^ 2 = C (1 / 147 : ℚ) := by
        rw [sq, ofNat_eq_C 3, hC, hC]; norm_num
      calc 4 * (C (1 / 21 : ℚ) * (X ^ 8 + 5 * X ^ 7 + 7 * X ^ 6 + 37 * X ^ 5 + 188 * X ^ 4 +
              259 * X ^ 3 + 343 * X ^ 2 + 1763 * X + 2401)) - (C (1 / 7 : ℚ) * (X ^ 4 + 16 * X + 7)) ^ 2
          = (4 * C (1 / 21 : ℚ)) * (X ^ 8 + 5 * X ^ 7 + 7 * X ^ 6 + 37 * X ^ 5 + 188 * X ^ 4 +
              259 * X ^ 3 + 343 * X ^ 2 + 1763 * X + 2401) -
            (C (1 / 7 : ℚ) ^ 2) * (X ^ 4 + 16 * X + 7) ^ 2 := by ring
        _ = C (1 / 147 : ℚ) * (28 * (X ^ 8 + 5 * X ^ 7 + 7 * X ^ 6 + 37 * X ^ 5 + 188 * X ^ 4 +
              259 * X ^ 3 + 343 * X ^ 2 + 1763 * X + 2401) - 3 * (X ^ 4 + 16 * X + 7) ^ 2) := by
            rw [hc1, hc2]; ring
        _ = (3 * C (1 / 21 : ℚ) ^ 2) * (5 * X ^ 4 + 14 * X ^ 3 + 94 * X + 259) ^ 2 := by
            rw [hc3]; ring
        _ = 3 * (C (1 / 21 : ℚ) * (5 * X ^ 4 + 14 * X ^ 3 + 94 * X + 259)) ^ 2 := by ring
    exact ⟨h1, h2, h3, h4⟩
  · -- KSS16
    have h1 : kss16R ∣ kss16P + 1 - kss16T := by
      refine ⟨C (125 / 2 : ℚ) * (X ^ 2 + 2 * X + 5), ?_⟩
      simp only [kss16P, kss16R, kss16T]
      have hm1 : C (1 / 61250 : ℚ) * C (125 / 2 : ℚ) = C (1 / 980 : ℚ) := by rw [hC]; norm_num
      have hm2 : C (1 / 35 : ℚ) = C (1 / 980 : ℚ) * 28 := by rw [ofNat_eq_C 28, hC]; norm_num
      have hm3 : (C (1 / 980 : ℚ) : Polynomial ℚ) * 980 = 1 := by rw [ofNat_eq_C 980, hC]; norm_num
      calc C (1 / 980 : ℚ) * (X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 48 * X ^ 6 + 152 * X ^ 5 +
              240 * X ^ 4 + 625 * X ^ 2 + 2398 * X + 3125) + 1 -
              C (1 / 35 : ℚ) * (2 * X ^ 5 + 41 * X + 35)
          = C (1 / 980 : ℚ) * (X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 48 * X ^ 6 + 152 * X ^ 5 +
              240 * X ^ 4 + 625 * X ^ 2 + 2398 * X + 3125) + (C (1 / 980 : ℚ) * 980) -
              (C (1 / 980 : ℚ) * 28) * (2 * X ^ 5 + 41 * X + 35) := by rw [hm2, hm3]
        _ = (C (1 / 61250 : ℚ) * C (125 / 2 : ℚ)) * ((X ^ 8 + 48 * X ^ 4 + 625) * (X ^ 2 + 2 * X + 5)) := by
            rw [hm1]; ring
        _ = C (1 / 61250 : ℚ) * (X ^ 8 + 48 * X ^ 4 + 625) * (C (125 / 2 : ℚ) * (X ^ 2 + 2 * X + 5)) := by
            ring
    have h2 : kss16R ∣ (cyclotomic 16 ℚ).comp (kss16T - 1) := by
      rw [cyclotomic_16_rat]
      set a16 : Polynomial ℚ := C (-1 / 175 : ℚ) * (4 * X ^ 6 + 117 * X ^ 2)
      set b16 : Polynomial ℚ := C (-1 / 7 : ℚ) * (X ^ 4 + 24)
      have hsq1 : kss16R ∣ (kss16T - 1) ^ 2 - a16 := by
        refine ⟨200 * X ^ 2, ?_⟩
        simp only [kss16R, kss16T, a16]
        have hsub : C (1 / 35 : ℚ) * (2 * X ^ 5 + 41 * X + 35) - 1 =
            C (1 / 35 : ℚ) * (2 * X ^ 5 + 41 * X) := by
          have : (C (1 / 35 : ℚ) : Polynomial ℚ) * 35 = 1 := by rw [ofNat_eq_C 35, hC]; norm_num
          linear_combination this
        rw [hsub]
        have hc1 : (C (1 / 35 : ℚ)) ^ 2 = C (1 / 1225 : ℚ) := by rw [sq, hC]; norm_num
        have hc2 : C (-1 / 175 : ℚ) = C (1 / 1225 : ℚ) * (-7) := by
          rw [neg_ofNat_eq_C 7, hC]; norm_num
        have hc3 : C (1 / 61250 : ℚ) * 200 = C (1 / 1225 : ℚ) * 4 := by
          rw [ofNat_eq_C 200, ofNat_eq_C 4, hC, hC]; norm_num
        calc (C (1 / 35 : ℚ) * (2 * X ^ 5 + 41 * X)) ^ 2 - C (-1 / 175 : ℚ) * (4 * X ^ 6 + 117 * X ^ 2)
            = C (1 / 35 : ℚ) ^ 2 * (2 * X ^ 5 + 41 * X) ^ 2 - C (-1 / 175 : ℚ) * (4 * X ^ 6 + 117 * X ^ 2) := by ring
          _ = C (1 / 1225 : ℚ) * ((2 * X ^ 5 + 41 * X) ^ 2 + 7 * (4 * X ^ 6 + 117 * X ^ 2)) := by
              rw [hc1, hc2]; ring
          _ = (C (1 / 1225 : ℚ) * 4) * ((X ^ 8 + 48 * X ^ 4 + 625) * X ^ 2) := by ring
          _ = (C (1 / 61250 : ℚ) * 200) * ((X ^ 8 + 48 * X ^ 4 + 625) * X ^ 2) := by rw [hc3]
          _ = C (1 / 61250 : ℚ) * (X ^ 8 + 48 * X ^ 4 + 625) * (200 * X ^ 2) := by ring
      have hsq2 : kss16R ∣ a16 ^ 2 - b16 := by
        refine ⟨32 * X ^ 4 + 336, ?_⟩
        simp only [kss16R, a16, b16]
        have hc1 : (C (-1 / 175 : ℚ)) ^ 2 = C (1 / 30625 : ℚ) := by rw [sq, hC]; norm_num
        have hc2 : C (-1 / 7 : ℚ) = C (1 / 30625 : ℚ) * (-4375) := by
          rw [neg_ofNat_eq_C 4375, hC]; norm_num
        have hc3 : C (1 / 61250 : ℚ) * 2 = C (1 / 30625 : ℚ) := by
          rw [ofNat_eq_C 2, hC]; norm_num
        calc (C (-1 / 175 : ℚ) * (4 * X ^ 6 + 117 * X ^ 2)) ^ 2 - C (-1 / 7 : ℚ) * (X ^ 4 + 24)
            = C (-1 / 175 : ℚ) ^ 2 * (4 * X ^ 6 + 117 * X ^ 2) ^ 2 - C (-1 / 7 : ℚ) * (X ^ 4 + 24) := by ring
          _ = C (1 / 30625 : ℚ) * ((4 * X ^ 6 + 117 * X ^ 2) ^ 2 + 4375 * (X ^ 4 + 24)) := by
              rw [hc1, hc2]; ring
          _ = (C (1 / 61250 : ℚ) * 2) * ((X ^ 8 + 48 * X ^ 4 + 625) * (16 * X ^ 4 + 168)) := by
              rw [hc3]; ring
          _ = C (1 / 61250 : ℚ) * (X ^ 8 + 48 * X ^ 4 + 625) * (32 * X ^ 4 + 336) := by ring
      have hsq3 : kss16R ∣ (kss16T - 1) ^ 4 - b16 := by
        have hstep : kss16R ∣ ((kss16T - 1) ^ 2) ^ 2 - a16 ^ 2 := by
          have : ((kss16T - 1) ^ 2) ^ 2 - a16 ^ 2 = ((kss16T - 1) ^ 2 - a16) * ((kss16T - 1) ^ 2 + a16) := by ring
          rw [this]; exact dvd_mul_of_dvd_left hsq1 _
        have hsum : (kss16T - 1) ^ 4 - b16 = (((kss16T - 1) ^ 2) ^ 2 - a16 ^ 2) + (a16 ^ 2 - b16) := by ring
        rw [hsum]; exact dvd_add hstep hsq2
      have hbase : kss16R ∣ (X ^ 2 + 1 : Polynomial ℚ).comp b16 := by
        refine ⟨C (1250 : ℚ), ?_⟩
        simp only [kss16R, b16, add_comp, pow_comp, X_comp, one_comp]
        have hc1 : (C (-1 / 7 : ℚ)) ^ 2 = C (1 / 49 : ℚ) := by rw [sq, hC]; norm_num
        have hc2 : (C (1 / 49 : ℚ) : Polynomial ℚ) * 49 = 1 := by rw [ofNat_eq_C 49, hC]; norm_num
        have hc3 : C (1 / 61250 : ℚ) * C (1250 : ℚ) = C (1 / 49 : ℚ) := by rw [hC]; norm_num
        calc (C (-1 / 7 : ℚ) * (X ^ 4 + 24)) ^ 2 + 1
            = C (-1 / 7 : ℚ) ^ 2 * (X ^ 4 + 24) ^ 2 + (C (1 / 49 : ℚ) * 49) := by rw [hc2]; ring
          _ = (C (1 / 61250 : ℚ) * C 1250) * (X ^ 8 + 48 * X ^ 4 + 625) := by rw [hc1, hc3]; ring
          _ = C (1 / 61250 : ℚ) * (X ^ 8 + 48 * X ^ 4 + 625) * C 1250 := by ring
      have hcomp := dvd_comp_of_dvd_sub hsq3 (X ^ 2 + 1) hbase
      simpa only [add_comp, pow_comp, X_comp, one_comp, ← pow_mul] using hcomp
    have h3 : kss16R ∣ (cyclotomic 16 ℚ).comp kss16P :=
      dvd_comp_of_dvd_sub (by simpa [sub_sub_eq_add_sub, add_sub_assoc] using h1) _ h2
    have h4 : 4 * kss16P - kss16T ^ 2 = 1 * kss16Y ^ 2 := by
      simp only [kss16P, kss16T, kss16Y, one_mul]
      have hc1 : (4 : Polynomial ℚ) * C (1 / 980 : ℚ) = C (1 / 1225 : ℚ) * 5 := by
        rw [ofNat_eq_C 4, ofNat_eq_C 5, hC, hC]; norm_num
      have hc2 : (C (1 / 35 : ℚ)) ^ 2 = C (1 / 1225 : ℚ) := by rw [sq, hC]; norm_num
      calc 4 * (C (1 / 980 : ℚ) * (X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 48 * X ^ 6 + 152 * X ^ 5 +
              240 * X ^ 4 + 625 * X ^ 2 + 2398 * X + 3125)) - (C (1 / 35 : ℚ) * (2 * X ^ 5 + 41 * X + 35)) ^ 2
          = (4 * C (1 / 980 : ℚ)) * (X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 48 * X ^ 6 + 152 * X ^ 5 +
              240 * X ^ 4 + 625 * X ^ 2 + 2398 * X + 3125) -
            (C (1 / 35 : ℚ) ^ 2) * (2 * X ^ 5 + 41 * X + 35) ^ 2 := by ring
        _ = C (1 / 1225 : ℚ) * (5 * (X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 48 * X ^ 6 + 152 * X ^ 5 +
              240 * X ^ 4 + 625 * X ^ 2 + 2398 * X + 3125) - (2 * X ^ 5 + 41 * X + 35) ^ 2) := by
            rw [hc1, hc2]; ring
        _ = (C (1 / 35 : ℚ) ^ 2) * (X ^ 5 + 5 * X ^ 4 + 38 * X + 120) ^ 2 := by rw [hc2]; ring
        _ = (C (1 / 35 : ℚ) * (X ^ 5 + 5 * X ^ 4 + 38 * X + 120)) ^ 2 := by ring
    exact ⟨h1, h2, h3, h4⟩
  · -- BLS24
    have h1 : bls24R ∣ bls24P + 1 - bls24T :=
      ⟨C (1 / 3 : ℚ) * (X - 1) ^ 2, by simp only [bls24P, bls24R, bls24T]; ring⟩
    have h2 : bls24R ∣ (cyclotomic 24 ℚ).comp (bls24T - 1) := by
      rw [cyclotomic_24_rat]
      have : bls24T - 1 = X := by simp only [bls24T]; ring
      rw [this, comp_X]; exact dvd_refl _
    have h3 : bls24R ∣ (cyclotomic 24 ℚ).comp bls24P :=
      dvd_comp_of_dvd_sub (by simpa [sub_sub_eq_add_sub, add_sub_assoc] using h1) _ h2
    have h4 : 4 * bls24P - bls24T ^ 2 = 3 * bls24Y ^ 2 := by
      simp only [bls24P, bls24T, bls24Y]
      have h31 : (3 : Polynomial ℚ) * (C (1 / 3 : ℚ)) ^ 2 = C (1 / 3 : ℚ) := by
        rw [sq, ofNat_eq_C 3, hC, hC]; norm_num
      have h13 : (C (1 / 3 : ℚ) : Polynomial ℚ) * 3 = 1 := by
        rw [ofNat_eq_C 3, hC]; norm_num
      calc 4 * (C (1 / 3 : ℚ) * (X - 1) ^ 2 * (X ^ 8 - X ^ 4 + 1) + X) - (X + 1) ^ 2
          = C (1 / 3 : ℚ) * (4 * (X - 1) ^ 2 * (X ^ 8 - X ^ 4 + 1)) -
            (C (1 / 3 : ℚ) * 3) * (X - 1) ^ 2 := by rw [h13]; ring
        _ = (3 * C (1 / 3 : ℚ) ^ 2) * ((X - 1) ^ 2 * (2 * X ^ 4 - 1) ^ 2) := by rw [h31]; ring
        _ = 3 * (C (1 / 3 : ℚ) * (X - 1) * (2 * X ^ 4 - 1)) ^ 2 := by ring
    exact ⟨h1, h2, h3, h4⟩
  · -- BLS48
    have h1 : bls48R ∣ bls48P + 1 - bls48T :=
      ⟨C (1 / 3 : ℚ) * (X - 1) ^ 2, by simp only [bls48P, bls48R, bls48T]; ring⟩
    have h2 : bls48R ∣ (cyclotomic 48 ℚ).comp (bls48T - 1) := by
      rw [cyclotomic_48_rat]
      have : bls48T - 1 = X := by simp only [bls48T]; ring
      rw [this, comp_X]; exact dvd_refl _
    have h3 : bls48R ∣ (cyclotomic 48 ℚ).comp bls48P :=
      dvd_comp_of_dvd_sub (by simpa [sub_sub_eq_add_sub, add_sub_assoc] using h1) _ h2
    have h4 : 4 * bls48P - bls48T ^ 2 = 3 * bls48Y ^ 2 := by
      simp only [bls48P, bls48T, bls48Y]
      have h31 : (3 : Polynomial ℚ) * (C (1 / 3 : ℚ)) ^ 2 = C (1 / 3 : ℚ) := by
        rw [sq, ofNat_eq_C 3, hC, hC]; norm_num
      have h13 : (C (1 / 3 : ℚ) : Polynomial ℚ) * 3 = 1 := by
        rw [ofNat_eq_C 3, hC]; norm_num
      calc 4 * (C (1 / 3 : ℚ) * (X - 1) ^ 2 * (X ^ 16 - X ^ 8 + 1) + X) - (X + 1) ^ 2
          = C (1 / 3 : ℚ) * (4 * (X - 1) ^ 2 * (X ^ 16 - X ^ 8 + 1)) -
            (C (1 / 3 : ℚ) * 3) * (X - 1) ^ 2 := by rw [h13]; ring
        _ = (3 * C (1 / 3 : ℚ) ^ 2) * ((X - 1) ^ 2 * (2 * X ^ 8 - 1) ^ 2) := by rw [h31]; ring
        _ = 3 * (C (1 / 3 : ℚ) * (X - 1) * (2 * X ^ 8 - 1)) ^ 2 := by ring
    exact ⟨h1, h2, h3, h4⟩

/-! ## Theorem 2: Binary Modular Exponentiation & Pocklington Certificates -/

private lemma pow_mod_zero (a m : ℕ) : a ^ 0 % m = 1 % m := by simp

private lemma pow_mod_even {a e' e m q r : ℕ} (he : 2 * e' = e) (hq : a ^ e' % m = q)
    (hr : (q * q) % m = r) : a ^ e % m = r := by
  rw [← he, mul_comm, pow_mul, pow_two, Nat.mul_mod, hq, hr]

private lemma pow_mod_odd {a e' e m q q2 r : ℕ} (he : 2 * e' + 1 = e) (hq : a ^ e' % m = q)
    (hq2 : (q * q) % m = q2) (hr : (q2 * a) % m = r) : a ^ e % m = r := by
  rw [← he, pow_succ, mul_comm 2 e', pow_mul, pow_two,
    Nat.mul_mod (a ^ e' * a ^ e'), Nat.mul_mod (a ^ e'), hq, hq2, Nat.mul_mod_mod, hr]

private lemma pow_mod_cast {a a' e e' m m' r r' : ℕ}
    (ha : a = a') (he : e = e') (hm : m = m') (hr : r' = r) (h : a' ^ e' % m' = r') :
    a ^ e % m = r := by
  subst ha; subst he; subst hm; subst hr; exact h

private lemma pock_factor_intro {a e n : ℕ} (r u : ℕ)
    (h1 : a ^ e % n = r) (h2 : (u * (r + n - 1)) % n = 1) :
    ∃ r' u' : ℕ, a ^ e % n = r' ∧ (u' * (r' + n - 1)) % n = 1 :=
  ⟨r, u, h1, h2⟩

private lemma natCast_mod_eq_zmod {d p : ℕ} (hd : d ∣ p) (x : ℕ) :
    ((x % p : ℕ) : ZMod d) = (x : ZMod d) :=
  (ZMod.natCast_eq_natCast_iff' (x % p) x d).mpr (Nat.mod_mod_of_dvd x hd)

private lemma zmod_ne_zero_of_mul_mod_one {d p u x : ℕ} [Fact (Nat.Prime d)]
    (hd : d ∣ p) (hux : (u * x) % p = 1) : (x : ZMod d) ≠ 0 := by
  intro hx0
  have h1 : (((u * x) % p : ℕ) : ZMod d) = (1 : ZMod d) := by rw [hux]; simp
  rw [natCast_mod_eq_zmod hd, Nat.cast_mul, hx0, mul_zero] at h1
  exact zero_ne_one h1

private lemma dvd_of_prime_pow_list {d : ℕ} : ∀ (l : List (ℕ × ℕ)),
    (l.map Prod.fst).Nodup →
    (∀ x ∈ l, Nat.Prime x.1 ∧ x.1 ^ x.2 ∣ d) →
    (l.map (fun x => x.1 ^ x.2)).prod ∣ d
  | [], _, _ => one_dvd d
  | (q, e) :: t, hnd, hall => by
    simp only [List.map_cons, List.nodup_cons, List.prod_cons] at hnd ⊢
    have hq := hall (q, e) List.mem_cons_self
    have ht := dvd_of_prime_pow_list t hnd.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hcop_prod : Nat.Coprime (q ^ e) (t.map (fun x => x.1 ^ x.2)).prod := by
      apply Nat.Coprime.pow_left
      have hmem : ∀ y ∈ t.map (fun x => x.1 ^ x.2), Nat.Coprime q y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨⟨q', e'⟩, hmem', rfl⟩
        have hq' := (hall (q', e') (List.mem_cons_of_mem _ hmem')).1
        have hne : q ≠ q' := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(q', e'), hmem', rfl⟩)
        exact ((Nat.coprime_primes hq.1 hq').mpr hne).pow_right e'
      exact Nat.coprime_list_prod_right_iff.mpr hmem
    exact hcop_prod.mul_dvd_of_dvd_of_dvd hq.2 ht

private lemma prime_of_pocklington (n a : ℕ) (facs : List (ℕ × ℕ))
    (hn2 : 2 ≤ n)
    (hF2 : n < (facs.map (fun x => x.1 ^ x.2)).prod * (facs.map (fun x => x.1 ^ x.2)).prod)
    (hFdvd : (n - 1) % (facs.map (fun x => x.1 ^ x.2)).prod = 0)
    (hnd : (facs.map Prod.fst).Nodup)
    (hprimes : ∀ x ∈ facs, Nat.Prime x.1)
    (hfermat : a ^ (n - 1) % n = 1)
    (hfacs : ∀ x ∈ facs, ∃ r u : ℕ, a ^ ((n - 1) / x.1) % n = r ∧ (u * (r + n - 1)) % n = 1) :
    Nat.Prime n := by
  set F := (facs.map (fun x => x.1 ^ x.2)).prod
  have hFdvd' : F ∣ n - 1 := Nat.dvd_of_mod_eq_zero hFdvd
  by_contra hnp
  set p := n.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [sq] using this
  have hmod_zmod : ∀ x y : ℕ, x % n = y % n → (x : ZMod p) = (y : ZMod p) := by
    intro x y hxy
    have hx : x % p = (x % n) % p := (Nat.mod_mod_of_dvd x hp_dvd).symm
    have hy : y % p = (y % n) % p := (Nat.mod_mod_of_dvd y hp_dvd).symm
    exact (ZMod.natCast_eq_natCast_iff' x y p).mpr (by rw [hx, hy, hxy])
  have ha_one : ((a : ZMod p)) ^ (n - 1) = 1 := by
    have h1 := hmod_zmod (a ^ (n - 1)) 1 (by rw [hfermat, Nat.mod_eq_of_lt (by omega)])
    simpa using h1
  have ha_nz : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n - 1 ≠ 0)] at ha_one
    exact zero_ne_one ha_one
  set d := orderOf (a : ZMod p)
  have hd_dvd : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha_one
  have hd_dvd_p : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one ha_nz
  have hqe_dvd : ∀ x ∈ facs, Nat.Prime x.1 ∧ x.1 ^ x.2 ∣ d := by
    intro ⟨q, e⟩ hmem
    have hqp : Nat.Prime q := hprimes (q, e) hmem
    refine ⟨hqp, ?_⟩
    have hqe_F : q ^ e ∣ F := List.dvd_prod (List.mem_map.mpr ⟨(q, e), hmem, rfl⟩)
    have hqe_n1 : q ^ e ∣ n - 1 := dvd_trans hqe_F hFdvd'
    rcases hfacs (q, e) hmem with ⟨r, u, hr_eq, hu_inv⟩
    have hr_nz : ((r + n - 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_mul_mod_one hp_dvd hu_inv
    have hnot_one : ((a : ZMod p)) ^ ((n - 1) / q) ≠ 1 := by
      intro h1
      have hr_zmod : (r : ZMod p) = 1 := by
        have := hmod_zmod (a ^ ((n - 1) / q)) r (by
          have hrlt : r < n := by rw [← hr_eq]; exact Nat.mod_lt _ (by omega)
          rw [hr_eq, Nat.mod_eq_of_lt hrlt])
        simpa [h1] using this.symm
      apply hr_nz
      have hcast : ((r + n - 1 : ℕ) : ZMod p) + 1 = (r : ZMod p) + (n : ZMod p) := by
        have : (r + n - 1) + 1 = r + n := by omega
        exact_mod_cast congrArg (Nat.cast (R := ZMod p)) this
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hp_dvd
      rw [hr_zmod, hn0, add_zero] at hcast
      linear_combination hcast
    have hnot_dvd : ¬ (d ∣ (n - 1) / q) := by
      intro hdiv
      rcases hdiv with ⟨k, hk⟩
      apply hnot_one
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    rcases hd_dvd with ⟨c, hc⟩
    have hq_not_dvd_c : ¬ (q ∣ c) := by
      intro hqc
      rcases hqc with ⟨c', rfl⟩
      apply hnot_dvd
      refine ⟨c', ?_⟩
      have : n - 1 = q * (d * c') := by rw [hc]; ring
      rw [this, Nat.mul_div_right _ hqp.pos]
    have hcop : Nat.Coprime (q ^ e) c :=
      (hqp.coprime_iff_not_dvd.mpr hq_not_dvd_c).pow_left e
    rw [hc] at hqe_n1
    exact hcop.dvd_of_dvd_mul_right hqe_n1
  have hF_dvd_d : F ∣ d := dvd_of_prime_pow_list facs hnd hqe_dvd
  have hF_dvd_p1 : F ∣ p - 1 := dvd_trans hF_dvd_d hd_dvd_p
  have hp1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
  have hF_le : F ≤ p - 1 := Nat.le_of_dvd hp1_pos hF_dvd_p1
  have hF_lt_p : F < p := by omega
  have hF2_lt : F * F < p * p := Nat.mul_lt_mul'' hF_lt_p hF_lt_p
  omega

meta section
open Lean Meta Elab Tactic

private partial def egcd (a b : Int) : Int × Int × Int :=
  if b == 0 then (a, 1, 0)
  else
    let (g, x, y) := egcd b (a % b)
    (g, y, x - (a / b) * y)

private def modInvNat (a m : ℕ) : ℕ :=
  let (_, x, _) := egcd (Int.ofNat (a % m)) (Int.ofNat m)
  let r := x % Int.ofNat m
  if r < 0 then (r + Int.ofNat m).toNat else r.toNat

private partial def mkPowModProof (a e m : ℕ) : MetaM (ℕ × Expr) := do
  let aE := mkNatLit a
  let mE := mkNatLit m
  if e == 0 then
    let r := 1 % m
    return (r, mkApp2 (mkConst ``pow_mod_zero) aE mE)
  else
    let e' := e / 2
    let (q, hq) ← mkPowModProof a e' m
    let eE := mkNatLit e
    let qE := mkNatLit q
    let q2 := (q * q) % m
    let q2E := mkNatLit q2
    let he := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) eE
    let hq2 := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) q2E
    if e % 2 == 0 then
      let prf := mkAppN (mkConst ``pow_mod_even) #[aE, mkNatLit e', eE, mE, qE, q2E, he, hq, hq2]
      return (q2, prf)
    else
      let r := (q2 * a) % m
      let rE := mkNatLit r
      let hr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rE
      let prf := mkAppN (mkConst ``pow_mod_odd) #[aE, mkNatLit e', eE, mE, qE, q2E, rE, he, hq, hq2, hr]
      return (r, prf)

end

open Lean Meta Elab Tactic in
local elab "prove_pow_mod" : tactic => do
  let goal ← getMainTarget
  let some (_, lhs, rhs) := goal.eq? | throwError "expected equality"
  let lhsArgs := lhs.getAppArgs
  let powE := lhsArgs[4]!
  let mE := lhsArgs[5]!
  let powArgs := powE.getAppArgs
  let aE := powArgs[4]!
  let eE := powArgs[5]!
  let some a ← (Meta.evalNat (← whnf aE)).run | throwError "a not nat"
  let some e ← (Meta.evalNat (← whnf eE)).run | throwError "e not nat"
  let some m ← (Meta.evalNat (← whnf mE)).run | throwError "m not nat"
  let (r, prf0) ← mkPowModProof a e m
  let rE := mkNatLit r
  let ha := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit a)
  let he := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit e)
  let hm := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit m)
  let hr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rE
  let prf := mkAppN (mkConst ``pow_mod_cast)
    #[aE, mkNatLit a, eE, mkNatLit e, mE, mkNatLit m, rhs, rE, ha, he, hm, hr, prf0]
  closeMainGoal `prove_pow_mod prf

open Lean Meta Elab Tactic in
local elab "prove_pock_factor" : tactic => do
  let goal ← getMainTarget
  let some (_, body1) := goal.app2? ``Exists | throwError "expected Exists r"
  let body1 := body1.bindingBody!
  let some (_, body2) := body1.app2? ``Exists | throwError "expected Exists u"
  let conj := body2.bindingBody!
  let some (leftConj, _) := conj.and? | throwError "expected And"
  let some (_, lhs, _) := leftConj.eq? | throwError "expected eq"
  let lhsArgs := lhs.getAppArgs
  let powE := lhsArgs[4]!
  let mE := lhsArgs[5]!
  let powArgs := powE.getAppArgs
  let aE := powArgs[4]!
  let eE := powArgs[5]!
  let some a ← (Meta.evalNat (← whnf aE)).run | throwError "a not nat"
  let some e ← (Meta.evalNat (← whnf eE)).run | throwError "e not nat"
  let some n ← (Meta.evalNat (← whnf mE)).run | throwError "n not nat"
  let (r, prf0) ← mkPowModProof a e n
  let u := modInvNat (r + n - 1) n
  let rE := mkNatLit r
  let uE := mkNatLit u
  let ha := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit a)
  let he := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit e)
  let hm := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n)
  let hr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rE
  let hpow := mkAppN (mkConst ``pow_mod_cast)
    #[aE, mkNatLit a, eE, mkNatLit e, mE, mkNatLit n, rE, rE, ha, he, hm, hr, prf0]
  let hinv := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)
  let prf := mkAppN (mkConst ``pock_factor_intro) #[aE, eE, mE, rE, uE, hpow, hinv]
  closeMainGoal `prove_pock_factor prf

/-! ### Unconditional Pocklington Primality Trees -/

private lemma prime_3557 : Nat.Prime 3557 := by
  refine prime_of_pocklington 3557 2 [(127, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_1263766531 : Nat.Prime 1263766531 := by
  refine prime_of_pocklington 1263766531 2 [(3557, 1), (911, 1)] (by norm_num) (by norm_num)
    (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3557
    · norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> prove_pock_factor

private lemma prime_35385462869 : Nat.Prime 35385462869 := by
  refine prime_of_pocklington 35385462869 2 [(1263766531, 1)] (by norm_num) (by norm_num)
    (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_1263766531
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_2480874801745591 : Nat.Prime 2480874801745591 := by
  refine prime_of_pocklington 2480874801745591 2 [(35385462869, 1)] (by norm_num) (by norm_num)
    (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_35385462869
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_2221 : Nat.Prime 2221 := by
  refine prime_of_pocklington 2221 2 [(37, 1), (5, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> prove_pock_factor

private lemma prime_13327 : Nat.Prime 13327 := by
  refine prime_of_pocklington 13327 2 [(2221, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_2221
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_173171039 : Nat.Prime 173171039 := by
  refine prime_of_pocklington 173171039 2 [(13327, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_13327
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_bn254_p_fac :
    Nat.Prime 13427688667394608761327070753331941386769 := by
  refine prime_of_pocklington 13427688667394608761327070753331941386769 2
    [(2480874801745591, 1), (173171039, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2480874801745591
    · exact prime_173171039
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> prove_pock_factor

private lemma prime_bn254_p : Nat.Prime bn254_p := by
  refine prime_of_pocklington bn254_p 2 [(13427688667394608761327070753331941386769, 1)]
    (by norm_num [bn254_p]) (by norm_num [bn254_p]) (by norm_num [bn254_p])
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_bn254_p_fac
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_1637 : Nat.Prime 1637 := by
  refine prime_of_pocklington 1637 2 [(409, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_639533339 : Nat.Prime 639533339 := by
  refine prime_of_pocklington 639533339 2 [(1637, 1), (853, 1)] (by norm_num) (by norm_num)
    (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1637
    · norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> prove_pock_factor

private lemma prime_65865678001877903 : Nat.Prime 65865678001877903 := by
  refine prime_of_pocklington 65865678001877903 2 [(639533339, 1)] (by norm_num) (by norm_num)
    (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_639533339
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_13818364434197438864469338081 :
    Nat.Prime 13818364434197438864469338081 := by
  refine prime_of_pocklington 13818364434197438864469338081 2 [(65865678001877903, 1)]
    (by norm_num) (by norm_num) (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_65865678001877903
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_93001 : Nat.Prime 93001 := by
  refine prime_of_pocklington 93001 2 [(5, 3), (31, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> prove_pock_factor

private lemma prime_12048837557 : Nat.Prime 12048837557 := by
  refine prime_of_pocklington 12048837557 2 [(93001, 1), (661, 1)] (by norm_num) (by norm_num)
    (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_93001
    · norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> prove_pock_factor

private lemma prime_5156902474397 : Nat.Prime 5156902474397 := by
  refine prime_of_pocklington 5156902474397 2 [(12048837557, 1)] (by norm_num) (by norm_num)
    (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_12048837557
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_1670836401704629 : Nat.Prime 1670836401704629 := by
  refine prime_of_pocklington 1670836401704629 2 [(5156902474397, 1)] (by norm_num) (by norm_num)
    (by norm_num) (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_5156902474397
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_bn254_r : Nat.Prime bn254_r := by
  refine prime_of_pocklington bn254_r 2
    [(13818364434197438864469338081, 1), (1670836401704629, 1)]
    (by norm_num [bn254_r]) (by norm_num [bn254_r]) (by norm_num [bn254_r])
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13818364434197438864469338081
    · exact prime_1670836401704629
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> prove_pock_factor

private lemma prime_1607 : Nat.Prime 1607 := by
  refine prime_of_pocklington 1607 2 [(73, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_906349 : Nat.Prime 906349 := by
  refine prime_of_pocklington 906349 2 [(1607, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_1607
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_110573 : Nat.Prime 110573 := by
  refine prime_of_pocklington 110573 2 [(359, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_2653753 : Nat.Prime 2653753 := by
  refine prime_of_pocklington 2653753 2 [(110573, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_110573
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_63690073 : Nat.Prime 63690073 := by
  refine prime_of_pocklington 63690073 2 [(2653753, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_2653753
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_254760293 : Nat.Prime 254760293 := by
  refine prime_of_pocklington 254760293 2 [(63690073, 1)] (by norm_num) (by norm_num) (by norm_num)
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact prime_63690073
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; prove_pock_factor

private lemma prime_bls12381_r : Nat.Prime bls12381_r := by
  refine prime_of_pocklington bls12381_r 5 [(254760293, 2), (906349, 2), (2, 32)]
    (by norm_num [bls12381_r]) (by norm_num [bls12381_r]) (by norm_num [bls12381_r])
    (by decide) ?_ (by prove_pow_mod) ?_
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_254760293
    · exact prime_906349
    · norm_num
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> prove_pock_factor

theorem deployed_curves_valid_proof :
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
  have hp_bn : Nat.Prime bn254_p := prime_bn254_p
  have hr_bn : Nat.Prime bn254_r := prime_bn254_r
  have hr_bls : Nat.Prime bls12381_r := prime_bls12381_r
  have hmod8 : bn254_p % 8 = 7 := by norm_num [bn254_p]
  have hne2 : bn254_p ≠ 2 := by norm_num [bn254_p]
  have hnot_sq : ¬ IsSquare (-2 : ZMod bn254_p) := by
    have : Fact (Nat.Prime bn254_p) := ⟨hp_bn⟩
    rw [ZMod.exists_sq_eq_neg_two_iff hne2]
    omega
  refine ⟨?_, ?_, ⟨hp_bn, hr_bn, hr_bls⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [bnP, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      norm_num [bn254_u, bn254_p]
    · simp only [bnR, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      norm_num [bn254_u, bn254_r]
    · simp only [bls12P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
      norm_num [bls12381_u, bls12381_p]
    · simp only [bls12R, eval_add, eval_sub, eval_pow, eval_X, eval_one]
      norm_num [bls12381_u, bls12381_r]
  · refine ⟨by norm_num [bn254_p], by norm_num [bn254_p], by norm_num [bn254_r],
      by norm_num [bn254_r], ?_, ?_, by norm_num [bls12381_r], by norm_num [bls12381_r]⟩
    · have hpow : (2 : ℕ) ^ 380 = 2 ^ 190 * 2 ^ 190 := by rw [← pow_add]
      rw [hpow]; norm_num [bls12381_p]
    · have hpow : (2 : ℕ) ^ 381 = 2 * (2 ^ 190 * 2 ^ 190) := by
        rw [← pow_add, ← pow_succ']
      rw [hpow]; norm_num [bls12381_p]
  · refine ⟨by norm_num [bn254_p], by norm_num [bls12381_p], hmod8, ?_, hnot_sq⟩
    intro _
    rw [legendreSym.at_neg_two hne2]
    have h8 : (bn254_p : ZMod 8) = 7 := by
      rw [← ZMod.natCast_mod, hmod8]; rfl
    rw [h8]
    decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h : bn254_p % 7 = 5 := by norm_num [bn254_p]
      rw [Nat.pow_mod, h]
    · have h : bn254_p % 7 = 5 := by norm_num [bn254_p]
      rw [Nat.pow_mod, h]; decide
    · have h : bn254_p % 7 = 5 := by norm_num [bn254_p]
      rw [Nat.pow_mod, h]; decide
    · have h : bls12381_p % 15 = 7 := by norm_num [bls12381_p]
      rw [Nat.pow_mod, h]
    · have h : bls12381_p % 15 = 7 := by norm_num [bls12381_p]
      rw [Nat.pow_mod, h]; decide

/-! ## Theorem 3: Kim–Barbulescu / STNFS Special Polynomial Pair Common Factor -/

private lemma special_pair_over_ring (Pp S : Polynomial ℤ) (u : ℤ)
    {R : Type*} [CommRing R] (hpR : ((Pp.eval u : ℤ) : R) = 0) :
    (S - C u).map (Int.castRingHom R) ∣ (Pp.comp S).map (Int.castRingHom R) ∧
    ∀ (S_R : Polynomial R),
      (S_R - C (u : R)) ∣ (Pp.map (Int.castRingHom R)).comp S_R ∧
      (0 < S_R.natDegree → (S_R - C (u : R)).natDegree = S_R.natDegree) ∧
      ((Pp.leadingCoeff : R) * S_R.leadingCoeff ^ Pp.natDegree ≠ 0 →
        ((Pp.map (Int.castRingHom R)).comp S_R).natDegree = Pp.natDegree * S_R.natDegree) := by
  have hbase : (X - C u : Polynomial ℤ) ∣ Pp - C (Pp.eval u) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hbase with ⟨Q, hQ⟩
  have hmap_base : (X - C (u : R)) ∣ Pp.map (Int.castRingHom R) := by
    refine ⟨Q.map (Int.castRingHom R), ?_⟩
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hQ
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C] at hmap
    simp only [eq_intCast, hpR, map_zero, sub_zero] at hmap
    exact hmap
  have hcomp_R : ∀ (S_R : Polynomial R),
      (S_R - C (u : R)) ∣ (Pp.map (Int.castRingHom R)).comp S_R := by
    intro S_R
    rcases hmap_base with ⟨Q_R, hQ_R⟩
    refine ⟨Q_R.comp S_R, ?_⟩
    have hcomp := congrArg (fun h : Polynomial R => h.comp S_R) hQ_R
    simp only [sub_comp, mul_comp, X_comp, C_comp] at hcomp
    exact hcomp
  refine ⟨?_, fun S_R => ⟨hcomp_R S_R, fun _ => natDegree_sub_C, ?_⟩⟩
  · have hmap_g : (S - C u).map (Int.castRingHom R) = S.map (Int.castRingHom R) - C (u : R) := by
      rw [Polynomial.map_sub, Polynomial.map_C, eq_intCast]
    have hmap_f : (Pp.comp S).map (Int.castRingHom R) =
        (Pp.map (Int.castRingHom R)).comp (S.map (Int.castRingHom R)) := Polynomial.map_comp _ _ _
    rw [hmap_g, hmap_f]
    exact hcomp_R (S.map (Int.castRingHom R))
  · intro hlead
    have hPp_map_deg : (Pp.map (Int.castRingHom R)).natDegree = Pp.natDegree := by
      apply le_antisymm natDegree_map_le
      apply le_natDegree_of_ne_zero
      rw [coeff_map, eq_intCast]
      intro h0
      apply hlead
      rw [leadingCoeff, h0, zero_mul]
    have hPp_map_lead : (Pp.map (Int.castRingHom R)).leadingCoeff = (Pp.leadingCoeff : R) := by
      rw [leadingCoeff, hPp_map_deg, coeff_map, eq_intCast, leadingCoeff]
    have hcomp_deg := natDegree_comp_eq_of_mul_ne_zero
      (p := Pp.map (Int.castRingHom R)) (q := S_R) (by rw [hPp_map_deg, hPp_map_lead]; exact hlead)
    rw [hPp_map_deg] at hcomp_deg
    exact hcomp_deg

theorem special_pair_common_factor_proof (Pp S : Polynomial ℤ) (u : ℤ) :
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
  intro p f g
  have hbase : (X - C u : Polynomial ℤ) ∣ Pp - C p := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hbase with ⟨Q, hQ⟩
  have hg_dvd_sub : g ∣ f - C p := by
    refine ⟨Q.comp S, ?_⟩
    have hcomp := congrArg (fun h : Polynomial ℤ => h.comp S) hQ
    simp only [sub_comp, mul_comp, X_comp, C_comp] at hcomp
    exact hcomp
  have hp_zmod : (p : ZMod p.natAbs) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd.mpr dvd_rfl
  refine ⟨hg_dvd_sub, (special_pair_over_ring Pp S u hp_zmod).1, ?_,
    fun hpR => special_pair_over_ring Pp S u hpR⟩
  intro _
  exact ⟨natDegree_sub_C, natDegree_comp⟩

end StnfsTowerSeparation
