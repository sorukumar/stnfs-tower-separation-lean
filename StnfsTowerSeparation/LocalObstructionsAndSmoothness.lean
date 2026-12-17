/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import StnfsTowerSeparation.Defs
import StnfsTowerSeparation.TowerNormsAndOptimization
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Theorems 8–10: CM Splitting Obstruction, BN Mod-12 Trichotomy, 2/3-adic Valuation Gap & Smoothness Separation

Proves:
- `cm_splitting_obstruction_proof` (Theorem 8): universal sum-of-squares identities and zero affine
  and projective roots over `𝔽_ℓ` for `P_BN` and `3 P_BLS12` (`ℓ ≥ 5, ℓ ≡ 2 mod 3`) and `980 P_KSS16`
  (`ℓ ≥ 11, ℓ ≡ 3 mod 4`).
- `bn_mod12_trichotomy_and_2adic_gap_proof` (Theorem 9): (a) exact `BN` mod-12 root-count
  trichotomy (`0`, `2`, `{0, 4}`) over `𝔽_ℓ` for every prime `ℓ ≥ 5`; (b) exact `2`-adic and
  `3`-adic valuations of coprime pairs `(a, b) ∈ ℤ²` alongside irreducibility of
  `3 P_BLS12 ≡ X^6 + X + 1` over `𝔽_2`.
- `stnfs_security_separation_under_smoothness_proof` (Theorem 10): fixed-subgroup-order `BLS12` vs
  `BN` separation under any strictly monotone smoothness-cost model (including independent
  optimization over tower splits of `k = 12` and finite parameter grids), and exact global minimum
  plus unique balanced optimum `c_S* = 2 c_B*` of the Canfield–Erdős–Pomerance asymptotic model.
-/

@[expose] public section

namespace StnfsTowerSeparation

open Polynomial

/-! ## Quadratic Character Helpers (for Theorems 8 and 9a) -/

private lemma zmod_natCast_ne_zero_of_lt {ℓ : ℕ} (n : ℕ) (hn0 : 0 < n) (hlt : n < ℓ) :
    (n : ZMod ℓ) ≠ 0 := by
  intro h0
  have hdvd : ℓ ∣ n := (ZMod.natCast_eq_zero_iff n ℓ).mp h0
  have hle : ℓ ≤ n := Nat.le_of_dvd hn0 hdvd
  omega

private lemma legendreSym_neg_three (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ) :
    legendreSym ℓ (-3) = legendreSym 3 ℓ := by
  have hp : Nat.Prime ℓ := Fact.out
  have hℓ2 : ℓ ≠ 2 := by omega
  rcases hp.odd_of_ne_two hℓ2 with ⟨k, hk⟩
  have hmod4 : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by omega
  have h3_ne2 : (3 : ℕ) ≠ 2 := by decide
  have h3_mod4 : (3 : ℕ) % 4 = 3 := by decide
  have hmul : legendreSym ℓ (-3) = legendreSym ℓ (-1) * legendreSym ℓ 3 := by
    rw [show (-3 : ℤ) = (-1 : ℤ) * 3 by norm_num, legendreSym.mul]
  rw [hmul]
  rcases hmod4 with h1 | h3
  · have hneg1_nz : ((-1 : ℤ) : ZMod ℓ) ≠ 0 := by
      simp only [Int.cast_neg, Int.cast_one, ne_eq, neg_eq_zero]; exact one_ne_zero
    have hneg1 : legendreSym ℓ (-1) = 1 := by
      rw [legendreSym.eq_one_iff ℓ hneg1_nz]
      simp only [Int.cast_neg, Int.cast_one]
      rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hrec : legendreSym 3 ℓ = legendreSym ℓ 3 :=
      legendreSym.quadratic_reciprocity_one_mod_four h1 h3_ne2
    rw [hneg1, one_mul, hrec]
  · have hneg1 : legendreSym ℓ (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff ℓ]
      simp only [Int.cast_neg, Int.cast_one]
      rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hrec : legendreSym 3 ℓ = -legendreSym ℓ 3 :=
      legendreSym.quadratic_reciprocity_three_mod_four h3 h3_mod4
    rw [hneg1, hrec]; ring

private lemma legendreSym_three_of_mod_three_eq_two {ℓ : ℕ} (h : ℓ % 3 = 2) :
    legendreSym 3 ℓ = -1 := by
  rw [legendreSym.eq_neg_one_iff 3]
  have hcast : ((ℓ : ℤ) : ZMod 3) = 2 := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod, h]; rfl
  rw [hcast]
  decide

private lemma legendreSym_three_of_mod_three_eq_one {ℓ : ℕ} (h : ℓ % 3 = 1) :
    legendreSym 3 ℓ = 1 := by
  have hcast : ((ℓ : ℤ) : ZMod 3) = 1 := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod, h]; rfl
  have hnz : ((ℓ : ℤ) : ZMod 3) ≠ 0 := by rw [hcast]; decide
  rw [legendreSym.eq_one_iff 3 hnz, hcast]
  exact ⟨1, by ring⟩

private lemma not_isSquare_neg_three_of_mod_three_eq_two (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (hℓ : 5 ≤ ℓ) (hmod : ℓ % 3 = 2) : ¬ IsSquare (-3 : ZMod ℓ) := by
  have hleg : legendreSym ℓ (-3) = -1 := by
    rw [legendreSym_neg_three ℓ hℓ, legendreSym_three_of_mod_three_eq_two hmod]
  simpa using (legendreSym.eq_neg_one_iff (a := -3) ℓ).mp hleg

private lemma isSquare_neg_three_of_mod_three_eq_one (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (hℓ : 5 ≤ ℓ) (hmod : ℓ % 3 = 1) : IsSquare (-3 : ZMod ℓ) := by
  have hleg : legendreSym ℓ (-3) = 1 := by
    rw [legendreSym_neg_three ℓ hℓ, legendreSym_three_of_mod_three_eq_one hmod]
  have h3nz : (3 : ZMod ℓ) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt (ℓ := ℓ) 3 (by omega) (by omega)
  have hnz : ((-3 : ℤ) : ZMod ℓ) ≠ 0 := by
    simpa [Int.cast_neg, Int.cast_ofNat] using neg_ne_zero.mpr h3nz
  simpa using (legendreSym.eq_one_iff ℓ hnz).mp hleg

private lemma not_isSquare_three_of_mod_twelve_eq_seven (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (hmod : ℓ % 12 = 7) : ¬ IsSquare (3 : ZMod ℓ) := by
  have hmod3 : ℓ % 3 = 1 := by omega
  have hmod4 : ℓ % 4 = 3 := by omega
  have hrec : legendreSym 3 ℓ = -legendreSym ℓ 3 :=
    legendreSym.quadratic_reciprocity_three_mod_four hmod4 (by decide)
  have hleg3 : legendreSym ℓ 3 = -1 := by
    have h1 := legendreSym_three_of_mod_three_eq_one hmod3
    linarith
  simpa using (legendreSym.eq_neg_one_iff (a := 3) ℓ).mp hleg3

private lemma isSquare_three_of_mod_twelve_eq_one (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (hℓ : 5 ≤ ℓ) (hmod : ℓ % 12 = 1) : IsSquare (3 : ZMod ℓ) := by
  have hmod3 : ℓ % 3 = 1 := by omega
  have hmod4 : ℓ % 4 = 1 := by omega
  have hrec : legendreSym 3 ℓ = legendreSym ℓ 3 :=
    legendreSym.quadratic_reciprocity_one_mod_four hmod4 (by decide)
  have hleg3 : legendreSym ℓ 3 = 1 := by
    have h1 := legendreSym_three_of_mod_three_eq_one hmod3
    linarith
  have h3nz : ((3 : ℤ) : ZMod ℓ) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt (ℓ := ℓ) 3 (by omega) (by omega)
  simpa using (legendreSym.eq_one_iff ℓ h3nz).mp hleg3

/-! ## Theorem 8: Universal CM Splitting Obstruction -/

theorem cm_splitting_obstruction_proof :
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
  have hbn_id : bnPInt = (6 * X ^ 2 + 3 * X + 1) ^ 2 + 3 * X ^ 2 := by simp only [bnPInt]; ring
  have hbls_id : 4 * bls12P3Int = 3 * (X + 1) ^ 2 + ((X - 1) * (2 * X ^ 2 - 1)) ^ 2 := by
    simp only [bls12P3Int]; ring
  have hkss_id : kss16P980Int = (X ^ 5 + X ^ 4 + 24 * X + 38) ^ 2 + (2 * X ^ 4 + 7 * X + 41) ^ 2 := by
    simp only [kss16P980Int]; ring
  refine ⟨⟨hbn_id, hbls_id, hkss_id⟩, ?_, ?_⟩
  · intro ℓ hp hℓ hmod
    have : Fact (Nat.Prime ℓ) := ⟨hp⟩
    have hnsq : ¬ IsSquare (-3 : ZMod ℓ) := not_isSquare_neg_three_of_mod_three_eq_two ℓ hℓ hmod
    have h2nz : (2 : ZMod ℓ) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt (ℓ := ℓ) 2 (by omega) (by omega)
    have h3nz : (3 : ZMod ℓ) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt (ℓ := ℓ) 3 (by omega) (by omega)
    have h36 : (36 : ZMod ℓ) ≠ 0 := by
      have : (36 : ZMod ℓ) = 2 * 2 * 3 * 3 := by norm_num
      rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2nz h2nz) h3nz) h3nz
    refine ⟨h36, one_ne_zero, ?_, ?_⟩
    · intro x hx
      have hev : (6 * x ^ 2 + 3 * x + 1) ^ 2 + 3 * x ^ 2 = 0 := by
        rw [hbn_id] at hx
        simpa [eval_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one] using hx
      by_cases hx0 : x = 0
      · subst hx0; simp at hev
      · apply hnsq
        refine ⟨(6 * x ^ 2 + 3 * x + 1) * x⁻¹, ?_⟩
        have hsq : ((6 * x ^ 2 + 3 * x + 1) * x⁻¹) ^ 2 = -3 := by
          field_simp
          linear_combination hev
        linear_combination -hsq
    · intro x hx
      have hev : 3 * (x + 1) ^ 2 + ((x - 1) * (2 * x ^ 2 - 1)) ^ 2 = 0 := by
        have h4 : ((4 * bls12P3Int).map (Int.castRingHom (ZMod ℓ))).eval x = 0 := by
          simp [Polynomial.map_mul, eval_mul, hx]
        rw [hbls_id] at h4
        simpa [eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat,
          eval₂_one] using h4
      by_cases hx1 : x + 1 = 0
      · have hxneg : x = -1 := eq_neg_of_add_eq_zero_left hx1
        subst hxneg
        have h40 : (4 : ZMod ℓ) = 0 := by linear_combination hev
        have h22 : (2 : ZMod ℓ) * 2 = 0 := by linear_combination h40
        exact h2nz ((mul_eq_zero.mp h22).resolve_left h2nz)
      · apply hnsq
        refine ⟨((x - 1) * (2 * x ^ 2 - 1)) * (x + 1)⁻¹, ?_⟩
        have hsq : (((x - 1) * (2 * x ^ 2 - 1)) * (x + 1)⁻¹) ^ 2 = -3 := by
          field_simp
          linear_combination hev
        linear_combination -hsq
  · intro ℓ hp hℓ hmod
    have : Fact (Nat.Prime ℓ) := ⟨hp⟩
    have hnsq : ¬ IsSquare (-1 : ZMod ℓ) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    refine ⟨one_ne_zero, ?_⟩
    intro x hx
    set u : ZMod ℓ := x ^ 5 + x ^ 4 + 24 * x + 38
    set v : ZMod ℓ := 2 * x ^ 4 + 7 * x + 41
    have hev : u ^ 2 + v ^ 2 = 0 := by
      rw [hkss_id] at hx
      simpa [u, v, eval_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat] using hx
    by_cases hv0 : v = 0
    · have hu0 : u = 0 := by
        have : u ^ 2 = 0 := by rw [hv0] at hev; simpa using hev
        exact sq_eq_zero_iff.mp this
      have hbez : (-2 * x ^ 3 + 26 * x ^ 2 - 10 * x + 123) * u +
          (x ^ 4 - 12 * x ^ 3 - 8 * x ^ 2 - 60 * x - 16) * v = (4018 : ZMod ℓ) := by
        simp only [u, v]; ring
      rw [hu0, hv0, mul_zero, mul_zero, add_zero] at hbez
      have hdvd : ℓ ∣ 4018 := (ZMod.natCast_eq_zero_iff 4018 ℓ).mp hbez.symm
      have hfac : 4018 = 2 * (7 * (7 * 41)) := by norm_num
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h2 | hrest
      · have := Nat.le_of_dvd (by omega : 0 < 2) h2; omega
      · rcases hp.dvd_mul.mp hrest with h7 | hrest2
        · have := Nat.le_of_dvd (by omega : 0 < 7) h7; omega
        · rcases hp.dvd_mul.mp hrest2 with h7' | h41
          · have := Nat.le_of_dvd (by omega : 0 < 7) h7'; omega
          · have h41p : Nat.Prime 41 := by norm_num
            have hEq : ℓ = 41 := (Nat.prime_dvd_prime_iff_eq hp h41p).mp h41
            omega
    · apply hnsq
      refine ⟨u * v⁻¹, ?_⟩
      have hsq : (u * v⁻¹) ^ 2 = -1 := by
        field_simp
        linear_combination hev
      linear_combination -hsq

/-! ## Theorem 9: BN Mod-12 Trichotomy, `𝔽_2` Irreducibility & 2/3-adic Valuation Gap -/

private lemma card_quad_roots_bn {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ) (b : ZMod ℓ)
    (hΔ : b ^ 2 - 24 ≠ 0) :
    (Finset.univ.filter (fun x : ZMod ℓ => 6 * x ^ 2 + b * x + 1 = 0)).card =
      if IsSquare (b ^ 2 - 24) then 2 else 0 := by
  have h2nz : (2 : ZMod ℓ) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt (ℓ := ℓ) 2 (by omega) (by omega)
  have h3nz : (3 : ZMod ℓ) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt (ℓ := ℓ) 3 (by omega) (by omega)
  have h12nz : (12 : ZMod ℓ) ≠ 0 := by
    have h12 : (12 : ZMod ℓ) = 2 * 2 * 3 := by norm_num
    rw [h12]; exact mul_ne_zero (mul_ne_zero h2nz h2nz) h3nz
  have h24nz : (24 : ZMod ℓ) ≠ 0 := by
    have h24 : (24 : ZMod ℓ) = 2 * 12 := by norm_num
    rw [h24]; exact mul_ne_zero h2nz h12nz
  have hiff : ∀ x : ZMod ℓ, 6 * x ^ 2 + b * x + 1 = 0 ↔ (12 * x + b) ^ 2 = b ^ 2 - 24 := by
    intro x
    have hid : 24 * (6 * x ^ 2 + b * x + 1) = (12 * x + b) ^ 2 - (b ^ 2 - 24) := by ring
    constructor
    · intro h0; rw [h0, mul_zero] at hid; linear_combination -hid
    · intro hsq
      have : 24 * (6 * x ^ 2 + b * x + 1) = 0 := by rw [hid, hsq, sub_self]
      exact (mul_eq_zero.mp this).resolve_left h24nz
  split_ifs with hsq
  · rcases hsq with ⟨u, hu⟩
    have hu_sq : u ^ 2 = b ^ 2 - 24 := by rw [sq, ← hu]
    have hu_nz : u ≠ 0 := by intro h0; apply hΔ; rw [← hu_sq, h0]; simp
    let r₁ : ZMod ℓ := (u - b) * (12 : ZMod ℓ)⁻¹
    let r₂ : ZMod ℓ := (-u - b) * (12 : ZMod ℓ)⁻¹
    have hne : r₁ ≠ r₂ := by
      intro heq
      have hmul : r₁ * 12 = r₂ * 12 := congrArg (· * 12) heq
      simp only [r₁, r₂, inv_mul_cancel_right₀ h12nz] at hmul
      have h2u : 2 * u = 0 := by linear_combination hmul
      exact hu_nz ((mul_eq_zero.mp h2u).resolve_left h2nz)
    have hset : Finset.univ.filter (fun x : ZMod ℓ => 6 * x ^ 2 + b * x + 1 = 0) = {r₁, r₂} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hiff, ← hu_sq, sq_eq_sq_iff_eq_or_eq_neg]
      constructor
      · rintro (h | h)
        · left; simp only [r₁]; rw [← h]; field_simp; ring
        · right; simp only [r₂]; rw [← h]; field_simp; ring
      · rintro (rfl | rfl)
        · left; simp only [r₁]; field_simp; ring
        · right; simp only [r₂]; field_simp; ring
    rw [hset, Finset.card_pair hne]
  · have hset : Finset.univ.filter (fun x : ZMod ℓ => 6 * x ^ 2 + b * x + 1 = 0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hiff]
      intro h
      exact hsq ⟨12 * x + b, by rw [← sq, h]⟩
    rw [hset, Finset.card_empty]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_poly_monic {p : Polynomial (ZMod 2)} (hp : p ≠ 0) : p.leadingCoeff = 1 := by
  have hnz : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rcases zmod2_eq_zero_or_one p.leadingCoeff with h | h
  · exact (hnz h).elim
  · exact h

private lemma zmod2_poly_eq_sum {p : Polynomial (ZMod 2)} (d : ℕ) (hd : p.natDegree = d) :
    p = ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ i := by
  conv_lhs => rw [as_sum_range' p (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_X_pow_eq_monomial]

private lemma irreducible_bls12P3_mod2 :
    Irreducible (bls12P3Int.map (Int.castRingHom (ZMod 2))) := by
  set F : Polynomial (ZMod 2) := X ^ 6 + X + 1
  have h2zero : (2 : Polynomial (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := rfl
    rw [← map_ofNat C 2, this, map_zero]
  have hmap : bls12P3Int.map (Int.castRingHom (ZMod 2)) = F := by
    simp only [bls12P3Int, F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    rw [h2zero]; ring
  rw [hmap]
  have hF_deg : F.natDegree = 6 := by
    have hdeg1 : (X + 1 : Polynomial (ZMod 2)).natDegree < (X ^ 6 : Polynomial (ZMod 2)).natDegree := by
      compute_degree!
    have heq : F = X ^ 6 + (X + 1) := by simp only [F]; ring
    rw [heq, natDegree_add_eq_left_of_natDegree_lt hdeg1, natDegree_X_pow]
  have hF_ne0 : F ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hF_deg; omega
  have hF_eval0 : F.eval 0 = 1 := by simp [F]
  have hF_eval1 : F.eval 1 = 1 := by simp [F]; decide
  have hno_low_dvd : ∀ p : Polynomial (ZMod 2), p ≠ 0 → 1 ≤ p.natDegree → p.natDegree ≤ 3 → ¬ p ∣ F := by
    intro p hp0 h1 h3 hdvd
    have hlc : p.leadingCoeff = 1 := zmod2_poly_monic hp0
    have hpe0 : p.eval 0 ≠ 0 := by
      intro h0
      rcases hdvd with ⟨q, hq⟩
      have := congrArg (eval 0) hq
      rw [eval_mul, h0, zero_mul, hF_eval0] at this
      exact one_ne_zero this
    have hpe1 : p.eval 1 ≠ 0 := by
      intro h1'
      rcases hdvd with ⟨q, hq⟩
      have := congrArg (eval 1) hq
      rw [eval_mul, h1', zero_mul, hF_eval1] at this
      exact one_ne_zero this
    have hdeg_cases : p.natDegree = 1 ∨ p.natDegree = 2 ∨ p.natDegree = 3 := by omega
    rcases hdeg_cases with hd1 | hd2 | hd3
    · have hp_eq : p = X + C (p.coeff 0) := by
        have hs := zmod2_poly_eq_sum 1 hd1
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
        have h1c : p.coeff 1 = 1 := by rw [← hd1]; exact hlc
        simpa [h1c, add_comm] using hs
      rcases zmod2_eq_zero_or_one (p.coeff 0) with hc0 | hc0
      · rw [hp_eq, hc0] at hpe0; simp at hpe0
      · rw [hp_eq, hc0] at hpe1; simp at hpe1; exact hpe1 (by decide)
    · have hp_eq : p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
        have hs := zmod2_poly_eq_sum 2 hd2
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
        have h2c : p.coeff 2 = 1 := by rw [leadingCoeff] at hlc; rwa [hd2] at hlc
        rw [h2c] at hs; simp only [map_one, one_mul, pow_zero, mul_one, pow_one] at hs
        linear_combination hs
      rcases zmod2_eq_zero_or_one (p.coeff 0) with hc0 | hc0
      · rw [hp_eq, hc0] at hpe0; simp at hpe0
      · rcases zmod2_eq_zero_or_one (p.coeff 1) with hc1 | hc1
        · rw [hp_eq, hc0, hc1] at hpe1; simp at hpe1; exact hpe1 (by decide)
        · have hp_val : p = X ^ 2 + X + 1 := by rw [hp_eq, hc0, hc1]; simp
          have hrem : F = p * (X ^ 4 + X ^ 3 + X + 1) + X := by
            rw [hp_val]; simp only [F]
            calc X ^ 6 + X + 1
                = (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X + 1) + X -
                  2 * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) := by ring
              _ = (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X + 1) + X := by rw [h2zero]; ring
          have hdvdX : p ∣ X := by
            have hsub : X = F - p * (X ^ 4 + X ^ 3 + X + 1) := by linear_combination -hrem
            rw [hsub]; exact dvd_sub hdvd (dvd_mul_right p _)
          have hle := natDegree_le_of_dvd hdvdX X_ne_zero
          rw [natDegree_X, hd2] at hle; omega
    · have hp_eq : p = X ^ 3 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
        have hs := zmod2_poly_eq_sum 3 hd3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at hs
        have h3c : p.coeff 3 = 1 := by rw [← hd3]; exact hlc
        rw [h3c] at hs; simp only [map_one, one_mul, pow_zero, mul_one, pow_one] at hs
        linear_combination hs
      rcases zmod2_eq_zero_or_one (p.coeff 0) with hc0 | hc0
      · rw [hp_eq, hc0] at hpe0; simp at hpe0
      · rcases zmod2_eq_zero_or_one (p.coeff 1) with hc1 | hc1 <;>
          rcases zmod2_eq_zero_or_one (p.coeff 2) with hc2 | hc2
        · rw [hp_eq, hc0, hc1, hc2] at hpe1; simp at hpe1; exact hpe1 (by decide)
        · have hp_val : p = X ^ 3 + X ^ 2 + 1 := by rw [hp_eq, hc0, hc1, hc2]; simp
          have hrem : F = p * (X ^ 3 + X ^ 2 + X) + (X ^ 2 + 1) := by
            rw [hp_val]; simp only [F]
            calc X ^ 6 + X + 1
                = (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X) + (X ^ 2 + 1) -
                  2 * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) := by ring
              _ = (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X) + (X ^ 2 + 1) := by rw [h2zero]; ring
          have hdvdR : p ∣ X ^ 2 + 1 := by
            have hsub : X ^ 2 + 1 = F - p * (X ^ 3 + X ^ 2 + X) := by linear_combination -hrem
            rw [hsub]; exact dvd_sub hdvd (dvd_mul_right p _)
          have hRne0 : (X ^ 2 + 1 : Polynomial (ZMod 2)) ≠ 0 := by
            intro h0; have := congrArg (eval 0) h0; simp at this
          have hRdeg : (X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree ≤ 2 := by compute_degree!
          have hle := natDegree_le_of_dvd hdvdR hRne0
          omega
        · have hp_val : p = X ^ 3 + X + 1 := by rw [hp_eq, hc0, hc1, hc2]; simp
          have hrem : F = p * p + (X ^ 2 + X) := by
            rw [hp_val]; simp only [F]
            calc X ^ 6 + X + 1
                = (X ^ 3 + X + 1) * (X ^ 3 + X + 1) + (X ^ 2 + X) -
                  2 * (X ^ 4 + X ^ 3 + X ^ 2 + X) := by ring
              _ = (X ^ 3 + X + 1) * (X ^ 3 + X + 1) + (X ^ 2 + X) := by rw [h2zero]; ring
          have hdvdR : p ∣ X ^ 2 + X := by
            have hsub : X ^ 2 + X = F - p * p := by linear_combination -hrem
            rw [hsub]; exact dvd_sub hdvd (dvd_mul_right p _)
          have hRne0 : (X ^ 2 + X : Polynomial (ZMod 2)) ≠ 0 := by
            intro h0
            have h2c := congrArg (fun r : Polynomial (ZMod 2) => r.coeff 2) h0
            simp [coeff_X] at h2c
          have hRdeg : (X ^ 2 + X : Polynomial (ZMod 2)).natDegree ≤ 2 := by compute_degree!
          have hle := natDegree_le_of_dvd hdvdR hRne0
          omega
        · rw [hp_eq, hc0, hc1, hc2] at hpe1
          simp at hpe1
          have hsum : (1 : ZMod 2) + 1 + 1 + 1 = 0 := by decide
          exact hpe1 (by linear_combination hsum)
  refine ⟨?_, ?_⟩
  · intro hunit
    have := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · intro p q hpq
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hpu, hqu⟩
    have hp0 : p ≠ 0 := fun h0 => hF_ne0 (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hF_ne0 (by rw [hpq, h0, mul_zero])
    have hp_pos : 1 ≤ p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      apply hpu
      rw [eq_C_of_natDegree_eq_zero hd0]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc0; apply hp0; rw [eq_C_of_natDegree_eq_zero hd0, hc0, map_zero]))
    have hq_pos : 1 ≤ q.natDegree := by
      by_contra h0
      have hd0 : q.natDegree = 0 := by omega
      apply hqu
      rw [eq_C_of_natDegree_eq_zero hd0]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc0; apply hq0; rw [eq_C_of_natDegree_eq_zero hd0, hc0, map_zero]))
    have hsum : p.natDegree + q.natDegree = 6 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hF_deg]
    by_cases hple : p.natDegree ≤ 3
    · exact hno_low_dvd p hp0 hp_pos hple ⟨q, hpq⟩
    · exact hno_low_dvd q hq0 hq_pos (by omega) ⟨p, by rw [mul_comm, hpq]⟩

private lemma padicValInt_eq_of_dvd_not_dvd {p : ℕ} [Fact (Nat.Prime p)] {z : ℤ} {k : ℕ}
    (hz : z ≠ 0) (hdvd : ((p : ℤ) ^ k) ∣ z) (hndvd : ¬ ((p : ℤ) ^ (k + 1)) ∣ z) :
    padicValInt p z = k := by
  have h1 : k ≤ padicValInt p z := by
    rw [padicValInt, padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hz) |>.symm]
    exact Int.natCast_dvd.mp (by simpa using hdvd)
  have h2 : ¬ (k + 1 ≤ padicValInt p z) := by
    intro hle
    apply hndvd
    have hd : p ^ (k + 1) ∣ z.natAbs :=
      (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hz)).mpr hle
    exact (Int.natCast_dvd.mpr hd).trans (by simp)
  omega

theorem bn_mod12_trichotomy_and_2adic_gap_proof :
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
  refine ⟨?_, irreducible_bls12P3_mod2, ?_⟩
  · -- Part (a): Exact BN mod-12 root-count trichotomy
    intro ℓ inst hℓ
    have hp : Nat.Prime ℓ := Fact.out
    intro rootCount
    have h2nz : (2 : ZMod ℓ) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt (ℓ := ℓ) 2 (by omega) (by omega)
    have h3nz : (3 : ZMod ℓ) ≠ 0 := by simpa using zmod_natCast_ne_zero_of_lt (ℓ := ℓ) 3 (by omega) (by omega)
    have h12nz : (12 : ZMod ℓ) ≠ 0 := by
      have : (12 : ZMod ℓ) = 2 * 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero (mul_ne_zero h2nz h2nz) h3nz
    have hsplit : ∀ (hmod3 : ℓ % 3 = 1),
        ∃ s : ZMod ℓ, s ^ 2 = -3 ∧
          let Δp : ZMod ℓ := (3 + s) ^ 2 - 24
          let Δm : ZMod ℓ := (3 - s) ^ 2 - 24
          Δp * Δm = 3 * 12 ^ 2 ∧ Δp ≠ 0 ∧ Δm ≠ 0 ∧
          rootCount = (if IsSquare Δp then 2 else 0) + (if IsSquare Δm then 2 else 0) := by
      intro hmod3
      rcases isSquare_neg_three_of_mod_three_eq_one ℓ hℓ hmod3 with ⟨s, hs⟩
      have hs2 : s ^ 2 = -3 := by rw [sq, ← hs]
      have hsnz : s ≠ 0 := by
        intro h0
        have h30 : (3 : ZMod ℓ) = 0 := by
          rw [h0] at hs2; linear_combination hs2
        exact h3nz h30
      set Δp : ZMod ℓ := (3 + s) ^ 2 - 24
      set Δm : ZMod ℓ := (3 - s) ^ 2 - 24
      have hprod : Δp * Δm = 3 * 12 ^ 2 := by
        simp only [Δp, Δm]
        linear_combination (s ^ 2 - 69) * hs2
      have hprod_nz : Δp * Δm ≠ 0 := by
        rw [hprod]; exact mul_ne_zero h3nz (pow_ne_zero 2 h12nz)
      have hΔp_nz : Δp ≠ 0 := left_ne_zero_of_mul hprod_nz
      have hΔm_nz : Δm ≠ 0 := right_ne_zero_of_mul hprod_nz
      let Sp := Finset.univ.filter (fun x : ZMod ℓ => 6 * x ^ 2 + (3 + s) * x + 1 = 0)
      let Sm := Finset.univ.filter (fun x : ZMod ℓ => 6 * x ^ 2 + (3 - s) * x + 1 = 0)
      have hunion : Finset.univ.filter (fun x : ZMod ℓ =>
          (bnPInt.map (Int.castRingHom (ZMod ℓ))).eval x = 0) = Sp ∪ Sm := by
        ext x
        simp only [Sp, Sm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfac : (bnPInt.map (Int.castRingHom (ZMod ℓ))).eval x =
            (6 * x ^ 2 + (3 + s) * x + 1) * (6 * x ^ 2 + (3 - s) * x + 1) := by
          simp only [bnPInt, eval_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat,
            eval₂_one]
          linear_combination x ^ 2 * hs2
        rw [hfac, mul_eq_zero]
      have hdisj : Disjoint Sp Sm := by
        rw [Finset.disjoint_left]
        intro x hxp hxm
        simp only [Sp, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hxp hxm
        have hsub : 2 * s * x = 0 := by linear_combination hxp - hxm
        have hx0 : x = 0 := (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero h2nz hsnz)
        rw [hx0] at hxp; simp at hxp
      have hcard : rootCount = Sp.card + Sm.card := by
        simp only [rootCount, hunion, Finset.card_union_of_disjoint hdisj]
      refine ⟨s, hs2, hprod, hΔp_nz, hΔm_nz, ?_⟩
      rw [hcard, card_quad_roots_bn hℓ (3 + s) hΔp_nz, card_quad_roots_bn hℓ (3 - s) hΔm_nz]
    refine ⟨?_, ?_, ?_⟩
    · intro h511
      have hmod3 : ℓ % 3 = 2 := by omega
      have hno := (cm_splitting_obstruction_proof.2.1 ℓ hp hℓ hmod3).2.2.1
      have hemp : Finset.univ.filter (fun x : ZMod ℓ =>
          (bnPInt.map (Int.castRingHom (ZMod ℓ))).eval x = 0) = ∅ := by
        ext x; simp [hno x]
      simp only [rootCount, hemp, Finset.card_empty]
    · intro h7
      rcases hsplit (by omega) with ⟨s, _, hprod, hΔp_nz, hΔm_nz, hrc⟩
      set Δp : ZMod ℓ := (3 + s) ^ 2 - 24
      set Δm : ZMod ℓ := (3 - s) ^ 2 - 24
      have hnsq3 : ¬ IsSquare (3 : ZMod ℓ) := not_isSquare_three_of_mod_twelve_eq_seven ℓ h7
      have hchar_mul : quadraticChar (ZMod ℓ) Δp * quadraticChar (ZMod ℓ) Δm = -1 := by
        rw [← map_mul, hprod, map_mul, quadraticChar_sq_one' h12nz, mul_one]
        exact quadraticChar_neg_one_iff_not_isSquare.mpr hnsq3
      have hχp : quadraticChar (ZMod ℓ) Δp = 1 ∨ quadraticChar (ZMod ℓ) Δp = -1 :=
        quadraticChar_dichotomy hΔp_nz
      have hχm : quadraticChar (ZMod ℓ) Δm = 1 ∨ quadraticChar (ZMod ℓ) Δm = -1 :=
        quadraticChar_dichotomy hΔm_nz
      rw [hrc]
      rcases hχp with hp1 | hp2 <;> rcases hχm with hm1 | hm2
      · rw [hp1, hm1] at hchar_mul; norm_num at hchar_mul
      · have hsqp : IsSquare Δp := (quadraticChar_one_iff_isSquare hΔp_nz).mp hp1
        have hnsqm : ¬ IsSquare Δm := quadraticChar_neg_one_iff_not_isSquare.mp hm2
        simp [hsqp, hnsqm]
      · have hnsqp : ¬ IsSquare Δp := quadraticChar_neg_one_iff_not_isSquare.mp hp2
        have hsqm : IsSquare Δm := (quadraticChar_one_iff_isSquare hΔm_nz).mp hm1
        simp [hnsqp, hsqm]
      · rw [hp2, hm2] at hchar_mul; norm_num at hchar_mul
    · intro h1
      rcases hsplit (by omega) with ⟨s, _, hprod, hΔp_nz, hΔm_nz, hrc⟩
      set Δp : ZMod ℓ := (3 + s) ^ 2 - 24
      set Δm : ZMod ℓ := (3 - s) ^ 2 - 24
      have hsq3 : IsSquare (3 : ZMod ℓ) := isSquare_three_of_mod_twelve_eq_one ℓ hℓ h1
      have hchar_mul : quadraticChar (ZMod ℓ) Δp * quadraticChar (ZMod ℓ) Δm = 1 := by
        rw [← map_mul, hprod, map_mul, quadraticChar_sq_one' h12nz, mul_one]
        exact (quadraticChar_one_iff_isSquare h3nz).mpr hsq3
      have hχp : quadraticChar (ZMod ℓ) Δp = 1 ∨ quadraticChar (ZMod ℓ) Δp = -1 :=
        quadraticChar_dichotomy hΔp_nz
      have hχm : quadraticChar (ZMod ℓ) Δm = 1 ∨ quadraticChar (ZMod ℓ) Δm = -1 :=
        quadraticChar_dichotomy hΔm_nz
      rw [hrc]
      rcases hχp with hp1 | hp2 <;> rcases hχm with hm1 | hm2
      · have hsqp : IsSquare Δp := (quadraticChar_one_iff_isSquare hΔp_nz).mp hp1
        have hsqm : IsSquare Δm := (quadraticChar_one_iff_isSquare hΔm_nz).mp hm1
        right; simp [hsqp, hsqm]
      · rw [hp1, hm2] at hchar_mul; norm_num at hchar_mul
      · rw [hp2, hm1] at hchar_mul; norm_num at hchar_mul
      · have hnsqp : ¬ IsSquare Δp := quadraticChar_neg_one_iff_not_isSquare.mp hp2
        have hnsqm : ¬ IsSquare Δm := quadraticChar_neg_one_iff_not_isSquare.mp hm2
        left; simp [hnsqp, hnsqm]
  · -- Part (b): Exact 2-adic and 3-adic valuation gap for coprime (a, b) ∈ ℤ²
    intro a b hgcd
    have hbn_ne0 : bnHomog a b ≠ 0 := by
      intro h0
      have hid : bnHomog a b = (6 * a ^ 2 + 3 * a * b + b ^ 2) ^ 2 + 3 * (a * b) ^ 2 := by
        simp only [bnHomog]; ring
      rw [hid] at h0
      have h1 : (6 * a ^ 2 + 3 * a * b + b ^ 2) ^ 2 ≥ 0 := sq_nonneg _
      have h2 : (a * b) ^ 2 ≥ 0 := sq_nonneg _
      have hab0 : a * b = 0 := sq_eq_zero_iff.mp (by nlinarith)
      have hq0 : 6 * a ^ 2 + 3 * a * b + b ^ 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
      rcases mul_eq_zero.mp hab0 with rfl | rfl
      · have hb0 : b = 0 := sq_eq_zero_iff.mp (by nlinarith)
        subst hb0; simp at hgcd
      · have ha0 : a = 0 := sq_eq_zero_iff.mp (by nlinarith)
        subst ha0; simp at hgcd
    have hcop : ∀ d : ℤ, d ∣ a → d ∣ b → d.natAbs = 1 := fun d ha hb => by
      have hd : d.natAbs ∣ Int.gcd a b := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ha)
        (Int.natAbs_dvd_natAbs.mpr hb)
      rw [hgcd] at hd; exact Nat.eq_one_of_dvd_one hd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h2case : (if (2 : ℤ) ∣ b then (4 : ℤ) ∣ bnHomog a b ∧ ¬((8 : ℤ) ∣ bnHomog a b)
        else ¬((2 : ℤ) ∣ bnHomog a b)) := by
      split_ifs with hb2
      · rcases hb2 with ⟨k, rfl⟩
        have ha2 : ¬((2 : ℤ) ∣ a) := fun ha => by
          have := hcop 2 ha ⟨k, rfl⟩; norm_num at this
        obtain ⟨j, rfl⟩ : ∃ j : ℤ, a = 2 * j + 1 := ⟨a / 2, by omega⟩
        have heq : bnHomog (2 * j + 1) (2 * k) =
            8 * (72 * j ^ 4 + 144 * j ^ 3 + 108 * j ^ 2 + 36 * j + 4 +
              72 * j ^ 3 * k + 108 * j ^ 2 * k + 54 * j * k + 9 * k +
              48 * j ^ 2 * k ^ 2 + 48 * j * k ^ 2 + 12 * k ^ 2 +
              12 * j * k ^ 3 + 6 * k ^ 3 + 2 * k ^ 4) + 4 := by
          simp only [bnHomog]; ring
        refine ⟨⟨2 * (72 * j ^ 4 + 144 * j ^ 3 + 108 * j ^ 2 + 36 * j + 4 +
              72 * j ^ 3 * k + 108 * j ^ 2 * k + 54 * j * k + 9 * k +
              48 * j ^ 2 * k ^ 2 + 48 * j * k ^ 2 + 12 * k ^ 2 +
              12 * j * k ^ 3 + 6 * k ^ 3 + 2 * k ^ 4) + 1, by linarith⟩, ?_⟩
        rintro ⟨m, hm⟩
        omega
      · obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = 2 * k + 1 := ⟨b / 2, by omega⟩
        have heq : bnHomog a (2 * k + 1) =
            2 * (18 * a ^ 4 + 36 * a ^ 3 * k + 18 * a ^ 3 + 48 * a ^ 2 * k ^ 2 +
              48 * a ^ 2 * k + 12 * a ^ 2 + 24 * a * k ^ 3 + 36 * a * k ^ 2 +
              18 * a * k + 3 * a + 8 * k ^ 4 + 16 * k ^ 3 + 12 * k ^ 2 + 4 * k) + 1 := by
          simp only [bnHomog]; ring
        rintro ⟨m, hm⟩
        omega
    have hv2 : padicValInt 2 (bnHomog a b) = (if (2 : ℤ) ∣ b then 2 else 0) := by
      split_ifs with hb2
      · simp only [hb2, ↓reduceIte] at h2case
        exact padicValInt_eq_of_dvd_not_dvd hbn_ne0 (by simpa using h2case.1) (by simpa using h2case.2)
      · simp only [hb2, ↓reduceIte] at h2case
        exact padicValInt_eq_of_dvd_not_dvd hbn_ne0 (by simp) (by simpa using h2case)
    have h3case : (if (3 : ℤ) ∣ b then (9 : ℤ) ∣ bnHomog a b ∧ ¬((27 : ℤ) ∣ bnHomog a b)
        else ¬((3 : ℤ) ∣ bnHomog a b)) := by
      split_ifs with hb3
      · rcases hb3 with ⟨k, rfl⟩
        have ha3 : ¬((3 : ℤ) ∣ a) := fun ha => by
          have := hcop 3 ha ⟨k, rfl⟩; norm_num at this
        have ha_cases : (∃ j : ℤ, a = 3 * j + 1) ∨ (∃ j : ℤ, a = 3 * j + 2) := by
          rcases (show a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h
          · exact Or.inl ⟨a / 3, by omega⟩
          · exact Or.inr ⟨a / 3, by omega⟩
        rcases ha_cases with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have heq : bnHomog (3 * j + 1) (3 * k) =
              27 * (108 * j ^ 4 + 144 * j ^ 3 + 72 * j ^ 2 + 16 * j + 1 +
                108 * j ^ 3 * k + 108 * j ^ 2 * k + 36 * j * k + 4 * k +
                72 * j ^ 2 * k ^ 2 + 48 * j * k ^ 2 + 8 * k ^ 2 +
                18 * j * k ^ 3 + 6 * k ^ 3 + 3 * k ^ 4) + 9 := by
            simp only [bnHomog]; ring
          refine ⟨⟨3 * (108 * j ^ 4 + 144 * j ^ 3 + 72 * j ^ 2 + 16 * j + 1 +
                108 * j ^ 3 * k + 108 * j ^ 2 * k + 36 * j * k + 4 * k +
                72 * j ^ 2 * k ^ 2 + 48 * j * k ^ 2 + 8 * k ^ 2 +
                18 * j * k ^ 3 + 6 * k ^ 3 + 3 * k ^ 4) + 1, by linarith⟩, ?_⟩
          rintro ⟨m, hm⟩
          omega
        · have heq : bnHomog (3 * j + 2) (3 * k) =
              27 * (108 * j ^ 4 + 288 * j ^ 3 + 288 * j ^ 2 + 128 * j + 21 +
                108 * j ^ 3 * k + 216 * j ^ 2 * k + 144 * j * k + 32 * k +
                72 * j ^ 2 * k ^ 2 + 96 * j * k ^ 2 + 32 * k ^ 2 +
                18 * j * k ^ 3 + 12 * k ^ 3 + 3 * k ^ 4) + 9 := by
            simp only [bnHomog]; ring
          refine ⟨⟨3 * (108 * j ^ 4 + 288 * j ^ 3 + 288 * j ^ 2 + 128 * j + 21 +
                108 * j ^ 3 * k + 216 * j ^ 2 * k + 144 * j * k + 32 * k +
                72 * j ^ 2 * k ^ 2 + 96 * j * k ^ 2 + 32 * k ^ 2 +
                18 * j * k ^ 3 + 12 * k ^ 3 + 3 * k ^ 4) + 1, by linarith⟩, ?_⟩
          rintro ⟨m, hm⟩
          omega
      · have hb_cases : (∃ k : ℤ, b = 3 * k + 1) ∨ (∃ k : ℤ, b = 3 * k + 2) := by
          rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h | h
          · exact Or.inl ⟨b / 3, by omega⟩
          · exact Or.inr ⟨b / 3, by omega⟩
        rcases hb_cases with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have heq : bnHomog a (3 * k + 1) =
              3 * (12 * a ^ 4 + 12 * a ^ 3 * (3 * k + 1) + 8 * a ^ 2 * (3 * k + 1) ^ 2 +
                2 * a * (3 * k + 1) ^ 3 + 27 * k ^ 4 + 36 * k ^ 3 + 18 * k ^ 2 + 4 * k) + 1 := by
            simp only [bnHomog]; ring
          rintro ⟨m, hm⟩
          omega
        · have heq : bnHomog a (3 * k + 2) =
              3 * (12 * a ^ 4 + 12 * a ^ 3 * (3 * k + 2) + 8 * a ^ 2 * (3 * k + 2) ^ 2 +
                2 * a * (3 * k + 2) ^ 3 + 27 * k ^ 4 + 72 * k ^ 3 + 72 * k ^ 2 + 32 * k + 5) + 1 := by
            simp only [bnHomog]; ring
          rintro ⟨m, hm⟩
          omega
    have hv3 : padicValInt 3 (bnHomog a b) = (if (3 : ℤ) ∣ b then 2 else 0) := by
      split_ifs with hb3
      · simp only [hb3, ↓reduceIte] at h3case
        exact padicValInt_eq_of_dvd_not_dvd hbn_ne0 (by simpa using h3case.1) (by simpa using h3case.2)
      · simp only [hb3, ↓reduceIte] at h3case
        exact padicValInt_eq_of_dvd_not_dvd hbn_ne0 (by simp) (by simpa using h3case)
    have hbls_ndvd2 : ¬((2 : ℤ) ∣ bls12P3Homog a b) := by
      intro h2
      have hnotboth : ¬(a % 2 = 0 ∧ b % 2 = 0) := fun ⟨ha0, hb0⟩ => by
        have := hcop 2 (Int.dvd_of_emod_eq_zero ha0) (Int.dvd_of_emod_eq_zero hb0)
        norm_num at this
      have ha_cases : (∃ j : ℤ, a = 2 * j) ∨ (∃ j : ℤ, a = 2 * j + 1) := by
        rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h
        · exact Or.inl ⟨a / 2, by omega⟩
        · exact Or.inr ⟨a / 2, by omega⟩
      have hb_cases : (∃ k : ℤ, b = 2 * k) ∨ (∃ k : ℤ, b = 2 * k + 1) := by
        rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with h | h
        · exact Or.inl ⟨b / 2, by omega⟩
        · exact Or.inr ⟨b / 2, by omega⟩
      rcases ha_cases with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> rcases hb_cases with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact hnotboth ⟨by omega, by omega⟩
      · have heq : bls12P3Homog (2 * j) (2 * k + 1) =
            2 * (32 * j ^ 6 - 32 * j ^ 5 * (2 * k + 1) + 8 * j ^ 3 * (2 * k + 1) ^ 3 +
              j * (2 * k + 1) ^ 5 + 32 * k ^ 6 + 96 * k ^ 5 + 120 * k ^ 4 + 80 * k ^ 3 +
              30 * k ^ 2 + 6 * k) + 1 := by
          simp only [bls12P3Homog]; ring
        rcases h2 with ⟨m, hm⟩; omega
      · have heq : bls12P3Homog (2 * j + 1) (2 * k) =
            2 * (32 * j ^ 6 + 96 * j ^ 5 + 120 * j ^ 4 + 80 * j ^ 3 + 30 * j ^ 2 + 6 * j -
              2 * (2 * j + 1) ^ 5 * k + 8 * (2 * j + 1) ^ 3 * k ^ 3 +
              16 * (2 * j + 1) * k ^ 5 + 32 * k ^ 6) + 1 := by
          simp only [bls12P3Homog]; ring
        rcases h2 with ⟨m, hm⟩; omega
      · have heq : bls12P3Homog (2 * j + 1) (2 * k + 1) =
            2 * (32 * j ^ 6 + 96 * j ^ 5 + 120 * j ^ 4 + 80 * j ^ 3 + 30 * j ^ 2 + 6 * j -
              (2 * j + 1) ^ 5 * (2 * k + 1) + (2 * j + 1) ^ 3 * (2 * k + 1) ^ 3 +
              j * (2 * k + 1) ^ 5 +
              16 * k ^ 5 + 40 * k ^ 4 + 40 * k ^ 3 + 20 * k ^ 2 + 5 * k +
              32 * k ^ 6 + 96 * k ^ 5 + 120 * k ^ 4 + 80 * k ^ 3 + 30 * k ^ 2 + 6 * k + 1) + 1 := by
          simp only [bls12P3Homog]; ring
        rcases h2 with ⟨m, hm⟩; omega
    have hbls_v2 : padicValInt 2 (bls12P3Homog a b) = 0 := by
      by_cases hz : bls12P3Homog a b = 0
      · rw [hz, padicValInt.zero]
      · exact padicValInt_eq_of_dvd_not_dvd hz (by simp) (by simpa using hbls_ndvd2)
    exact ⟨h2case, hv2, h3case, hv3, hbls_ndvd2, hbls_v2⟩

/-! ## Theorem 10: STNFS Security Separation Under Explicit Smoothness Hypotheses -/

private lemma cep_optimization_core {B cStar : ℝ} (hB_pos : 0 < B) (hcStar_pos : 0 < cStar)
    (hcStar_cube : cStar ^ 3 = (64 / 9 : ℝ) * B) :
    (∀ (γ c_B c_S : ℝ), 0 < γ → 0 < c_B → 0 < c_S →
      c_B + (1 / (3 * c_B)) * (1 / γ + B * γ * c_S) ≤ c_S →
      cStar ≤ max (2 * c_B) c_S) ∧
    ∃! triple : ℝ × ℝ × ℝ,
      0 < triple.1 ∧ 0 < triple.2.1 ∧ 0 < triple.2.2 ∧
      triple.2.1 + (1 / (3 * triple.2.1)) *
        (1 / triple.1 + B * triple.1 * triple.2.2) ≤ triple.2.2 ∧
      max (2 * triple.2.1) triple.2.2 = cStar ∧
      triple.2.2 = 2 * triple.2.1 := by
  have hlb : ∀ (γ c_B c_S : ℝ), 0 < γ → 0 < c_B → 0 < c_S →
      c_B + (1 / (3 * c_B)) * (1 / γ + B * γ * c_S) ≤ c_S →
      cStar ≤ c_S ∧ (c_S = cStar → c_B = cStar / 2 ∧ γ = 3 * cStar / (8 * B)) := by
    intro γ c_B c_S hγ hcB hcS hcep
    have h1 : 1 / γ + B * γ * c_S ≤ 3 * c_B * (c_S - c_B) := by
      have hmul := mul_le_mul_of_nonneg_left hcep (by positivity : 0 ≤ 3 * c_B)
      have hcancel : 3 * c_B * (c_B + 1 / (3 * c_B) * (1 / γ + B * γ * c_S)) =
          3 * c_B ^ 2 + (1 / γ + B * γ * c_S) := by field_simp
      linarith
    have h2 : 3 * c_B * (c_S - c_B) ≤ (3 / 4 : ℝ) * c_S ^ 2 := by
      have : (3 / 4 : ℝ) * c_S ^ 2 - 3 * c_B * (c_S - c_B) = 3 * (c_B - c_S / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (c_B - c_S / 2)]
    have h3 : 1 / γ + B * γ * c_S ≤ (3 / 4 : ℝ) * c_S ^ 2 := h1.trans h2
    have hdisc : (2 * B * c_S * γ - (3 / 4 : ℝ) * c_S ^ 2) ^ 2 ≤
        ((9 / 16 : ℝ) * c_S ^ 4 - 4 * B * c_S) := by
      have hmulγ : 1 + B * c_S * γ ^ 2 ≤ (3 / 4 : ℝ) * c_S ^ 2 * γ := by
        have := mul_le_mul_of_nonneg_right h3 hγ.le
        field_simp at this
        linarith
      have h4 := mul_le_mul_of_nonneg_left hmulγ (by positivity : 0 ≤ 4 * B * c_S)
      linarith
    have h916 : 4 * B * c_S ≤ (9 / 16 : ℝ) * c_S ^ 4 := by
      nlinarith [sq_nonneg (2 * B * c_S * γ - (3 / 4 : ℝ) * c_S ^ 2)]
    have hcube_le : cStar ^ 3 ≤ c_S ^ 3 := by
      rw [hcStar_cube]
      nlinarith
    have hcS_ge : cStar ≤ c_S := by
      by_contra hlt
      push Not at hlt
      have : c_S ^ 3 < cStar ^ 3 := pow_lt_pow_left₀ hlt hcS.le (by norm_num)
      linarith
    refine ⟨hcS_ge, ?_⟩
    intro heq_cS
    subst c_S
    have h916_eq : (9 / 16 : ℝ) * cStar ^ 4 - 4 * B * cStar = 0 := by
      have := congrArg (· * cStar) hcStar_cube
      linarith
    have hsq_g : (2 * B * cStar * γ - (3 / 4 : ℝ) * cStar ^ 2) ^ 2 = 0 := by
      have hle0 : (2 * B * cStar * γ - (3 / 4 : ℝ) * cStar ^ 2) ^ 2 ≤ 0 := by
        linarith [hdisc, h916_eq]
      exact le_antisymm hle0 (sq_nonneg _)
    have hγ_eq : γ = 3 * cStar / (8 * B) := by
      have hlin : 2 * B * cStar * γ = (3 / 4 : ℝ) * cStar ^ 2 := by
        have := sq_eq_zero_iff.mp hsq_g; linarith
      have h2Bc : 2 * B * cStar ≠ 0 := by positivity
      field_simp
      nlinarith
    have h3_eq : 1 / γ + B * γ * cStar = (3 / 4 : ℝ) * cStar ^ 2 := by
      rw [hγ_eq]
      field_simp
      linarith [hcStar_cube]
    have hcb_sq : 3 * (c_B - cStar / 2) ^ 2 = 0 := by
      have hle0 : 3 * (c_B - cStar / 2) ^ 2 ≤ 0 := by
        have hid : 3 * (c_B - cStar / 2) ^ 2 = (3 / 4 : ℝ) * cStar ^ 2 - 3 * c_B * (cStar - c_B) := by
          ring
        linarith
      exact le_antisymm hle0 (by positivity)
    have hcB_eq : c_B = cStar / 2 := by
      have : (c_B - cStar / 2) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    exact ⟨hcB_eq, hγ_eq⟩
  refine ⟨?_, ?_⟩
  · intro γ c_B c_S hγ hcB hcS hcep
    exact (hlb γ c_B c_S hγ hcB hcS hcep).1.trans (le_max_right _ _)
  · refine ⟨(3 * cStar / (8 * B), cStar / 2, cStar), ?_, ?_⟩
    · refine ⟨by positivity, by positivity, hcStar_pos, ?_, ?_, by ring⟩
      · have heq : cStar / 2 + 1 / (3 * (cStar / 2)) *
            (1 / (3 * cStar / (8 * B)) + B * (3 * cStar / (8 * B)) * cStar) = cStar := by
          field_simp
          linarith [hcStar_cube]
        exact le_of_eq heq
      · simp [show 2 * (cStar / 2) = cStar by ring]
    · rintro ⟨γ, c_B, c_S⟩ ⟨hγ, hcB, hcS, hcep, hmax, _⟩
      have h1 := hlb γ c_B c_S hγ hcB hcS hcep
      have hcS_le : c_S ≤ cStar := hmax ▸ le_max_right _ _
      have hcS_eq : c_S = cStar := le_antisymm hcS_le h1.1
      rcases h1.2 hcS_eq with ⟨hcB_eq, hγ_eq⟩
      exact Prod.ext hγ_eq (Prod.ext hcB_eq hcS_eq)

theorem stnfs_security_separation_under_smoothness_proof :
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
  refine ⟨?_, ?_⟩
  · intro cost hmono U hU
    have hpoint : ∀ (η κ : ℕ) (E logB : ℝ), η * κ = 12 → 1 < E →
        cost (Real.log (stnfsNormEnvelope η κ 4 U E)) logB <
          cost (Real.log (stnfsNormEnvelope η κ 6 U E)) logB := by
      intro η κ E logB hk12 hE
      have hη : 0 < η := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hk12; omega
      have hκ : 0 < κ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk12; omega
      have h5 := fixed_subgroup_monotone_separation_proof η κ hη hκ U E hU hE
      have hlog_lt : Real.log (stnfsNormEnvelope η κ 4 U E) <
          Real.log (stnfsNormEnvelope η κ 6 U E) :=
        Real.log_lt_log (h5.1 4) (h5.2.2 hk12).2
      exact hmono _ _ logB hlog_lt
    refine ⟨hpoint, ?_⟩
    intro T S hT hS hT12 hS1
    have hprod_ne : (T ×ˢ S).Nonempty := hT.product hS
    let f6 : (ℕ × ℕ) × (ℝ × ℝ) → ℝ := fun x =>
      cost (Real.log (stnfsNormEnvelope x.1.1 x.1.2 6 U x.2.1)) x.2.2
    rcases Finset.exists_min_image (T ×ˢ S) f6 hprod_ne with ⟨⟨t₁, p₁⟩, hmem, hmin⟩
    rcases Finset.mem_product.mp hmem with ⟨ht₁, hp₁⟩
    refine ⟨t₁, ht₁, p₁, hp₁, ?_⟩
    intro t₂ ht₂ p₂ hp₂
    have hlt := hpoint t₁.1 t₁.2 p₁.1 p₁.2 (hT12 t₁ ht₁) (hS1 p₁ hp₁)
    have hle : f6 (t₁, p₁) ≤ f6 (t₂, p₂) := hmin (t₂, p₂) (Finset.mem_product.mpr ⟨ht₂, hp₂⟩)
    exact lt_of_lt_of_le hlt hle
  · intro d m hd hm
    have hB_pos : 0 < (m / (m + 1)) * (1 + 1 / d) := by positivity
    have hcStar_pos : 0 < stnfsAsymptoticConst d m := by unfold stnfsAsymptoticConst; positivity
    have hcStar_cube : (stnfsAsymptoticConst d m) ^ 3 =
        (64 / 9 : ℝ) * ((m / (m + 1)) * (1 + 1 / d)) := by
      unfold stnfsAsymptoticConst
      have hnn : 0 ≤ (64 / 9 : ℝ) * (m / (m + 1)) * (1 + 1 / d) := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
      ring
    exact cep_optimization_core hB_pos hcStar_pos hcStar_cube

end StnfsTowerSeparation
