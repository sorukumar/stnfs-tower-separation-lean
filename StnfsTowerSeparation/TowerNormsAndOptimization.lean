/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import StnfsTowerSeparation.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Theorems 4–7: Tower Resultant Norm Bounds, Fixed-Subgroup Separation, Crossover & AM-GM Law

Proves:
- `tower_resultant_norm_bound_proof` (Theorem 4): exact bi-homogeneity of the STNFS tower norm
  `N_f(φ) = Res_t(h, Res_x(f, φ; d_f, m))` and closed-form Sylvester/root-product upper bounds for
  both untwisted (`f, g ∈ ℤ[x]`) and twisted (`f, g ∈ (ℤ[t])[x]`) towers.
- `fixed_subgroup_monotone_separation_proof` (Theorem 5): strict monotonicity of the STNFS
  norm-product envelope in `d = deg P_p` at fixed subgroup security (`E^24` separation for `k = 12`).
- `stnfs_vs_extnfs_crossover_proof` (Theorem 6): exact STNFS vs General Conjugation exTNFS crossover
  `E < p^(1 / (2κd))` and concrete `(6, 2)` crossover bounds for `BN254` and `BLS12-381`.
- `amgm_asymptotic_constant_law_proof` (Theorem 7): exact real-algebraic optimality law unifying
  GNFS, Conjugation exTNFS, STNFS (`BN`, `BLS12`), and SNFS constants, with unique optimal `γ*`
  and strict monotone convergence to `(32/9)^(1/3)` as `d → ∞`.
-/

@[expose] public section

namespace StnfsTowerSeparation

open Polynomial

/-! ## Theorem 4: Tower Resultant Bi-Homogeneity and Norm-Product Upper Bound -/

private lemma cauchy_root_bound (h : Polynomial ℤ) (hh_monic : h.Monic)
    (H : ℝ) (hH0 : 0 ≤ H) (hH : ∀ i, |(h.coeff i : ℝ)| ≤ H)
    {α : ℂ} (hα : (h.map (Int.castRingHom ℂ)).eval α = 0) :
    ‖α‖ ≤ 1 + H := by
  by_cases hle : ‖α‖ ≤ 1
  · linarith
  · push Not at hle
    set η := h.natDegree
    have hmap_monic : (h.map (Int.castRingHom ℂ)).Monic := hh_monic.map _
    have hmap_deg : (h.map (Int.castRingHom ℂ)).natDegree = η := hh_monic.natDegree_map _
    have heval : (h.map (Int.castRingHom ℂ)).eval α =
        α ^ η + ∑ i ∈ Finset.range η, ((h.coeff i : ℤ) : ℂ) * α ^ i := by
      rw [eval_eq_sum_range, hmap_deg, Finset.sum_range_succ, add_comm]
      congr 1
      · have : (h.map (Int.castRingHom ℂ)).coeff η = 1 := by
          rw [← hmap_deg]; exact hmap_monic.leadingCoeff
        rw [this, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [coeff_map, eq_intCast]
    rw [heval] at hα
    have hpow_eq : α ^ η = -(∑ i ∈ Finset.range η, ((h.coeff i : ℤ) : ℂ) * α ^ i) :=
      eq_neg_of_add_eq_zero_left hα
    have hnorm_le : ‖α‖ ^ η ≤ H * ∑ i ∈ Finset.range η, ‖α‖ ^ i := by
      calc ‖α‖ ^ η = ‖α ^ η‖ := (norm_pow α η).symm
        _ = ‖-(∑ i ∈ Finset.range η, ((h.coeff i : ℤ) : ℂ) * α ^ i)‖ := by rw [hpow_eq]
        _ = ‖∑ i ∈ Finset.range η, ((h.coeff i : ℤ) : ℂ) * α ^ i‖ := norm_neg _
        _ ≤ ∑ i ∈ Finset.range η, ‖((h.coeff i : ℤ) : ℂ) * α ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range η, H * ‖α‖ ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_right (hH i) (pow_nonneg (norm_nonneg _) _)
        _ = H * ∑ i ∈ Finset.range η, ‖α‖ ^ i := by rw [Finset.mul_sum]
    have hgeom : (∑ i ∈ Finset.range η, ‖α‖ ^ i) * (‖α‖ - 1) = ‖α‖ ^ η - 1 :=
      geom_sum_mul ‖α‖ η
    have hsub_pos : 0 < ‖α‖ - 1 := by linarith
    have hmul : ‖α‖ ^ η * (‖α‖ - 1) ≤ H * (‖α‖ ^ η - 1) := by
      calc ‖α‖ ^ η * (‖α‖ - 1)
          ≤ (H * ∑ i ∈ Finset.range η, ‖α‖ ^ i) * (‖α‖ - 1) :=
            mul_le_mul_of_nonneg_right hnorm_le hsub_pos.le
        _ = H * ((∑ i ∈ Finset.range η, ‖α‖ ^ i) * (‖α‖ - 1)) := by ring
        _ = H * (‖α‖ ^ η - 1) := by rw [hgeom]
    have hpow_pos : 0 < ‖α‖ ^ η := pow_pos (by linarith) η
    have hfinal : ‖α‖ ^ η * (‖α‖ - 1) ≤ ‖α‖ ^ η * H := by nlinarith
    have : ‖α‖ - 1 ≤ H := le_of_mul_le_mul_left hfinal hpow_pos
    linarith

private lemma eval_intPoly_norm_bound {η : ℕ} (hη : 1 ≤ η) {H M : ℝ} (hH0 : 0 ≤ H) (hM0 : 0 ≤ M)
    {α : ℂ} (hα : ‖α‖ ≤ 1 + H) (p : Polynomial ℤ)
    (hdeg : ∀ i, η ≤ i → p.coeff i = 0) (hcoeff : ∀ i, |(p.coeff i : ℝ)| ≤ M) :
    ‖(p.map (Int.castRingHom ℂ)).eval α‖ ≤ M * ((η : ℝ) * (1 + H) ^ (η - 1)) := by
  have heval : (p.map (Int.castRingHom ℂ)).eval α =
      ∑ i ∈ Finset.range η, ((p.coeff i : ℤ) : ℂ) * α ^ i := by
    rw [eval_eq_sum_range' (n := η)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_map, eq_intCast]
    · by_cases hp0 : p.map (Int.castRingHom ℂ) = 0
      · rw [hp0, natDegree_zero]; omega
      · by_contra hge
        push Not at hge
        have hnz : (p.map (Int.castRingHom ℂ)).coeff (p.map (Int.castRingHom ℂ)).natDegree ≠ 0 :=
          leadingCoeff_ne_zero.mpr hp0
        rw [coeff_map, hdeg _ hge, map_zero] at hnz
        exact hnz rfl
  rw [heval]
  calc ‖∑ i ∈ Finset.range η, ((p.coeff i : ℤ) : ℂ) * α ^ i‖
      ≤ ∑ i ∈ Finset.range η, ‖((p.coeff i : ℤ) : ℂ) * α ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range η, M * (1 + H) ^ (η - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      have h1H : (1 : ℝ) ≤ 1 + H := by linarith
      have hpow1 : ‖α‖ ^ i ≤ (1 + H) ^ i := pow_le_pow_left₀ (norm_nonneg _) hα i
      have hpow2 : (1 + H) ^ i ≤ (1 + H) ^ (η - 1) := pow_le_pow_right₀ h1H (by omega)
      exact mul_le_mul (hcoeff i) (hpow1.trans hpow2) (pow_nonneg (norm_nonneg _) _) hM0
    _ = (η : ℝ) * (M * (1 + H) ^ (η - 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = M * ((η : ℝ) * (1 + H) ^ (η - 1)) := by ring

private lemma finset_prod_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {C : ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfC : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have haC : f a ≤ C := hfC a (Finset.mem_insert_self a t)
    have hC0 : 0 ≤ C := ha0.trans haC
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have htC : ∏ i ∈ t, f i ≤ C ^ t.card :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfC i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul haC htC ht0 hC0

private lemma multiset_norm_prod_le (s : Multiset ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ x ∈ s, ‖x‖ ≤ C) : ‖s.prod‖ ≤ C ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    have ha : ‖a‖ ≤ C := hs a (Multiset.mem_cons_self a t)
    have ht : ‖t.prod‖ ≤ C ^ t.card := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul ha ht (norm_nonneg _) hC

private lemma sylvester_det_norm_bound (A B : Polynomial ℂ) (d_f m : ℕ)
    {K_A K_B : ℝ} (hKA0 : 0 ≤ K_A) (hKB0 : 0 ≤ K_B)
    (hA : ∀ j, ‖A.coeff j‖ ≤ K_A) (hB : ∀ j, ‖B.coeff j‖ ≤ K_B) :
    ‖A.resultant B d_f m‖ ≤ ((d_f + m).factorial : ℝ) * K_A ^ m * K_B ^ d_f := by
  rw [Polynomial.resultant, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin (d_f + m)),
      ‖(Equiv.Perm.sign σ : ℤ) • ∏ j : Fin (d_f + m), (A.sylvester B d_f m) (σ j) j‖ ≤
        K_A ^ m * K_B ^ d_f := by
    intro σ
    rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, norm_prod, Fin.prod_univ_add]
    have hleft : ∏ j₁ : Fin d_f,
        ‖(A.sylvester B d_f m) (σ (Fin.castAdd m j₁)) (Fin.castAdd m j₁)‖ ≤ K_B ^ d_f := by
      simpa using finset_prod_le_pow Finset.univ
        (fun j₁ : Fin d_f => ‖(A.sylvester B d_f m) (σ (Fin.castAdd m j₁)) (Fin.castAdd m j₁)‖)
        (fun _ _ => norm_nonneg _) (fun j₁ _ => by
          simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact hB _
          · simpa using hKB0)
    have hright : ∏ j₂ : Fin m,
        ‖(A.sylvester B d_f m) (σ (Fin.natAdd d_f j₂)) (Fin.natAdd d_f j₂)‖ ≤ K_A ^ m := by
      simpa using finset_prod_le_pow Finset.univ
        (fun j₂ : Fin m => ‖(A.sylvester B d_f m) (σ (Fin.natAdd d_f j₂)) (Fin.natAdd d_f j₂)‖)
        (fun _ _ => norm_nonneg _) (fun j₂ _ => by
          simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact hA _
          · simpa using hKA0)
    calc (∏ j₁ : Fin d_f, ‖(A.sylvester B d_f m) (σ (Fin.castAdd m j₁)) (Fin.castAdd m j₁)‖) *
          (∏ j₂ : Fin m, ‖(A.sylvester B d_f m) (σ (Fin.natAdd d_f j₂)) (Fin.natAdd d_f j₂)‖)
        ≤ K_B ^ d_f * K_A ^ m :=
          mul_le_mul hleft hright (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hKB0 _)
      _ = K_A ^ m * K_B ^ d_f := mul_comm _ _
  calc ‖∑ σ : Equiv.Perm (Fin (d_f + m)),
          (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin (d_f + m), (A.sylvester B d_f m) (σ j) j‖
      ≤ ∑ σ : Equiv.Perm (Fin (d_f + m)),
          ‖(Equiv.Perm.sign σ : ℤ) • ∏ j : Fin (d_f + m), (A.sylvester B d_f m) (σ j) j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin (d_f + m)), K_A ^ m * K_B ^ d_f :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = ((d_f + m).factorial : ℝ) * (K_A ^ m * K_B ^ d_f) := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ((d_f + m).factorial : ℝ) * K_A ^ m * K_B ^ d_f := by ring

private lemma towerNorm_single_bound (h : Polynomial ℤ) (hh_monic : h.Monic)
    (f φ : Polynomial (Polynomial ℤ)) (d_f m : ℕ) {K_A K_B : ℝ} (hKA0 : 0 ≤ K_A) (hKB0 : 0 ≤ K_B)
    (hf_ev : ∀ α : ℂ, (h.map (Int.castRingHom ℂ)).eval α = 0 →
      ∀ j, ‖((f.coeff j).map (Int.castRingHom ℂ)).eval α‖ ≤ K_A)
    (hφ_ev : ∀ α : ℂ, (h.map (Int.castRingHom ℂ)).eval α = 0 →
      ∀ j, ‖((φ.coeff j).map (Int.castRingHom ℂ)).eval α‖ ≤ K_B) :
    |(towerNorm h f φ d_f m : ℝ)| ≤
      (((d_f + m).factorial : ℝ) * K_A ^ m * K_B ^ d_f) ^ h.natDegree := by
  set η := h.natDegree
  set R : Polynomial ℤ := f.resultant φ d_f m
  have hcast_abs : |(towerNorm h f φ d_f m : ℝ)| = ‖((towerNorm h f φ d_f m : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
  rw [hcast_abs, towerNorm]
  set hc : Polynomial ℂ := h.map (Int.castRingHom ℂ)
  set Rc : Polynomial ℂ := R.map (Int.castRingHom ℂ)
  have hhc_monic : hc.Monic := hh_monic.map _
  have hhc_deg : hc.natDegree = η := hh_monic.natDegree_map _
  have hRc_deg : Rc.natDegree = R.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) R
  have hres_C : ((h.resultant R : ℤ) : ℂ) = hc.resultant Rc hc.natDegree Rc.natDegree := by
    rw [hhc_deg, hRc_deg]
    change (Int.castRingHom ℂ) (h.resultant R h.natDegree R.natDegree) = _
    rw [← resultant_map_map]
  rw [hres_C, resultant_eq_prod_eval hc Rc Rc.natDegree le_rfl (IsAlgClosed.splits hc),
    hhc_monic.leadingCoeff, one_pow, one_mul]
  have hcard : hc.roots.card = η := by
    rw [(IsAlgClosed.splits hc).natDegree_eq_card_roots.symm, hhc_deg]
  have hroot_bound : ∀ x ∈ hc.roots.map Rc.eval,
      ‖x‖ ≤ ((d_f + m).factorial : ℝ) * K_A ^ m * K_B ^ d_f := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨α, hα_mem, rfl⟩
    have hα_root : hc.eval α = 0 := (mem_roots hhc_monic.ne_zero).mp hα_mem
    let evα : Polynomial ℤ →+* ℂ := (evalRingHom α).comp (mapRingHom (Int.castRingHom ℂ))
    have hRc_ev : Rc.eval α = (f.map evα).resultant (φ.map evα) d_f m := by
      have : Rc.eval α = evα R := rfl
      rw [this, resultant_map_map]
    rw [hRc_ev]
    refine sylvester_det_norm_bound (f.map evα) (φ.map evα) d_f m hKA0 hKB0 ?_ ?_
    · intro j; rw [coeff_map]; exact hf_ev α hα_root j
    · intro j; rw [coeff_map]; exact hφ_ev α hα_root j
  have hprod_le : ‖(hc.roots.map Rc.eval).prod‖ ≤
      (((d_f + m).factorial : ℝ) * K_A ^ m * K_B ^ d_f) ^ (hc.roots.map Rc.eval).card :=
    multiset_norm_prod_le _ (by positivity) hroot_bound
  simpa [Multiset.card_map, hcard] using hprod_le

theorem tower_resultant_norm_bound_proof (h : Polynomial ℤ) (hh_monic : h.Monic) (hη : 1 ≤ h.natDegree)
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
  intro η B_h
  have hBh0 : 0 ≤ B_h := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Exact bi-homogeneity
    intro f φ d_f m c₁ c₂
    unfold towerNorm
    have hinner : (C (C c₁) * f).resultant (C (C c₂) * φ) d_f m =
        C (c₁ ^ m * c₂ ^ d_f) * f.resultant φ d_f m := by
      rw [resultant_C_mul_left, resultant_C_mul_right, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul]
    rw [hinner]
    set c : ℤ := c₁ ^ m * c₂ ^ d_f
    set R : Polynomial ℤ := f.resultant φ d_f m
    have hpow_eq : c ^ η = c₁ ^ (m * η) * c₂ ^ (d_f * η) := by
      simp only [c]; rw [mul_pow, ← pow_mul, ← pow_mul]
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, zero_mul, resultant_zero_right, zero_pow (by omega), zero_mul]
      have h0 : c₁ ^ (m * η) * c₂ ^ (d_f * η) = 0 := by
        rw [← hpow_eq, hc0, zero_pow (by omega)]
      rw [h0, zero_mul]
    · have hdeg : (C c * R).natDegree = R.natDegree := natDegree_C_mul hc0
      change h.resultant (C c * R) h.natDegree (C c * R).natDegree = _
      rw [hdeg, resultant_C_mul_right, ← hpow_eq]
  · -- Part 2: Untwisted norm-product bound
    intro f g φ d_f d_g m M_f M_g E hMf0 hMg0 hE0 hf_b hg_b hφ_deg hφ_b
    have hφ_ev : ∀ α : ℂ, (h.map (Int.castRingHom ℂ)).eval α = 0 →
        ∀ j, ‖((φ.coeff j).map (Int.castRingHom ℂ)).eval α‖ ≤ E * B_h := fun α hα j =>
      eval_intPoly_norm_bound hη hH0 hE0 (cauchy_root_bound h hh_monic H hH0 hH hα)
        (φ.coeff j) (hφ_deg j) (hφ_b j)
    have hf_ev : ∀ α : ℂ, (h.map (Int.castRingHom ℂ)).eval α = 0 →
        ∀ j, ‖(((f.map C).coeff j).map (Int.castRingHom ℂ)).eval α‖ ≤ M_f := by
      intro α _ j
      rw [coeff_map, Polynomial.map_C, eval_C, eq_intCast, Complex.norm_intCast]
      exact hf_b j
    have hg_ev : ∀ α : ℂ, (h.map (Int.castRingHom ℂ)).eval α = 0 →
        ∀ j, ‖(((g.map C).coeff j).map (Int.castRingHom ℂ)).eval α‖ ≤ M_g := by
      intro α _ j
      rw [coeff_map, Polynomial.map_C, eval_C, eq_intCast, Complex.norm_intCast]
      exact hg_b j
    have hNf := towerNorm_single_bound h hh_monic (f.map C) φ d_f m hMf0
      (mul_nonneg hE0 hBh0) hf_ev hφ_ev
    have hNg := towerNorm_single_bound h hh_monic (g.map C) φ d_g m hMg0
      (mul_nonneg hE0 hBh0) hg_ev hφ_ev
    rw [abs_mul]
    calc |(towerNorm h (f.map C) φ d_f m : ℝ)| * |(towerNorm h (g.map C) φ d_g m : ℝ)|
        ≤ (((d_f + m).factorial : ℝ) * M_f ^ m * (E * B_h) ^ d_f) ^ η *
          (((d_g + m).factorial : ℝ) * M_g ^ m * (E * B_h) ^ d_g) ^ η :=
          mul_le_mul hNf hNg (abs_nonneg _) (by positivity)
      _ = ((((d_f + m).factorial * (d_g + m).factorial : ℕ) : ℝ) * B_h ^ (d_f + d_g)) ^ η *
            (M_f * M_g) ^ (m * η) * E ^ (η * (d_f + d_g)) := by
          push_cast
          simp only [mul_pow, pow_add, ← pow_mul]
          ring
  · -- Part 3: Twisted norm-product bound
    intro f g φ d_f d_g m M_f M_g E hMf0 hMg0 hE0 hf_deg hf_b hg_deg hg_b hφ_deg hφ_b
    have hφ_ev : ∀ α : ℂ, (h.map (Int.castRingHom ℂ)).eval α = 0 →
        ∀ j, ‖((φ.coeff j).map (Int.castRingHom ℂ)).eval α‖ ≤ E * B_h := fun α hα j =>
      eval_intPoly_norm_bound hη hH0 hE0 (cauchy_root_bound h hh_monic H hH0 hH hα)
        (φ.coeff j) (hφ_deg j) (hφ_b j)
    have hf_ev : ∀ α : ℂ, (h.map (Int.castRingHom ℂ)).eval α = 0 →
        ∀ j, ‖((f.coeff j).map (Int.castRingHom ℂ)).eval α‖ ≤ M_f * B_h := fun α hα j =>
      eval_intPoly_norm_bound hη hH0 hMf0 (cauchy_root_bound h hh_monic H hH0 hH hα)
        (f.coeff j) (hf_deg j) (hf_b j)
    have hg_ev : ∀ α : ℂ, (h.map (Int.castRingHom ℂ)).eval α = 0 →
        ∀ j, ‖((g.coeff j).map (Int.castRingHom ℂ)).eval α‖ ≤ M_g * B_h := fun α hα j =>
      eval_intPoly_norm_bound hη hH0 hMg0 (cauchy_root_bound h hh_monic H hH0 hH hα)
        (g.coeff j) (hg_deg j) (hg_b j)
    have hNf := towerNorm_single_bound h hh_monic f φ d_f m
      (mul_nonneg hMf0 hBh0) (mul_nonneg hE0 hBh0) hf_ev hφ_ev
    have hNg := towerNorm_single_bound h hh_monic g φ d_g m
      (mul_nonneg hMg0 hBh0) (mul_nonneg hE0 hBh0) hg_ev hφ_ev
    rw [abs_mul]
    calc |(towerNorm h f φ d_f m : ℝ)| * |(towerNorm h g φ d_g m : ℝ)|
        ≤ (((d_f + m).factorial : ℝ) * (M_f * B_h) ^ m * (E * B_h) ^ d_f) ^ η *
          (((d_g + m).factorial : ℝ) * (M_g * B_h) ^ m * (E * B_h) ^ d_g) ^ η :=
          mul_le_mul hNf hNg (abs_nonneg _) (by positivity)
      _ = ((((d_f + m).factorial * (d_g + m).factorial : ℕ) : ℝ) * B_h ^ (d_f + d_g + 2 * m)) ^ η *
            (M_f * M_g) ^ (m * η) * E ^ (η * (d_f + d_g)) := by
          push_cast
          simp only [mul_pow, pow_add, two_mul, ← pow_mul]
          ring

/-! ## Theorem 5: Fixed-Subgroup Monotone Separation -/

theorem fixed_subgroup_monotone_separation_proof (η κ : ℕ) (hη : 0 < η) (hκ : 0 < κ)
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
  have hUpos : 0 < U := by linarith
  have hEpos : 0 < E := by linarith
  have hpos : ∀ d, 0 < stnfsNormEnvelope η κ d U E := fun d => by
    unfold stnfsNormEnvelope; positivity
  have hmon : ∀ d₁ d₂ : ℕ, d₁ < d₂ →
      stnfsNormEnvelope η κ d₂ U E / stnfsNormEnvelope η κ d₁ U E = E ^ (η * κ * (d₂ - d₁)) ∧
      stnfsNormEnvelope η κ d₁ U E < stnfsNormEnvelope η κ d₂ U E ∧
      Real.log (stnfsNormEnvelope η κ d₂ U E) - Real.log (stnfsNormEnvelope η κ d₁ U E) =
        ((η * κ * (d₂ - d₁) : ℕ) : ℝ) * Real.log E := by
    intro d₁ d₂ hlt
    have hexp : η * κ * (d₂ + 1) = η * κ * (d₁ + 1) + η * κ * (d₂ - d₁) := by
      have : d₂ + 1 = (d₁ + 1) + (d₂ - d₁) := by omega
      rw [this, mul_add]
    have hratio : stnfsNormEnvelope η κ d₂ U E / stnfsNormEnvelope η κ d₁ U E =
        E ^ (η * κ * (d₂ - d₁)) := by
      unfold stnfsNormEnvelope
      rw [hexp, pow_add]
      have h1 : U ^ η ≠ 0 := pow_ne_zero _ hUpos.ne'
      have h2 : E ^ (η * κ * (d₁ + 1)) ≠ 0 := pow_ne_zero _ hEpos.ne'
      field_simp
    have hpow_gt : 1 < E ^ (η * κ * (d₂ - d₁)) :=
      one_lt_pow₀ hE (Nat.mul_pos (Nat.mul_pos hη hκ) (Nat.sub_pos_of_lt hlt)).ne'
    have hlt_env : stnfsNormEnvelope η κ d₁ U E < stnfsNormEnvelope η κ d₂ U E := by
      have h := (one_lt_div (hpos d₁)).mp (hratio.symm ▸ hpow_gt)
      exact h
    have hlog : Real.log (stnfsNormEnvelope η κ d₂ U E) - Real.log (stnfsNormEnvelope η κ d₁ U E) =
        ((η * κ * (d₂ - d₁) : ℕ) : ℝ) * Real.log E := by
      rw [← Real.log_div (hpos d₂).ne' (hpos d₁).ne', hratio, Real.log_pow]
    exact ⟨hratio, hlt_env, hlog⟩
  refine ⟨hpos, hmon, ?_⟩
  intro hk12
  have h46 := hmon 4 6 (by omega)
  refine ⟨?_, h46.2.1⟩
  rw [h46.1, hk12]

/-! ## Theorem 6: STNFS vs General Conjugation exTNFS Crossover -/

theorem stnfs_vs_extnfs_crossover_proof :
    (∀ (p E : ℝ) (η κ d : ℕ), 1 < p → 0 < E → 1 ≤ η → 1 ≤ κ → 3 ≤ d →
      (p ^ ((η : ℝ) / (d : ℝ)) * E ^ (η * κ * (d + 1)) <
        p ^ ((η : ℝ) / 2) * E ^ (3 * (η * κ)) ↔
      E < p ^ ((1 : ℝ) / (2 * (κ : ℝ) * (d : ℝ))))) ∧
    (2 : ℝ) ^ ((79 : ℝ) / 5) < (bn254_p : ℝ) ^ ((1 : ℝ) / 16) ∧
    (2 : ℝ) ^ ((79 : ℝ) / 5) < (bls12381_p : ℝ) ^ ((1 : ℝ) / 24) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p E η κ d hp hE hη hκ hd
    have hp0 : 0 < p := by linarith
    have hη_pos : (0 : ℝ) < η := Nat.cast_pos.mpr (by omega)
    have hκ_pos : (0 : ℝ) < κ := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hlhs_pos : 0 < p ^ ((η : ℝ) / (d : ℝ)) * E ^ (η * κ * (d + 1)) := by positivity
    have hrhs_pos : 0 < p ^ ((η : ℝ) / 2) * E ^ (3 * (η * κ)) := by positivity
    have hpr_pos : 0 < p ^ ((1 : ℝ) / (2 * (κ : ℝ) * (d : ℝ))) := by positivity
    rw [← Real.log_lt_log_iff hlhs_pos hrhs_pos, ← Real.log_lt_log_iff hE hpr_pos]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hp0, Real.log_rpow hp0, Real.log_rpow hp0,
      Real.log_pow, Real.log_pow]
    push_cast
    have hfactor : (0 : ℝ) < (η : ℝ) * (κ : ℝ) * ((d : ℝ) - 2) := by positivity
    have hdiff :
        ((η : ℝ) / (d : ℝ) * Real.log p + (η : ℝ) * (κ : ℝ) * ((d : ℝ) + 1) * Real.log E) -
        ((η : ℝ) / 2 * Real.log p + 3 * ((η : ℝ) * (κ : ℝ)) * Real.log E) =
        ((η : ℝ) * (κ : ℝ) * ((d : ℝ) - 2)) *
          (Real.log E - 1 / (2 * (κ : ℝ) * (d : ℝ)) * Real.log p) := by
      field_simp
      ring
    constructor <;> intro h
    · have hneg : ((η : ℝ) * (κ : ℝ) * ((d : ℝ) - 2)) *
          (Real.log E - 1 / (2 * (κ : ℝ) * (d : ℝ)) * Real.log p) < 0 := by linarith
      have : Real.log E - 1 / (2 * (κ : ℝ) * (d : ℝ)) * Real.log p < 0 := by nlinarith
      linarith
    · have hneg : ((η : ℝ) * (κ : ℝ) * ((d : ℝ) - 2)) *
          (Real.log E - 1 / (2 * (κ : ℝ) * (d : ℝ)) * Real.log p) < 0 :=
        mul_neg_of_pos_of_neg hfactor (by linarith)
      linarith
  · have hnat : (2 : ℕ) ^ 253 < bn254_p := by norm_num [bn254_p]
    have hreal : (2 : ℝ) ^ (253 : ℝ) < (bn254_p : ℝ) := by
      have h1 : ((2 : ℕ) ^ 253 : ℝ) < (bn254_p : ℝ) := by exact_mod_cast hnat
      rw [show (253 : ℝ) = ((253 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simpa using h1
    calc (2 : ℝ) ^ ((79 : ℝ) / 5)
        < (2 : ℝ) ^ ((253 : ℝ) / 16) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (253 : ℝ)) ^ ((1 : ℝ) / 16) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ < (bn254_p : ℝ) ^ ((1 : ℝ) / 16) :=
          Real.rpow_lt_rpow (by positivity) hreal (by norm_num)
  · have hnat : (2 : ℕ) ^ 380 < bls12381_p := by
      have hpow : (2 : ℕ) ^ 380 = 2 ^ 190 * 2 ^ 190 := by rw [← pow_add]
      rw [hpow]; norm_num [bls12381_p]
    have hreal : (2 : ℝ) ^ (380 : ℝ) < (bls12381_p : ℝ) := by
      have h1 : ((2 : ℕ) ^ 380 : ℝ) < (bls12381_p : ℝ) := by exact_mod_cast hnat
      rw [show (380 : ℝ) = ((380 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simpa using h1
    calc (2 : ℝ) ^ ((79 : ℝ) / 5)
        < (2 : ℝ) ^ ((380 : ℝ) / 24) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (380 : ℝ)) ^ ((1 : ℝ) / 24) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ < (bls12381_p : ℝ) ^ ((1 : ℝ) / 24) :=
          Real.rpow_lt_rpow (by positivity) hreal (by norm_num)

/-! ## Theorem 7: Exact Real-Algebraic AM-GM Asymptotic Constant Law -/

private lemma stnfsAsymptoticConst_cube (d m : ℝ) (hd : 0 < d) (hm : 1 ≤ m) :
    (stnfsAsymptoticConst d m) ^ 3 = (64 / 9 : ℝ) * (m / (m + 1)) * (1 + 1 / d) := by
  unfold stnfsAsymptoticConst
  have hnn : 0 ≤ (64 / 9 : ℝ) * (m / (m + 1)) * (1 + 1 / d) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

theorem amgm_asymptotic_constant_law_proof :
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d m hd hm
    set A : ℝ := (2 * m / (m + 1)) * (1 + 1 / d)
    have hA_pos : 0 < A := by positivity
    have hcube := stnfsAsymptoticConst_cube d m hd hm
    have hcubeA : (stnfsAsymptoticConst d m) ^ 3 = (32 / 9 : ℝ) * A := by
      rw [hcube]; simp only [A]; ring
    have hc_pos : 0 < stnfsAsymptoticConst d m := by
      unfold stnfsAsymptoticConst; positivity
    refine ⟨?_, ?_⟩
    · intro γ c_B hγ hcB heq
      have hquad : 4 * A * c_B * γ * (A * c_B * γ ^ 2 - 3 * c_B ^ 2 * γ + 1) = 0 := by
        have h1 : A * c_B * γ ^ 2 - 3 * c_B ^ 2 * γ + 1 = 0 := by
          have := congrArg (fun x => x * γ) heq
          field_simp at this ⊢
          linarith
        rw [h1, mul_zero]
      have hsq : (2 * A * c_B * γ - 3 * c_B ^ 2) ^ 2 = c_B * (9 * c_B ^ 3 - 4 * A) := by
        have h1 : A * c_B * γ ^ 2 - 3 * c_B ^ 2 * γ + 1 = 0 := by
          have := congrArg (fun x => x * γ) heq
          field_simp at this ⊢
          linarith
        linear_combination 4 * A * c_B * h1
      have hge0 : 0 ≤ c_B * (9 * c_B ^ 3 - 4 * A) := by
        rw [← hsq]; exact sq_nonneg _
      have h9 : 4 * A ≤ 9 * c_B ^ 3 := by nlinarith
      have hle_cube : (stnfsAsymptoticConst d m) ^ 3 ≤ (2 * c_B) ^ 3 := by
        rw [hcubeA]; linarith
      by_contra hlt
      push Not at hlt
      have : (2 * c_B) ^ 3 < (stnfsAsymptoticConst d m) ^ 3 :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      linarith
    · set cB0 : ℝ := stnfsAsymptoticConst d m / 2
      have hcB0_pos : 0 < cB0 := by positivity
      have hcB0_cube : 9 * cB0 ^ 3 = 4 * A := by
        have h2 : 2 * cB0 = stnfsAsymptoticConst d m := by simp only [cB0]; ring
        have : (2 * cB0) ^ 3 = (32 / 9 : ℝ) * A := by rw [h2, hcubeA]
        linarith
      refine ⟨3 * cB0 / (2 * A), ⟨by positivity, ?_⟩, ?_⟩
      · have hgoal : 3 * cB0 ^ 2 = 1 / (3 * cB0 / (2 * A)) + A * (3 * cB0 / (2 * A)) * cB0 := by
          field_simp
          linarith [hcB0_cube]
        exact hgoal
      · intro γ ⟨hγ, heq⟩
        have h1 : A * cB0 * γ ^ 2 - 3 * cB0 ^ 2 * γ + 1 = 0 := by
          have := congrArg (fun x => x * γ) heq
          field_simp at this ⊢
          linarith
        have hsq : (2 * A * cB0 * γ - 3 * cB0 ^ 2) ^ 2 = 0 := by
          calc (2 * A * cB0 * γ - 3 * cB0 ^ 2) ^ 2
              = 4 * A * cB0 * (A * cB0 * γ ^ 2 - 3 * cB0 ^ 2 * γ + 1) +
                cB0 * (9 * cB0 ^ 3 - 4 * A) := by ring
            _ = 0 := by rw [h1, hcB0_cube]; ring
        have hlin : 2 * A * cB0 * γ = 3 * cB0 ^ 2 := by
          have := sq_eq_zero_iff.mp hsq
          linarith
        have h2Ac_ne : 2 * A * cB0 ≠ 0 := by positivity
        field_simp
        nlinarith
  · unfold stnfsAsymptoticConst
    refine ⟨by congr 1; norm_num, by congr 1; norm_num, by congr 1; norm_num, by congr 1; norm_num⟩
  · intro d₁ d₂ hd₁ hlt
    unfold stnfsAsymptoticConst
    have hd₂ : 0 < d₂ := hd₁.trans hlt
    refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
    have hinv : 1 / d₂ < 1 / d₁ := one_div_lt_one_div_of_lt hd₁ hlt
    nlinarith
  · intro d hd
    unfold stnfsAsymptoticConst
    refine Real.rpow_lt_rpow (by norm_num) ?_ (by norm_num)
    have hinv : 0 < 1 / d := one_div_pos.mpr hd
    nlinarith
  · have h_inner : Filter.Tendsto (fun d : ℝ => (64 / 9 : ℝ) * (1 / (1 + 1)) * (1 + 1 / d))
        Filter.atTop (nhds (32 / 9 : ℝ)) := by
      have hinv : Filter.Tendsto (fun d : ℝ => (1 : ℝ) / d) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have h1 : Filter.Tendsto (fun d : ℝ => (1 : ℝ) + 1 / d) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add hinv
      have h2 := h1.const_mul ((64 / 9 : ℝ) * (1 / (1 + 1)))
      have hval : (64 / 9 : ℝ) * (1 / (1 + 1)) * (1 + 0) = 32 / 9 := by norm_num
      rwa [hval] at h2
    have hcont : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.tendsto (32 / 9 : ℝ)).comp h_inner

end StnfsTowerSeparation
