import OMAReductions.R_mo_507347_R1_H2_R1_H2_R1
import Mathlib

-- Step mo-507347.R1.H2.R1.H2.R1.H1: asymptotic growth and eventual slope positivity
-- Credit: @chenyangsu

namespace OMA.P_mo_507347_R1_H2_R1_H2_R1_H1

open Real Filter Topology MeasureTheory ProbabilityTheory Polynomial Set Complex
open scoped BigOperators NNReal

/-! ### Section 1: Real Hermite polynomials, roots, factorization, and Sonin-Polya energy -/

noncomputable def He (m : ℕ) : ℝ[X] :=
  (Polynomial.hermite m).map (Int.castRingHom ℝ)

noncomputable def he (m : ℕ) (x : ℝ) : ℝ :=
  (He m).eval x

lemma He_zero : He 0 = 1 := by
  simp [He, Polynomial.hermite_zero]

lemma He_one : He 1 = X := by
  simp [He]

lemma He_succ (m : ℕ) : He (m + 1) = X * He m - derivative (He m) := by
  simp [He, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, derivative_map]

lemma He_monic (m : ℕ) : (He m).Monic :=
  (Polynomial.hermite_monic m).map (Int.castRingHom ℝ)

lemma He_natDegree (m : ℕ) : (He m).natDegree = m := by
  rw [He, (Polynomial.hermite_monic m).natDegree_map (Int.castRingHom ℝ),
    Polynomial.natDegree_hermite]

lemma He_degree (m : ℕ) : (He m).degree = m := by
  rw [Polynomial.degree_eq_natDegree (He_monic m).ne_zero, He_natDegree]

lemma derivative_He_succ (m : ℕ) :
    derivative (He (m + 1)) = ((m + 1 : ℕ) : ℝ[X]) * He m := by
  rw [He, derivative_map, OMA.R_mo_507347_R1_H2_R1.derivative_hermite_succ,
    Polynomial.map_mul, Polynomial.map_natCast]
  rfl

lemma he_ode (m : ℕ) (x : ℝ) :
    (derivative (derivative (He m))).eval x - x * (derivative (He m)).eval x +
      (m : ℝ) * he m x = 0 := by
  rcases m with _ | m
  · simp [he, He_zero]
  · have hpoly : derivative (derivative (He (m + 1))) - X * derivative (He (m + 1)) +
        ((m + 1 : ℕ) : ℝ[X]) * He (m + 1) = 0 := by
      rw [derivative_He_succ m, derivative_mul, derivative_natCast, zero_mul, zero_add]
      have hsub : derivative (He m) = X * He m - He (m + 1) := by
        rw [He_succ m]; ring
      rw [hsub]
      ring
    have hev := congrArg (Polynomial.eval x) hpoly
    simp only [eval_zero, eval_add, eval_sub, eval_mul, eval_X, eval_natCast] at hev
    simpa [he] using hev

lemma he_even_neg (k : ℕ) (x : ℝ) : he (2 * k) (-x) = he (2 * k) x := by
  simp only [he, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with hi | hi
  · rw [hi.neg_pow]
  · have hodd : Odd (2 * k + i) := (even_two_mul k).add_odd hi
    have hcoeff : (He (2 * k)).coeff i = 0 := by
      simp [He, Polynomial.coeff_hermite_of_odd_add hodd]
    simp [hcoeff]

lemma H_eq_he_div (m : ℕ) (x : ℝ) :
    OMA.S_mo_507347.H m x = he m x / Real.sqrt (m.factorial : ℝ) := by
  simp [OMA.S_mo_507347.H, he, He, Polynomial.aeval_def, Polynomial.eval_map, algebraMap_int_eq]

lemma H_even_neg (k : ℕ) (x : ℝ) :
    OMA.S_mo_507347.H (2 * k) (-x) = OMA.S_mo_507347.H (2 * k) x := by
  rw [H_eq_he_div, H_eq_he_div, he_even_neg]

lemma isCoprime_X_sub_C_of_ne {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (X - C a : ℝ[X]) (X - C b) := by
  refine ⟨C ((b - a)⁻¹), C ((a - b)⁻¹), ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 : C ((b - a)⁻¹) * (X - C a) + C ((a - b)⁻¹) * (X - C b) =
      C ((b - a)⁻¹ + (a - b)⁻¹) * X - C ((b - a)⁻¹ * a + (a - b)⁻¹ * b) := by
    simp only [map_add, map_mul]
    ring
  rw [h1]
  have hc1 : (b - a)⁻¹ + (a - b)⁻¹ = 0 := by
    field_simp [hba, hab']; ring
  have hc2 : (b - a)⁻¹ * a + (a - b)⁻¹ * b = -1 := by
    field_simp [hba, hab']; ring
  rw [hc1, hc2, map_zero, zero_mul, zero_sub, map_neg, map_one, neg_neg]

lemma eq_prod_X_sub_C_of_monic_roots {m : ℕ} {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = m) {r : Fin m → ℝ} (hr : StrictMono r)
    (hroot : ∀ i, P.eval (r i) = 0) :
    P = ∏ i : Fin m, (X - C (r i)) := by
  set Q : ℝ[X] := ∏ i : Fin m, (X - C (r i))
  have hQmon : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
  have hQdeg : Q.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)]
    simp
  have hcop : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      (fun i j => IsCoprime (X - C (r i)) (X - C (r j))) := fun i _ j _ hij =>
    isCoprime_X_sub_C_of_ne (hr.injective.ne hij)
  have hdvd : Q ∣ P :=
    Finset.prod_dvd_of_coprime hcop fun i _ => Polynomial.dvd_iff_isRoot.mpr (hroot i)
  rcases hdvd with ⟨R, hPR⟩
  have hRne : R ≠ 0 := by
    intro hR0; rw [hR0, mul_zero] at hPR; exact hmon.ne_zero hPR
  have hRdeg : R.natDegree = 0 := by
    have hnd := congrArg Polynomial.natDegree hPR
    rw [hdeg, Polynomial.natDegree_mul hQmon.ne_zero hRne, hQdeg] at hnd
    omega
  have hRC : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
  have hlc := congrArg Polynomial.leadingCoeff hPR
  rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hQmon.leadingCoeff, one_mul,
    hRC, Polynomial.leadingCoeff_C] at hlc
  rw [hPR, hRC, ← hlc, map_one, mul_one]

lemma card_fin_gt {m : ℕ} (j : Fin m) :
    (Finset.univ.filter fun i : Fin m => j < i).card = m - 1 - j.val := by
  have hbij : (Finset.univ.filter fun i : Fin m => j < i).card =
      (Finset.range (m - 1 - j.val)).card := by
    refine Finset.card_bij (fun i _ => i.val - (j.val + 1)) ?_ ?_ ?_
    · intro i hi
      have hlt : j.val < i.val := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_range]; omega
    · intro i1 hi1 i2 hi2 h
      have h1 : j.val < i1.val := (Finset.mem_filter.mp hi1).2
      have h2 : j.val < i2.val := (Finset.mem_filter.mp hi2).2
      ext; omega
    · intro t ht
      rw [Finset.mem_range] at ht
      refine ⟨⟨j.val + 1 + t, by omega⟩, ?_, by dsimp; omega⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, show j.val < j.val + 1 + t by omega⟩
  simpa using hbij

lemma deriv_prod_X_sub_C_eval_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → ℝ) (y : ℝ) :
    (derivative (∏ i ∈ s, (X - C (r i)))).eval y =
      ∑ i ∈ s, ∏ k ∈ s.erase i, (y - r k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, eval_add, eval_mul, eval_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, one_mul,
      ih, eval_prod, Finset.sum_insert ha, Finset.erase_insert ha]
    simp only [eval_sub, eval_X, eval_C]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]

lemma deriv_prod_X_sub_C_eval {m : ℕ} (r : Fin m → ℝ) (j : Fin m) :
    (derivative (∏ i : Fin m, (X - C (r i)))).eval (r j) =
      ∏ i ∈ Finset.univ.erase j, (r j - r i) := by
  rw [deriv_prod_X_sub_C_eval_finset]
  rw [Finset.sum_eq_single j]
  · intro i _ hij
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) ?_
    ring
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma deriv_prod_sign {m : ℕ} {r : Fin m → ℝ} (hr : StrictMono r) (j : Fin m) :
    0 < (-1 : ℝ) ^ (m - 1 - j.val) *
      (derivative (∏ i : Fin m, (X - C (r i)))).eval (r j) := by
  rw [deriv_prod_X_sub_C_eval]
  set E : Finset (Fin m) := Finset.univ.erase j
  set S : Finset (Fin m) := E.filter (fun i => j < i)
  set T : Finset (Fin m) := E.filter (fun i => ¬ j < i)
  have hS_eq : S = Finset.univ.filter (fun i : Fin m => j < i) := by
    ext i
    simp only [S, E, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
  have hScard : S.card = m - 1 - j.val := by rw [hS_eq, card_fin_gt]
  have hsplit : (∏ i ∈ E, (r j - r i)) = (∏ i ∈ S, (r j - r i)) * (∏ i ∈ T, (r j - r i)) := by
    symm; exact Finset.prod_filter_mul_prod_filter_not E (fun i => j < i) (fun i => r j - r i)
  have hS : (∏ i ∈ S, (r j - r i)) = (-1 : ℝ) ^ S.card * ∏ i ∈ S, (r i - r j) := by
    have hneg : ∀ i ∈ S, r j - r i = -(r i - r j) := fun i _ => by ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_neg]
  have hSpos : 0 < ∏ i ∈ S, (r i - r j) :=
    Finset.prod_pos fun i hi => sub_pos.mpr (hr (Finset.mem_filter.mp hi).2)
  have hTpos : 0 < ∏ i ∈ T, (r j - r i) := by
    refine Finset.prod_pos fun i hi => ?_
    have hiE : i ∈ E := (Finset.mem_filter.mp hi).1
    have hne : i ≠ j := (Finset.mem_erase.mp hiE).1
    have hnot : ¬ j < i := (Finset.mem_filter.mp hi).2
    exact sub_pos.mpr (hr (lt_of_le_of_ne (le_of_not_gt hnot) hne))
  rw [hsplit, hS, hScard]
  have hsq : (-1 : ℝ) ^ (m - 1 - j.val) * (-1 : ℝ) ^ (m - 1 - j.val) = 1 := by
    rw [← mul_pow]; norm_num
  calc 0 < (∏ i ∈ S, (r i - r j)) * (∏ i ∈ T, (r j - r i)) := mul_pos hSpos hTpos
    _ = ((-1 : ℝ) ^ (m - 1 - j.val) * (-1 : ℝ) ^ (m - 1 - j.val)) *
        ((∏ i ∈ S, (r i - r j)) * (∏ i ∈ T, (r j - r i))) := by rw [hsq, one_mul]
    _ = (-1 : ℝ) ^ (m - 1 - j.val) * ((-1 : ℝ) ^ (m - 1 - j.val) * (∏ i ∈ S, (r i - r j)) *
        (∏ i ∈ T, (r j - r i))) := by ring

lemma he_tendsto_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (he m) atTop atTop := by
  have hdeg : 0 < (He m).degree := by rw [He_degree]; exact_mod_cast hm
  have hlc : 0 ≤ (He m).leadingCoeff := by rw [(He_monic m).leadingCoeff]; norm_num
  exact (He m).tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc

lemma he_neg_tendsto_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun y => (-1 : ℝ) ^ m * he m (-y)) atTop atTop := by
  set Q : ℝ[X] := C ((-1 : ℝ) ^ m) * (He m).comp (-X)
  have hQeq : ∀ y : ℝ, Q.eval y = (-1 : ℝ) ^ m * he m (-y) := fun y => by
    simp [Q, he, Polynomial.eval_comp]
  have hcomp_deg : ((He m).comp (-X)).natDegree = m := by
    rw [Polynomial.natDegree_comp, He_natDegree, Polynomial.natDegree_neg,
      Polynomial.natDegree_X, mul_one]
  have hcomp_lc : ((He m).comp (-X)).leadingCoeff = (-1 : ℝ) ^ m := by
    rw [Polynomial.comp_neg_X_leadingCoeff_eq, (He_monic m).leadingCoeff, He_natDegree, mul_one]
  have hCne : C ((-1 : ℝ) ^ m) ≠ 0 := by simp
  have hcomp_ne : (He m).comp (-X) ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hcomp_lc
    exact (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) hcomp_lc.symm
  have hQlc : Q.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, ← mul_pow]; norm_num
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hQlc; norm_num at hQlc
  have hQdeg : Q.natDegree = m := by
    rw [Polynomial.natDegree_mul hCne hcomp_ne, Polynomial.natDegree_C, zero_add, hcomp_deg]
  have hQdegpos : 0 < Q.degree := by
    rw [Polynomial.degree_eq_natDegree hQne, hQdeg]; exact_mod_cast hm
  exact (Q.tendsto_atTop_of_leadingCoeff_nonneg hQdegpos (by rw [hQlc]; norm_num)).congr hQeq

lemma exists_roots_He : ∀ m : ℕ, ∃ r : Fin m → ℝ, StrictMono r ∧ ∀ i, he m (r i) = 0
  | 0 => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | 1 => ⟨fun _ => 0, fun i j hij => by omega, fun _ => by simp [he, He_one]⟩
  | m + 2 => by
    set n := m + 1
    obtain ⟨r, hr, hroot⟩ := exists_roots_He n
    have hHe_prod : He n = ∏ i : Fin n, (X - C (r i)) :=
      eq_prod_X_sub_C_of_monic_roots (He_monic n) (He_natDegree n) hr hroot
    have hsign : ∀ j : Fin n, 0 < (-1 : ℝ) ^ (n - j.val) * he (n + 1) (r j) := by
      intro j
      have hrec : he (n + 1) (r j) = -(derivative (He n)).eval (r j) := by
        have hv := congrArg (Polynomial.eval (r j)) (He_succ n)
        simp only [eval_sub, eval_mul, eval_X] at hv
        change he (n + 1) (r j) = r j * he n (r j) - (derivative (He n)).eval (r j) at hv
        rw [hroot j, mul_zero, zero_sub] at hv
        exact hv
      have hd := deriv_prod_sign hr j
      rw [← hHe_prod] at hd
      have hexp : n - j.val = (n - 1 - j.val) + 1 := by omega
      rw [hrec, hexp, pow_succ]; linarith
    have hlast_neg : he (n + 1) (r ⟨n - 1, by omega⟩) < 0 := by
      have hs := hsign ⟨n - 1, by omega⟩
      have heq : n - (n - 1) = 1 := by omega
      rw [heq, pow_one] at hs; linarith
    have hex_last : ∃ s : ℝ, r ⟨n - 1, by omega⟩ < s ∧ he (n + 1) s = 0 := by
      obtain ⟨B0, hB0⟩ := Filter.eventually_atTop.mp
        ((he_tendsto_atTop (by omega : 0 < n + 1)).eventually_gt_atTop 0)
      set B := max B0 (r ⟨n - 1, by omega⟩ + 1)
      have hlt : r ⟨n - 1, by omega⟩ < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hBpos : 0 < he (n + 1) B := hB0 B (le_max_left _ _)
      obtain ⟨s, hsIoo, hs0⟩ := intermediate_value_Ioo hlt.le
        (He (n + 1)).continuous.continuousOn ⟨hlast_neg, hBpos⟩
      exact ⟨s, hsIoo.1, hs0⟩
    have hex_first : ∃ s : ℝ, s < r ⟨0, by omega⟩ ∧ he (n + 1) s = 0 := by
      have h0pos : 0 < (-1 : ℝ) ^ n * he (n + 1) (r ⟨0, by omega⟩) := by
        simpa using hsign ⟨0, by omega⟩
      obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp
        ((he_neg_tendsto_atTop (by omega : 0 < n + 1)).eventually_gt_atTop 0)
      set Y := max Y0 (-r ⟨0, by omega⟩ + 1)
      set A := -Y
      have hlt : A < r ⟨0, by omega⟩ := by
        have : -r ⟨0, by omega⟩ + 1 ≤ Y := le_max_right _ _; linarith
      have hAneg : (-1 : ℝ) ^ n * he (n + 1) A < 0 := by
        have hpos : 0 < (-1 : ℝ) ^ (n + 1) * he (n + 1) (-Y) := hY0 Y (le_max_left _ _)
        rw [pow_succ] at hpos
        change 0 < (-1 : ℝ) ^ n * (-1 : ℝ) * he (n + 1) A at hpos
        linarith
      obtain ⟨s, hsIoo, hs0⟩ := intermediate_value_Ioo hlt.le
        (continuous_const.mul (He (n + 1)).continuous).continuousOn ⟨hAneg, h0pos⟩
      exact ⟨s, hsIoo.2, (mul_eq_zero.mp hs0).resolve_left (pow_ne_zero n (by norm_num))⟩
    have hex_mid : ∀ (j : ℕ) (hj : j + 1 < n),
        ∃ s : ℝ, r ⟨j, by omega⟩ < s ∧ s < r ⟨j + 1, hj⟩ ∧ he (n + 1) s = 0 := by
      intro j hj
      set c : ℝ := (-1 : ℝ) ^ (n - (j + 1))
      have hpos2 : 0 < c * he (n + 1) (r ⟨j + 1, hj⟩) := hsign ⟨j + 1, hj⟩
      have hneg1 : c * he (n + 1) (r ⟨j, by omega⟩) < 0 := by
        have hs1 := hsign ⟨j, by omega⟩
        have hexp : n - j = (n - (j + 1)) + 1 := by omega
        rw [hexp, pow_succ] at hs1; linarith
      have hlt : r ⟨j, by omega⟩ < r ⟨j + 1, hj⟩ := hr (Fin.mk_lt_mk.mpr (by omega))
      obtain ⟨s, hsIoo, hs0⟩ := intermediate_value_Ioo hlt.le
        (continuous_const.mul (He (n + 1)).continuous).continuousOn ⟨hneg1, hpos2⟩
      exact ⟨s, hsIoo.1, hsIoo.2, (mul_eq_zero.mp hs0).resolve_left (pow_ne_zero _ (by norm_num))⟩
    let s : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then Classical.choose hex_first
      else if hn : i.val = n then Classical.choose hex_last
      else Classical.choose (hex_mid (i.val - 1) (by omega))
    have hs_root : ∀ i : Fin (n + 1), he (n + 1) (s i) = 0 := by
      intro i; dsimp only [s]; split_ifs with h0 hn
      · exact (Classical.choose_spec hex_first).2
      · exact (Classical.choose_spec hex_last).2
      · exact (Classical.choose_spec (hex_mid (i.val - 1) (by omega))).2.2
    have hs_lt_r : ∀ i : Fin n, s i.castSucc < r i := by
      intro i
      by_cases h0 : i.val = 0
      · have hs_eq : s i.castSucc = Classical.choose hex_first := by
          dsimp only [s]; rw [dif_pos (by rw [Fin.val_castSucc]; exact h0)]
        rw [hs_eq, show r i = r ⟨0, by omega⟩ from congrArg r (Fin.ext h0)]
        exact (Classical.choose_spec hex_first).1
      · have hne0 : (i.castSucc : Fin (n + 1)).val ≠ 0 := by rw [Fin.val_castSucc]; exact h0
        have hnen : (i.castSucc : Fin (n + 1)).val ≠ n := by rw [Fin.val_castSucc]; omega
        have hs_eq : s i.castSucc =
            Classical.choose (hex_mid ((i.castSucc : Fin (n + 1)).val - 1)
              (by rw [Fin.val_castSucc]; omega)) := by
          dsimp only [s]; rw [dif_neg hne0, dif_neg hnen]
        rw [hs_eq]
        have hspec := (Classical.choose_spec (hex_mid ((i.castSucc : Fin (n + 1)).val - 1)
          (by rw [Fin.val_castSucc]; omega))).2.1
        have hr_eq : r ⟨(i.castSucc : Fin (n + 1)).val - 1 + 1, by rw [Fin.val_castSucc]; omega⟩ =
            r i := congrArg r (Fin.ext (by dsimp; omega))
        exact lt_of_lt_of_eq hspec hr_eq
    have hr_lt_s : ∀ i : Fin n, r i < s i.succ := by
      intro i
      have hne0 : (i.succ : Fin (n + 1)).val ≠ 0 := by rw [Fin.val_succ]; omega
      by_cases hn : i.val + 1 = n
      · have hsn : (i.succ : Fin (n + 1)).val = n := by rw [Fin.val_succ]; exact hn
        have hs_eq : s i.succ = Classical.choose hex_last := by
          dsimp only [s]; rw [dif_neg hne0, dif_pos hsn]
        rw [hs_eq, show r i = r ⟨n - 1, by omega⟩ from congrArg r (Fin.ext (by dsimp; omega))]
        exact (Classical.choose_spec hex_last).1
      · have hnen : (i.succ : Fin (n + 1)).val ≠ n := by rw [Fin.val_succ]; exact hn
        have hs_eq : s i.succ =
            Classical.choose (hex_mid ((i.succ : Fin (n + 1)).val - 1)
              (by rw [Fin.val_succ]; omega)) := by
          dsimp only [s]; rw [dif_neg hne0, dif_neg hnen]
        rw [hs_eq]
        have hspec := (Classical.choose_spec (hex_mid ((i.succ : Fin (n + 1)).val - 1)
          (by rw [Fin.val_succ]; omega))).1
        have hr_eq : r ⟨(i.succ : Fin (n + 1)).val - 1, by rw [Fin.val_succ]; omega⟩ = r i :=
          congrArg r (Fin.ext (by simp))
        exact lt_of_eq_of_lt hr_eq.symm hspec
    exact ⟨s, Fin.strictMono_iff_lt_succ.mpr fun i => lt_trans (hs_lt_r i) (hr_lt_s i), hs_root⟩

lemma strictMono_eq_of_range_subset {N : ℕ} {f g : Fin N → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (hsub : ∀ i, ∃ j, f i = g j) :
    f = g := by
  have himg : Finset.univ.image f = Finset.univ.image g := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj⟩ := hsub i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
    · rw [Finset.card_image_of_injective _ hf.injective,
        Finset.card_image_of_injective _ hg.injective]
  have hsub' : ∀ i, ∃ j, g i = f j := by
    intro i
    have hmem : g i ∈ Finset.univ.image f := by
      rw [himg]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, hj.symm⟩
  have hrec : ∀ n : ℕ, ∀ (hn : n < N), f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases lt_trichotomy (f ⟨n, hn⟩) (g ⟨n, hn⟩) with hlt | heq | hgt
      · obtain ⟨j, hj⟩ := hsub ⟨n, hn⟩
        have hjlt : j < ⟨n, hn⟩ := by
          by_contra hge
          have hle : (⟨n, hn⟩ : Fin N) ≤ j := le_of_not_gt hge
          linarith [hg.monotone hle]
        have heqj : f j = g j := ih j.val hjlt j.isLt
        exact absurd (hf.injective (by linarith : f j = f ⟨n, hn⟩)) (ne_of_lt hjlt)
      · exact heq
      · obtain ⟨j, hj⟩ := hsub' ⟨n, hn⟩
        have hjlt : j < ⟨n, hn⟩ := by
          by_contra hge
          have hle : (⟨n, hn⟩ : Fin N) ≤ j := le_of_not_gt hge
          linarith [hf.monotone hle]
        have heqj : f j = g j := ih j.val hjlt j.isLt
        exact absurd (hg.injective (by linarith : g j = g ⟨n, hn⟩)) (ne_of_lt hjlt)
  funext i; exact hrec i.val i.isLt

lemma roots_He_even_symm {k : ℕ} {r : Fin (2 * k) → ℝ}
    (hr : StrictMono r) (hroot : ∀ i, he (2 * k) (r i) = 0) :
    ∀ i : Fin (2 * k), r (Fin.rev i) = - r i := by
  have hprod : He (2 * k) = ∏ i : Fin (2 * k), (X - C (r i)) :=
    eq_prod_X_sub_C_of_monic_roots (He_monic (2 * k)) (He_natDegree (2 * k)) hr hroot
  have hiff : ∀ x : ℝ, he (2 * k) x = 0 ↔ ∃ i : Fin (2 * k), x = r i := by
    intro x
    simp only [he, hprod, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  let r' : Fin (2 * k) → ℝ := fun i => - r (Fin.rev i)
  have hr' : StrictMono r' := fun i j hij => by
    dsimp only [r']; linarith [hr (Fin.rev_lt_rev.mpr hij)]
  have hsub : ∀ i : Fin (2 * k), ∃ j : Fin (2 * k), r' i = r j := by
    intro i; rw [← hiff]; dsimp only [r']; rw [he_even_neg, hroot]
  have heq : r' = r := strictMono_eq_of_range_subset hr' hr hsub
  intro i
  have h1 := congrFun heq (Fin.rev i)
  dsimp only [r'] at h1; rw [Fin.rev_rev] at h1; exact h1.symm

noncomputable def allRoots (k : ℕ) : Fin (2 * k) → ℝ :=
  (exists_roots_He (2 * k)).choose

lemma allRoots_strictMono (k : ℕ) : StrictMono (allRoots k) :=
  (exists_roots_He (2 * k)).choose_spec.1

lemma allRoots_isRoot (k : ℕ) (i : Fin (2 * k)) : he (2 * k) (allRoots k i) = 0 :=
  (exists_roots_He (2 * k)).choose_spec.2 i

lemma allRoots_symm (k : ℕ) (i : Fin (2 * k)) : allRoots k (Fin.rev i) = -allRoots k i :=
  roots_He_even_symm (allRoots_strictMono k) (allRoots_isRoot k) i

noncomputable def posRoot (k : ℕ) (m : Fin k) : ℝ :=
  allRoots k ⟨k + m.val, by omega⟩

lemma posRoot_strictMono (k : ℕ) : StrictMono (posRoot k) := by
  intro i j hij
  exact allRoots_strictMono k (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij k))

lemma posRoot_pos (k : ℕ) (m : Fin k) : 0 < posRoot k m := by
  have hkpos : 0 < k := Fin.pos m
  have hlt : allRoots k ⟨k - 1, by omega⟩ < allRoots k ⟨k, by omega⟩ :=
    allRoots_strictMono k (Fin.mk_lt_mk.mpr (by omega))
  have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * k)) = ⟨k - 1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have hsym := allRoots_symm k ⟨k, by omega⟩
  rw [hrev] at hsym
  have h0pos : 0 < posRoot k ⟨0, hkpos⟩ := by
    dsimp [posRoot]; linarith
  have hle : posRoot k ⟨0, hkpos⟩ ≤ posRoot k m :=
    (posRoot_strictMono k).monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.val))
  linarith

lemma posRoot_isRoot (k : ℕ) (m : Fin k) : he (2 * k) (posRoot k m) = 0 :=
  allRoots_isRoot k ⟨k + m.val, by omega⟩

lemma He_eq_prod_sq (k : ℕ) :
    He (2 * k) = ∏ m : Fin k, (X ^ 2 - C (posRoot k m ^ 2)) := by
  have hprod := eq_prod_X_sub_C_of_monic_roots (He_monic (2 * k)) (He_natDegree (2 * k))
    (allRoots_strictMono k) (allRoots_isRoot k)
  rw [hprod]
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    { toFun := fun s => match s with
        | Sum.inl m => Fin.rev ⟨k + m.val, by omega⟩
        | Sum.inr m => ⟨k + m.val, by omega⟩
      invFun := fun i =>
        if h : i.val < k then Sum.inl ⟨k - 1 - i.val, by omega⟩
        else Sum.inr ⟨i.val - k, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl m =>
          dsimp only
          have hlt : (Fin.rev (⟨k + m.val, by omega⟩ : Fin (2 * k))).val < k := by
            rw [Fin.val_rev]; dsimp; omega
          rw [dif_pos hlt]
          congr 1; ext; dsimp; omega
        | inr m =>
          dsimp only
          have hnlt : ¬ (k + m.val < k) := by omega
          rw [dif_neg hnlt]
          congr 1; ext; dsimp; omega
      right_inv := fun i => by
        dsimp only
        by_cases h : i.val < k
        · rw [dif_pos h]; ext; simp [Fin.val_rev]; omega
        · rw [dif_neg h]; ext; dsimp; omega }
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [allRoots_symm k ⟨k + m.val, by omega⟩]
  change (X - C (-posRoot k m)) * (X - C (posRoot k m)) = X ^ 2 - C (posRoot k m ^ 2)
  rw [map_neg, map_pow]
  ring

noncomputable def rk (k : ℕ) (hk : 3 ≤ k) : ℝ := posRoot k ⟨k - 1, by omega⟩
noncomputable def rk1 (k : ℕ) (hk : 3 ≤ k) : ℝ := posRoot k ⟨k - 2, by omega⟩

lemma rk1_pos {k : ℕ} (hk : 3 ≤ k) : 0 < rk1 k hk := posRoot_pos k _

lemma rk1_lt_rk {k : ℕ} (hk : 3 ≤ k) : rk1 k hk < rk k hk :=
  posRoot_strictMono k (Fin.mk_lt_mk.mpr (by omega))

lemma rk_pos {k : ℕ} (hk : 3 ≤ k) : 0 < rk k hk :=
  lt_trans (rk1_pos hk) (rk1_lt_rk hk)

lemma posRoot_le_rk {k : ℕ} (hk : 3 ≤ k) (m : Fin k) : posRoot k m ≤ rk k hk :=
  (posRoot_strictMono k).monotone (Fin.mk_le_mk.mpr (by omega))

lemma posRoot_le_rk1 {k : ℕ} (hk : 3 ≤ k) {m : Fin k} (hm : m.val < k - 1) :
    posRoot k m ≤ rk1 k hk :=
  (posRoot_strictMono k).monotone (Fin.mk_le_mk.mpr (by omega))

lemma he_eval_eq_prod_sq (k : ℕ) (x : ℝ) :
    he (2 * k) x = ∏ m : Fin k, (x ^ 2 - posRoot k m ^ 2) := by
  simp only [he, He_eq_prod_sq, eval_prod, eval_sub, eval_pow, eval_X, eval_C]

lemma he_nonneg_of_ge_rk {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : rk k hk ≤ x) :
    0 ≤ he (2 * k) x := by
  rw [he_eval_eq_prod_sq]
  refine Finset.prod_nonneg fun m _ => ?_
  have h1 : posRoot k m ≤ x := (posRoot_le_rk hk m).trans hx
  have h2 : 0 ≤ posRoot k m := (posRoot_pos k m).le
  nlinarith

lemma he_neg_on_lobe {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (h1 : rk1 k hk < x) (h2 : x < rk k hk) :
    he (2 * k) x < 0 := by
  rw [he_eval_eq_prod_sq]
  set last : Fin k := ⟨k - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast_neg : x ^ 2 - posRoot k last ^ 2 < 0 := by
    have hpos : 0 < x := lt_trans (rk1_pos hk) h1
    change x ^ 2 - rk k hk ^ 2 < 0
    nlinarith [rk_pos hk]
  have hrest_pos : 0 < ∏ m ∈ Finset.univ.erase last, (x ^ 2 - posRoot k m ^ 2) := by
    refine Finset.prod_pos fun m hm => ?_
    have hne : m ≠ last := (Finset.mem_erase.mp hm).1
    have hmlt : m.val < k - 1 := by
      have : m.val ≠ k - 1 := fun h => hne (Fin.ext h)
      omega
    have hmle : posRoot k m ≤ rk1 k hk := posRoot_le_rk1 hk hmlt
    have hmp : 0 < posRoot k m := posRoot_pos k m
    nlinarith
  exact mul_neg_of_neg_of_pos hlast_neg hrest_pos

lemma he_nonpos_on_lobe {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (h1 : rk1 k hk ≤ x) (h2 : x ≤ rk k hk) :
    he (2 * k) x ≤ 0 := by
  rcases h1.eq_or_lt with rfl | h1'
  · rw [rk1, posRoot_isRoot]
  · rcases h2.eq_or_lt with rfl | h2'
    · rw [rk, posRoot_isRoot]
    · exact (he_neg_on_lobe hk h1' h2').le

/-- Sonin-Polya energy `He_(2k)(x)^2 + He_(2k)'(x)^2 / (2k)`. -/
noncomputable def energy (k : ℕ) (x : ℝ) : ℝ :=
  he (2 * k) x ^ 2 + ((derivative (He (2 * k))).eval x) ^ 2 / (2 * (k : ℝ))

lemma hasDerivAt_energy {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (energy k) ((x / (k : ℝ)) * ((derivative (He (2 * k))).eval x) ^ 2) x := by
  have hP0 : HasDerivAt (he (2 * k)) ((derivative (He (2 * k))).eval x) x :=
    Polynomial.hasDerivAt (He (2 * k)) x
  have hP1 : HasDerivAt (fun y => (derivative (He (2 * k))).eval y)
      ((derivative (derivative (He (2 * k)))).eval x) x :=
    Polynomial.hasDerivAt (derivative (He (2 * k))) x
  have h1 := hP0.pow 2
  have h2 := (hP1.pow 2).div_const (2 * (k : ℝ))
  refine (h1.add h2).congr_deriv ?_
  have hode := he_ode (2 * k) x
  have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [h2k] at hode
  have hdd : (derivative (derivative (He (2 * k)))).eval x =
      x * (derivative (He (2 * k))).eval x - 2 * (k : ℝ) * he (2 * k) x := by linarith
  rw [hdd]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]
  ring

lemma energy_monotoneOn {k : ℕ} (hk : 1 ≤ k) : MonotoneOn (energy k) (Set.Ici 0) := by
  have hdiff : Differentiable ℝ (energy k) := fun x => (hasDerivAt_energy hk x).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_energy hk x).deriv]
  have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
  positivity

lemma exists_c_neg {k : ℕ} (hk : 3 ≤ k) :
    ∃ c ∈ Set.Ioo (rk1 k hk) (rk k hk),
      (∀ x ∈ Set.Icc (rk1 k hk) (rk k hk), he (2 * k) c ≤ he (2 * k) x) ∧
      he (2 * k) c < 0 ∧
      (derivative (He (2 * k))).eval c = 0 := by
  have hlt : rk1 k hk < rk k hk := rk1_lt_rk hk
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hlt.le) (He (2 * k)).continuous.continuousOn
  have hmid : (rk1 k hk + rk k hk) / 2 ∈ Set.Ioo (rk1 k hk) (rk k hk) :=
    ⟨by linarith, by linarith⟩
  have hneg : he (2 * k) c < 0 :=
    lt_of_le_of_lt (hc_min ⟨hmid.1.le, hmid.2.le⟩) (he_neg_on_lobe hk hmid.1 hmid.2)
  have hc1 : rk1 k hk < c := lt_of_le_of_ne hc_mem.1 (by
    rintro rfl; have := posRoot_isRoot k ⟨k - 2, by omega⟩; change he (2 * k) (rk1 k hk) = 0 at this; linarith)
  have hc2 : c < rk k hk := lt_of_le_of_ne hc_mem.2 (by
    rintro rfl; have := posRoot_isRoot k ⟨k - 1, by omega⟩; change he (2 * k) (rk k hk) = 0 at this; linarith)
  have hloc : IsLocalMin (he (2 * k)) c := hc_min.isLocalMin (Icc_mem_nhds hc1 hc2)
  have hd0 : (derivative (He (2 * k))).eval c = 0 := by
    have h1 : deriv (he (2 * k)) c = (derivative (He (2 * k))).eval c :=
      (Polynomial.hasDerivAt (He (2 * k)) c).deriv
    have h2 : deriv (he (2 * k)) c = 0 := hloc.deriv_eq_zero
    linarith
  exact ⟨c, ⟨hc1, hc2⟩, fun x hx => hc_min hx, hneg, hd0⟩

noncomputable def c_neg (k : ℕ) (hk : 3 ≤ k) : ℝ :=
  (exists_c_neg hk).choose

lemma c_neg_spec {k : ℕ} (hk : 3 ≤ k) :
    c_neg k hk ∈ Set.Ioo (rk1 k hk) (rk k hk) ∧
    (∀ x ∈ Set.Icc (rk1 k hk) (rk k hk), he (2 * k) (c_neg k hk) ≤ he (2 * k) x) ∧
    he (2 * k) (c_neg k hk) < 0 ∧
    (derivative (He (2 * k))).eval (c_neg k hk) = 0 :=
  (exists_c_neg hk).choose_spec

lemma energy_rk1_lt_c_neg {k : ℕ} (hk : 3 ≤ k) :
    energy k (rk1 k hk) < energy k (c_neg k hk) := by
  have hc := c_neg_spec hk
  have hmono := energy_monotoneOn (by omega : 1 ≤ k)
  have hle : energy k (rk1 k hk) ≤ energy k (c_neg k hk) :=
    hmono (rk1_pos hk).le (lt_trans (rk1_pos hk) hc.1.1).le hc.1.1.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hconst : ∀ x ∈ Set.Icc (rk1 k hk) (c_neg k hk), energy k x = energy k (rk1 k hk) := by
    intro x hx
    have h1 : energy k (rk1 k hk) ≤ energy k x :=
      hmono (rk1_pos hk).le (le_trans (rk1_pos hk).le hx.1) hx.1
    have h2 : energy k x ≤ energy k (c_neg k hk) :=
      hmono (le_trans (rk1_pos hk).le hx.1) (lt_trans (rk1_pos hk) hc.1.1).le hx.2
    linarith
  have hd_zero : ∀ x ∈ Set.Ioo (rk1 k hk) (c_neg k hk),
      deriv (he (2 * k)) x = 0 := by
    intro x hx
    have hev : energy k =ᶠ[nhds x] fun _ => energy k (rk1 k hk) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hconst y ⟨hy.1.le, hy.2.le⟩
    have hder0 : deriv (energy k) x = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [(hasDerivAt_energy (by omega) x).deriv] at hder0
    have hxpos : 0 < x / (k : ℝ) := div_pos (lt_trans (rk1_pos hk) hx.1) (by positivity)
    have hsq0 : ((derivative (He (2 * k))).eval x) ^ 2 = 0 :=
      (mul_eq_zero.mp hder0).resolve_left hxpos.ne'
    have h1 : deriv (he (2 * k)) x = (derivative (He (2 * k))).eval x :=
      (Polynomial.hasDerivAt (He (2 * k)) x).deriv
    rw [h1, sq_eq_zero_iff.mp hsq0]
  have hdiff : Differentiable ℝ (he (2 * k)) := fun x => (Polynomial.hasDerivAt (He (2 * k)) x).differentiableAt
  have hmono_he : MonotoneOn (he (2 * k)) (Set.Icc (rk1 k hk) (c_neg k hk)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn hdiff.differentiableOn
      fun x hx => by rw [interior_Icc] at hx; rw [hd_zero x hx]
  have hge : he (2 * k) (rk1 k hk) ≤ he (2 * k) (c_neg k hk) :=
    hmono_he ⟨le_rfl, hc.1.1.le⟩ ⟨hc.1.1.le, le_rfl⟩ hc.1.1.le
  have hrk1_zero : he (2 * k) (rk1 k hk) = 0 := posRoot_isRoot k ⟨k - 2, by omega⟩
  linarith [hc.2.2.1]

noncomputable def M_neg (k : ℕ) (hk : 3 ≤ k) : ℝ :=
  -OMA.S_mo_507347.H (2 * k) (c_neg k hk)

noncomputable def M_in (k : ℕ) (hk : 3 ≤ k) : ℝ :=
  Real.sqrt (energy k (rk1 k hk) / ((2 * k).factorial : ℝ))

lemma M_neg_pos {k : ℕ} (hk : 3 ≤ k) : 0 < M_neg k hk := by
  dsimp [M_neg]
  rw [H_eq_he_div]
  have hsqrt : 0 < Real.sqrt ((2 * k).factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hneg := (c_neg_spec hk).2.2.1
  rw [← neg_div]
  exact div_pos (neg_pos.mpr hneg) hsqrt

lemma M_in_nonneg {k : ℕ} (hk : 3 ≤ k) : 0 ≤ M_in k hk :=
  Real.sqrt_nonneg _

lemma M_in_lt_M_neg {k : ℕ} (hk : 3 ≤ k) : M_in k hk < M_neg k hk := by
  have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have hlt : energy k (rk1 k hk) / ((2 * k).factorial : ℝ) <
      energy k (c_neg k hk) / ((2 * k).factorial : ℝ) :=
    div_lt_div_of_pos_right (energy_rk1_lt_c_neg hk) hfac
  have hc_energy : energy k (c_neg k hk) / ((2 * k).factorial : ℝ) = (M_neg k hk) ^ 2 := by
    dsimp [energy, M_neg]
    rw [(c_neg_spec hk).2.2.2, H_eq_he_div]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
      neg_sq, div_pow, Real.sq_sqrt hfac.le]
  rw [hc_energy] at hlt
  have hsq : (M_in k hk) ^ 2 < (M_neg k hk) ^ 2 := by
    dsimp [M_in]
    have he_nn : 0 ≤ energy k (rk1 k hk) := by dsimp [energy]; positivity
    rwa [Real.sq_sqrt (div_nonneg he_nn hfac.le)]
  nlinarith [M_in_nonneg hk, M_neg_pos hk]

lemma abs_H_le_M_in {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc 0 (rk1 k hk)) :
    |OMA.S_mo_507347.H (2 * k) x| ≤ M_in k hk := by
  have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have h1 : he (2 * k) x ^ 2 ≤ energy k x := by
    dsimp [energy]; linarith [show 0 ≤ ((derivative (He (2 * k))).eval x) ^ 2 / (2 * (k : ℝ)) by positivity]
  have h2 : energy k x ≤ energy k (rk1 k hk) :=
    energy_monotoneOn (by omega) hx.1 (rk1_pos hk).le hx.2
  have h3 : (OMA.S_mo_507347.H (2 * k) x) ^ 2 ≤ (M_in k hk) ^ 2 := by
    rw [H_eq_he_div, div_pow, Real.sq_sqrt hfac.le]
    dsimp [M_in]
    have he_nn : 0 ≤ energy k (rk1 k hk) := by dsimp [energy]; positivity
    rw [Real.sq_sqrt (div_nonneg he_nn hfac.le)]
    exact div_le_div_of_nonneg_right (h1.trans h2) hfac.le
  nlinarith [abs_nonneg (OMA.S_mo_507347.H (2 * k) x), M_in_nonneg hk,
    sq_abs (OMA.S_mo_507347.H (2 * k) x)]

lemma H_lobe_bounds {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (rk1 k hk) (rk k hk)) :
    0 ≤ -OMA.S_mo_507347.H (2 * k) x ∧ -OMA.S_mo_507347.H (2 * k) x ≤ M_neg k hk := by
  have hsqrt : 0 < Real.sqrt ((2 * k).factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [H_eq_he_div]
  constructor
  · rw [← neg_div]
    exact div_nonneg (neg_nonneg.mpr (he_nonpos_on_lobe hk hx.1 hx.2)) hsqrt.le
  · dsimp [M_neg]; rw [H_eq_he_div, ← neg_div, ← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg ((c_neg_spec hk).2.1 x hx)) hsqrt.le

/-! ### Section 2: Mittag-Leffler E_k, roots of unity, rootPlus, wPlus, and angle bounds -/

noncomputable def E_k (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((k * n).factorial : ℂ)

lemma E_k_summable {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    Summable (fun n : ℕ => z ^ n / ((k * n).factorial : ℂ)) := by
  refine Summable.of_norm_bounded (g := fun n => ‖z‖ ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial ‖z‖) (fun n => ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hle : (n.factorial : ℝ) ≤ ((k * n).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_mul_of_pos_left n (by omega)))
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n)
    (Nat.cast_pos.mpr (Nat.factorial_pos n)) hle

lemma E_k_differentiable {k : ℕ} (hk : 1 ≤ k) : Differentiable ℂ (E_k k) := by
  intro z₀
  let f : ℕ → ℂ → ℂ := fun n z => z ^ n / ((k * n).factorial : ℂ)
  let f' : ℕ → ℂ → ℂ := fun n z => (n : ℂ) * z ^ (n - 1) / ((k * n).factorial : ℂ)
  let R : ℝ := ‖z₀‖ + 1
  have hRpos : 0 < R := by dsimp [R]; linarith [norm_nonneg z₀]
  let u : ℕ → ℝ := fun n => (n : ℝ) * R ^ (n - 1) / (n.factorial : ℝ)
  have hu : Summable u := by
    have hshift : Summable (fun m : ℕ => R ^ m / (m.factorial : ℝ)) :=
      Real.summable_pow_div_factorial R
    rw [← summable_nat_add_iff 1]
    refine hshift.congr fun m => ?_
    dsimp [u]
    rw [Nat.factorial_succ]
    push_cast
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm]
  have hderiv : ∀ n z, z ∈ Metric.ball z₀ 1 → HasDerivAt (f n) (f' n z) z := by
    intro n z _
    dsimp [f, f']
    exact (hasDerivAt_pow n z).div_const _
  have hbound : ∀ n z, z ∈ Metric.ball z₀ 1 → ‖f' n z‖ ≤ u n := by
    intro n z hz
    dsimp [f', u]
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    have hzR : ‖z‖ ≤ R := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 := norm_sub_norm_le z z₀
      dsimp [R]; linarith
    have hfac : (n.factorial : ℝ) ≤ ((k * n).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_mul_of_pos_left n (by omega)))
    calc (n : ℝ) * ‖z‖ ^ (n - 1) / ((k * n).factorial : ℝ)
        ≤ (n : ℝ) * R ^ (n - 1) / ((k * n).factorial : ℝ) := by gcongr
      _ ≤ (n : ℝ) * R ^ (n - 1) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n)) hfac
  have hsum := E_k_summable hk z₀
  have h := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball z₀ 1).isPreconnected
    hderiv hbound (Metric.mem_ball_self zero_lt_one) hsum (Metric.mem_ball_self zero_lt_one)
  exact h.differentiableAt

noncomputable def phi (k : ℕ) (j : Fin k) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / (k : ℝ)

noncomputable def alpha (k : ℕ) (j : Fin k) : ℂ :=
  Complex.exp (Complex.I * (phi k j : ℂ))

lemma norm_alpha (k : ℕ) (j : Fin k) : ‖alpha k j‖ = 1 := by
  dsimp [alpha]
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

lemma alpha_rev (k : ℕ) (j : Fin k) :
    alpha k (Fin.rev j) = starRingEnd ℂ (alpha k j) := by
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
  dsimp [alpha, phi]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  have hsub : ((k - (j.val + 1) : ℕ) : ℝ) = (k : ℝ) - ((j.val : ℝ) + 1) := by
    rw [Nat.cast_sub j.isLt]; push_cast; rfl
  rw [hsub]
  push_cast
  have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
  field_simp [hkc]
  ring

lemma E_k_neg_pow {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    E_k k (-(w ^ k)) = ((k : ℂ)⁻¹) * ∑ j : Fin k, Complex.exp (alpha k j * w) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ j : Fin k, Complex.exp (alpha k j * w) =
      ∑' m : ℕ, (alpha k j * w) ^ m / (m.factorial : ℂ) := fun j => by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hexp]
  have hsum_j : ∀ j : Fin k, Summable (fun m : ℕ => (alpha k j * w) ^ m / (m.factorial : ℂ)) :=
    fun j => Summable.of_norm_bounded (g := fun m => ‖alpha k j * w‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial _) (fun m => by rw [norm_div, norm_pow, Complex.norm_natCast])
  have hswap : (∑ j : Fin k, ∑' m : ℕ, (alpha k j * w) ^ m / (m.factorial : ℂ)) =
      ∑' m : ℕ, ∑ j : Fin k, (alpha k j * w) ^ m / (m.factorial : ℂ) :=
    (hasSum_sum fun j _ => (hsum_j j).hasSum).tsum_eq.symm
  rw [hswap, ← tsum_mul_left]
  have hgeom : ∀ m : ℕ, ((k : ℂ)⁻¹) * ∑ j : Fin k, (alpha k j) ^ m =
      if k ∣ m then (-1 : ℂ) ^ (m / k) else 0 := by
    intro m
    let ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (k : ℝ) : ℝ) : ℂ))
    have hterm : ∀ j : Fin k, (alpha k j) ^ m =
        Complex.exp (Complex.I * (((m : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ)) * ζ ^ j.val := by
      intro j
      dsimp [alpha, phi, ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hdvd : k ∣ m
    · rw [if_pos hdvd]
      obtain ⟨n, rfl⟩ := hdvd
      have hζ1 : ζ = 1 := by
        dsimp [ζ]
        have h1 : (2 * Real.pi * ((k * n : ℕ) : ℝ) / (k : ℝ) : ℝ) = (n : ℝ) * (2 * Real.pi) := by
          push_cast; have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hkR]
        rw [h1]
        have h2 : Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [h2, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      have hdiv : k * n / k = n := Nat.mul_div_cancel_left n (by omega)
      rw [hζ1, hdiv]
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hbase : Complex.exp (Complex.I * ((((k * n : ℕ) : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ)) =
          (-1 : ℂ) ^ n := by
        have h1 : (((k * n : ℕ) : ℝ) * Real.pi / (k : ℝ) : ℝ) = (n : ℝ) * Real.pi := by
          push_cast; have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hkR]
        rw [h1]
        have h2 : Complex.I * (((n : ℝ) * Real.pi : ℝ) : ℂ) = (n : ℂ) * (Real.pi * Complex.I) := by
          push_cast; ring
        rw [h2, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rw [hbase]
      field_simp [hk_ne]
    · rw [if_neg hdvd]
      have hζne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨q, hq⟩ := h1
        have him := congrArg Complex.im hq
        simp at him
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmq : (m : ℝ) = (q : ℝ) * (k : ℝ) := by
          have h2 : 2 * Real.pi * (m : ℝ) / (k : ℝ) = (q : ℝ) * (2 * Real.pi) := by linarith
          field_simp [hkR] at h2
          nlinarith [hpi]
        have hqnn : 0 ≤ q := by
          have : (0 : ℝ) ≤ (q : ℝ) * (k : ℝ) := by rw [← hmq]; exact Nat.cast_nonneg m
          have : (0 : ℝ) ≤ (q : ℝ) := nonneg_of_mul_nonneg_left this (by positivity)
          exact_mod_cast this
        lift q to ℕ using hqnn
        push_cast at hmq
        rw [mul_comm] at hmq
        have hmn : m = k * q := by exact_mod_cast hmq
        exact hdvd ⟨q, hmn⟩
      have hζk : ζ ^ k = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        have h1 : (k : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) / (k : ℝ) : ℝ) : ℂ)) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hk_ne]
        rw [h1, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      have hsum0 : ∑ j : Fin k, ζ ^ j.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) k, geom_sum_eq hζne, hζk, sub_self, zero_div]
      rw [hsum0, mul_zero, mul_zero]
  have hterm_eq : ∀ m : ℕ,
      ((k : ℂ)⁻¹) * ∑ j : Fin k, (alpha k j * w) ^ m / (m.factorial : ℂ) =
      if k ∣ m then (-(w ^ k)) ^ (m / k) / (m.factorial : ℂ) else 0 := by
    intro m
    have hfactor : ∑ j : Fin k, (alpha k j * w) ^ m / (m.factorial : ℂ) =
        (∑ j : Fin k, (alpha k j) ^ m) * (w ^ m / (m.factorial : ℂ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_pow]; ring
    rw [hfactor, ← mul_assoc, hgeom m]
    split_ifs with hdvd
    · obtain ⟨n, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left n (by omega), neg_pow, pow_mul]; ring
    · simp
  simp_rw [hterm_eq]
  have hinj : Function.Injective (fun n : ℕ => k * n) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h
  have htsum_eq : (∑' n : ℕ, if k ∣ k * n then (-(w ^ k)) ^ (k * n / k) / ((k * n).factorial : ℂ) else 0) =
      ∑' m : ℕ, if k ∣ m then (-(w ^ k)) ^ (m / k) / (m.factorial : ℂ) else 0 := by
    exact hinj.tsum_eq
      (f := fun m : ℕ => if k ∣ m then (-(w ^ k)) ^ (m / k) / (m.factorial : ℂ) else 0)
      fun m hm => by
        rw [Function.mem_support] at hm
        have hdvd : k ∣ m := by by_contra h; simp [h] at hm
        obtain ⟨n, rfl⟩ := hdvd
        exact ⟨n, rfl⟩
  rw [← htsum_eq]
  dsimp [E_k]
  congr 1; funext n
  have hdvd : k ∣ k * n := ⟨n, rfl⟩
  rw [if_pos hdvd, Nat.mul_div_cancel_left n (by omega)]

lemma norm_E_k_le_exp {k : ℕ} (hk : 1 ≤ k) (v : ℝ) :
    ‖E_k k (v : ℂ)‖ ≤ Real.exp (|v| ^ (1 / (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  set r : ℝ := |v| ^ (1 / (k : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (abs_nonneg v) _
  have hrk : r ^ k = |v| := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg v), one_div_mul_cancel hkpos.ne',
      Real.rpow_one]
  have hsum_abs : Summable (fun n : ℕ => ‖(v : ℂ) ^ n / ((k * n).factorial : ℂ)‖) :=
    (E_k_summable hk (v : ℂ)).norm
  have hle_norm : ‖E_k k (v : ℂ)‖ ≤ ∑' n : ℕ, r ^ (k * n) / ((k * n).factorial : ℝ) := by
    calc ‖E_k k (v : ℂ)‖
        ≤ ∑' n : ℕ, ‖(v : ℂ) ^ n / ((k * n).factorial : ℂ)‖ := norm_tsum_le_tsum_norm hsum_abs
      _ = ∑' n : ℕ, r ^ (k * n) / ((k * n).factorial : ℝ) := by
          congr 1; funext n
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
            pow_mul, hrk]
  refine hle_norm.trans ?_
  have hsum_r : Summable (fun n : ℕ => r ^ (k * n) / ((k * n).factorial : ℝ)) :=
    hsum_abs.congr fun n => by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, pow_mul, hrk]
  refine hsum_r.tsum_le_of_sum_le fun s => ?_
  let f : ℕ → ℕ := fun n => k * n
  have hf_inj : Function.Injective f := fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h
  have hsum_img : ∑ n ∈ s, r ^ (k * n) / ((k * n).factorial : ℝ) =
      ∑ m ∈ s.image f, r ^ m / (m.factorial : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
  rw [hsum_img]
  have hsum_exp := Real.summable_pow_div_factorial r
  have hexp_eq : Real.exp r = ∑' m : ℕ, r ^ m / (m.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp_eq]
  exact hsum_exp.sum_le_tsum (s.image f) (fun m _ => by positivity)

lemma cos_two_pi_mul_div_le {k : ℕ} (hk : 3 ≤ k) {j : Fin k} (hj : j.val ≠ 0) :
    Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)) ≤ Real.cos (2 * Real.pi / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj)
  have hjk : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have : j.val + 1 ≤ k := j.isLt
    have : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have h2pik : 2 * Real.pi / (k : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hkpos]
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  by_cases hle : 2 * Real.pi * (j : ℝ) / (k : ℝ) ≤ Real.pi
  · refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
    · exact ⟨by positivity, h2pik⟩
    · exact ⟨by positivity, hle⟩
    · exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hkpos.le
  · push Not at hle
    have heq : Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)) =
        Real.cos (2 * Real.pi * ((k : ℝ) - (j : ℝ)) / (k : ℝ)) := by
      have h1 : 2 * Real.pi * ((k : ℝ) - (j : ℝ)) / (k : ℝ) =
          2 * Real.pi - 2 * Real.pi * (j : ℝ) / (k : ℝ) := by field_simp [hkpos.ne']
      rw [h1, Real.cos_two_pi_sub]
    rw [heq]
    have hkj1 : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by linarith
    have hkj_le : 2 * Real.pi * ((k : ℝ) - (j : ℝ)) / (k : ℝ) ≤ Real.pi := by
      have h1 : 2 * Real.pi * ((k : ℝ) - (j : ℝ)) / (k : ℝ) =
          2 * Real.pi - 2 * Real.pi * (j : ℝ) / (k : ℝ) := by field_simp [hkpos.ne']
      linarith
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
    · exact ⟨by positivity, h2pik⟩
    · exact ⟨by positivity, hkj_le⟩
    · exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hkpos.le

lemma E_k_real_lower {k : ℕ} (hk : 3 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    (1 / (k : ℝ)) * Real.exp (u ^ (1 / (k : ℝ))) -
      Real.exp (max (Real.cos (2 * Real.pi / (k : ℝ))) 0 * (u ^ (1 / (k : ℝ)))) ≤
    (E_k k (u : ℂ)).re := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set s : ℝ := u ^ (1 / (k : ℝ))
  have hs0 : 0 ≤ s := Real.rpow_nonneg hu _
  have hsk : s ^ k = u := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, one_div_mul_cancel hkpos.ne', Real.rpow_one]
  let w : ℂ := Complex.exp (-(Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ))) * (s : ℂ)
  have hwk : -(w ^ k) = (u : ℂ) := by
    dsimp [w]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have h1 : (k : ℂ) * -(Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) = -(Real.pi * Complex.I) := by
      push_cast; field_simp [hkc]
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, ← Complex.ofReal_pow, hsk]
    ring
  have hEq := E_k_neg_pow (by omega : 1 ≤ k) w
  rw [hwk] at hEq
  rw [hEq]
  have hinv_re : ((k : ℂ)⁻¹ * ∑ j : Fin k, Complex.exp (alpha k j * w)).re =
      (1 / (k : ℝ)) * ∑ j : Fin k, (Complex.exp (alpha k j * w)).re := by
    have h1 : ((k : ℂ)⁻¹ : ℂ) = (((1 / (k : ℝ)) : ℝ) : ℂ) := by simp [one_div]
    rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
  rw [hinv_re]
  have hterm : ∀ j : Fin k,
      alpha k j * w = Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) * (s : ℂ) := by
    intro j
    dsimp [alpha, phi, w]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hkc]
    ring
  let j0 : Fin k := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
  have hj0 : (Complex.exp (alpha k j0 * w)).re = Real.exp s := by
    rw [hterm j0]
    simp [j0, Complex.exp_ofReal_re]
  rw [hj0]
  set c := max (Real.cos (2 * Real.pi / (k : ℝ))) 0
  have hrest : ∀ j ∈ Finset.univ.erase j0,
      -Real.exp (c * s) ≤ (Complex.exp (alpha k j * w)).re := by
    intro j hj
    have hne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hnorm : ‖Complex.exp (alpha k j * w)‖ ≤ Real.exp (c * s) := by
      rw [Complex.norm_exp, hterm j]
      have hre : (Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) * (s : ℂ)).re =
          Real.cos (2 * Real.pi * (j : ℝ) / (k : ℝ)) * s := by
        rw [mul_comm, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, mul_comm]
      rw [hre]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        ((cos_two_pi_mul_div_le hk hne).trans (le_max_left _ _)) hs0)
    have habs : |(Complex.exp (alpha k j * w)).re| ≤ ‖Complex.exp (alpha k j * w)‖ :=
      Complex.abs_re_le_norm _
    linarith [neg_abs_le (Complex.exp (alpha k j * w)).re]
  have hsum_ge : -((k - 1 : ℕ) : ℝ) * Real.exp (c * s) ≤
      ∑ j ∈ Finset.univ.erase j0, (Complex.exp (alpha k j * w)).re := by
    calc -((k - 1 : ℕ) : ℝ) * Real.exp (c * s)
        = ∑ _j ∈ Finset.univ.erase j0, (-Real.exp (c * s)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.univ.erase j0, (Complex.exp (alpha k j * w)).re :=
          Finset.sum_le_sum hrest
  have hk1_le : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hkpos]
    exact_mod_cast Nat.sub_le k 1
  have hexp_pos : 0 < Real.exp (c * s) := Real.exp_pos _
  have hmul : -(((k - 1 : ℕ) : ℝ) / (k : ℝ)) * Real.exp (c * s) ≤
      (1 / (k : ℝ)) * ∑ j ∈ Finset.univ.erase j0, (Complex.exp (alpha k j * w)).re := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (k : ℝ))
    have h2 : (1 / (k : ℝ)) * (-((k - 1 : ℕ) : ℝ) * Real.exp (c * s)) =
        -(((k - 1 : ℕ) : ℝ) / (k : ℝ)) * Real.exp (c * s) := by ring
    linarith
  have hbound : -Real.exp (c * s) ≤ -(((k - 1 : ℕ) : ℝ) / (k : ℝ)) * Real.exp (c * s) := by
    nlinarith
  nlinarith

/-- Complex Hermite function `H_C k z = He_(2k)(z) / √((2k)!)`. -/
noncomputable def H_C (k : ℕ) (z : ℂ) : ℂ :=
  ((He (2 * k)).map (algebraMap ℝ ℂ)).eval z / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)

lemma H_C_ofReal (k : ℕ) (x : ℝ) :
    H_C k (x : ℂ) = (OMA.S_mo_507347.H (2 * k) x : ℂ) := by
  dsimp [H_C]
  rw [H_eq_he_div, Complex.ofReal_div]
  congr 1
  simpa [he] using (Polynomial.eval_map_apply (p := He (2 * k)) (algebraMap ℝ ℂ) x)

lemma H_C_eq_prod (k : ℕ) (z : ℂ) :
    H_C k z = ((Real.sqrt ((2 * k).factorial : ℝ) : ℂ))⁻¹ *
      ∏ m : Fin k, (z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2) := by
  dsimp [H_C]
  rw [He_eq_prod_sq, Polynomial.map_prod, Polynomial.eval_prod, div_eq_inv_mul]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    eval_sub, eval_pow, eval_X, eval_C, Complex.coe_algebraMap, Complex.ofReal_pow]

/-- Upper-half-plane `k`-th root `rootPlus k u`, holomorphic on `H̄ \ {0}` and continuous on `H̄`. -/
noncomputable def rootPlus (k : ℕ) (u : ℂ) : ℂ :=
  if u = 0 then 0
  else Complex.exp ((Complex.log (-Complex.I * u) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / (k : ℂ))

lemma neg_I_mul_mem_slitPlane {u : ℂ} (him : 0 ≤ u.im) (hne : u ≠ 0) :
    -Complex.I * u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : (-Complex.I * u).re = u.im := by simp
  have him' : (-Complex.I * u).im = -u.re := by simp
  rcases him.eq_or_lt with h0 | hpos
  · right
    rw [him']
    intro hre0
    apply hne
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  · left; linarith

lemma rootPlus_pow {k : ℕ} (hk : 1 ≤ k) (u : ℂ) :
    (rootPlus k u) ^ k = u := by
  by_cases hu : u = 0
  · subst hu; simp [rootPlus, zero_pow (by omega : k ≠ 0)]
  · dsimp [rootPlus]; rw [if_neg hu]
    rw [← Complex.exp_nat_mul]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hk_ne, Complex.exp_add]
    have hne : -Complex.I * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu
    rw [Complex.exp_log hne, mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
    ring_nf
    simp [Complex.I_sq]

lemma norm_rootPlus {k : ℕ} (hk : 1 ≤ k) (u : ℂ) :
    ‖rootPlus k u‖ = ‖u‖ ^ (1 / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hu : u = 0
  · subst hu
    simp [rootPlus]
    rw [Real.zero_rpow (inv_ne_zero hkpos.ne')]
  · dsimp [rootPlus]; rw [if_neg hu, Complex.norm_exp]
    have hre : ((Complex.log (-Complex.I * u) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / (k : ℂ)).re =
        Real.log ‖u‖ / (k : ℝ) := by
      rw [show (k : ℂ) = ((k : ℝ) : ℂ) by rfl, Complex.div_ofReal_re, Complex.add_re,
        Complex.log_re, norm_mul, norm_neg, Complex.norm_I, one_mul]
      simp
    rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hu)]
    congr 1; ring

lemma rootPlus_differentiableAt {k : ℕ} {u : ℂ} (him : 0 ≤ u.im) (hne : u ≠ 0) :
    DifferentiableAt ℂ (rootPlus k) u := by
  have hopen : IsOpen ({v : ℂ | v ≠ 0}) := isOpen_ne
  have hev : rootPlus k =ᶠ[nhds u] fun v =>
      Complex.exp ((Complex.log (-Complex.I * v) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / (k : ℂ)) := by
    filter_upwards [hopen.mem_nhds hne] with v hv
    simp [rootPlus, hv]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hlog : DifferentiableAt ℂ (fun v => Complex.log (-Complex.I * v)) u :=
    (Complex.differentiableAt_log (neg_I_mul_mem_slitPlane him hne)).comp u
      (differentiableAt_id.const_mul (-Complex.I))
  exact ((hlog.add (differentiableAt_const _)).div_const (k : ℂ)).cexp

lemma rootPlus_continuousOn {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (rootPlus k) {u : ℂ | 0 ≤ u.im} := by
  intro u hu
  by_cases hne : u = 0
  · subst hne
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, show rootPlus k 0 = 0 by simp [rootPlus], tendsto_zero_iff_norm_tendsto_zero]
    have h1 : (fun v : ℂ => ‖rootPlus k v‖) = fun v => ‖v‖ ^ (1 / (k : ℝ)) :=
      funext (norm_rootPlus hk)
    rw [h1]
    have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hcont : Continuous (fun v : ℂ => ‖v‖ ^ (1 / (k : ℝ))) :=
      continuous_norm.rpow_const fun _ => Or.inr hkpos.le
    have h0 := hcont.continuousAt (x := (0 : ℂ))
    rw [ContinuousAt, norm_zero, Real.zero_rpow hkpos.ne'] at h0
    exact h0
  · exact (rootPlus_differentiableAt hu hne).continuousAt.continuousWithinAt

lemma rootPlus_polar {k : ℕ} (hk : 1 ≤ k) {u : ℂ} (hne : u ≠ 0) :
    rootPlus k u = ((‖u‖ ^ (1 / (k : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((((-Complex.I * u).arg + Real.pi / 2) / (k : ℝ) : ℝ) : ℂ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [rootPlus]; rw [if_neg hne]
  have hlog : Complex.log (-Complex.I * u) =
      (Real.log ‖u‖ : ℂ) + ((-Complex.I * u).arg : ℂ) * Complex.I := by
    rw [Complex.log, norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [hlog]
  have hsplit : ((Real.log ‖u‖ : ℂ) + ((-Complex.I * u).arg : ℂ) * Complex.I +
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / (k : ℂ) =
      ((Real.log ‖u‖ / (k : ℝ) : ℝ) : ℂ) +
        Complex.I * ((((-Complex.I * u).arg + Real.pi / 2) / (k : ℝ) : ℝ) : ℂ) := by
    push_cast; field_simp [hkc]; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  congr 2
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]
  ring

lemma rootPlus_ofReal_nonneg {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    rootPlus k (r : ℂ) = ((r ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [rootPlus]
    rw [Real.zero_rpow (inv_ne_zero hkpos.ne'), Complex.ofReal_zero]
  · rw [rootPlus_polar hk (Complex.ofReal_ne_zero.mpr hrpos.ne')]
    have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    have harg : (-Complex.I * (r : ℂ)).arg = -(Real.pi / 2) := by
      have h1 : -Complex.I * (r : ℂ) = ((r : ℂ) * (-Complex.I)) := by ring
      rw [h1, Complex.arg_real_mul _ hrpos, Complex.arg_neg_I]
    rw [hnorm, harg, neg_add_cancel, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

lemma rootPlus_ofReal_nonpos {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : r ≤ 0) :
    rootPlus k (r : ℂ) = Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) *
      (((-r) ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rcases hr.eq_or_lt with rfl | hrneg
  · simp [rootPlus]
    rw [Real.zero_rpow (inv_ne_zero hkpos.ne')]
  · rw [rootPlus_polar hk (Complex.ofReal_ne_zero.mpr hrneg.ne)]
    have hnorm : ‖(r : ℂ)‖ = -r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hrneg]
    have harg : (-Complex.I * (r : ℂ)).arg = Real.pi / 2 := by
      have h1 : -Complex.I * (r : ℂ) = (((-r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, Complex.arg_real_mul _ (neg_pos.mpr hrneg), Complex.arg_I]
    rw [hnorm, harg]
    have h2 : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    rw [h2, mul_comm]

/-- Holomorphic `k`-th root `wPlus k z` of `H_C k z` on the closed first quadrant `Q₁`. -/
noncomputable def wPlus (k : ℕ) (z : ℂ) : ℂ :=
  (((((2 * k).factorial : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)) *
    ∏ m : Fin k, rootPlus k (z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2)

lemma wPlus_pow {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (wPlus k z) ^ k = H_C k z := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  dsimp [wPlus]
  rw [mul_pow, ← Finset.prod_pow, H_C_eq_prod]
  simp_rw [rootPlus_pow hk]
  congr 1
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hfac_pos.le]
  have hexp : -(1 : ℝ) / (2 * (k : ℝ)) * (k : ℝ) = -(1 / 2 : ℝ) := by field_simp [hkpos.ne']
  rw [hexp, Real.rpow_neg hfac_pos.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]

lemma norm_wPlus {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    ‖wPlus k z‖ = ‖H_C k z‖ ^ (1 / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpow : ‖wPlus k z‖ ^ k = ‖H_C k z‖ := by
    rw [← norm_pow, wPlus_pow hk]
  calc ‖wPlus k z‖ = (‖wPlus k z‖ ^ k) ^ (1 / (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hkpos.ne',
          Real.rpow_one]
    _ = ‖H_C k z‖ ^ (1 / (k : ℝ)) := by rw [hpow]

lemma norm_wPlus_le_poly {k : ℕ} (hk : 3 ≤ k) (z : ℂ) :
    ‖wPlus k z‖ ≤ (1 + rk k hk ^ 2) * (1 + ‖z‖ ^ 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfac_ge1 : (1 : ℝ) ≤ Real.sqrt ((2 * k).factorial : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.factorial_pos (2 * k)
  have hH_le : ‖H_C k z‖ ≤ ((1 + rk k hk ^ 2) * (1 + ‖z‖ ^ 2)) ^ k := by
    rw [H_C_eq_prod, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_prod]
    have hinv_le : (Real.sqrt ((2 * k).factorial : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfac_ge1
    have hprod_le : ∏ m : Fin k, ‖z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2‖ ≤
        ∏ _m : Fin k, ((1 + rk k hk ^ 2) * (1 + ‖z‖ ^ 2)) := by
      refine Finset.prod_le_prod (fun m _ => norm_nonneg _) fun m _ => ?_
      have hm_le : posRoot k m ^ 2 ≤ rk k hk ^ 2 :=
        pow_le_pow_left₀ (posRoot_pos k m).le (posRoot_le_rk hk m) 2
      calc ‖z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2‖
          ≤ ‖z ^ 2‖ + ‖((posRoot k m : ℝ) : ℂ) ^ 2‖ := norm_sub_le _ _
        _ = ‖z‖ ^ 2 + posRoot k m ^ 2 := by
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (posRoot_pos k m).le]
        _ ≤ ‖z‖ ^ 2 + rk k hk ^ 2 := by linarith
        _ ≤ (1 + rk k hk ^ 2) * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg ‖z‖, sq_nonneg (rk k hk)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
    calc (Real.sqrt ((2 * k).factorial : ℝ))⁻¹ * ∏ m : Fin k, ‖z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2‖
        ≤ 1 * ((1 + rk k hk ^ 2) * (1 + ‖z‖ ^ 2)) ^ k :=
          mul_le_mul hinv_le hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
      _ = ((1 + rk k hk ^ 2) * (1 + ‖z‖ ^ 2)) ^ k := one_mul _
  rw [norm_wPlus (by omega)]
  calc ‖H_C k z‖ ^ (1 / (k : ℝ))
      ≤ (((1 + rk k hk ^ 2) * (1 + ‖z‖ ^ 2)) ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (norm_nonneg _) hH_le (by positivity)
    _ = (1 + rk k hk ^ 2) * (1 + ‖z‖ ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hkpos.ne',
          Real.rpow_one]

lemma sq_sub_posRoot_im (z : ℂ) (r : ℝ) :
    (z ^ 2 - (r : ℂ) ^ 2).im = 2 * z.re * z.im := by
  simp [sq, Complex.mul_im]; ring

lemma wPlus_continuousOn_Q1 {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (wPlus k) {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} := by
  unfold wPlus
  refine continuousOn_const.mul (continuousOn_finsetProd _ fun m _ => ?_)
  refine (rootPlus_continuousOn hk).comp
    ((continuous_pow 2).sub continuous_const).continuousOn ?_
  intro z hz
  change 0 ≤ (z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2).im
  rw [sq_sub_posRoot_im]
  exact mul_nonneg (mul_nonneg zero_le_two hz.1) hz.2

lemma wPlus_differentiableAt_Q1_open {k : ℕ} {z : ℂ}
    (hre : 0 < z.re) (him : 0 < z.im) :
    DifferentiableAt ℂ (wPlus k) z := by
  unfold wPlus
  refine DifferentiableAt.const_mul ?_ _
  have hprod : DifferentiableAt ℂ
      (fun w : ℂ => ∏ m : Fin k, rootPlus k (w ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2)) z := by
    have h1 := DifferentiableAt.finsetProd (u := (Finset.univ : Finset (Fin k)))
      (f := fun m (w : ℂ) => rootPlus k (w ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2)) (x := z) fun m _ => by
      have him_pos : 0 < (z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2).im := by
        rw [sq_sub_posRoot_im]; positivity
      have hne : z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2 ≠ 0 := fun h => by
        rw [h, Complex.zero_im] at him_pos; linarith
      exact (rootPlus_differentiableAt him_pos.le hne).comp z
        ((differentiableAt_pow 2).sub (differentiableAt_const _))
    have heq : (∏ i : Fin k, fun w : ℂ => rootPlus k (w ^ 2 - ((posRoot k i : ℝ) : ℂ) ^ 2)) =
        fun w : ℂ => ∏ m : Fin k, rootPlus k (w ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2) :=
      funext fun w => Finset.prod_apply w _ _
    rw [← heq]
    exact h1
  exact hprod

lemma wPlus_ofReal_ge_rk {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : rk k hk ≤ x) :
    wPlus k (x : ℂ) = (((OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  dsimp [wPlus]
  have hterm : ∀ m : Fin k,
      rootPlus k ((x : ℂ) ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2) =
      (((x ^ 2 - posRoot k m ^ 2) ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
    intro m
    have hnn : 0 ≤ x ^ 2 - posRoot k m ^ 2 := by
      have h1 : posRoot k m ≤ x := (posRoot_le_rk hk m).trans hx
      nlinarith [posRoot_pos k m]
    have hcast : (x : ℂ) ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2 = ((x ^ 2 - posRoot k m ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, rootPlus_ofReal_nonneg (by omega) hnn]
  simp_rw [hterm, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  congr 1
  have hpr := Real.finsetProd_rpow (Finset.univ : Finset (Fin k))
    (fun m => x ^ 2 - posRoot k m ^ 2) (fun m _ => by
      have h1 : posRoot k m ≤ x := (posRoot_le_rk hk m).trans hx
      nlinarith [posRoot_pos k m]) (1 / (k : ℝ))
  rw [hpr]
  rw [← he_eval_eq_prod_sq, H_eq_he_div]
  have hhe_nn : 0 ≤ he (2 * k) x := he_nonneg_of_ge_rk hk hx
  rw [Real.div_rpow hhe_nn (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hfac_pos.le,
    show -(1 : ℝ) / (2 * (k : ℝ)) = -(1 / 2 * (1 / (k : ℝ))) by ring,
    Real.rpow_neg hfac_pos.le, mul_comm, ← div_eq_mul_inv]

lemma wPlus_ofReal_lobe {k : ℕ} (hk : 3 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (rk1 k hk) (rk k hk)) :
    wPlus k (x : ℂ) = Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) *
      ((((-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) : ℝ) : ℂ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  dsimp [wPlus]
  set last : Fin k := ⟨k - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast_np : x ^ 2 - posRoot k last ^ 2 ≤ 0 := by
    change x ^ 2 - rk k hk ^ 2 ≤ 0
    nlinarith [rk1_pos hk, rk_pos hk, hx.1, hx.2]
  have hlast_eq : rootPlus k ((x : ℂ) ^ 2 - ((posRoot k last : ℝ) : ℂ) ^ 2) =
      Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) *
        (((-(x ^ 2 - posRoot k last ^ 2)) ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
    have hcast : (x : ℂ) ^ 2 - ((posRoot k last : ℝ) : ℂ) ^ 2 =
        ((x ^ 2 - posRoot k last ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, rootPlus_ofReal_nonpos (by omega) hlast_np]
  have hrest_nn : ∀ m ∈ Finset.univ.erase last, 0 ≤ x ^ 2 - posRoot k m ^ 2 := by
    intro m hm
    have hne : m ≠ last := (Finset.mem_erase.mp hm).1
    have hmlt : m.val < k - 1 := by
      have : m.val ≠ k - 1 := fun h => hne (Fin.ext h)
      omega
    have hmle : posRoot k m ≤ x := (posRoot_le_rk1 hk hmlt).trans hx.1
    nlinarith [posRoot_pos k m]
  have hrest_eq : ∀ m ∈ Finset.univ.erase last,
      rootPlus k ((x : ℂ) ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2) =
      (((x ^ 2 - posRoot k m ^ 2) ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
    intro m hm
    have hcast : (x : ℂ) ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2 =
        ((x ^ 2 - posRoot k m ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, rootPlus_ofReal_nonneg (by omega) (hrest_nn m hm)]
  rw [hlast_eq, Finset.prod_congr rfl hrest_eq, ← Complex.ofReal_prod]
  have hrearr : ((((2 * k).factorial : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) *
        (((-(x ^ 2 - posRoot k last ^ 2)) ^ (1 / (k : ℝ)) : ℝ) : ℂ) *
        ((∏ m ∈ Finset.univ.erase last, (x ^ 2 - posRoot k m ^ 2) ^ (1 / (k : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) *
        (((((2 * k).factorial : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) *
          ((-(x ^ 2 - posRoot k last ^ 2)) ^ (1 / (k : ℝ)) *
            ∏ m ∈ Finset.univ.erase last, (x ^ 2 - posRoot k m ^ 2) ^ (1 / (k : ℝ))) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hrearr]
  congr 2
  have hpr := Real.finsetProd_rpow (Finset.univ.erase last)
    (fun m => x ^ 2 - posRoot k m ^ 2) hrest_nn (1 / (k : ℝ))
  rw [hpr,
    ← Real.mul_rpow (neg_nonneg.mpr hlast_np) (Finset.prod_nonneg hrest_nn)]
  have hprod_eq : -(x ^ 2 - posRoot k last ^ 2) *
      ∏ m ∈ Finset.univ.erase last, (x ^ 2 - posRoot k m ^ 2) = -he (2 * k) x := by
    rw [he_eval_eq_prod_sq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]; ring
  rw [hprod_eq, H_eq_he_div, ← neg_div,
    Real.div_rpow (neg_nonneg.mpr (he_nonpos_on_lobe hk hx.1 hx.2)) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hfac_pos.le,
    show -(1 : ℝ) / (2 * (k : ℝ)) = -(1 / 2 * (1 / (k : ℝ))) by ring,
    Real.rpow_neg hfac_pos.le, mul_comm, ← div_eq_mul_inv]

lemma wPlus_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℝ, 0 ≤ r ∧ wPlus k 0 = -((r : ℝ) : ℂ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  refine ⟨((2 * k).factorial : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) *
    ∏ m : Fin k, (posRoot k m ^ 2) ^ (1 / (k : ℝ)), by positivity, ?_⟩
  dsimp [wPlus]
  have hterm : ∀ m : Fin k,
      rootPlus k ((0 : ℂ) ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2) =
      Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) *
        (((posRoot k m ^ 2) ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
    intro m
    have hcast : (0 : ℂ) ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2 = ((-(posRoot k m ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, rootPlus_ofReal_nonpos hk (by nlinarith [posRoot_pos k m])]
    simp
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_nat_mul, ← Complex.ofReal_prod]
  have hpi : (k : ℂ) * (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I := by
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hkc]
  rw [hpi, Complex.exp_pi_mul_I]
  push_cast; ring

/-! ### Ray angle `thetaStar`, open sector `sectorS`, and exact exponential-decay angle bounds -/

lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hne : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hcos_pos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hne]; exact div_pos hz hnorm
  have hmem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    constructor
    · by_contra hle; push Not at hle
      have hnp : Real.cos z.arg ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
    · by_contra hle; push Not at hle
      have hnp : Real.cos z.arg ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [Real.pi_pos])
      linarith
  have htan : Real.tan z.arg = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hne]
    field_simp [hnorm.ne']
  rw [← htan, Real.arctan_tan hmem.1 hmem.2]

noncomputable def thetaStar (k : ℕ) : ℝ :=
  Real.pi / 4 - Real.pi / (4 * (k : ℝ))

lemma thetaStar_pos {k : ℕ} (hk : 3 ≤ k) : 0 < thetaStar k := by
  dsimp [thetaStar]
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : Real.pi / (4 * (k : ℝ)) < Real.pi / 4 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  linarith

lemma thetaStar_lt_pi_div_four {k : ℕ} (hk : 3 ≤ k) : thetaStar k < Real.pi / 4 := by
  dsimp [thetaStar]
  have : 0 < Real.pi / (4 * (k : ℝ)) := by positivity
  linarith

lemma two_thetaStar (k : ℕ) : 2 * thetaStar k = Real.pi / 2 - Real.pi / (2 * (k : ℝ)) := by
  dsimp [thetaStar]; ring

lemma cos_two_thetaStar (k : ℕ) :
    Real.cos (2 * thetaStar k) = Real.sin (Real.pi / (2 * (k : ℝ))) := by
  rw [two_thetaStar, Real.cos_pi_div_two_sub]

lemma sin_pi_div_two_k_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < Real.sin (Real.pi / (2 * (k : ℝ))) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
  nlinarith [Real.pi_pos]

lemma sin_two_thetaStar_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < Real.sin (2 * thetaStar k) := by
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · linarith [thetaStar_pos hk]
  · linarith [thetaStar_lt_pi_div_four hk, Real.pi_pos]

/-- Open conjugation-symmetric sector `{t : ℂ | 0 < t.re ∧ |t.im| < t.re}` (`|arg t| < π/4`). -/
def sectorS : Set ℂ :=
  {t : ℂ | 0 < t.re ∧ |t.im| < t.re}

lemma isOpen_sectorS : IsOpen sectorS :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re)

lemma ofReal_mem_sectorS {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ sectorS := by
  simp [sectorS, ht]

lemma conj_mem_sectorS {t : ℂ} (ht : t ∈ sectorS) : starRingEnd ℂ t ∈ sectorS := by
  simpa [sectorS] using ht

lemma sectorS_mem_slitPlane {t : ℂ} (ht : t ∈ sectorS) : t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl ht.1)

lemma sectorS_abs_arg_lt {t : ℂ} (ht : t ∈ sectorS) : |t.arg| < Real.pi / 4 := by
  rw [arg_eq_arctan_of_re_pos ht.1]
  have h1 : |t.im / t.re| < 1 := by
    rw [abs_div, abs_of_pos ht.1, div_lt_one ht.1]; exact ht.2
  rw [abs_lt] at h1 ⊢
  constructor
  · have := Real.arctan_strictMono h1.1
    rwa [Real.arctan_neg, Real.arctan_one] at this
  · have := Real.arctan_strictMono h1.2
    rwa [Real.arctan_one] at this

noncomputable def rootK (k : ℕ) (t : ℂ) : ℂ :=
  Complex.exp (Complex.log t / (k : ℂ))

lemma rootK_pow {k : ℕ} (hk : 1 ≤ k) {t : ℂ} (ht : t ≠ 0) :
    (rootK k t) ^ k = t := by
  dsimp [rootK]
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Complex.exp_log ht]

lemma rootK_ofReal {k : ℕ} {t : ℝ} (ht : 0 < t) :
    rootK k (t : ℂ) = ((t ^ (1 / (k : ℝ)) : ℝ) : ℂ) := by
  dsimp [rootK]
  rw [← Complex.ofReal_log ht.le, show (k : ℂ) = ((k : ℝ) : ℂ) by rfl,
    ← Complex.ofReal_div, ← Complex.ofReal_exp, Real.rpow_def_of_pos ht]
  congr 2; ring

lemma rootK_conj (k : ℕ) {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    rootK k (starRingEnd ℂ t) = starRingEnd ℂ (rootK k t) := by
  dsimp [rootK]
  rw [← Complex.exp_conj, map_div₀, Complex.conj_natCast, Complex.log_conj]
  intro hpi
  have h1 := Complex.arg_eq_pi_iff.mp hpi
  rcases Complex.mem_slitPlane_iff.mp ht with hre | him
  · linarith [h1.1]
  · exact him h1.2

lemma rootK_polar {k : ℕ} (hk : 1 ≤ k) {t : ℂ} (ht : t ≠ 0) :
    rootK k t = ((‖t‖ ^ (1 / (k : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((t.arg / (k : ℝ) : ℝ) : ℂ)) := by
  dsimp [rootK]
  rw [Complex.log]
  have hsplit : ((Real.log ‖t‖ : ℂ) + (t.arg : ℂ) * Complex.I) / (k : ℂ) =
      ((Real.log ‖t‖ / (k : ℝ) : ℝ) : ℂ) + Complex.I * ((t.arg / (k : ℝ) : ℝ) : ℂ) := by
    push_cast; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℂ) ≠ 0)]
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  congr 2
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr ht)]
  ring

lemma hasDerivAt_rootK {k : ℕ} (hk : 1 ≤ k) {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (rootK k) (rootK k t / ((k : ℂ) * t)) t := by
  dsimp [rootK]
  have h1 : HasDerivAt (fun w : ℂ => Complex.log w / (k : ℂ)) (t⁻¹ / (k : ℂ)) t :=
    (Complex.hasDerivAt_log ht).div_const (k : ℂ)
  refine h1.cexp.congr_deriv ?_
  have ht0 : t ≠ 0 := Complex.slitPlane_ne_zero ht
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ht0, hk0]

lemma ray_factor_arg_bounds {k : ℕ} (hk : 3 ≤ k) (m : Fin k) {s : ℝ} (hs : 0 < s) :
    let z : ℂ := (s : ℂ) * Complex.exp (Complex.I * (thetaStar k : ℂ))
    let u : ℂ := z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2
    2 * thetaStar k < (-Complex.I * u).arg + Real.pi / 2 ∧
    (-Complex.I * u).arg + Real.pi / 2 < Real.pi ∧
    (rk k hk ^ 2 ≤ s ^ 2 * Real.sin (Real.pi / (2 * (k : ℝ))) →
      (-Complex.I * u).arg + Real.pi / 2 ≤ Real.pi / 2) := by
  intro z u
  have hz2 : z ^ 2 = ((s ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * thetaStar k : ℝ) : ℂ)) := by
    dsimp [z]
    rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
    congr 2; push_cast; ring
  have hu_re : u.re = s ^ 2 * Real.cos (2 * thetaStar k) - posRoot k m ^ 2 := by
    have h1 : u = ((s ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * thetaStar k : ℝ) : ℂ)) -
        ((posRoot k m ^ 2 : ℝ) : ℂ) := by
      dsimp [u]; rw [hz2, ← Complex.ofReal_pow]
    rw [h1, Complex.sub_re, Complex.re_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  have hu_im : u.im = s ^ 2 * Real.sin (2 * thetaStar k) := by
    have h1 : u = ((s ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * thetaStar k : ℝ) : ℂ)) -
        ((posRoot k m ^ 2 : ℝ) : ℂ) := by
      dsimp [u]; rw [hz2, ← Complex.ofReal_pow]
    rw [h1, Complex.sub_im, Complex.im_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero]
  have hv_re : (-Complex.I * u).re = s ^ 2 * Real.sin (2 * thetaStar k) := by
    simp [hu_im]
  have hv_im : (-Complex.I * u).im = posRoot k m ^ 2 - s ^ 2 * Real.cos (2 * thetaStar k) := by
    simp [hu_re]
  have hv_re_pos : 0 < (-Complex.I * u).re := by
    rw [hv_re]; exact mul_pos (sq_pos_of_pos hs) (sin_two_thetaStar_pos hk)
  have harg_eq : (-Complex.I * u).arg = Real.arctan ((-Complex.I * u).im / (-Complex.I * u).re) :=
    arg_eq_arctan_of_re_pos hv_re_pos
  have hlow : 2 * thetaStar k - Real.pi / 2 < (-Complex.I * u).arg := by
    rw [harg_eq]
    have htan : Real.tan (2 * thetaStar k - Real.pi / 2) =
        -(Real.cos (2 * thetaStar k) / Real.sin (2 * thetaStar k)) := by
      rw [show 2 * thetaStar k - Real.pi / 2 = -(Real.pi / 2 - 2 * thetaStar k) by ring,
        Real.tan_neg, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    have hlt_ratio : -(Real.cos (2 * thetaStar k) / Real.sin (2 * thetaStar k)) <
        (-Complex.I * u).im / (-Complex.I * u).re := by
      rw [hv_re, hv_im]
      have hden : 0 < s ^ 2 * Real.sin (2 * thetaStar k) :=
        mul_pos (sq_pos_of_pos hs) (sin_two_thetaStar_pos hk)
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
      have hpm : 0 < posRoot k m ^ 2 := sq_pos_of_pos (posRoot_pos k m)
      rw [← neg_div, div_lt_div_iff₀ (sin_two_thetaStar_pos hk) hden]
      nlinarith [sin_two_thetaStar_pos hk]
    have hmem : 2 * thetaStar k - Real.pi / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · linarith [thetaStar_pos hk]
      · linarith [thetaStar_lt_pi_div_four hk, Real.pi_pos]
    calc 2 * thetaStar k - Real.pi / 2
        = Real.arctan (Real.tan (2 * thetaStar k - Real.pi / 2)) :=
          (Real.arctan_tan hmem.1 hmem.2).symm
      _ = Real.arctan (-(Real.cos (2 * thetaStar k) / Real.sin (2 * thetaStar k))) := by rw [htan]
      _ < Real.arctan ((-Complex.I * u).im / (-Complex.I * u).re) :=
          Real.arctan_strictMono hlt_ratio
  have hhigh : (-Complex.I * u).arg < Real.pi / 2 := by
    rw [harg_eq]; exact Real.arctan_lt_pi_div_two _
  refine ⟨by linarith, by linarith, fun hbig => ?_⟩
  rw [harg_eq]
  have him_np : (-Complex.I * u).im ≤ 0 := by
    rw [hv_im, cos_two_thetaStar]
    have hmle : posRoot k m ^ 2 ≤ rk k hk ^ 2 :=
      pow_le_pow_left₀ (posRoot_pos k m).le (posRoot_le_rk hk m) 2
    linarith
  have hdiv_np : (-Complex.I * u).im / (-Complex.I * u).re ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg him_np hv_re_pos.le
  have hle0 : Real.arctan ((-Complex.I * u).im / (-Complex.I * u).re) ≤ 0 := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone hdiv_np
  linarith

/-- Polar form of `wPlus k (s * exp(I * thetaStar k))` for `s > 0`. -/
lemma wPlus_ray_polar {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 0 < s) :
    let z : ℂ := (s : ℂ) * Complex.exp (Complex.I * (thetaStar k : ℂ))
    ∃ R Θ : ℝ, 0 ≤ R ∧ 2 * thetaStar k < Θ ∧ Θ < Real.pi ∧
      (rk k hk ^ 2 ≤ s ^ 2 * Real.sin (Real.pi / (2 * (k : ℝ))) → Θ ≤ Real.pi / 2) ∧
      wPlus k z = (R : ℂ) * Complex.exp (Complex.I * (Θ : ℂ)) := by
  intro z
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hne : ∀ m : Fin k, z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2 ≠ 0 := by
    intro m h0
    have him := congrArg Complex.im h0
    rw [Complex.zero_im] at him
    have hz2 : z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2 =
        ((s ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * thetaStar k : ℝ) : ℂ)) -
        ((posRoot k m ^ 2 : ℝ) : ℂ) := by
      dsimp [z]; rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow, Complex.ofReal_pow]
      congr 3; push_cast; ring
    rw [hz2, Complex.sub_im, Complex.im_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero] at him
    have hpos : 0 < s ^ 2 * Real.sin (2 * thetaStar k) :=
      mul_pos (sq_pos_of_pos hs) (sin_two_thetaStar_pos hk)
    linarith
  let θm : Fin k → ℝ := fun m => (-Complex.I * (z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2)).arg + Real.pi / 2
  refine ⟨((2 * k).factorial : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) *
      ∏ m : Fin k, ‖z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2‖ ^ (1 / (k : ℝ)),
    (∑ m : Fin k, θm m) / (k : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  · rw [lt_div_iff₀ hkpos]
    calc 2 * thetaStar k * (k : ℝ) = ∑ _m : Fin k, (2 * thetaStar k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ < ∑ m : Fin k, θm m := Finset.sum_lt_sum_of_nonempty
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun m _ => (ray_factor_arg_bounds hk m hs).1)
  · rw [div_lt_iff₀ hkpos]
    calc ∑ m : Fin k, θm m < ∑ _m : Fin k, Real.pi := Finset.sum_lt_sum_of_nonempty
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun m _ => (ray_factor_arg_bounds hk m hs).2.1)
      _ = Real.pi * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · intro hbig
    rw [div_le_iff₀ hkpos]
    calc ∑ m : Fin k, θm m ≤ ∑ _m : Fin k, (Real.pi / 2) :=
          Finset.sum_le_sum fun m _ => (ray_factor_arg_bounds hk m hs).2.2 hbig
      _ = Real.pi / 2 * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · dsimp [wPlus]
    have hfac : ∀ m : Fin k,
        rootPlus k (z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2) =
        ((‖z ^ 2 - ((posRoot k m : ℝ) : ℂ) ^ 2‖ ^ (1 / (k : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θm m / (k : ℝ) : ℝ) : ℂ)) := fun m =>
      rootPlus_polar (by omega) (hne m)
    simp_rw [hfac, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum,
      ← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.sum_div]
    push_cast; ring

lemma ray_re_le_zero_of_real_pos {k : ℕ} (hk : 3 ≤ k) {j : Fin k}
    (hj : 2 * (2 * j.val + 1) ≤ k) {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : 0 ≤ s) :
    (alpha k j * rootK k (t : ℂ) *
      wPlus k ((s : ℂ) * Complex.exp (Complex.I * (thetaStar k : ℂ)))).re ≤ 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hphi_low : Real.pi / (k : ℝ) ≤ phi k j := by
    dsimp [phi]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) j.val, Real.pi_pos]) hkpos.le
  have hphi_high : phi k j ≤ Real.pi / 2 := by
    dsimp [phi]
    have h1 : 2 * (2 * (j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hj
    rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  rcases hs.eq_or_lt with rfl | hspos
  · simp only [Complex.ofReal_zero, zero_mul]
    obtain ⟨r, hr0, hw0⟩ := wPlus_zero (by omega : 1 ≤ k)
    rw [rootK_ofReal ht, hw0]
    have hre : (alpha k j * ((t ^ (1 / (k : ℝ)) : ℝ) : ℂ) * -((r : ℝ) : ℂ)).re =
        -(t ^ (1 / (k : ℝ)) * r) * Real.cos (phi k j) := by
      have h1 : alpha k j * ((t ^ (1 / (k : ℝ)) : ℝ) : ℂ) * -((r : ℝ) : ℂ) =
          ((-(t ^ (1 / (k : ℝ)) * r) : ℝ) : ℂ) * alpha k j := by push_cast; ring
      rw [h1, Complex.re_ofReal_mul]
      dsimp [alpha]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    have hphi_pos : 0 < Real.pi / (k : ℝ) := by positivity
    have hcos : 0 ≤ Real.cos (phi k j) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hphi_high⟩
    have htr : 0 ≤ t ^ (1 / (k : ℝ)) * r := mul_nonneg (Real.rpow_nonneg ht.le _) hr0
    nlinarith
  · obtain ⟨R, Θ, hR0, hΘ1, hΘ2, _, hw⟩ := wPlus_ray_polar hk hspos
    rw [rootK_ofReal ht, hw]
    have hmul : alpha k j * ((t ^ (1 / (k : ℝ)) : ℝ) : ℂ) *
        ((R : ℂ) * Complex.exp (Complex.I * (Θ : ℂ))) =
        (((t ^ (1 / (k : ℝ)) * R : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((phi k j + Θ : ℝ) : ℂ)) := by
      dsimp [alpha]; rw [Complex.ofReal_add, mul_add, Complex.exp_add]; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.rpow_nonneg ht.le _) hR0) ?_
    have hlow : Real.pi / 2 ≤ phi k j + Θ := by
      rw [two_thetaStar] at hΘ1
      have hhalf : Real.pi / (2 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 2 := by ring
      have hpos : 0 < Real.pi / (k : ℝ) := by positivity
      linarith
    have hhigh : phi k j + Θ ≤ Real.pi + Real.pi / 2 := by linarith
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hlow hhigh

lemma ray_re_le_zero_of_sectorS_large {k : ℕ} (hk : 3 ≤ k) {j : Fin k}
    (hj : 2 * (2 * j.val + 1) ≤ k) {t : ℂ} (ht : t ∈ sectorS) {s : ℝ} (hs : 0 < s)
    (hbig : rk k hk ^ 2 ≤ s ^ 2 * Real.sin (Real.pi / (2 * (k : ℝ)))) :
    (alpha k j * rootK k t *
      wPlus k ((s : ℂ) * Complex.exp (Complex.I * (thetaStar k : ℂ)))).re ≤ 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have htne : t ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane ht)
  obtain ⟨R, Θ, hR0, hΘ1, _, hΘ3, hw⟩ := wPlus_ray_polar hk hs
  rw [rootK_polar (by omega) htne, hw]
  have hmul : alpha k j * (((‖t‖ ^ (1 / (k : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((t.arg / (k : ℝ) : ℝ) : ℂ))) *
      ((R : ℂ) * Complex.exp (Complex.I * (Θ : ℂ))) =
      (((‖t‖ ^ (1 / (k : ℝ)) * R : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((phi k j + t.arg / (k : ℝ) + Θ : ℝ) : ℂ)) := by
    dsimp [alpha]; rw [Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add,
      Complex.exp_add, Complex.exp_add]; push_cast; ring
  rw [hmul, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hR0) ?_
  have hphi_low : Real.pi / (k : ℝ) ≤ phi k j := by
    dsimp [phi]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) j.val, Real.pi_pos]) hkpos.le
  have hphi_high : phi k j ≤ Real.pi / 2 := by
    dsimp [phi]
    have h1 : 2 * (2 * (j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hj
    rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have harg := abs_lt.mp (sectorS_abs_arg_lt ht)
  have harg_low : -(Real.pi / (4 * (k : ℝ))) < t.arg / (k : ℝ) := by
    rw [lt_div_iff₀ hkpos]; have : -(Real.pi / (4 * (k : ℝ))) * (k : ℝ) = -(Real.pi / 4) := by
      field_simp [hkpos.ne']
    linarith
  have harg_high : t.arg / (k : ℝ) < Real.pi / (4 * (k : ℝ)) := by
    rw [div_lt_iff₀ hkpos]; have : Real.pi / (4 * (k : ℝ)) * (k : ℝ) = Real.pi / 4 := by
      field_simp [hkpos.ne']
    linarith
  have hΘ_half : Θ ≤ Real.pi / 2 := hΘ3 hbig
  have hlow : Real.pi / 2 ≤ phi k j + t.arg / (k : ℝ) + Θ := by
    rw [two_thetaStar] at hΘ1
    have h4 : Real.pi / (4 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 4 := by ring
    have h2 : Real.pi / (2 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 2 := by ring
    have hpos : 0 < Real.pi / (k : ℝ) := by positivity
    linarith
  have hhigh : phi k j + t.arg / (k : ℝ) + Θ ≤ Real.pi + Real.pi / 2 := by
    have h1 : Real.pi / (4 * (k : ℝ)) ≤ Real.pi / 2 := by
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ?_
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    linarith
  exact Real.cos_nonpos_of_pi_div_two_le_of_le hlow hhigh

lemma real_ray_re_le_zero_of_sectorS {k : ℕ} (hk : 3 ≤ k) {j : Fin k}
    (hj1 : k < 2 * (2 * j.val + 1)) (hj2 : 2 * (2 * j.val + 1) < 3 * k)
    {t : ℂ} (ht : t ∈ sectorS) {x : ℝ} (hx : rk k hk ≤ x) :
    (alpha k j * rootK k t * wPlus k (x : ℂ)).re ≤ 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have htne : t ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane ht)
  rw [rootK_polar (by omega) htne, wPlus_ofReal_ge_rk hk hx]
  have hHnn : 0 ≤ OMA.S_mo_507347.H (2 * k) x := by
    rw [H_eq_he_div]; exact div_nonneg (he_nonneg_of_ge_rk hk hx) (Real.sqrt_nonneg _)
  have hmul : alpha k j * (((‖t‖ ^ (1 / (k : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((t.arg / (k : ℝ) : ℝ) : ℂ))) *
      (((OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) : ℝ) : ℂ) =
      (((‖t‖ ^ (1 / (k : ℝ)) * (OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((phi k j + t.arg / (k : ℝ) : ℝ) : ℂ)) := by
    dsimp [alpha]; rw [Complex.ofReal_add, mul_add, Complex.exp_add]; push_cast; ring
  rw [hmul, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hHnn _)) ?_
  have hphi_low : Real.pi / 2 + Real.pi / (2 * (k : ℝ)) ≤ phi k j := by
    dsimp [phi]
    have h1 : (k : ℝ) + 1 ≤ 2 * (2 * (j : ℝ) + 1) := by exact_mod_cast (show k + 1 ≤ 2 * (2 * j.val + 1) by omega)
    have h2 : Real.pi / 2 + Real.pi / (2 * (k : ℝ)) = ((k : ℝ) + 1) * Real.pi / (2 * (k : ℝ)) := by
      field_simp [hkpos.ne']
    rw [h2, div_le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ)) hkpos]
    have hpk : 0 < Real.pi * (k : ℝ) := mul_pos Real.pi_pos hkpos
    nlinarith
  have hphi_high : phi k j ≤ 3 * Real.pi / 2 - Real.pi / (2 * (k : ℝ)) := by
    dsimp [phi]
    have h1 : 2 * (2 * (j : ℝ) + 1) ≤ 3 * (k : ℝ) - 1 := by
      have : 2 * (2 * j.val + 1) + 1 ≤ 3 * k := by omega
      have : 2 * (2 * (j : ℝ) + 1) + 1 ≤ 3 * (k : ℝ) := by exact_mod_cast this
      linarith
    have h2 : 3 * Real.pi / 2 - Real.pi / (2 * (k : ℝ)) = (3 * (k : ℝ) - 1) * Real.pi / (2 * (k : ℝ)) := by
      field_simp [hkpos.ne']
    rw [h2, div_le_div_iff₀ hkpos (by positivity : 0 < 2 * (k : ℝ))]
    have hpk : 0 < Real.pi * (k : ℝ) := mul_pos Real.pi_pos hkpos
    nlinarith
  have harg := abs_lt.mp (sectorS_abs_arg_lt ht)
  have harg_low : -(Real.pi / (4 * (k : ℝ))) < t.arg / (k : ℝ) := by
    rw [lt_div_iff₀ hkpos]; have : -(Real.pi / (4 * (k : ℝ))) * (k : ℝ) = -(Real.pi / 4) := by
      field_simp [hkpos.ne']
    linarith
  have harg_high : t.arg / (k : ℝ) < Real.pi / (4 * (k : ℝ)) := by
    rw [div_lt_iff₀ hkpos]; have : Real.pi / (4 * (k : ℝ)) * (k : ℝ) = Real.pi / 4 := by
      field_simp [hkpos.ne']
    linarith
  have h4 : Real.pi / (4 * (k : ℝ)) = (Real.pi / (2 * (k : ℝ))) / 2 := by ring
  have hpos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

/-! ### Section 3: Holomorphic contour continuation A_C on sectorS and real-analytic A_R -/

lemma abs_pow_mul_exp_neg_sq_le {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    |x| ^ n * Real.exp (-a * x ^ 2) ≤
      (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * x ^ 2) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have h1 : |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
    by_cases hx : |x| ≤ 1
    · linarith [pow_le_one₀ (abs_nonneg x) hx (n := n), pow_nonneg (sq_nonneg x) n]
    · push Not at hx
      have hsq : |x| ^ n ≤ (|x| ^ 2) ^ n := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hx.le (by omega)
      rw [sq_abs] at hsq; linarith
  have h2 : (x ^ 2) ^ n ≤ (a / 2)⁻¹ ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2) := by
    have hexp := Real.pow_div_factorial_le_exp ((a / 2) * x ^ 2) (by positivity) n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac, mul_pow] at hexp
    have hinv : (x ^ 2) ^ n = (a / 2)⁻¹ ^ n * ((a / 2) ^ n * (x ^ 2) ^ n) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha2.ne', one_pow, one_mul]
    rw [hinv]
    calc (a / 2)⁻¹ ^ n * ((a / 2) ^ n * (x ^ 2) ^ n)
        ≤ (a / 2)⁻¹ ^ n * (Real.exp ((a / 2) * x ^ 2) * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (a / 2)⁻¹ ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2) := by ring
  have he1 : (1 : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) := Real.one_le_exp (by positivity)
  have h3 : |x| ^ n ≤ (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp ((a / 2) * x ^ 2) := by
    nlinarith
  calc |x| ^ n * Real.exp (-a * x ^ 2)
      ≤ ((1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp ((a / 2) * x ^ 2)) *
          Real.exp (-a * x ^ 2) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * x ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrable_abs_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) volume := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul
      (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ))) ?_ ?_
  · exact ((continuous_abs.pow n).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) n) (Real.exp_pos _).le)]
    exact abs_pow_mul_exp_neg_sq_le ha n x

lemma integrable_one_add_sq_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => (1 + x ^ 2) * Real.exp (-a * x ^ 2)) volume := by
  have h0 := integrable_exp_neg_mul_sq ha
  have h2 := integrable_abs_pow_mul_exp_neg_sq ha 2
  refine (h0.add h2).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, sq_abs]; ring

lemma differentiableAt_conj_comp_conj {f : ℂ → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ t)) :
    DifferentiableAt ℂ (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) t := by
  have hf' : HasDerivAt f (deriv f (starRingEnd ℂ t)) (starRingEnd ℂ t) := hf.hasDerivAt
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv f (starRingEnd ℂ t))) ?_
  rw [hasDerivAt_iff_tendsto] at hf' ⊢
  have hcont : Tendsto (starRingEnd ℂ) (nhds t) (nhds (starRingEnd ℂ t)) :=
    Complex.conjCLE.continuous.continuousAt
  refine (hf'.comp hcont).congr fun w => ?_
  simp only [Function.comp_apply, smul_eq_mul]
  have h1 : ‖starRingEnd ℂ w - starRingEnd ℂ t‖ = ‖w - t‖ := by
    rw [← map_sub, Complex.norm_conj]
  have h2 : ‖f (starRingEnd ℂ w) - f (starRingEnd ℂ t) -
        (starRingEnd ℂ w - starRingEnd ℂ t) * deriv f (starRingEnd ℂ t)‖ =
      ‖starRingEnd ℂ (f (starRingEnd ℂ w)) - starRingEnd ℂ (f (starRingEnd ℂ t)) -
        (w - t) * starRingEnd ℂ (deriv f (starRingEnd ℂ t))‖ := by
    rw [← Complex.norm_conj (f (starRingEnd ℂ w) - f (starRingEnd ℂ t) -
      (starRingEnd ℂ w - starRingEnd ℂ t) * deriv f (starRingEnd ℂ t))]
    simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [h1, h2]

noncomputable def gRay (k : ℕ) (j : Fin k) (t z : ℂ) : ℂ :=
  Complex.exp (alpha k j * rootK k t * wPlus k z - z ^ 2 / 2)

noncomputable def A_mid (k : ℕ) (hk : 3 ≤ k) (t : ℂ) : ℂ :=
  (2 / (Real.sqrt (2 * Real.pi) : ℂ)) *
    ∫ x in (0 : ℝ)..(rk k hk), E_k k (-t * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))

noncomputable def J_A_ray (k : ℕ) (j : Fin k) (t : ℂ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ),
    gRay k j t ((s : ℂ) * Complex.exp (Complex.I * (thetaStar k : ℂ))) *
      Complex.exp (Complex.I * (thetaStar k : ℂ))

noncomputable def J_A_seg (k : ℕ) (hk : 3 ≤ k) (j : Fin k) (t : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..(rk k hk), gRay k j t (x : ℂ)

noncomputable def J_A (k : ℕ) (hk : 3 ≤ k) (j : Fin k) (t : ℂ) : ℂ :=
  J_A_ray k j t - J_A_seg k hk j t

noncomputable def J_B (k : ℕ) (hk : 3 ≤ k) (j : Fin k) (t : ℂ) : ℂ :=
  ∫ x in Set.Ioi (rk k hk), gRay k j t (x : ℂ)

noncomputable def J_term (k : ℕ) (hk : 3 ≤ k) (j : Fin k) (t : ℂ) : ℂ :=
  if 2 * (2 * j.val + 1) ≤ k then J_A k hk j t
  else if 2 * (2 * j.val + 1) < 3 * k then J_B k hk j t
  else starRingEnd ℂ (J_A k hk (Fin.rev j) (starRingEnd ℂ t))

noncomputable def A_C (k : ℕ) (hk : 3 ≤ k) (t : ℂ) : ℂ :=
  A_mid k hk t +
    (2 / ((k : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) * ∑ j : Fin k, J_term k hk j t

noncomputable def A_R (k : ℕ) (hk : 3 ≤ k) (t : ℝ) : ℝ :=
  (A_C k hk (t : ℂ)).re

lemma sectorS_ball_subset {t₀ : ℂ} (ht₀ : t₀ ∈ sectorS) :
    let δ := (t₀.re - |t₀.im|) / 4
    0 < δ ∧ Metric.ball t₀ δ ⊆ sectorS ∧
      ∀ t ∈ Metric.ball t₀ δ, t₀.re / 2 ≤ ‖t‖ ∧ ‖t‖ ≤ ‖t₀‖ + δ := by
  intro δ
  have hδ : 0 < δ := by dsimp [δ]; linarith [ht₀.2]
  have hδ_re : δ ≤ t₀.re / 4 := by dsimp [δ]; linarith [abs_nonneg t₀.im]
  refine ⟨hδ, fun t ht => ?_, fun t ht => ?_⟩
  · have hdist : ‖t - t₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using ht
    have hre : |t.re - t₀.re| < δ :=
      lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (t - t₀)) hdist
    have him : |t.im - t₀.im| < δ :=
      lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (t - t₀)) hdist
    have hre_gt : t₀.re - δ < t.re := by linarith [(abs_lt.mp hre).1]
    have him_lt : |t.im| < |t₀.im| + δ := by
      have := abs_sub_abs_le_abs_sub t.im t₀.im
      linarith
    exact ⟨by linarith, by dsimp [δ] at *; linarith⟩
  · have hdist : ‖t - t₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using ht
    have hre : |t.re - t₀.re| < δ :=
      lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (t - t₀)) hdist
    have hre_gt : t₀.re / 2 ≤ t.re := by linarith [(abs_lt.mp hre).1]
    constructor
    · exact hre_gt.trans (Complex.re_le_norm t)
    · have := norm_sub_norm_le t t₀
      linarith

lemma H_C_continuous (k : ℕ) : Continuous (H_C k) := by
  unfold H_C
  exact ((He (2 * k)).map (algebraMap ℝ ℂ)).continuous.div_const _

lemma A_mid_differentiable {k : ℕ} (hk : 3 ≤ k) : Differentiable ℂ (A_mid k hk) := by
  intro t₀
  unfold A_mid
  refine DifferentiableAt.const_mul ?_ _
  let F : ℂ → ℝ → ℂ := fun t x =>
    E_k k (-t * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))
  let F' : ℂ → ℝ → ℂ := fun t x =>
    (deriv (E_k k) (-t * H_C k (x : ℂ)) * (-H_C k (x : ℂ))) * Complex.exp (-((x : ℂ) ^ 2 / 2))
  have hEk_diff := E_k_differentiable (by omega : 1 ≤ k)
  have hd_cont : Continuous (deriv (E_k k)) :=
    continuousOn_univ.mp (hEk_diff.differentiableOn.deriv isOpen_univ).continuousOn
  have hH_cont : Continuous (fun x : ℝ => H_C k (x : ℂ)) :=
    (H_C_continuous k).comp Complex.continuous_ofReal
  have hF_cont : Continuous (fun p : ℂ × ℝ => F p.1 p.2) := by
    dsimp [F]
    exact (hEk_diff.continuous.comp ((continuous_fst.neg).mul (hH_cont.comp continuous_snd))).mul
      (Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.comp continuous_snd).pow 2).div_const 2).neg))
  have hF'_cont : Continuous (fun p : ℂ × ℝ => F' p.1 p.2) := by
    dsimp [F']
    exact ((hd_cont.comp ((continuous_fst.neg).mul (hH_cont.comp continuous_snd))).mul
      (hH_cont.comp continuous_snd).neg).mul
      (Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.comp continuous_snd).pow 2).div_const 2).neg))
  have hcomp : IsCompact (Metric.closedBall t₀ 1 ×ˢ Set.uIcc (0 : ℝ) (rk k hk)) :=
    (isCompact_closedBall t₀ 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := rk k hk)
    (s := Metric.ball t₀ 1) (x₀ := t₀) (F := F) (F' := F') (bound := fun _ => max M 0)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x hx t ht =>
      le_trans (hM (t, x) ⟨Metric.ball_subset_closedBall ht, Set.uIoc_subset_uIcc hx⟩)
        (le_max_left _ _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ t _ => by
      dsimp [F, F']
      have hlin : HasDerivAt (fun w : ℂ => -w * H_C k (x : ℂ)) (-H_C k (x : ℂ)) t := by
        simpa using (hasDerivAt_id t).neg.mul_const (H_C k (x : ℂ))
      exact ((hEk_diff _).hasDerivAt.comp t hlin).mul_const _)
  exact hdiff.2.differentiableAt

lemma J_A_seg_differentiableOn {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    DifferentiableOn ℂ (J_A_seg k hk j) sectorS := by
  intro t₀ ht₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨hδ, hsub, hnorm⟩ := sectorS_ball_subset ht₀
  set δ := (t₀.re - |t₀.im|) / 4
  unfold J_A_seg
  let F : ℂ → ℝ → ℂ := fun t x => gRay k j t (x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun t x =>
    gRay k j t (x : ℂ) * (alpha k j * (rootK k t / ((k : ℂ) * t)) * wPlus k (x : ℂ))
  have hw_cont : ContinuousOn (fun x : ℝ => wPlus k (x : ℂ)) (Set.Ici 0) :=
    (wPlus_continuousOn_Q1 (by omega)).comp Complex.continuous_ofReal.continuousOn fun x hx => by
      simp [Set.mem_Ici.mp hx]
  have hF_contOn : ∀ t ∈ Metric.ball t₀ δ, ContinuousOn (F t) (Set.uIcc 0 (rk k hk)) := by
    intro t _
    rw [Set.uIcc_of_le (rk_pos hk).le]
    dsimp [F, gRay]
    exact Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (hw_cont.mono fun _ hx => hx.1)).sub
        (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))
  have hF'_contOn : ContinuousOn (F' t₀) (Set.uIcc 0 (rk k hk)) := by
    rw [Set.uIcc_of_le (rk_pos hk).le]
    dsimp [F']
    have h1 := hF_contOn t₀ (Metric.mem_ball_self hδ)
    rw [Set.uIcc_of_le (rk_pos hk).le] at h1
    exact h1.mul (continuousOn_const.mul (hw_cont.mono fun _ hx => hx.1))
  let R_t : ℝ := (‖t₀‖ + δ) ^ (1 / (k : ℝ))
  let D_t : ℝ := R_t / ((k : ℝ) * (t₀.re / 2))
  let C_w : ℝ := (1 + rk k hk ^ 2) * (1 + rk k hk ^ 2)
  let B : ℝ := Real.exp (R_t * C_w) * (D_t * C_w)
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := rk k hk)
    (s := Metric.ball t₀ δ) (x₀ := t₀) (F := F) (F' := F') (bound := fun _ => B)
    (Metric.ball_mem_nhds t₀ hδ)
    (by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
      exact ((hF_contOn t ht).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hF_contOn t₀ (Metric.mem_ball_self hδ)).intervalIntegrable)
    ((hF'_contOn.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun x hx t ht => by
      have hxIcc : x ∈ Set.Icc (0 : ℝ) (rk k hk) := by
        simpa [Set.uIcc_of_le (rk_pos hk).le] using Set.uIoc_subset_uIcc hx
      have ht_mem : t ∈ sectorS := hsub ht
      have htne : t ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane ht_mem)
      have htn := hnorm t ht
      have hrK : ‖rootK k t‖ ≤ R_t := by
        rw [rootK_polar (by omega) htne, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Real.rpow_le_rpow (norm_nonneg _) htn.2 (by positivity)
      have hderivK : ‖rootK k t / ((k : ℂ) * t)‖ ≤ D_t := by
        rw [norm_div, norm_mul, Complex.norm_natCast]
        have hden : (k : ℝ) * (t₀.re / 2) ≤ (k : ℝ) * ‖t‖ :=
          mul_le_mul_of_nonneg_left htn.1 (by positivity)
        have hpos : 0 < (k : ℝ) * (t₀.re / 2) := mul_pos (by positivity) (half_pos ht₀.1)
        exact div_le_div₀ (by dsimp [R_t]; positivity) hrK hpos hden
      have hw_le : ‖wPlus k (x : ℂ)‖ ≤ C_w := by
        have h1 := norm_wPlus_le_poly hk (x : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hxIcc.1] at h1
        have hx2 : x ^ 2 ≤ rk k hk ^ 2 := pow_le_pow_left₀ hxIcc.1 hxIcc.2 2
        dsimp [C_w]; nlinarith [sq_nonneg (rk k hk)]
      have hg_le : ‖gRay k j t (x : ℂ)‖ ≤ Real.exp (R_t * C_w) := by
        dsimp [gRay]; rw [Complex.norm_exp, Complex.sub_re]
        have h1 : (alpha k j * rootK k t * wPlus k (x : ℂ)).re ≤ R_t * C_w := by
          calc (alpha k j * rootK k t * wPlus k (x : ℂ)).re
              ≤ ‖alpha k j * rootK k t * wPlus k (x : ℂ)‖ := Complex.re_le_norm _
            _ = ‖rootK k t‖ * ‖wPlus k (x : ℂ)‖ := by rw [norm_mul, norm_mul, norm_alpha, one_mul]
            _ ≤ R_t * C_w := mul_le_mul hrK hw_le (norm_nonneg _) (by dsimp [R_t]; positivity)
        have h2 : 0 ≤ (((x : ℂ) ^ 2 / 2)).re := by
          rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div,
            Complex.ofReal_re]
          positivity
        exact Real.exp_le_exp.mpr (by linarith)
      dsimp [F', B]
      rw [norm_mul, norm_mul, norm_mul, norm_alpha, one_mul]
      have hDt0 : 0 ≤ D_t := div_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg t₀]) _)
        (mul_nonneg (by positivity) (half_pos ht₀.1).le)
      exact mul_le_mul hg_le (mul_le_mul hderivK hw_le (norm_nonneg _) hDt0)
        (by positivity) (Real.exp_pos _).le)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ t ht => by
      dsimp [F, F', gRay]
      have h1 := (((hasDerivAt_rootK (k := k) (by omega) (sectorS_mem_slitPlane (hsub ht))).const_mul (alpha k j)).mul_const
        (wPlus k (x : ℂ))).sub_const ((x : ℂ) ^ 2 / 2)
      exact h1.cexp)
  exact hdiff.2.differentiableAt

lemma J_A_ray_differentiableOn {k : ℕ} (hk : 3 ≤ k) {j : Fin k}
    (hj : 2 * (2 * j.val + 1) ≤ k) :
    DifferentiableOn ℂ (J_A_ray k j) sectorS := by
  intro t₀ ht₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨hδ, hsub, hnorm⟩ := sectorS_ball_subset ht₀
  set δ := (t₀.re - |t₀.im|) / 4
  set eθ : ℂ := Complex.exp (Complex.I * (thetaStar k : ℂ))
  have heθ_norm : ‖eθ‖ = 1 := by
    dsimp [eθ]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  set a : ℝ := Real.sin (Real.pi / (2 * (k : ℝ))) / 2
  have ha_pos : 0 < a := half_pos (sin_pi_div_two_k_pos hk)
  have hz_sq_re : ∀ s : ℝ, (((s : ℂ) * eθ) ^ 2 / 2).re = a * s ^ 2 := by
    intro s
    have h1 : ((s : ℂ) * eθ) ^ 2 / 2 =
        ((s ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * thetaStar k : ℝ) : ℂ)) := by
      dsimp [eθ]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring
    rw [h1, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      cos_two_thetaStar]
    dsimp [a]; ring
  unfold J_A_ray
  let F : ℂ → ℝ → ℂ := fun t s => gRay k j t ((s : ℂ) * eθ) * eθ
  let F' : ℂ → ℝ → ℂ := fun t s =>
    (gRay k j t ((s : ℂ) * eθ) *
      (alpha k j * (rootK k t / ((k : ℂ) * t)) * wPlus k ((s : ℂ) * eθ))) * eθ
  have hw_cont : ContinuousOn (fun s : ℝ => wPlus k ((s : ℂ) * eθ)) (Set.Ioi 0) := by
    refine (wPlus_continuousOn_Q1 (by omega)).comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn fun s hs => ?_
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    change 0 ≤ ((s : ℂ) * eθ).re ∧ 0 ≤ ((s : ℂ) * eθ).im
    dsimp [eθ]; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨mul_nonneg hs0 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [thetaStar_pos hk, Real.pi_pos],
        by linarith [thetaStar_lt_pi_div_four hk, Real.pi_pos]⟩),
      mul_nonneg hs0 (Real.sin_nonneg_of_nonneg_of_le_pi (thetaStar_pos hk).le
        (by linarith [thetaStar_lt_pi_div_four hk, Real.pi_pos]))⟩
  let R_t : ℝ := (‖t₀‖ + δ) ^ (1 / (k : ℝ))
  let D_t : ℝ := R_t / ((k : ℝ) * (t₀.re / 2))
  let S₀ : ℝ := rk k hk / Real.sqrt (Real.sin (Real.pi / (2 * (k : ℝ))))
  let E_max : ℝ := Real.exp (R_t * ((1 + rk k hk ^ 2) * (1 + S₀ ^ 2)))
  let B_c : ℝ := E_max * D_t * (1 + rk k hk ^ 2)
  let bound : ℝ → ℝ := fun s => B_c * ((1 + s ^ 2) * Real.exp (-a * s ^ 2))
  have hg_bound : ∀ t ∈ Metric.ball t₀ δ, ∀ s ∈ Set.Ioi (0 : ℝ),
      ‖gRay k j t ((s : ℂ) * eθ)‖ ≤ E_max * Real.exp (-a * s ^ 2) := by
    intro t ht s hs
    have hspos : 0 < s := Set.mem_Ioi.mp hs
    have ht_mem : t ∈ sectorS := hsub ht
    have htne : t ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane ht_mem)
    have htn := hnorm t ht
    have hrK : ‖rootK k t‖ ≤ R_t := by
      rw [rootK_polar (by omega) htne, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact Real.rpow_le_rpow (norm_nonneg _) htn.2 (by positivity)
    dsimp [gRay]; rw [Complex.norm_exp, Complex.sub_re, hz_sq_re]
    by_cases hbig : rk k hk ^ 2 ≤ s ^ 2 * Real.sin (Real.pi / (2 * (k : ℝ)))
    · have hle0 := ray_re_le_zero_of_sectorS_large hk hj ht_mem hspos hbig
      have h1le : (1 : ℝ) ≤ E_max := Real.one_le_exp (by dsimp [R_t]; positivity)
      calc Real.exp ((alpha k j * rootK k t * wPlus k ((s : ℂ) * eθ)).re - a * s ^ 2)
          ≤ Real.exp (0 - a * s ^ 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 * Real.exp (-a * s ^ 2) := by ring_nf
        _ ≤ E_max * Real.exp (-a * s ^ 2) := mul_le_mul_of_nonneg_right h1le (Real.exp_pos _).le
    · push Not at hbig
      have hs2_le : s ^ 2 ≤ S₀ ^ 2 := by
        dsimp [S₀]
        rw [div_pow, Real.sq_sqrt (sin_pi_div_two_k_pos hk).le, le_div_iff₀ (sin_pi_div_two_k_pos hk)]
        exact hbig.le
      have hw_le : ‖wPlus k ((s : ℂ) * eθ)‖ ≤ (1 + rk k hk ^ 2) * (1 + S₀ ^ 2) := by
        have h1 := norm_wPlus_le_poly hk ((s : ℂ) * eθ)
        rw [norm_mul, heθ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hspos.le] at h1
        nlinarith [sq_nonneg (rk k hk)]
      have hre_le : (alpha k j * rootK k t * wPlus k ((s : ℂ) * eθ)).re ≤
          R_t * ((1 + rk k hk ^ 2) * (1 + S₀ ^ 2)) := by
        calc _ ≤ ‖alpha k j * rootK k t * wPlus k ((s : ℂ) * eθ)‖ := Complex.re_le_norm _
          _ = ‖rootK k t‖ * ‖wPlus k ((s : ℂ) * eθ)‖ := by rw [norm_mul, norm_mul, norm_alpha, one_mul]
          _ ≤ R_t * ((1 + rk k hk ^ 2) * (1 + S₀ ^ 2)) :=
              mul_le_mul hrK hw_le (norm_nonneg _) (by dsimp [R_t]; positivity)
      dsimp [E_max]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi 0)) := fun t => by
    have hcont : ContinuousOn (F t) (Set.Ioi 0) := by
      dsimp [F, gRay]
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          ((((Complex.continuous_ofReal.mul continuous_const).pow 2).div_const 2).continuousOn))).mul
        continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (F' t₀) (Set.Ioi 0) := by
      dsimp [F', gRay]
      exact (((Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          ((((Complex.continuous_ofReal.mul continuous_const).pow 2).div_const 2).continuousOn))).mul
        (continuousOn_const.mul hw_cont))).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F t₀) (volume.restrict (Set.Ioi 0)) := by
    refine ((integrable_exp_neg_mul_sq ha_pos).const_mul E_max).integrableOn.mono' (hF_meas t₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp [F]; rw [norm_mul, heθ_norm, mul_one]
    exact hg_bound t₀ (Metric.mem_ball_self hδ) s hs
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    ((integrable_one_add_sq_mul_exp_neg_sq ha_pos).const_mul B_c).integrableOn
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (s := Metric.ball t₀ δ) (x₀ := t₀)
    (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t₀ hδ)
    (Filter.Eventually.of_forall hF_meas)
    hF_int
    hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
      have hspos : 0 < s := Set.mem_Ioi.mp hs
      have htn := hnorm t ht
      have htne : t ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane (hsub ht))
      have hrK : ‖rootK k t‖ ≤ R_t := by
        rw [rootK_polar (by omega) htne, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Real.rpow_le_rpow (norm_nonneg _) htn.2 (by positivity)
      have hderivK : ‖rootK k t / ((k : ℂ) * t)‖ ≤ D_t := by
        rw [norm_div, norm_mul, Complex.norm_natCast]
        have hden : (k : ℝ) * (t₀.re / 2) ≤ (k : ℝ) * ‖t‖ :=
          mul_le_mul_of_nonneg_left htn.1 (by positivity)
        have hpos : 0 < (k : ℝ) * (t₀.re / 2) := mul_pos (by positivity) (half_pos ht₀.1)
        exact div_le_div₀ (by dsimp [R_t]; positivity) hrK hpos hden
      have hw_le : ‖wPlus k ((s : ℂ) * eθ)‖ ≤ (1 + rk k hk ^ 2) * (1 + s ^ 2) := by
        have h1 := norm_wPlus_le_poly hk ((s : ℂ) * eθ)
        rwa [norm_mul, heθ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hspos.le] at h1
      dsimp [F', bound, B_c]
      rw [norm_mul, heθ_norm, mul_one, norm_mul, norm_mul, norm_mul, norm_alpha, one_mul]
      have hDt0 : 0 ≤ D_t := div_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg t₀]) _)
        (mul_nonneg (by positivity) (half_pos ht₀.1).le)
      calc ‖gRay k j t ((s : ℂ) * eθ)‖ * (‖rootK k t / ((k : ℂ) * t)‖ * ‖wPlus k ((s : ℂ) * eθ)‖)
          ≤ (E_max * Real.exp (-a * s ^ 2)) * (D_t * ((1 + rk k hk ^ 2) * (1 + s ^ 2))) :=
            mul_le_mul (hg_bound t ht s hs)
              (mul_le_mul hderivK hw_le (norm_nonneg _) hDt0)
              (by positivity) (by dsimp [E_max]; positivity)
        _ = E_max * D_t * (1 + rk k hk ^ 2) * ((1 + s ^ 2) * Real.exp (-a * s ^ 2)) := by ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ t ht
      dsimp [F, F', gRay]
      have h1 := (((hasDerivAt_rootK (k := k) (by omega) (sectorS_mem_slitPlane (hsub ht))).const_mul (alpha k j)).mul_const
        (wPlus k ((s : ℂ) * eθ))).sub_const (((s : ℂ) * eθ) ^ 2 / 2)
      exact h1.cexp.mul_const eθ)
  exact hdiff.2.differentiableAt

lemma J_B_differentiableOn {k : ℕ} (hk : 3 ≤ k) {j : Fin k}
    (hj1 : k < 2 * (2 * j.val + 1)) (hj2 : 2 * (2 * j.val + 1) < 3 * k) :
    DifferentiableOn ℂ (J_B k hk j) sectorS := by
  intro t₀ ht₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨hδ, hsub, hnorm⟩ := sectorS_ball_subset ht₀
  set δ := (t₀.re - |t₀.im|) / 4
  unfold J_B
  let F : ℂ → ℝ → ℂ := fun t x => gRay k j t (x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun t x =>
    gRay k j t (x : ℂ) * (alpha k j * (rootK k t / ((k : ℂ) * t)) * wPlus k (x : ℂ))
  have hw_cont : ContinuousOn (fun x : ℝ => wPlus k (x : ℂ)) (Set.Ioi (rk k hk)) :=
    (wPlus_continuousOn_Q1 (by omega)).comp Complex.continuous_ofReal.continuousOn fun x hx => by
      have hx0 : 0 ≤ x := (lt_trans (rk_pos hk) (Set.mem_Ioi.mp hx)).le
      simp [hx0]
  let R_t : ℝ := (‖t₀‖ + δ) ^ (1 / (k : ℝ))
  let D_t : ℝ := R_t / ((k : ℝ) * (t₀.re / 2))
  let bound : ℝ → ℝ := fun x => (D_t * (1 + rk k hk ^ 2)) * ((1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
  have hg_bound : ∀ t ∈ Metric.ball t₀ δ, ∀ x ∈ Set.Ioi (rk k hk),
      ‖gRay k j t (x : ℂ)‖ ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    intro t ht x hx
    dsimp [gRay]; rw [Complex.norm_exp, Complex.sub_re]
    have hle0 := real_ray_re_le_zero_of_sectorS hk hj1 hj2 (hsub ht) (Set.mem_Ioi.mp hx).le
    have hx2 : (((x : ℂ) ^ 2 / 2)).re = (1 / 2 : ℝ) * x ^ 2 := by
      rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div,
        Complex.ofReal_re]; ring
    rw [hx2]; exact Real.exp_le_exp.mpr (by linarith)
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi (rk k hk))) := fun t => by
    have hcont : ContinuousOn (F t) (Set.Ioi (rk k hk)) := by
      dsimp [F, gRay]
      exact Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.Ioi (rk k hk))) := by
    have hcont : ContinuousOn (F' t₀) (Set.Ioi (rk k hk)) := by
      dsimp [F', gRay]
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))).mul
        (continuousOn_const.mul hw_cont)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F t₀) (volume.restrict (Set.Ioi (rk k hk))) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn.mono' (hF_meas t₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hg_bound t₀ (Metric.mem_ball_self hδ) x hx
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (rk k hk))) :=
    ((integrable_one_add_sq_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).integrableOn
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (rk k hk))) (s := Metric.ball t₀ δ) (x₀ := t₀)
    (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t₀ hδ)
    (Filter.Eventually.of_forall hF_meas)
    hF_int
    hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
      have hxpos : 0 < x := lt_trans (rk_pos hk) (Set.mem_Ioi.mp hx)
      have htn := hnorm t ht
      have htne : t ≠ 0 := Complex.slitPlane_ne_zero (sectorS_mem_slitPlane (hsub ht))
      have hrK : ‖rootK k t‖ ≤ R_t := by
        rw [rootK_polar (by omega) htne, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Real.rpow_le_rpow (norm_nonneg _) htn.2 (by positivity)
      have hderivK : ‖rootK k t / ((k : ℂ) * t)‖ ≤ D_t := by
        rw [norm_div, norm_mul, Complex.norm_natCast]
        have hden : (k : ℝ) * (t₀.re / 2) ≤ (k : ℝ) * ‖t‖ :=
          mul_le_mul_of_nonneg_left htn.1 (by positivity)
        have hpos : 0 < (k : ℝ) * (t₀.re / 2) := mul_pos (by positivity) (half_pos ht₀.1)
        exact div_le_div₀ (by dsimp [R_t]; positivity) hrK hpos hden
      have hw_le : ‖wPlus k (x : ℂ)‖ ≤ (1 + rk k hk ^ 2) * (1 + x ^ 2) := by
        have h1 := norm_wPlus_le_poly hk (x : ℂ)
        rwa [Complex.norm_real, Real.norm_of_nonneg hxpos.le] at h1
      dsimp [F', bound]
      rw [norm_mul, norm_mul, norm_mul, norm_alpha, one_mul]
      have hDt0 : 0 ≤ D_t := div_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg t₀]) _)
        (mul_nonneg (by positivity) (half_pos ht₀.1).le)
      calc ‖gRay k j t (x : ℂ)‖ * (‖rootK k t / ((k : ℂ) * t)‖ * ‖wPlus k (x : ℂ)‖)
          ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (D_t * ((1 + rk k hk ^ 2) * (1 + x ^ 2))) :=
            mul_le_mul (hg_bound t ht x hx)
              (mul_le_mul hderivK hw_le (norm_nonneg _) hDt0)
              (by positivity) (Real.exp_pos _).le
        _ = D_t * (1 + rk k hk ^ 2) * ((1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ t ht
      dsimp [F, F', gRay]
      have h1 := (((hasDerivAt_rootK (k := k) (by omega) (sectorS_mem_slitPlane (hsub ht))).const_mul (alpha k j)).mul_const
        (wPlus k (x : ℂ))).sub_const ((x : ℂ) ^ 2 / 2)
      exact h1.cexp)
  exact hdiff.2.differentiableAt

lemma J_term_differentiableOn {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    DifferentiableOn ℂ (J_term k hk j) sectorS := by
  unfold J_term
  split_ifs with h1 h2
  · exact (J_A_ray_differentiableOn hk h1).sub (J_A_seg_differentiableOn hk j)
  · exact J_B_differentiableOn hk (by omega) h2
  · intro t ht
    have hrev_le : 2 * (2 * (Fin.rev j).val + 1) ≤ k := by
      rw [Fin.val_rev]; have := j.isLt; omega
    have hJA : DifferentiableOn ℂ (J_A k hk (Fin.rev j)) sectorS :=
      (J_A_ray_differentiableOn hk hrev_le).sub (J_A_seg_differentiableOn hk (Fin.rev j))
    have hdiff_at : DifferentiableAt ℂ (J_A k hk (Fin.rev j)) (starRingEnd ℂ t) :=
      hJA.differentiableAt (isOpen_sectorS.mem_nhds (conj_mem_sectorS ht))
    exact (differentiableAt_conj_comp_conj hdiff_at).differentiableWithinAt

lemma A_C_differentiableOn {k : ℕ} (hk : 3 ≤ k) :
    DifferentiableOn ℂ (A_C k hk) sectorS := by
  unfold A_C
  refine (A_mid_differentiable hk).differentiableOn.add ?_
  refine DifferentiableOn.const_mul ?_ _
  exact DifferentiableOn.fun_sum fun j _ => J_term_differentiableOn hk j

lemma A_R_analyticOnNhd {k : ℕ} (hk : 3 ≤ k) :
    AnalyticOnNhd ℝ (A_R k hk) (Set.Ioi 0) := by
  have hAnaC : AnalyticOnNhd ℂ (A_C k hk) sectorS :=
    (A_C_differentiableOn hk).analyticOnNhd isOpen_sectorS
  intro t ht
  have h1 : AnalyticAt ℂ (A_C k hk) (t : ℂ) := hAnaC (t : ℂ) (ofReal_mem_sectorS ht)
  have h2 : AnalyticAt ℝ (A_C k hk) (t : ℂ) := h1.restrictScalars
  have h3 : AnalyticAt ℝ (fun x : ℝ => A_C k hk (x : ℂ)) t :=
    h2.comp (Complex.ofRealCLM.analyticAt t)
  exact (Complex.reCLM.analyticAt _).comp h3

/-! ### Section 4: Polar-rectangle Cauchy theorem, small-t agreement, and global ODE identity -/

lemma integral_comp_exp_C {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc (Real.exp a) (Real.exp b))) :
    ∫ x in a..b, f (Real.exp x) * (Real.exp x : ℂ) =
      ∫ r in (Real.exp a)..(Real.exp b), f r := by
  have h1 : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.exp (Real.exp x) x := fun x _ => Real.hasDerivAt_exp x
  have hcont : ContinuousOn Real.exp (Set.uIcc a b) := Real.continuous_exp.continuousOn
  have hf' : ContinuousOn f (Real.exp '' Set.uIcc a b) := by
    refine hf.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.uIcc_of_le hab] at hx
    exact ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩
  have h := intervalIntegral.integral_deriv_smul_comp' (f := Real.exp) (f' := Real.exp) (g := f)
    h1 hcont hf'
  simpa [Complex.real_smul, mul_comm] using h

lemma tendsto_intervalIntegral_exp_neg_exp_Ioi {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_int : IntegrableOn f (Set.Ioi 0) volume) :
    Tendsto (fun N : ℝ => ∫ r in (Real.exp (-N))..(Real.exp N), f r) atTop
      (nhds (∫ r in Set.Ioi (0 : ℝ), f r)) := by
  have hsplit_lim : ∫ r in Set.Ioi (0 : ℝ), f r =
      (∫ r in (0 : ℝ)..1, f r) + ∫ r in Set.Ioi (1 : ℝ), f r := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; rcases le_or_gt x 1 with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr h
      · rintro (⟨hx, _⟩ | hx); exact hx; linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_set fun x hx => hx.1) (hf_int.mono_set fun x hx => lt_trans zero_lt_one (Set.mem_Ioi.mp hx))]
  have hleft : Tendsto (fun N : ℝ => ∫ r in (Real.exp (-N))..1, f r) atTop
      (nhds (∫ r in (0 : ℝ)..1, f r)) := by
    have hsub : ∀ᶠ N : ℝ in atTop,
        (∫ r in (Real.exp (-N))..1, f r) - (∫ r in (0 : ℝ)..1, f r) =
          -(∫ r in (0 : ℝ)..(Real.exp (-N)), f r) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
      have he1 : Real.exp (-N) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hi1 : IntervalIntegrable f volume 0 (Real.exp (-N)) :=
        (hf_cont.mono (by
          rw [Set.uIcc_of_le (Real.exp_pos _).le]; intro x hx; exact hx.1)).intervalIntegrable
      have hi2 : IntervalIntegrable f volume (Real.exp (-N)) 1 :=
        (hf_cont.mono (by
          rw [Set.uIcc_of_le he1]; intro x hx; exact le_trans (Real.exp_pos _).le hx.1)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [← hadd]; abel
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf_cont.mono (fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) => hx.1))
    have hzero : Tendsto (fun N : ℝ => -(∫ r in (0 : ℝ)..(Real.exp (-N)), f r)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ᶠ N : ℝ in atTop,
          ‖-(∫ r in (0 : ℝ)..(Real.exp (-N)), f r)‖ ≤ max M 0 * Real.exp (-N) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
        have he1 : Real.exp (-N) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [norm_neg]
        calc ‖∫ r in (0 : ℝ)..(Real.exp (-N)), f r‖
            ≤ max M 0 * |Real.exp (-N) - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
                rw [Set.uIoc_of_le (Real.exp_pos _).le] at hx
                exact le_trans (hM x ⟨hx.1.le, hx.2.trans he1⟩) (le_max_left _ _)
          _ = max M 0 * Real.exp (-N) := by rw [sub_zero, abs_of_pos (Real.exp_pos _)]
      have htend0 : Tendsto (fun N : ℝ => max M 0 * Real.exp (-N)) atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (max M 0)
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd htend0
    have hdiff := hzero.congr' (hsub.mono fun N hN => hN.symm)
    simpa using hdiff.add_const (∫ r in (0 : ℝ)..1, f r)
  have hright : Tendsto (fun N : ℝ => ∫ r in (1 : ℝ)..(Real.exp N), f r) atTop
      (nhds (∫ r in Set.Ioi (1 : ℝ), f r)) := by
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
      (hf_int.mono_set fun x hx => lt_trans zero_lt_one (Set.mem_Ioi.mp hx)) Real.tendsto_exp_atTop
  rw [hsplit_lim]
  refine (hleft.add hright).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  have he1 : Real.exp (-N) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1e : 1 ≤ Real.exp N := Real.one_le_exp hN
  have hi1 : IntervalIntegrable f volume (Real.exp (-N)) 1 :=
    (hf_cont.mono (by
      rw [Set.uIcc_of_le he1]; intro x hx; exact le_trans (Real.exp_pos _).le hx.1)).intervalIntegrable
  have hi2 : IntervalIntegrable f volume 1 (Real.exp N) :=
    (hf_cont.mono (by
      rw [Set.uIcc_of_le h1e]; intro x hx; exact le_trans zero_le_one hx.1)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

/-- Polar-rectangle Cauchy theorem: for small real `t > 0`, the positive real ray integral of
`gRay k j t` equals the rotated ray integral along `thetaStar k`. -/
lemma ray_rotation_polar {k : ℕ} (hk : 3 ≤ k) (j : Fin k) {t : ℝ} (ht0 : 0 < t)
    (ht_small : t ^ (1 / (k : ℝ)) * (1 + rk k hk ^ 2) ≤ Real.sin (Real.pi / (2 * (k : ℝ))) / 4) :
    J_A_ray k j (t : ℂ) = ∫ x in Set.Ioi (0 : ℝ), gRay k j (t : ℂ) (x : ℂ) := by
  set eθ : ℂ := Complex.exp (Complex.I * (thetaStar k : ℂ))
  have heθ_norm : ‖eθ‖ = 1 := by
    dsimp [eθ]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  set c : ℝ := Real.sin (Real.pi / (2 * (k : ℝ))) / 4
  have hc_pos : 0 < c := div_pos (sin_pi_div_two_k_pos hk) (by norm_num)
  have hθ_pos : 0 < thetaStar k := thetaStar_pos hk
  have hθ_lt : thetaStar k < Real.pi / 4 := thetaStar_lt_pi_div_four hk
  have hcos_ge : ∀ b ∈ Set.Icc (0 : ℝ) (thetaStar k),
      Real.sin (Real.pi / (2 * (k : ℝ))) ≤ Real.cos (2 * b) := by
    intro b hb
    rw [← cos_two_thetaStar]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hb.1], by linarith [hb.2, Real.pi_pos]⟩
      ⟨by linarith [hθ_pos], by linarith [hθ_lt, Real.pi_pos]⟩ (by linarith [hb.2])
  have hg_norm_sector : ∀ (r b : ℝ), 0 ≤ r → b ∈ Set.Icc (0 : ℝ) (thetaStar k) →
      ‖gRay k j (t : ℂ) ((r : ℂ) * Complex.exp (Complex.I * (b : ℂ)))‖ ≤
        Real.exp c * Real.exp (-c * r ^ 2) := by
    intro r b hr hb
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (b : ℂ))
    have hznorm : ‖z‖ = r := by
      dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz2_re : (z ^ 2 / 2).re = (1 / 2 : ℝ) * r ^ 2 * Real.cos (2 * b) := by
      have h1 : z ^ 2 / 2 = ((r ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * b : ℝ) : ℂ)) := by
        dsimp [z]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring
      rw [h1, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]; ring
    have hw_le : ‖wPlus k z‖ ≤ (1 + rk k hk ^ 2) * (1 + r ^ 2) := by
      have h1 := norm_wPlus_le_poly hk z; rwa [hznorm] at h1
    have hre_le : (alpha k j * rootK k (t : ℂ) * wPlus k z).re ≤ c * (1 + r ^ 2) := by
      calc _ ≤ ‖alpha k j * rootK k (t : ℂ) * wPlus k z‖ := Complex.re_le_norm _
        _ = t ^ (1 / (k : ℝ)) * ‖wPlus k z‖ := by
            rw [norm_mul, norm_mul, norm_alpha, one_mul, rootK_ofReal ht0, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
        _ ≤ t ^ (1 / (k : ℝ)) * ((1 + rk k hk ^ 2) * (1 + r ^ 2)) :=
            mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg ht0.le _)
        _ = (t ^ (1 / (k : ℝ)) * (1 + rk k hk ^ 2)) * (1 + r ^ 2) := by ring
        _ ≤ c * (1 + r ^ 2) := mul_le_mul_of_nonneg_right ht_small (by positivity)
    have hsq_ge : 2 * c * r ^ 2 ≤ (z ^ 2 / 2).re := by
      rw [hz2_re]
      have hcos := hcos_ge b hb
      dsimp [c]; nlinarith [sq_nonneg r]
    dsimp [gRay]; rw [Complex.norm_exp, Complex.sub_re, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  let Φ : ℂ → ℂ := fun u => gRay k j (t : ℂ) (Complex.exp u) * Complex.exp u
  have hexp_Q1 : ∀ u : ℂ, u.im ∈ Set.Icc (0 : ℝ) (thetaStar k) →
      0 ≤ (Complex.exp u).re ∧ 0 ≤ (Complex.exp u).im := by
    intro u hu
    rw [Complex.exp_re, Complex.exp_im]
    exact ⟨mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, hθ_lt, Real.pi_pos]⟩),
      mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hu.1
        (by linarith [hu.2, hθ_lt, Real.pi_pos]))⟩
  have hexp_Q1_open : ∀ u : ℂ, u.im ∈ Set.Ioo (0 : ℝ) (thetaStar k) →
      0 < (Complex.exp u).re ∧ 0 < (Complex.exp u).im := by
    intro u hu
    rw [Complex.exp_re, Complex.exp_im]
    exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, hθ_lt, Real.pi_pos]⟩),
      mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hu.1
        (by linarith [hu.2, hθ_lt, Real.pi_pos]))⟩
  have hrect : ∀ N : ℝ, 0 ≤ N →
      (∫ r in (Real.exp (-N))..(Real.exp N), gRay k j (t : ℂ) (r : ℂ)) -
      (∫ r in (Real.exp (-N))..(Real.exp N), gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ) +
      Complex.I • (∫ b in (0 : ℝ)..(thetaStar k), Φ ((N : ℂ) + (b : ℂ) * Complex.I)) -
      Complex.I • (∫ b in (0 : ℝ)..(thetaStar k), Φ (((-N : ℝ) : ℂ) + (b : ℂ) * Complex.I)) = 0 := by
    intro N hN
    let z0 : ℂ := ((-N : ℝ) : ℂ)
    let w0 : ℂ := (N : ℂ) + (thetaStar k : ℂ) * Complex.I
    have hz0_re : z0.re = -N := by simp [z0]
    have hz0_im : z0.im = 0 := by simp [z0]
    have hw0_re : w0.re = N := by simp [w0]
    have hw0_im : w0.im = thetaStar k := by simp [w0]
    have hΦ_cont : ContinuousOn Φ (Set.uIcc z0.re w0.re ×ℂ Set.uIcc z0.im w0.im) := by
      dsimp [Φ, gRay]
      refine (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul ((wPlus_continuousOn_Q1 (by omega)).comp
          Complex.continuous_exp.continuousOn ?_)).sub
          (((Complex.continuous_exp.pow 2).div_const 2).continuousOn))).mul
        Complex.continuous_exp.continuousOn
      intro u hu
      have him : u.im ∈ Set.Icc (0 : ℝ) (thetaStar k) := by
        simpa [hz0_im, hw0_im, Set.uIcc_of_le hθ_pos.le] using hu.2
      exact hexp_Q1 u him
    have hΦ_diff : ∀ u ∈ Set.Ioo (min z0.re w0.re) (max z0.re w0.re) ×ℂ
        Set.Ioo (min z0.im w0.im) (max z0.im w0.im) \ (∅ : Set ℂ), DifferentiableAt ℂ Φ u := by
      intro u hu
      have him : u.im ∈ Set.Ioo (0 : ℝ) (thetaStar k) := by
        simpa [hz0_im, hw0_im, min_eq_left hθ_pos.le, max_eq_right hθ_pos.le] using hu.1.2
      have hq := hexp_Q1_open u him
      dsimp [Φ, gRay]
      have hw : DifferentiableAt ℂ (fun v : ℂ => wPlus k (Complex.exp v)) u :=
        (wPlus_differentiableAt_Q1_open (k := k) hq.1 hq.2).comp u Complex.differentiableAt_exp
      have hg : DifferentiableAt ℂ (fun v : ℂ => gRay k j (t : ℂ) (Complex.exp v)) u :=
        ((hw.const_mul (alpha k j * rootK k (t : ℂ))).sub
          ((Complex.differentiableAt_exp.pow 2).div_const 2)).cexp
      exact hg.mul Complex.differentiableAt_exp
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      Φ z0 w0 ∅ Set.countable_empty hΦ_cont hΦ_diff
    rw [hz0_re, hz0_im, hw0_re, hw0_im] at hcauchy
    have hbot : (∫ a in (-N)..N, Φ ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
        ∫ r in (Real.exp (-N))..(Real.exp N), gRay k j (t : ℂ) (r : ℂ) := by
      have h1 : (fun a : ℝ => Φ ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
          fun a : ℝ => gRay k j (t : ℂ) ((Real.exp a : ℝ) : ℂ) * (Real.exp a : ℂ) := by
        funext a; simp [Φ, Complex.ofReal_exp]
      rw [h1]
      refine integral_comp_exp_C (f := fun r : ℝ => gRay k j (t : ℂ) (r : ℂ)) (a := -N) (b := N) (by linarith) ?_
      dsimp [gRay]
      exact Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul ((wPlus_continuousOn_Q1 (by omega)).comp
          Complex.continuous_ofReal.continuousOn fun r hr => by
            simp [(le_trans (Real.exp_pos _).le hr.1)])).sub
          (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))
    have htop : (∫ a in (-N)..N, Φ ((a : ℂ) + (thetaStar k : ℂ) * Complex.I)) =
        ∫ r in (Real.exp (-N))..(Real.exp N), gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ := by
      have h1 : (fun a : ℝ => Φ ((a : ℂ) + (thetaStar k : ℂ) * Complex.I)) =
          fun a : ℝ => (gRay k j (t : ℂ) ((Real.exp a : ℂ) * eθ) * eθ) * (Real.exp a : ℂ) := by
        funext a; dsimp [Φ, eθ]
        rw [Complex.exp_add, Complex.ofReal_exp, mul_comm (thetaStar k : ℂ) Complex.I]; ring
      rw [h1]
      refine integral_comp_exp_C (f := fun r : ℝ => gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ)
        (a := -N) (b := N) (by linarith) ?_
      dsimp [gRay]
      refine (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul ((wPlus_continuousOn_Q1 (by omega)).comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn fun r hr => ?_)).sub
          ((((Complex.continuous_ofReal.mul continuous_const).pow 2).div_const 2).continuousOn))).mul
        continuousOn_const
      have hr0 : 0 ≤ r := le_trans (Real.exp_pos _).le hr.1
      change 0 ≤ ((r : ℂ) * eθ).re ∧ 0 ≤ ((r : ℂ) * eθ).im
      dsimp [eθ]; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_comm Complex.I,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact ⟨mul_nonneg hr0 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_pos, Real.pi_pos],
          by linarith [hθ_lt, Real.pi_pos]⟩),
        mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le
          (by linarith [hθ_lt, Real.pi_pos]))⟩
    rw [hbot, htop] at hcauchy
    simpa [Complex.ofReal_neg] using hcauchy
  -- Take limits as N → +∞
  have hreal_cont : ContinuousOn (fun r : ℝ => gRay k j (t : ℂ) (r : ℂ)) (Set.Ici 0) := by
    dsimp [gRay]
    exact Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul ((wPlus_continuousOn_Q1 (by omega)).comp
        Complex.continuous_ofReal.continuousOn fun r hr => by simp [Set.mem_Ici.mp hr])).sub
        (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))
  have hreal_int : IntegrableOn (fun r : ℝ => gRay k j (t : ℂ) (r : ℂ)) (Set.Ioi 0) volume := by
    refine ((integrable_exp_neg_mul_sq hc_pos).const_mul (Real.exp c)).integrableOn.mono'
      ((hreal_cont.mono fun _ hx => (Set.mem_Ioi.mp hx).le).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h1 := hg_norm_sector r 0 (Set.mem_Ioi.mp hr).le ⟨le_rfl, hθ_pos.le⟩
    simpa using h1
  have hray_cont : ContinuousOn (fun r : ℝ => gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ) (Set.Ici 0) := by
    dsimp [gRay]
    refine (Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul ((wPlus_continuousOn_Q1 (by omega)).comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn fun r hr => ?_)).sub
        ((((Complex.continuous_ofReal.mul continuous_const).pow 2).div_const 2).continuousOn))).mul
      continuousOn_const
    have hr0 : 0 ≤ r := Set.mem_Ici.mp hr
    change 0 ≤ ((r : ℂ) * eθ).re ∧ 0 ≤ ((r : ℂ) * eθ).im
    dsimp [eθ]; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨mul_nonneg hr0 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_pos, Real.pi_pos],
        by linarith [hθ_lt, Real.pi_pos]⟩),
      mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le
        (by linarith [hθ_lt, Real.pi_pos]))⟩
  have hray_int : IntegrableOn (fun r : ℝ => gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ) (Set.Ioi 0) volume := by
    refine ((integrable_exp_neg_mul_sq hc_pos).const_mul (Real.exp c)).integrableOn.mono'
      ((hray_cont.mono fun _ hx => (Set.mem_Ioi.mp hx).le).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [norm_mul, heθ_norm, mul_one]
    exact hg_norm_sector r (thetaStar k) (Set.mem_Ioi.mp hr).le ⟨hθ_pos.le, le_rfl⟩
  have htend_bot := tendsto_intervalIntegral_exp_neg_exp_Ioi hreal_cont hreal_int
  have htend_top := tendsto_intervalIntegral_exp_neg_exp_Ioi hray_cont hray_int
  have htend_right : Tendsto (fun N : ℝ =>
      Complex.I • ∫ b in (0 : ℝ)..(thetaStar k), Φ ((N : ℂ) + (b : ℂ) * Complex.I)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ N : ℝ in atTop,
        ‖Complex.I • ∫ b in (0 : ℝ)..(thetaStar k), Φ ((N : ℂ) + (b : ℂ) * Complex.I)‖ ≤
          (thetaStar k * Real.exp c / c) * Real.exp (-N) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with N _
      rw [norm_smul, Complex.norm_I, one_mul]
      have hpt : ∀ b ∈ Set.uIoc (0 : ℝ) (thetaStar k),
          ‖Φ ((N : ℂ) + (b : ℂ) * Complex.I)‖ ≤ (Real.exp c / c) * Real.exp (-N) := by
        intro b hb
        rw [Set.uIoc_of_le hθ_pos.le] at hb
        have hexp_eq : Complex.exp ((N : ℂ) + (b : ℂ) * Complex.I) =
            ((Real.exp N : ℝ) : ℂ) * Complex.exp (Complex.I * (b : ℂ)) := by
          rw [Complex.exp_add, Complex.ofReal_exp, mul_comm (b : ℂ) Complex.I]
        have hnorm_b : ‖Complex.exp (Complex.I * (b : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        dsimp [Φ]; rw [hexp_eq, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_b, mul_one]
        have hg := hg_norm_sector (Real.exp N) b (Real.exp_pos _).le ⟨hb.1.le, hb.2⟩
        have hlin : c * (Real.exp N) ^ 2 ≤ Real.exp (c * (Real.exp N) ^ 2) := by
          linarith [Real.add_one_le_exp (c * (Real.exp N) ^ 2)]
        have hexp_inv : Real.exp (-c * (Real.exp N) ^ 2) ≤ (c * (Real.exp N) ^ 2)⁻¹ := by
          rw [show -c * (Real.exp N) ^ 2 = -(c * (Real.exp N) ^ 2) by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity) hlin
        calc ‖gRay k j (t : ℂ) ((Real.exp N : ℂ) * Complex.exp (Complex.I * (b : ℂ)))‖ * Real.exp N
            ≤ (Real.exp c * Real.exp (-c * (Real.exp N) ^ 2)) * Real.exp N :=
              mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
          _ ≤ (Real.exp c * (c * (Real.exp N) ^ 2)⁻¹) * Real.exp N :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = (Real.exp c / c) * Real.exp (-N) := by
              rw [Real.exp_neg]; field_simp [hc_pos.ne', (Real.exp_pos N).ne']
      calc ‖∫ b in (0 : ℝ)..(thetaStar k), Φ ((N : ℂ) + (b : ℂ) * Complex.I)‖
          ≤ ((Real.exp c / c) * Real.exp (-N)) * |thetaStar k - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = (thetaStar k * Real.exp c / c) * Real.exp (-N) := by
            rw [sub_zero, abs_of_pos hθ_pos]; ring
    have h0 : Tendsto (fun N : ℝ => (thetaStar k * Real.exp c / c) * Real.exp (-N)) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd h0
  have htend_left : Tendsto (fun N : ℝ =>
      Complex.I • ∫ b in (0 : ℝ)..(thetaStar k), Φ (((-N : ℝ) : ℂ) + (b : ℂ) * Complex.I)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ N : ℝ in atTop,
        ‖Complex.I • ∫ b in (0 : ℝ)..(thetaStar k), Φ (((-N : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖ ≤
          (thetaStar k * Real.exp c) * Real.exp (-N) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with N _
      rw [norm_smul, Complex.norm_I, one_mul]
      have hpt : ∀ b ∈ Set.uIoc (0 : ℝ) (thetaStar k),
          ‖Φ (((-N : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖ ≤ Real.exp c * Real.exp (-N) := by
        intro b hb
        rw [Set.uIoc_of_le hθ_pos.le] at hb
        have hexp_eq : Complex.exp (((-N : ℝ) : ℂ) + (b : ℂ) * Complex.I) =
            ((Real.exp (-N) : ℝ) : ℂ) * Complex.exp (Complex.I * (b : ℂ)) := by
          rw [Complex.exp_add, Complex.ofReal_exp, mul_comm (b : ℂ) Complex.I]
        have hnorm_b : ‖Complex.exp (Complex.I * (b : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        dsimp [Φ]; rw [hexp_eq, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_b, mul_one]
        have hg := hg_norm_sector (Real.exp (-N)) b (Real.exp_pos _).le ⟨hb.1.le, hb.2⟩
        have hle1 : Real.exp (-c * (Real.exp (-N)) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.exp (-N))])
        calc ‖gRay k j (t : ℂ) ((Real.exp (-N) : ℂ) * Complex.exp (Complex.I * (b : ℂ)))‖ * Real.exp (-N)
            ≤ (Real.exp c * Real.exp (-c * (Real.exp (-N)) ^ 2)) * Real.exp (-N) :=
              mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
          _ ≤ (Real.exp c * 1) * Real.exp (-N) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = Real.exp c * Real.exp (-N) := by ring
      calc ‖∫ b in (0 : ℝ)..(thetaStar k), Φ (((-N : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖
          ≤ (Real.exp c * Real.exp (-N)) * |thetaStar k - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = (thetaStar k * Real.exp c) * Real.exp (-N) := by
            rw [sub_zero, abs_of_pos hθ_pos]; ring
    have h0 : Tendsto (fun N : ℝ => (thetaStar k * Real.exp c) * Real.exp (-N)) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd h0
  have hcomb := ((htend_bot.sub htend_top).add htend_right).sub htend_left
  have hzero_lim : Tendsto (fun N : ℝ =>
      (∫ r in (Real.exp (-N))..(Real.exp N), gRay k j (t : ℂ) (r : ℂ)) -
      (∫ r in (Real.exp (-N))..(Real.exp N), gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ) +
      Complex.I • (∫ b in (0 : ℝ)..(thetaStar k), Φ ((N : ℂ) + (b : ℂ) * Complex.I)) -
      Complex.I • (∫ b in (0 : ℝ)..(thetaStar k), Φ (((-N : ℝ) : ℂ) + (b : ℂ) * Complex.I)))
      atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN; exact (hrect N hN).symm)
  have heq := tendsto_nhds_unique hcomb hzero_lim
  simp only [add_zero, sub_zero] at heq
  exact (sub_eq_zero.mp heq).symm

lemma A_C_eq_gaussian_small {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 < t)
    (ht_small : t ^ (1 / (k : ℝ)) * (1 + rk k hk ^ 2) ≤ Real.sin (Real.pi / (2 * (k : ℝ))) / 4) :
    A_C k hk (t : ℂ) = ∫ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) ∂(gaussianReal 0 1) := by
  set c : ℝ := Real.sin (Real.pi / (2 * (k : ℝ))) / 4
  have hc_pos : 0 < c := div_pos (sin_pi_div_two_k_pos hk) (by norm_num)
  have hg_real_int : ∀ j : Fin k, IntegrableOn (fun x : ℝ => gRay k j (t : ℂ) (x : ℂ)) (Set.Ioi 0) volume := by
    intro j
    have hcont : ContinuousOn (fun x : ℝ => gRay k j (t : ℂ) (x : ℂ)) (Set.Ioi 0) := by
      dsimp [gRay]
      exact Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul ((wPlus_continuousOn_Q1 (by omega)).comp
          Complex.continuous_ofReal.continuousOn fun x hx => by simp [(Set.mem_Ioi.mp hx).le])).sub
          (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))
    refine ((integrable_exp_neg_mul_sq hc_pos).const_mul (Real.exp c)).integrableOn.mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    dsimp [gRay]; rw [Complex.norm_exp, Complex.sub_re]
    have hw_le : ‖wPlus k (x : ℂ)‖ ≤ (1 + rk k hk ^ 2) * (1 + x ^ 2) := by
      have h1 := norm_wPlus_le_poly hk (x : ℂ); rwa [Complex.norm_real, Real.norm_of_nonneg hx0] at h1
    have hre_le : (alpha k j * rootK k (t : ℂ) * wPlus k (x : ℂ)).re ≤ c * (1 + x ^ 2) := by
      calc _ ≤ ‖alpha k j * rootK k (t : ℂ) * wPlus k (x : ℂ)‖ := Complex.re_le_norm _
        _ = t ^ (1 / (k : ℝ)) * ‖wPlus k (x : ℂ)‖ := by
            rw [norm_mul, norm_mul, norm_alpha, one_mul, rootK_ofReal ht0, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
        _ ≤ (t ^ (1 / (k : ℝ)) * (1 + rk k hk ^ 2)) * (1 + x ^ 2) := by
            have := mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg ht0.le (1 / (k : ℝ)))
            linarith
        _ ≤ c * (1 + x ^ 2) := mul_le_mul_of_nonneg_right ht_small (by positivity)
    have hsin_le : Real.sin (Real.pi / (2 * (k : ℝ))) ≤ 1 := Real.sin_le_one _
    have hx2_re : (((x : ℂ) ^ 2 / 2)).re = (1 / 2 : ℝ) * x ^ 2 := by
      rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div,
        Complex.ofReal_re]; ring
    rw [hx2_re, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [c] at *; nlinarith [sq_nonneg x])
  have hJA_eq : ∀ j : Fin k, J_A k hk j (t : ℂ) = ∫ x in Set.Ioi (rk k hk), gRay k j (t : ℂ) (x : ℂ) := by
    intro j
    dsimp [J_A, J_A_seg]
    rw [ray_rotation_polar hk j ht0 ht_small, intervalIntegral.integral_of_le (rk_pos hk).le]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (rk k hk) ∪ Set.Ioi (rk k hk) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; rcases le_or_gt x (rk k hk) with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr h
      · rintro (⟨hx, _⟩ | hx); exact hx; exact lt_trans (rk_pos hk) hx
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (rk k hk)) (Set.Ioi (rk k hk)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      ((hg_real_int j).mono_set fun _ hx => hx.1)
      ((hg_real_int j).mono_set fun _ hx => lt_trans (rk_pos hk) hx)]
    ring
  have hJ_eq : ∀ j : Fin k, J_term k hk j (t : ℂ) = ∫ x in Set.Ioi (rk k hk), gRay k j (t : ℂ) (x : ℂ) := by
    intro j
    unfold J_term
    split_ifs with h1 h2
    · exact hJA_eq j
    · rfl
    · rw [Complex.conj_ofReal, hJA_eq (Fin.rev j)]
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      dsimp [gRay]
      rw [← Complex.exp_conj, map_sub, map_mul, map_mul, ← alpha_rev, rootK_ofReal ht0,
        wPlus_ofReal_ge_rk hk (Set.mem_Ioi.mp hx).le]
      simp [map_div₀, map_pow, map_ofNat]
  have hsum_tail : (2 / ((k : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) * ∑ j : Fin k, J_term k hk j (t : ℂ) =
      (2 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ∫ x in Set.Ioi (rk k hk), E_k k (-(t : ℂ) * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
    simp_rw [hJ_eq]
    have hsum_int := MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin k))
      (f := fun j (x : ℝ) => gRay k j (t : ℂ) (x : ℂ)) (μ := volume.restrict (Set.Ioi (rk k hk)))
      (fun j _ => (hg_real_int j).mono_set fun _ hx => lt_trans (rk_pos hk) hx)
    rw [← hsum_int]
    have hrearr : (2 / ((k : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
        ∫ x in Set.Ioi (rk k hk), ∑ j : Fin k, gRay k j (t : ℂ) (x : ℂ) =
        (2 / (Real.sqrt (2 * Real.pi) : ℂ)) *
          ∫ x in Set.Ioi (rk k hk), ((k : ℂ)⁻¹) * ∑ j : Fin k, gRay k j (t : ℂ) (x : ℂ) := by
      rw [integral_const_mul]; ring
    rw [hrearr]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have hfac : ∑ j : Fin k, gRay k j (t : ℂ) (x : ℂ) =
        (∑ j : Fin k, Complex.exp (alpha k j * (rootK k (t : ℂ) * wPlus k (x : ℂ)))) *
          Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [gRay]; rw [sub_eq_add_neg, Complex.exp_add, mul_assoc]
    rw [hfac, ← mul_assoc, ← E_k_neg_pow (by omega : 1 ≤ k), mul_pow,
      rootK_pow (by omega) (Complex.ofReal_ne_zero.mpr ht0.ne'), wPlus_pow (by omega)]
    ring
  have hEk_int_Ioi : IntegrableOn
      (fun x : ℝ => E_k k (-(t : ℂ) * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2)))
      (Set.Ioi 0) volume := by
    have hcont : Continuous (fun x : ℝ => E_k k (-(t : ℂ) * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))) :=
      ((E_k_differentiable (by omega)).continuous.comp (continuous_const.mul ((H_C_continuous k).comp
        Complex.continuous_ofReal))).mul
        (Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).div_const 2).neg))
    refine ((integrable_exp_neg_mul_sq hc_pos).const_mul (Real.exp c)).integrableOn.mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [norm_mul, H_C_ofReal]
    have hcast : -(t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ) =
        ((-(t * OMA.S_mo_507347.H (2 * k) x) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    have hEk_le := norm_E_k_le_exp (by omega : 1 ≤ k) (-(t * OMA.S_mo_507347.H (2 * k) x))
    have habs_le : |-(t * OMA.S_mo_507347.H (2 * k) x)| ^ (1 / (k : ℝ)) ≤ c * (1 + x ^ 2) := by
      rw [abs_neg, abs_mul, abs_of_pos ht0, Real.mul_rpow ht0.le (abs_nonneg _)]
      have hw : |OMA.S_mo_507347.H (2 * k) x| ^ (1 / (k : ℝ)) = ‖wPlus k (x : ℂ)‖ := by
        rw [norm_wPlus (by omega), H_C_ofReal, Complex.norm_real, Real.norm_eq_abs]
      rw [hw]
      have h1 := norm_wPlus_le_poly hk (x : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hx0] at h1
      calc t ^ (1 / (k : ℝ)) * ‖wPlus k (x : ℂ)‖
          ≤ (t ^ (1 / (k : ℝ)) * (1 + rk k hk ^ 2)) * (1 + x ^ 2) := by
            have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht0.le (1 / (k : ℝ)))
            linarith
        _ ≤ c * (1 + x ^ 2) := mul_le_mul_of_nonneg_right ht_small (by positivity)
    have hexp_norm : ‖Complex.exp (-((x : ℂ) ^ 2 / 2))‖ = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      rw [Complex.norm_exp, Complex.neg_re, ← Complex.ofReal_pow,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div, Complex.ofReal_re]
      congr 1; ring
    rw [hexp_norm]
    have hsin_le : Real.sin (Real.pi / (2 * (k : ℝ))) ≤ 1 := Real.sin_le_one _
    calc ‖E_k k (((-(t * OMA.S_mo_507347.H (2 * k) x) : ℝ) : ℂ))‖ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
        ≤ Real.exp (c * (1 + x ^ 2)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_right (hEk_le.trans (Real.exp_le_exp.mpr habs_le)) (Real.exp_pos _).le
      _ = Real.exp (c * (1 + x ^ 2) - (1 / 2 : ℝ) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (c + -c * x ^ 2) := Real.exp_le_exp.mpr (by dsimp [c] at *; nlinarith [sq_nonneg x])
      _ = Real.exp c * Real.exp (-c * x ^ 2) := Real.exp_add _ _
  have hAC_Ioi : A_C k hk (t : ℂ) =
      (2 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ∫ x in Set.Ioi (0 : ℝ), E_k k (-(t : ℂ) * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
    dsimp [A_C, A_mid]
    rw [hsum_tail, ← mul_add, intervalIntegral.integral_of_le (rk_pos hk).le]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (rk k hk) ∪ Set.Ioi (rk k hk) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; rcases le_or_gt x (rk k hk) with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr h
      · rintro (⟨hx, _⟩ | hx); exact hx; exact lt_trans (rk_pos hk) hx
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (rk k hk)) (Set.Ioi (rk k hk)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hEk_int_Ioi.mono_set fun _ hx => hx.1)
      (hEk_int_Ioi.mono_set fun _ hx => lt_trans (rk_pos hk) hx)]
  rw [hAC_Ioi, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  let G : ℝ → ℂ := fun x => E_k k (-(t : ℂ) * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))
  have hGeven : ∀ x : ℝ, G (-x) = G x := fun x => by
    dsimp [G]; rw [H_C_ofReal, H_C_ofReal, H_even_neg]; simp
  have hG_int : Integrable G volume := by
    have h1 : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) G) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hEk_int_Ioi
    have h2 : Integrable (Set.indicator (Set.Iio (0 : ℝ)) G) volume := by
      have hneg := h1.comp_neg
      refine hneg.congr (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : x < 0
      · have hx' : x ∈ Set.Iio (0 : ℝ) := hx
        have hnx' : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hx
        rw [Set.indicator_of_mem hnx', Set.indicator_of_mem hx', hGeven]
      · have hx' : x ∉ Set.Iio (0 : ℝ) := hx
        have hnx' : -x ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith
        rw [Set.indicator_of_notMem hnx', Set.indicator_of_notMem hx']
    have hIio : IntegrableOn G (Set.Iio 0) volume :=
      (integrable_indicator_iff measurableSet_Iio).mp h2
    have hIic : IntegrableOn G (Set.Iic 0) volume :=
      (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp hIio
    have hsplit : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by ext x; simp
    rw [← integrableOn_univ, hsplit]
    exact hIic.union hEk_int_Ioi
  have hIic_eq : ∫ x in Set.Iic (0 : ℝ), G x = ∫ x in Set.Ioi (0 : ℝ), G x := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic,
      ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    have hcomp : ∫ x : ℝ, (Set.Iio (0 : ℝ)).indicator G (-x) =
        ∫ x : ℝ, (Set.Iio (0 : ℝ)).indicator G x := by
      have h1 := MeasureTheory.integral_map_equiv (MeasurableEquiv.neg ℝ)
        ((Set.Iio (0 : ℝ)).indicator G) (μ := volume)
      have hmap : Measure.map (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) = volume :=
        Measure.map_neg_eq_self volume
      rw [hmap] at h1
      exact h1.symm
    rw [← hcomp]
    congr 1; funext x
    by_cases hx : 0 < x
    · have hx' : x ∈ Set.Ioi (0 : ℝ) := hx
      have hnx' : -x ∈ Set.Iio (0 : ℝ) := neg_lt_zero.mpr hx
      rw [Set.indicator_of_mem hnx', Set.indicator_of_mem hx', hGeven]
    · have hx' : x ∉ Set.Ioi (0 : ℝ) := hx
      have hnx' : -x ∉ Set.Iio (0 : ℝ) := by simp only [Set.mem_Iio]; linarith
      rw [Set.indicator_of_notMem hnx', Set.indicator_of_notMem hx']
  have hfull : ∫ x : ℝ, G x = 2 * ∫ x in Set.Ioi (0 : ℝ), G x := by
    have hadd := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hG_int
    rw [Set.compl_Iic, hIic_eq] at hadd
    rw [← hadd]; ring
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x • E_k k (-(t : ℂ) * H_C k (x : ℂ)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * G x := fun x => by
    change ((gaussianPDFReal 0 1 x : ℝ) : ℂ) * E_k k (-(t : ℂ) * H_C k (x : ℂ)) = _
    dsimp [G]
    rw [gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_exp]
    have h1 : -((x : ℂ) ^ 2 / 2) = (((-(x ^ 2 / (2 : ℝ))) : ℝ) : ℂ) := by push_cast; ring
    have h2 : (2 : ℝ) * Real.pi = 2 * Real.pi := rfl
    rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring, ← h1]
    ring
  simp_rw [hpdf]
  rw [integral_const_mul, hfull]
  ring

lemma integral_H_one_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∫ x : ℝ, OMA.S_mo_507347.H (2 * k) x ∂(gaussianReal 0 1) = 0 := by
  obtain ⟨L, hL⟩ := OMA.R_mo_507347_R1_H2_R1.exists_L
  have h1 : ∫ x : ℝ, OMA.S_mo_507347.H (2 * k) x ∂(gaussianReal 0 1) =
      L (He (2 * k)) / Real.sqrt ((2 * k).factorial : ℝ) := by
    rw [hL, ← integral_div]
    congr 1; funext x; rw [H_eq_he_div]; rfl
  rw [h1]
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have hL0 : L (He (2 * k)) = 0 := by
    rw [h2k]
    have hmul : He ((2 * k - 1) + 1) = (Polynomial.hermite ((2 * k - 1) + 1)).map (Int.castRingHom ℝ) * 1 := by
      simp [He]
    rw [hmul, OMA.R_mo_507347_R1_H2_R1.L_shift L (OMA.R_mo_507347_R1_H2_R1.L_X_mul L hL)]
    simp
  rw [hL0, zero_div]

noncomputable def r_small (k : ℕ) (hk : 3 ≤ k) : ℝ :=
  min ((Real.sin (Real.pi / (2 * (k : ℝ))) / (4 * (1 + rk k hk ^ 2))) ^ k)
      ((k : ℝ) ^ k / (4 * Real.exp 1 ^ k))

lemma r_small_pos {k : ℕ} (hk : 3 ≤ k) : 0 < r_small k hk := by
  dsimp [r_small]
  exact lt_min (pow_pos (div_pos (sin_pi_div_two_k_pos hk) (by positivity)) k) (by positivity)

lemma r_small_pow_le {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht : t < r_small k hk) :
    t ^ (1 / (k : ℝ)) * (1 + rk k hk ^ 2) ≤ Real.sin (Real.pi / (2 * (k : ℝ))) / 4 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have ht1 : t ≤ (Real.sin (Real.pi / (2 * (k : ℝ))) / (4 * (1 + rk k hk ^ 2))) ^ k :=
    ht.le.trans (min_le_left _ _)
  have hbase_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) / (4 * (1 + rk k hk ^ 2)) :=
    div_pos (sin_pi_div_two_k_pos hk) (by positivity)
  have hrpow : t ^ (1 / (k : ℝ)) ≤ Real.sin (Real.pi / (2 * (k : ℝ))) / (4 * (1 + rk k hk ^ 2)) := by
    calc t ^ (1 / (k : ℝ))
        ≤ ((Real.sin (Real.pi / (2 * (k : ℝ))) / (4 * (1 + rk k hk ^ 2))) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow ht0.le ht1 (by positivity)
      _ = Real.sin (Real.pi / (2 * (k : ℝ))) / (4 * (1 + rk k hk ^ 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le, mul_one_div_cancel hkpos.ne',
            Real.rpow_one]
  calc t ^ (1 / (k : ℝ)) * (1 + rk k hk ^ 2)
      ≤ (Real.sin (Real.pi / (2 * (k : ℝ))) / (4 * (1 + rk k hk ^ 2))) * (1 + rk k hk ^ 2) :=
        mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = Real.sin (Real.pi / (2 * (k : ℝ))) / 4 := by
        have hpos : (1 + rk k hk ^ 2) ≠ 0 := by positivity
        field_simp [hpos]

lemma inv_factorial_km_le {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (m : ℝ) ^ (k * m) / ((k * m).factorial : ℝ) ≤ (Real.exp 1 ^ k / (k : ℝ) ^ k) ^ m := by
  set N := k * m
  have hNpos : 0 < N := by positivity
  have hfac := Real.pow_div_factorial_le_exp (N : ℝ) (by positivity) N
  rw [← Real.exp_one_pow] at hfac
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hNr : (N : ℝ) = (k : ℝ) * (m : ℝ) := by dsimp [N]; push_cast; rfl
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [hNr, mul_pow] at hfac
  have h1 : (m : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp 1 ^ N / (k : ℝ) ^ N := by
    rw [div_le_div_iff₀ hfpos (by positivity)]
    rw [div_le_iff₀ hfpos] at hfac
    linarith
  refine h1.trans_eq ?_
  dsimp [N]
  rw [div_pow, ← pow_mul, ← pow_mul]

lemma A_R_eq_series_small {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht : t < r_small k hk) :
    A_R k hk t = 1 + ∑' n : ℕ, (-1 : ℝ) ^ n *
      (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)) *
      t ^ (n + 2) / ((k * (n + 2)).factorial : ℝ) := by
  have ht_small := r_small_pow_le hk ht0 ht
  have ht_rad : t ≤ (k : ℝ) ^ k / (4 * Real.exp 1 ^ k) := ht.le.trans (min_le_right _ _)
  have ht_ratio : Real.exp 1 ^ k * t / (k : ℝ) ^ k ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.exp 1 ^ k)).mp ht_rad
    linarith
  have hAC := A_C_eq_gaussian_small hk ht0 ht_small
  let g : ℕ → ℝ → ℂ := fun m x => (-(t : ℂ) * H_C k (x : ℂ)) ^ m / ((k * m).factorial : ℂ)
  have hg_meas : ∀ m : ℕ, AEStronglyMeasurable (g m) (gaussianReal 0 1) := fun m => by
    dsimp [g]
    exact (((continuous_const.mul ((H_C_continuous k).comp Complex.continuous_ofReal)).pow m).div_const
      _).aestronglyMeasurable
  -- Dominated bound on ∫⁻ ‖g m x‖ₑ for Fubini swap
  have hint_abs_H : ∀ m : ℕ, Integrable (fun x : ℝ => |OMA.S_mo_507347.H (2 * k) x| ^ m) (gaussianReal 0 1) := by
    intro m
    have hint_poly : ∀ d : ℕ, Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ d) (gaussianReal 0 1) := by
      intro d
      have h1 := OMA.R_mo_507347_R1_H2_R1.integrable_eval ((He (2 * k)) ^ d)
      refine (h1.div_const (Real.sqrt ((2 * k).factorial : ℝ) ^ d)).congr (ae_of_all _ fun x => ?_)
      simp [H_eq_he_div, he, div_pow]
    have hcont : Continuous (fun x : ℝ => |OMA.S_mo_507347.H (2 * k) x| ^ m) := by
      have hH : Continuous (OMA.S_mo_507347.H (2 * k)) := by
        have : OMA.S_mo_507347.H (2 * k) = fun x => (He (2 * k)).eval x / Real.sqrt ((2 * k).factorial : ℝ) :=
          funext (H_eq_he_div (2 * k))
        rw [this]; exact (He (2 * k)).continuous.div_const _
      exact (continuous_abs.comp hH).pow m
    rcases Nat.even_or_odd m with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine (hint_poly (p + p)).congr (ae_of_all _ fun x => ?_)
      dsimp only; rw [← two_mul, pow_mul, pow_mul, sq_abs]
    · refine ((integrable_const (1 : ℝ)).add (hint_poly (2 * p + 2))).mono' hcont.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      have hsq : (OMA.S_mo_507347.H (2 * k) x) ^ (2 * p + 2) = |OMA.S_mo_507347.H (2 * k) x| ^ (2 * p + 2) := by
        rw [show 2 * p + 2 = 2 * (p + 1) by omega, pow_mul, pow_mul, sq_abs]
      simp only [Pi.add_apply, hsq]
      by_cases h1 : |OMA.S_mo_507347.H (2 * k) x| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg _) h1 (n := 2 * p + 1),
          pow_nonneg (abs_nonneg (OMA.S_mo_507347.H (2 * k) x)) (2 * p + 2)]
      · push Not at h1
        have := pow_le_pow_right₀ h1.le (by omega : 2 * p + 1 ≤ 2 * p + 2)
        linarith
  have hmoment_abs : ∀ m : ℕ,
      (∫ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1)) * t ^ m /
        ((k * m).factorial : ℝ) ≤ (1 + ((m : ℝ) + 1) ^ k) * (1 / 4 : ℝ) ^ m + t ^ m / ((k * m).factorial : ℝ) := by
    intro m
    have hfac_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := by positivity
    rcases m with _ | _ | m
    · simp
    · have hle : ∀ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ 1 ≤ 1 + (OMA.S_mo_507347.H (2 * k) x) ^ 2 := by
        intro x; rw [pow_one]
        by_cases h1 : |OMA.S_mo_507347.H (2 * k) x| ≤ 1
        · linarith [sq_nonneg (OMA.S_mo_507347.H (2 * k) x)]
        · push Not at h1; nlinarith [sq_abs (OMA.S_mo_507347.H (2 * k) x)]
      have hint2 : Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ 2) (gaussianReal 0 1) := by
        refine (hint_abs_H 2).congr (ae_of_all _ fun x => sq_abs _)
      have hI : ∫ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ 1 ∂(gaussianReal 0 1) ≤
          1 + ∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ 2 ∂(gaussianReal 0 1) := by
        calc ∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ 1 ∂(gaussianReal 0 1)
            ≤ ∫ x, (1 + (OMA.S_mo_507347.H (2 * k) x) ^ 2) ∂(gaussianReal 0 1) :=
              integral_mono (hint_abs_H 1) ((integrable_const 1).add hint2) hle
          _ = 1 + ∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ 2 ∂(gaussianReal 0 1) := by
              rw [integral_add (integrable_const 1) hint2, integral_const]; simp
      have hmb := (abs_le.mp (OMA.R_mo_507347_R1_H2_R1.moment_bound k 0)).2
      simp only [Nat.cast_zero, zero_add, one_pow] at hmb
      have h1 : (∫ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ 1 ∂(gaussianReal 0 1)) * t ^ 1 /
          ((k * 1).factorial : ℝ) ≤ (1 + 1) * t ^ 1 / ((k * 1).factorial : ℝ) := by
        gcongr; linarith
      have hinv := inv_factorial_km_le (k := k) (m := 1) (by omega) le_rfl
      simp only [Nat.cast_one, one_pow, mul_one, pow_one] at hinv
      have hterm1 : t / ((k * 1).factorial : ℝ) ≤ 1 / 4 := by
        have h2 := mul_le_mul_of_nonneg_right hinv ht0.le
        have h3 : (Real.exp 1 ^ k / (k : ℝ) ^ k) * t = Real.exp 1 ^ k * t / (k : ℝ) ^ k := by ring
        have h4 : (1 / (k.factorial : ℝ)) * t = t / ((k * 1).factorial : ℝ) := by rw [mul_one]; ring
        linarith
      have hpow2 : (1 : ℝ) ≤ (1 + 1 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hq_le : (1 / 4 : ℝ) ≤ (1 + (1 + 1 : ℝ) ^ k) * (1 / 4 : ℝ) := by
        calc (1 / 4 : ℝ) = 1 * (1 / 4 : ℝ) := (one_mul _).symm
          _ ≤ (1 + (1 + 1 : ℝ) ^ k) * (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      calc _ ≤ (1 + 1) * t ^ 1 / ((k * 1).factorial : ℝ) := h1
        _ = t / ((k * 1).factorial : ℝ) + t / ((k * 1).factorial : ℝ) := by rw [pow_one]; ring
        _ ≤ 1 / 4 + t ^ 1 / ((k * 1).factorial : ℝ) := by rw [pow_one]; linarith
        _ ≤ (1 + ((1 : ℕ) + 1 : ℝ) ^ k) * (1 / 4 : ℝ) ^ 1 + t ^ 1 / ((k * 1).factorial : ℝ) := by
            push_cast; simp only [pow_one]; linarith
    · set M := m + 2
      have hM1 : 1 ≤ M := by omega
      rcases Nat.even_or_odd M with ⟨p, hMp⟩ | ⟨p, hMp⟩
      · have hI_eq : ∫ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ M ∂(gaussianReal 0 1) =
            ∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ M ∂(gaussianReal 0 1) := by
          congr 1; funext x; rw [hMp, ← two_mul, pow_mul, pow_mul, sq_abs]
        have hmb := (abs_le.mp (OMA.R_mo_507347_R1_H2_R1.moment_bound k m)).2
        have hM_ge : ((m : ℝ) + 1) ^ (k * M) ≤ (M : ℝ) ^ (k * M) := by
          apply pow_le_pow_left₀ (by positivity)
          dsimp [M]; push_cast; linarith
        have hinv := inv_factorial_km_le (k := k) (m := M) (by omega) hM1
        have hprod : (∫ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ M ∂(gaussianReal 0 1)) * t ^ M /
            ((k * M).factorial : ℝ) ≤ (1 / 4 : ℝ) ^ M := by
          rw [hI_eq]
          calc (∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ M ∂(gaussianReal 0 1)) * t ^ M / ((k * M).factorial : ℝ)
              ≤ (M : ℝ) ^ (k * M) * t ^ M / ((k * M).factorial : ℝ) := by
                gcongr; exact hmb.trans hM_ge
            _ = ((M : ℝ) ^ (k * M) / ((k * M).factorial : ℝ)) * t ^ M := by ring
            _ ≤ (Real.exp 1 ^ k / (k : ℝ) ^ k) ^ M * t ^ M :=
                mul_le_mul_of_nonneg_right hinv (pow_nonneg ht0.le M)
            _ = (Real.exp 1 ^ k * t / (k : ℝ) ^ k) ^ M := by rw [← mul_pow]; congr 1; ring
            _ ≤ (1 / 4 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) ht_ratio M
        have hnn1 : 0 ≤ ((M : ℝ) + 1) ^ k * (1 / 4 : ℝ) ^ M := by positivity
        have hnn2 : 0 ≤ t ^ M / ((k * M).factorial : ℝ) := by positivity
        linarith
      · have hint_even : Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ (M + 1)) (gaussianReal 0 1) := by
          refine (hint_abs_H (M + 1)).congr (ae_of_all _ fun x => ?_)
          dsimp only; rw [show M + 1 = 2 * (p + 1) by omega, pow_mul, pow_mul, sq_abs]
        have hle : ∀ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ M ≤
            1 + (OMA.S_mo_507347.H (2 * k) x) ^ (M + 1) := by
          intro x
          have hev : (OMA.S_mo_507347.H (2 * k) x) ^ (M + 1) =
              |OMA.S_mo_507347.H (2 * k) x| ^ (M + 1) := by
            rw [show M + 1 = 2 * (p + 1) by omega, pow_mul, pow_mul, sq_abs]
          rw [hev]
          by_cases h1 : |OMA.S_mo_507347.H (2 * k) x| ≤ 1
          · linarith [pow_le_one₀ (abs_nonneg _) h1 (n := M),
              pow_nonneg (abs_nonneg (OMA.S_mo_507347.H (2 * k) x)) (M + 1)]
          · push Not at h1
            linarith [pow_le_pow_right₀ h1.le (by omega : M ≤ M + 1)]
        have hI : ∫ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ^ M ∂(gaussianReal 0 1) ≤
            1 + ∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ (M + 1) ∂(gaussianReal 0 1) := by
          calc ∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ M ∂(gaussianReal 0 1)
              ≤ ∫ x, (1 + (OMA.S_mo_507347.H (2 * k) x) ^ (M + 1)) ∂(gaussianReal 0 1) :=
                integral_mono (hint_abs_H M) ((integrable_const 1).add hint_even) hle
            _ = 1 + ∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (M + 1) ∂(gaussianReal 0 1) := by
                rw [integral_add (integrable_const 1) hint_even, integral_const]; simp
        have hmb := (abs_le.mp (OMA.R_mo_507347_R1_H2_R1.moment_bound k (m + 1))).2
        have hM_eq : (m + 1 : ℕ) + 2 = M + 1 := by omega
        rw [hM_eq] at hmb
        have hM_pow : (((m + 1 : ℕ) : ℝ) + 1) ^ (k * (M + 1)) = (M : ℝ) ^ k * (M : ℝ) ^ (k * M) := by
          have h1 : (((m + 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by dsimp [M]; push_cast; ring
          rw [h1, mul_add, mul_one, pow_add, mul_comm]
        rw [hM_pow] at hmb
        have hinv := inv_factorial_km_le (k := k) (m := M) (by omega) hM1
        have hprod2 : (M : ℝ) ^ k * (M : ℝ) ^ (k * M) * t ^ M / ((k * M).factorial : ℝ) ≤
            (M : ℝ) ^ k * (1 / 4 : ℝ) ^ M := by
          calc (M : ℝ) ^ k * (M : ℝ) ^ (k * M) * t ^ M / ((k * M).factorial : ℝ)
              = (M : ℝ) ^ k * (((M : ℝ) ^ (k * M) / ((k * M).factorial : ℝ)) * t ^ M) := by ring
            _ ≤ (M : ℝ) ^ k * ((Real.exp 1 ^ k / (k : ℝ) ^ k) ^ M * t ^ M) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (pow_nonneg ht0.le M))
                  (by positivity)
            _ = (M : ℝ) ^ k * (Real.exp 1 ^ k * t / (k : ℝ) ^ k) ^ M := by
                rw [← mul_pow]; congr 2; ring
            _ ≤ (M : ℝ) ^ k * (1 / 4 : ℝ) ^ M :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht_ratio M) (by positivity)
        have hMk_le : (M : ℝ) ^ k ≤ ((M : ℝ) + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        calc (∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ M ∂(gaussianReal 0 1)) * t ^ M / ((k * M).factorial : ℝ)
            ≤ (1 + (M : ℝ) ^ k * (M : ℝ) ^ (k * M)) * t ^ M / ((k * M).factorial : ℝ) := by
              gcongr; linarith
          _ = t ^ M / ((k * M).factorial : ℝ) +
              (M : ℝ) ^ k * (M : ℝ) ^ (k * M) * t ^ M / ((k * M).factorial : ℝ) := by ring
          _ ≤ t ^ M / ((k * M).factorial : ℝ) + (M : ℝ) ^ k * (1 / 4 : ℝ) ^ M := by linarith
          _ ≤ (1 + ((M : ℝ) + 1) ^ k) * (1 / 4 : ℝ) ^ M + t ^ M / ((k * M).factorial : ℝ) := by
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) M]
  have hsum_dom : Summable (fun m : ℕ =>
      (1 + ((m : ℝ) + 1) ^ k) * (1 / 4 : ℝ) ^ m + t ^ m / ((k * m).factorial : ℝ)) := by
    have hs1 : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hs2 : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ k * (1 / 4 : ℝ) ^ m) := by
      have hexp12 : Real.exp (1 / 2) ≤ 2 := by
        have h2 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      have hgeom : Summable (fun m : ℕ => (2 ^ k * (k.factorial : ℝ) * Real.exp (1 / 2)) * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hgeom
      have hpf := Real.pow_div_factorial_le_exp (((m : ℝ) + 1) / 2) (by positivity) k
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      rw [div_le_iff₀ hfac, div_pow] at hpf
      have hmk : ((m : ℝ) + 1) ^ k ≤ 2 ^ k * (k.factorial : ℝ) * Real.exp (((m : ℝ) + 1) / 2) := by
        have h2k : (0 : ℝ) < 2 ^ k := by positivity
        rw [div_le_iff₀ h2k] at hpf; linarith
      have hexp_split : Real.exp (((m : ℝ) + 1) / 2) ≤ Real.exp (1 / 2) * 2 ^ m := by
        rw [show ((m : ℝ) + 1) / 2 = (1 / 2 : ℝ) + (m : ℝ) * (1 / 2) by ring, Real.exp_add,
          Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp12 m)
          (Real.exp_pos _).le
      calc ((m : ℝ) + 1) ^ k * (1 / 4 : ℝ) ^ m
          ≤ (2 ^ k * (k.factorial : ℝ) * (Real.exp (1 / 2) * 2 ^ m)) * (1 / 4 : ℝ) ^ m := by
            have := hmk.trans (mul_le_mul_of_nonneg_left hexp_split (by positivity))
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = (2 ^ k * (k.factorial : ℝ) * Real.exp (1 / 2)) * (2 * (1 / 4 : ℝ)) ^ m := by
            rw [mul_pow]; ring
        _ = (2 ^ k * (k.factorial : ℝ) * Real.exp (1 / 2)) * (1 / 2 : ℝ) ^ m := by norm_num
    have hs3 : Summable (fun m : ℕ => t ^ m / ((k * m).factorial : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
        (Real.summable_pow_div_factorial t)
      exact div_le_div_of_nonneg_left (pow_nonneg ht0.le m) (by positivity)
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_mul_of_pos_left m (by omega))))
    have hs12 : Summable (fun m : ℕ => (1 + ((m : ℝ) + 1) ^ k) * (1 / 4 : ℝ) ^ m) :=
      (hs1.add hs2).congr fun m => by ring
    exact hs12.add hs3
  have htsum_ne_top : ∑' m : ℕ, ∫⁻ x : ℝ, ‖g m x‖ₑ ∂(gaussianReal 0 1) ≠ ⊤ := by
    have hle : ∀ m : ℕ, ∫⁻ x : ℝ, ‖g m x‖ₑ ∂(gaussianReal 0 1) ≤
        ENNReal.ofReal ((1 + ((m : ℝ) + 1) ^ k) * (1 / 4 : ℝ) ^ m + t ^ m / ((k * m).factorial : ℝ)) := by
      intro m
      have hnorm : ∀ x : ℝ, ‖g m x‖ = |OMA.S_mo_507347.H (2 * k) x| ^ m * t ^ m / ((k * m).factorial : ℝ) := by
        intro x; dsimp [g]
        rw [H_C_ofReal, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht0.le, Real.norm_eq_abs, Complex.norm_natCast, mul_pow, mul_comm]
      have hgm_int : Integrable (fun x : ℝ => ‖g m x‖) (gaussianReal 0 1) := by
        simp_rw [hnorm]
        exact ((hint_abs_H m).mul_const (t ^ m)).div_const _
      rw [← ofReal_integral_norm_eq_lintegral_enorm ((hgm_int.mono' (hg_meas m) (ae_of_all _ fun _ => le_rfl)))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [hnorm]
      rw [integral_div, integral_mul_const]
      exact hmoment_abs m
    refine ne_top_of_le_ne_top
      (b := ENNReal.ofReal (∑' m : ℕ, ((1 + ((m : ℝ) + 1) ^ k) * (1 / 4 : ℝ) ^ m +
        t ^ m / ((k * m).factorial : ℝ)))) ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_dom]
    exact ENNReal.tsum_le_tsum hle
  have hswap := MeasureTheory.integral_tsum hg_meas htsum_ne_top
  have hAC_tsum : A_C k hk (t : ℂ) = ∑' m : ℕ, ∫ x : ℝ, g m x ∂(gaussianReal 0 1) := by
    rw [hAC, ← hswap]; rfl
  have hterm_C : ∀ m : ℕ, ∫ x : ℝ, g m x ∂(gaussianReal 0 1) =
      (((-1 : ℝ) ^ m * (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1)) *
        t ^ m / ((k * m).factorial : ℝ) : ℝ) : ℂ) := by
    intro m
    have hpt : ∀ x : ℝ, g m x =
        ((((-1 : ℝ) ^ m * t ^ m / ((k * m).factorial : ℝ) : ℝ) : ℂ)) *
          (((OMA.S_mo_507347.H (2 * k) x ^ m : ℝ) : ℂ)) := fun x => by
      dsimp [g]; rw [H_C_ofReal]; push_cast
      have : -(t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ) = (-1 : ℂ) * (t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ) := by
        ring
      rw [this, mul_pow, mul_pow]; ring
    have hint_m : Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) (gaussianReal 0 1) := by
      have h1 := OMA.R_mo_507347_R1_H2_R1.integrable_eval ((He (2 * k)) ^ m)
      refine (h1.div_const (Real.sqrt ((2 * k).factorial : ℝ) ^ m)).congr (ae_of_all _ fun x => ?_)
      simp [H_eq_he_div, he, div_pow]
    have hofR := Complex.ofRealCLM.integral_comp_comm hint_m
    simp only [Complex.ofRealCLM_apply] at hofR
    simp_rw [hpt, integral_const_mul]
    rw [hofR]
    push_cast; ring
  have hsum_R : Summable (fun m : ℕ => (-1 : ℝ) ^ m *
      (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1)) *
      t ^ m / ((k * m).factorial : ℝ)) := by
    refine Summable.of_norm_bounded hsum_dom fun m => ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg ht0.le m), abs_of_pos (by positivity : (0 : ℝ) < ((k * m).factorial : ℝ))]
    calc |∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1)| * t ^ m / ((k * m).factorial : ℝ)
        ≤ (∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1)) * t ^ m / ((k * m).factorial : ℝ) := by
          gcongr
          calc |∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1)|
              = ‖∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ x, ‖(OMA.S_mo_507347.H (2 * k) x) ^ m‖ ∂(gaussianReal 0 1) := norm_integral_le_integral_norm _
            _ = ∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1) := by
                congr 1; funext x; rw [norm_pow, Real.norm_eq_abs]
      _ ≤ _ := hmoment_abs m
  dsimp [A_R]
  rw [hAC_tsum]
  simp_rw [hterm_C]
  have hof : (∑' m : ℕ, (((-1 : ℝ) ^ m *
        (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1)) *
        t ^ m / ((k * m).factorial : ℝ) : ℝ) : ℂ)) =
      ((∑' m : ℕ, (-1 : ℝ) ^ m *
        (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1)) *
        t ^ m / ((k * m).factorial : ℝ) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hsum_R).symm
  rw [hof, Complex.ofReal_re]
  have hsum1 : Summable (fun m : ℕ => (-1 : ℝ) ^ (m + 1) *
      (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ (m + 1) ∂(gaussianReal 0 1)) *
      t ^ (m + 1) / ((k * (m + 1)).factorial : ℝ)) := (summable_nat_add_iff 1).mpr hsum_R
  rw [hsum_R.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have hm0 : (-1 : ℝ) ^ 0 * (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ 0 ∂(gaussianReal 0 1)) *
      t ^ 0 / ((k * 0).factorial : ℝ) = 1 := by
    simp [integral_const, Measure.real]
  have hm1 : (-1 : ℝ) ^ 1 * (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ 1 ∂(gaussianReal 0 1)) *
      t ^ 1 / ((k * 1).factorial : ℝ) = 0 := by
    simp only [pow_one, integral_H_one_eq_zero (by omega : 1 ≤ k), mul_zero, zero_mul, zero_div]
  rw [hm0, hm1, zero_add]
  congr 1; congr 1; funext n
  have hneg : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by rw [pow_succ, pow_succ]; ring
  rw [hneg]

/-- Global differential identity: for any real-analytic continuation `F` on `[0, ∞)` agreeing with
the Hermite-moment series wherever it converges, `t * deriv F t - F t = 2k * (A_R t - 1) - 1`
for all `t > 0`. -/
lemma t_mul_deriv_F_sub_F_eq {k : ℕ} (hk : 3 ≤ k) {F : ℝ → ℝ}
    (hFan : AnalyticOnNhd ℝ F (Set.Ici 0))
    (hFeq : ∀ t : ℝ, 0 ≤ t → Summable (fun n => OMA.S_mo_507347.term k n t) →
      F t = 1 + 2 * (k : ℝ) * ∑' n, OMA.S_mo_507347.term k n t) :
    ∀ t : ℝ, 0 < t → t * deriv F t - F t = 2 * (k : ℝ) * (A_R k hk t - 1) - 1 := by
  let D : ℝ → ℝ := fun u => (F u - 1) / u
  have hD_an : AnalyticOnNhd ℝ D (Set.Ioi 0) := fun u hu =>
    ((hFan u (Set.mem_Ioi.mp hu).le).sub analyticAt_const).div analyticAt_id (Set.mem_Ioi.mp hu).ne'
  have hdD_an : AnalyticOnNhd ℝ (deriv D) (Set.Ioi 0) := hD_an.deriv
  have hRHS_an : AnalyticOnNhd ℝ (fun u : ℝ => 2 * (k : ℝ) * (A_R k hk u - 1) / u ^ 2) (Set.Ioi 0) :=
    fun u hu => (analyticAt_const.mul ((A_R_analyticOnNhd hk u hu).sub analyticAt_const)).div
      (analyticAt_id.pow 2) (pow_ne_zero 2 (Set.mem_Ioi.mp hu).ne')
  set r₀ : ℝ := r_small k hk
  have hr₀_pos : 0 < r₀ := r_small_pos hk
  have hsmall_eq : ∀ u ∈ Set.Ioo (0 : ℝ) r₀,
      deriv D u = 2 * (k : ℝ) * (A_R k hk u - 1) / u ^ 2 := by
    intro u hu
    let g : ℕ → ℝ → ℝ := fun n t =>
      (-1 : ℝ) ^ n * OMA.S_mo_507347.c k n / ((k * n + 2 * k).factorial : ℝ) * t ^ (n + 1)
    let g' : ℕ → ℝ → ℝ := fun n t =>
      (-1 : ℝ) ^ n * (∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)) /
        ((k * (n + 2)).factorial : ℝ) * t ^ n
    let bd : ℕ → ℝ := fun n => (Real.exp 1 ^ k / (k : ℝ) ^ k) ^ 2 * (1 / 4 : ℝ) ^ n
    have hbd_sum : Summable bd :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have ht_sum : ∀ t ∈ Set.Ioo (0 : ℝ) r₀, Summable (fun n => OMA.S_mo_507347.term k n t) := by
      intro t ht
      have ht_rad : t ≤ (k : ℝ) ^ k / (4 * Real.exp 1 ^ k) := ht.2.le.trans (min_le_right _ _)
      have hq : Real.exp 1 ^ k * ((k : ℝ) ^ k / (4 * Real.exp 1 ^ k)) / (k : ℝ) ^ k = 1 / 4 := by
        have h1 : (0 : ℝ) < (k : ℝ) ^ k := by positivity
        have h2 : (0 : ℝ) < Real.exp 1 ^ k := by positivity
        field_simp [h1.ne', h2.ne']
      refine Summable.of_norm_bounded (g := fun n => (1 / 4 : ℝ) ^ (n + 2)) ?_ fun n => ?_
      · simp_rw [pow_add]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
      · rw [Real.norm_eq_abs, ← hq]
        exact OMA.R_mo_507347_R1_H2_R1.term_bound k n (by omega) t _ ht.1.le ht_rad
          (OMA.R_mo_507347_R1_H2_R1.moment_bound k n)
    have hD_eq : ∀ t ∈ Set.Ioo (0 : ℝ) r₀, D t = 2 * (k : ℝ) * ∑' n, g n t := by
      intro t ht
      dsimp [D]
      rw [hFeq t ht.1.le (ht_sum t ht)]
      have hterm : ∀ n, OMA.S_mo_507347.term k n t = t * g n t := fun n => by
        unfold OMA.S_mo_507347.term; dsimp [g]; rw [pow_succ]; ring
      simp_rw [hterm, tsum_mul_left]
      field_simp [ht.1.ne']; ring
    have hg_deriv : ∀ n t, t ∈ Set.Ioo (0 : ℝ) r₀ → HasDerivAt (g n) (g' n t) t := by
      intro n t _
      dsimp [g, g']
      have hpow := (hasDerivAt_pow (n + 1) t).const_mul
        ((-1 : ℝ) ^ n * OMA.S_mo_507347.c k n / ((k * n + 2 * k).factorial : ℝ))
      refine hpow.congr_deriv ?_
      unfold OMA.S_mo_507347.c
      rw [show k * n + 2 * k = k * (n + 2) by ring]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hn1]
    have hg'_bound : ∀ n t, t ∈ Set.Ioo (0 : ℝ) r₀ → ‖g' n t‖ ≤ bd n := by
      intro n t ht
      dsimp [g', bd]
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((k * (n + 2)).factorial : ℝ)),
        abs_of_nonneg (pow_nonneg ht.1.le n)]
      have hmb := OMA.R_mo_507347_R1_H2_R1.moment_bound k n
      have hle_M : ((n : ℝ) + 1) ^ (k * (n + 2)) ≤ ((n + 2 : ℕ) : ℝ) ^ (k * (n + 2)) := by
        apply pow_le_pow_left₀ (by positivity); push_cast; linarith
      have hinv := inv_factorial_km_le (k := k) (m := n + 2) (by omega) (by omega)
      have hrad : t ≤ (k : ℝ) ^ k / (4 * Real.exp 1 ^ k) := ht.2.le.trans (min_le_right _ _)
      have hratio : Real.exp 1 ^ k * t / (k : ℝ) ^ k ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.exp 1 ^ k)).mp hrad
        linarith
      calc |∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)| /
            ((k * (n + 2)).factorial : ℝ) * t ^ n
          ≤ (((n + 2 : ℕ) : ℝ) ^ (k * (n + 2)) / ((k * (n + 2)).factorial : ℝ)) * t ^ n :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hmb.trans hle_M) (by positivity))
              (pow_nonneg ht.1.le n)
        _ ≤ (Real.exp 1 ^ k / (k : ℝ) ^ k) ^ (n + 2) * t ^ n :=
            mul_le_mul_of_nonneg_right hinv (pow_nonneg ht.1.le n)
        _ = (Real.exp 1 ^ k / (k : ℝ) ^ k) ^ 2 * (Real.exp 1 ^ k * t / (k : ℝ) ^ k) ^ n := by
            rw [pow_add, mul_comm ((Real.exp 1 ^ k / (k : ℝ) ^ k) ^ n), mul_assoc, ← mul_pow]
            congr 2; ring
        _ ≤ (Real.exp 1 ^ k / (k : ℝ) ^ k) ^ 2 * (1 / 4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg (mul_nonneg (by positivity) ht.1.le) (by positivity)) hratio n)
              (by positivity)
    have hg_sum_mid : Summable (fun n => g n (r₀ / 2)) := by
      have h1 := ht_sum (r₀ / 2) ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩
      have h2 : (fun n => g n (r₀ / 2)) = fun n => (r₀ / 2)⁻¹ * OMA.S_mo_507347.term k n (r₀ / 2) := by
        funext n; unfold OMA.S_mo_507347.term; dsimp [g]
        have hne : r₀ / 2 ≠ 0 := (half_pos hr₀_pos).ne'
        rw [pow_succ (r₀ / 2) (n + 1)]
        field_simp [hne]
      rw [h2]; exact h1.mul_left _
    have hts_deriv := hasDerivAt_tsum_of_isPreconnected hbd_sum isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩ hg_sum_mid hu
    have hD_deriv : HasDerivAt D (2 * (k : ℝ) * ∑' n, g' n u) u := by
      refine (hts_deriv.const_mul (2 * (k : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
      exact hD_eq t ht
    rw [hD_deriv.deriv, A_R_eq_series_small hk hu.1 hu.2]
    have hmul_u2 : u ^ 2 * ∑' n, g' n u =
        ∑' n : ℕ, (-1 : ℝ) ^ n *
          (∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)) *
          u ^ (n + 2) / ((k * (n + 2)).factorial : ℝ) := by
      rw [← tsum_mul_left]; congr 1; funext n; dsimp [g']; rw [pow_add]; ring
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.1.ne'
    rw [add_sub_cancel_left, ← hmul_u2]
    field_simp [hu.1.ne']
  have hev : deriv D =ᶠ[nhds (r₀ / 2)] fun u : ℝ => 2 * (k : ℝ) * (A_R k hk u - 1) / u ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show r₀ / 2 ∈ Set.Ioo (0 : ℝ) r₀ from
      ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩)] with u hu
    exact hsmall_eq u hu
  have hEqOn : Set.EqOn (deriv D) (fun u : ℝ => 2 * (k : ℝ) * (A_R k hk u - 1) / u ^ 2) (Set.Ioi 0) :=
    hdD_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_Ioi (half_pos hr₀_pos) hev
  intro t ht
  have hD_at : HasDerivAt D ((deriv F t * t - (F t - 1) * 1) / t ^ 2) t :=
    (((hFan t ht.le).differentiableAt.hasDerivAt.sub_const 1).div (hasDerivAt_id t) ht.ne')
  have heq := hD_at.deriv.symm.trans (hEqOn ht)
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  have hmul := congrArg (· * t ^ 2) heq
  rw [div_mul_cancel₀ _ ht2, div_mul_cancel₀ _ ht2] at hmul
  linarith

/-! ### Section 5: Asymptotic lower bound on A_R and final proof of H1 -/

set_option maxHeartbeats 800000 in
lemma A_R_asymptotic_lower {k : ℕ} (hk : 3 ≤ k) :
    ∃ c₀ C₁ C₂ γ lam : ℝ, 0 < c₀ ∧ 0 ≤ γ ∧ γ < lam ∧
      ∀ t : ℝ, 0 < t →
        c₀ * Real.exp (lam * t ^ (1 / (k : ℝ))) - C₁ * Real.exp (γ * t ^ (1 / (k : ℝ))) - C₂ ≤
          A_R k hk t := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hMin_lt : M_in k hk ^ (1 / (k : ℝ)) < M_neg k hk ^ (1 / (k : ℝ)) :=
    Real.rpow_lt_rpow (M_in_nonneg hk) (M_in_lt_M_neg hk) (by positivity)
  have hcos_lt : max (Real.cos (2 * Real.pi / (k : ℝ))) 0 < 1 := by
    refine max_lt ?_ zero_lt_one
    have h1 : 0 < 2 * Real.pi / (k : ℝ) := by positivity
    have h2 : 2 * Real.pi / (k : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hkpos]
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2.le⟩ h1
    rwa [Real.cos_zero] at this
  have hMneg_rpow_pos : 0 < M_neg k hk ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos (M_neg_pos hk) _
  let γ : ℝ := max (M_in k hk ^ (1 / (k : ℝ)))
    (max (Real.cos (2 * Real.pi / (k : ℝ))) 0 * M_neg k hk ^ (1 / (k : ℝ)))
  have hγ_nn : 0 ≤ γ := le_trans (Real.rpow_nonneg (M_in_nonneg hk) _) (le_max_left _ _)
  have hγ_lt : γ < M_neg k hk ^ (1 / (k : ℝ)) :=
    max_lt hMin_lt (by nlinarith)
  let lam : ℝ := (γ + M_neg k hk ^ (1 / (k : ℝ))) / 2
  have hγ_lt_lam : γ < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < M_neg k hk ^ (1 / (k : ℝ)) := by dsimp [lam]; linarith
  -- By continuity at c_neg ∈ (rk1, rk), find subinterval [a, b] ⊆ (rk1, rk) where (-H)^(1/k) ≥ lam
  have hH_cont : Continuous (fun x : ℝ => (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ))) := by
    have h1 : Continuous (fun x : ℝ => -OMA.S_mo_507347.H (2 * k) x) := by
      have : (fun x : ℝ => -OMA.S_mo_507347.H (2 * k) x) =
          fun x => -((He (2 * k)).eval x / Real.sqrt ((2 * k).factorial : ℝ)) :=
        funext fun x => by rw [H_eq_he_div]; rfl
      rw [this]; exact ((He (2 * k)).continuous.div_const _).neg
    exact h1.rpow_const fun _ => Or.inr (by positivity)
  have hopen_nb : IsOpen {x : ℝ | lam < (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ))} :=
    isOpen_lt continuous_const hH_cont
  have hc_mem : c_neg k hk ∈ Set.Ioo (rk1 k hk) (rk k hk) ∩
      {x : ℝ | lam < (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ))} :=
    ⟨(c_neg_spec hk).1, hlam_lt⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter hopen_nb) (c_neg k hk) hc_mem
  let a : ℝ := c_neg k hk - δ / 2
  let b : ℝ := c_neg k hk + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hab_sub : ∀ x ∈ Set.Icc a b, x ∈ Set.Ioo (rk1 k hk) (rk k hk) ∧
      lam < (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) := by
    intro x hx
    refine hδ_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have ha_ge : rk1 k hk ≤ a := (hab_sub a ⟨le_rfl, hab.le⟩).1.1.le
  have hb_le : b ≤ rk k hk := (hab_sub b ⟨hab.le, le_rfl⟩).1.2.le
  -- Constant bounds for the O(1) ray integrals
  set c_sin : ℝ := Real.sin (Real.pi / (2 * (k : ℝ))) / 2
  have hc_sin_pos : 0 < c_sin := half_pos (sin_pi_div_two_k_pos hk)
  let I_ray_bd : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-c_sin * s ^ 2)
  let I_B_bd : ℝ := ∫ x in Set.Ioi (rk k hk), Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hI_ray_nn : 0 ≤ I_ray_bd := setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  have hI_B_nn : 0 ≤ I_B_bd := setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  set K_fac : ℝ := 2 / Real.sqrt (2 * Real.pi)
  have hK_pos : 0 < K_fac := div_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity))
  refine ⟨K_fac * (1 / (k : ℝ)) * (b - a) * Real.exp (-(rk k hk) ^ 2 / 2),
    K_fac * (rk1 k hk + (rk k hk - rk1 k hk) + rk k hk),
    K_fac * (I_ray_bd + I_B_bd), γ, lam, ?_, hγ_nn, hγ_lt_lam, ?_⟩
  · exact mul_pos (mul_pos (mul_pos hK_pos (by positivity)) (sub_pos.mpr hab)) (Real.exp_pos _)
  intro t ht
  set s : ℝ := t ^ (1 / (k : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht _
  -- 1. Lower bound on (A_mid k hk t).re
  have hAmid_re : (A_mid k hk (t : ℂ)).re =
      K_fac * ∫ x in (0 : ℝ)..(rk k hk),
        (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2) := by
    dsimp [A_mid, K_fac]
    have hconst : (2 / (Real.sqrt (2 * Real.pi) : ℂ)) = ((2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hconst, Complex.re_ofReal_mul]
    congr 1
    have hint_mid : IntervalIntegrable
        (fun x : ℝ => E_k k (-(t : ℂ) * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2)))
        volume 0 (rk k hk) := by
      have hcont : Continuous (fun x : ℝ => E_k k (-(t : ℂ) * H_C k (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))) :=
        ((E_k_differentiable (by omega)).continuous.comp (continuous_const.mul ((H_C_continuous k).comp
          Complex.continuous_ofReal))).mul
          (Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).div_const 2).neg))
      exact hcont.intervalIntegrable _ _
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint_mid
    simp only [Complex.reCLM_apply] at hre_int
    rw [← hre_int]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hexp : Complex.exp (-((x : ℂ) ^ 2 / 2)) = ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hEk_re_cont : Continuous (fun x : ℝ => (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2)) :=
    (Complex.continuous_re.comp ((E_k_differentiable (by omega)).continuous.comp
      (continuous_const.mul ((H_C_continuous k).comp Complex.continuous_ofReal)))).mul
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))
  have hmid_split : ∫ x in (0 : ℝ)..(rk k hk),
        (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2) =
      (∫ x in (0 : ℝ)..(rk1 k hk), (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2)) +
      (∫ x in (rk1 k hk)..(rk k hk), (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hEk_re_cont.intervalIntegrable _ _) (hEk_re_cont.intervalIntegrable _ _)).symm
  -- 1a. Bound on [0, rk1]
  have hmid_inner : -(rk1 k hk * Real.exp (γ * s)) ≤
      ∫ x in (0 : ℝ)..(rk1 k hk), (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2) := by
    have hpt_inner : ∀ x ∈ Set.uIoc (0 : ℝ) (rk1 k hk),
        ‖(E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2)‖ ≤ Real.exp (γ * s) := by
      intro x hx
      rw [Set.uIoc_of_le (rk1_pos hk).le] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hre_le : |(E_k k (-(t : ℂ) * H_C k (x : ℂ))).re| ≤ Real.exp (γ * s) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [H_C_ofReal]
        have hcast : -(t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ) =
            ((-(t * OMA.S_mo_507347.H (2 * k) x) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast]
        refine (norm_E_k_le_exp (by omega) _).trans (Real.exp_le_exp.mpr ?_)
        rw [abs_neg, abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _), mul_comm]
        have h1 : |OMA.S_mo_507347.H (2 * k) x| ^ (1 / (k : ℝ)) ≤ M_in k hk ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_H_le_M_in hk ⟨hx.1.le, hx.2⟩) (by positivity)
        exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) hs_pos.le
      calc |(E_k k (-(t : ℂ) * H_C k (x : ℂ))).re| * Real.exp (-x ^ 2 / 2)
          ≤ Real.exp (γ * s) * 1 := mul_le_mul hre_le hexp1 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (γ * s) := mul_one _
    have habs : |∫ x in (0 : ℝ)..(rk1 k hk),
        (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2)| ≤ rk1 k hk * Real.exp (γ * s) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt_inner
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (rk1_pos hk), mul_comm] at h1
      exact h1
    linarith [neg_abs_le (∫ x in (0 : ℝ)..(rk1 k hk),
      (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2))]
  -- 1b. Lower bound on [rk1, rk]
  have hmid_lobe : (1 / (k : ℝ)) * (b - a) * Real.exp (-(rk k hk) ^ 2 / 2) * Real.exp (lam * s) -
      (rk k hk - rk1 k hk) * Real.exp (γ * s) ≤
      ∫ x in (rk1 k hk)..(rk k hk), (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2) := by
    let lower_fn : ℝ → ℝ := fun x =>
      ((1 / (k : ℝ)) * Real.exp ((-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) * s) -
        Real.exp (γ * s)) * Real.exp (-x ^ 2 / 2)
    have hlow_cont : Continuous lower_fn :=
      ((continuous_const.mul (Real.continuous_exp.comp (hH_cont.mul continuous_const))).sub
        continuous_const).mul (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))
    have hpt_ge : ∀ x ∈ Set.Icc (rk1 k hk) (rk k hk),
        lower_fn x ≤ (E_k k (-(t : ℂ) * H_C k (x : ℂ))).re * Real.exp (-x ^ 2 / 2) := by
      intro x hx
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hHb := H_lobe_bounds hk hx
      rw [H_C_ofReal]
      have hcast : -(t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ) =
          (((t * (-OMA.S_mo_507347.H (2 * k) x)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast]
      have hEk_low := E_k_real_lower hk (mul_nonneg ht.le hHb.1)
      have hrpow : (t * (-OMA.S_mo_507347.H (2 * k) x)) ^ (1 / (k : ℝ)) =
          (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) * s := by
        rw [Real.mul_rpow ht.le hHb.1, mul_comm]
      rw [hrpow] at hEk_low
      have herr_le : max (Real.cos (2 * Real.pi / (k : ℝ))) 0 *
          ((-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) * s) ≤ γ * s := by
        have h1 : (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) ≤ M_neg k hk ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow hHb.1 hHb.2 (by positivity)
        have h2 : max (Real.cos (2 * Real.pi / (k : ℝ))) 0 *
            (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) ≤ γ :=
          (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)).trans (le_max_right _ _)
        calc max (Real.cos (2 * Real.pi / (k : ℝ))) 0 *
              ((-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) * s)
            = (max (Real.cos (2 * Real.pi / (k : ℝ))) 0 *
                (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ))) * s := by ring
          _ ≤ γ * s := mul_le_mul_of_nonneg_right h2 hs_pos.le
      linarith [Real.exp_le_exp.mpr herr_le]
    have hint_ge := intervalIntegral.integral_mono_on (μ := volume) (rk1_lt_rk hk).le
      (hlow_cont.intervalIntegrable _ _) (hEk_re_cont.intervalIntegrable _ _) hpt_ge
    let main_fn : ℝ → ℝ := fun x =>
      (1 / (k : ℝ)) * Real.exp ((-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) * s) * Real.exp (-x ^ 2 / 2)
    let err_fn : ℝ → ℝ := fun x => Real.exp (γ * s) * Real.exp (-x ^ 2 / 2)
    have hmain_cont : Continuous main_fn :=
      ((continuous_const.mul (Real.continuous_exp.comp (hH_cont.mul continuous_const))).mul
        (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)))
    have herr_cont : Continuous err_fn :=
      continuous_const.mul (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))
    have hlow_eq : ∫ x in (rk1 k hk)..(rk k hk), lower_fn x =
        (∫ x in (rk1 k hk)..(rk k hk), main_fn x) - ∫ x in (rk1 k hk)..(rk k hk), err_fn x := by
      rw [← intervalIntegral.integral_sub (hmain_cont.intervalIntegrable _ _) (herr_cont.intervalIntegrable _ _)]
      congr 1; funext x; dsimp [lower_fn, main_fn, err_fn]; ring
    have herr_ub : ∫ x in (rk1 k hk)..(rk k hk), err_fn x ≤ (rk k hk - rk1 k hk) * Real.exp (γ * s) := by
      calc ∫ x in (rk1 k hk)..(rk k hk), err_fn x
          ≤ ∫ _x in (rk1 k hk)..(rk k hk), Real.exp (γ * s) :=
            intervalIntegral.integral_mono_on (rk1_lt_rk hk).le (herr_cont.intervalIntegrable _ _)
              intervalIntegrable_const fun x _ => by
                dsimp [err_fn]
                have : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
                nlinarith [Real.exp_pos (γ * s)]
        _ = (rk k hk - rk1 k hk) * Real.exp (γ * s) := by simp
    have hmain_lb : (1 / (k : ℝ)) * (b - a) * Real.exp (-(rk k hk) ^ 2 / 2) * Real.exp (lam * s) ≤
        ∫ x in (rk1 k hk)..(rk k hk), main_fn x := by
      have h1 : ∫ x in (rk1 k hk)..(rk k hk), main_fn x =
          (∫ x in (rk1 k hk)..a, main_fn x) + (∫ x in a..b, main_fn x) +
          (∫ x in b..(rk k hk), main_fn x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hmain_cont.intervalIntegrable _ _)
          (hmain_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hmain_cont.intervalIntegrable _ _)
          (hmain_cont.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ x in (rk1 k hk)..a, main_fn x :=
        intervalIntegral.integral_nonneg ha_ge fun _ _ => by dsimp [main_fn]; positivity
      have hnn3 : 0 ≤ ∫ x in b..(rk k hk), main_fn x :=
        intervalIntegral.integral_nonneg hb_le fun _ _ => by dsimp [main_fn]; positivity
      have hab_lb : (1 / (k : ℝ)) * (b - a) * Real.exp (-(rk k hk) ^ 2 / 2) * Real.exp (lam * s) ≤
          ∫ x in a..b, main_fn x := by
        calc (1 / (k : ℝ)) * (b - a) * Real.exp (-(rk k hk) ^ 2 / 2) * Real.exp (lam * s)
            = ∫ _x in a..b, (1 / (k : ℝ)) * Real.exp (lam * s) * Real.exp (-(rk k hk) ^ 2 / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ x in a..b, main_fn x :=
              intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
                (hmain_cont.intervalIntegrable _ _) fun x hx => by
                  dsimp [main_fn]
                  have hsub := hab_sub x hx
                  have h1 : Real.exp (lam * s) ≤
                      Real.exp ((-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) * s) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsub.2.le hs_pos.le)
                  have h2 : Real.exp (-(rk k hk) ^ 2 / 2) ≤ Real.exp (-x ^ 2 / 2) := by
                    refine Real.exp_le_exp.mpr ?_
                    have hxpos : 0 < x := lt_trans (rk1_pos hk) hsub.1.1
                    have : x ^ 2 ≤ rk k hk ^ 2 := pow_le_pow_left₀ hxpos.le hsub.1.2.le 2
                    linarith
                  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
                    (Real.exp_pos _).le (by positivity)
      linarith
    linarith
  -- 2. Upper bound on ‖J_term k hk j (t : ℂ)‖ for every j : Fin k
  have hJA_norm : ∀ j : Fin k, 2 * (2 * j.val + 1) ≤ k →
      ‖J_A k hk j (t : ℂ)‖ ≤ I_ray_bd + rk k hk * Real.exp (γ * s) := by
    intro j hj
    dsimp [J_A]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · -- Ray integral ≤ I_ray_bd
      dsimp [J_A_ray, I_ray_bd]
      set eθ : ℂ := Complex.exp (Complex.I * (thetaStar k : ℂ))
      have heθ_norm : ‖eθ‖ = 1 := by dsimp [eθ]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hdom_int : IntegrableOn (fun r : ℝ => Real.exp (-c_sin * r ^ 2)) (Set.Ioi 0) volume :=
        (integrable_exp_neg_mul_sq hc_sin_pos).integrableOn
      have hpt : ∀ r ∈ Set.Ioi (0 : ℝ),
          ‖gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ‖ ≤ Real.exp (-c_sin * r ^ 2) := by
        intro r hr
        rw [norm_mul, heθ_norm, mul_one]
        dsimp [gRay]; rw [Complex.norm_exp, Complex.sub_re]
        have hle0 := ray_re_le_zero_of_real_pos hk hj ht (Set.mem_Ioi.mp hr).le
        have hsq : (((r : ℂ) * eθ) ^ 2 / 2).re = c_sin * r ^ 2 := by
          have h1 : ((r : ℂ) * eθ) ^ 2 / 2 =
              ((r ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * thetaStar k : ℝ) : ℂ)) := by
            dsimp [eθ]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring
          rw [h1, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
            cos_two_thetaStar]; dsimp [c_sin]; ring
        rw [hsq]; exact Real.exp_le_exp.mpr (by linarith)
      have hcont : ContinuousOn (fun r : ℝ => ‖gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ‖) (Set.Ioi 0) := by
        refine continuous_norm.comp_continuousOn ?_
        dsimp [gRay]
        refine (Complex.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul ((wPlus_continuousOn_Q1 (by omega)).comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn fun r hr => ?_)).sub
            ((((Complex.continuous_ofReal.mul continuous_const).pow 2).div_const 2).continuousOn))).mul
          continuousOn_const
        have hr0 : 0 ≤ r := (Set.mem_Ioi.mp hr).le
        change 0 ≤ ((r : ℂ) * eθ).re ∧ 0 ≤ ((r : ℂ) * eθ).im
        dsimp [eθ]; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        exact ⟨mul_nonneg hr0 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [thetaStar_pos hk, Real.pi_pos],
            by linarith [thetaStar_lt_pi_div_four hk, Real.pi_pos]⟩),
          mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi (thetaStar_pos hk).le
            (by linarith [thetaStar_lt_pi_div_four hk, Real.pi_pos]))⟩
      calc ‖∫ r in Set.Ioi (0 : ℝ), gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ‖
          ≤ ∫ r in Set.Ioi (0 : ℝ), ‖gRay k j (t : ℂ) ((r : ℂ) * eθ) * eθ‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Set.Ioi (0 : ℝ), Real.exp (-c_sin * r ^ 2) :=
            setIntegral_mono_on
              (hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt r hr))
              hdom_int measurableSet_Ioi hpt
    · -- Segment [0, rk] ≤ rk * exp(γ * s)
      dsimp [J_A_seg]
      calc ‖∫ x in (0 : ℝ)..(rk k hk), gRay k j (t : ℂ) (x : ℂ)‖
          ≤ Real.exp (γ * s) * |rk k hk - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
              rw [Set.uIoc_of_le (rk_pos hk).le] at hx
              dsimp [gRay]; rw [Complex.norm_exp, Complex.sub_re]
              have hx2 : 0 ≤ (((x : ℂ) ^ 2 / 2)).re := by
                rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
                  ← Complex.ofReal_div, Complex.ofReal_re]; positivity
              have hre_bound : (alpha k j * rootK k (t : ℂ) * wPlus k (x : ℂ)).re ≤ γ * s := by
                rcases le_or_gt x (rk1 k hk) with hxin | hxlobe
                · calc (alpha k j * rootK k (t : ℂ) * wPlus k (x : ℂ)).re
                      ≤ ‖alpha k j * rootK k (t : ℂ) * wPlus k (x : ℂ)‖ := Complex.re_le_norm _
                    _ = s * |OMA.S_mo_507347.H (2 * k) x| ^ (1 / (k : ℝ)) := by
                        rw [norm_mul, norm_mul, norm_alpha, one_mul, rootK_ofReal ht, Complex.norm_real,
                          Real.norm_of_nonneg hs_pos.le, norm_wPlus (by omega), H_C_ofReal,
                          Complex.norm_real, Real.norm_eq_abs]
                    _ ≤ s * M_in k hk ^ (1 / (k : ℝ)) :=
                        mul_le_mul_of_nonneg_left
                          (Real.rpow_le_rpow (abs_nonneg _) (abs_H_le_M_in hk ⟨hx.1.le, hxin⟩) (by positivity))
                          hs_pos.le
                    _ ≤ γ * s := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le
                · have hxIcc : x ∈ Set.Icc (rk1 k hk) (rk k hk) := ⟨hxlobe.le, hx.2⟩
                  rw [rootK_ofReal ht, wPlus_ofReal_lobe hk hxIcc]
                  have hHb := H_lobe_bounds hk hxIcc
                  have hmul : alpha k j * (s : ℂ) *
                      (Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) *
                        (((-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) : ℝ) : ℂ)) =
                      (((s * (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) : ℝ) : ℂ)) *
                        Complex.exp (Complex.I * ((phi k j + Real.pi / (k : ℝ) : ℝ) : ℂ)) := by
                    dsimp [alpha]; rw [Complex.ofReal_add, mul_add, Complex.exp_add]; push_cast; ring
                  rw [hmul, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
                  have hβ_low : 2 * Real.pi / (k : ℝ) ≤ phi k j + Real.pi / (k : ℝ) := by
                    dsimp [phi]
                    have h1 : (2 : ℝ) * Real.pi / (k : ℝ) = Real.pi / (k : ℝ) + Real.pi / (k : ℝ) := by ring
                    have h2 : Real.pi / (k : ℝ) ≤ (2 * (j : ℝ) + 1) * Real.pi / (k : ℝ) :=
                      div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) j.val, Real.pi_pos]) hkpos.le
                    linarith
                  have hβ_high : phi k j + Real.pi / (k : ℝ) ≤ Real.pi := by
                    have hphi_h : phi k j ≤ Real.pi / 2 := by
                      dsimp [phi]
                      have h1 : 2 * (2 * (j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hj
                      rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
                    have hpik : Real.pi / (k : ℝ) ≤ Real.pi / 2 := by
                      refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ?_
                      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                      linarith
                    linarith
                  have hβ_nn : 0 ≤ phi k j + Real.pi / (k : ℝ) := by
                    have : 0 ≤ 2 * Real.pi / (k : ℝ) := by positivity
                    linarith
                  have hcos_le : Real.cos (phi k j + Real.pi / (k : ℝ)) ≤
                      max (Real.cos (2 * Real.pi / (k : ℝ))) 0 :=
                    (Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by
                        rw [div_le_iff₀ hkpos]; have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                        nlinarith [Real.pi_pos]⟩
                      ⟨hβ_nn, hβ_high⟩ hβ_low).trans (le_max_left _ _)
                  have hHr_le : (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) ≤ M_neg k hk ^ (1 / (k : ℝ)) :=
                    Real.rpow_le_rpow hHb.1 hHb.2 (by positivity)
                  calc s * (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) *
                        Real.cos (phi k j + Real.pi / (k : ℝ))
                      ≤ s * (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ)) *
                          max (Real.cos (2 * Real.pi / (k : ℝ))) 0 :=
                        mul_le_mul_of_nonneg_left hcos_le (mul_nonneg hs_pos.le (Real.rpow_nonneg hHb.1 _))
                    _ = (max (Real.cos (2 * Real.pi / (k : ℝ))) 0 *
                          (-OMA.S_mo_507347.H (2 * k) x) ^ (1 / (k : ℝ))) * s := by ring
                    _ ≤ γ * s := mul_le_mul_of_nonneg_right
                        ((mul_le_mul_of_nonneg_left hHr_le (le_max_right _ _)).trans (le_max_right _ _))
                        hs_pos.le
              exact Real.exp_le_exp.mpr (by linarith)
        _ = rk k hk * Real.exp (γ * s) := by rw [sub_zero, abs_of_pos (rk_pos hk), mul_comm]
  have hJterm_norm : ∀ j : Fin k,
      ‖J_term k hk j (t : ℂ)‖ ≤ I_ray_bd + I_B_bd + rk k hk * Real.exp (γ * s) := by
    intro j
    unfold J_term
    split_ifs with h1 h2
    · linarith [hJA_norm j h1]
    · -- Group B: ‖J_B‖ ≤ I_B_bd
      have hJB : ‖J_B k hk j (t : ℂ)‖ ≤ I_B_bd := by
        dsimp [J_B, I_B_bd]
        have hdom_int : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2))
            (Set.Ioi (rk k hk)) volume :=
          (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
        have hpt : ∀ x ∈ Set.Ioi (rk k hk),
            ‖gRay k j (t : ℂ) (x : ℂ)‖ ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          intro x hx
          dsimp [gRay]; rw [Complex.norm_exp, Complex.sub_re]
          have hle0 := real_ray_re_le_zero_of_sectorS hk (by omega) h2 (ofReal_mem_sectorS ht)
            (Set.mem_Ioi.mp hx).le
          have hx2 : (((x : ℂ) ^ 2 / 2)).re = (1 / 2 : ℝ) * x ^ 2 := by
            rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl,
              ← Complex.ofReal_div, Complex.ofReal_re]; ring
          rw [hx2]; exact Real.exp_le_exp.mpr (by linarith)
        have hcont : ContinuousOn (fun x : ℝ => ‖gRay k j (t : ℂ) (x : ℂ)‖) (Set.Ioi (rk k hk)) := by
          refine continuous_norm.comp_continuousOn ?_
          dsimp [gRay]
          exact Complex.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul ((wPlus_continuousOn_Q1 (by omega)).comp
              Complex.continuous_ofReal.continuousOn fun x hx => by
                simp [(lt_trans (rk_pos hk) (Set.mem_Ioi.mp hx)).le])).sub
              (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))
        calc ‖∫ x in Set.Ioi (rk k hk), gRay k j (t : ℂ) (x : ℂ)‖
            ≤ ∫ x in Set.Ioi (rk k hk), ‖gRay k j (t : ℂ) (x : ℂ)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x in Set.Ioi (rk k hk), Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
              setIntegral_mono_on
                (hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x hx))
                hdom_int measurableSet_Ioi hpt
      have hnn : 0 ≤ rk k hk * Real.exp (γ * s) := mul_nonneg (rk_pos hk).le (Real.exp_pos _).le
      linarith
    · -- Group C: same norm as Fin.rev j in Group A
      rw [Complex.conj_ofReal, Complex.norm_conj]
      have hrev_le : 2 * (2 * (Fin.rev j).val + 1) ≤ k := by
        rw [Fin.val_rev]; have := j.isLt; omega
      linarith [hJA_norm (Fin.rev j) hrev_le]
  -- 3. Combine A_mid and the sum of J_term
  have htail_abs : |((2 / ((k : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
        ∑ j : Fin k, J_term k hk j (t : ℂ)).re| ≤
      K_fac * (I_ray_bd + I_B_bd + rk k hk * Real.exp (γ * s)) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsum_le : ‖∑ j : Fin k, J_term k hk j (t : ℂ)‖ ≤
        (k : ℝ) * (I_ray_bd + I_B_bd + rk k hk * Real.exp (γ * s)) := by
      calc ‖∑ j : Fin k, J_term k hk j (t : ℂ)‖
          ≤ ∑ j : Fin k, ‖J_term k hk j (t : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin k, (I_ray_bd + I_B_bd + rk k hk * Real.exp (γ * s)) :=
            Finset.sum_le_sum fun j _ => hJterm_norm j
        _ = (k : ℝ) * (I_ray_bd + I_B_bd + rk k hk * Real.exp (γ * s)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc 2 / ((k : ℝ) * Real.sqrt (2 * Real.pi)) * ‖∑ j : Fin k, J_term k hk j (t : ℂ)‖
        ≤ 2 / ((k : ℝ) * Real.sqrt (2 * Real.pi)) *
            ((k : ℝ) * (I_ray_bd + I_B_bd + rk k hk * Real.exp (γ * s))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = K_fac * (I_ray_bd + I_B_bd + rk k hk * Real.exp (γ * s)) := by
          dsimp [K_fac]; field_simp [hkpos.ne']
  dsimp [A_R, A_C]
  rw [hAmid_re, hmid_split]
  have h1 := neg_abs_le (((2 / ((k : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
    ∑ j : Fin k, J_term k hk j (t : ℂ)).re)
  nlinarith

lemma A_R_eventually_ge_sq {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ t : ℝ in atTop, t ^ 2 ≤ 2 * (k : ℝ) * (A_R k hk t - 1) - 1 := by
  obtain ⟨c₀, C₁, C₂, γ, lam, hc₀, hγ0, hγlam, hlb⟩ := A_R_asymptotic_lower hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlam_pos : 0 < lam := lt_of_le_of_lt hγ0 hγlam
  have hdiff_pos : 0 < lam - γ := sub_pos.mpr hγlam
  let M₁ : ℝ := (2 * (|C₁| + |C₂| + 2) / c₀) / (lam - γ) + 1
  let M₂ : ℝ := ((((2 * k + 1).factorial : ℝ) * (1 + 2 * (k : ℝ) + 1)) /
      (c₀ * (k : ℝ) * lam ^ (2 * k + 1))) + 1
  let S_big : ℝ := max M₁ (max M₂ 1)
  have hS_pos : 0 < S_big := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  filter_upwards [eventually_ge_atTop (S_big ^ k)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (pow_pos hS_pos k) ht
  set s : ℝ := t ^ (1 / (k : ℝ))
  have hs_ge : S_big ≤ s := by
    calc S_big = (S_big ^ k) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le, mul_one_div_cancel hkpos.ne',
            Real.rpow_one]
      _ ≤ s := Real.rpow_le_rpow (pow_nonneg hS_pos.le k) ht (by positivity)
  have hs_ge1 : 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs_ge
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hsk : s ^ k = t := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, one_div_mul_cancel hkpos.ne', Real.rpow_one]
  -- Bound 1: (c₀ / 2) * exp(lam * s) ≥ C₁ * exp(γ * s) + C₂ + 2
  have hgap : 2 * (|C₁| + |C₂| + 2) / c₀ ≤ Real.exp ((lam - γ) * s) := by
    have h1 : (lam - γ) * M₁ ≤ (lam - γ) * s :=
      mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hs_ge) hdiff_pos.le
    have h2 : 2 * (|C₁| + |C₂| + 2) / c₀ ≤ (lam - γ) * M₁ := by
      dsimp [M₁]; field_simp [hdiff_pos.ne']; nlinarith
    linarith [Real.add_one_le_exp ((lam - γ) * s)]
  have hexp_dom : C₁ * Real.exp (γ * s) + C₂ + 2 ≤ (c₀ / 2) * Real.exp (lam * s) := by
    have h1 : 1 ≤ Real.exp (γ * s) := Real.one_le_exp (mul_nonneg hγ0 hs_pos.le)
    have h2 : C₁ * Real.exp (γ * s) + C₂ + 2 ≤ (|C₁| + |C₂| + 2) * Real.exp (γ * s) := by
      have hC1 : C₁ ≤ |C₁| := le_abs_self C₁
      have hC2 : C₂ ≤ |C₂| := le_abs_self C₂
      have hnn : 0 ≤ |C₂| + 2 := by positivity
      nlinarith
    have h3 : (|C₁| + |C₂| + 2) * Real.exp (γ * s) ≤ (c₀ / 2) * Real.exp (lam * s) := by
      have hmul : (c₀ / 2) * Real.exp ((lam - γ) * s) ≥ |C₁| + |C₂| + 2 := by
        have := mul_le_mul_of_nonneg_left hgap (half_pos hc₀).le
        have heq : (c₀ / 2) * (2 * (|C₁| + |C₂| + 2) / c₀) = |C₁| + |C₂| + 2 := by
          field_simp [hc₀.ne']
        linarith
      calc (|C₁| + |C₂| + 2) * Real.exp (γ * s)
          ≤ ((c₀ / 2) * Real.exp ((lam - γ) * s)) * Real.exp (γ * s) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = (c₀ / 2) * Real.exp (lam * s) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  -- Bound 2: (c₀ * k) * exp(lam * s) ≥ t ^ 2 + 2 * k + 1
  have hpoly : t ^ 2 + (2 * (k : ℝ) + 1) ≤ c₀ * (k : ℝ) * Real.exp (lam * s) := by
    have hpf := Real.pow_div_factorial_le_exp (lam * s) (mul_nonneg hlam_pos.le hs_pos.le) (2 * k + 1)
    have hfac : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := by positivity
    have htsq : s ^ (2 * k) = t ^ 2 := by rw [mul_comm, pow_mul, hsk]
    have ht1 : 1 ≤ t ^ 2 := by
      have : 1 ≤ t := by rw [← hsk]; exact one_le_pow₀ hs_ge1
      nlinarith
    have hM₂_le : M₂ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_ge
    have hcoeff : (1 + 2 * (k : ℝ) + 1) ≤
        c₀ * (k : ℝ) * (lam ^ (2 * k + 1) * s / ((2 * k + 1).factorial : ℝ)) := by
      have hden_pos : 0 < c₀ * (k : ℝ) * lam ^ (2 * k + 1) := by positivity
      have h1 : (((2 * k + 1).factorial : ℝ) * (1 + 2 * (k : ℝ) + 1)) /
          (c₀ * (k : ℝ) * lam ^ (2 * k + 1)) ≤ s := by dsimp [M₂] at hM₂_le; linarith
      rw [div_le_iff₀ hden_pos] at h1
      have h2 : (1 + 2 * (k : ℝ) + 1) * ((2 * k + 1).factorial : ℝ) ≤
          c₀ * (k : ℝ) * (lam ^ (2 * k + 1) * s) := by linarith
      rw [mul_div_assoc', le_div_iff₀ hfac]; linarith
    calc t ^ 2 + (2 * (k : ℝ) + 1)
        ≤ (1 + 2 * (k : ℝ) + 1) * t ^ 2 := by nlinarith
      _ ≤ (c₀ * (k : ℝ) * (lam ^ (2 * k + 1) * s / ((2 * k + 1).factorial : ℝ))) * t ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg t)
      _ = c₀ * (k : ℝ) * ((lam * s) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
          rw [mul_pow, show s ^ (2 * k + 1) = s ^ (2 * k) * s by rw [pow_succ], htsq]; ring
      _ ≤ c₀ * (k : ℝ) * Real.exp (lam * s) :=
          mul_le_mul_of_nonneg_left hpf (by positivity)
  have hAR := hlb t ht_pos
  have hAR_ge : (c₀ / 2) * Real.exp (lam * s) + 2 ≤ A_R k hk t := by linarith
  have hmul_2k := mul_le_mul_of_nonneg_left hAR_ge (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
  nlinarith

end OMA.P_mo_507347_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_507347_R1_H2_R1_H2_R1.H1 := by
  intro k hk F hFan hFeq
  have hODE := OMA.P_mo_507347_R1_H2_R1_H2_R1_H1.t_mul_deriv_F_sub_F_eq hk hFan hFeq
  have hev := OMA.P_mo_507347_R1_H2_R1_H2_R1_H1.A_R_eventually_ge_sq hk
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  set T₀ : ℝ := max B 1
  have hT₀_ge1 : 1 ≤ T₀ := le_max_right B 1
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one hT₀_ge1
  have hge_sq : ∀ t : ℝ, T₀ ≤ t → t ^ 2 ≤ t * deriv F t - F t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
    rw [hODE t ht_pos]
    exact hB t (le_trans (le_max_left B 1) ht)
  constructor
  · -- Part 1: F t / t → +∞ as t → +∞
    let G : ℝ → ℝ := fun u => F u / u - u
    have hG_deriv : ∀ u ∈ Set.Ici T₀,
        HasDerivAt G ((u * deriv F u - F u) / u ^ 2 - 1) u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hT₀_pos hu
      have hQ : HasDerivAt (fun x => F x / x) ((deriv F u * u - F u * 1) / u ^ 2) u :=
        (hFan u hu_pos.le).differentiableAt.hasDerivAt.div (hasDerivAt_id u) hu_pos.ne'
      refine (hQ.sub (hasDerivAt_id u)).congr_deriv ?_
      ring
    have hG_mono : MonotoneOn G (Set.Ici T₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T₀)
        (fun u hu => (hG_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hG_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        fun u hu => ?_
      have hu_mem : u ∈ Set.Ici T₀ := interior_subset hu
      have hu_pos : 0 < u := lt_of_lt_of_le hT₀_pos hu_mem
      rw [(hG_deriv u hu_mem).deriv]
      have hsq := hge_sq u hu_mem
      have h1 : 1 ≤ (u * deriv F u - F u) / u ^ 2 :=
        (one_le_div (sq_pos_of_pos hu_pos)).mpr hsq
      linarith
    have hlin_tendsto : Filter.Tendsto (fun t : ℝ => t + G T₀) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_add tendsto_const_nhds
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin_tendsto
    filter_upwards [Filter.eventually_ge_atTop T₀] with t ht
    have hle := hG_mono Set.self_mem_Ici ht ht
    dsimp [G] at hle ⊢
    linarith
  · -- Part 2: eventually 0 < t * deriv F t - F t
    filter_upwards [Filter.eventually_ge_atTop T₀] with t ht
    have ht1 : 1 ≤ t := le_trans hT₀_ge1 ht
    have hsq := hge_sq t ht
    nlinarith

