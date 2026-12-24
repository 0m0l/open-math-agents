import OMAReductions.R_mo_507347_R1_H2_R2
import Mathlib

-- Step mo-507347.R1.H2.R2.H2: hypothesis H2 of reduction mo-507347.R1.H2.R2
-- Credit: @chenyangsu

namespace OMA.R_mo_507347_R1_H2_R2_H2_Aux

open Real Filter Topology MeasureTheory ProbabilityTheory Polynomial Set
open scoped NNReal ENNReal

/-! ### Part 1: Real probabilists Hermite polynomials and ODE -/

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

lemma derivative_hermite_succ : ∀ m : ℕ,
    derivative (Polynomial.hermite (m + 1)) = ((m + 1 : ℕ) : ℤ[X]) * Polynomial.hermite m
  | 0 => by simp [Polynomial.hermite_zero]
  | m + 1 => by
    rw [Polynomial.hermite_succ (m + 1)]
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_hermite_succ m,
      derivative_natCast, zero_mul, zero_add]
    rw [Polynomial.hermite_succ m]
    push_cast
    ring

lemma derivative_He_succ (m : ℕ) :
    derivative (He (m + 1)) = ((m + 1 : ℕ) : ℝ[X]) * He m := by
  rw [He, derivative_map, derivative_hermite_succ, Polynomial.map_mul, Polynomial.map_natCast]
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

/-! ### Part 2: Roots, factorization, sign structure, and symmetry of He -/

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
    field_simp [hba, hab']
    ring
  have hc2 : (b - a)⁻¹ * a + (a - b)⁻¹ * b = -1 := by
    field_simp [hba, hab']
    ring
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
      (fun i j => IsCoprime (X - C (r i)) (X - C (r j))) := by
    intro i _ j _ hij
    exact isCoprime_X_sub_C_of_ne (hr.injective.ne hij)
  have hdvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime hcop fun i _ => ?_
    exact Polynomial.dvd_iff_isRoot.mpr (hroot i)
  rcases hdvd with ⟨R, hPR⟩
  have hRne : R ≠ 0 := by
    intro hR0
    rw [hR0, mul_zero] at hPR
    exact hmon.ne_zero hPR
  have hRdeg : R.natDegree = 0 := by
    have hnd := congrArg Polynomial.natDegree hPR
    rw [hdeg, Polynomial.natDegree_mul hQmon.ne_zero hRne, hQdeg] at hnd
    omega
  have hRC : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
  have hlc := congrArg Polynomial.leadingCoeff hPR
  rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hQmon.leadingCoeff, one_mul,
    hRC, Polynomial.leadingCoeff_C] at hlc
  rw [hPR, hRC, ← hlc, map_one, mul_one]

lemma eval_prod_sign {m : ℕ} {r : Fin m → ℝ} (_hr : StrictMono r) (x : ℝ)
    (hx : ∀ i, x ≠ r i) :
    0 < (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m => x < r i).card *
      (∏ i : Fin m, (x - r i)) := by
  set S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => x < r i)
  set T : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => ¬ x < r i)
  have hsplit : (∏ i : Fin m, (x - r i)) = (∏ i ∈ S, (x - r i)) * (∏ i ∈ T, (x - r i)) := by
    symm
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => x < r i)
      (fun i => x - r i)
  have hS : (∏ i ∈ S, (x - r i)) = (-1 : ℝ) ^ S.card * ∏ i ∈ S, (r i - x) := by
    have hneg : ∀ i ∈ S, x - r i = -(r i - x) := fun i _ => by ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_neg]
  have hSpos : 0 < ∏ i ∈ S, (r i - x) :=
    Finset.prod_pos fun i hi => sub_pos.mpr (Finset.mem_filter.mp hi).2
  have hTpos : 0 < ∏ i ∈ T, (x - r i) := by
    refine Finset.prod_pos fun i hi => ?_
    have hnot : ¬ x < r i := (Finset.mem_filter.mp hi).2
    have hne : x ≠ r i := hx i
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hlt hnot
    · linarith
  rw [hsplit, hS]
  have hsq : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
    rw [← mul_pow]
    norm_num
  calc 0 < (∏ i ∈ S, (r i - x)) * (∏ i ∈ T, (x - r i)) := mul_pos hSpos hTpos
    _ = ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) *
        ((∏ i ∈ S, (r i - x)) * (∏ i ∈ T, (x - r i))) := by rw [hsq, one_mul]
    _ = (-1 : ℝ) ^ S.card * ((-1 : ℝ) ^ S.card * (∏ i ∈ S, (r i - x)) *
        (∏ i ∈ T, (x - r i))) := by ring

lemma card_fin_gt {m : ℕ} (j : Fin m) :
    (Finset.univ.filter fun i : Fin m => j < i).card = m - 1 - j.val := by
  have hbij : (Finset.univ.filter fun i : Fin m => j < i).card =
      (Finset.range (m - 1 - j.val)).card := by
    refine Finset.card_bij (fun i _ => i.val - (j.val + 1)) ?_ ?_ ?_
    · intro i hi
      have hlt : j.val < i.val := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_range]
      omega
    · intro i1 hi1 i2 hi2 h
      have h1 : j.val < i1.val := (Finset.mem_filter.mp hi1).2
      have h2 : j.val < i2.val := (Finset.mem_filter.mp hi2).2
      ext
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      refine ⟨⟨j.val + 1 + t, by omega⟩, ?_, by dsimp; omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show j.val < j.val + 1 + t
      omega
  simpa using hbij

lemma card_fin_ge {m : ℕ} (k0 : ℕ) (hk0 : k0 ≤ m) :
    (Finset.univ.filter fun i : Fin m => k0 ≤ i.val).card = m - k0 := by
  have hbij : (Finset.univ.filter fun i : Fin m => k0 ≤ i.val).card =
      (Finset.range (m - k0)).card := by
    refine Finset.card_bij (fun i _ => i.val - k0) ?_ ?_ ?_
    · intro i hi
      have hle : k0 ≤ i.val := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_range]
      omega
    · intro i1 hi1 i2 hi2 h
      have h1 : k0 ≤ i1.val := (Finset.mem_filter.mp hi1).2
      have h2 : k0 ≤ i2.val := (Finset.mem_filter.mp hi2).2
      ext
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      refine ⟨⟨k0 + t, by omega⟩, ?_, by dsimp; omega⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp; omega⟩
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
  · intro hj
    exact absurd (Finset.mem_univ j) hj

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
  have hScard : S.card = m - 1 - j.val := by
    rw [hS_eq, card_fin_gt]
  have hsplit : (∏ i ∈ E, (r j - r i)) = (∏ i ∈ S, (r j - r i)) * (∏ i ∈ T, (r j - r i)) := by
    symm
    exact Finset.prod_filter_mul_prod_filter_not E (fun i => j < i) (fun i => r j - r i)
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
    have hlt : i < j := lt_of_le_of_ne (le_of_not_gt hnot) hne
    exact sub_pos.mpr (hr hlt)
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
  have hdeg : 0 < (He m).degree := by
    rw [He_degree]; exact_mod_cast hm
  have hlc : 0 ≤ (He m).leadingCoeff := by
    rw [(He_monic m).leadingCoeff]; norm_num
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
  have hCne : C ((-1 : ℝ) ^ m) ≠ 0 := by
    simp
  have hcomp_ne : (He m).comp (-X) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hcomp_lc
    exact (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) hcomp_lc.symm
  have hQlc : Q.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, ← mul_pow]
    norm_num
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hQlc; norm_num at hQlc
  have hQdeg : Q.natDegree = m := by
    rw [Polynomial.natDegree_mul hCne hcomp_ne, Polynomial.natDegree_C, zero_add, hcomp_deg]
  have hQdegpos : 0 < Q.degree := by
    rw [Polynomial.degree_eq_natDegree hQne, hQdeg]
    exact_mod_cast hm
  have ht := Q.tendsto_atTop_of_leadingCoeff_nonneg hQdegpos (by rw [hQlc]; norm_num)
  exact ht.congr hQeq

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
      rw [hrec, hexp, pow_succ]
      linarith
    have hlast_neg : he (n + 1) (r ⟨n - 1, by omega⟩) < 0 := by
      have hs := hsign ⟨n - 1, by omega⟩
      have heq : n - (n - 1) = 1 := by omega
      rw [heq, pow_one] at hs
      linarith
    have hex_last : ∃ s : ℝ, r ⟨n - 1, by omega⟩ < s ∧ he (n + 1) s = 0 := by
      have htop := (he_tendsto_atTop (by omega : 0 < n + 1)).eventually_gt_atTop 0
      rw [Filter.eventually_atTop] at htop
      obtain ⟨B0, hB0⟩ := htop
      set B := max B0 (r ⟨n - 1, by omega⟩ + 1)
      have hlt : r ⟨n - 1, by omega⟩ < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hBpos : 0 < he (n + 1) B := hB0 B (le_max_left _ _)
      have hcont : ContinuousOn (he (n + 1)) (Set.Icc (r ⟨n - 1, by omega⟩) B) :=
        (He (n + 1)).continuous.continuousOn
      have hmem : (0 : ℝ) ∈ Set.Ioo (he (n + 1) (r ⟨n - 1, by omega⟩)) (he (n + 1) B) :=
        ⟨hlast_neg, hBpos⟩
      obtain ⟨s, hsIoo, hs0⟩ := intermediate_value_Ioo hlt.le hcont hmem
      exact ⟨s, hsIoo.1, hs0⟩
    have hex_first : ∃ s : ℝ, s < r ⟨0, by omega⟩ ∧ he (n + 1) s = 0 := by
      have h0pos : 0 < (-1 : ℝ) ^ n * he (n + 1) (r ⟨0, by omega⟩) := by
        simpa using hsign ⟨0, by omega⟩
      have htop := (he_neg_tendsto_atTop (by omega : 0 < n + 1)).eventually_gt_atTop 0
      rw [Filter.eventually_atTop] at htop
      obtain ⟨Y0, hY0⟩ := htop
      set Y := max Y0 (-r ⟨0, by omega⟩ + 1)
      set A := -Y
      have hlt : A < r ⟨0, by omega⟩ := by
        have : -r ⟨0, by omega⟩ + 1 ≤ Y := le_max_right _ _
        linarith
      have hAneg : (-1 : ℝ) ^ n * he (n + 1) A < 0 := by
        have hpos : 0 < (-1 : ℝ) ^ (n + 1) * he (n + 1) (-Y) := hY0 Y (le_max_left _ _)
        rw [pow_succ] at hpos
        change 0 < (-1 : ℝ) ^ n * (-1 : ℝ) * he (n + 1) A at hpos
        linarith
      have hcont : ContinuousOn (fun x => (-1 : ℝ) ^ n * he (n + 1) x)
          (Set.Icc A (r ⟨0, by omega⟩)) :=
        (continuous_const.mul (He (n + 1)).continuous).continuousOn
      have hmem : (0 : ℝ) ∈ Set.Ioo ((-1 : ℝ) ^ n * he (n + 1) A)
          ((-1 : ℝ) ^ n * he (n + 1) (r ⟨0, by omega⟩)) := ⟨hAneg, h0pos⟩
      obtain ⟨s, hsIoo, hs0⟩ := intermediate_value_Ioo hlt.le hcont hmem
      have hne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      exact ⟨s, hsIoo.2, (mul_eq_zero.mp hs0).resolve_left hne⟩
    have hex_mid : ∀ (j : ℕ) (hj : j + 1 < n),
        ∃ s : ℝ, r ⟨j, by omega⟩ < s ∧ s < r ⟨j + 1, hj⟩ ∧ he (n + 1) s = 0 := by
      intro j hj
      set c : ℝ := (-1 : ℝ) ^ (n - (j + 1))
      have hpos2 : 0 < c * he (n + 1) (r ⟨j + 1, hj⟩) := hsign ⟨j + 1, hj⟩
      have hneg1 : c * he (n + 1) (r ⟨j, by omega⟩) < 0 := by
        have hs1 := hsign ⟨j, by omega⟩
        have hexp : n - j = (n - (j + 1)) + 1 := by omega
        rw [hexp, pow_succ] at hs1
        linarith
      have hlt : r ⟨j, by omega⟩ < r ⟨j + 1, hj⟩ := hr (by simp [Fin.lt_def])
      have hcont : ContinuousOn (fun x => c * he (n + 1) x)
          (Set.Icc (r ⟨j, by omega⟩) (r ⟨j + 1, hj⟩)) :=
        (continuous_const.mul (He (n + 1)).continuous).continuousOn
      obtain ⟨s, hsIoo, hs0⟩ :=
        intermediate_value_Ioo hlt.le hcont ⟨hneg1, hpos2⟩
      have hcne : c ≠ 0 := pow_ne_zero _ (by norm_num)
      exact ⟨s, hsIoo.1, hsIoo.2, (mul_eq_zero.mp hs0).resolve_left hcne⟩
    let s : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then Classical.choose hex_first
      else if hn : i.val = n then Classical.choose hex_last
      else Classical.choose (hex_mid (i.val - 1) (by omega))
    have hs_root : ∀ i : Fin (n + 1), he (n + 1) (s i) = 0 := by
      intro i
      dsimp only [s]
      split_ifs with h0 hn
      · exact (Classical.choose_spec hex_first).2
      · exact (Classical.choose_spec hex_last).2
      · exact (Classical.choose_spec (hex_mid (i.val - 1) (by omega))).2.2
    have hs_lt_r : ∀ i : Fin n, s i.castSucc < r i := by
      intro i
      by_cases h0 : i.val = 0
      · have hs_eq : s i.castSucc = Classical.choose hex_first := by
          dsimp only [s]
          rw [dif_pos (by rw [Fin.val_castSucc]; exact h0)]
        have hr_eq : r i = r ⟨0, by omega⟩ := congrArg r (Fin.ext h0)
        rw [hs_eq, hr_eq]
        exact (Classical.choose_spec hex_first).1
      · have hne0 : (i.castSucc : Fin (n + 1)).val ≠ 0 := by
          rw [Fin.val_castSucc]; exact h0
        have hnen : (i.castSucc : Fin (n + 1)).val ≠ n := by
          rw [Fin.val_castSucc]; omega
        have hs_eq : s i.castSucc =
            Classical.choose (hex_mid ((i.castSucc : Fin (n + 1)).val - 1)
              (by rw [Fin.val_castSucc]; omega)) := by
          dsimp only [s]
          rw [dif_neg hne0, dif_neg hnen]
        rw [hs_eq]
        have hspec := (Classical.choose_spec (hex_mid ((i.castSucc : Fin (n + 1)).val - 1)
          (by rw [Fin.val_castSucc]; omega))).2.1
        have hr_eq : r ⟨(i.castSucc : Fin (n + 1)).val - 1 + 1, by rw [Fin.val_castSucc]; omega⟩ =
            r i := congrArg r (Fin.ext (by dsimp; omega))
        exact lt_of_lt_of_eq hspec hr_eq
    have hr_lt_s : ∀ i : Fin n, r i < s i.succ := by
      intro i
      have hne0 : (i.succ : Fin (n + 1)).val ≠ 0 := by
        rw [Fin.val_succ]; omega
      by_cases hn : i.val + 1 = n
      · have hsn : (i.succ : Fin (n + 1)).val = n := by
          rw [Fin.val_succ]; exact hn
        have hs_eq : s i.succ = Classical.choose hex_last := by
          dsimp only [s]
          rw [dif_neg hne0, dif_pos hsn]
        have hr_eq : r i = r ⟨n - 1, by omega⟩ := congrArg r (Fin.ext (by dsimp; omega))
        rw [hs_eq, hr_eq]
        exact (Classical.choose_spec hex_last).1
      · have hnen : (i.succ : Fin (n + 1)).val ≠ n := by
          rw [Fin.val_succ]; exact hn
        have hs_eq : s i.succ =
            Classical.choose (hex_mid ((i.succ : Fin (n + 1)).val - 1)
              (by rw [Fin.val_succ]; omega)) := by
          dsimp only [s]
          rw [dif_neg hne0, dif_neg hnen]
        rw [hs_eq]
        have hspec := (Classical.choose_spec (hex_mid ((i.succ : Fin (n + 1)).val - 1)
          (by rw [Fin.val_succ]; omega))).1
        have hr_eq : r ⟨(i.succ : Fin (n + 1)).val - 1, by rw [Fin.val_succ]; omega⟩ = r i :=
          congrArg r (Fin.ext (by simp))
        exact lt_of_eq_of_lt hr_eq.symm hspec
    have hs_mono : StrictMono s :=
      Fin.strictMono_iff_lt_succ.mpr fun i => lt_trans (hs_lt_r i) (hr_lt_s i)
    exact ⟨s, hs_mono, hs_root⟩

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
      rw [himg]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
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
          have : g ⟨n, hn⟩ ≤ g j := hg.monotone hle
          linarith
        have heqj : f j = g j := ih j.val hjlt j.isLt
        have : f j = f ⟨n, hn⟩ := by linarith
        exact absurd (hf.injective this) (ne_of_lt hjlt)
      · exact heq
      · obtain ⟨j, hj⟩ := hsub' ⟨n, hn⟩
        have hjlt : j < ⟨n, hn⟩ := by
          by_contra hge
          have hle : (⟨n, hn⟩ : Fin N) ≤ j := le_of_not_gt hge
          have : f ⟨n, hn⟩ ≤ f j := hf.monotone hle
          linarith
        have heqj : f j = g j := ih j.val hjlt j.isLt
        have : g j = g ⟨n, hn⟩ := by linarith
        exact absurd (hg.injective this) (ne_of_lt hjlt)
  funext i
  exact hrec i.val i.isLt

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
  have hr' : StrictMono r' := by
    intro i j hij
    dsimp only [r']
    have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    linarith [hr hrev]
  have hsub : ∀ i : Fin (2 * k), ∃ j : Fin (2 * k), r' i = r j := by
    intro i
    rw [← hiff]
    dsimp only [r']
    rw [he_even_neg, hroot]
  have heq : r' = r := strictMono_eq_of_range_subset hr' hr hsub
  intro i
  have h1 := congrFun heq (Fin.rev i)
  dsimp only [r'] at h1
  rw [Fin.rev_rev] at h1
  exact h1.symm

/-! ### Part 3: Sturm Wronskian comparison for Hermite lobes -/

noncomputable def schrodU (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 4) * he N x

noncomputable def schrodU1 (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 4) * ((derivative (He N)).eval x - x / 2 * he N x)

noncomputable def schrodQ (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ) + 1 / 2 - x ^ 2 / 4

lemma hasDerivAt_exp_neg_sq_div_four (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 4)) (-x / 2 * Real.exp (-x ^ 2 / 4)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 4) (-x / 2) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 4).congr_deriv (by ring)
  simpa [mul_comm] using h1.exp

lemma hasDerivAt_schrodU (N : ℕ) (x : ℝ) :
    HasDerivAt (schrodU N) (schrodU1 N x) x := by
  have hE := hasDerivAt_exp_neg_sq_div_four x
  have hP : HasDerivAt (he N) ((derivative (He N)).eval x) x := Polynomial.hasDerivAt (He N) x
  exact (hE.mul hP).congr_deriv (by simp only [schrodU1]; ring)

lemma hasDerivAt_schrodU1 (N : ℕ) (x : ℝ) :
    HasDerivAt (schrodU1 N) (-schrodQ N x * schrodU N x) x := by
  have hE := hasDerivAt_exp_neg_sq_div_four x
  have hP0 : HasDerivAt (he N) ((derivative (He N)).eval x) x := Polynomial.hasDerivAt (He N) x
  have hP1 : HasDerivAt (fun y => (derivative (He N)).eval y)
      ((derivative (derivative (He N))).eval x) x :=
    Polynomial.hasDerivAt (derivative (He N)) x
  have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  have hprod : HasDerivAt (fun y => y / 2 * he N y)
      (1 / 2 * he N x + x / 2 * (derivative (He N)).eval x) x :=
    hhalf.mul hP0
  have hfac : HasDerivAt (fun y => (derivative (He N)).eval y - y / 2 * he N y)
      ((derivative (derivative (He N))).eval x -
        (1 / 2 * he N x + x / 2 * (derivative (He N)).eval x)) x :=
    hP1.sub hprod
  have hmul := hE.mul hfac
  refine hmul.congr_deriv ?_
  have hode := he_ode N x
  simp only [schrodQ, schrodU]
  have hlin : (derivative (derivative (He N))).eval x =
      x * (derivative (He N)).eval x - (N : ℝ) * he N x := by linarith
  rw [hlin]
  ring

lemma hasDerivAt_nonpos_of_pos_left {f : ℝ → ℝ} {d sR : ℝ} (hsR : 0 < sR)
    (hf : HasDerivAt f d sR) (hf0 : f sR = 0) (hpos : ∀ s ∈ Set.Ioo 0 sR, 0 < f s) :
    d ≤ 0 := by
  by_contra hd
  push Not at hd
  have ht := hf.tendsto_slope_zero_left
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ • (f (sR + t) - f sR) :=
    ht.eventually (Ioi_mem_nhds hd)
  have hmem : Set.Ioo (-sR) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith)
  have hboth := hev.and hmem
  rcases hboth.exists with ⟨t, htpos, htneg, htlt⟩
  have hs_mem : sR + t ∈ Set.Ioo 0 sR := ⟨by linarith, by linarith⟩
  have hfs : 0 < f (sR + t) := hpos (sR + t) hs_mem
  rw [hf0, sub_zero, smul_eq_mul] at htpos
  have hinv : t⁻¹ < 0 := inv_lt_zero.mpr htlt
  nlinarith

lemma sturm_lobe_comparison {N : ℕ} {ε r0 aL aR : ℝ}
    (hε : |ε| = 1) (hr0 : 0 < r0) (haL : aL < r0) (haR : r0 < aR)
    (hv0 : ε * schrodU N r0 = 0) (hvR : ε * schrodU N aR = 0)
    (hvL_nonpos : ε * schrodU N aL ≤ 0)
    (hv1_pos : 0 < ε * schrodU1 N r0)
    (hv_pos : ∀ x ∈ Set.Ioo r0 aR, 0 < ε * schrodU N x)
    (hv_neg : ∀ x ∈ Set.Ioo aL r0, ε * schrodU N x < 0) :
    r0 - aL < aR - r0 ∧
      ∀ s ∈ Set.Ioo 0 (r0 - aL), |schrodU N (r0 - s)| < |schrodU N (r0 + s)| := by
  let v : ℝ → ℝ := fun x => ε * schrodU N x
  let v1 : ℝ → ℝ := fun x => ε * schrodU1 N x
  have hv_deriv : ∀ x, HasDerivAt v (v1 x) x := fun x =>
    (hasDerivAt_schrodU N x).const_mul ε
  have hv1_deriv : ∀ x, HasDerivAt v1 (-schrodQ N x * v x) x := fun x => by
    have h := (hasDerivAt_schrodU1 N x).const_mul ε
    exact h.congr_deriv (by dsimp only [v]; ring)
  let f : ℝ → ℝ := fun s => v (r0 + s)
  let f1 : ℝ → ℝ := fun s => v1 (r0 + s)
  let g : ℝ → ℝ := fun s => -v (r0 - s)
  let g1 : ℝ → ℝ := fun s => v1 (r0 - s)
  let W : ℝ → ℝ := fun s => f1 s * g s - f s * g1 s
  have hf_deriv : ∀ s, HasDerivAt f (f1 s) s := fun s => by
    have hadd : HasDerivAt (fun t : ℝ => r0 + t) 1 s :=
      ((hasDerivAt_const s r0).add (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((hv_deriv (r0 + s)).comp s hadd).congr_deriv (by dsimp only [f1]; ring)
  have hf1_deriv : ∀ s, HasDerivAt f1 (-schrodQ N (r0 + s) * f s) s := fun s => by
    have hadd : HasDerivAt (fun t : ℝ => r0 + t) 1 s :=
      ((hasDerivAt_const s r0).add (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((hv1_deriv (r0 + s)).comp s hadd).congr_deriv (by dsimp only [f]; ring)
  have hg_deriv : ∀ s, HasDerivAt g (g1 s) s := fun s => by
    have hsub : HasDerivAt (fun t : ℝ => r0 - t) (-1) s :=
      ((hasDerivAt_const s r0).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hcomp := ((hv_deriv (r0 - s)).comp s hsub).neg
    exact hcomp.congr_deriv (by dsimp only [g1]; ring)
  have hg1_deriv : ∀ s, HasDerivAt g1 (-schrodQ N (r0 - s) * g s) s := fun s => by
    have hsub : HasDerivAt (fun t : ℝ => r0 - t) (-1) s :=
      ((hasDerivAt_const s r0).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hcomp := (hv1_deriv (r0 - s)).comp s hsub
    exact hcomp.congr_deriv (by dsimp only [g]; ring)
  have hW_deriv : ∀ s, HasDerivAt W (r0 * s * f s * g s) s := fun s => by
    have h1 := (hf1_deriv s).mul (hg_deriv s)
    have h2 := (hf_deriv s).mul (hg1_deriv s)
    refine (h1.sub h2).congr_deriv ?_
    simp only [schrodQ]
    ring
  have hW0 : W 0 = 0 := by
    simp only [W, f, g, add_zero, sub_zero, v, hv0, neg_zero, mul_zero, zero_mul, sub_self]
  set sL : ℝ := r0 - aL
  set sR : ℝ := aR - r0
  set s0 : ℝ := min sL sR
  have hsL : 0 < sL := sub_pos.mpr haL
  have hsR : 0 < sR := sub_pos.mpr haR
  have hs0 : 0 < s0 := lt_min hsL hsR
  have hf_pos : ∀ s ∈ Set.Ioo 0 sR, 0 < f s := fun s hs =>
    hv_pos (r0 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg_pos : ∀ s ∈ Set.Ioo 0 sL, 0 < g s := fun s hs => by
    have hneg := hv_neg (r0 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    dsimp only [g, v]
    linarith
  have hW_cont : Continuous W :=
    Differentiable.continuous (fun s => (hW_deriv s).differentiableAt)
  have hW_mono : StrictMonoOn W (Set.Icc 0 s0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s0) hW_cont.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hW_deriv s).deriv]
    have hspos : 0 < s := hs.1
    have hfs : 0 < f s := hf_pos s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hgs : 0 < g s := hg_pos s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    positivity
  have hW_pos : ∀ s ∈ Set.Ioc 0 s0, 0 < W s := fun s hs => by
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 s0 := ⟨le_refl 0, hs0.le⟩
    have hsmem : s ∈ Set.Icc 0 s0 := ⟨hs.1.le, hs.2⟩
    simpa [hW0] using hW_mono h0mem hsmem hs.1
  have hsL_lt_sR : sL < sR := by
    by_contra hle
    push Not at hle
    have hs0_eq : s0 = sR := min_eq_right hle
    have hW_sR : 0 < W sR := hW_pos sR ⟨hsR, by rw [hs0_eq]⟩
    have hf_sR : f sR = 0 := by
      dsimp only [f, v, sR]
      have : r0 + (aR - r0) = aR := by ring
      rw [this, hvR]
    have hf1_nonpos : f1 sR ≤ 0 :=
      hasDerivAt_nonpos_of_pos_left hsR (hf_deriv sR) hf_sR hf_pos
    have hg_nonneg : 0 ≤ g sR := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (hg_pos sR ⟨hsR, hlt⟩).le
      · dsimp only [g, v]
        have : r0 - sR = aL := by linarith
        rw [this]
        linarith
    have hW_le : W sR ≤ 0 := by
      dsimp only [W]
      rw [hf_sR, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hf1_nonpos hg_nonneg
    linarith
  refine ⟨hsL_lt_sR, ?_⟩
  have hs0_eq : s0 = sL := min_eq_left hsL_lt_sR.le
  let h : ℝ → ℝ := fun s => f s / g s
  have hh_deriv : ∀ s ∈ Set.Ioo 0 sL, HasDerivAt h (W s / (g s) ^ 2) s := by
    intro s hs
    have hgs_ne : g s ≠ 0 := ne_of_gt (hg_pos s hs)
    exact (hf_deriv s).div (hg_deriv s) hgs_ne
  have hh_cont : ContinuousOn h (Set.Ioo 0 sL) := fun s hs =>
    (hh_deriv s hs).continuousAt.continuousWithinAt
  have hh_mono : StrictMonoOn h (Set.Ioo 0 sL) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 sL) hh_cont fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(hh_deriv s hs).deriv]
    have hWs : 0 < W s := hW_pos s ⟨hs.1, by rw [hs0_eq]; exact hs.2.le⟩
    have hgs : 0 < g s := hg_pos s hs
    positivity
  have hh_tendsto : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hf0 : f 0 = 0 := by simp [f, v, hv0]
    have hg0 : g 0 = 0 := by simp [g, v, hv0]
    have htf : Tendsto (fun s : ℝ => s⁻¹ * f s) (𝓝[>] 0) (𝓝 (v1 r0)) := by
      have ht := (hf_deriv 0).tendsto_slope_zero_right
      simpa [f1, hf0, smul_eq_mul] using ht
    have htg : Tendsto (fun s : ℝ => s⁻¹ * g s) (𝓝[>] 0) (𝓝 (v1 r0)) := by
      have ht := (hg_deriv 0).tendsto_slope_zero_right
      simpa [g1, hg0, smul_eq_mul] using ht
    have hdiv := htf.div htg (ne_of_gt hv1_pos)
    rw [div_self (ne_of_gt hv1_pos)] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [h, Pi.div_apply]
    have hsne : s ≠ 0 := ne_of_gt hs
    field_simp [hsne]
  intro s hs
  have hs2 : s / 2 ∈ Set.Ioo 0 sL := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlt1 : h (s / 2) < h s := hh_mono hs2 hs (by linarith [hs.1])
  have hle1 : (1 : ℝ) ≤ h (s / 2) := by
    refine le_of_tendsto hh_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [hs.1] : (0 : ℝ) < s / 2)] with t ht
    have ht_mem : t ∈ Set.Ioo 0 sL := ⟨ht.1, lt_trans ht.2 hs2.2⟩
    exact (hh_mono ht_mem hs2 ht.2).le
  have h1lt : 1 < f s / g s := lt_of_le_of_lt hle1 hlt1
  have hgs : 0 < g s := hg_pos s hs
  have hfs : 0 < f s := hf_pos s ⟨hs.1, lt_trans hs.2 hsL_lt_sR⟩
  have hgltf : g s < f s := by
    rwa [one_lt_div hgs] at h1lt
  have habs_g : |schrodU N (r0 - s)| = g s := by
    have h1 : |g s| = |ε| * |schrodU N (r0 - s)| := by
      simp only [g, v, abs_neg, abs_mul]
    rw [abs_of_pos hgs, hε, one_mul] at h1
    exact h1.symm
  have habs_f : |schrodU N (r0 + s)| = f s := by
    have h1 : |f s| = |ε| * |schrodU N (r0 + s)| := by
      simp only [f, v, abs_mul]
    rw [abs_of_pos hfs, hε, one_mul] at h1
    exact h1.symm
  rw [habs_g, habs_f]
  exact hgltf

lemma alt_sum_nonneg : ∀ m : ℕ, ∀ L : ℕ → ℝ,
    (∀ j < m, 0 ≤ L j) → (∀ j, j + 1 < m → L j ≤ L (j + 1)) →
    0 ≤ ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (m - 1 - j) * L j
  | 0, _, _, _ => by simp
  | 1, L, h0, _ => by
    simp only [Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul]
    exact h0 0 (by omega)
  | m + 2, L, h0, hmono => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hih := alt_sum_nonneg m L (fun j hj => h0 j (by omega))
      (fun j hj => hmono j (by omega))
    have hcongr : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (m + 2 - 1 - j) * L j =
        ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (m - 1 - j) * L j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : m + 2 - 1 - j = (m - 1 - j) + 2 := by omega
      rw [hexp, pow_add]
      norm_num
    rw [hcongr]
    have h1 : m + 2 - 1 - m = 1 := by omega
    have h2 : m + 2 - 1 - (m + 1) = 0 := by omega
    rw [h1, h2, pow_one, pow_zero, one_mul]
    have hstep : L m ≤ L (m + 1) := hmono m (by omega)
    linarith

lemma odd_inner_integral_nonpos {k : ℕ} (hk : 4 ≤ k)
    {r : Fin (2 * k) → ℝ} (hr : StrictMono r) (hroot : ∀ i, he (2 * k) (r i) = 0)
    {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    ∫ x in (0 : ℝ)..(r ⟨2 * k - 3, by omega⟩),
      (he (2 * k) x) ^ p * Real.exp (-x ^ 2 / 2) ≤ 0 := by
  have hprod : He (2 * k) = ∏ i : Fin (2 * k), (X - C (r i)) :=
    eq_prod_X_sub_C_of_monic_roots (He_monic (2 * k)) (He_natDegree (2 * k)) hr hroot
  have hsymm : ∀ i : Fin (2 * k), r (Fin.rev i) = - r i := roots_He_even_symm hr hroot
  have hrk_pos : 0 < r ⟨k, by omega⟩ := by
    have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * k)) = ⟨k - 1, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have hsym := hsymm ⟨k, by omega⟩
    rw [hrev] at hsym
    have hlt : r ⟨k - 1, by omega⟩ < r ⟨k, by omega⟩ := hr (by simp [Fin.lt_def]; omega)
    linarith
  set m : ℕ := k - 2
  have hm2 : 2 ≤ m := by omega
  let b : ℕ → ℝ := fun j =>
    if hj0 : j = 0 then 0
    else if hjk : k + (j - 1) < 2 * k then r ⟨k + (j - 1), hjk⟩
    else 0
  have hb0 : b 0 = 0 := by simp [b]
  have hb_succ : ∀ (j : ℕ) (hj : j < k), b (j + 1) = r ⟨k + j, by omega⟩ := by
    intro j hj
    have h1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
    have h2 : k + (j + 1 - 1) < 2 * k := by omega
    simp only [b, h1, ↓reduceDIte, h2]
    congr 1
  have hbm : b m = r ⟨2 * k - 3, by omega⟩ := by
    have h1 : m = (k - 3) + 1 := by omega
    rw [h1, hb_succ (k - 3) (by omega)]
    congr 1
    ext
    dsimp
    omega
  have hb_mono : ∀ j < m, b j < b (j + 1) := by
    intro j hj
    rcases j with _ | j
    · rw [hb0, hb_succ 0 (by omega)]
      simpa using hrk_pos
    · rw [hb_succ j (by omega), hb_succ (j + 1) (by omega)]
      exact hr (by simp [Fin.lt_def])
  have hb_nonneg : ∀ j ≤ m, 0 ≤ b j := by
    intro j hj
    rcases j with _ | j
    · simp [hb0]
    · rw [hb_succ j (by omega)]
      have hle : r ⟨k, by omega⟩ ≤ r ⟨k + j, by omega⟩ :=
        hr.monotone (by simp [Fin.le_def])
      linarith
  have hhe_sign_interval : ∀ (idx : ℕ) (hidx : idx + 1 < 2 * k) (x : ℝ),
      x ∈ Set.Ioo (r ⟨idx, by omega⟩) (r ⟨idx + 1, hidx⟩) →
      0 < (-1 : ℝ) ^ (2 * k - (idx + 1)) * he (2 * k) x := by
    intro idx hidx x hx
    have hne : ∀ i : Fin (2 * k), x ≠ r i := by
      intro i
      rcases le_or_gt i.val idx with hle | hgt
      · have : r i ≤ r ⟨idx, by omega⟩ := hr.monotone (by simp [Fin.le_def, hle])
        linarith [hx.1]
      · have hge : idx + 1 ≤ i.val := by omega
        have : r ⟨idx + 1, hidx⟩ ≤ r i := hr.monotone (by simp [Fin.le_def, hge])
        linarith [hx.2]
    have hfilt : (Finset.univ.filter fun i : Fin (2 * k) => x < r i) =
        Finset.univ.filter fun i : Fin (2 * k) => idx + 1 ≤ i.val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlt
        by_contra hnot
        have hle : i.val ≤ idx := by omega
        have : r i ≤ r ⟨idx, by omega⟩ := hr.monotone (by simp [Fin.le_def, hle])
        linarith [hx.1]
      · intro hge
        have : r ⟨idx + 1, hidx⟩ ≤ r i := hr.monotone (by simp [Fin.le_def, hge])
        linarith [hx.2]
    have hcard : (Finset.univ.filter fun i : Fin (2 * k) => x < r i).card =
        2 * k - (idx + 1) := by
      rw [hfilt, card_fin_ge (idx + 1) (by omega)]
    have hsg := eval_prod_sign hr x hne
    rw [hcard] at hsg
    simpa [he, hprod, Polynomial.eval_prod] using hsg
  have hhe_sign_lobe : ∀ (j : ℕ) (hj : j < m) (x : ℝ),
      x ∈ Set.Ioo (b j) (b (j + 1)) →
      0 < (-1 : ℝ) ^ (k - j) * he (2 * k) x := by
    intro j hj x hx
    rcases j with _ | j
    · rw [hb0, hb_succ 0 (by omega)] at hx
      have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * k)) = ⟨k - 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hneg : r ⟨k - 1, by omega⟩ = -r ⟨k, by omega⟩ := by
        rw [← hrev]; exact hsymm ⟨k, by omega⟩
      have hx' : x ∈ Set.Ioo (r ⟨k - 1, by omega⟩) (r ⟨k - 1 + 1, by omega⟩) := by
        refine ⟨by linarith [hx.1, hrk_pos], ?_⟩
        have heq : (⟨k - 1 + 1, by omega⟩ : Fin (2 * k)) = ⟨k, by omega⟩ := by ext; dsimp; omega
        rw [heq]; exact hx.2
      have hs := hhe_sign_interval (k - 1) (by omega) x hx'
      have hexp : 2 * k - (k - 1 + 1) = k - 0 := by omega
      rwa [hexp] at hs
    · rw [hb_succ j (by omega), hb_succ (j + 1) (by omega)] at hx
      have hx' : x ∈ Set.Ioo (r ⟨k + j, by omega⟩) (r ⟨k + j + 1, by omega⟩) := hx
      have hs := hhe_sign_interval (k + j) (by omega) x hx'
      have hexp : 2 * k - (k + j + 1) = k - (j + 1) := by omega
      rwa [hexp] at hs
  let ψ : ℝ → ℝ := fun x => |he (2 * k) x| ^ p * Real.exp (-x ^ 2 / 2)
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous (he (2 * k)) := (He (2 * k)).continuous
    fun_prop
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x => by
    dsimp only [ψ]; positivity
  have hψ_schrod : ∀ x, ψ x =
      |schrodU (2 * k) x| ^ p * Real.exp (((p : ℝ) - 2) * x ^ 2 / 4) := by
    intro x
    dsimp only [ψ, schrodU]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
    calc |he (2 * k) x| ^ p * Real.exp (-x ^ 2 / 2)
        = |he (2 * k) x| ^ p *
            (Real.exp ((p : ℝ) * (-x ^ 2 / 4)) * Real.exp (((p : ℝ) - 2) * x ^ 2 / 4)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp ((p : ℝ) * (-x ^ 2 / 4)) * |he (2 * k) x| ^ p *
            Real.exp (((p : ℝ) - 2) * x ^ 2 / 4) := by ring
  let L : ℕ → ℝ := fun j => ∫ x in (b j)..(b (j + 1)), ψ x
  have hL_nonneg : ∀ j < m, 0 ≤ L j := fun j hj =>
    intervalIntegral.integral_nonneg (hb_mono j hj).le fun x _ => hψ_nonneg x
  have hL_mono : ∀ j, j + 1 < m → L j ≤ L (j + 1) := by
    intro j hj
    set r0 : ℝ := r ⟨k + j, by omega⟩
    set aL : ℝ := r ⟨k + j - 1, by omega⟩
    set aR : ℝ := r ⟨k + j + 1, by omega⟩
    set ε : ℝ := (-1 : ℝ) ^ (k - 1 - j)
    have hε : |ε| = 1 := by simp [ε]
    have hr0_pos : 0 < r0 := by
      have hle : r ⟨k, by omega⟩ ≤ r0 := hr.monotone (by simp [Fin.le_def])
      linarith
    have haL_lt : aL < r0 := hr (by simp [Fin.lt_def]; omega)
    have haR_gt : r0 < aR := hr (by simp [Fin.lt_def])
    have hv0 : ε * schrodU (2 * k) r0 = 0 := by
      simp [schrodU, r0, hroot ⟨k + j, by omega⟩]
    have hvR : ε * schrodU (2 * k) aR = 0 := by
      simp [schrodU, aR, hroot ⟨k + j + 1, by omega⟩]
    have hvL : ε * schrodU (2 * k) aL ≤ 0 := by
      simp [schrodU, aL, hroot ⟨k + j - 1, by omega⟩]
    have hv1_pos : 0 < ε * schrodU1 (2 * k) r0 := by
      dsimp only [schrodU1]
      rw [hroot ⟨k + j, by omega⟩, mul_zero, sub_zero]
      have hd := deriv_prod_sign hr ⟨k + j, by omega⟩
      rw [← hprod] at hd
      have hexp : 2 * k - 1 - (k + j) = k - 1 - j := by omega
      rw [hexp] at hd
      have hE : 0 < Real.exp (-r0 ^ 2 / 4) := Real.exp_pos _
      calc 0 < Real.exp (-r0 ^ 2 / 4) * (ε * (derivative (He (2 * k))).eval r0) :=
            mul_pos hE hd
        _ = ε * (Real.exp (-r0 ^ 2 / 4) * (derivative (He (2 * k))).eval r0) := by ring
    have hv_pos : ∀ x ∈ Set.Ioo r0 aR, 0 < ε * schrodU (2 * k) x := by
      intro x hx
      have hs := hhe_sign_interval (k + j) (by omega) x hx
      have hexp : 2 * k - (k + j + 1) = k - 1 - j := by omega
      rw [hexp] at hs
      dsimp only [schrodU]
      have hE : 0 < Real.exp (-x ^ 2 / 4) := Real.exp_pos _
      calc 0 < Real.exp (-x ^ 2 / 4) * (ε * he (2 * k) x) := mul_pos hE hs
        _ = ε * (Real.exp (-x ^ 2 / 4) * he (2 * k) x) := by ring
    have hv_neg : ∀ x ∈ Set.Ioo aL r0, ε * schrodU (2 * k) x < 0 := by
      intro x hx
      have hx' : x ∈ Set.Ioo (r ⟨k + j - 1, by omega⟩) (r ⟨k + j - 1 + 1, by omega⟩) := by
        refine ⟨hx.1, ?_⟩
        have heq : (⟨k + j - 1 + 1, by omega⟩ : Fin (2 * k)) = ⟨k + j, by omega⟩ := by
          ext; dsimp; omega
        rw [heq]; exact hx.2
      have hs := hhe_sign_interval (k + j - 1) (by omega) x hx'
      have hexp : 2 * k - (k + j - 1 + 1) = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ] at hs
      have hneg : ε * he (2 * k) x < 0 := by dsimp only [ε]; linarith
      dsimp only [schrodU]
      have hE : 0 < Real.exp (-x ^ 2 / 4) := Real.exp_pos _
      have : Real.exp (-x ^ 2 / 4) * (ε * he (2 * k) x) < 0 :=
        mul_neg_of_pos_of_neg hE hneg
      linarith
    obtain ⟨hwidth, hcomp⟩ :=
      sturm_lobe_comparison hε hr0_pos haL_lt haR_gt hv0 hvR hvL hv1_pos hv_pos hv_neg
    have hbj1 : b (j + 1) = r0 := hb_succ j (by omega)
    have hbj2 : b (j + 2) = aR := hb_succ (j + 1) (by omega)
    have haL_le_bj : aL ≤ b j := by
      rcases j with _ | j'
      · rw [hb0]
        have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * k)) = ⟨k - 1, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        have h1 : aL = r ⟨k - 1, by omega⟩ := rfl
        rw [h1, ← hrev, hsymm ⟨k, by omega⟩]
        linarith
      · rw [hb_succ j' (by omega)]
        simp [aL]
    set d : ℝ := r0 - b j
    have hd_pos : 0 < d := by
      have := hb_mono j (by omega)
      linarith
    have hd_le_sL : d ≤ r0 - aL := by linarith
    have hd_lt_sR : d < aR - r0 := lt_of_le_of_lt hd_le_sL hwidth
    have hpt : ∀ s ∈ Set.Icc 0 d, ψ (r0 - s) ≤ ψ (r0 + s) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · simp
      · rcases eq_or_lt_of_le hs.2 with rfl | hslt
        · have hs_in : ∀ t ∈ Set.Ioo 0 d, ψ (r0 - t) ≤ ψ (r0 + t) := by
            intro t ht
            have ht_sL : t ∈ Set.Ioo 0 (r0 - aL) := ⟨ht.1, lt_of_lt_of_le ht.2 hd_le_sL⟩
            have hU := hcomp t ht_sL
            have hxL_nonneg : 0 ≤ r0 - t := by
              have := hb_nonneg j (by omega)
              linarith [ht.2]
            have hsq : (r0 - t) ^ 2 ≤ (r0 + t) ^ 2 := by nlinarith [ht.1, hr0_pos]
            have hp2 : (0 : ℝ) ≤ (p : ℝ) - 2 := by
              have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
              linarith
            have hexp_le : Real.exp (((p : ℝ) - 2) * (r0 - t) ^ 2 / 4) ≤
                Real.exp (((p : ℝ) - 2) * (r0 + t) ^ 2 / 4) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have hpow_le : |schrodU (2 * k) (r0 - t)| ^ p ≤ |schrodU (2 * k) (r0 + t)| ^ p :=
              pow_le_pow_left₀ (abs_nonneg _) hU.le p
            rw [hψ_schrod, hψ_schrod]
            exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
          have htL : Tendsto (fun t => ψ (r0 - t)) (𝓝[<] d) (𝓝 (ψ (r0 - d))) :=
            ((hψ_cont.comp (continuous_const.sub continuous_id)).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          have htR : Tendsto (fun t => ψ (r0 + t)) (𝓝[<] d) (𝓝 (ψ (r0 + d))) :=
            ((hψ_cont.comp (continuous_const.add continuous_id)).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          refine le_of_tendsto_of_tendsto htL htR ?_
          filter_upwards [Ioo_mem_nhdsLT hd_pos] with t ht
          exact hs_in t ht
        · have hs_sL : s ∈ Set.Ioo 0 (r0 - aL) := ⟨hspos, lt_of_lt_of_le hslt hd_le_sL⟩
          have hU := hcomp s hs_sL
          have hsq : (r0 - s) ^ 2 ≤ (r0 + s) ^ 2 := by nlinarith [hspos, hr0_pos]
          have hp2 : (0 : ℝ) ≤ (p : ℝ) - 2 := by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
            linarith
          have hexp_le : Real.exp (((p : ℝ) - 2) * (r0 - s) ^ 2 / 4) ≤
              Real.exp (((p : ℝ) - 2) * (r0 + s) ^ 2 / 4) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hpow_le : |schrodU (2 * k) (r0 - s)| ^ p ≤ |schrodU (2 * k) (r0 + s)| ^ p :=
            pow_le_pow_left₀ (abs_nonneg _) hU.le p
          rw [hψ_schrod, hψ_schrod]
          exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
    have hleft : L j = ∫ s in (0 : ℝ)..d, ψ (r0 - s) := by
      dsimp only [L]
      rw [hbj1]
      have hch := intervalIntegral.integral_comp_sub_left ψ r0 (a := (0 : ℝ)) (b := d)
      have hsub : r0 - d = b j := by dsimp only [d]; ring
      rw [sub_zero, hsub] at hch
      exact hch.symm
    have hmid : ∫ s in (0 : ℝ)..d, ψ (r0 + s) = ∫ x in r0..(r0 + d), ψ x := by
      simp
    have hint1 : ∫ s in (0 : ℝ)..d, ψ (r0 - s) ≤ ∫ s in (0 : ℝ)..d, ψ (r0 + s) :=
      intervalIntegral.integral_mono_on hd_pos.le
        ((hψ_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        ((hψ_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
        hpt
    have hint2 : ∫ x in r0..(r0 + d), ψ x ≤ ∫ x in r0..aR, ψ x := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable (μ := volume) r0 (r0 + d))
        (hψ_cont.intervalIntegrable (μ := volume) (r0 + d) aR)
      have htail : 0 ≤ ∫ x in (r0 + d)..aR, ψ x :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ => hψ_nonneg x
      linarith
    have hright : L (j + 1) = ∫ x in r0..aR, ψ x := by
      dsimp only [L]
      rw [hbj1, hbj2]
    linarith
  let gfun : ℝ → ℝ := fun x => (he (2 * k) x) ^ p * Real.exp (-x ^ 2 / 2)
  have hgfun_cont : Continuous gfun := by
    have h1 : Continuous (he (2 * k)) := (He (2 * k)).continuous
    fun_prop
  have hlobe_eq : ∀ j < m,
      ∫ x in (b j)..(b (j + 1)), gfun x = -((-1 : ℝ) ^ (m - 1 - j) * L j) := by
    intro j hj
    have hle : b j ≤ b (j + 1) := (hb_mono j hj).le
    rw [intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : Set.EqOn gfun (fun x => -((-1 : ℝ) ^ (m - 1 - j) * ψ x))
        (Set.Ioo (b j) (b (j + 1))) := by
      intro x hx
      have hsg := hhe_sign_lobe j hj x hx
      have hpow_sgn : (he (2 * k) x) ^ p = (-1 : ℝ) ^ (k - j) * |he (2 * k) x| ^ p := by
        rcases Nat.even_or_odd (k - j) with hev | hodd
        · rw [hev.neg_one_pow, one_mul] at hsg ⊢
          rw [abs_of_pos hsg]
        · rw [hodd.neg_one_pow] at hsg ⊢
          have hneg : he (2 * k) x < 0 := by linarith
          rw [abs_of_neg hneg, hp_odd.neg_pow]
          ring
      have hsign_eq : (-1 : ℝ) ^ (k - j) = -(-1 : ℝ) ^ (m - 1 - j) := by
        have hexp : k - j = (m - 1 - j) + 3 := by omega
        rw [hexp, pow_add]
        norm_num
      dsimp only [gfun, ψ]
      rw [hpow_sgn, hsign_eq]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.integral_neg, MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hsum_split : ∫ x in (0 : ℝ)..(r ⟨2 * k - 3, by omega⟩), gfun x =
      ∑ j ∈ Finset.range m, ∫ x in (b j)..(b (j + 1)), gfun x := by
    rw [← hb0, ← hbm]
    symm
    exact intervalIntegral.sum_integral_adjacent_intervals fun j _ =>
      hgfun_cont.intervalIntegrable (b j) (b (j + 1))
  rw [show (∫ x in (0 : ℝ)..(r ⟨2 * k - 3, by omega⟩),
      (he (2 * k) x) ^ p * Real.exp (-x ^ 2 / 2)) =
      ∫ x in (0 : ℝ)..(r ⟨2 * k - 3, by omega⟩), gfun x from rfl]
  rw [hsum_split]
  have hsum_eq : ∑ j ∈ Finset.range m, ∫ x in (b j)..(b (j + 1)), gfun x =
      -(∑ j ∈ Finset.range m, (-1 : ℝ) ^ (m - 1 - j) * L j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => hlobe_eq j (Finset.mem_range.mp hj)
  rw [hsum_eq]
  have hnonneg := alt_sum_nonneg m L hL_nonneg hL_mono
  linarith

/-! ### Part 4: Gaussian moment bounds, inner-lobe moments, and entire correction series -/

lemma gaussian_even_pow_bound (m : ℕ) :
    Integrable (fun x : ℝ => x ^ (2 * m)) (gaussianReal 0 1) ∧
      ∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1) ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Real.exp (-(1 / 4 : ℝ) * x ^ 2)) *
          4 ^ m * (m.factorial : ℝ) := by
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 1 x * x ^ (2 * m) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ * 4 ^ m * (m.factorial : ℝ)) *
        Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    have hle := Real.pow_div_factorial_le_exp (x ^ 2 / 4) (by positivity) m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hxpow : x ^ (2 * m) ≤ 4 ^ m * (m.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
      have h1 : (x ^ 2 / 4) ^ m ≤ (m.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
        rwa [div_le_iff₀ hfac, mul_comm] at hle
      have h2 : x ^ (2 * m) = 4 ^ m * (x ^ 2 / 4) ^ m := by
        rw [pow_mul, div_pow, mul_div_cancel₀ _ (by positivity)]
      rw [h2]
      calc 4 ^ m * (x ^ 2 / 4) ^ m ≤ 4 ^ m * ((m.factorial : ℝ) * Real.exp (x ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 ^ m * (m.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by ring
    have hpdf : gaussianPDFReal 0 1 x =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      simp [gaussianPDFReal]
    rw [hpdf]
    have hmul := mul_le_mul_of_nonneg_left hxpow (by positivity :
      0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ (2 * m)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
          (4 ^ m * (m.factorial : ℝ) * Real.exp (x ^ 2 / 4)) := hmul
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * 4 ^ m * (m.factorial : ℝ)) *
          (Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 4)) := by ring
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * 4 ^ m * (m.factorial : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring
  have hint_prod : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ (2 * m)) := by
    refine (hint_exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * 4 ^ m * (m.factorial : ℝ))).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    have hnn : 0 ≤ gaussianPDFReal 0 1 x * x ^ (2 * m) := by
      have h1 : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
      have h2 : 0 ≤ x ^ (2 * m) := by rw [pow_mul]; positivity
      exact mul_nonneg h1 h2
    rw [Real.norm_of_nonneg hnn]
    exact hpt x
  have hint_g : Integrable (fun x : ℝ => x ^ (2 * m)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF, smul_eq_mul] using hint_prod
  refine ⟨hint_g, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hle_int := integral_mono hint_prod
    (hint_exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * 4 ^ m * (m.factorial : ℝ))) hpt
  rw [integral_const_mul] at hle_int
  simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hle_int

lemma abs_H_le_poly_bound (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, |OMA.S_mo_507347.H (2 * k) x| ≤ A * (1 + x ^ (2 * k)) := by
  let S : ℝ := ∑ i ∈ Finset.range (2 * k + 1), |(He (2 * k)).coeff i|
  let A : ℝ := S / Real.sqrt ((2 * k).factorial : ℝ)
  refine ⟨A, by positivity, fun x => ?_⟩
  rw [H_eq_he_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have hhe : |he (2 * k) x| ≤ S * (1 + x ^ (2 * k)) := by
    rw [he, Polynomial.eval_eq_sum_range, He_natDegree]
    calc |∑ i ∈ Finset.range (2 * k + 1), (He (2 * k)).coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range (2 * k + 1), |(He (2 * k)).coeff i * x ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (2 * k + 1), |(He (2 * k)).coeff i| * (1 + x ^ (2 * k)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          have hi_le : i ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : |x| ^ i ≤ 1 + x ^ (2 * k) := by
            have hx2k : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
            rcases le_or_gt |x| 1 with hle | hgt
            · have : |x| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg x) hle
              linarith
            · have h1 : |x| ^ i ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hgt.le hi_le
              have h2 : |x| ^ (2 * k) = x ^ (2 * k) := by
                rw [pow_mul, pow_mul, sq_abs]
              linarith
          exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = S * (1 + x ^ (2 * k)) := by rw [← Finset.sum_mul]
  dsimp only [A]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hhe (Real.sqrt_nonneg _)

lemma integrable_H_pow_and_summable (k : ℕ) (_hk : 1 ≤ k) :
    (∀ n : ℕ, Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2))
      (gaussianReal 0 1)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, Summable (fun n => OMA.S_mo_507347.term k n t) := by
  obtain ⟨A, hA0, hA⟩ := abs_H_le_poly_bound k
  set K0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Real.exp (-(1 / 4 : ℝ) * x ^ 2)
  have hK0 : 0 ≤ K0 := by
    dsimp only [K0]
    refine mul_nonneg (by positivity) ?_
    exact integral_nonneg fun x => (Real.exp_pos _).le
  have hdom : ∀ n : ℕ, ∀ x : ℝ,
      ‖(OMA.S_mo_507347.H (2 * k) x) ^ (n + 2)‖ ≤
        (2 * A) ^ (n + 2) * (1 + x ^ (2 * (k * (n + 2)))) := by
    intro n x
    rw [Real.norm_eq_abs, abs_pow]
    have h1 : |OMA.S_mo_507347.H (2 * k) x| ^ (n + 2) ≤ (A * (1 + x ^ (2 * k))) ^ (n + 2) :=
      pow_le_pow_left₀ (abs_nonneg _) (hA x) (n + 2)
    have hx2k : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
    have h2 : (1 + x ^ (2 * k)) ^ (n + 2) ≤ 2 ^ (n + 2) * (1 + x ^ (2 * (k * (n + 2)))) := by
      rcases le_or_gt (x ^ (2 * k)) 1 with hle | hgt
      · have h3 : 1 + x ^ (2 * k) ≤ 2 := by linarith
        have h4 : (1 + x ^ (2 * k)) ^ (n + 2) ≤ 2 ^ (n + 2) :=
          pow_le_pow_left₀ (by linarith) h3 (n + 2)
        have h5 : 0 ≤ x ^ (2 * (k * (n + 2))) := by rw [pow_mul]; positivity
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 2)]
      · have h3 : 1 + x ^ (2 * k) ≤ 2 * x ^ (2 * k) := by linarith
        have h4 : (1 + x ^ (2 * k)) ^ (n + 2) ≤ (2 * x ^ (2 * k)) ^ (n + 2) :=
          pow_le_pow_left₀ (by linarith) h3 (n + 2)
        have h5 : (2 * x ^ (2 * k)) ^ (n + 2) = 2 ^ (n + 2) * x ^ (2 * (k * (n + 2))) := by
          rw [mul_pow, ← pow_mul]
          congr 2
          ring
        have h6 : 0 ≤ (2 : ℝ) ^ (n + 2) := by positivity
        linarith
    calc |OMA.S_mo_507347.H (2 * k) x| ^ (n + 2)
        ≤ A ^ (n + 2) * (1 + x ^ (2 * k)) ^ (n + 2) := by rwa [mul_pow] at h1
      _ ≤ A ^ (n + 2) * (2 ^ (n + 2) * (1 + x ^ (2 * (k * (n + 2))))) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hA0 _)
      _ = (2 * A) ^ (n + 2) * (1 + x ^ (2 * (k * (n + 2)))) := by rw [mul_pow]; ring
  have hint : ∀ n : ℕ, Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2))
      (gaussianReal 0 1) := by
    intro n
    have hpow := (gaussian_even_pow_bound (k * (n + 2))).1
    have hrhs : Integrable (fun x : ℝ => (2 * A) ^ (n + 2) * (1 + x ^ (2 * (k * (n + 2)))))
        (gaussianReal 0 1) :=
      ((integrable_const (1 : ℝ)).add hpow).const_mul _
    have hcont : Continuous (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2)) := by
      have hH : Continuous (OMA.S_mo_507347.H (2 * k)) := by
        have h1 : Continuous (he (2 * k)) := (He (2 * k)).continuous
        have heq : OMA.S_mo_507347.H (2 * k) =
            fun x => he (2 * k) x / Real.sqrt ((2 * k).factorial : ℝ) :=
          funext (H_eq_he_div (2 * k))
        rw [heq]
        exact h1.div_const _
      exact hH.pow (n + 2)
    exact hrhs.mono' hcont.aestronglyMeasurable (ae_of_all _ (hdom n))
  refine ⟨hint, ?_⟩
  let B : ℝ := 2 * A * 4 ^ k + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨1 / (2 * B), by positivity, fun t ht => ?_⟩
  have hmom : ∀ n : ℕ, |∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)| ≤
      (1 + K0) * B ^ (n + 2) * ((k * n + 2 * k).factorial : ℝ) := by
    intro n
    set M := k * (n + 2)
    have hM_eq : k * n + 2 * k = M := by dsimp only [M]; ring
    rw [hM_eq]
    have ⟨hpow_int, hpow_le⟩ := gaussian_even_pow_bound M
    have hrhs_int : Integrable (fun x : ℝ => (2 * A) ^ (n + 2) * (1 + x ^ (2 * M)))
        (gaussianReal 0 1) :=
      ((integrable_const (1 : ℝ)).add hpow_int).const_mul _
    have h1 : |∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)| ≤
        ∫ x : ℝ, (2 * A) ^ (n + 2) * (1 + x ^ (2 * M)) ∂(gaussianReal 0 1) := by
      calc |∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)|
          ≤ ∫ x : ℝ, ‖(OMA.S_mo_507347.H (2 * k) x) ^ (n + 2)‖ ∂(gaussianReal 0 1) := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, (2 * A) ^ (n + 2) * (1 + x ^ (2 * M)) ∂(gaussianReal 0 1) :=
            integral_mono (hint n).norm hrhs_int (hdom n)
    have h2 : ∫ x : ℝ, (2 * A) ^ (n + 2) * (1 + x ^ (2 * M)) ∂(gaussianReal 0 1) =
        (2 * A) ^ (n + 2) * (1 + ∫ x : ℝ, x ^ (2 * M) ∂(gaussianReal 0 1)) := by
      rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hpow_int]
      simp
    have h4M : (1 : ℝ) ≤ 4 ^ M * (M.factorial : ℝ) := by
      have h4 : (1 : ℝ) ≤ 4 ^ M := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
      have hf : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
      nlinarith
    have h3 : 1 + ∫ x : ℝ, x ^ (2 * M) ∂(gaussianReal 0 1) ≤
        (1 + K0) * 4 ^ M * (M.factorial : ℝ) := by
      have : ∫ x : ℝ, x ^ (2 * M) ∂(gaussianReal 0 1) ≤ K0 * 4 ^ M * (M.factorial : ℝ) := hpow_le
      nlinarith
    have h2A_le : (2 * A) ^ (n + 2) * 4 ^ M ≤ B ^ (n + 2) := by
      have h4pow : (4 : ℝ) ^ M = (4 ^ k) ^ (n + 2) := by
        dsimp only [M]; rw [← pow_mul]
      rw [h4pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by dsimp only [B]; linarith) (n + 2)
    calc |∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)|
        ≤ (2 * A) ^ (n + 2) * ((1 + K0) * 4 ^ M * (M.factorial : ℝ)) := by
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = (1 + K0) * ((2 * A) ^ (n + 2) * 4 ^ M) * (M.factorial : ℝ) := by ring
      _ ≤ (1 + K0) * B ^ (n + 2) * (M.factorial : ℝ) := by
          gcongr
  have hterm_le : ∀ n : ℕ, ‖OMA.S_mo_507347.term k n t‖ ≤ (1 + K0) * (B * t) ^ (n + 2) := by
    intro n
    rw [Real.norm_eq_abs]
    unfold OMA.S_mo_507347.term OMA.S_mo_507347.c
    have hfpos : (0 : ℝ) < ((k * n + 2 * k).factorial : ℝ) := by positivity
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)),
      abs_of_nonneg (pow_nonneg ht.1.le _), abs_of_pos hfpos]
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hm := hmom n
    have ht0 : 0 ≤ t := ht.1.le
    calc 1 / ((n : ℝ) + 1) *
          |∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)| *
          t ^ (n + 2) / ((k * n + 2 * k).factorial : ℝ)
        ≤ 1 * ((1 + K0) * B ^ (n + 2) * ((k * n + 2 * k).factorial : ℝ)) *
          t ^ (n + 2) / ((k * n + 2 * k).factorial : ℝ) := by
          gcongr
      _ = (1 + K0) * (B * t) ^ (n + 2) := by
          rw [one_mul, mul_pow]
          field_simp [ne_of_gt hfpos]
  have hBt_lt : B * t < 1 := by
    have hlt : t < 1 / (2 * B) := ht.2
    have : B * t < B * (1 / (2 * B)) := mul_lt_mul_of_pos_left hlt hB
    have hhalf : B * (1 / (2 * B)) = 1 / 2 := by field_simp [ne_of_gt hB]
    linarith
  have hgeom : Summable (fun n : ℕ => (1 + K0) * (B * t) ^ (n + 2)) := by
    have h1 : Summable (fun n : ℕ => (B * t) ^ n) :=
      summable_geometric_of_lt_one (mul_nonneg hB.le ht.1.le) hBt_lt
    have h2 : Summable (fun n : ℕ => (B * t) ^ n * (B * t) ^ 2) := h1.mul_right _
    simpa [pow_add] using h2.mul_left (1 + K0)
  exact hgeom.of_norm_bounded hterm_le

lemma inner_moment_eq_twice_half (k n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ in {x : ℝ | |x| ≤ a}, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1) =
      (2 * (Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2)) *
        ∫ x in (0 : ℝ)..a, (he (2 * k) x) ^ (n + 2) * Real.exp (-x ^ 2 / 2) := by
  have hset : {x : ℝ | |x| ≤ a} = Set.Icc (-a) a := by
    ext x; simp [abs_le]
  rw [hset]
  have hmeas : MeasurableSet (Set.Icc (-a) a) := measurableSet_Icc
  rw [← MeasureTheory.integral_indicator hmeas,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hind : (fun x : ℝ => gaussianPDFReal 0 1 x •
      (Set.Icc (-a) a).indicator (fun y => (OMA.S_mo_507347.H (2 * k) y) ^ (n + 2)) x) =
      (Set.Icc (-a) a).indicator
        (fun x => gaussianPDFReal 0 1 x * (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-a) a <;> simp [hx, smul_eq_mul]
  rw [hind, MeasureTheory.integral_indicator hmeas,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  let g : ℝ → ℝ := fun x => (he (2 * k) x) ^ (n + 2) * Real.exp (-x ^ 2 / 2)
  have hg_cont : Continuous g := by
    have h1 : Continuous (he (2 * k)) := (He (2 * k)).continuous
    fun_prop
  have hfac : ∀ x : ℝ, gaussianPDFReal 0 1 x * (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) =
      ((Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2)) * g x := by
    intro x
    rw [H_eq_he_div, div_pow]
    simp only [gaussianPDFReal, g, NNReal.coe_one, mul_one, sub_zero]
    ring
  simp_rw [hfac, intervalIntegral.integral_const_mul]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-a) 0)
    (hg_cont.intervalIntegrable (μ := volume) 0 a)).symm
  rw [hsplit]
  have hneg : ∫ x in (-a)..(0 : ℝ), g x = ∫ x in (0 : ℝ)..a, g x := by
    have hch := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := a)
    simp only [neg_zero] at hch
    have heven : ∀ x : ℝ, g (-x) = g x := fun x => by
      dsimp only [g]
      rw [he_even_neg, neg_sq]
    simp_rw [heven] at hch
    exact hch.symm
  rw [hneg]
  ring

lemma inner_moment_term_nonneg {k : ℕ} (hk : 4 ≤ k)
    {r : Fin (2 * k) → ℝ} (hr : StrictMono r) (hroot : ∀ i, he (2 * k) (r i) = 0)
    (ha : 0 < r ⟨2 * k - 3, by omega⟩) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n *
      ∫ x : ℝ in {x : ℝ | |x| ≤ r ⟨2 * k - 3, by omega⟩},
        (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_mul]
    refine MeasureTheory.setIntegral_nonneg (by
      have : {x : ℝ | |x| ≤ r ⟨2 * k - 3, by omega⟩} =
          Set.Icc (-(r ⟨2 * k - 3, by omega⟩)) (r ⟨2 * k - 3, by omega⟩) := by
        ext x; simp [abs_le]
      rw [this]; exact measurableSet_Icc) fun x _ => ?_
    exact (hn.add even_two).pow_nonneg _
  · rw [hn.neg_one_pow, inner_moment_eq_twice_half k n ha]
    have hodd : Odd (n + 2) := hn.add_even even_two
    have hn3 : 3 ≤ n + 2 := by
      rcases hn with ⟨q, hq⟩; omega
    have hle : ∫ x in (0 : ℝ)..(r ⟨2 * k - 3, by omega⟩),
        (he (2 * k) x) ^ (n + 2) * Real.exp (-x ^ 2 / 2) ≤ 0 :=
      odd_inner_integral_nonpos hk hr hroot hodd hn3
    have hpref : 0 ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹ /
        Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpref hle]

lemma inner_moment_geom_bound {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (_ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      |∫ x : ℝ in {x : ℝ | |x| ≤ a},
        (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)| ≤ M ^ (n + 2) := by
  have hcont : ContinuousOn (OMA.S_mo_507347.H (2 * k)) (Set.Icc (-a) a) := by
    have h1 : Continuous (he (2 * k)) := (He (2 * k)).continuous
    have heq : OMA.S_mo_507347.H (2 * k) =
        fun x => he (2 * k) x / Real.sqrt ((2 * k).factorial : ℝ) :=
      funext (H_eq_he_div (2 * k))
    rw [heq]
    exact (h1.div_const _).continuousOn
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, hM_pos, fun n => ?_⟩
  have hset : {x : ℝ | |x| ≤ a} = Set.Icc (-a) a := by ext x; simp [abs_le]
  rw [hset]
  have h1 : |∫ x in Set.Icc (-a) a, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)| ≤
      ∫ x in Set.Icc (-a) a, ‖(OMA.S_mo_507347.H (2 * k) x) ^ (n + 2)‖ ∂(gaussianReal 0 1) := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
  have h2 : ∫ x in Set.Icc (-a) a, ‖(OMA.S_mo_507347.H (2 * k) x) ^ (n + 2)‖ ∂(gaussianReal 0 1) ≤
      ∫ x in Set.Icc (-a) a, M ^ (n + 2) ∂(gaussianReal 0 1) := by
    refine MeasureTheory.setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc ?_
    · exact ((integrable_H_pow_and_summable k hk).1 n).norm.integrableOn
    · intro x hx
      rw [Real.norm_eq_abs, abs_pow]
      have hxM : |OMA.S_mo_507347.H (2 * k) x| ≤ M := by
        have := hM0 x hx
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact pow_le_pow_left₀ (abs_nonneg _) hxM (n + 2)
  have h3 : ∫ x in Set.Icc (-a) a, M ^ (n + 2) ∂(gaussianReal 0 1) ≤ M ^ (n + 2) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    have hmeas_le : ((gaussianReal 0 1).real (Set.Icc (-a) a)) ≤ 1 := by
      rw [Measure.real]
      have hle : (gaussianReal 0 1) (Set.Icc (-a) a) ≤ (gaussianReal 0 1) Set.univ :=
        measure_mono (subset_univ _)
      rw [measure_univ] at hle
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    nlinarith [pow_nonneg hM_pos.le (n + 2)]
  exact h1.trans (h2.trans h3)

noncomputable def innerCoef (k : ℕ) (I : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => 2 * (k : ℝ) * ((-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n /
      ((k * n + 2 * k).factorial : ℝ))

lemma entire_series_of_geom_bound {k : ℕ} (hk : 1 ≤ k) (I : ℕ → ℝ) {M : ℝ} (hM : 0 < M)
    (hI_bound : ∀ n : ℕ, |I n| ≤ M ^ (n + 2)) :
    AnalyticOnNhd ℝ (fun t : ℝ =>
      2 * (k : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n * t ^ (n + 2) /
        ((k * n + 2 * k).factorial : ℝ)) Set.univ ∧
    ∀ t : ℝ, Summable (fun n : ℕ =>
      (-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n * t ^ (n + 2) /
        ((k * n + 2 * k).factorial : ℝ)) := by
  have hcoef_bound : ∀ m : ℕ, |innerCoef k I m| ≤ 2 * (k : ℝ) * M ^ m / (m.factorial : ℝ) := by
    intro m
    match m with
    | 0 =>
      simp only [innerCoef, abs_zero]
      positivity
    | 1 =>
      simp only [innerCoef, abs_zero]
      positivity
    | n + 2 =>
      simp only [innerCoef]
      have hfpos : (0 : ℝ) < ((k * n + 2 * k).factorial : ℝ) := by positivity
      have hmpos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
      have hfac_le : ((n + 2).factorial : ℝ) ≤ ((k * n + 2 * k).factorial : ℝ) := by
        have hle : n + 2 ≤ k * n + 2 * k := by nlinarith
        exact_mod_cast Nat.factorial_le hle
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ)),
        abs_div, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_of_pos hfpos]
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hIn : |I n| ≤ M ^ (n + 2) := hI_bound n
      calc 2 * (k : ℝ) * (1 / ((n : ℝ) + 1) * |I n| / ((k * n + 2 * k).factorial : ℝ))
          ≤ 2 * (k : ℝ) * (1 * M ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
            gcongr
        _ = 2 * (k : ℝ) * M ^ (n + 2) / ((n + 2).factorial : ℝ) := by ring
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (innerCoef k I)
  have hsumm_norm : ∀ r : ℝ≥0, Summable (fun m => ‖p m‖ * (r : ℝ) ^ m) := by
    intro r
    have hexp : Summable (fun m : ℕ => 2 * (k : ℝ) * ((M * (r : ℝ)) ^ m / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (M * (r : ℝ))).mul_left (2 * (k : ℝ))
    refine hexp.of_nonneg_of_le (fun m => by positivity) fun m => ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    calc |innerCoef k I m| * (r : ℝ) ^ m
        ≤ (2 * (k : ℝ) * M ^ m / (m.factorial : ℝ)) * (r : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (hcoef_bound m) (by positivity)
      _ = 2 * (k : ℝ) * ((M * (r : ℝ)) ^ m / (m.factorial : ℝ)) := by
          rw [mul_pow]; ring
  have hrad : p.radius = ∞ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm p hsumm_norm
  have hsumm_pow : ∀ t : ℝ, Summable (fun m : ℕ => innerCoef k I m * t ^ m) := by
    intro t
    let r : ℝ≥0 := ⟨|t|, abs_nonneg t⟩
    have hs := hsumm_norm r
    refine hs.of_norm_bounded fun m => ?_
    have hr : (r : ℝ) = |t| := rfl
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_pow, hr]
  have hsumm_term : ∀ t : ℝ, Summable (fun n : ℕ =>
      (-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n * t ^ (n + 2) /
        ((k * n + 2 * k).factorial : ℝ)) := by
    intro t
    have h2 : Summable (fun n : ℕ => innerCoef k I (n + 2) * t ^ (n + 2)) :=
      (summable_nat_add_iff 2).mpr (hsumm_pow t)
    have h3 : Summable (fun n : ℕ => (2 * (k : ℝ))⁻¹ * (innerCoef k I (n + 2) * t ^ (n + 2))) :=
      h2.mul_left _
    refine h3.congr fun n => ?_
    simp only [innerCoef]
    have hk0 : (2 * (k : ℝ)) ≠ 0 := by positivity
    field_simp [hk0]
  have hC_eq : (fun t : ℝ =>
      2 * (k : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n * t ^ (n + 2) /
        ((k * n + 2 * k).factorial : ℝ)) = p.sum := by
    funext t
    change _ = FormalMultilinearSeries.ofScalarsSum (innerCoef k I) t
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp_rw [smul_eq_mul]
    have h1 := hsumm_pow t
    rw [h1.tsum_eq_zero_add]
    have h1' : Summable (fun m : ℕ => innerCoef k I (m + 1) * t ^ (m + 1)) :=
      (summable_nat_add_iff 1).mpr h1
    rw [h1'.tsum_eq_zero_add]
    simp only [innerCoef, zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    ring
  have hAn : AnalyticOnNhd ℝ (fun t : ℝ =>
      2 * (k : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n * t ^ (n + 2) /
        ((k * n + 2 * k).factorial : ℝ)) Set.univ := by
    rw [hC_eq]
    have hball := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
    have han := hball.analyticOnNhd
    rwa [hrad, Metric.eball_top] at han
  exact ⟨hAn, hsumm_term⟩

end OMA.R_mo_507347_R1_H2_R2_H2_Aux

theorem OMA.solution : OMA.R_mo_507347_R1_H2_R2.H2 := by
  open OMA.R_mo_507347_R1_H2_R2_H2_Aux MeasureTheory ProbabilityTheory Set Filter Topology in
  intro k hk F hFan hFeq
  obtain ⟨r, hr, hroot⟩ := exists_roots_He (2 * k)
  have hprod : He (2 * k) = ∏ i : Fin (2 * k), (Polynomial.X - Polynomial.C (r i)) :=
    eq_prod_X_sub_C_of_monic_roots (He_monic (2 * k)) (He_natDegree (2 * k)) hr hroot
  have hsymm : ∀ i : Fin (2 * k), r (Fin.rev i) = - r i := roots_He_even_symm hr hroot
  have hrk_pos : 0 < r ⟨k, by omega⟩ := by
    have hrev : Fin.rev (⟨k, by omega⟩ : Fin (2 * k)) = ⟨k - 1, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have hsym := hsymm ⟨k, by omega⟩
    rw [hrev] at hsym
    have hlt : r ⟨k - 1, by omega⟩ < r ⟨k, by omega⟩ := hr (by simp [Fin.lt_def]; omega)
    linarith
  set a : ℝ := r ⟨2 * k - 3, by omega⟩
  set u : ℝ := r ⟨2 * k - 2, by omega⟩
  set v : ℝ := r ⟨2 * k - 1, by omega⟩
  have ha_pos : 0 < a := by
    have hle : r ⟨k, by omega⟩ ≤ a := hr.monotone (by simp [Fin.le_def]; omega)
    linarith
  have ha_zero : OMA.S_mo_507347.H (2 * k) a = 0 := by
    rw [H_eq_he_div, hroot ⟨2 * k - 3, by omega⟩, zero_div]
  have hau : a < u := hr (by simp [Fin.lt_def]; omega)
  have huv : u < v := hr (by simp [Fin.lt_def]; omega)
  have hroots_above : ∀ x : ℝ, a < x → (OMA.S_mo_507347.H (2 * k) x = 0 ↔ x = u ∨ x = v) := by
    intro x hx
    have hsq : Real.sqrt ((2 * k).factorial : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    rw [H_eq_he_div, div_eq_zero_iff, or_iff_left hsq]
    have hiff : he (2 * k) x = 0 ↔ ∃ i : Fin (2 * k), x = r i := by
      simp only [he, hprod, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
    rw [hiff]
    constructor
    · rintro ⟨i, rfl⟩
      have hgt : (⟨2 * k - 3, by omega⟩ : Fin (2 * k)) < i := hr.lt_iff_lt.mp hx
      have hval : 2 * k - 3 < i.val := hgt
      have hcases : i.val = 2 * k - 2 ∨ i.val = 2 * k - 1 := by omega
      rcases hcases with h1 | h2
      · left; exact congrArg r (Fin.ext h1)
      · right; exact congrArg r (Fin.ext h2)
    · rintro (rfl | rfl)
      · exact ⟨⟨2 * k - 2, by omega⟩, rfl⟩
      · exact ⟨⟨2 * k - 1, by omega⟩, rfl⟩
  let I : ℕ → ℝ := fun n =>
    ∫ x : ℝ in {x : ℝ | |x| ≤ a}, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)
  let C : ℝ → ℝ := fun t =>
    2 * (k : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n * t ^ (n + 2) /
      ((k * n + 2 * k).factorial : ℝ)
  let G : ℝ → ℝ := fun t => F t - C t
  obtain ⟨M, hM, hI_bound⟩ := inner_moment_geom_bound (k := k) (by omega) ha_pos
  obtain ⟨hCan, hCsumm⟩ := entire_series_of_geom_bound (k := k) (by omega) I hM hI_bound
  have hGan : AnalyticOnNhd ℝ G (Set.Ici 0) :=
    hFan.sub (hCan.mono (Set.subset_univ _))
  have hC_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ C t := by
    intro t ht
    dsimp only [C]
    refine mul_nonneg (by positivity) (tsum_nonneg fun n => ?_)
    have hIn : 0 ≤ (-1 : ℝ) ^ n * I n := inner_moment_term_nonneg hk hr hroot ha_pos n
    have hrew : (-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n * t ^ (n + 2) /
        ((k * n + 2 * k).factorial : ℝ) =
        ((-1 : ℝ) ^ n * I n) * (t ^ (n + 2) / (((n : ℝ) + 1) * ((k * n + 2 * k).factorial : ℝ))) := by
      have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((k * n + 2 * k).factorial : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [hrew]
    exact mul_nonneg hIn (by positivity)
  have hGleF : ∀ t : ℝ, 0 ≤ t → G t ≤ F t := fun t ht => by
    dsimp only [G]
    linarith [hC_nonneg t ht]
  obtain ⟨hHint, δ, hδ, hFsumm⟩ := integrable_H_pow_and_summable k (by omega)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, G t = 1 + 2 * (k : ℝ) * ∑' n : ℕ,
      (-1 : ℝ) ^ n / ((n : ℝ) + 1) *
        (∫ x : ℝ in {x : ℝ | a < |x|},
          (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)) *
        t ^ (n + 2) / ((k * n + 2 * k).factorial : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hsF := hFsumm t ht
    have hsC := hCsumm t
    have hFt := hFeq t ht.1.le hsF
    have hsplit : ∀ n : ℕ,
        (-1 : ℝ) ^ n / ((n : ℝ) + 1) *
          (∫ x : ℝ in {x : ℝ | a < |x|},
            (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)) *
          t ^ (n + 2) / ((k * n + 2 * k).factorial : ℝ) =
        OMA.S_mo_507347.term k n t -
          (-1 : ℝ) ^ n / ((n : ℝ) + 1) * I n * t ^ (n + 2) /
            ((k * n + 2 * k).factorial : ℝ) := by
      intro n
      have hset : {x : ℝ | |x| ≤ a} = Set.Icc (-a) a := by ext x; simp [abs_le]
      have hmeas : MeasurableSet {x : ℝ | |x| ≤ a} := by rw [hset]; exact measurableSet_Icc
      have hcompl : {x : ℝ | |x| ≤ a}ᶜ = {x : ℝ | a < |x|} := by
        ext x; simp [not_le]
      have hadd := MeasureTheory.integral_add_compl hmeas (hHint n)
      rw [hcompl] at hadd
      have hout : ∫ x : ℝ in {x : ℝ | a < |x|},
          (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1) =
          (∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)) - I n := by
        dsimp only [I]; linarith
      rw [hout]
      unfold OMA.S_mo_507347.term OMA.S_mo_507347.c
      ring
    simp_rw [hsplit]
    rw [hsF.tsum_sub hsC]
    dsimp only [G, C]
    rw [hFt]
    ring
  exact ⟨a, ha_pos, ha_zero, ⟨u, v, hau, huv, hroots_above⟩, G, hGan, hGleF, hnear⟩
