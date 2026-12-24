import OMAStatements.S_mo_415169
import Mathlib

open Complex Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta
open OMA.S_mo_415169

private lemma zetaC_apply_ne {m : ℕ} (hm : m ≠ 0) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) m = 1 := by
  change (((ArithmeticFunction.zeta m : ℕ) : ℂ)) = 1
  simp [ArithmeticFunction.zeta_apply, hm]

private lemma zetaC_isMult : (ArithmeticFunction.zeta : ArithmeticFunction ℂ).IsMultiplicative := by
  refine ⟨zetaC_apply_ne one_ne_zero, ?_⟩
  intro m n _
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  rw [zetaC_apply_ne (Nat.mul_ne_zero hm hn), zetaC_apply_ne hm, zetaC_apply_ne hn, mul_one]

private lemma zetaC_lseries_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s = riemannZeta s := by
  have h : (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) =
      (fun n ↦ ((ArithmeticFunction.zeta n : ℕ) : ℂ)) := rfl
  rw [h]; exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs

private lemma divFunc_ppow (r p k : ℕ) (hr : 1 ≤ r) (hp : p.Prime) :
    divFunc r (p ^ k) = ((Nat.choose (k + r - 1) (r - 1) : ℕ) : ℂ) := by
  unfold divFunc
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
    | succ r' =>
      rw [pow_succ, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (f := fun d e ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (r' + 1)) d *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ) e)]
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      have hsum : (∑ j ∈ Finset.range (k + 1),
          ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (r' + 1)) ((⟨fun t ↦ p ^ t,
            Nat.pow_right_injective hp.two_le⟩ : ℕ ↪ ℕ) j) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ k / (⟨fun t ↦ p ^ t,
            Nat.pow_right_injective hp.two_le⟩ : ℕ ↪ ℕ) j)) =
          ((∑ j ∈ Finset.range (k + 1), Nat.choose (j + r') r' : ℕ) : ℂ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
        have hdiv : p ^ k / p ^ j = p ^ (k - j) := Nat.div_eq_of_eq_mul_left (pow_pos hp.pos j) (by rw [← pow_add, Nat.sub_add_cancel hjk])
        dsimp only [Function.Embedding.coeFn_mk]
        rw [ih j (by omega)]
        rw [zetaC_apply_ne (by rw [hdiv]; exact pow_ne_zero _ hp.ne_zero), mul_one]
        simp only [show j + (r' + 1) - 1 = j + r' by omega, show r' + 1 - 1 = r' by omega]
      rw [hsum]
      congr 1
      have hhs : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), Nat.choose (j + r') r' =
          Nat.choose (m + r' + 1) (r' + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, show m + 1 + r' = m + r' + 1 by omega, add_comm]
          exact (Nat.choose_succ_succ (m + r' + 1) r').symm
      simpa [show k + (r' + 1 + 1) - 1 = k + r' + 1 by omega] using hhs k

private lemma divFunc_card_tuples (r n : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    divFunc r n = ((Finset.univ.filter fun t : Fin r → Fin (n + 1) ↦
      (∏ i : Fin r, (t i).val) = n).card : ℂ) := by
  unfold divFunc
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      rw [pow_one, zetaC_apply_ne (by omega)]
      have hcard : (Finset.univ.filter fun t : Fin 1 → Fin (n + 1) ↦
          (∏ i : Fin 1, (t i).val) = n).card = 1 := by
        refine Finset.card_eq_one.mpr ⟨fun _ ↦ ⟨n, by omega⟩, ?_⟩
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_one,
          Finset.mem_singleton]
        constructor
        · intro h; funext i; fin_cases i; exact Fin.ext h
        · intro h; rw [h]
      rw [hcard, Nat.cast_one]
    | succ r' =>
      rw [pow_succ, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (f := fun d e ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (r' + 1)) d *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ) e)]
      have hterm : ∀ d ∈ n.divisors,
          ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (r' + 1)) d *
            (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (n / d) =
            ((Finset.univ.filter fun t : Fin (r' + 1) → Fin (d + 1) ↦
              (∏ i : Fin (r' + 1), (t i).val) = d).card : ℂ) := by
        intro d hd
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
        rw [ih d (by omega) hd_pos]
        simp [ArithmeticFunction.zeta_apply, show n / d ≠ 0 by omega]
      rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
      congr 1
      let S := Finset.univ.filter fun t : Fin (r' + 1 + 1) → Fin (n + 1) ↦
        (∏ i : Fin (r' + 1 + 1), (t i).val) = n
      have hfib : S.card = ∑ d ∈ n.divisors,
          (S.filter fun t ↦ (∏ i : Fin (r' + 1), (t i.castSucc).val) = d).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t
          simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
          constructor
          · intro ht
            set d := ∏ i : Fin (r' + 1), (t i.castSucc).val
            have hprod : d * (t (Fin.last (r' + 1))).val = n := by
              have h := (Finset.mem_filter.mp ht).2
              rwa [Fin.prod_univ_castSucc] at h
            exact ⟨d, ⟨⟨(t (Fin.last (r' + 1))).val, hprod.symm⟩, by omega⟩, ht, rfl⟩
          · rintro ⟨_, _, ht, _⟩; exact ht
        · intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hd_le : d ≤ n := Nat.le_of_dvd hn hd_dvd
      have hq_le : n / d ≤ n := Nat.div_le_self n d
      refine Finset.card_bij
        (fun s _ ↦ Fin.snoc (fun i : Fin (r' + 1) ↦ (⟨(s i).val, by have := (s i).isLt; omega⟩ : Fin (n + 1)))
          (⟨n / d, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_
      · intro s hs
        have hsp : (∏ i : Fin (r' + 1), (s i).val) = d := (Finset.mem_filter.mp hs).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.prod_univ_castSucc]
        have hsp' : (∏ x : Fin r', (s x.castSucc).val) * (s (Fin.last r')).val = d := by
          have h := Fin.prod_univ_castSucc (fun x : Fin (r' + 1) ↦ (s x).val)
          exact h.symm.trans hsp
        exact ⟨by rw [hsp', Nat.mul_div_cancel' hd_dvd], hsp'⟩
      · intro s₁ _ s₂ _ h
        funext i
        have hi := congrFun h i.castSucc
        simp only [Fin.snoc_castSucc] at hi
        exact Fin.ext (congrArg (Fin.val (n := n + 1)) hi)
      · intro t ht
        obtain ⟨htS, htd⟩ := Finset.mem_filter.mp ht
        have htp : (∏ i : Fin (r' + 1 + 1), (t i).val) = n := (Finset.mem_filter.mp htS).2
        have hlast : (t (Fin.last (r' + 1))).val = n / d := by
          rw [Fin.prod_univ_castSucc, htd] at htp
          exact (Nat.div_eq_of_eq_mul_right hd_pos htp.symm).symm
        have hle_d : ∀ i : Fin (r' + 1), (t i.castSucc).val ≤ d := fun i ↦ by
          have hdvd_i : (t i.castSucc).val ∣ d := by
            rw [← htd]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
          exact Nat.le_of_dvd hd_pos hdvd_i
        refine ⟨fun i ↦ ⟨(t i.castSucc).val, by have := hle_d i; omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact htd
        · funext j
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last]; exact Fin.ext hlast.symm
          · intro i; simp only [Fin.snoc_castSucc]

private lemma lseriesSummable_divFunc (r : ℕ) (hr : 1 ≤ r) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ divFunc r n) s := by
  unfold divFunc
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      refine (LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (f := (1 : ℕ → ℂ)) (s := s) (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)).congr fun n ↦ ?_
      by_cases hn0 : n = 0 <;> simp [LSeries.term, ArithmeticFunction.zeta_apply, hn0]
    | succ r' =>
      have h1 : LSeriesSummable (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s := by
        refine (LSeriesSummable_of_abscissaOfAbsConv_lt_re
          (f := (1 : ℕ → ℂ)) (s := s) (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)).congr fun n ↦ ?_
        by_cases hn0 : n = 0 <;> simp [LSeries.term, ArithmeticFunction.zeta_apply, hn0]
      refine ((ih (by omega)).convolution h1).congr fun n ↦ ?_
      simp only [LSeries.term, pow_succ, ArithmeticFunction.coe_mul]

private lemma voronoi_fe (s : ℂ) (hs : ∀ k : ℤ, s ≠ k) :
    riemannZeta (1 - s) = voronoiChi s * riemannZeta s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have h1s0 : 1 - s ≠ 0 := fun h ↦ hs 1 (by linear_combination -h)
  have h_neg_half : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m h ↦
    hs (-(2 * m : ℤ)) (by push_cast; linear_combination 2 * h)
  have h_neg_half' : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := fun m h ↦
    hs ((2 * m + 1 : ℤ)) (by push_cast; linear_combination -2 * h)
  have hG1_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero h_neg_half
  have hG2_ne : Complex.Gamma ((1 - s) / 2) ≠ 0 := Complex.Gamma_ne_zero h_neg_half'
  have hG12_ne : Complex.Gamma ((s + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ hs (-(2 * m + 1 : ℤ)) (by push_cast; linear_combination 2 * h)
  have hGs_ne : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ hs (-(m : ℤ)) (by push_cast; exact h)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
  have hGR : ∀ w : ℂ, Gammaℝ w = (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
    fun w ↦ Gammaℝ_def w
  have hGR1_ne : Gammaℝ s ≠ 0 := by
    rw [hGR]; exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi_ne)) hG1_ne
  have hGR2_ne : Gammaℝ (1 - s) ≠ 0 := by
    rw [hGR]; exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi_ne)) hG2_ne
  have hcomp := completedRiemannZeta_one_sub s
  rw [show completedRiemannZeta (1 - s) = riemannZeta (1 - s) * Gammaℝ (1 - s) by
        rw [riemannZeta_def_of_ne_zero h1s0, div_mul_cancel₀ _ hGR2_ne],
      show completedRiemannZeta s = riemannZeta s * Gammaℝ s by
        rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hGR1_ne]] at hcomp
  have hz_eq : riemannZeta (1 - s) = (Gammaℝ s / Gammaℝ (1 - s)) * riemannZeta s := by
    rw [div_mul_eq_mul_div]
    exact eq_div_of_mul_eq hGR2_ne (hcomp.trans (mul_comm _ _))
  rw [hz_eq]
  congr 1
  rw [hGR s, hGR (1 - s)]
  -- Step A: Euler reflection for Gamma (s / 2) / Gamma ((1 - s) / 2) -> cos(π s / 2) / π * Gamma(s/2) * Gamma((s+1)/2)
  have hrefl : Complex.Gamma ((1 - s) / 2) * Complex.Gamma ((1 + s) / 2) =
      (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2) := by
    have h1 := Complex.Gamma_mul_Gamma_one_sub ((1 - s) / 2)
    rw [show (1 : ℂ) - (1 - s) / 2 = (1 + s) / 2 by ring] at h1
    have hsin : Complex.sin ((Real.pi : ℂ) * ((1 - s) / 2)) =
        Complex.cos ((Real.pi : ℂ) * s / 2) := by
      rw [show (Real.pi : ℂ) * ((1 - s) / 2) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
        Complex.sin_pi_div_two_sub]
    rwa [hsin] at h1
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro h0
    have h1 : Complex.Gamma ((1 - s) / 2) * Complex.Gamma ((1 + s) / 2) = 0 := by
      rw [hrefl, h0, div_zero]
    rw [show (1 + s) / 2 = (s + 1) / 2 by ring] at h1
    exact mul_ne_zero hG2_ne hG12_ne h1
  -- Step B: Legendre duplication for Gamma(s/2) * Gamma((s+1)/2)
  have hdup : Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2) =
      Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have hd := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show 2 * (s / 2) = s by ring, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow hpi_pos.le] at hd
    push_cast at hd
    exact hd
  rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring] at hdup
  have hinv_G2 : (Complex.Gamma ((1 - s) / 2))⁻¹ =
      Complex.Gamma ((s + 1) / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ) := by
    rw [show (s + 1) / 2 = (1 + s) / 2 by ring]
    have hmul : Complex.Gamma ((1 - s) / 2) *
        (Complex.Gamma ((1 + s) / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ)) = 1 := by
      calc _ = (Complex.Gamma ((1 - s) / 2) * Complex.Gamma ((1 + s) / 2)) *
              (Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ)) := by ring
        _ = ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
              (Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ)) := by rw [hrefl]
        _ = 1 := by field_simp [hpi_ne, hcos_ne]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hpi_pow : (Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2) *
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) / (Real.pi : ℂ) = (Real.pi : ℂ) ^ (-s) := by
    rw [← Complex.cpow_sub _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne,
      show (Real.pi : ℂ) ^ (-s / 2 - -(1 - s) / 2 + 1 / 2) / (Real.pi : ℂ) =
        (Real.pi : ℂ) ^ (-s / 2 - -(1 - s) / 2 + 1 / 2) / (Real.pi : ℂ) ^ (1 : ℂ) by rw [Complex.cpow_one],
      ← Complex.cpow_sub _ _ hpi_ne]
    congr 1; ring
  calc (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) /
        ((Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2))
      = ((Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2)) *
          (Complex.Gamma (s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]; ring
    _ = ((Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2)) *
          ((Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2)) *
            Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ)) := by
            rw [hinv_G2]; ring
    _ = ((Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2) *
          (Real.pi : ℂ) ^ (1 / 2 : ℂ) / (Real.pi : ℂ)) *
          ((2 : ℂ) ^ (1 - s) * Complex.cos ((Real.pi : ℂ) * s / 2) * Complex.Gamma s) := by
            rw [hdup]; ring
    _ = voronoiChi s := by rw [hpi_pow]; unfold voronoiChi; ring

theorem OMA.solution : type_of% @OMA.S_mo_415169.main := by
  have hlseries_div : ∀ (r : ℕ), 1 ≤ r → ∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ divFunc r n) s = riemannZeta s ^ r := by
    intro r hr s hs
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        simpa [divFunc] using zetaC_lseries_eq hs
      | succ r' =>
        have h1 : LSeriesSummable (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s := by
          refine (LSeriesSummable_of_abscissaOfAbsConv_lt_re
            (f := (1 : ℕ → ℂ)) (s := s) (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)).congr fun n ↦ ?_
          by_cases hn0 : n = 0 <;> simp [LSeries.term, ArithmeticFunction.zeta_apply, hn0]
        have heq : (fun n ↦ divFunc (r' + 1 + 1) n) = (fun n ↦ (divFunc (r' + 1) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n) := by
          funext n; simp [divFunc, pow_succ]
        rw [heq, ArithmeticFunction.LSeries_mul' (lseriesSummable_divFunc (r' + 1) (by omega) hs) h1]
        change LSeries (fun n ↦ divFunc (r' + 1) n) s * _ = _
        rw [ih (by omega), zetaC_lseries_eq hs]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Multiplicativity, prime powers, tuple count, concrete values
    have hmult : ∀ r : ℕ, (divFunc r).IsMultiplicative := fun r ↦ by
      unfold divFunc
      induction r with
      | zero => rw [pow_zero]; exact ArithmeticFunction.isMultiplicative_one
      | succ r ih => rw [pow_succ]; exact ih.mul zetaC_isMult
    refine ⟨hmult, divFunc_ppow, divFunc_card_tuples, fun p hp ↦ ?_⟩
    exact ⟨(hmult 3).map_one,
        by simpa using divFunc_ppow 3 p 1 (by norm_num) hp,
        by rw [divFunc_ppow 3 p 2 (by norm_num) hp]; rw [show Nat.choose (2 + 3 - 1) (3 - 1) = 6 by decide]; norm_num,
        by simpa using divFunc_ppow 4 p 1 (by norm_num) hp⟩
  · -- 2. LSeries identity
    intro r hr s hs
    exact ⟨lseriesSummable_divFunc r hr hs, hlseries_div r hr s hs⟩
  · -- 3. Asymmetric functional equation
    intro s hs
    have hfe := voronoi_fe s hs
    refine ⟨hfe, fun n ↦ by rw [hfe, mul_pow]⟩
  · -- 4. Reciprocity voronoiChi(s) * voronoiChi(1-s) = 1
    intro s hs
    have h1s : ∀ k : ℤ, 1 - s ≠ k := fun k h ↦ hs (1 - k) (by push_cast; linear_combination -h)
    have hfe1 := voronoi_fe s hs
    have hfe2 := voronoi_fe (1 - s) h1s
    rw [show 1 - (1 - s) = s by ring] at hfe2
    have hprod_z : riemannZeta s = (voronoiChi s * voronoiChi (1 - s)) * riemannZeta s := by
      conv_lhs => rw [hfe2, hfe1]
      ring
    -- Direct Gammaℝ ratio cancellation avoids any zeros of ζ
    have hrec : voronoiChi s * voronoiChi (1 - s) = 1 := by
      have hGR_eq : ∀ w : ℂ, (∀ k : ℤ, w ≠ k) → voronoiChi w = Gammaℝ w / Gammaℝ (1 - w) := by
        intro w hw
        have h1 : riemannZeta (1 - w) = voronoiChi w * riemannZeta w := voronoi_fe w hw
        have hw0 : w ≠ 0 := by simpa using hw 0
        have h1w0 : 1 - w ≠ 0 := fun h ↦ hw 1 (by linear_combination -h)
        have hG1 : Gammaℝ w ≠ 0 := by
          rw [Gammaℝ_def]
          exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
            (Complex.Gamma_ne_zero fun m h ↦ hw (-(2 * m : ℤ)) (by push_cast; linear_combination 2 * h))
        have hG2 : Gammaℝ (1 - w) ≠ 0 := by
          rw [Gammaℝ_def]
          exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
            (Complex.Gamma_ne_zero fun m h ↦ hw ((2 * m + 1 : ℤ)) (by push_cast; linear_combination -2 * h))
        have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
        have hrefl : Complex.Gamma ((1 - w) / 2) * Complex.Gamma ((1 + w) / 2) =
            (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * w / 2) := by
          have hc := Complex.Gamma_mul_Gamma_one_sub ((1 - w) / 2)
          rw [show (1 : ℂ) - (1 - w) / 2 = (1 + w) / 2 by ring,
            show (Real.pi : ℂ) * ((1 - w) / 2) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w / 2 by ring,
            Complex.sin_pi_div_two_sub] at hc
          exact hc
        have hG12_ne : Complex.Gamma ((w + 1) / 2) ≠ 0 :=
          Complex.Gamma_ne_zero fun m h ↦ hw (-(2 * m + 1 : ℤ)) (by push_cast; linear_combination 2 * h)
        have hG2'_ne : Complex.Gamma ((1 - w) / 2) ≠ 0 :=
          Complex.Gamma_ne_zero fun m h ↦ hw ((2 * m + 1 : ℤ)) (by push_cast; linear_combination -2 * h)
        have hcos_ne : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
          intro h0; rw [h0, div_zero] at hrefl
          rw [show (1 + w) / 2 = (w + 1) / 2 by ring] at hrefl
          exact mul_ne_zero hG2'_ne hG12_ne hrefl
        have hdup : Complex.Gamma (w / 2) * Complex.Gamma ((w + 1) / 2) =
            Complex.Gamma w * (2 : ℂ) ^ (1 - w) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
          have hd := Complex.Gamma_mul_Gamma_add_half (w / 2)
          rw [show w / 2 + 1 / 2 = (w + 1) / 2 by ring, show 2 * (w / 2) = w by ring,
            Real.sqrt_eq_rpow, Complex.ofReal_cpow hpi_pos.le] at hd
          push_cast at hd; exact hd
        have hinv_G2 : (Complex.Gamma ((1 - w) / 2))⁻¹ =
            Complex.Gamma ((w + 1) / 2) * Complex.cos ((Real.pi : ℂ) * w / 2) / (Real.pi : ℂ) := by
          rw [show (w + 1) / 2 = (1 + w) / 2 by ring]
          exact (eq_inv_of_mul_eq_one_right (by
            have hmul_w : Complex.Gamma ((1 - w) / 2) *
                (Complex.Gamma ((1 + w) / 2) * Complex.cos ((Real.pi : ℂ) * w / 2) / (Real.pi : ℂ)) = 1 := by
              rw [show Complex.Gamma ((1 - w) / 2) *
                  (Complex.Gamma ((1 + w) / 2) * Complex.cos ((Real.pi : ℂ) * w / 2) / (Real.pi : ℂ)) =
                (Complex.Gamma ((1 - w) / 2) * Complex.Gamma ((1 + w) / 2)) *
                  (Complex.cos ((Real.pi : ℂ) * w / 2) / (Real.pi : ℂ)) by ring, hrefl]
              field_simp [hpi_ne, hcos_ne]
            exact hmul_w)).symm
        have hpi_pow : (Real.pi : ℂ) ^ (-w / 2) / (Real.pi : ℂ) ^ (-(1 - w) / 2) *
            (Real.pi : ℂ) ^ (1 / 2 : ℂ) / (Real.pi : ℂ) = (Real.pi : ℂ) ^ (-w) := by
          rw [← Complex.cpow_sub _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne,
            show (Real.pi : ℂ) ^ (-w / 2 - -(1 - w) / 2 + 1 / 2) / (Real.pi : ℂ) =
              (Real.pi : ℂ) ^ (-w / 2 - -(1 - w) / 2 + 1 / 2) / (Real.pi : ℂ) ^ (1 : ℂ) by rw [Complex.cpow_one],
            ← Complex.cpow_sub _ _ hpi_ne]
          congr 1; ring
        rw [Gammaℝ_def w, Gammaℝ_def (1 - w), div_eq_mul_inv, mul_inv]
        calc voronoiChi w
            = ((Real.pi : ℂ) ^ (-w / 2) / (Real.pi : ℂ) ^ (-(1 - w) / 2) *
                (Real.pi : ℂ) ^ (1 / 2 : ℂ) / (Real.pi : ℂ)) *
                ((2 : ℂ) ^ (1 - w) * Complex.cos ((Real.pi : ℂ) * w / 2) * Complex.Gamma w) := by
                  rw [hpi_pow]; unfold voronoiChi; ring
          _ = ((Real.pi : ℂ) ^ (-w / 2) / (Real.pi : ℂ) ^ (-(1 - w) / 2)) *
                ((Complex.Gamma (w / 2) * Complex.Gamma ((w + 1) / 2)) *
                  Complex.cos ((Real.pi : ℂ) * w / 2) / (Real.pi : ℂ)) := by rw [hdup]; ring
          _ = ((Real.pi : ℂ) ^ (-w / 2) / (Real.pi : ℂ) ^ (-(1 - w) / 2)) *
                (Complex.Gamma (w / 2) * (Complex.Gamma ((1 - w) / 2))⁻¹) := by rw [hinv_G2]; ring
          _ = (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) *
                (((Real.pi : ℂ) ^ (-(1 - w) / 2))⁻¹ * (Complex.Gamma ((1 - w) / 2))⁻¹) := by
                  rw [div_eq_mul_inv]; ring
      rw [hGR_eq s hs, hGR_eq (1 - s) h1s, show 1 - (1 - s) = s by ring]
      have hG1 : Gammaℝ s ≠ 0 := by
        rw [Gammaℝ_def]
        exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
          (Complex.Gamma_ne_zero fun m h ↦ hs (-(2 * m : ℤ)) (by push_cast; linear_combination 2 * h))
      have hG2 : Gammaℝ (1 - s) ≠ 0 := by
        rw [Gammaℝ_def]
        exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
          (Complex.Gamma_ne_zero fun m h ↦ hs ((2 * m + 1 : ℤ)) (by push_cast; linear_combination -2 * h))
      field_simp [hG1, hG2]
    exact ⟨hrec, fun n ↦ by rw [← mul_pow, hrec, one_pow]⟩
  · -- 5. Order-r pole leading term at s = 1
    intro r
    simpa [← mul_pow] using (riemannZeta_residue_one.pow r)
