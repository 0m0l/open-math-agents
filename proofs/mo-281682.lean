import OMAStatements.S_mo_281682
import Mathlib

open Complex Filter Topology Finset ArithmeticFunction
open OMA.S_mo_281682

theorem OMA.solution : type_of% @OMA.S_mo_281682.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. LSeries decomposition, summability, and majorant bound
    intro q _ a ha s hs
    have habs : LSeries.abscissaOfAbsConv
        (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) ≤ 1 := by
      simpa using ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (a := a)
    have hsum : LSeriesSummable
        (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_of_le_of_lt habs (by exact_mod_cast hs))
    have heq := ArithmeticFunction.vonMangoldt.LSeries_residueClass_eq ha hs
    have hsumΛ : LSeriesSummable (fun n : ℕ ↦ (vonMangoldt n : ℂ)) (s.re : ℂ) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; exact hs)
    have hbound : ‖LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s‖ ≤
        (-(deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ))).re := by
      have hterm_le : ∀ n : ℕ,
          ‖LSeries.term (fun m : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a m : ℂ)) s n‖ ≤
            (LSeries.term (fun m : ℕ ↦ (vonMangoldt m : ℂ)) (s.re : ℂ) n).re := by
        intro n
        by_cases hn0 : n = 0
        · simp [LSeries.term, hn0]
        simp only [LSeries.term, hn0, ↓reduceIte, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hden_norm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
          simpa using Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0) s
        have hden_eq : (n : ℂ) ^ (s.re : ℂ) = (((n : ℝ) ^ s.re : ℝ) : ℂ) := by
          simpa using (Complex.ofReal_cpow hn_pos.le s.re).symm
        rw [hden_norm, hden_eq, ← Complex.ofReal_div, Complex.ofReal_re, Complex.norm_real,
          Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg (a := a) n)]
        exact div_le_div_of_nonneg_right
          (ArithmeticFunction.vonMangoldt.residueClass_le (a := a) n)
          (Real.rpow_nonneg hn_pos.le _)
      have hre_sum : HasSum (fun n : ℕ ↦ (LSeries.term (fun m : ℕ ↦ (vonMangoldt m : ℂ)) (s.re : ℂ) n).re)
          (LSeries (fun m : ℕ ↦ (vonMangoldt m : ℂ)) (s.re : ℂ)).re :=
        Complex.reCLM.hasSum hsumΛ.hasSum
      have hΛ_eq : LSeries (fun m : ℕ ↦ (vonMangoldt m : ℂ)) (s.re : ℂ) =
          -(deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)) := by
        rw [show -(deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)) = -deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ) by ring]
        exact LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp; exact hs)
      calc ‖LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s‖
          ≤ ∑' n : ℕ, ‖LSeries.term
              (fun m : ℕ ↦ (ArithmeticFunction.vonMangoldt.residueClass a m : ℂ)) s n‖ :=
            norm_tsum_le_tsum_norm hsum.norm
        _ ≤ ∑' n : ℕ, (LSeries.term (fun m : ℕ ↦ (vonMangoldt m : ℂ)) (s.re : ℂ) n).re :=
            hsum.norm.tsum_le_tsum hterm_le hre_sum.summable
        _ = (LSeries (fun m : ℕ ↦ (vonMangoldt m : ℂ)) (s.re : ℂ)).re := hre_sum.tsum_eq
        _ = (-(deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ))).re := by rw [hΛ_eq]
    exact ⟨hsum, heq, hbound⟩
  · -- 2. Finite Chebyshev decomposition
    intro q _ x
    have hcop_sum : ∑ a : (ZMod q)ˣ, chebyshevPsiAP q (a : ZMod q) x =
        ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime q), vonMangoldt n := by
      simp only [chebyshevPsiAP]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hc : n.Coprime q
      · rw [if_pos hc]
        obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime n q).mpr hc
        rw [Finset.sum_eq_single u]
        · simp [hu_eq]
        · intro v _ hne
          rw [if_neg]
          intro hveq
          exact hne (Units.ext (by rw [← hveq, ← hu_eq]))
        · intro h; exact (h (mem_univ u)).elim
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [if_neg]
        intro hveq
        exact hc ((ZMod.isUnit_iff_coprime n q).mp (hveq ▸ u.isUnit))
    rw [hcop_sum, chebyshevPsi, Finset.sum_filter_add_sum_filter_not]
  · -- 3. Character orthogonality formula for ψ(x; q, a)
    intro q _ a ha x
    simp only [chebyshevPsiAP, Complex.ofReal_sum]
    have hphi_ne : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    calc ∑ n ∈ Icc 1 ⌊x⌋₊, ((if (n : ZMod q) = a then vonMangoldt n else 0 : ℝ) : ℂ)
        = ∑ n ∈ Icc 1 ⌊x⌋₊,
            (q.totient : ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ n) * (vonMangoldt n : ℂ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod q)]
          by_cases heq : (n : ZMod q) = a
          · simp [heq, hphi_ne]
          · have hne : a ≠ (n : ZMod q) := fun h ↦ heq h.symm
            simp [heq, hne]
      _ = ∑ n ∈ Icc 1 ⌊x⌋₊, (q.totient : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (χ n * (vonMangoldt n : ℂ)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ *
            ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (vonMangoldt n : ℂ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun χ _ ↦ by rw [← Finset.mul_sum]
  · -- 4. Non-coprime contribution ≤ ω(q) * log x
    intro q x hq hx
    have hdisj : Set.PairwiseDisjoint (q.primeFactors : Set ℕ)
        (fun p ↦ (Icc 1 ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p)) := by
      intro p _ r _ hpr
      refine Finset.disjoint_left.mpr fun n hnp hnr ↦ ?_
      have hp' := (mem_filter.mp hnp).2.2
      have hr' := (mem_filter.mp hnr).2.2
      exact hpr (hp'.symm.trans hr')
    have hsub : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Coprime q), vonMangoldt n ≤
        ∑ p ∈ q.primeFactors,
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p), vonMangoldt n := by
      calc ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Coprime q), vonMangoldt n
          = ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Coprime q ∧ IsPrimePow n), vonMangoldt n := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            by_cases hc : ¬ n.Coprime q
            · by_cases hpp : IsPrimePow n
              · simp [hc, hpp]
              · simp [hc, hpp, ArithmeticFunction.vonMangoldt_apply]
            · simp [hc]
        _ ≤ ∑ n ∈ q.primeFactors.biUnion
              (fun p ↦ (Icc 1 ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p)), vonMangoldt n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ vonMangoldt_nonneg)
            intro n hn
            simp only [mem_filter, mem_Icc] at hn
            obtain ⟨⟨hn1, hnx⟩, hncop, hpp⟩ := hn
            refine mem_biUnion.mpr ⟨n.minFac, ?_, ?_⟩
            · have hp : n.minFac.Prime := Nat.minFac_prime (by have := hpp.one_lt; omega)
              rw [Nat.mem_primeFactors]
              refine ⟨hp, ?_, by omega⟩
              obtain ⟨p, k, hp', hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
              have hmf : (p ^ k).minFac = p := by
                rw [Nat.pow_minFac hk.ne', hp'.minFac_eq]
              rw [hmf] at hp ⊢
              by_contra hndvd
              exact hncop ((hp'.coprime_iff_not_dvd.mpr hndvd).pow_left k)
            · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnx⟩, hpp, rfl⟩
        _ = ∑ p ∈ q.primeFactors,
              ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p), vonMangoldt n :=
            Finset.sum_biUnion hdisj
    refine hsub.trans ?_
    have hcard : (q.primeFactors.card : ℝ) * Real.log x =
        ∑ _p ∈ q.primeFactors, Real.log x := by simp
    rw [hcard]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    let K : ℕ := Nat.log p ⌊x⌋₊
    have hbi : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p), vonMangoldt n ≤
        ∑ _k ∈ Icc 1 K, Real.log p := by
      have hsub_img : (Icc 1 ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p) ⊆
          (Icc 1 K).image (fun k ↦ p ^ k) := by
        intro n hn
        simp only [mem_filter, mem_Icc] at hn
        obtain ⟨⟨hn1, hnx⟩, hppn, hmf⟩ := hn
        obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hppn
        have hrp : r = p := by rw [← hmf, Nat.pow_minFac hk.ne', hr.minFac_eq]
        subst hrp
        refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, ?_⟩, rfl⟩
        exact Nat.le_log_of_pow_le hpp.one_lt hnx
      calc ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p), vonMangoldt n
          ≤ ∑ n ∈ (Icc 1 K).image (fun k ↦ p ^ k), vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ ↦ vonMangoldt_nonneg)
        _ = ∑ k ∈ Icc 1 K, vonMangoldt (p ^ k) :=
            Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective hpp.two_le hab
        _ = ∑ _k ∈ Icc 1 K, Real.log p := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
            rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hpp]
    refine hbi.trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show K + 1 - 1 = K by omega]
    by_cases hK : K = 0
    · rw [hK, Nat.cast_zero, zero_mul]; exact Real.log_nonneg hx
    · have hfl_pos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
      have hpow_le : (p : ℝ) ^ K ≤ x := by
        have hnat : p ^ K ≤ ⌊x⌋₊ := Nat.pow_log_le_self p (by omega)
        exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by linarith))
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by exact_mod_cast hpp.pos) K) hpow_le
  · -- 5. Siegel-Walfisz error/main ratio → 0
    intro N C k hN hC hk
    have hu : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    have hcore : Tendsto (fun u : ℝ ↦ k * (u ^ (2 * N) * Real.exp (-(C / 2) * u))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ u ^ (2 * N) * Real.exp (-(C / 2) * u)) atTop (𝓝 0) := by
        have hc_pos : 0 < C / 2 := by linarith
        have ho := isLittleO_rpow_exp_pos_mul_atTop (2 * N) hc_pos
        have hdiv : Tendsto (fun u : ℝ ↦ u ^ (2 * N) / Real.exp ((C / 2) * u)) atTop (𝓝 0) :=
          ho.tendsto_div_nhds_zero
        exact hdiv.congr fun u ↦ by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      simpa using h0.const_mul k
    refine (hcore.comp hu).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    have hsq : Real.sqrt (Real.log x) ^ (2 * N) = (Real.log x) ^ N := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlog_pos.le]
      congr 1; ring
    dsimp only [Function.comp_apply]
    rw [hsq]
    field_simp [hx_pos.ne']
