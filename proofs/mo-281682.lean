import OMAStatements.S_mo_281682
import Mathlib

open ArithmeticFunction

namespace OMA_H_S

lemma part3 (q : ℕ) (x : ℝ) (hq : 1 ≤ q) (hx : 1 ≤ x) :
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n.Coprime q),
        vonMangoldt n ≤ (q.primeFactors.card : ℝ) * Real.log x := by
  set N := ⌊x⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hx)
  set T := q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p^k)) with hT
  have h1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Coprime q), vonMangoldt n
      ≤ ∑ n ∈ T, vonMangoldt n := by
    rw [← Finset.sum_filter_ne_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨⟨hn1, hnN⟩, hc⟩, h0⟩ := hn
      rw [vonMangoldt_ne_zero_iff] at h0
      obtain ⟨p, k, hp, hk, rfl⟩ := h0
      have hp' := hp.nat_prime
      have hpq : p ∣ q := by
        by_contra h
        exact hc (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp').2 h))
      rw [hT, Finset.mem_biUnion]
      refine ⟨p, Nat.mem_primeFactors.2 ⟨hp', hpq, by omega⟩, ?_⟩
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_Icc.2 ⟨hk, Nat.le_log_of_pow_le hp'.one_lt hnN⟩, rfl⟩
    · intro _ _ _
      exact vonMangoldt_nonneg
  refine h1.trans ?_
  have h2 : ∑ n ∈ T, vonMangoldt n ≤ ∑ p ∈ q.primeFactors,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p^k), vonMangoldt n := by
    rw [hT]
    have : ∀ (s : Finset ℕ) (f : ℕ → Finset ℕ),
        ∑ n ∈ s.biUnion f, vonMangoldt n ≤ ∑ p ∈ s, ∑ n ∈ f p, vonMangoldt n := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := fun n => vonMangoldt n)
        have h0 : 0 ≤ ∑ n ∈ f a ∩ s.biUnion f, vonMangoldt n :=
          Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
        linarith
    exact this _ _
  refine h2.trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp'.two_le h)]
  have : ∀ k ∈ Finset.Icc 1 (Nat.log p N), vonMangoldt (p^k) = Real.log p := by
    intro k hk
    rw [vonMangoldt_apply_pow (by have := (Finset.mem_Icc.1 hk).1; omega), vonMangoldt_apply_prime hp']
  rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← Real.log_pow]
  apply Real.log_le_log (pow_pos (by exact_mod_cast hp'.pos) _)
  have : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
  calc (p:ℝ) ^ Nat.log p N ≤ (N:ℝ) := by exact_mod_cast this
    _ ≤ x := Nat.floor_le (by linarith)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_281682.main := by
  refine ⟨?_, ?_, ?_, OMA_H_S.part3, ?_⟩
  · intro q _ a ha s hs
    have hle : ∀ n, ‖LSeries.term (fun n : ℕ ↦ (vonMangoldt.residueClass a n : ℂ)) s n‖ ≤
        ‖LSeries.term (fun n : ℕ ↦ (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ := by
      intro n
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      split_ifs
      · exact le_rfl
      rw [Complex.ofReal_re]
      gcongr
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (vonMangoldt.residueClass_nonneg a n),
        Real.norm_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt.residueClass_le a n
    have hsum : LSeriesSummable (fun n : ℕ ↦ (vonMangoldt n : ℂ)) (s.re : ℂ) :=
      LSeriesSummable_vonMangoldt (by simpa using hs)
    have hsn := hsum.norm
    have h1 : Summable (fun n => ‖LSeries.term (fun n : ℕ ↦ (vonMangoldt.residueClass a n : ℂ)) s n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsn
    refine ⟨h1.of_norm, vonMangoldt.LSeries_residueClass_eq ha hs, ?_⟩
    refine (norm_tsum_le_tsum_norm h1).trans ((h1.tsum_le_tsum hle hsn).trans (le_of_eq ?_))
    have hz := LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (s.re : ℂ)) (by simpa using hs)
    rw [← neg_div, ← hz]
    unfold LSeries
    rw [Complex.re_tsum hsum]
    apply tsum_congr
    intro n
    have : LSeries.term (fun n : ℕ ↦ (vonMangoldt n : ℂ)) (s.re : ℂ) n
        = ((if n = 0 then 0 else vonMangoldt n / (n:ℝ) ^ s.re : ℝ) : ℂ) := by
      rw [LSeries.term_def]
      split_ifs
      · simp
      · rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [this, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
    split_ifs
    · exact le_rfl
    · exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · intro q _ x
    unfold OMA.S_mo_281682.chebyshevPsiAP OMA.S_mo_281682.chebyshevPsi
    rw [Finset.sum_comm, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n.Coprime q
    · rw [if_neg (not_not.2 h), add_zero]
      have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 h
      rw [Finset.sum_eq_single hu.unit]
      · rw [if_pos hu.unit_spec.symm]
      · intro b _ hb
        rw [if_neg]
        intro hc
        apply hb
        exact Units.ext (by rw [hu.unit_spec]; exact hc.symm)
      · simp
    · rw [if_pos h, Finset.sum_eq_zero, zero_add]
      intro b _
      rw [if_neg]
      intro hc
      apply h
      rw [← ZMod.isUnit_iff_coprime, hc]
      exact b.isUnit
  · intro q _ a ha x
    unfold OMA.S_mo_281682.chebyshevPsiAP
    have hφ : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    by_cases h : (n : ZMod q) = a
    · rw [if_pos h, if_pos h.symm, inv_mul_cancel₀ hφ, one_mul]
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp
  · intro N C k _ hC _
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*N) (C/2) (by linarith)).comp
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    have h2 := h1.const_mul k
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    have hL : 0 < Real.log x := Real.log_pos hx
    have hx0 : x ≠ 0 := by positivity
    have e : Real.sqrt (Real.log x) ^ (2*N) = Real.log x ^ N := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      congr 1
      ring
    have hp : Real.log x ^ N ≠ 0 := (Real.rpow_pos_of_pos hL N).ne'
    simp only [Function.comp, e]
    field_simp
