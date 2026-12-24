import OMAStatements.S_mo_310817
import Mathlib

namespace OMA_H_S

theorem filt (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    (p * m).divisors.filter (fun d => p ∣ d) = m.divisors.image (fun e => p * e) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨h, _⟩, e, rfl⟩
    exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos h, hm⟩, rfl⟩
  · rintro ⟨e, ⟨h, _⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left p h, mul_ne_zero hp.ne_zero hm⟩, dvd_mul_right p e⟩

end OMA_H_S

open OMA.S_mo_310817 in
theorem OMA.solution : type_of% @OMA.S_mo_310817.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k t ψ a
    refine ⟨?_, ?_⟩
    · intro n hn
      rw [ArithmeticFunction.mul_apply, shimuraCoeff,
        Nat.sum_divisorsAntidiagonal (fun x y => shimuraFactor k ψ x * sqSubseq t a y)]
      apply Finset.sum_congr rfl
      intro d hd
      have h1 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have h2 : n / d ≠ 0 :=
        (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
      simp only [shimuraFactor, sqSubseq, ArithmeticFunction.coe_mk, if_neg h1, if_neg h2]
    · intro h
      simp [shimuraCoeff, h]
  · intro k t ψ a s h1 h2
    have ht : ∀ n, LSeries.term (fun d ↦ shimuraFactor k ψ d) s n
        = LSeries.term (fun d ↦ ψ d) (s - (k - 1 : ℕ)) n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
        have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        simp only [shimuraFactor, ArithmeticFunction.coe_mk, if_neg hn]
        rw [Complex.cpow_sub _ _ hn', Complex.cpow_natCast, div_div_eq_mul_div]
    have e : LSeries (fun d ↦ shimuraFactor k ψ d) s
        = LSeries (fun d ↦ ψ d) (s - (k - 1 : ℕ)) := tsum_congr ht
    rw [← e, ← ArithmeticFunction.LSeries_mul' h1 h2]
    apply LSeries_congr
    intro n hn
    rw [ArithmeticFunction.mul_apply, shimuraCoeff,
      Nat.sum_divisorsAntidiagonal (fun x y => shimuraFactor k ψ x * sqSubseq t a y)]
    apply Finset.sum_congr rfl
    intro d hd
    have h1 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have h2 : n / d ≠ 0 :=
      (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    simp only [shimuraFactor, sqSubseq, ArithmeticFunction.coe_mk, if_neg h1, if_neg h2]
  · intro k t p ψ a lam eps hp hk hψ hrec n hn
    have hn0 : n ≠ 0 := by omega
    have hpp := hp.pos
    set F : ℕ → ℂ := fun d => ψ d * (d : ℂ) ^ (k - 1) with hF
    have hFm : ∀ e, F (p * e) = F p * F e := by
      intro e
      simp only [hF, hψ, Nat.cast_mul, mul_pow]
      ring
    have hb : ∀ m, shimuraCoeff k t ψ a m = ∑ d ∈ m.divisors, F d * a (t * (m / d) ^ 2) :=
      fun m => rfl
    have split : shimuraCoeff k t ψ a (p * n) =
        (∑ e ∈ n.divisors, F p * F e * a (t * (n / e) ^ 2)) +
        ∑ d ∈ n.divisors.filter (fun d => ¬ p ∣ d), F d * a (t * (p * (n / d)) ^ 2) := by
      rw [hb, ← Finset.sum_filter_add_sum_filter_not (p * n).divisors (fun d => p ∣ d)]
      congr 1
      · rw [OMA_H_S.filt p n hp hn0, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro e _
          rw [hFm, Nat.mul_div_mul_left _ _ hpp]
        · intro x _ y _ h
          exact Nat.eq_of_mul_eq_mul_left hpp h
      · apply Finset.sum_congr
        · ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨h, _⟩, hd⟩
            exact ⟨⟨((hp.coprime_iff_not_dvd.mpr hd).symm).dvd_of_dvd_mul_left h, hn0⟩, hd⟩
          · rintro ⟨⟨h, _⟩, hd⟩
            exact ⟨⟨h.mul_left p, mul_ne_zero hp.ne_zero hn0⟩, hd⟩
        · intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rw [Nat.mul_div_assoc p hd.1.1]
    have R : lam * shimuraCoeff k t ψ a n =
        (∑ d ∈ n.divisors, F d * a (t * (p * (n / d)) ^ 2)) +
        (∑ d ∈ n.divisors.filter (fun d => p ∣ n / d),
          F d * (eps * (p : ℂ) ^ (2 * k - 1) * a (t * (n / d / p) ^ 2))) +
        ∑ d ∈ n.divisors.filter (fun d => ¬ p ∣ n / d), F p * F d * a (t * (n / d) ^ 2) := by
      rw [hb, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      have h2 : 1 ≤ n / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
      rw [mul_left_comm, hrec _ h2]
      by_cases h : p ∣ n / d
      · simp only [h, if_true, not_true, if_false]
        ring
      · simp only [h, if_false, not_false_eq_true, if_true, hF]
        ring
    rw [split, R,
      ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => p ∣ d)
        (fun d => F d * a (t * (p * (n / d)) ^ 2)),
      ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => p ∣ n / d)
        (fun e => F p * F e * a (t * (n / e) ^ 2))]
    by_cases h : p ∣ n
    · obtain ⟨m, rfl⟩ := h
      have hm : m ≠ 0 := right_ne_zero_of_mul hn0
      have f1 : (p * m).divisors.filter (fun d => p ∣ p * m / d) = m.divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨h, _⟩, x, hx⟩
          refine ⟨⟨x, ?_⟩, hm⟩
          have := Nat.div_mul_cancel h
          rw [hx] at this
          exact Nat.eq_of_mul_eq_mul_left hpp (by rw [← this]; ring)
        · rintro ⟨h, _⟩
          refine ⟨⟨h.mul_left p, hn0⟩, ?_⟩
          rw [Nat.mul_div_assoc p h]
          exact dvd_mul_right _ _
      have e1 : ∑ d ∈ (p * m).divisors.filter (fun d => p ∣ d), F d * a (t * (p * (p * m / d)) ^ 2)
          = ∑ d ∈ m.divisors, F p * F d * a (t * (p * m / d) ^ 2) := by
        rw [OMA_H_S.filt p m hp hm, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro e he
          rw [hFm, Nat.mul_div_mul_left _ _ hpp, Nat.mul_div_assoc p (Nat.dvd_of_mem_divisors he)]
        · intro x _ y _ h
          exact Nat.eq_of_mul_eq_mul_left hpp h
      have e2 : ∑ d ∈ m.divisors, F d * (eps * (p : ℂ) ^ (2 * k - 1) * a (t * (p * m / d / p) ^ 2))
          = eps * (p : ℂ) ^ (2 * k - 1) * shimuraCoeff k t ψ a m := by
        rw [hb, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        rw [Nat.mul_div_assoc p (Nat.dvd_of_mem_divisors he), Nat.mul_div_cancel_left _ hpp]
        ring
      rw [f1, e1, e2, if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left _ hpp]
      ring
    · have f1 : n.divisors.filter (fun d => p ∣ n / d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd hc
        exact h (hc.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
      have f2 : n.divisors.filter (fun d => p ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd hc
        exact h (hc.trans (Nat.dvd_of_mem_divisors hd))
      rw [f1, f2, if_neg h]
      simp only [Finset.sum_empty]
      ring
  · intro M _ χ
    have key : χ ^ 2 = χ ↔ χ = 1 := by
      constructor
      · intro h
        rw [pow_two] at h
        exact mul_left_cancel (h.trans (mul_one χ).symm)
      · rintro rfl
        exact one_pow 2
    exact ⟨key, fun _ h1 h => h1 (key.mp h)⟩
