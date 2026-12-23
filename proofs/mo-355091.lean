import OMAStatements.S_mo_355091
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

open OMA.S_mo_355091
open scoped BigOperators Classical

namespace OMA.P_mo_355091

variable {K : Type} [Field K] [NumberField K]

abbrev IntegersIdeal (K : Type) [Field K] := Ideal (NumberField.RingOfIntegers K)

theorem bounded_finite (n : ℕ) :
    {P : IntegersIdeal K | P.IsPrime ∧ P ≠ ⊥ ∧ P.absNorm ≤ n}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le n).subset fun _ h => h.2.2

noncomputable def bounded (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Finset (IntegersIdeal K) := (bounded_finite n).toFinset

@[simp] theorem mem_bounded {P : IntegersIdeal K} {n : ℕ} :
    P ∈ bounded K n ↔ P.IsPrime ∧ P ≠ ⊥ ∧ P.absNorm ≤ n :=
  Set.Finite.mem_toFinset _

theorem sum_bounded (f : IntegersIdeal K → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    (∑ᶠ P, if P.IsPrime ∧ P ≠ ⊥ ∧ P.absNorm ≤ n then f P else 0) =
      ∑ P ∈ bounded K m, if P.absNorm ≤ n then f P else 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := bounded K m)]
  · apply Finset.sum_congr rfl
    intro P hP
    obtain ⟨hp, hb, _⟩ := mem_bounded.mp hP
    simp [hp, hb]
  · intro P hP
    by_contra h
    exact hP (if_neg fun hp => h (mem_bounded.mpr ⟨hp.1, hp.2.1, hp.2.2.trans hnm⟩))

theorem norm_pos {P : IntegersIdeal K} (hP : P ≠ ⊥) : 0 < P.absNorm :=
  Nat.pos_of_ne_zero fun h => hP (Ideal.absNorm_eq_zero_iff.mp h)

theorem primorial_mem {P : IntegersIdeal K} {n : ℕ} (hp : P.IsPrime)
    (hb : P ≠ ⊥) (hn : P.absNorm ≤ n) :
    (primorial n : NumberField.RingOfIntegers K) ∈ P := by
  letI : P.IsPrime := hp
  let R := NumberField.RingOfIntegers K ⧸ P
  let p := ringChar R
  have hd : p ∣ P.absNorm := ringChar.dvd (R := R) (by
    simpa only [R, map_natCast] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem P)))
  have hp0 : p ≠ 0 := fun h => (norm_pos hb).ne' (by simpa [h] using hd)
  have hprime : p.Prime := CharP.char_prime_of_ne_zero R hp0
  have hmem : (p : NumberField.RingOfIntegers K) ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast]
    exact CharP.cast_eq_zero R p
  obtain ⟨k, hk⟩ := hprime.dvd_primorial_iff.mpr ((Nat.le_of_dvd (norm_pos hb) hd).trans hn)
  rw [hk, Nat.cast_mul]
  exact P.mul_mem_right _ hmem

noncomputable def theta (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ P : IntegersIdeal K, if P.IsPrime ∧ P ≠ ⊥ ∧ P.absNorm ≤ n
    then Real.log (P.absNorm : ℝ) else 0

noncomputable def mertens (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ P : IntegersIdeal K, if P.IsPrime ∧ P ≠ ⊥ ∧ P.absNorm ≤ n
    then Real.log (P.absNorm : ℝ) / (P.absNorm : ℝ) else 0

theorem theta_bound (n : ℕ) :
    theta K n ≤ (Module.finrank ℚ K : ℝ) * (n : ℝ) * Real.log 4 := by
  let s := bounded K n
  let J : IntegersIdeal K := Ideal.span {(primorial n : NumberField.RingOfIntegers K)}
  have hJ : J ≤ ∏ P ∈ s, P := by
    change J ≤ ∏ P ∈ s, id P
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := id)]
    · refine le_iInf fun P => le_iInf fun hP => (Ideal.span_singleton_le_iff_mem _).mpr ?_
      obtain ⟨hp, hb, hn⟩ := mem_bounded.mp hP
      exact primorial_mem hp hb hn
    · intro P hP Q hQ hne
      obtain ⟨hp, hb, _⟩ := mem_bounded.mp hP
      obtain ⟨hq, hc, _⟩ := mem_bounded.mp hQ
      exact Ideal.isCoprime_iff_sup_eq.mpr ((hp.isMaximal hb).coprime_of_ne (hq.isMaximal hc) hne)
  have hnorm : J.absNorm = primorial n ^ Module.finrank ℚ K := by
    dsimp only [J]
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hx (P : IntegersIdeal K) (hP : P ∈ s) : 0 < (P.absNorm : ℝ) :=
    Nat.cast_pos.mpr (norm_pos (mem_bounded.mp hP).2.1)
  have hprod : (∏ P ∈ s, (P.absNorm : ℝ)) ≤ (primorial n : ℝ) ^ Module.finrank ℚ K := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le hJ
    rw [map_prod, hnorm] at hd
    exact_mod_cast Nat.le_of_dvd (pow_pos (primorial_pos n) _) hd
  unfold theta
  rw [sum_bounded _ (le_refl n)]
  change (∑ P ∈ s, if P.absNorm ≤ n then Real.log (P.absNorm : ℝ) else 0) ≤ _
  calc
    _ = ∑ P ∈ s, Real.log (P.absNorm : ℝ) :=
      Finset.sum_congr rfl fun P hP => if_pos (mem_bounded.mp hP).2.2
    _ = Real.log (∏ P ∈ s, (P.absNorm : ℝ)) :=
      (Real.log_prod fun P hP => (hx P hP).ne').symm
    _ ≤ Real.log ((primorial n : ℝ) ^ Module.finrank ℚ K) :=
      (Real.log_le_log_iff (Finset.prod_pos hx)
        (pow_pos (Nat.cast_pos.mpr (primorial_pos n)) _)).mpr hprod
    _ ≤ _ := by
      rw [mul_assoc, ← Real.log_pow (4 : ℝ) n, Real.log_pow (primorial n : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (Real.log_le_log_iff (Nat.cast_pos.mpr (primorial_pos n)) (by positivity)).mpr
      exact_mod_cast primorial_le_four_pow n

theorem adjusted_bound (n : ℕ) (hn : 1 ≤ n) :
    mertens K n - theta K n / (n : ℝ) ≤
      ((Module.finrank ℚ K : ℝ) * Real.log 4) * Real.log (n : ℝ) := by
  let C := (Module.finrank ℚ K : ℝ) * Real.log 4
  change _ ≤ C * _
  induction n, hn using Nat.le_induction with
  | base =>
    unfold mertens theta
    rw [sum_bounded _ (le_refl 1), sum_bounded _ (le_refl 1)]
    norm_num
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro P hP
    have hb := mem_bounded.mp hP
    have he : P.absNorm = 1 := by have := norm_pos hb.2.1; omega
    simp [he]
  | succ n hn ih =>
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep : mertens K (n + 1) - theta K (n + 1) / ((n + 1 : ℕ) : ℝ) =
        (mertens K n - theta K n / (n : ℝ)) +
          theta K n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
      unfold mertens theta
      rw [sum_bounded _ (le_refl (n + 1)), sum_bounded _ (le_refl (n + 1)),
        sum_bounded _ (Nat.le_succ n), sum_bounded _ (Nat.le_succ n)]
      simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro P hP
      have hs := (mem_bounded.mp hP).2.2
      rw [if_pos hs, if_pos hs]
      by_cases h : P.absNorm ≤ n
      · simp only [if_pos h]
        ring
      · have he : P.absNorm = n + 1 := by omega
        simp [if_neg h, he]
    rw [hstep]
    have ht : theta K n ≤ C * n := by unfold C; linear_combination theta_bound (K := K) n
    have hi : ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≥ 0 := by
      apply sub_nonneg.mpr
      exact inv_anti₀ hnr (by exact_mod_cast Nat.le_succ n)
    have hlog : (n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      rw [← Real.log_div hsr.ne' hnr.ne']
      convert Real.one_sub_inv_le_log_of_pos (div_pos hsr hnr) using 1
      field_simp
    have hc : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    linarith [mul_le_mul_of_nonneg_right ht hi, mul_le_mul_of_nonneg_left hlog hc]

end OMA.P_mo_355091

open OMA.P_mo_355091

theorem OMA.solution : type_of% @OMA.S_mo_355091.main := by
  intro K _ _
  refine ⟨bounded_finite, theta_bound, ?_⟩
  intro n hn
  change mertens K n ≤ _
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht := (div_le_iff₀ hn').mpr (show theta K n ≤
    ((Module.finrank ℚ K : ℝ) * Real.log 4) * n by
      linear_combination theta_bound (K := K) n)
  linarith [adjusted_bound (K := K) n hn]
