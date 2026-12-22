import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Inverse-box sampling and cofactor refinement

The Brun sieve controls the contribution of the smallest primes uniformly in the shift.
For the remaining primes, the Chinese remainder theorem lets us bound an exponential
moment of the change in the count as each residue class is removed. Thus only a small
fraction of shifts can have a large error. The common residue classes of the cofactors
and their hits let us use the same exceptional shifts to build a thin list of slopes
for each parent prime. Averaging over child primes and then over cofactors gives the
required incidence density.
-/
-- The Brun sieve and Mertens estimates are from Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.
namespace Erdos687H3P1.Mertens
open Finset Real

/-
# Mertens first theorem and elementary Abel summation corollaries

Adapted from `OMALib.Mertens` (Mertens first theorem via Legendre factorial valuation and
`Chebyshev.theta_le_log4_mul_x`), followed by discrete Abel summation bounds for
reciprocal-prime sums and Euler products.
-/

lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

noncomputable def CM : ℝ := Real.log 4 + 1 + primePowerConst

lemma CM_pos : 0 < CM := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := primePowerConst_nonneg
  unfold CM
  linarith

lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ CM := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold CM; constructor <;> linarith

lemma sum_Ioc_sub_prev (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Discrete Abel summation bound for bounded error sequences weighted by a nonneg antitone `f`. -/
lemma abel_error_sum_le {E f : ℕ → ℝ} {C : ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hE : ∀ n, A ≤ n → n ≤ B → |E n| ≤ C)
    (hf_nn : ∀ n, A ≤ n → n ≤ B → 0 ≤ f n)
    (hf_anti : ∀ n, A ≤ n → n < B → f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * C * f A := by
  have htel : ∀ m, A ≤ m →
      ∑ n ∈ Finset.Ioc A m, (E n - E (n - 1)) * f n =
        E m * f m - E A * f A + ∑ n ∈ Finset.Ico A m, E n * (f n - f (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have hIoc : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel B hAB]
  have hsum_le : ∑ n ∈ Finset.Ico A B, E n * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn'.1 hn'.2)
    have hEn : E n ≤ C := (abs_le.mp (hE n hn'.1 hn'.2.le)).2
    exact mul_le_mul_of_nonneg_right hEn hdiff
  have htelesc : ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) = C * (f A - f B) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsub : ∀ m, A ≤ m → ∑ n ∈ Finset.Ico A m, (f n - f (n + 1)) = f A - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
        have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ihj]
        ring
    exact hsub B hAB
  have h1 : E B * f B ≤ C * f B :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hE B hAB le_rfl)).2 (hf_nn B hAB le_rfl)
  have h2 : -E A * f A ≤ C * f A := by
    have := (abs_le.mp (hE A le_rfl hAB)).1
    have := hf_nn A le_rfl hAB
    nlinarith
  linarith

lemma sum_primes_Ioc_weighted_eq {f : ℕ → ℝ} {A B : ℕ} :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p =
      ∑ n ∈ Finset.Ioc A B,
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
         (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have hstep : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hpn, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        refine ⟨?_, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hpp hp
        · omega
      · rintro ⟨hpn, hpp⟩
        exact ⟨by omega, hpp⟩
  rw [hstep]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot, add_sub_cancel_right]
  · simp

lemma sum_inv_p_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      Real.log (Real.log B / Real.log A) := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hrat_pos : 0 < Real.log n / Real.log (n - 1 : ℕ) := div_pos hl2 hl1
      have h1 : 1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ ≤
          Real.log (Real.log n / Real.log (n - 1 : ℕ)) := by
        have h := Real.add_one_le_exp (-Real.log (Real.log n / Real.log (n - 1 : ℕ)))
        rw [Real.exp_neg, Real.exp_log hrat_pos] at h
        linarith
      rw [Real.log_div hl2.ne' hl1.ne'] at h1
      dsimp [f]
      have heq : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log n) =
          1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ := by
        field_simp
      rwa [heq]
    have htel := sum_Ioc_sub_prev (fun n => Real.log (Real.log (n : ℝ))) hAB
    have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    rw [Real.log_div hlB.ne' hlA.ne']
    exact hle.trans_eq htel
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / Real.log A := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  linarith


lemma one_sub_inv_inv_le_exp_two {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * (p : ℝ)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv_le : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ h1sub_pos]
    have hsq : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv_le (by positivity)
    nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ)⁻¹)])


lemma eulerProd_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith


end Erdos687H3P1.Mertens

namespace Erdos687H3P1.BrunSieve

open Finset Real Erdos687H3P1.Mertens

private lemma alternating_choose_sum {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) =
      (-1 : ℝ) ^ m * ((n - 1).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : n.choose (m + 1) = (n - 1).choose m + (n - 1).choose (m + 1) := by
      have h := Nat.choose_succ_succ (n - 1) m
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at h
      exact h
    have hpas_r : (n.choose (m + 1) : ℝ) = ((n - 1).choose m : ℝ) + ((n - 1).choose (m + 1) : ℝ) := by
      exact_mod_cast hpas
    rw [hpas_r, pow_succ (-1 : ℝ) m]
    ring

private lemma alternating_powerset_eq (B : Finset ℕ) (M : ℕ) :
    ∑ D ∈ B.powerset.filter (fun D => D.card ≤ M), (-1 : ℝ) ^ D.card =
      ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * (B.card.choose j : ℝ) := by
  have hpart : B.powerset.filter (fun D => D.card ≤ M) =
      (Finset.range (M + 1)).biUnion (fun j => B.powersetCard j) := by
    ext D
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hDB, hcard⟩
      exact ⟨D.card, by omega, hDB, rfl⟩
    · rintro ⟨j, hj, hDB, rfl⟩
      exact ⟨hDB, by omega⟩
  have hpw : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint (fun j => B.powersetCard j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro D hDi hDj
    have hi := (mem_powersetCard.mp hDi).2
    have hj := (mem_powersetCard.mp hDj).2
    exact hij (hi.symm.trans hj)
  rw [hpart, Finset.sum_biUnion hpw]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∑ D ∈ B.powersetCard j, (-1 : ℝ) ^ D.card =
      ∑ _D ∈ B.powersetCard j, (-1 : ℝ) ^ j :=
    Finset.sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

private lemma icc_succ_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Icc a (b + 1) = insert (b + 1) (Icc a b) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

private def brunCap (upper : Bool) (b : ℕ → ℕ) (i : ℕ) : ℕ :=
  if upper then 2 * b i else 2 * b i - 1

private def brunPredIco (upper : Bool) (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (i : ℕ) (D : Finset ℕ) : Prop :=
  ∀ j ∈ Ico 1 i, (D ∩ Q j).card ≤ brunCap upper b j

private instance instDecidableBrunPredIco (upper : Bool) (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (i : ℕ) :
    DecidablePred (brunPredIco upper Q b i) :=
  fun _ => Finset.decidableDforallFinset

private def brunPred (upper : Bool) (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (r : ℕ) (D : Finset ℕ) : Prop :=
  ∀ i ∈ Icc 1 r, (D ∩ Q i).card ≤ brunCap upper b i

private instance instDecidableBrunPred (upper : Bool) (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (r : ℕ) :
    DecidablePred (brunPred upper Q b r) :=
  fun _ => Finset.decidableDforallFinset

/-- Unified Brun pointwise bound: for `upper = true`, the truncated inclusion-exclusion sum
upper-bounds `1_{B = ∅}`; for `upper = false`, it lower-bounds `1_{B = ∅}`. -/
private lemma brun_pointwise (upper : Bool) (P : ℕ → Finset ℕ) (b : ℕ → ℕ)
    (hb1 : 1 ≤ b 1) (hb_mono : ∀ i, 1 ≤ i → b i ≤ b (i + 1))
    (hdisj : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j)) :
    ∀ (r : ℕ) (B : Finset ℕ), B ⊆ (Icc 1 r).biUnion P →
      let sgn : ℝ := if upper then 1 else -1
      0 ≤ sgn * (∑ D ∈ B.powerset.filter (brunPred upper (fun k => (Icc 1 k).biUnion P) b r),
          (-1 : ℝ) ^ D.card - (if B = ∅ then (1 : ℝ) else 0)) := by
  have hb_ge1 : ∀ k, 1 ≤ k → 1 ≤ b k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hb1
    | succ m hm ih => exact ih.trans (hb_mono m hm)
  have hcap_mono : ∀ i, 1 ≤ i → brunCap upper b i ≤ brunCap upper b (i + 1) := by
    intro i hi
    have := hb_mono i hi
    cases upper <;> dsimp [brunCap] <;> omega
  intro r
  induction r with
  | zero =>
    intro B hB
    have hBe : B = ∅ := by
      rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hB
      exact Finset.subset_empty.mp hB
    subst hBe
    have hfilt : (∅ : Finset ℕ).powerset.filter
        (brunPred upper (fun k => (Icc 1 k).biUnion P) b 0) = {∅} := by
      ext D; simp [brunPred]
    dsimp only
    rw [hfilt]; simp
  | succ r ih =>
    intro B hB
    let Q : ℕ → Finset ℕ := fun k => (Icc 1 k).biUnion P
    have hQsucc : Q (r + 1) = Q r ∪ P (r + 1) := by
      dsimp [Q]
      rw [icc_succ_eq_insert (by omega : 1 ≤ r + 1), Finset.biUnion_insert, Finset.union_comm]
    have hQdisj : Disjoint (Q r) (P (r + 1)) := by
      rw [Finset.disjoint_left]
      intro x hxQ hxP
      rw [mem_biUnion] at hxQ
      obtain ⟨j, hj, hxj⟩ := hxQ
      have hj_mem := mem_Icc.mp hj
      exact Finset.disjoint_left.mp (hdisj j (r + 1) hj_mem.1 (by omega) (by omega)) hxj hxP
    let B' := B ∩ Q r
    let B₁ := B ∩ P (r + 1)
    have hB_union : B = B' ∪ B₁ := by
      ext x
      simp only [B', B₁, mem_union, mem_inter]
      constructor
      · intro hxB
        have hxQ : x ∈ Q (r + 1) := hB hxB
        rw [hQsucc, mem_union] at hxQ
        rcases hxQ with h | h
        · exact Or.inl ⟨hxB, h⟩
        · exact Or.inr ⟨hxB, h⟩
      · rintro (⟨hxB, _⟩ | ⟨hxB, _⟩) <;> exact hxB
    by_cases hB₁_empty : B₁ = ∅
    · have hBeq : B = B' := by rw [hB_union, hB₁_empty, Finset.union_empty]
      have hB_sub : B ⊆ Q r := by rw [hBeq]; exact Finset.inter_subset_right
      have hfilt_eq :
          B.powerset.filter (brunPred upper Q b (r + 1)) =
          B.powerset.filter (brunPred upper Q b r) := by
        ext D
        simp only [mem_filter, mem_powerset, brunPred]
        constructor
        · rintro ⟨hDB, hall⟩
          exact ⟨hDB, fun i hi => hall i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.le_succ r)⟩)⟩
        · rintro ⟨hDB, hall⟩
          refine ⟨hDB, fun i hi => ?_⟩
          have hi' := mem_Icc.mp hi
          by_cases hir : i ≤ r
          · exact hall i (mem_Icc.mpr ⟨hi'.1, hir⟩)
          · have hieq : i = r + 1 := by omega
            subst hieq
            have hDsub : D ⊆ Q r := hDB.trans hB_sub
            have hDQ : D ∩ Q (r + 1) = D := by
              rw [hQsucc]
              exact Finset.inter_eq_left.mpr (hDsub.trans Finset.subset_union_left)
            rw [hDQ]
            by_cases hr0 : r = 0
            · subst hr0
              have hDe : D = ∅ := by
                dsimp [Q] at hDsub
                rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hDsub
                exact Finset.subset_empty.mp hDsub
              subst hDe
              simp only [Finset.card_empty]
              exact Nat.zero_le _
            · have hr1 : 1 ≤ r := by omega
              have hDr := hall r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
              rw [Finset.inter_eq_left.mpr hDsub] at hDr
              exact hDr.trans (hcap_mono r hr1)
      dsimp only
      change 0 ≤ (if upper then (1 : ℝ) else -1) *
        (∑ D ∈ B.powerset.filter (brunPred upper Q b (r + 1)), (-1 : ℝ) ^ D.card -
          if B = ∅ then 1 else 0)
      rw [hfilt_eq]
      exact ih B hB_sub
    · have hB₁_ne : B₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB₁_empty
      have hB_ne : B ≠ ∅ := by
        intro h
        obtain ⟨x, hx⟩ := hB₁_ne
        simp [B₁, h] at hx
      dsimp only
      rw [if_neg hB_ne, sub_zero]
      let M := brunCap upper b (r + 1)
      have hM_sgn : (if upper then (1 : ℝ) else -1) * (-1 : ℝ) ^ M = 1 := by
        cases upper
        · simp only [Bool.false_eq_true, ↓reduceIte, M, brunCap]
          have hbr1 : 1 ≤ b (r + 1) := hb_ge1 (r + 1) (by omega)
          have hMeq : 2 * b (r + 1) - 1 = 2 * (b (r + 1) - 1) + 1 := by omega
          rw [hMeq, pow_succ, pow_mul]; norm_num
        · simp only [↓reduceIte, M, brunCap, one_mul]
          rw [pow_mul]; norm_num
      let F_prev := B'.powerset.filter (brunPred upper Q b r)
      let F_full := B.powerset.filter (brunPred upper Q b (r + 1))
      let S_sig := F_prev.sigma fun D' => B₁.powerset.filter (fun D₁ => D₁.card ≤ M - D'.card)
      have hD'_le_M : ∀ D' ∈ F_prev, D'.card ≤ M := by
        intro D' hD'
        have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
        by_cases hr0 : r = 0
        · subst hr0
          dsimp [Q] at hD'sub
          rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hD'sub
          rw [Finset.subset_empty.mp hD'sub]
          simp [M]
        · have hr1 : 1 ≤ r := by omega
          have h := (mem_filter.mp hD').2 r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
          rw [Finset.inter_eq_left.mpr hD'sub] at h
          exact h.trans (hcap_mono r hr1)
      have hbij : ∑ D ∈ F_full, (-1 : ℝ) ^ D.card =
          ∑ x ∈ S_sig, (-1 : ℝ) ^ (x.1 ∪ x.2).card := by
        refine (Finset.sum_nbij (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_sigma] at hx
          obtain ⟨hD', hD₁⟩ := hx
          have hD'p := mem_filter.mp hD'
          have hD₁p := mem_filter.mp hD₁
          have hD'B' : x.1 ⊆ B' := mem_powerset.mp hD'p.1
          have hD₁B₁ : x.2 ⊆ B₁ := mem_powerset.mp hD₁p.1
          have hdisj_x : Disjoint x.1 x.2 :=
            Disjoint.mono (hD'B'.trans Finset.inter_subset_right)
              (hD₁B₁.trans Finset.inter_subset_right) hQdisj
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun i hi => ?_⟩
          · rw [hB_union]; exact Finset.union_subset_union hD'B' hD₁B₁
          · have hi' := mem_Icc.mp hi
            by_cases hir : i ≤ r
            · have hQi_sub : Q i ⊆ Q r :=
                Finset.biUnion_subset_biUnion_of_subset_left P (Finset.Icc_subset_Icc_right hir)
              have hdisj_2 : Disjoint x.2 (Q i) :=
                Disjoint.mono (hD₁B₁.trans Finset.inter_subset_right) hQi_sub hQdisj.symm
              have hinter : (x.1 ∪ x.2) ∩ Q i = x.1 ∩ Q i := by
                rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_2,
                  Finset.union_empty]
              rw [hinter]
              exact hD'p.2 i (mem_Icc.mpr ⟨hi'.1, hir⟩)
            · have hieq : i = r + 1 := by omega
              subst hieq
              have hsub_Q : x.1 ∪ x.2 ⊆ Q (r + 1) := by
                rw [hQsucc]
                exact Finset.union_subset_union (hD'B'.trans Finset.inter_subset_right)
                  (hD₁B₁.trans Finset.inter_subset_right)
              rw [Finset.inter_eq_left.mpr hsub_Q, Finset.card_union_of_disjoint hdisj_x]
              have h1 := hD'_le_M x.1 hD'
              have h2 : x.2.card ≤ M - x.1.card := hD₁p.2
              change x.1.card + x.2.card ≤ M
              omega
        · intro x hx y hy hxy
          rw [mem_coe, mem_sigma] at hx hy
          have hx1 : x.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hx.1).1).trans Finset.inter_subset_right
          have hx2 : x.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hx.2).1).trans Finset.inter_subset_right
          have hy1 : y.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hy.1).1).trans Finset.inter_subset_right
          have hy2 : y.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hy.2).1).trans Finset.inter_subset_right
          have heq1 : x.1 = y.1 := by
            have := congrArg (· ∩ Q r) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 hQdisj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 hQdisj.symm),
              Finset.union_empty] using this
          have heq2 : x.2 = y.2 := by
            have := congrArg (· ∩ P (r + 1)) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 hQdisj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 hQdisj),
              Finset.empty_union] using this
          exact Sigma.ext heq1 (heq_of_eq heq2)
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDB : D ⊆ B := mem_powerset.mp hDp.1
          let D' := D ∩ Q r
          let D₁ := D ∩ P (r + 1)
          have hD_eq : D' ∪ D₁ = D := by
            ext z
            simp only [D', D₁, mem_union, mem_inter]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              have hzQ : z ∈ Q (r + 1) := hB (hDB hz)
              rw [hQsucc, mem_union] at hzQ
              rcases hzQ with h | h
              · exact Or.inl ⟨hz, h⟩
              · exact Or.inr ⟨hz, h⟩
          have hD'mem : D' ∈ F_prev := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), fun i hi => ?_⟩
            have hi' := mem_Icc.mp hi
            have hQi_sub : Q i ⊆ Q r :=
              Finset.biUnion_subset_biUnion_of_subset_left P (Finset.Icc_subset_Icc_right hi'.2)
            have hinter : D' ∩ Q i = D ∩ Q i := by
              dsimp [D']
              rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQi_sub]
            rw [hinter]
            exact hDp.2 i (mem_Icc.mpr ⟨hi'.1, hi'.2.trans (Nat.le_succ r)⟩)
          have hD₁mem : D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card) := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), ?_⟩
            have hdisj_D : Disjoint D' D₁ :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hQdisj
            have htot := hDp.2 (r + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
            have hDQ : D ∩ Q (r + 1) = D := Finset.inter_eq_left.mpr (hDB.trans hB)
            rw [hDQ, ← hD_eq, Finset.card_union_of_disjoint hdisj_D] at htot
            change D₁.card ≤ M - D'.card
            dsimp [M]
            omega
          exact ⟨⟨D', D₁⟩, mem_coe.mpr (mem_sigma.mpr ⟨hD'mem, hD₁mem⟩), hD_eq⟩
        · intro _ _; rfl
      change 0 ≤ (if upper then (1 : ℝ) else -1) * ∑ D ∈ F_full, (-1 : ℝ) ^ D.card
      rw [hbij, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_nonneg fun D' hD' => ?_
      have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
      have hfactor : ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card),
          (-1 : ℝ) ^ (D' ∪ D₁).card =
          (-1 : ℝ) ^ D'.card *
            ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card), (-1 : ℝ) ^ D₁.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D₁ hD₁ => ?_
        have hD₁sub : D₁ ⊆ P (r + 1) :=
          (mem_powerset.mp (mem_filter.mp hD₁).1).trans Finset.inter_subset_right
        have hdisj_D : Disjoint D' D₁ := Disjoint.mono hD'sub hD₁sub hQdisj
        rw [Finset.card_union_of_disjoint hdisj_D, pow_add]
      rw [hfactor, alternating_powerset_eq,
        alternating_choose_sum (Finset.card_pos.mpr hB₁_ne)]
      have hrearr : (if upper then (1 : ℝ) else -1) *
          ((-1 : ℝ) ^ D'.card * ((-1 : ℝ) ^ (M - D'.card) * ((B₁.card - 1).choose (M - D'.card) : ℝ))) =
          ((if upper then (1 : ℝ) else -1) * ((-1 : ℝ) ^ D'.card * (-1 : ℝ) ^ (M - D'.card))) *
            ((B₁.card - 1).choose (M - D'.card) : ℝ) := by ring
      rw [hrearr, ← pow_add, Nat.add_sub_of_le (hD'_le_M D' hD'), hM_sgn, one_mul]
      exact Nat.cast_nonneg _

/-- Counting elements of `[1, y]` in a fixed residue class modulo `d > 0` has error at most `1`. -/
lemma count_modEq_Icc_error {d : ℕ} (hd : 0 < d) (k y : ℕ) :
    |(((Icc 1 y).filter fun m => m ≡ k [MOD d]).card : ℝ) - (y : ℝ) / (d : ℝ)| ≤ 1 := by
  let r := k % d
  let r' := if r = 0 then d else r
  have hr_lt : r < d := Nat.mod_lt k hd
  have hr'1 : 1 ≤ r' := by dsimp [r', r]; split_ifs <;> omega
  have hr'd : r' ≤ d := by dsimp [r', r]; split_ifs <;> omega
  have hr'mod : r' % d = r := by
    dsimp [r', r]
    split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt hr_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hyr : y < r'
  · have hemp : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [mem_filter, mem_Icc] at hm
      have hmod : m % d = r := hm.2
      have hm_lt : m < d := by omega
      have hmr : m = r := by rwa [Nat.mod_eq_of_lt hm_lt] at hmod
      dsimp [r'] at hyr
      split_ifs at hyr with h0 <;> omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity), div_le_one hd_pos]
    exact_mod_cast (show y ≤ d by omega)
  · push Not at hyr
    let q := (y - r') / d
    have hcard : ((Icc 1 y).filter fun m => m ≡ k [MOD d]).card = q + 1 := by
      have himg : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) =
          (Finset.range (q + 1)).image (fun j => j * d + r') := by
        ext m
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨hm1, hmy⟩, hmod⟩
          have hmr' : r' ≤ m := by
            by_contra hlt
            push Not at hlt
            have hm_lt_d : m < d := by omega
            have := Nat.mod_eq_of_lt hm_lt_d
            have hmd : m % d = r := hmod
            dsimp [r'] at hlt
            split_ifs at hlt with h0 <;> omega
          have hdvd : d ∣ m - r' := by
            have h1 : m ≡ r' [MOD d] := hmod.trans (Nat.ModEq.symm (by
              change r' % d = k % d; exact hr'mod))
            exact (Nat.modEq_iff_dvd' hmr').mp h1.symm
          obtain ⟨j, hj⟩ := hdvd
          have hmeq : j * d + r' = m := by rw [Nat.mul_comm]; omega
          refine ⟨j, ?_, hmeq⟩
          have hj_le : j ≤ q := by
            dsimp [q]; exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
          omega
        · rintro ⟨j, hj, rfl⟩
          have hj_le : j ≤ q := by omega
          have hmul : j * d ≤ y - r' := by
            have hqmul : q * d ≤ y - r' := Nat.div_mul_le_self (y - r') d
            exact (Nat.mul_le_mul_right d hj_le).trans hqmul
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          change (j * d + r') % d = k % d
          rw [Nat.mul_add_mod_self_right, hr'mod]
      rw [himg, Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel h)), Finset.card_range]
    rw [hcard, abs_le]
    have hlo_nat : q * d ≤ y := (Nat.div_mul_le_self (y - r') d).trans (Nat.sub_le y r')
    have hhi_nat : y < (q + 2) * d := by
      have hlt : y - r' < (q + 1) * d := by
        dsimp [q]
        rw [Nat.add_mul, Nat.one_mul]
        have hdm : ((y - r') / d) * d + (y - r') % d = y - r' := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (y - r') d
        have := Nat.mod_lt (y - r') hd
        omega
      rw [show q + 2 = (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hlo : (q : ℝ) ≤ (y : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; exact_mod_cast hlo_nat
    have hhi : (y : ℝ) / (d : ℝ) ≤ (q : ℝ) + 2 := by
      rw [div_le_iff₀ hd_pos]
      have : (y : ℝ) < ((q + 2 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hhi_nat
      push_cast at this; linarith
    push_cast
    constructor <;> linarith

private lemma finset_prod_dvd_of_nat_coprime {D : Finset ℕ} {n : ℕ}
    (hcop : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id))
    (hdvd : ∀ p ∈ D, p ∣ n) : (∏ p ∈ D, p) ∣ n := by
  induction D using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have hcop_s : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
      hcop.mono fun x hx => Finset.mem_coe.mpr (Finset.mem_cons_of_mem (Finset.mem_coe.mp hx))
    have hs_dvd : (∏ p ∈ s, p) ∣ n := ih hcop_s (fun p hp => hdvd p (Finset.mem_cons_of_mem hp))
    have ha_dvd : a ∣ n := hdvd a (Finset.mem_cons_self a s)
    have ha_cop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_coe.mpr (Finset.mem_cons_self a s))
          (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hp))
          (fun heq => has (heq ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Chinese remainder theorem equivalence for a finite set of primes. -/
lemma exists_crt_residue {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (a : ℕ → ℕ) :
    ∃ k : ℕ, ∀ m : ℕ, (∀ p ∈ D, m ≡ a p [MOD p]) ↔ m ≡ k [MOD (∏ p ∈ D, p)] := by
  let d := ∏ p ∈ D, p
  have hs : ∀ p ∈ D, id p ≠ 0 := fun p hp => (hD p hp).ne_zero
  have pp : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hD p hp) (hD q hq)).2 hpq
  let k := Nat.chineseRemainderOfFinset a id D hs pp
  refine ⟨k, fun m => ?_⟩
  constructor
  · intro hm
    have hmk : ∀ p ∈ D, m ≡ (k : ℕ) [MOD p] := fun p hp => (hm p hp).trans (k.2 p hp).symm
    rcases le_total (k : ℕ) m with hle | hle
    · apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' hle).mpr
      exact finset_prod_dvd_of_nat_coprime pp fun p hp => (Nat.modEq_iff_dvd' hle).mp (hmk p hp).symm
    · apply (Nat.modEq_iff_dvd' hle).mpr
      exact finset_prod_dvd_of_nat_coprime pp fun p hp => (Nat.modEq_iff_dvd' hle).mp (hmk p hp)
  · intro hmd p hp
    have hpd : p ∣ d := Finset.dvd_prod_of_mem id hp
    exact (hmd.of_dvd hpd).trans (k.2 p hp)

/-- Chinese remainder theorem count of simultaneous residue hits in `[1, y]`. -/
private lemma crt_count_sub_div_le_one {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime)
    (a : ℕ → ℕ) (y : ℕ) :
    |(((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
      (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤ 1 := by
  let d := ∏ p ∈ D, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hD p hp).pos
  obtain ⟨k, hk⟩ := exists_crt_residue hD a
  have hfilt : ((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]) =
      ((Icc 1 y).filter fun m => m ≡ k [MOD d]) := by
    ext m; simp only [mem_filter]; exact and_congr_right fun _ => hk m
  have hprod : (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹) = (y : ℝ) / (d : ℝ) := by
    rw [div_eq_mul_inv]; congr 1; dsimp [d]; rw [Nat.cast_prod, Finset.prod_inv_distrib]
  rw [hfilt, hprod]
  exact count_modEq_Icc_error hd_pos k y

private lemma eulerProd_eq_powerset_sum (S : Finset ℕ) :
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹) =
      ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
  have h1 : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = ∏ p ∈ S, (-(p : ℝ)⁻¹ + 1) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

private lemma eulerProd_ge_inv {z : ℕ} (hz : 1 ≤ z) :
    (z : ℝ)⁻¹ ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have htele : ∏ n ∈ Icc 2 z, (1 - (n : ℝ)⁻¹) = (z : ℝ)⁻¹ := by
    induction z, hz using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      push_cast; field_simp; ring
  rw [← htele]
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ Icc 2 z := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹) ≤ 1 := by
    apply Finset.prod_le_one
    · intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hn).1).1
      have hinv : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn2
      linarith
    · intro n _; have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      linarith
  have hpos : 0 ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    (eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2).le
  calc (∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹)) *
        (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
      ≤ 1 * (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right hle1 hpos
    _ = _ := one_mul _

/-- Rankin's trick bound on the tail of reciprocal products over subsets of size `≥ m`. -/
private lemma brun_tail_bound (Q : Finset ℕ) (m : ℕ) :
    ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
  have h1 : ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ)) *
        ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
    rw [Finset.mul_sum]
    calc ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
        ≤ ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card),
            Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hmD : (m : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (mem_filter.mp hD).2
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul, mul_one,
            ← mul_assoc, ← Real.exp_add]
          have hexp_ge1 : (1 : ℝ) ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) :=
            Real.one_le_exp (by linarith)
          have hprod_nn : 0 ≤ ∏ p ∈ D, (p : ℝ)⁻¹ := Finset.prod_nonneg fun _ _ => by positivity
          calc ∏ p ∈ D, (p : ℝ)⁻¹ = 1 * ∏ p ∈ D, (p : ℝ)⁻¹ := (one_mul _).symm
            _ ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) * ∏ p ∈ D, (p : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hexp_ge1 hprod_nn
      _ ≤ ∑ D ∈ Q.powerset, Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
          positivity
  have h2 : ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) =
      ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) := by
    have hadd := Finset.prod_add (fun p : ℕ => Real.exp 1 * (p : ℝ)⁻¹) (fun _ => (1 : ℝ)) Q
    have hcomm : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) =
        ∏ p ∈ Q, (Real.exp 1 * (p : ℝ)⁻¹ + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, hadd]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.prod_const_one, mul_one]
  have h3 : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) ≤
      Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro _ _; positivity
    · intro p _; linarith [Real.add_one_le_exp (Real.exp 1 * (p : ℝ)⁻¹)]
  calc ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
      ≤ Real.exp (-(m : ℝ)) * Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.le.trans h3) (by positivity))
    _ = Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := (Real.exp_add _ _).symm

/-- Distinct finite sets of primes have distinct products. -/
private lemma prime_finset_prod_injOn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (P.powerset : Set (Finset ℕ)) := by
  intro D₁ hD₁ D₂ hD₂ heq
  have hD₁p : ∀ p ∈ D₁, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₁) hp)
  have hD₂p : ∀ p ∈ D₂, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₂) hp)
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have hdvd : p ∣ ∏ q ∈ D₂, q := by rw [← heq]; exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₁p p hp).prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = q := ((hD₂p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₁p p hp).ne_one
    rwa [hpeq]
  · intro hp
    have hdvd : p ∣ ∏ q ∈ D₁, q := by rw [heq]; exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₂p p hp).prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = q := ((hD₁p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₂p p hp).ne_one
    rwa [hpeq]

/-- Summation by parts identity for Brun's dyadic block exponents. -/
private lemma brun_dyadic_weight_bound (b K : ℕ) :
    ∀ r : ℕ, 1 ≤ r →
      ((2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1)) +
        ∑ i ∈ Icc 1 (r - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
      (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have hsum_eq : ∑ i ∈ Icc 1 (m - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
        (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (m - 1) -
          ((2 * b + 2 * K * m : ℝ) / (2 : ℝ) ^ (m - 1)) := by linarith
    rw [hsum_eq, hpow]
    have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma geom_half_sum_le_one (r : ℕ) :
    ∑ i ∈ Icc 1 r, ((1 / 2 : ℝ) ^ i) ≤ 1 := by
  have heq : ∀ n : ℕ, ∑ i ∈ Icc 1 n, ((1 / 2 : ℝ) ^ i) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, pow_succ]; ring
  rw [heq r]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  linarith

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rw [Real.log_exp, Real.log_pow] at h2
  push_cast at h2; linarith

/-- Reciprocal prime sum over `(cut i, z]` using `Sec1_Mertens.sum_inv_p_Ioc_le`. -/
private lemma brun_block_recip_sum_le {z i : ℕ} (hz : 16 ≤ z) (hi : 1 ≤ i) :
    let L := Nat.log 2 z + 1
    let c := min z (2 ^ (L / 2 ^ i))
    ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤ (4 * CM + 1) + 2 * (i : ℝ) := by
  intro L c
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL_ge5 : 5 ≤ L := by
    dsimp [L]
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ z)
    omega
  have hc_eq : c = 2 ^ (L / 2 ^ i) := by
    dsimp [c]
    apply min_eq_right
    have hdiv : L / 2 ^ i ≤ L - 1 := by
      have h2i : 2 ≤ 2 ^ i := calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      have hq : L / 2 ^ i ≤ L / 2 := Nat.div_le_div_left h2i (by norm_num)
      omega
    have h1 : 2 ^ (L / 2 ^ i) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hdiv
    have h2 : 2 ^ (L - 1) ≤ z := by
      rw [show L - 1 = Nat.log 2 z from Nat.add_sub_cancel _ 1]
      exact Nat.pow_log_le_self 2 (by omega)
    exact h1.trans h2
  have hc_le_z : c ≤ z := min_le_left _ _
  have hz_lt_2L : (z : ℝ) < (2 : ℝ) ^ L := by
    have : z < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z
    exact_mod_cast this
  have hlogz_le : Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    calc Real.log (z : ℝ) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hz_pos hz_lt_2L.le
      _ = (L : ℝ) * Real.log 2 := Real.log_pow 2 L
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  by_cases hc2 : 2 ≤ c
  · have hq1 : 1 ≤ L / 2 ^ i := by
      by_contra h0
      push Not at h0
      have h0' : L / 2 ^ i = 0 := Nat.lt_one_iff.mp h0
      rw [h0', pow_zero] at hc_eq
      omega
    have hbase := sum_inv_p_Ioc_le hc2 hc_le_z
    have hlogc_eq : Real.log (c : ℝ) = ((L / 2 ^ i : ℕ) : ℝ) * Real.log 2 := by
      rw [hc_eq]; push_cast; rw [Real.log_pow]
    have hlogc_ge_half : (1 : ℝ) / 2 ≤ Real.log (c : ℝ) := by
      rw [hlogc_eq]
      have h1 : (1 : ℝ) ≤ ((L / 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hq1
      nlinarith [half_le_log_two]
    have hlogc_pos : 0 < Real.log (c : ℝ) := by linarith
    have hratio : Real.log (z : ℝ) / Real.log (c : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
      rw [div_le_iff₀ hlogc_pos, hlogc_eq]
      have hnat : L ≤ 2 ^ (i + 1) * (L / 2 ^ i) := by
        rw [pow_succ, Nat.mul_assoc]
        have hdm := Nat.div_add_mod L (2 ^ i)
        have hmod := Nat.mod_lt L (Nat.two_pow_pos i)
        have hL_le : L ≤ 2 ^ i * (L / 2 ^ i + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact hL_le.trans (Nat.mul_le_mul_left _ (by omega : L / 2 ^ i + 1 ≤ 2 * (L / 2 ^ i)))
      have hnat_r : (L : ℝ) ≤ (2 : ℝ) ^ (i + 1) * ((L / 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hnat
      calc Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := hlogz_le
        _ ≤ ((2 : ℝ) ^ (i + 1) * ((L / 2 ^ i : ℕ) : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hnat_r hlog2_pos.le
        _ = (2 : ℝ) ^ (i + 1) * (((L / 2 ^ i : ℕ) : ℝ) * Real.log 2) := by ring
    have hlog_ratio : Real.log (Real.log (z : ℝ) / Real.log (c : ℝ)) ≤ (i : ℝ) + 1 := by
      calc Real.log (Real.log (z : ℝ) / Real.log (c : ℝ))
          ≤ Real.log ((2 : ℝ) ^ (i + 1)) := Real.log_le_log (div_pos hlogz_pos hlogc_pos) hratio
        _ = ((i + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (i + 1)
        _ ≤ (i : ℝ) + 1 := by push_cast; nlinarith
    have herr : 2 * CM / Real.log (c : ℝ) ≤ 4 * CM := by
      rw [div_le_iff₀ hlogc_pos]; have := CM_pos; nlinarith
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  · push Not at hc2
    have hdiv0 : L / 2 ^ i = 0 := by
      by_contra hne
      have h1 : 1 ≤ L / 2 ^ i := Nat.pos_of_ne_zero hne
      have h2 : 2 ≤ 2 ^ (L / 2 ^ i) := calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (L / 2 ^ i) := Nat.pow_le_pow_right (by norm_num) h1
      rw [← hc_eq] at h2; omega
    have hL_lt : L < 2 ^ i := (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (Nat.two_pow_pos i).ne'
    have hsub : (Ioc c z).filter Nat.Prime ⊆
        insert 2 ((Ioc 2 z).filter Nat.Prime) := by
      intro q hq
      rw [mem_filter, mem_Ioc] at hq
      rw [mem_insert, mem_filter, mem_Ioc]
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · have := hq.2.two_le; exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have h2_not : 2 ∉ (Ioc 2 z).filter Nat.Prime := by simp
    have hsum_split : ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤
        (2 : ℝ)⁻¹ + ∑ q ∈ (Ioc 2 z).filter Nat.Prime, (q : ℝ)⁻¹ := by
      calc ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹
          ≤ ∑ q ∈ insert 2 ((Ioc 2 z).filter Nat.Prime), (q : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (2 : ℝ)⁻¹ + ∑ q ∈ (Ioc 2 z).filter Nat.Prime, (q : ℝ)⁻¹ := by
            rw [Finset.sum_insert h2_not]; norm_num
    have hbase := sum_inv_p_Ioc_le (show 2 ≤ 2 by norm_num) (by omega : 2 ≤ z)
    have hratio : Real.log (z : ℝ) / Real.log (2 : ℝ) ≤ (2 : ℝ) ^ i := by
      rw [div_le_iff₀ hlog2_pos]
      have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast hL_lt.le
      calc Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := hlogz_le
        _ ≤ (2 : ℝ) ^ i * Real.log 2 := mul_le_mul_of_nonneg_right hL_le hlog2_pos.le
    have hlog_ratio : Real.log (Real.log (z : ℝ) / Real.log (2 : ℝ)) ≤ (i : ℝ) := by
      calc Real.log (Real.log (z : ℝ) / Real.log (2 : ℝ))
          ≤ Real.log ((2 : ℝ) ^ i) := Real.log_le_log (div_pos hlogz_pos hlog2_pos) hratio
        _ = (i : ℝ) * Real.log 2 := Real.log_pow 2 i
        _ ≤ (i : ℝ) := by nlinarith
    have herr : 2 * CM / Real.log (2 : ℝ) ≤ 4 * CM := by
      rw [div_le_iff₀ hlog2_pos]; have := CM_pos; nlinarith [half_le_log_two]
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast2] at hbase
    linarith

/-- Product bound for every divisor set `D` retained in Brun's combinatorial sieve. -/
private lemma brun_prod_le {z b K : ℕ} (hz : 16 ≤ z)
    (D : Finset ℕ) (hD_sub : D ⊆ (range (z + 1)).filter Nat.Prime)
    (hD_brun :
      let L := Nat.log 2 z + 1
      let r := Nat.log 2 L + 1
      let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
      ∀ i ∈ Icc 1 r, (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i)) :
    ∏ p ∈ D, p ≤ z ^ (4 * b + 8 * K) := by
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ → Finset ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hcut_anti : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0; dsimp only [cut]; rw [if_pos rfl]; split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]; rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have hcut_r : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have hcut_le_pow : ∀ i : ℕ, cut i ≤ 2 ^ (L / 2 ^ i) := by
    intro i; dsimp [cut]; split_ifs with h0
    · subst h0; rw [pow_zero, Nat.div_one]
      exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z)
    · exact min_le_right _ _
  have hP_disj : (Icc 1 r : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := hcut_anti (by omega); omega
    · have : cut (i - 1) ≤ cut j := hcut_anti (by omega); omega
  have hP_union : ∀ k ≤ r, (Icc 1 k).biUnion P = (Ioc (cut k) z).filter Nat.Prime := by
    intro k hk
    induction k with
    | zero => simp [cut]
    | succ m hm =>
      rw [icc_succ_eq_insert (by omega : 1 ≤ m + 1), Finset.biUnion_insert, hm (by omega)]
      ext p
      simp only [P, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := hcut_anti (Nat.le_succ m)
      have hm2 : cut m ≤ z := hcut_anti (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hD_part : D = (Icc 1 r).biUnion (fun i => D ∩ P i) := by
    have hfull : (range (z + 1)).filter Nat.Prime = (Icc 1 r).biUnion P := by
      rw [hP_union r le_rfl, hcut_r]
      ext p; simp only [mem_filter, mem_range, mem_Ioc]
      constructor
      · rintro ⟨hpz, hpp⟩; exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
      · rintro ⟨⟨_, hpz⟩, hpp⟩; exact ⟨by omega, hpp⟩
    rw [← Finset.inter_biUnion, ← hfull, Finset.inter_eq_left.mpr hD_sub]
  have hDP_disj : (Icc 1 r : Set ℕ).PairwiseDisjoint (fun i => D ∩ P i) := by
    intro i hi j hj hij
    rw [Function.onFun]
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hP_disj hi hj hij)
  have hprod_bound : ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := by
    conv_lhs => rw [hD_part]
    rw [Finset.prod_biUnion hDP_disj, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i _ => ?_
    calc ∏ p ∈ D ∩ P i, p ≤ ∏ _p ∈ D ∩ P i, 2 ^ (L / 2 ^ (i - 1)) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hp_le : p ≤ cut (i - 1) := (mem_Ioc.mp (mem_filter.mp (mem_inter.mp hp).2).1).2
          exact hp_le.trans (hcut_le_pow (i - 1))
      _ = (2 ^ (L / 2 ^ (i - 1))) ^ (D ∩ P i).card := Finset.prod_const _
      _ = 2 ^ ((D ∩ P i).card * (L / 2 ^ (i - 1))) := by rw [← pow_mul, Nat.mul_comm]
  let N : ℕ → ℝ := fun k => ((D ∩ (Ioc (cut k) z).filter Nat.Prime).card : ℝ)
  have hN0 : N 0 = 0 := by simp [N, cut]
  have hN_step : ∀ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) = N i - N (i - 1) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have hdisj_i : Disjoint (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) (D ∩ P i) := by
      rw [← hP_union (i - 1) (by omega), Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_inter.mp hp1).2
      have h2 := (mem_inter.mp hp2).2
      rw [mem_biUnion] at h1
      obtain ⟨j, hj, hpj⟩ := h1
      have hj' := mem_Icc.mp hj
      exact Finset.disjoint_left.mp
        (hP_disj (mem_coe.mpr (mem_Icc.mpr ⟨hj'.1, by omega⟩)) (mem_coe.mpr hi) (by omega)) hpj h2
    have hunion_i : D ∩ (Ioc (cut i) z).filter Nat.Prime =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) ∪ (D ∩ P i) := by
      rw [← hP_union i hi'.2, ← hP_union (i - 1) (by omega)]
      have hIcc : Icc 1 i = insert i (Icc 1 (i - 1)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.biUnion_insert, Finset.inter_union_distrib_left, Finset.union_comm]
    have hcard_add : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime).card + (D ∩ P i).card := by
      rw [hunion_i, Finset.card_union_of_disjoint hdisj_i]
    have hcard_r : N i = N (i - 1) + ((D ∩ P i).card : ℝ) := by
      dsimp [N]; exact_mod_cast hcard_add
    linarith
  have hN_le : ∀ i ∈ Icc 1 r, N i ≤ (2 * b + 2 * K * i : ℝ) := by
    intro i hi
    have hle_r : N i ≤ ((2 * (b + K * i) : ℕ) : ℝ) := by dsimp [N]; exact_mod_cast hD_brun i hi
    push_cast at hle_r; linarith
  have hexp_real : ((∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) : ℕ) : ℝ) ≤
      ((2 * b + 4 * K) * L : ℝ) := by
    push_cast
    have h1 : ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤
        ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hN_step i hi]
      have hnn : 0 ≤ N i - N (i - 1) := by rw [← hN_step i hi]; exact Nat.cast_nonneg _
      have hdiv : ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ (i - 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self L (2 ^ (i - 1))
      exact mul_le_mul_of_nonneg_left hdiv hnn
    have hsbp : ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
        (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) := by
      have htele : ∀ n : ℕ, 1 ≤ n →
          ∑ i ∈ Icc 1 n, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
          (L : ℝ) * (N n / (2 : ℝ) ^ (n - 1) + ∑ i ∈ Icc 1 (n - 1), N i / (2 : ℝ) ^ i) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp [hN0]; ring
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
          rw [show m + 1 - 1 = m by omega]
          have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
            ext i; simp only [mem_Icc, mem_insert]; omega
          have hnotmem : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnotmem]
          have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hm]
          rw [hpow]
          have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
          field_simp; ring
      exact htele r hr_ge1
    have h2 : N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
        (2 * b + 4 * K : ℝ) := by
      have hterm1 : N r / (2 : ℝ) ^ (r - 1) ≤ (2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1) :=
        div_le_div_of_nonneg_right (hN_le r (mem_Icc.mpr ⟨hr_ge1, le_rfl⟩)) (by positivity)
      have hterm2 : ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
          ∑ i ∈ Icc 1 (r - 1), (2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := mem_Icc.mp hi
        exact div_le_div_of_nonneg_right (hN_le i (mem_Icc.mpr ⟨hi'.1, by omega⟩)) (by positivity)
      have hident := brun_dyadic_weight_bound b K r hr_ge1
      have hKnn : (0 : ℝ) ≤ (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by positivity
      linarith
    calc ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ)
        ≤ (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) :=
          h1.trans_eq hsbp
      _ ≤ (L : ℝ) * (2 * b + 4 * K : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
      _ = ((2 * b + 4 * K) * L : ℝ) := by ring
  have hexp_nat : ∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) ≤ (2 * b + 4 * K) * L := by
    exact_mod_cast hexp_real
  have h2L_le : 2 ^ L ≤ z ^ 2 := by
    have h1 : 2 ^ (Nat.log 2 z) ≤ z := Nat.pow_log_le_self 2 (by omega)
    dsimp [L]; rw [pow_succ, sq]; nlinarith
  calc ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := hprod_bound
    _ ≤ 2 ^ ((2 * b + 4 * K) * L) := Nat.pow_le_pow_right (by norm_num) hexp_nat
    _ = (2 ^ L) ^ (2 * b + 4 * K) := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (z ^ 2) ^ (2 * b + 4 * K) := Nat.pow_le_pow_left h2L_le _
    _ = z ^ (4 * b + 8 * K) := by rw [← pow_mul]; congr 1; ring

/-- Explicit parameters for the unified exponential Brun sieve. -/
noncomputable def kBrun0 : ℕ := ⌈2 + Real.exp 1⌉₊
noncomputable def kBrun : ℕ := kBrun0 + 1
noncomputable def aBrun : ℝ := (kBrun0 : ℝ) * (4 * CM + 1)
noncomputable def sBrun : ℕ := 16 * kBrun + 12
noncomputable def cBrun : ℝ := Real.exp (aBrun + 4 * (kBrun : ℝ) + 3) + 1

lemma cBrun_pos : 0 < cBrun := by
  unfold cBrun; positivity

lemma sBrun_ge_twelve : 12 ≤ sBrun := by
  unfold sBrun; omega

/-- Sieved count in `[1, y]` avoiding `a p (mod p)` for all primes `p ≤ z`. -/
def sievedCount (y z : ℕ) (a : ℕ → ℕ) : ℕ :=
  ((Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])).card

/-- Euler product up to `z`. -/
noncomputable def Vprod (z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)

set_option maxHeartbeats 800000 in
/-- Unified one-sided exponential Brun bound (`upper = true` gives upper bound, `upper = false`
gives lower bound). -/
private lemma brun_sieve_one_sided (upper : Bool) {z y : ℕ} {s : ℝ}
    (hz16 : 16 ≤ z) (hs : (sBrun : ℝ) ≤ s) (hzy : (z : ℝ) ^ s ≤ (y : ℝ)) (a : ℕ → ℕ) :
    let sgn : ℝ := if upper then 1 else -1
    sgn * ((sievedCount y z a : ℝ) - (y : ℝ) * Vprod z) ≤
      cBrun * Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
  intro sgn
  have hK0 : 2 + Real.exp 1 ≤ (kBrun0 : ℝ) := Nat.le_ceil _
  let K := kBrun
  let A := aBrun
  let sNat := ⌊s⌋₊
  have hsNat_ge : sBrun ≤ sNat := Nat.le_floor hs
  have hsNat_le_s : (sNat : ℝ) ≤ s := Nat.floor_le (by have := sBrun_ge_twelve; linarith [show (12 : ℝ) ≤ (sBrun : ℝ) by exact_mod_cast this])
  have hs_lt_succ : s < (sNat : ℝ) + 1 := Nat.lt_floor_add_one s
  let b : ℕ := (sNat - 16 * K - 4) / 8
  have hb1 : 1 ≤ b := by
    dsimp [b, K]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mpr (by unfold sBrun at hsNat_ge; omega)
  have hs_lo : 8 * b + 16 * K + 4 ≤ sNat := by
    have hmul : b * 8 ≤ sNat - 16 * K - 4 := Nat.div_mul_le_self (sNat - 16 * K - 4) 8
    unfold sBrun at hsNat_ge; dsimp [K] at *; omega
  have hs_hi : sNat ≤ 8 * b + 16 * K + 11 := by
    have hdm : b * 8 + (sNat - 16 * K - 4) % 8 = sNat - 16 * K - 4 := by
      dsimp [b]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ 8
    have hlt : (sNat - 16 * K - 4) % 8 < 8 := Nat.mod_lt _ (by norm_num)
    unfold sBrun at hsNat_ge; dsimp [K] at *; omega
  let P_all := (range (z + 1)).filter Nat.Prime
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ → Finset ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  let Q : ℕ → Finset ℕ := fun i => (Ioc (cut i) z).filter Nat.Prime
  let bf : ℕ → ℕ := fun i => b + K * i
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hcut_anti : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0; dsimp only [cut]; rw [if_pos rfl]; split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]; rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have hcut_r : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have hP_disj : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j) := by
    intro i j _ _ hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := hcut_anti (by omega); omega
    · have : cut (i - 1) ≤ cut j := hcut_anti (by omega); omega
  have hQ_eq : ∀ k ≤ r, (Icc 1 k).biUnion P = Q k := by
    intro k hk
    induction k with
    | zero => simp [Q, cut]
    | succ m hm =>
      rw [icc_succ_eq_insert (by omega : 1 ≤ m + 1), Finset.biUnion_insert, hm (by omega)]
      ext p
      simp only [P, Q, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := hcut_anti (Nat.le_succ m)
      have hm2 : cut m ≤ z := hcut_anti (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hP_all_eq : P_all = (Icc 1 r).biUnion P := by
    rw [hQ_eq r le_rfl]
    dsimp [P_all, Q]; rw [hcut_r]
    ext p; simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨hpz, hpp⟩; exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
    · rintro ⟨⟨_, hpz⟩, hpp⟩; exact ⟨by omega, hpp⟩
  let D_brun := P_all.powerset.filter (brunPred upper Q bf r)
  -- Step 1: Pointwise Brun bound summed over `m ∈ Icc 1 y`.
  have hstep1 :
      sgn * (sievedCount y z a : ℝ) ≤
      sgn * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) := by
    let B : ℕ → Finset ℕ := fun m => P_all.filter (fun p => m ≡ a p [MOD p])
    have hsurv : (sievedCount y z a : ℝ) = ∑ m ∈ Icc 1 y, (if B m = ∅ then (1 : ℝ) else 0) := by
      unfold sievedCount
      rw [Finset.sum_boole]
      congr 2; ext m
      simp only [B, P_all, mem_filter, Finset.eq_empty_iff_forall_notMem, mem_range]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h p ⟨⟨hpz, hpp⟩, hmod⟩; exact h p (by omega) hpp hmod
      · intro h p hpz hpp hmod; exact h p ⟨⟨by omega, hpp⟩, hmod⟩
    have hswap :
        ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) =
        ∑ m ∈ Icc 1 y, ∑ D ∈ D_brun,
          if ∀ p ∈ D, m ≡ a p [MOD p] then (-1 : ℝ) ^ D.card else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    rw [hsurv, hswap, ← sub_nonneg, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_nonneg fun m _ => ?_
    have hBm_sub : B m ⊆ (Icc 1 r).biUnion P := by rw [← hP_all_eq]; exact Finset.filter_subset _ _
    have hfilt_eq : D_brun.filter (fun D => ∀ p ∈ D, m ≡ a p [MOD p]) =
        (B m).powerset.filter (brunPred upper (fun k => (Icc 1 k).biUnion P) bf r) := by
      ext D
      simp only [D_brun, B, brunPred, mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hDP, hDb⟩, hDm⟩
        refine ⟨fun p hp => mem_filter.mpr ⟨hDP hp, hDm p hp⟩, fun i hi => ?_⟩
        rw [hQ_eq i (mem_Icc.mp hi).2]; exact hDb i hi
      · rintro ⟨hDB, hDb⟩
        refine ⟨⟨fun p hp => (mem_filter.mp (hDB hp)).1, fun i hi => ?_⟩,
          fun p hp => (mem_filter.mp (hDB hp)).2⟩
        rw [← hQ_eq i (mem_Icc.mp hi).2]; exact hDb i hi
    rw [← Finset.sum_filter, hfilt_eq]
    exact brun_pointwise upper P bf (by dsimp [bf]; omega)
      (fun i _ => by dsimp [bf]; rw [Nat.mul_succ]; omega) hP_disj r (B m) hBm_sub
  -- Step 2: CRT approximation for every retained divisor `D ∈ D_brun`.
  have hstep2 :
      sgn * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) ≤
      sgn * ((y : ℝ) * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) +
        (D_brun.card : ℝ) := by
    have hdiff :
        |∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
            (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))| ≤ (D_brun.card : ℝ) := by
      calc |∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
              ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
                (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))|
          ≤ ∑ D ∈ D_brun, |(-1 : ℝ) ^ D.card *
              ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
                (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _D ∈ D_brun, (1 : ℝ) := by
            refine Finset.sum_le_sum fun D hD => ?_
            have hDp : ∀ p ∈ D, p.Prime := fun p hp =>
              (mem_filter.mp (mem_powerset.mp (mem_filter.mp hD).1 hp)).2
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact crt_count_sub_div_le_one hDp a y
        _ = (D_brun.card : ℝ) := by simp
    have hrew : ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
            (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹)) =
        (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ)) -
        (y : ℝ) * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew] at hdiff
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases upper <;> norm_num
    have hmul_abs : |sgn * ((∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ)) -
        (y : ℝ) * ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹))| ≤ (D_brun.card : ℝ) := by
      rw [abs_mul, hsgn_abs, one_mul]; exact hdiff
    have hmul := (abs_le.mp hmul_abs).2
    linarith
  -- Step 3: Bound the truncation tail `|Vprod z - ∑_{D ∈ D_brun} (-1)^|D| w(D)|`.
  have hVz_pos : 0 < Vprod z := eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2
  have htrunc :
      |Vprod z - ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
        Real.exp (A - 2 * (b : ℝ)) * Vprod z := by
    have hsub_D : D_brun ⊆ P_all.powerset := Finset.filter_subset _ _
    let Bad : ℕ → Finset (Finset ℕ) := fun i =>
      P_all.powerset.filter fun D =>
        brunPredIco upper Q bf i D ∧ brunCap upper bf i + 1 ≤ (D ∩ Q i).card
    have hBad_pw : (Icc 1 r : Set ℕ).PairwiseDisjoint Bad := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      have h1 := (mem_filter.mp hDi).2
      have h2 := (mem_filter.mp hDj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := h2.1 i (mem_Ico.mpr ⟨(mem_Icc.mp hi).1, hlt⟩); omega
      · have := h1.1 j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, hgt⟩); omega
    have hBad_eq : P_all.powerset \ D_brun = (Icc 1 r).biUnion Bad := by
      ext D
      simp only [Finset.mem_sdiff, mem_biUnion, D_brun, Bad, mem_filter]
      simp only [brunPred, brunPredIco]
      constructor
      · rintro ⟨hDP, hnot⟩
        let S := (Icc 1 r).filter fun i => brunCap upper bf i + 1 ≤ (D ∩ Q i).card
        have hS_ne : S.Nonempty := by
          by_contra hnone
          rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hnone
          refine hnot ⟨hDP, fun i hi => ?_⟩
          have hni := hnone i
          simp only [S, mem_filter, hi, true_and, not_le] at hni; omega
        let i := S.min' hS_ne
        have hi_p := mem_filter.mp (Finset.min'_mem S hS_ne)
        refine ⟨i, hi_p.1, hDP, fun j hj => ?_, hi_p.2⟩
        have hj' := mem_Ico.mp hj
        have hj_not : j ∉ S := fun hjS => (not_le_of_gt hj'.2) (Finset.min'_le S j hjS)
        have hj_icc : j ∈ Icc 1 r := mem_Icc.mpr ⟨hj'.1, hj'.2.le.trans (mem_Icc.mp hi_p.1).2⟩
        simp only [S, mem_filter, hj_icc, true_and, not_le] at hj_not; omega
      · rintro ⟨i, hi, hDP, _, hviol⟩
        refine ⟨hDP, fun h => ?_⟩
        have hle := h.2 i hi; omega
    have hdiff_eq : Vprod z - ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
        ∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
      rw [show Vprod z = ∑ D ∈ P_all.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) from
        eulerProd_eq_powerset_sum P_all, ← Finset.sum_sdiff hsub_D, add_sub_cancel_right,
        hBad_eq, Finset.sum_biUnion hBad_pw]
    rw [hdiff_eq]
    have hterm_i : ∀ i ∈ Icc 1 r,
        |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
          Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z := by
      intro i hi
      have hi' := mem_Icc.mp hi
      let P_lo := (range (cut i + 1)).filter Nat.Prime
      have hQP_disj : Disjoint (Q i) P_lo := by
        rw [Finset.disjoint_left]
        intro p hpQ hpL
        have h1 := (mem_Ioc.mp (mem_filter.mp hpQ).1).1
        have h2 := mem_range.mp (mem_filter.mp hpL).1
        omega
      have hQP_union : Q i ∪ P_lo = P_all := by
        ext p
        simp only [Q, P_lo, P_all, mem_union, mem_filter, mem_Ioc, mem_range]
        have hcz : cut i ≤ z := hcut_anti (Nat.zero_le i)
        constructor
        · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨h1, hp⟩) <;> exact ⟨by omega, hp⟩
        · rintro ⟨h1, hp⟩
          by_cases hpc : p ≤ cut i
          · exact Or.inr ⟨by omega, hp⟩
          · exact Or.inl ⟨⟨by omega, by omega⟩, hp⟩
      let A_i := (Q i).powerset.filter fun D₁ =>
        brunPredIco upper Q bf i D₁ ∧ brunCap upper bf i + 1 ≤ D₁.card
      have hfac : ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
          (∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)) * Vprod (cut i) := by
        rw [show Vprod (cut i) = ∑ D₂ ∈ P_lo.powerset, (-1 : ℝ) ^ D₂.card * (∏ p ∈ D₂, (p : ℝ)⁻¹) from
          eulerProd_eq_powerset_sum P_lo, Finset.sum_mul_sum, ← Finset.sum_product']
        refine (Finset.sum_nbij (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_product] at hx
          obtain ⟨hD₁, hD₂⟩ := hx
          have hD₁p := mem_filter.mp hD₁
          have hD₁Q : x.1 ⊆ Q i := mem_powerset.mp hD₁p.1
          have hD₂L : x.2 ⊆ P_lo := mem_powerset.mp hD₂
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun j hj => ?_, ?_⟩
          · rw [← hQP_union]; exact Finset.union_subset_union hD₁Q hD₂L
          · have hj' := mem_Ico.mp hj
            have hQj_sub : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := hcut_anti hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            have hdisj2 : Disjoint x.2 (Q j) := Disjoint.mono hD₂L hQj_sub hQP_disj.symm
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
            exact hD₁p.2.1 j hj
          · have hdisj2 : Disjoint x.2 (Q i) := Disjoint.mono_left hD₂L hQP_disj.symm
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hD₁Q,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
            exact hD₁p.2.2
        · intro x hx y hy hxy
          rw [mem_coe, mem_product] at hx hy
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ P_lo := mem_powerset.mp hx.2
          have hy1 : y.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hy.1).1
          have hy2 : y.2 ⊆ P_lo := mem_powerset.mp hy.2
          have heq1 : x.1 = y.1 := by
            have := congrArg (· ∩ Q i) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 hQP_disj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 hQP_disj.symm),
              Finset.union_empty] using this
          have heq2 : x.2 = y.2 := by
            have := congrArg (· ∩ P_lo) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 hQP_disj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 hQP_disj),
              Finset.empty_union] using this
          exact Prod.ext heq1 heq2
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDP : D ⊆ P_all := mem_powerset.mp hDp.1
          let D₁ := D ∩ Q i
          let D₂ := D ∩ P_lo
          have hDeq : D₁ ∪ D₂ = D := by
            rw [← Finset.inter_union_distrib_left, hQP_union, Finset.inter_eq_left.mpr hDP]
          have hD₁mem : D₁ ∈ A_i := by
            refine mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right, fun j hj => ?_, hDp.2.2⟩
            have hj' := mem_Ico.mp hj
            have hQj_sub : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := hcut_anti hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            dsimp [D₁]; rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQj_sub]
            exact hDp.2.1 j hj
          exact ⟨(D₁, D₂), mem_coe.mpr (mem_product.mpr ⟨hD₁mem, mem_powerset.mpr Finset.inter_subset_right⟩), hDeq⟩
        · intro x hx
          rw [mem_product] at hx
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ P_lo := mem_powerset.mp hx.2
          have hdisj : Disjoint x.1 x.2 := Disjoint.mono hx1 hx2 hQP_disj
          rw [Finset.card_union_of_disjoint hdisj, pow_add, Finset.prod_union hdisj]; ring
      have hVcut_pos : 0 < Vprod (cut i) := eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2
      rw [hfac, abs_mul, abs_of_pos hVcut_pos]
      have hAi_le : |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| ≤
          ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
            (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
        calc |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)|
            ≤ ∑ D₁ ∈ A_i, |(-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ D₁ ∈ A_i, (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
              refine Finset.sum_congr rfl fun D₁ _ => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          _ ≤ ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
                (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
                Finset.prod_nonneg fun _ _ => by positivity)
              intro D₁ hD₁
              have h := mem_filter.mp hD₁
              have hbf1 : 1 ≤ bf i := by dsimp [bf]; omega
              have hge : 2 * bf i ≤ brunCap upper bf i + 1 := by
                cases upper <;> dsimp [brunCap] <;> omega
              exact mem_filter.mpr ⟨h.1, hge.trans h.2.2⟩
      let S_i := ∑ q ∈ Q i, (q : ℝ)⁻¹
      have hV_ratio : Vprod (cut i) ≤ Real.exp (2 * S_i) * Vprod z := by
        have hVsplit : Vprod z = Vprod (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) := by
          dsimp [Vprod]
          rw [show (range (z + 1)).filter Nat.Prime = Q i ∪ P_lo from hQP_union.symm,
            Finset.prod_union hQP_disj, mul_comm]
        have hQprod_pos : 0 < ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) :=
          eulerProd_pos _ fun _ hq => (mem_filter.mp hq).2
        have hQinv : (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ ≤ Real.exp (2 * S_i) := by
          rw [← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
          apply Finset.prod_le_prod
          · intro q hq
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.two_le
            have hinv : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
            exact inv_nonneg.mpr (by linarith)
          · intro q hq; exact one_sub_inv_inv_le_exp_two (mem_filter.mp hq).2.two_le
        rw [hVsplit]
        calc Vprod (cut i) = Vprod (cut i) * ((∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ *
              (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by rw [inv_mul_cancel₀ hQprod_pos.ne', mul_one]
          _ ≤ Vprod (cut i) * (Real.exp (2 * S_i) * (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by
              gcongr
          _ = Real.exp (2 * S_i) * (Vprod (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹)) := by ring
      have hS_i : S_i ≤ (4 * CM + 1) + 2 * (i : ℝ) := by
        have hcut_eq : cut i = min z (2 ^ (L / 2 ^ i)) := if_neg (by omega)
        dsimp [S_i, Q]; rw [hcut_eq]; exact brun_block_recip_sum_le hz16 hi'.1
      have htail := brun_tail_bound (Q i) (2 * bf i)
      have hcomb_exp : -(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i ≤
          A - 2 * (b : ℝ) - 2 * (i : ℝ) := by
        have hS_nn : 0 ≤ S_i := Finset.sum_nonneg fun _ _ => by positivity
        have h1 : (2 + Real.exp 1) * S_i ≤ (kBrun0 : ℝ) * ((4 * CM + 1) + 2 * (i : ℝ)) :=
          mul_le_mul hK0 hS_i hS_nn (by positivity)
        have hbf_cast : ((2 * bf i : ℕ) : ℝ) = 2 * (b : ℝ) + 2 * ((kBrun0 : ℝ) + 1) * (i : ℝ) := by
          dsimp [bf, K, kBrun]; push_cast; ring
        rw [hbf_cast]
        dsimp [A, aBrun]; linarith
      have hexp_half : Real.exp (-2 * (i : ℝ)) ≤ (1 / 2 : ℝ) ^ i := by
        have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have he_le : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2e
        have hpow : Real.exp (-2 * (i : ℝ)) = (Real.exp (-2 : ℝ)) ^ i := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow]; exact pow_le_pow_left₀ (by positivity) he_le i
      calc |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| * Vprod (cut i)
          ≤ Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i) * (Real.exp (2 * S_i) * Vprod z) :=
            mul_le_mul (hAi_le.trans htail) hV_ratio
              (eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2).le (by positivity)
        _ = Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i) * Vprod z := by
            rw [← mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp (A - 2 * (b : ℝ) - 2 * (i : ℝ)) * Vprod z :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcomb_exp) hVz_pos.le
        _ = Real.exp (A - 2 * (b : ℝ)) * Real.exp (-2 * (i : ℝ)) * Vprod z := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z := by
            have h1 := mul_le_mul_of_nonneg_left hexp_half (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
            exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
    calc |∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)|
        ≤ ∑ i ∈ Icc 1 r, |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Icc 1 r, Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z :=
          Finset.sum_le_sum hterm_i
      _ = Real.exp (A - 2 * (b : ℝ)) * (∑ i ∈ Icc 1 r, (1 / 2 : ℝ) ^ i) * Vprod z := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Real.exp (A - 2 * (b : ℝ)) * 1 * Vprod z := by
          have h1 := mul_le_mul_of_nonneg_left (geom_half_sum_le_one r)
            (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
          exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
      _ = Real.exp (A - 2 * (b : ℝ)) * Vprod z := by rw [mul_one]
  -- Step 4: Bound `D_brun.card ≤ z ^ (4 * b + 8 * K)` using `brun_prod_le`.
  have hD_card : D_brun.card ≤ z ^ (4 * b + 8 * K) := by
    have hsub_D : D_brun ⊆ P_all.powerset := Finset.filter_subset _ _
    have hinj : Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (D_brun : Set (Finset ℕ)) :=
      (prime_finset_prod_injOn P_all fun _ hp => (mem_filter.mp hp).2).mono
        (Finset.coe_subset.mpr hsub_D)
    have hmaps : Set.MapsTo (fun D : Finset ℕ => ∏ p ∈ D, p) (D_brun : Set (Finset ℕ))
        (Icc 1 (z ^ (4 * b + 8 * K)) : Set ℕ) := by
      intro D hD
      rw [mem_coe] at hD ⊢
      have hDp := mem_filter.mp hD
      have hDsub : D ⊆ P_all := mem_powerset.mp hDp.1
      have hpos : 1 ≤ ∏ p ∈ D, p :=
        Finset.prod_pos fun p hp => (mem_filter.mp (hDsub hp)).2.pos
      have hcap_le : ∀ i ∈ Icc 1 r, (D ∩ Q i).card ≤ 2 * (b + K * i) := fun i hi => by
        have h1 := hDp.2 i hi
        cases upper <;> dsimp [brunCap, bf] at h1 ⊢ <;> omega
      exact mem_Icc.mpr ⟨hpos, brun_prod_le hz16 D hDsub hcap_le⟩
    have hle := Finset.card_le_card_of_injOn (fun D : Finset ℕ => ∏ p ∈ D, p) hmaps hinj
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  -- Step 5: Exponential bounds on both errors.
  have herr_trunc : Real.exp (A - 2 * (b : ℝ)) ≤
      Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs_hi_r : (sNat : ℝ) ≤ 8 * (b : ℝ) + 16 * (K : ℝ) + 11 := by exact_mod_cast hs_hi
    linarith
  have herr_crt : (D_brun.card : ℝ) ≤ Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hVz_ge : (z : ℝ)⁻¹ ≤ Vprod z := eulerProd_ge_inv (by omega)
    have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
      have h1 : Real.exp 1 ≤ (z : ℝ) := by
        have : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz16
        linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    have hs_pos : 0 < s := by
      have : (12 : ℝ) ≤ (sBrun : ℝ) := by exact_mod_cast sBrun_ge_twelve
      linarith
    have hexp_le_rpow : Real.exp (s / 4) ≤ (z : ℝ) ^ (s / 4) := by
      rw [Real.rpow_def_of_pos hz_pos]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp_sum : ((4 * b + 8 * K + 1 : ℕ) : ℝ) + s / 4 ≤ s := by
      have hlo_r : (8 * (b : ℝ) + 16 * (K : ℝ) + 4) ≤ (sNat : ℝ) := by exact_mod_cast hs_lo
      push_cast; linarith
    have hD_mul : (D_brun.card : ℝ) * (z : ℝ) * Real.exp (s / 4) ≤ (y : ℝ) := by
      have hcard_r : (D_brun.card : ℝ) ≤ (z : ℝ) ^ (4 * b + 8 * K) := by exact_mod_cast hD_card
      calc (D_brun.card : ℝ) * (z : ℝ) * Real.exp (s / 4)
          ≤ (z : ℝ) ^ (4 * b + 8 * K) * (z : ℝ) * (z : ℝ) ^ (s / 4) := by
            have h1 := mul_le_mul_of_nonneg_right hcard_r hz_pos.le
            exact mul_le_mul h1 hexp_le_rpow (Real.exp_pos _).le (by positivity)
        _ = (z : ℝ) ^ ((4 * b + 8 * K + 1 : ℕ) : ℝ) * (z : ℝ) ^ (s / 4) := by
            rw [Real.rpow_natCast, pow_succ]
        _ = (z : ℝ) ^ (((4 * b + 8 * K + 1 : ℕ) : ℝ) + s / 4) := (Real.rpow_add hz_pos _ _).symm
        _ ≤ (z : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ z by omega)) hexp_sum
        _ ≤ (y : ℝ) := hzy
    have hmul_inv := mul_le_mul_of_nonneg_right hD_mul (mul_nonneg (inv_nonneg.mpr hz_pos.le) (Real.exp_pos (-s / 4)).le)
    have hlhs : (D_brun.card : ℝ) * (z : ℝ) * Real.exp (s / 4) * ((z : ℝ)⁻¹ * Real.exp (-s / 4)) =
        (D_brun.card : ℝ) := by
      have h1 : Real.exp (s / 4) * Real.exp (-s / 4) = 1 := by
        rw [← Real.exp_add, show s / 4 + -s / 4 = 0 by ring, Real.exp_zero]
      have hz_ne : (z : ℝ) ≠ 0 := hz_pos.ne'
      calc (D_brun.card : ℝ) * (z : ℝ) * Real.exp (s / 4) * ((z : ℝ)⁻¹ * Real.exp (-s / 4))
          = (D_brun.card : ℝ) * ((z : ℝ) * (z : ℝ)⁻¹) * (Real.exp (s / 4) * Real.exp (-s / 4)) := by ring
        _ = (D_brun.card : ℝ) := by rw [mul_inv_cancel₀ hz_ne, h1, mul_one, mul_one]
    rw [hlhs] at hmul_inv
    calc (D_brun.card : ℝ) ≤ (y : ℝ) * ((z : ℝ)⁻¹ * Real.exp (-s / 4)) := hmul_inv
      _ = Real.exp (-s / 4) * ((y : ℝ) * (z : ℝ)⁻¹) := by ring
      _ ≤ Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by gcongr
  -- Step 6: Combine Steps 1-5.
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases upper <;> norm_num
  have hmain : sgn * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) - Vprod z) ≤
      Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z := by
    have h1 : |sgn * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) - Vprod z)| ≤
        Real.exp (A - 2 * (b : ℝ)) * Vprod z := by
      rw [abs_mul, hsgn_abs, one_mul, abs_sub_comm]; exact htrunc
    exact (abs_le.mp h1).2.trans (mul_le_mul_of_nonneg_right herr_trunc hVz_pos.le)
  have hmain_y := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg y)
  have hcomb : sgn * ((sievedCount y z a : ℝ) - (y : ℝ) * Vprod z) ≤
      (y : ℝ) * (Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z) +
        (D_brun.card : ℝ) := by
    have h12 := hstep1.trans hstep2
    linarith
  have hcb_eq : cBrun * Real.exp (-s / 4) * ((y : ℝ) * Vprod z) =
      (y : ℝ) * (Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z) +
        Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
    dsimp [cBrun, A, K]; ring
  linarith

/-- Uniform two-sided exponential Brun Fundamental Lemma for all `z ≥ 16`, `s ≥ sBrun`, `y ≥ z ^ s`. -/
lemma brun_sieve_two_sided {z y : ℕ} {s : ℝ} (hz : 16 ≤ z) (hs : (sBrun : ℝ) ≤ s)
    (hzy : (z : ℝ) ^ s ≤ (y : ℝ)) (a : ℕ → ℕ) :
    |(sievedCount y z a : ℝ) - (y : ℝ) * Vprod z| ≤
      cBrun * Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
  rw [abs_le]
  have hup := brun_sieve_one_sided true hz hs hzy a
  have hlo := brun_sieve_one_sided false hz hs hzy a
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hup hlo
  constructor <;> linarith

end Erdos687H3P1.BrunSieve

-- The prime number theorem and prime bin lemmas are from Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.
section kitPNT

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring


end pnt
end OMAPNT
end kitPNT

namespace SearchCollision
open Filter Finset Real Topology
open scoped Classical

noncomputable def primeBin (R xi : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊

theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,hprime⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨hprime,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! hlow
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr hlow,hprime⟩)
  · rintro ⟨hprime,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,hprime⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)

theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),hprime⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) hsub)
end SearchCollision

namespace Erdos687H4
open Filter Finset Real Topology Asymptotics
open scoped Classical

private def modulus (F : Finset ℕ) : ℕ := ∏ p ∈ F, p

private noncomputable def density (F : Finset ℕ) : ℝ :=
  ∏ p ∈ F, (1 - (p : ℝ)⁻¹)

private def sift (A F : Finset ℕ) (r : ℕ) : Finset ℕ :=
  A.filter fun j => ∀ p ∈ F, ¬ j ≡ r [MOD p]

private lemma density_pos {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    0 < density F := Erdos687H3P1.Mertens.eulerProd_pos F hF

private lemma density_le_one {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    density F ≤ 1 := by
  unfold density
  apply Finset.prod_le_one
  · intro p hp
    have h := density_pos (F := {p}) (by simpa using hF p hp)
    simpa [density] using h.le
  · intro p hp
    simp

private lemma modulus_pos {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    0 < modulus F := Finset.prod_pos fun p hp => (hF p hp).pos

private lemma sift_mod {A F : Finset ℕ} {r b : ℕ}
    (h : r ≡ b [MOD modulus F]) : sift A F r = sift A F b := by
  ext j
  simp only [sift, mem_filter]
  refine and_congr_right (fun _ => ?_)
  apply forall₂_congr
  intro p hp
  have hp' := h.of_dvd (Finset.dvd_prod_of_mem id hp)
  exact not_congr ⟨fun hj => hj.trans hp', fun hj => hj.trans hp'.symm⟩

private lemma sift_split (A : Finset ℕ) {F G : Finset ℕ} {r b c : ℕ}
    (hb : r ≡ b [MOD modulus F]) (hc : r ≡ c [MOD modulus G]) :
    sift A (F ∪ G) r = sift (sift A F b) G c := by
  rw [← sift_mod hb, ← sift_mod hc]
  ext j
  simp only [sift, mem_filter, mem_union, or_imp, forall_and, and_assoc]

private lemma sum_crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ r < m * n, f r = g (r % m) (r % n)) :
    ∑ r ∈ range (m * n), f r = ∑ a ∈ range m, ∑ b ∈ range n, g a b := by
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun r _ => (r % m, r % n))
  · intro r hr
    simp [Nat.mod_lt _ hm, Nat.mod_lt _ hn]
  · intro r hr s hs heq
    have hmod : r ≡ s [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr),
      Nat.mod_eq_of_lt (mem_range.mp hs)] using hmod
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    let r := (Nat.chineseRemainder hcop a b : ℕ) % (m * n)
    have h := (Nat.chineseRemainder hcop a b).property
    refine ⟨r, mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn)), Prod.ext ?_ ?_⟩
    · change r % m = a
      rw [show r % m = (Nat.chineseRemainder hcop a b : ℕ) % m from
        Nat.mod_mod_of_dvd _ (dvd_mul_right m n)]
      exact Eq.trans h.1 (Nat.mod_eq_of_lt (mem_range.mp ha))
    · change r % n = b
      rw [show r % n = (Nat.chineseRemainder hcop a b : ℕ) % n from
        Nat.mod_mod_of_dvd _ (dvd_mul_left n m)]
      exact Eq.trans h.2 (Nat.mod_eq_of_lt (mem_range.mp hb))
  · intro r hr
    exact hf r (mem_range.mp hr)

private lemma mod_fiber_le {A : Finset ℕ} {N p r : ℕ} (hA : A ⊆ range N) (hp : 0 < p) :
    (((A.filter fun j => j ≡ r [MOD p]).card : ℕ) : ℝ) ≤ (N : ℝ) / p + 1 := by
  have hc : (A.filter fun j => j ≡ r [MOD p]).card ≤ N / p + 1 := by
    refine (Finset.card_le_card_of_injOn (fun j => j / p) ?_ ?_).trans_eq (card_range _)
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (hA (mem_filter.mp hj).1)).le))
    · intro i hi j hj hij
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      have heq : i % p = j % p := hi'.trans hj'.symm
      have h₁ := Nat.mod_add_div i p
      have h₂ := Nat.mod_add_div j p
      change i / p = j / p at hij
      rw [heq, hij] at h₁
      omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hd : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    rw [le_div_iff₀ hpR, ← Nat.cast_mul]
    exact_mod_cast Nat.div_mul_le_self N p
  exact (by exact_mod_cast hc : ((_ : ℕ) : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1).trans
    (add_le_add_left hd 1)

private lemma removal_mgf {p : ℕ} (hp : 0 < p) (B m t v : ℝ)
    (_hB : 0 ≤ B) (hv : v ∈ Set.Icc (0 : ℝ) 1) (ht : |t| * B ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ r ∈ range p, f r ∈ Set.Icc (0 : ℝ) B)
    (hm : ∑ r ∈ range p, f r = (p : ℝ) * m) :
    ∑ r ∈ range p, exp (t * (v * (m - f r))) ≤ (p : ℝ) * exp (t ^ 2 * B * m) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hm0 : 0 ≤ m := (mul_nonneg_iff_of_pos_left hpR).mp (hm ▸ sum_nonneg fun r hr => (hf r hr).1)
  have hmB : m ≤ B := by
    apply le_of_mul_le_mul_left _ hpR
    calc
      (p : ℝ) * m = ∑ r ∈ range p, f r := hm.symm
      _ ≤ ∑ _r ∈ range p, B := sum_le_sum fun r hr => (hf r hr).2
      _ = (p : ℝ) * B := by simp
  let x := fun r => t * (v * (m - f r))
  have hx r (hr : r ∈ range p) : |x r| ≤ 1 := by
    have hh : |m - f r| ≤ B := abs_le.mpr ⟨by linarith [(hf r hr).2], by linarith [(hf r hr).1]⟩
    dsimp [x]
    rw [abs_mul, abs_mul, abs_of_nonneg hv.1]
    calc
      _ ≤ |t| * (1 * B) := by gcongr; exact hv.2
      _ ≤ 1 := by simpa using ht
  have hsum : ∑ r ∈ range p, x r = 0 := by
    simp [x, ← mul_assoc, ← mul_sum, sum_sub_distrib, hm]
  have hsq : ∑ r ∈ range p, (x r) ^ 2 ≤ (p : ℝ) * (t ^ 2 * B * m) := by
    have hf2 : ∑ r ∈ range p, (f r) ^ 2 ≤ B * (p * m) := by
      rw [← hm, mul_sum]
      exact sum_le_sum fun r hr => by nlinarith [(hf r hr).1, (hf r hr).2]
    have hsub : ∑ r ∈ range p, (m - f r) ^ 2 ≤ B * (p * m) := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
        nsmul_eq_mul, hm]
      nlinarith [mul_nonneg hpR.le (sq_nonneg m)]
    calc
      _ ≤ ∑ r ∈ range p, t ^ 2 * (m - f r) ^ 2 := by
        apply sum_le_sum
        intro r hr
        dsimp [x]
        rw [mul_pow, mul_pow]
        gcongr
        have hsqv : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        simpa using mul_le_mul_of_nonneg_right hsqv (sq_nonneg (m - f r))
      _ = t ^ 2 * ∑ r ∈ range p, (m - f r) ^ 2 := by rw [mul_sum]
      _ ≤ (p : ℝ) * (t ^ 2 * B * m) := by
        have h := mul_le_mul_of_nonneg_left hsub (sq_nonneg t)
        linarith
  calc
    _ ≤ ∑ r ∈ range p, (1 + x r + (x r) ^ 2) := by
      apply sum_le_sum
      intro r hr
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx r hr))).2
      linarith
    _ ≤ (p : ℝ) * (1 + t ^ 2 * B * m) := by
      simp only [sum_add_distrib, hsum, sum_const, card_range, nsmul_eq_mul, mul_one, add_zero]
      linarith [hsq]
    _ ≤ (p : ℝ) * exp (t ^ 2 * B * m) := by gcongr; simpa only [add_comm] using Real.add_one_le_exp (t ^ 2 * B * m)

/-- Exponential moment bound for the centered count after sieving by `F`. -/
private lemma tail_mgf (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {N : ℕ} (t : ℝ) (ht : ∀ p ∈ F, |t| * ((N : ℝ) / p + 1) ≤ 1)
    (A : Finset ℕ) (hA : A ⊆ range N) :
    ∑ r ∈ range (modulus F), exp (t * ((sift A F r).card - (A.card : ℝ) * density F)) ≤
      (modulus F : ℝ) * exp (t ^ 2 * ∑ p ∈ F, ((N : ℝ) / p + 1) * ((N : ℝ) / p)) := by
  induction F using Finset.induction_on generalizing A with
  | empty => simp [modulus, density, sift]
  | @insert p F hpF ih =>
    have hp := hF p (mem_insert_self _ _)
    have hF' : ∀ q ∈ F, q.Prime := fun q hq => hF q (mem_insert_of_mem hq)
    have hcop : p.Coprime (modulus F) := by
      unfold modulus
      rw [Nat.coprime_prod_right_iff]
      exact fun q hq => (Nat.coprime_primes hp (hF' q hq)).mpr (fun he => hpF (he ▸ hq))
    let Ap := fun r => sift A {p} r
    let B : ℝ := (N : ℝ) / p + 1
    let m : ℝ := (A.card : ℝ) / p
    let f : ℕ → ℝ := fun r => (A.filter fun j => j ≡ r [MOD p]).card
    let V := density F
    have hAp r : (Ap r).card = (A.card : ℝ) - f r := by
      dsimp [Ap, sift, f]
      simp only [mem_singleton, forall_eq]
      have h := Finset.card_filter_add_card_filter_not (s := A) (fun j => j ≡ r [MOD p])
      have h' : (((A.filter fun j => j ≡ r [MOD p]).card : ℕ) : ℝ) +
          (((A.filter fun j => ¬ j ≡ r [MOD p]).card : ℕ) : ℝ) = A.card := by exact_mod_cast h
      linarith
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hmf : ∑ r ∈ range p, f r = (p : ℝ) * m := by
      rw [show (p : ℝ) * m = (A.card : ℝ) by dsimp [m]; field_simp]
      have h := (Finset.card_eq_sum_card_fiberwise (s := A) (t := range p)
        (f := fun j => j % p) (fun j _ => mem_range.mpr (Nat.mod_lt j hp.pos))).symm
      rw [← Nat.cast_sum]
      exact_mod_cast (by
        refine (Finset.sum_congr rfl fun r hr => ?_).trans h
        congr 1
        ext j
        simp [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr)] :
          (∑ r ∈ range p, (A.filter fun j => j ≡ r [MOD p]).card) = A.card)
    rw [show modulus (insert p F) = p * modulus F by simp [modulus, hpF]]
    have hden : density (insert p F) = (1 - (p : ℝ)⁻¹) * V := by simp [density, V, hpF]
    rw [sum_crt hp.pos (modulus_pos hF') hcop
      (fun r => exp (t * ((sift A (insert p F) r).card - (A.card : ℝ) * density (insert p F))))
      (fun r s => exp (t * ((sift (Ap r) F s).card - (A.card : ℝ) * density (insert p F)))) ?_]
    swap
    · intro r hr
      have hre : sift A (insert p F) r = sift (Ap (r % p)) F (r % modulus F) := by
        rw [show insert p F = {p} ∪ F by simp]
        exact sift_split A (by simpa [modulus] using (Nat.mod_modEq r p).symm)
          (Nat.mod_modEq r (modulus F)).symm
      rw [hre]
    let E := exp (t ^ 2 * ∑ q ∈ F, ((N : ℝ) / q + 1) * ((N : ℝ) / q))
    have hsum (r : ℕ) :
        ∑ s ∈ range (modulus F),
          exp (t * ((sift (Ap r) F s).card - (A.card : ℝ) * density (insert p F))) ≤
        exp (t * (V * (m - f r))) * ((modulus F : ℝ) * E) := by
      have hfactor (s : ℕ) :
          exp (t * ((sift (Ap r) F s).card - (A.card : ℝ) * density (insert p F))) =
          exp (t * (V * (m - f r))) *
            exp (t * ((sift (Ap r) F s).card - ((Ap r).card : ℝ) * V)) := by
        rw [← exp_add, hden, hAp]
        congr 1
        dsimp [m]; ring
      simp_rw [hfactor, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact ih hF' (fun q hq => ht q (mem_insert_of_mem hq)) (Ap r)
        (fun j hj => hA (mem_filter.mp hj).1)
    calc
      _ ≤ ∑ r ∈ range p, exp (t * (V * (m - f r))) * ((modulus F : ℝ) * E) :=
        sum_le_sum fun r _ => hsum r
      _ ≤ ((p : ℝ) * exp (t ^ 2 * B * m)) * ((modulus F : ℝ) * E) := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by dsimp [E]; positivity)
        apply removal_mgf hp.pos B m t V (by dsimp [B]; positivity)
          ⟨(density_pos hF').le, density_le_one hF'⟩ (ht p (mem_insert_self _ _)) f
          (fun r _ => ⟨Nat.cast_nonneg _, mod_fiber_le hA hp.pos⟩) hmf
      _ ≤ ((p * modulus F : ℕ) : ℝ) *
          exp (t ^ 2 * ∑ q ∈ insert p F, ((N : ℝ) / q + 1) * ((N : ℝ) / q)) := by
        push_cast
        rw [sum_insert hpF, show t ^ 2 * ((((N : ℝ) / p + 1) * ((N : ℝ) / p)) +
            ∑ q ∈ F, ((N : ℝ) / q + 1) * ((N : ℝ) / q)) =
          t ^ 2 * (((N : ℝ) / p + 1) * ((N : ℝ) / p)) +
            t ^ 2 * ∑ q ∈ F, ((N : ℝ) / q + 1) * ((N : ℝ) / q) from mul_add .., exp_add]
        dsimp [E]
        calc
          _ ≤ ((p : ℝ) * exp (t ^ 2 * (B * ((N : ℝ) / p)))) * ((modulus F : ℝ) *
                exp (t ^ 2 * ∑ q ∈ F, ((N : ℝ) / q + 1) * ((N : ℝ) / q))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ hpR.le
              apply exp_le_exp.mpr
              rw [mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
              apply mul_le_mul_of_nonneg_left _ (show 0 ≤ B by dsimp [B]; positivity)
              dsimp [m]
              have hcard : (A.card : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast (card_le_card hA).trans_eq (card_range N)
              exact div_le_div_of_nonneg_right hcard hpR.le
          _ = _ := by dsimp [B]; ring

private lemma eventually_prime_bin (η : ℝ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ θ ≥ η, (SearchCollision.primeBin R θ).Nonempty := by
  have ht := OMAPNT.tendsto_theta_div
  have ht' := ht.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 + η))
  have hd := (ht'.const_mul (1 + η)).sub ht
  have hd' : Tendsto (fun R : ℝ => (1 + η) *
      (Chebyshev.theta ((1 + η) * R) / ((1 + η) * R)) - Chebyshev.theta R / R)
      atTop (𝓝 η) := by simpa [Function.comp_def] using hd
  filter_upwards [hd'.eventually (eventually_gt_nhds hη), eventually_ge_atTop (1 : ℝ)]
    with R hR hR1 θ hθη
  have hRp : 0 < R := by linarith
  have heq : (1 + η) * (Chebyshev.theta ((1 + η) * R) / ((1 + η) * R)) -
      Chebyshev.theta R / R =
      (Chebyshev.theta ((1 + η) * R) - Chebyshev.theta R) / R := by
    field_simp [hRp.ne', (by linarith : (1 + η) ≠ 0)]
  rw [heq, div_pos_iff_of_pos_right hRp, ← SearchCollision.primeBin_log_sum hRp.le hη.le] at hR
  obtain ⟨p, hp⟩ : (SearchCollision.primeBin R η).Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hR
  have hp' := (SearchCollision.mem_primeBin hRp.le hη.le p).mp hp
  exact ⟨p, (SearchCollision.mem_primeBin hRp.le (hη.le.trans hθη) p).mpr
    ⟨hp'.1, hp'.2.1, hp'.2.2.trans (by gcongr)⟩⟩

private noncomputable def exceptional (F : Finset ℕ) (N : ℕ) (e : ℝ) : Finset ℕ :=
  (range (modulus F)).filter fun r =>
    e * ((N : ℝ) * density F) < |((sift (range N) F r).card : ℝ) - (N : ℝ) * density F|

private lemma exceptional_bound {F G : Finset ℕ} (hFG : Disjoint F G)
    (hF : ∀ p ∈ F, p.Prime) (hG : ∀ p ∈ G, p.Prime)
    (N : ℕ) (e t : ℝ) (ht : 0 < t)
    (htG : ∀ p ∈ G, t * ((N : ℝ) / p + 1) ≤ 1)
    (hFmean : ∀ r ∈ range (modulus F),
      |((sift (range N) F r).card : ℝ) - N * density F| ≤ (e / 2) * (N * density F)) :
    ((exceptional (F ∪ G) N e).card : ℝ) ≤
      (modulus (F ∪ G) : ℝ) *
        (2 * exp (t ^ 2 * ∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p) -
          t * ((e / 2) * (N * density (F ∪ G))))) := by
  let V := density (F ∪ G)
  have hV : V = density F * density G := Finset.prod_union hFG
  have hM : modulus (F ∪ G) = modulus F * modulus G := Finset.prod_union hFG
  have hcop : (modulus F).Coprime (modulus G) := by
    unfold modulus
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    exact (Nat.coprime_primes (hF p hp) (hG q hq)).mpr
      (fun he => (Finset.disjoint_left.mp hFG hp) (he ▸ hq))
  let B := t ^ 2 * ∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p)
  let a := (e / 2) * (N * V)
  let A := fun r => sift (range N) F r
  let g : ℕ → ℕ → ℝ := fun r s =>
    if e * (N * V) < |((sift (A r) G s).card : ℝ) - N * V| then 1 else 0
  have hsum (r : ℕ) (hr : r ∈ range (modulus F)) :
      ∑ s ∈ range (modulus G), g r s ≤ (modulus G : ℝ) * (2 * exp (B - t * a)) := by
    let d := fun s => ((sift (A r) G s).card : ℝ) - ((A r).card : ℝ) * density G
    have hmean : |((A r).card : ℝ) * density G - N * V| ≤ a := by
      rw [hV, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (density_pos hG).le]
      have h := mul_le_mul_of_nonneg_right (hFmean r hr) (density_pos hG).le
      simpa only [a, hV, mul_assoc] using h
    have hs (s : ℕ) : g r s * exp (t * a) ≤ exp (t * d s) + exp (-t * d s) := by
      dsimp [g]
      split_ifs with h
      · rw [one_mul]
        have hlarge : a < |d s| := by
          have htri := abs_add_le (d s) (((A r).card : ℝ) * density G - N * V)
          have heq : d s + (((A r).card : ℝ) * density G - N * V) =
              ((sift (A r) G s).card : ℝ) - N * V := by dsimp [d]; ring
          rw [heq] at htri
          linarith [show e * (N * V) = 2 * a by dsimp [a]; ring]
        have hh : exp (t * a) ≤ exp (t * |d s|) := by gcongr
        apply hh.trans
        rcases le_total 0 (d s) with h | h
        · rw [abs_of_nonneg h]
          exact le_add_of_nonneg_right (exp_pos _).le
        · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (exp_pos _).le
      · rw [zero_mul]
        positivity
    have hs' := sum_le_sum (s := range (modulus G)) (fun s _ => hs s)
    rw [← sum_mul, sum_add_distrib] at hs'
    have hAs : A r ⊆ range N := fun j hj => (mem_filter.mp hj).1
    have ht' (p : ℕ) (hp : p ∈ G) : |t| * ((N : ℝ) / p + 1) ≤ 1 := by
      rw [abs_of_pos ht]; exact htG p hp
    have ht'' (p : ℕ) (hp : p ∈ G) : |-t| * ((N : ℝ) / p + 1) ≤ 1 := by
      rw [abs_neg]; exact ht' p hp
    have hp := tail_mgf G hG t ht' (A r) hAs
    have hn := tail_mgf G hG (-t) ht'' (A r) hAs
    rw [neg_sq] at hn
    have hbound : (∑ s ∈ range (modulus G), g r s) * exp (t * a) ≤
        (modulus G : ℝ) * (2 * exp B) := by
      dsimp [d] at hs'
      linarith [show _ ≤ _ * exp B from hp, show _ ≤ _ * exp B from hn]
    apply le_of_mul_le_mul_right _ (exp_pos (t * a))
    rw [exp_sub, mul_assoc (modulus G : ℝ), mul_assoc,
      div_mul_cancel₀ _ (exp_ne_zero _), ← mul_assoc]
    simpa only [a, mul_assoc] using hbound
  unfold exceptional
  rw [card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hM]
  rw [sum_crt (modulus_pos hF) (modulus_pos hG) hcop _ g]
  · have hs' := sum_le_sum (s := range (modulus F)) (fun r hr => hsum r hr)
    simpa [sum_const, nsmul_eq_mul, ← mul_assoc, B, a, hM, V] using hs'
  · intro r hr
    dsimp [g, A]
    rw [sift_split (range N) (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm]

private lemma inv_sum_and_density (b : ℝ) (hb : 0 < b) :
    ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧
      (∑ p ∈ Nat.primesLE ⌊w⌋₊, (p : ℝ)⁻¹) ≤ w ^ b ∧
      w ^ (-b) ≤ density (Nat.primesLE ⌊w⌋₊) := by
  let C : ℝ := 1 / 2 - log (log 2) + 2 * Erdos687H3P1.Mertens.CM / log 2
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
    (by linarith : 0 < b / 4)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * C / b), hlog] with w hw hC hl
  let W := ⌊w⌋₊
  let F := Nat.primesLE W
  let S := ∑ p ∈ F, (p : ℝ)⁻¹
  have hwp : 0 < w := by linarith
  have hW : 2 ≤ W := Nat.le_floor hw
  have hWp : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hlW : 0 < log W := Real.log_pos (by exact_mod_cast (show 1 < W by omega))
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hsplit : F = insert 2 ((Ioc 2 W).filter Nat.Prime) := by
    ext p
    have hprime : p.Prime → 2 ≤ p := Nat.Prime.two_le
    simp only [F, Nat.mem_primesLE, mem_insert, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpW, hp⟩
      rcases eq_or_lt_of_le (hprime hp) with he | hlt
      · exact Or.inl he.symm
      · exact Or.inr ⟨⟨hlt, hpW⟩, hp⟩
    · rintro (rfl | ⟨⟨_, h⟩, hp⟩)
      · exact ⟨hW, Nat.prime_two⟩
      · exact ⟨h, hp⟩
  have hS : S ≤ C + log (log w) := by
    have h := Erdos687H3P1.Mertens.sum_inv_p_Ioc_le (A := 2) (B := W) (by omega) hW
    push_cast at h
    rw [log_div hlW.ne' hl2.ne'] at h
    dsimp [S]
    rw [hsplit, sum_insert (by simp)]
    have hlogle := log_le_log hlW (log_le_log hWp (Nat.floor_le hwp.le))
    dsimp [C]
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hC' : 4 * C ≤ log w * b := (div_le_iff₀ hb).mp hC
  have hl' : log (log w) ≤ (b / 4) * log w := by
    have hh : log (log w) ≤ |log (log w)| := le_abs_self _
    apply hh.trans
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith : 1 ≤ w))] using hl
  have hexp : 2 * S ≤ log w * b := by linarith
  refine ⟨hw, ?_, ?_⟩
  · rw [rpow_def_of_pos hwp]
    linarith [Real.add_one_le_exp (log w * b)]
  · have hVp : 0 < density F := density_pos fun p hp => (Nat.mem_primesLE.mp hp).2
    have hprod : (density F)⁻¹ ≤ exp (2 * S) := by
      unfold density
      rw [← Finset.prod_inv_distrib, show 2 * S = ∑ p ∈ F, 2 * (p : ℝ)⁻¹ by exact mul_sum .., exp_sum]
      apply Finset.prod_le_prod (fun p _ => by
        have hp : (0 : ℝ) < p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (n := W) ‹p ∈ F›).pos
        have hp1 : (1 : ℝ) < p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (n := W) ‹p ∈ F›).one_lt
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1.le)))
      exact fun p hp => Erdos687H3P1.Mertens.one_sub_inv_inv_le_exp_two (Nat.two_le_of_mem_primesLE hp)
    rw [rpow_neg hwp.le, rpow_def_of_pos hwp]
    have h := hprod.trans (exp_le_exp.mpr hexp)
    simpa using inv_anti₀ (inv_pos.mpr hVp) h

private lemma sift_initial_count (N y r : ℕ) :
    (sift (range N) (Nat.primesLE y) r).card =
      Erdos687H3P1.BrunSieve.sievedCount N y (fun _ => r + 1) := by
  unfold Erdos687H3P1.BrunSieve.sievedCount
  apply Finset.card_bij (fun i _ => i + 1)
  · intro j hj
    obtain ⟨hj, hs⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, mem_range.mp hj⟩, fun p hp hpr he => ?_⟩
    exact hs p (Nat.mem_primesLE.mpr ⟨hp, hpr⟩) (Nat.ModEq.add_right_cancel' 1 he)
  · intro i _ j _ he
    omega
  · intro j hj
    obtain ⟨hj, hs⟩ := mem_filter.mp hj
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj
    refine ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    intro p hp he
    obtain ⟨hpW, hpr⟩ := Nat.mem_primesLE.mp hp
    apply hs p hpW hpr
    simpa only [Nat.sub_add_cancel hlo] using he.add_right 1

/-- For intervals of length at least `w ^ γ`, the fraction of exceptional shifts
is eventually at most `w ^ (-A)` for every fixed `A`. -/
private lemma eventual_exceptional (γ e A : ℝ) (hγ : 0 < γ) (he : 0 < e) (hA : 0 ≤ A) :
    ∀ᶠ w : ℝ in atTop, ∀ N : ℕ, w ^ γ ≤ (N : ℝ) →
      ((exceptional (Nat.primesLE ⌊w⌋₊) N e).card : ℝ) ≤
        (modulus (Nat.primesLE ⌊w⌋₊) : ℝ) * w ^ (-A) := by
  open Erdos687H3P1.BrunSieve in
  let s : ℝ := max (sBrun : ℝ) (max 1 (4 * log (cBrun / (e / 2))))
  have hs : (Erdos687H3P1.BrunSieve.sBrun : ℝ) ≤ s := le_max_left _ _
  have hs1 : 1 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  let b : ℝ := min 1 γ / (2 * s)
  have hb : 0 < b := div_pos (lt_min zero_lt_one hγ) (by linarith)
  have hb1 : b ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2 * s)).mpr
    (by linarith [min_le_left (1 : ℝ) γ])
  have hbγ : b ≤ γ := (div_le_iff₀ (by linarith : 0 < 2 * s)).mpr
    ((min_le_right (1 : ℝ) γ).trans (by nlinarith))
  have hbs : b * s ≤ γ := by dsimp [b]; field_simp; linarith [min_le_right (1 : ℝ) γ]
  have hcut : Erdos687H3P1.BrunSieve.cBrun * exp (-s / 4) ≤ e / 2 := by
    have hc := Erdos687H3P1.BrunSieve.cBrun_pos
    have hep : 0 < e / 2 := by positivity
    have hh : log (Erdos687H3P1.BrunSieve.cBrun / (e / 2)) ≤ s / 4 := by
      have hh := (le_max_right (1 : ℝ) (4 * log (Erdos687H3P1.BrunSieve.cBrun / (e / 2)))).trans
        (le_max_right (Erdos687H3P1.BrunSieve.sBrun : ℝ) _)
      change 4 * log (Erdos687H3P1.BrunSieve.cBrun / (e / 2)) ≤ s at hh
      linarith
    have hh' : exp (-s / 4) ≤ exp (-log (Erdos687H3P1.BrunSieve.cBrun / (e / 2))) :=
      exp_le_exp.mpr (by linarith)
    rw [exp_neg (log _), exp_log (div_pos hc hep)] at hh'
    have h := mul_le_mul_of_nonneg_left hh' hc.le
    have heq : Erdos687H3P1.BrunSieve.cBrun * (Erdos687H3P1.BrunSieve.cBrun / (e / 2))⁻¹ = e / 2 := by
      field_simp
    linarith
  have ht := (isLittleO_log_rpow_atTop (show 0 < b / 32 by positivity)).def
    (show 0 < (e / 4) / (A + 1) by positivity)
  have ht' := (tendsto_rpow_atTop (show 0 < b / 32 by positivity)).eventually_ge_atTop
    (4 * (2 + log 2) / e)
  filter_upwards [inv_sum_and_density (b / 32) (by positivity),
    (tendsto_rpow_atTop (show 0 < b / 2 by positivity)).eventually_ge_atTop 17,
    (tendsto_rpow_atTop (show 0 < b / 4 by positivity)).eventually_ge_atTop 2, ht, ht']
    with w hw hy1 hy2 hlog hex N hN
  obtain ⟨hw, hsum, hden⟩ := hw
  have hwp : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  let y := ⌊w ^ b⌋₊
  let F := Nat.primesLE y
  let Q := Nat.primesLE ⌊w⌋₊
  let G := Q \ F
  have hy : w ^ (b / 2) ≤ (y : ℝ) := by
    have hh : w ^ b < (y : ℝ) + 1 := Nat.lt_floor_add_one (w ^ b)
    have hsq : w ^ b = (w ^ (b / 2)) ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul hwp.le]; congr 1; norm_num
    rw [hsq] at hh
    nlinarith [sq_nonneg (w ^ (b / 2) - 1)]
  have hy16 : 16 ≤ y := by exact_mod_cast (by linarith : (16 : ℝ) ≤ y)
  have hFQ : F ⊆ Q := Nat.primesLE_mono (Nat.floor_mono (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hw1 hb1))
  have hFG : Disjoint F G := Finset.disjoint_sdiff
  have hun : F ∪ G = Q := Finset.union_sdiff_of_subset hFQ
  have hF : ∀ p ∈ F, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hG : ∀ p ∈ G, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hNy : (y : ℝ) ^ s ≤ N := by
    have hy' : (y : ℝ) ≤ w ^ b := Nat.floor_le (rpow_nonneg hwp.le _)
    calc
      _ ≤ (w ^ b) ^ s := rpow_le_rpow (Nat.cast_nonneg _) hy' (by linarith)
      _ = w ^ (b * s) := (rpow_mul hwp.le _ _).symm
      _ ≤ _ := (rpow_le_rpow_of_exponent_le hw1 hbs).trans hN
  have hN0 : (0 : ℝ) < N := (rpow_pos_of_pos hwp _).trans_le hN
  let t : ℝ := w ^ (b / 16) / N
  have ht0 : 0 < t := div_pos (rpow_pos_of_pos hwp _) hN0
  have hpg p (hp : p ∈ G) : w ^ (b / 2) ≤ (p : ℝ) := by
    apply hy.trans
    exact_mod_cast (le_of_not_ge (fun hh => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hh, hG p hp⟩)))
  have htG p (hp : p ∈ G) : t * ((N : ℝ) / p + 1) ≤ 1 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hG p hp).pos
    have hhalf : 2 * w ^ (b / 16) ≤ w ^ (b / 2) := by
      calc
        _ ≤ w ^ (b / 4) * w ^ (b / 16) := by gcongr
        _ ≤ _ := by rw [← rpow_add hwp]; exact rpow_le_rpow_of_exponent_le hw1 (by linarith)
    have h1 := (div_le_iff₀ hp0).mpr (show w ^ (b / 16) ≤ (1 / 2) * (p : ℝ) by
      linarith [hhalf.trans (hpg p hp)])
    have h2 := (div_le_iff₀ hN0).mpr (show w ^ (b / 16) ≤ (1 / 2) * (N : ℝ) by
      linarith [hhalf.trans ((rpow_le_rpow_of_exponent_le hw1 (by linarith : b / 2 ≤ γ)).trans hN)])
    have heq : t * ((N : ℝ) / p + 1) = w ^ (b / 16) / p + w ^ (b / 16) / N := by
      dsimp [t]; field_simp
    linarith
  have hvar : t ^ 2 * (∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p)) ≤ 2 := by
    have hcoef : ∀ p ∈ G, ((N : ℝ) / p + 1) ≤ (N : ℝ) / w ^ (b / 2) + 1 := by
      intro p hp
      gcongr
      exact hpg p hp
    have hsum' : ∑ p ∈ G, (p : ℝ)⁻¹ ≤ w ^ (b / 32) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_sdiff.mp hp).1)
        (fun _ _ _ => by positivity)).trans hsum
    let B : ℝ := (N : ℝ) / w ^ (b / 2) + 1
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hh : (∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p)) ≤
        (B * N) * (∑ p ∈ G, (p : ℝ)⁻¹) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hcoef p hp) (by positivity)
    calc
      _ ≤ t ^ 2 * (B * N * w ^ (b / 32)) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hsum'
          (mul_nonneg hB hN0.le))) (sq_nonneg t)
      _ = w ^ (b / 8 + b / 32) / w ^ (b / 2) + w ^ (b / 8 + b / 32) / N := by
        dsimp [t, B]
        rw [rpow_add hwp, show w ^ (b / 8) = (w ^ (b / 16)) ^ 2 by
          rw [← rpow_natCast, ← rpow_mul hwp.le]; congr 1; norm_num; ring]
        field_simp
      _ ≤ 1 + 1 := by
        apply add_le_add
        · rw [div_le_one (rpow_pos_of_pos hwp _)]
          exact rpow_le_rpow_of_exponent_le hw1 (by linarith)
        · rw [div_le_one hN0]
          exact (rpow_le_rpow_of_exponent_le hw1 (by linarith : b / 8 + b / 32 ≤ γ)).trans hN
      _ = 2 := by norm_num
  have hmean r (hr : r ∈ range (modulus F)) :
      |((sift (range N) F r).card : ℝ) - N * density F| ≤ (e / 2) * (N * density F) := by
    rw [sift_initial_count]
    have hh := Erdos687H3P1.BrunSieve.brun_sieve_two_sided hy16 hs hNy (fun _ => r + 1)
    have hv : Erdos687H3P1.BrunSieve.Vprod y = density F := by
      simp [Erdos687H3P1.BrunSieve.Vprod, density, F, Nat.primesLE_eq_filter_range]
    rw [hv] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hcut
      (mul_nonneg hN0.le (density_pos hF).le))
  have hsurv : (e / 2) * w ^ (b / 32) ≤ t * ((e / 2) * (N * density Q)) := by
    have hh : w ^ (b / 32) = w ^ (b / 16) * w ^ (-(b / 32)) := by
      rw [← rpow_add hwp]; congr 1; ring
    have ht' : t * N = w ^ (b / 16) := by dsimp [t]; field_simp
    rw [hh, show t * ((e / 2) * (N * density Q)) = (e / 2) * ((t * N) * density Q) by ring, ht']
    gcongr
  have hlog' : log w ≤ (e / 4 / (A + 1)) * w ^ (b / 32) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hw1),
      abs_of_nonneg (rpow_nonneg hwp.le _)] using hlog
  have hlog'' := (le_div_iff₀ (by positivity : 0 < A + 1)).mp (show
      log w ≤ ((e / 4) * w ^ (b / 32)) / (A + 1) by
        simpa only [div_mul_eq_mul_div] using hlog')
  have hex' := (div_le_iff₀ he).mp hex
  have hdecay : 2 * exp (t ^ 2 * ∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p) -
      t * ((e / 2) * (N * density Q))) ≤ w ^ (-A) := by
    nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← exp_add, rpow_def_of_pos hwp]
    apply exp_le_exp.mpr
    linarith [log_nonneg hw1]
  have h := exceptional_bound hFG hF hG N e t ht0 htG hmean
  rw [hun] at h
  exact h.trans (mul_le_mul_of_nonneg_left hdecay (Nat.cast_nonneg _))

private lemma modEq_product {r b : ℕ} (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) :
    r ≡ b [MOD modulus F] ↔ ∀ p ∈ F, r ≡ b [MOD p] := by
  constructor
  · intro h p hp
    exact h.of_dvd (Finset.dvd_prod_of_mem id hp)
  · induction F using Finset.induction_on with
    | empty => intro _; simp [modulus, Nat.ModEq, Nat.mod_one]
    | @insert p F hpF ih =>
      have hp := hF p (mem_insert_self _ _)
      have hF' : ∀ q ∈ F, q.Prime := fun q hq => hF q (mem_insert_of_mem hq)
      have hcop : p.Coprime (modulus F) := by
        unfold modulus
        rw [Nat.coprime_prod_right_iff]
        exact fun q hq => (Nat.coprime_primes hp (hF' q hq)).mpr (fun he => hpF (he ▸ hq))
      rw [show modulus (insert p F) = p * modulus F by simp [modulus, hpF],
        ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      exact fun h => ⟨h p (mem_insert_self _ _), ih hF' (fun q hq => h q (mem_insert_of_mem hq))⟩

private def offset (m d b s : ℕ) : ℕ :=
  (((b : ZMod m) - (s : ZMod m)) * (d : ZMod m)⁻¹).val

private lemma offset_lt {m d b s : ℕ} (hm : 0 < m) : offset m d b s < m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact ZMod.val_lt _

private lemma offset_iff {m d b s j : ℕ} (hm : 0 < m) (hcop : d.Coprime m) :
    j ≡ offset m d b s [MOD m] ↔ s + d * j ≡ b [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  simp only [← ZMod.natCast_eq_natCast_iff, offset, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul]
  have hi := ZMod.mul_inv_of_unit (d : ZMod m) ((ZMod.isUnit_iff_coprime d m).mpr hcop)
  constructor
  · intro h
    calc
      _ = (s : ZMod m) + ((d : ZMod m) * (d : ZMod m)⁻¹) * ((b : ZMod m) - (s : ZMod m)) := by rw [h]; ring
      _ = _ := by rw [hi]; ring
  · intro h
    calc
      (j : ZMod m) = (d : ZMod m) * (j : ZMod m) * (d : ZMod m)⁻¹ := by
        calc
          _ = (j : ZMod m) * ((d : ZMod m) * (d : ZMod m)⁻¹) := by simp [hi]
          _ = _ := by ring
      _ = _ := by rw [← h]; ring

private lemma offset_congr {m d b s s' : ℕ} (hm : 0 < m) (hcop : d.Coprime m)
    (h : offset m d b s = offset m d b s') : s ≡ s' [MOD m] := by
  have h1 := (offset_iff (s := s) hm hcop).mp (Nat.ModEq.refl (offset m d b s))
  have h2 := (offset_iff (s := s') hm hcop).mp (Nat.ModEq.refl (offset m d b s'))
  rw [← h] at h2
  exact Nat.ModEq.add_right_cancel' _ (h1.trans h2.symm)

private lemma lift_exceptional {F : Finset ℕ} {d b N : ℕ} {e B : ℝ}
    (hm : 0 < modulus F) (hd : modulus F ≤ d) (hcop : d.Coprime (modulus F))
    (_hB : 0 ≤ B) (h : ((exceptional F N e).card : ℝ) ≤ (modulus F : ℝ) * B) :
    (((range d).filter fun s => offset (modulus F) d b s ∈ exceptional F N e).card : ℝ) ≤
      2 * (d : ℝ) * B := by
  let M := modulus F
  let E := exceptional F N e
  have hcard : ((range d).filter (fun s => offset M d b s ∈ E)).card ≤
      d / M * E.card + E.card := by
    have hh := Finset.card_le_card_of_injOn
      (s := (range d).filter (fun s => offset M d b s ∈ E))
      (t := range (d / M + 1) ×ˢ E) (fun s => (s / M, offset M d b s))
      (fun s hs => mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hs).1).le)), (mem_filter.mp hs).2⟩)
      (by
        intro s hs s' hs' he
        have h1 := congrArg Prod.fst he
        have h2 := offset_congr hm hcop (congrArg Prod.snd he)
        change s / M = s' / M at h1
        change s % M = s' % M at h2
        exact (Nat.mod_add_div s M).symm.trans
          ((congrArg₂ (fun a b => a + M * b) h2 h1).trans (Nat.mod_add_div s' M)))
    simpa [add_mul] using hh
  have hMR : (0 : ℝ) < M := by exact_mod_cast hm
  have hdiv : ((d / M : ℕ) : ℝ) + 1 ≤ 2 * (d : ℝ) / M := by
    rw [le_div_iff₀ hMR, add_mul, one_mul, ← Nat.cast_mul]
    have h₁ : ((d / M * M : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.div_mul_le_self d M
    have h₂ : (M : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc
    _ ≤ (((d / M : ℕ) : ℝ) + 1) * (E.card : ℝ) := by
      rw [add_mul, one_mul, ← Nat.cast_mul, ← Nat.cast_add]
      exact_mod_cast hcard
    _ ≤ (2 * (d : ℝ) / M) * ((M : ℝ) * B) :=
      mul_le_mul hdiv h (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp

private def sieveCount (F : Finset ℕ) (Y : ℕ) (a : ℕ → ℕ) (d : ℕ) : ℕ :=
  ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧ ∀ p ∈ F, ¬ n ≡ a p [MOD p]).card

private lemma frozen_count_bounds {F : Finset ℕ} {Y q d h h₀ q₀ b s : ℕ} {a : ℕ → ℕ}
    (hF : ∀ p ∈ F, p.Prime) (hq : Squarefree q) (hd : Squarefree d)
    (hqd : q.Coprime d) (hh : 1 ≤ h) (hhq : h ≤ q) (hs : s < d)
    (hqa : ∀ p ∈ q.primeFactors, h ≡ a p [MOD p])
    (hda : ∀ p ∈ d.primeFactors, h + q * s ≡ a p [MOD p])
    (hq₀ : q ≡ q₀ [MOD modulus F]) (hh₀ : h ≡ h₀ [MOD modulus F])
    (hsmall : ∀ p ∈ F, h₀ + q₀ * b ≡ a p [MOD p])
    (hqcop : q₀.Coprime (modulus F)) (hdcop : d.Coprime (modulus F))
    {J₁ J₂ : ℕ} (hJ₁ : (J₁ : ℝ) ≤ (Y : ℝ) / ((q : ℝ) * d))
    (hJ₂ : (Y : ℝ) / ((q : ℝ) * d) ≤ (J₂ : ℝ)) :
    let r := offset (modulus F) d b s
    (sift (range J₁) F r).card ≤ sieveCount F Y a (q * d) ∧
      sieveCount F Y a (q * d) ≤ (sift (range J₂) F r).card := by
  intro r
  have hM := modulus_pos hF
  have hfactor (k n : ℕ) (hk : Squarefree k) :
      n ≡ (h + q * s) [MOD k] ↔ ∀ p ∈ k.primeFactors, n ≡ (h + q * s) [MOD p] := by
    have heq : modulus k.primeFactors = k := by
      unfold modulus
      exact Nat.prod_primeFactors_of_squarefree hk
    simpa only [heq] using (modEq_product (r := n) (b := h + q * s)
      k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp))
  have hroot p (hp : p ∈ (q * d).primeFactors) : h + q * s ≡ a p [MOD p] := by
    rw [hqd.primeFactors_mul] at hp
    rcases mem_union.mp hp with hp | hp
    · have hq0 := (Nat.dvd_of_mem_primeFactors hp).modEq_zero_nat
      simpa using (Nat.ModEq.refl h).add (hq0.mul_right s) |>.trans (by simpa using hqa p hp)
    · exact hda p hp
  have hbig n : (∀ p ∈ (q * d).primeFactors, n ≡ a p [MOD p]) ↔
      n ≡ (h + q * s) [MOD q * d] := by
    rw [hfactor (q * d) n (Nat.squarefree_mul hqd |>.mpr ⟨hq, hd⟩)]
    exact ⟨fun g p hp => (g p hp).trans (hroot p hp).symm,
      fun g p hp => (g p hp).trans (hroot p hp)⟩
  let f := fun j => h + q * s + (q * d) * j
  have hpos : 0 < h + q * s := by omega
  have hstart : h + q * s ≤ q * d := by
    have ht := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hs)
    rw [Nat.mul_succ] at ht
    omega
  have hsmall' j p (hp : p ∈ F) : f j ≡ a p [MOD p] ↔ j ≡ r [MOD p] := by
    have hdiv : p ∣ modulus F := Finset.dvd_prod_of_mem id hp
    have hcq : q₀.Coprime p := hqcop.coprime_dvd_right hdiv
    have hcd : d.Coprime p := hdcop.coprime_dvd_right hdiv
    have hqr := (ZMod.natCast_eq_natCast_iff q q₀ p).mpr (hq₀.of_dvd hdiv)
    have hhr := (ZMod.natCast_eq_natCast_iff h h₀ p).mpr (hh₀.of_dvd hdiv)
    have hba := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hsmall p hp)
    have hr := (offset_iff (s := s) hM hdcop).mp (Nat.ModEq.refl r)
    have hr' := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hr.of_dvd hdiv)
    simp only [Nat.cast_add, Nat.cast_mul] at hba hr'
    let _ : Fact p.Prime := ⟨hF p hp⟩
    have hcqn : (q₀ : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime q₀ p).mpr hcq).ne_zero
    have hcdn : (d : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime d p).mpr hcd).ne_zero
    simp only [← ZMod.natCast_eq_natCast_iff, f, Nat.cast_add, Nat.cast_mul, hqr, hhr, ← hba, ← hr']
    constructor
    · intro he
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : (q₀ : ZMod p) * d * ((j : ZMod p) - (r : ZMod p)) = 0)).resolve_left
        (mul_ne_zero hcqn hcdn)
      linear_combination he
    · intro he
      rw [he]; ring
  have hden : 0 < (q : ℝ) * d := by
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hq.ne_zero)
      (by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero)
  have hlo : q * d * J₁ ≤ Y := by
    have h := (le_div_iff₀ hden).mp hJ₁
    exact_mod_cast (show (q : ℝ) * d * J₁ ≤ Y by linarith)
  have hhi : Y ≤ q * d * J₂ := by
    have h := (div_le_iff₀ hden).mp hJ₂
    exact_mod_cast (show (Y : ℝ) ≤ (q : ℝ) * d * J₂ by linarith)
  let A := sift (range J₁) F r
  let B := sift (range J₂) F r
  let E := (Icc 1 Y).filter fun n => (∀ p ∈ (q * d).primeFactors, n ≡ a p [MOD p]) ∧
    ∀ p ∈ F, ¬ n ≡ a p [MOD p]
  have hAmap : ∀ j ∈ A, f j ∈ E := by
    intro j hj
    obtain ⟨hj, hjs⟩ := mem_filter.mp hj
    have hmul := Nat.mul_le_mul_left (q * d) (mem_range.mp hj)
    rw [Nat.mul_succ] at hmul
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
      hbig _ |>.mpr ?_, fun p hp h => hjs p hp ((hsmall' j p hp).mp h)⟩
    simp [f, Nat.ModEq]
  have hfinj : Function.Injective f := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hq.ne_zero)
      (Nat.pos_of_ne_zero hd.ne_zero)) (Nat.add_left_cancel he)
  refine ⟨Finset.card_le_card_of_injOn f hAmap hfinj.injOn, ?_⟩
  have hsub : E ⊆ B.image f := by
    intro n hn
    obtain ⟨hnt, hnp, hns⟩ := mem_filter.mp hn
    have hn' := (hbig n).mp hnp
    have hdpos : 0 < q * d := Nat.mul_pos (Nat.pos_of_ne_zero hq.ne_zero) (Nat.pos_of_ne_zero hd.ne_zero)
    have hns0 : h + q * s ≤ n := by
      by_contra! hcontra
      have hnr : n < q * d := hcontra.trans_le hstart
      by_cases he : h + q * s = q * d
      · have : n % (q * d) = 0 := by
          change n % (q * d) = (h + q * s) % (q * d) at hn'
          simpa [he] using hn'
        rw [Nat.mod_eq_of_lt hnr] at this
        have := (mem_Icc.mp hnt).1
        omega
      · have hst : h + q * s < q * d := lt_of_le_of_ne hstart he
        change n % (q * d) = (h + q * s) % (q * d) at hn'
        rw [Nat.mod_eq_of_lt hnr, Nat.mod_eq_of_lt hst] at hn'
        omega
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hns0).mp hn'.symm
    have hnj : n = f j := by dsimp [f]; omega
    refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, hnj.symm⟩
    · by_contra! hle
      have := Nat.mul_le_mul_left (q * d) hle
      have := (mem_Icc.mp hnt).2
      dsimp [f] at hnj
      omega
    · intro p hp h
      exact hns p hp (hnj ▸ (hsmall' j p hp).mpr h)
  exact (card_le_card hsub).trans (card_image_le)

private lemma round_counts {e x H J V n l u : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hx : x ≤ e)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hH' : 1 ≤ e * H)
    (hJ₁ : H ≤ J) (hJ₂ : J ≤ (1 + x) * H)
    (hl : H - 1 ≤ l) (hu : u ≤ (1 + x) * H + 1)
    (hlo : (1 - e) * l * V ≤ n) (hhi : n ≤ (1 + e) * u * V) :
    |n - J * V| ≤ 5 * e * (J * V) := by
  have hLo : (1 - 2 * e) * H * V ≤ n := by
    refine le_trans ?_ hlo
    apply mul_le_mul_of_nonneg_right _ hV
    have hh := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1 - e)
    nlinarith
  have hHi : n ≤ (1 + 5 * e) * H * V := by
    refine hhi.trans (mul_le_mul_of_nonneg_right ?_ hV)
    have h1 := mul_le_mul_of_nonneg_right hx hH
    have h2 : u ≤ (1 + 2 * e) * H := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + e)
    have h4 : e * e ≤ e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hH]
  have hJV : H * V ≤ J * V := mul_le_mul_of_nonneg_right hJ₁ hV
  have hhJV : J * V ≤ (1 + e) * H * V := by
    apply mul_le_mul_of_nonneg_right _ hV
    exact hJ₂.trans (by gcongr)
  have heJV := mul_le_mul_of_nonneg_left hJV he.le
  rw [abs_le]
  constructor <;> linarith

/-- Two interval lengths suffice to bound the sieved counts for a whole cofactor cell.
Exceptional offsets for those lengths give a common slope list for the cell. -/
private lemma frozen_slopes {F : Finset ℕ} {Y q₀ h₀ b d p : ℕ} {a : ℕ → ℕ}
    {x e H B : ℝ} (hF : ∀ t ∈ F, t.Prime)
    (hd : Squarefree d) (hp : p ∈ d.primeFactors)
    (hM : modulus F ≤ d) (hdM : d.Coprime (modulus F)) (hqM : q₀.Coprime (modulus F))
    (hsmall : ∀ t ∈ F, h₀ + q₀ * b ≡ a t [MOD t])
    (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hx : x ≤ e)
    (hH : 0 ≤ H) (hH' : 1 ≤ e * H)
    (hlo : ((exceptional F ⌊H⌋₊ e).card : ℝ) ≤ (modulus F : ℝ) * B)
    (hhi : ((exceptional F ⌈(1 + x) * H⌉₊ e).card : ℝ) ≤ (modulus F : ℝ) * B) :
    ∃ T : Finset ℤ, (T.card : ℝ) ≤ 4 * (d : ℝ) * B ∧
      ∀ (q h : ℕ), Squarefree q → q.Coprime d → 1 ≤ h → h ≤ q →
      (∀ t ∈ q.primeFactors, h ≡ a t [MOD t]) →
      q ≡ q₀ [MOD modulus F] → h ≡ h₀ [MOD modulus F] →
      H ≤ (Y : ℝ) / ((q : ℝ) * d) → (Y : ℝ) / ((q : ℝ) * d) ≤ (1 + x) * H →
      |(sieveCount F Y a (q * d) : ℝ) - ((Y : ℝ) / ((q : ℝ) * d)) * density F| ≤
        5 * e * (((Y : ℝ) / ((q : ℝ) * d)) * density F) ∨
      ∃ s ∈ T, (h : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (q : ZMod p) := by
  let Ls := (range d).filter fun s => offset (modulus F) d b s ∈ exceptional F ⌊H⌋₊ e
  let Us := (range d).filter fun s => offset (modulus F) d b s ∈ exceptional F ⌈(1 + x) * H⌉₊ e
  let T := (Ls ∪ Us).image (fun s : ℕ => (s : ℤ))
  refine ⟨T, ?_, ?_⟩
  · have hl := lift_exceptional (b := b) (modulus_pos hF) hM hdM hB hlo
    have hu := lift_exceptional (b := b) (modulus_pos hF) hM hdM hB hhi
    have hcard : (T.card : ℝ) ≤ (Ls.card : ℝ) + Us.card := by
      exact_mod_cast (card_image_le (s := Ls ∪ Us) (f := fun s : ℕ => (s : ℤ))).trans (card_union_le Ls Us)
    exact hcard.trans (by linarith [show (Ls.card : ℝ) ≤ _ from hl, show (Us.card : ℝ) ≤ _ from hu])
  · intro q h hq hqd hh hhq hqa hq₀ hh₀ hjlo hjhi
    obtain ⟨a₀, ha₀⟩ := Erdos687H3P1.BrunSieve.exists_crt_residue
      (D := d.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp) a
    let s := offset d q a₀ h
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hs : s < d := offset_lt hdpos
    have hsa : ∀ t ∈ d.primeFactors, h + q * s ≡ a t [MOD t] := by
      intro t ht
      have h := (offset_iff (s := h) hdpos hqd).mp (Nat.ModEq.refl s)
      have ha := (ha₀ a₀).mpr (Nat.ModEq.refl a₀) t ht
      exact (h.of_dvd (Nat.dvd_of_mem_primeFactors ht)).trans ha
    by_cases hT : s ∈ Ls ∪ Us
    · right
      refine ⟨(s : ℤ), mem_image_of_mem _ hT, ?_⟩
      have hh := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hsa p hp)
      push_cast at hh ⊢
      linear_combination hh
    · left
      let r := offset (modulus F) d b s
      have hr : r < modulus F := offset_lt (modulus_pos hF)
      have good (N : ℕ) (hn : r ∉ exceptional F N e) :
          |((sift (range N) F r).card : ℝ) - (N : ℝ) * density F| ≤ e * ((N : ℝ) * density F) := by
        exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_range.mpr hr, h⟩)
      have gl := good ⌊H⌋₊ (fun h => hT (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hs, h⟩)))
      have gu := good ⌈(1 + x) * H⌉₊ (fun h => hT (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hs, h⟩)))
      have hc := frozen_count_bounds hF hq hd hqd hh hhq hs hqa hsa hq₀ hh₀ hsmall hqM hdM
        ((Nat.floor_le hH).trans hjlo) (hjhi.trans (Nat.le_ceil _))
      have hc1 : ((sift (range ⌊H⌋₊) F r).card : ℝ) ≤ sieveCount F Y a (q * d) := by exact_mod_cast hc.1
      have hc2 : (sieveCount F Y a (q * d) : ℝ) ≤ (sift (range ⌈(1 + x) * H⌉₊) F r).card := by exact_mod_cast hc.2
      have hceil : (⌈(1 + x) * H⌉₊ : ℝ) ≤ (1 + x) * H + 1 := by
        have h0 : 0 ≤ (1 + x) * H := by linarith [hjlo.trans hjhi]
        exact (Nat.ceil_lt_add_one h0).le
      exact round_counts (l := (⌊H⌋₊ : ℝ)) he he1 hx hH (density_pos hF).le hH' hjlo hjhi
        (by linarith [Nat.lt_floor_add_one H]) hceil
        (by linarith [(abs_le.mp gl).1]) (by linarith [(abs_le.mp gu).2])

private lemma density_refine {ι κ υ : Type*} (P : Finset ι) (C : Finset κ) (U : Finset υ)
    (hP : P.Nonempty) (hU : U.Nonempty) (W : ι → κ → υ → Prop) {β : ℝ} (hβ : 0 < β)
    (h : β * ((P.card : ℝ) * C.card) * U.card ≤
      ((((P ×ˢ C) ×ˢ U).filter fun t => W t.1.1 t.1.2 t.2).card : ℝ)) :
    ∃ u ∈ U, ∃ D ⊆ C, β / 2 * (C.card : ℝ) ≤ (D.card : ℝ) ∧
      ∀ q ∈ D, β / 2 * (P.card : ℝ) ≤ ((P.filter fun p => W p q u).card : ℝ) := by
  let V := fun u => (P ×ˢ C).filter fun t => W t.1 t.2 u
  let f := fun u => (V u).card
  have hcount : (((P ×ˢ C) ×ˢ U).filter fun t => W t.1.1 t.1.2 t.2).card = ∑ u ∈ U, f u := by
    rw [card_filter, sum_product, sum_comm]
    simp only [f, V, card_filter]
  rw [hcount, Nat.cast_sum] at h
  have h' : (∑ u ∈ U, β * ((P.card : ℝ) * C.card)) ≤ ∑ u ∈ U, (f u : ℝ) := by
    rwa [sum_const, nsmul_eq_mul, mul_comm (U.card : ℝ)]
  obtain ⟨u, hu, hfu⟩ := Finset.exists_le_of_sum_le hU h'
  let n := fun q => (P.filter fun p => W p q u).card
  have hs : f u = ∑ q ∈ C, n q := by
    simp only [f, V, n, card_filter, sum_product]
    exact sum_comm
  rw [hs, Nat.cast_sum] at hfu
  let D := C.filter fun q => β / 2 * (P.card : ℝ) ≤ (n q : ℝ)
  have hDp : D ⊆ C := filter_subset _ _
  refine ⟨u, hu, D, hDp, ?_, fun q hq => (mem_filter.mp hq).2⟩
  have hle : (∑ q ∈ C, (n q : ℝ)) ≤ (D.card : ℝ) * P.card + C.card * (β / 2 * P.card) := by
    calc
      _ ≤ ∑ q ∈ C, ((if q ∈ D then (P.card : ℝ) else 0) + β / 2 * P.card) := by
        apply sum_le_sum
        intro q hq
        have hb : (0 : ℝ) ≤ β / 2 * (P.card : ℝ) := by positivity
        split_ifs with hD
        · have hb' : (n q : ℝ) ≤ P.card := by exact_mod_cast card_filter_le _ _
          linarith
        · have hnot : ¬ β / 2 * (P.card : ℝ) ≤ (n q : ℝ) := fun h => hD (mem_filter.mpr ⟨hq, h⟩)
          linarith
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hDp]
        simp [nsmul_eq_mul]
  have hp0 : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  apply le_of_mul_le_mul_right _ hp0
  linarith

private lemma scale_growth :
    ∀ᶠ z : ℝ in atTop, let L := log z; let w := L / (log L) ^ 2
      0 < z ∧ 1 ≤ log L ∧ sqrt L ≤ w ∧ w ≤ L ∧ L ≤ w ^ 2 := by
  have ht := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).def zero_lt_one
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1, tendsto_log_atTop.eventually ht] with z hz hLL hL1 hlog
  let L := log z
  let w := L / (log L) ^ 2
  change 1 ≤ log L at hLL
  change 1 ≤ L at hL1
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLLpos : 0 < log L := zero_lt_one.trans_le hLL
  have hsmall : log L ≤ L ^ ((1 : ℝ) / 4) := by
    change ‖log L‖ ≤ 1 * ‖L ^ ((1 : ℝ) / 4)‖ at hlog
    simpa [Real.norm_eq_abs, abs_of_nonneg hLLpos.le,
      abs_of_nonneg (rpow_nonneg hL.le _)] using hlog
  have heq : (L ^ ((1 : ℝ) / 4)) ^ 2 = sqrt L := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hL.le]; norm_num
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ log L) hsmall 2
  rw [heq] at hsq
  have hle : sqrt L ≤ w := by
    apply (le_div_iff₀ (by positivity : 0 < (log L) ^ 2)).mpr
    calc
      _ ≤ sqrt L * sqrt L := by gcongr
      _ = L := Real.mul_self_sqrt hL.le
  exact ⟨hz, hLL, hle, div_le_self hL.le (by nlinarith), by nlinarith [sq_sqrt hL.le, sqrt_nonneg L]⟩

private lemma tendsto_w : Tendsto (fun z : ℝ => log z / (log (log z)) ^ 2) atTop atTop :=
  tendsto_atTop_mono' atTop (scale_growth.mono fun _ h => h.2.2.1)
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)

private lemma modulus_le {w : ℝ} (hw : 1 ≤ w) :
    (modulus (Nat.primesLE ⌊w⌋₊) : ℝ) ≤ exp (w * log w) := by
  let F := Nat.primesLE ⌊w⌋₊
  have hcard : (F.card : ℝ) ≤ w := by
    have h : F.card ≤ ⌊w⌋₊ := by
      dsimp [F]
      rw [Nat.primesLE_eq_filter_Ioc_zero]
      exact (card_filter_le _ _).trans (by simp)
    exact (by exact_mod_cast h : (F.card : ℝ) ≤ (⌊w⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  unfold modulus
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _p ∈ F, w := Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) fun p hp =>
      (by exact_mod_cast Nat.le_of_mem_primesLE hp : (p : ℝ) ≤ (⌊w⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    _ = exp ((F.card : ℝ) * log w) := by rw [prod_const, exp_nat_mul, exp_log (by linarith)]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard (log_nonneg hw))

set_option maxHeartbeats 4000000 in
open OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1 in
theorem proveH4 : H4 := by
  intro K α δ β hK hα hδ hβ hβ1
  let e := min 1 δ / 16
  let γ : ℝ := 3 / 800
  let A := K + 14
  have he : 0 < e := div_pos (lt_min zero_lt_one hδ) (by norm_num)
  have he1 : e ≤ 1 := by dsimp [e]; linarith [min_le_left (1 : ℝ) δ]
  have heδ : 10 * e ≤ δ := by dsimp [e]; linarith [min_le_right (1 : ℝ) δ]
  refine ⟨β / 2, by positivity, e, he, he1, ?_⟩
  intro x hx hxe
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (eventually_prime_bin (x / 4) (by positivity))
  have htW := tendsto_w
  have htWγ := (tendsto_rpow_atTop (by norm_num : 0 < γ)).comp htW
  have htZ := tendsto_exp_atTop.comp htW
  filter_upwards [scale_growth, htW.eventually_ge_atTop (max 6 U₀),
    htWγ.eventually_ge_atTop (max 4 (1 / e)),
    htZ.eventually_ge_atTop (max 1 (2 / β)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1 / α),
    htW.eventually (eventual_exceptional γ e A (by norm_num) he (by dsimp [A]; positivity))]
    with z hscale hw hγw hZw hαz hconc
  intro L Y w Z Qs M0 μ R U θ Qplus S C q₀ a hit ns hR hU hUK hθx hθ
    P Uset hq₀ hq₀pos hC hspec hcop cnt hbad
  obtain ⟨hz, hLL, hroot, hwL, hLw⟩ := hscale
  have hw6 : 6 ≤ w := (le_max_left _ _).trans hw
  have hw1 : 1 ≤ w := by linarith
  have hwpos : 0 < w := by linarith
  have hLpos : 0 < L := hwpos.trans_le hwL
  have hZge : exp w ≤ Z := by
    apply exp_le_exp.mpr
    change L / (log L) ^ 2 ≤ L / log L
    exact div_le_div_of_nonneg_left hLpos.le (by linarith) (by nlinarith)
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans (hZw.trans hZge)
  have hZβ : 2 / β ≤ Z := (le_max_right _ _).trans (hZw.trans hZge)
  have hZα : Z ≤ z ^ α := by
    rw [rpow_def_of_pos hz]
    apply exp_le_exp.mpr
    change L / log L ≤ L * α
    rw [div_le_iff₀ (by linarith : 0 < log L)]
    have hh := (div_le_iff₀ hα).mp hαz
    change 1 ≤ log L * α at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh hLpos.le]
  have hMZ : (M0 : ℝ) ≤ Z := by
    apply (modulus_le hw1).trans
    apply exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (log_le_log hwpos hwL) hwpos.le
    have heq : w * log L = L / log L := by change L / (log L) ^ 2 * log L = _; field_simp
    exact hh.trans_eq heq
  have hZpow : S / Z ^ 4 ≤ (β / 2) * (C.card : ℝ) := by
    have hS0 : 0 ≤ S := (Nat.cast_nonneg q₀).trans (hspec q₀ hq₀).2.1
    have hZ0 : 0 < Z := by linarith
    have hZ3 : Z ≤ Z ^ 3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hZ1 (show (1 : ℕ) ≤ 3 by decide))
    have hbZ : 1 ≤ β / 2 * Z ^ 3 := by
      have hh := (div_le_iff₀ hβ).mp hZβ
      have := mul_le_mul_of_nonneg_left hZ3 (by positivity : 0 ≤ β)
      linarith
    have hfactor := mul_le_mul_of_nonneg_right hbZ (show 0 ≤ S / Z ^ 4 by positivity)
    have heq : β / 2 * Z ^ 3 * (S / Z ^ 4) = (β / 2) * (S / Z) := by field_simp
    rw [one_mul, heq] at hfactor
    exact hfactor.trans (mul_le_mul_of_nonneg_left hC (by positivity))
  by_cases hP : P.Nonempty
  swap
  · have hPe := Finset.not_nonempty_iff_eq_empty.mp hP
    refine ⟨fun _ => ∅, C, Subset.rfl, hZpow.trans ?_, by simp [hPe], by simp [hPe]⟩
    nlinarith only [mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg C.card : (0 : ℝ) ≤ C.card),
      (Nat.cast_nonneg C.card : (0 : ℝ) ≤ C.card)]
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := hθ.trans (hxe.trans he1)
  have hUset : Uset.Nonempty := hU₀ _ ((le_max_right _ _).trans (hw.trans hU)) θ hθx
  let W := fun (p q u : ℕ) => ns p q ∧
    δ * (μ / ((p : ℝ) * q * u)) < |(cnt (p * q * u) : ℝ) - (cnt (p * q) : ℝ) / u|
  have hwit := density_refine P C Uset hP hUset W hβ
  obtain ⟨u, hu, D, hDC, hDcard, hDrich⟩ := hwit (by
    convert hbad using 1
    · simp [Nat.cast_mul, mul_assoc]
    · congr 2
      ext t
      simp only [mem_filter, W])
  have hu' := (SearchCollision.mem_primeBin (hwpos.le.trans hU) hθ0 u).mp hu
  have hupos : (0 : ℝ) < u := by exact_mod_cast hu'.1.pos
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu'.1.one_lt.le
  have huUp : (u : ℝ) ≤ 2 * w ^ K := by
    exact hu'.2.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right hθ1 (hwpos.le.trans hU),
      mul_le_mul_of_nonneg_left hUK (by norm_num : (0 : ℝ) ≤ 2)])
  have hF : ∀ t ∈ Qs, t.Prime := fun _ h => Nat.prime_of_mem_primesLE h
  have hM : 0 < M0 := modulus_pos hF
  have hv := density_pos hF
  obtain ⟨p₀, hp₀⟩ := hP
  have hqM : q₀.Coprime M0 := by
    change q₀.Coprime (modulus Qs)
    rw [modulus, Nat.coprime_prod_right_iff]
    exact fun t ht => ((hcop p₀ hp₀ u hu).2 q₀ hq₀).2.2.1 t ht |>.coprime_dvd_left (dvd_mul_left q₀ p₀)
  obtain ⟨a₀, ha₀⟩ := Erdos687H3P1.BrunSieve.exists_crt_residue hF a
  let b := offset M0 q₀ a₀ (hit q₀)
  have hsmall : ∀ t ∈ Qs, hit q₀ + q₀ * b ≡ a t [MOD t] := by
    intro t ht
    have h := (offset_iff (s := hit q₀) hM hqM).mp (Nat.ModEq.refl b)
    have ha := (ha₀ a₀).mpr (Nat.ModEq.refl a₀) t ht
    exact (h.of_dvd (Finset.dvd_prod_of_mem id ht)).trans ha
  have hQpos : 0 < Qplus := (by exact_mod_cast hq₀pos : (0 : ℝ) < q₀).trans_le (hspec q₀ hq₀).2.2.1
  have hRpos : 0 < R := (rpow_pos_of_pos hz α).trans_le hR
  let B : ℝ := w ^ (-A)
  have hB : 0 ≤ B := rpow_nonneg hwpos.le _
  have hor (p : ℕ) (hp : p ∈ P) :
      ∃ T : Finset ℤ, (T.card : ℝ) ≤ R / L ^ 6 ∧
        ∀ q ∈ C, W p q u → ∃ s ∈ T,
          (hit q : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (q : ZMod p) := by
    have hp' := (SearchCollision.mem_primeBin hRpos.le hθ0 p).mp hp
    have hpdvd : p ∣ p * u := dvd_mul_right p u
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    have hpUp : (p : ℝ) ≤ 2 * R := hp'.2.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right hθ1 hRpos.le])
    have hpu := (hcop p hp u hu).1
    have hMle : M0 ≤ p := by
      exact_mod_cast (hMZ.trans (hZα.trans (hR.trans hp'.2.1.le)))
    have hpcm : p.Coprime M0 := by
      change p.Coprime (modulus Qs)
      rw [modulus, Nat.coprime_prod_right_iff]
      exact fun t ht => ((hcop p hp u hu).2 q₀ hq₀).2.2.1 t ht |>.coprime_dvd_left (dvd_mul_right p q₀)
    have hucm : u.Coprime M0 := by
      change u.Coprime (modulus Qs)
      rw [modulus, Nat.coprime_prod_right_iff]
      intro t ht
      have htw : (t : ℝ) ≤ w :=
        (Nat.le_floor_iff hwpos.le).mp (Nat.le_of_mem_primesLE ht)
      exact (Nat.coprime_primes hu'.1 (hF t ht)).mpr fun heq => by
        subst t
        linarith [hu'.2.1]
    have hlen : w ^ ((3 : ℝ) / 400) ≤ (Y : ℝ) / ((p : ℝ) * q₀ * u) := by
      have hh := ((hcop p hp u hu).2 q₀ hq₀).2.2.2
      have hh' := (le_div_iff₀ (log_pos (by linarith : 1 < w))).mp hh
      have hhpos : 0 < log ((Y : ℝ) / ((p : ℝ) * q₀ * u)) := by
        have := log_pos (by linarith : 1 < w)
        linarith
      have hh0 : 0 < (Y : ℝ) / ((p : ℝ) * q₀ * u) := by
        have hnn : 0 ≤ (Y : ℝ) / ((p : ℝ) * q₀ * u) := by positivity
        exact zero_lt_one.trans ((Real.log_pos_iff hnn).mp hhpos)
      rw [rpow_def_of_pos hwpos, ← exp_log hh0]
      exact exp_le_exp.mpr (by linarith)
    have mk (d : ℕ) (hd : Squarefree d) (hpd : p ∈ d.primeFactors)
        (hdM : d.Coprime M0) (hMd : M0 ≤ d) (hdu : (d : ℝ) ≤ (p : ℝ) * u) :
        ∃ T : Finset ℤ, (T.card : ℝ) ≤ 4 * (d : ℝ) * B ∧
          ∀ q ∈ C, q.Coprime d →
          |(sieveCount Qs Y a (q * d) : ℝ) - ((Y : ℝ) / ((q : ℝ) * d)) * density Qs| ≤
              5 * e * (((Y : ℝ) / ((q : ℝ) * d)) * density Qs) ∨
            ∃ s ∈ T, (hit q : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (q : ZMod p) := by
      let H : ℝ := (Y : ℝ) / ((d : ℝ) * Qplus)
      have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
      have hx1 : x ≤ 1 := hxe.trans he1
      have hHBox : w ^ ((3 : ℝ) / 400) ≤ (1 + x) * H := by
        have hQ := (hspec q₀ hq₀).2.2.2.1
        have hqpos : (0 : ℝ) < q₀ := by exact_mod_cast hq₀pos
        calc
          _ ≤ (Y : ℝ) / ((p : ℝ) * q₀ * u) := hlen
          _ ≤ (Y : ℝ) / ((d : ℝ) * q₀) := by
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            calc (d : ℝ) * q₀ ≤ ((p : ℝ) * u) * q₀ := by gcongr
                 _ = _ := by ring
          _ ≤ _ := by
            dsimp [H]
            rw [← mul_div_assoc]
            apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            nlinarith only [mul_le_mul_of_nonneg_left hQ (show 0 ≤ (Y : ℝ) * d by positivity)]
      have hH0 : 0 ≤ H := by dsimp [H]; positivity
      have hγ4 : 4 ≤ w ^ γ := (le_max_left _ _).trans hγw
      have hγe : 1 / e ≤ w ^ γ := (le_max_right _ _).trans hγw
      have hHγ : 2 * w ^ γ ≤ H := by
        have heq : w ^ ((3 : ℝ) / 400) = (w ^ γ) ^ 2 := by
          rw [← rpow_natCast, ← rpow_mul hwpos.le]; congr 1; norm_num [γ]
        rw [heq] at hHBox
        have h1 := mul_le_mul_of_nonneg_right hx1 hH0
        have h2 := mul_le_mul_of_nonneg_right hγ4 (rpow_nonneg hwpos.le γ)
        nlinarith only [h1, h2, hHBox]
      have hH' : 1 ≤ e * H := by
        have h := (div_le_iff₀ he).mp hγe
        have h1 : w ^ γ ≤ H := by linarith only [hHγ, rpow_pos_of_pos hwpos γ]
        linarith only [h, mul_le_mul_of_nonneg_left h1 he.le]
      have hJlo : w ^ γ ≤ (⌊H⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one H]
      have hJhi : w ^ γ ≤ (⌈(1 + x) * H⌉₊ : ℝ) := by
        have h := mul_nonneg hx.le hH0
        linarith [Nat.le_ceil ((1 + x) * H)]
      obtain ⟨T, hTc, hT⟩ := frozen_slopes (b := b) (Y := Y) hF hd hpd hMd hdM hqM
        hsmall hB he he1 hxe hH0 hH' (hconc _ hJlo) (hconc _ hJhi)
      refine ⟨T, hTc, fun q hq hqd => ?_⟩
      obtain ⟨hqs, _, hQ1, hQ2, hh, hhq, hqa, hq₁, hh₁⟩ := hspec q hq
      have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hqs.ne_zero
      apply hT q (hit q) hqs hqd hh hhq hqa hq₁ hh₁
      · change (Y : ℝ) / ((d : ℝ) * Qplus) ≤ _
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hQ1 hdpos.le
      · dsimp [H]
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hQ2 (show 0 ≤ (Y : ℝ) * d by positivity)]
    obtain ⟨T₁, hT₁, hpar⟩ := mk p hp'.1.squarefree (by simp [hp'.1.primeFactors])
      hpcm hMle (by simpa using mul_le_mul_of_nonneg_left hu1 hpr.le)
    have hpMem : p ∈ (p * u).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp'.1, hpdvd, Nat.mul_ne_zero hp'.1.ne_zero hu'.1.ne_zero⟩
    obtain ⟨T₂, hT₂, hchild⟩ := mk (p * u) ((Nat.squarefree_mul hpu).mpr ⟨hp'.1.squarefree, hu'.1.squarefree⟩)
      hpMem (hpcm.mul_left hucm) (hMle.trans (Nat.le_mul_of_pos_right _ hu'.1.pos)) (by simp)
    refine ⟨T₁ ∪ T₂, ?_, ?_⟩
    · have hcard : (((T₁ ∪ T₂).card : ℕ) : ℝ) ≤ (T₁.card : ℝ) + T₂.card := by exact_mod_cast card_union_le T₁ T₂
      have hbud : 32 * w ^ K * B ≤ 1 / L ^ 6 := by
        have hB' : w ^ K * B = (w ^ (14 : ℕ))⁻¹ := by
          dsimp [B, A]
          rw [← rpow_add hwpos, show K + -(K + 14) = -14 by ring, rpow_neg hwpos.le]
          norm_num
        rw [mul_assoc, hB']
        have hL6 : L ^ 6 ≤ w ^ 12 := by
          change L ≤ w ^ 2 at hLw
          rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul]
          exact pow_le_pow_left₀ hLpos.le hLw 6
        have hp12 : 0 ≤ w ^ 12 := by positivity
        have hp14 : w ^ 14 = w ^ 12 * w ^ 2 := by ring
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul, hp14]
        have h32 : 32 ≤ w ^ 2 := by
          exact (by norm_num : (32 : ℝ) ≤ 6 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hw6 2)
        nlinarith only [mul_le_mul_of_nonneg_right h32 hp12,
          mul_le_mul_of_nonneg_left hL6 (by norm_num : (0 : ℝ) ≤ 32)]
      apply hcard.trans
      calc
        _ ≤ 4 * (p : ℝ) * B + 4 * ((p * u : ℕ) : ℝ) * B := add_le_add hT₁ hT₂
        _ ≤ 8 * (p : ℝ) * u * B := by push_cast; nlinarith only [mul_le_mul_of_nonneg_right hu1 (show 0 ≤ (p : ℝ) * B by positivity)]
        _ ≤ R * (32 * w ^ K * B) := by
          calc
            _ ≤ 8 * (2 * R) * (2 * w ^ K) * B := by gcongr
            _ = _ := by ring
        _ ≤ _ := by
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hbud hRpos.le
    · intro q hq hW
      have hqcop := (hcop p hp u hu).2 q hq
      rcases hpar q hq hqcop.1 with hpa | ⟨s, hs, hline⟩
      · rcases hchild q hq (hqcop.1.mul_right hqcop.2.1) with hch | ⟨s, hs, hline⟩
        · have hpq : 0 < (p : ℝ) * q := mul_pos hpr (by exact_mod_cast Nat.pos_of_ne_zero (hspec q hq).1.ne_zero)
          have heq₁ : ((Y : ℝ) / ((q : ℝ) * p)) * density Qs = μ / ((p : ℝ) * q) := by dsimp [μ, density]; ring
          have heq₂ : ((Y : ℝ) / ((q : ℝ) * (p * u : ℕ))) * density Qs = μ / ((p : ℝ) * q * u) := by
            push_cast; dsimp [μ, density]; ring
          have hrel : (μ / ((p : ℝ) * q)) / u = μ / ((p : ℝ) * q * u) := by rw [div_div]
          rw [heq₁] at hpa
          rw [heq₂] at hch
          have hpa' : |(cnt (p * q) : ℝ) / u - μ / ((p : ℝ) * q * u)| ≤
              5 * e * (μ / ((p : ℝ) * q * u)) := by
            rw [← hrel, ← sub_div, abs_div, abs_of_pos hupos, ← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ hupos.le
            simpa [cnt, sieveCount, mul_comm q p] using hpa
          have hch' : |(cnt (p * q * u) : ℝ) - μ / ((p : ℝ) * q * u)| ≤
              5 * e * (μ / ((p : ℝ) * q * u)) := by
            simpa only [sieveCount, cnt, show q * (p * u) = p * q * u by ring] using hch
          have h := abs_sub_le (cnt (p * q * u) : ℝ) (μ / ((p : ℝ) * q * u)) ((cnt (p * q) : ℝ) / u)
          rw [abs_sub_comm (μ / ((p : ℝ) * q * u))] at h
          have hbudget := mul_le_mul_of_nonneg_right heδ
            (div_nonneg (mul_nonneg (Nat.cast_nonneg Y) hv.le) (mul_nonneg hpq.le hupos.le))
          exfalso
          apply (not_lt_of_ge ?_) hW.2
          calc
            _ ≤ _ := h
            _ ≤ 5 * e * (μ / ((p : ℝ) * q * u)) + 5 * e * (μ / ((p : ℝ) * q * u)) :=
              add_le_add hch' hpa'
            _ = (10 * e) * (μ / ((p : ℝ) * q * u)) := by ring
            _ ≤ _ := hbudget
        · exact ⟨s, mem_union_right _ hs, hline⟩
      · exact ⟨s, mem_union_left _ hs, hline⟩
  classical
  let T : ℕ → Finset ℤ := fun p => if hp : p ∈ P then (hor p hp).choose else ∅
  have hT p (hp : p ∈ P) := (hor p hp).choose_spec
  refine ⟨T, D, hDC, hZpow.trans hDcard, ?_, ?_⟩
  · calc
      _ ≤ ∑ p ∈ P, R / L ^ 6 := sum_le_sum fun p hp => by simpa [T, hp] using (hT p hp).1
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_assoc]
  · intro q hq
    refine (hDrich q hq).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro p hp
    obtain ⟨hpP, hw⟩ := (@Finset.mem_filter ℕ (fun j => W j q u)
      (fun j => Classical.propDecidable (W j q u)) P p).mp hp
    refine mem_filter.mpr ⟨hpP, hw.1, ?_⟩
    simpa [T, hpP] using (hT p hpP).2 q (hDC hq) hw

end Erdos687H4

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  Erdos687H4.proveH4
