import OMAReductions.R_oeis_a177800_R1_H1_R1
-- Step oeis-a177800.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a177800.R1.H1.R1
-- Credit: @lennyRug
-- Unweighting by partial summation. With A(i) the von Mangoldt-weighted partial sums and
-- w(i) = 1 / log (max i 2), summation by parts bounds the sum of w(i) Λ(i) f(i) by sup|A| / log 2.
-- That sum is the sum of f over primes plus terms of norm at most 1 at the proper prime powers,
-- of which there are at most (sqrt X + 1)(log₂ X + 1). If η ≥ 1 the hypothesis is contradictory,
-- because it forces log p ≤ 2C for every prime p ≥ 3.

open Finset ArithmeticFunction

namespace OMA.A177800Unweight

noncomputable def f (β : ℝ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (Nat.digits 2 n).sum) * Complex.exp (2 * Real.pi * Complex.I * β * n)

lemma norm_f (β : ℝ) (n : ℕ) : ‖f β n‖ = 1 := by
  unfold f
  have h : (2 * Real.pi * Complex.I * β * n : ℂ)
      = ((2 * Real.pi * β * n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, h,
    Complex.norm_exp_ofReal_mul_I]

noncomputable def gL (β : ℝ) (n : ℕ) : ℂ := ((vonMangoldt n : ℝ) : ℂ) * f β n

lemma norm_gL (β : ℝ) (n : ℕ) : ‖gL β n‖ = vonMangoldt n := by
  unfold gL
  rw [norm_mul, norm_f, mul_one, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]

lemma gL_zero (β : ℝ) : gL β 0 = 0 := by simp [gL]

lemma gL_one (β : ℝ) : gL β 1 = 0 := by simp [gL]

noncomputable def w (i : ℕ) : ℝ := 1 / Real.log ((max i 2 : ℕ) : ℝ)

lemma log_max_pos (i : ℕ) : 0 < Real.log ((max i 2 : ℕ) : ℝ) := by
  apply Real.log_pos
  have h2 : 2 ≤ max i 2 := le_max_right _ _
  exact_mod_cast (by omega : 1 < max i 2)

lemma w_pos (i : ℕ) : 0 < w i := one_div_pos.mpr (log_max_pos i)

lemma w_anti (i : ℕ) : w (i + 1) ≤ w i := by
  unfold w
  apply one_div_le_one_div_of_le (log_max_pos i)
  apply Real.log_le_log
  · have h2 : 2 ≤ max i 2 := le_max_right _ _
    exact_mod_cast (by omega : 0 < max i 2)
  · have h3 : max i 2 ≤ max (i + 1) 2 := max_le_max (Nat.le_succ i) le_rfl
    exact_mod_cast h3

lemma w_zero : w 0 = 1 / Real.log 2 := by
  unfold w
  have h2 : max 0 2 = 2 := by decide
  rw [h2]
  norm_num

lemma abel (β : ℝ) (X : ℕ) (B : ℝ)
    (hA : ∀ i, i ≤ X → ‖∑ n ∈ range (i + 1), gL β n‖ ≤ B) :
    ‖∑ i ∈ range (X + 1), w i • gL β i‖ ≤ B * (1 / Real.log 2) := by
  rw [Finset.sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  have h1 : ‖w X • ∑ n ∈ range (X + 1), gL β n‖ ≤ w X * B := by
    rw [norm_smul, Real.norm_of_nonneg (w_pos X).le]
    exact mul_le_mul_of_nonneg_left (hA X le_rfl) (w_pos X).le
  have h2 : ‖∑ i ∈ range X, (w (i + 1) - w i) • ∑ n ∈ range (i + 1), gL β n‖
      ≤ ∑ i ∈ range X, (w i - w (i + 1)) * B := by
    apply norm_sum_le_of_le
    intro i hi
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (w_anti i))]
    exact mul_le_mul_of_nonneg_left (hA i (le_of_lt (mem_range.mp hi)))
      (sub_nonneg.mpr (w_anti i))
  rw [← Finset.sum_mul, Finset.sum_range_sub', w_zero] at h2
  calc _ ≤ ‖w X • ∑ n ∈ range (X + 1), gL β n‖
        + ‖∑ i ∈ range X, (w (i + 1) - w i) • ∑ n ∈ range (i + 1), gL β n‖ := norm_sub_le _ _
    _ ≤ w X * B + (1 / Real.log 2 - w X) * B := add_le_add h1 h2
    _ = B * (1 / Real.log 2) := by ring

open Classical in
lemma card_pp (X : ℕ) :
    ((range (X + 1)).filter (fun i => ¬ i.Prime ∧ IsPrimePow i)).card
      ≤ (Nat.sqrt X + 1) * (Nat.log 2 X + 1) := by
  have hsub : (range (X + 1)).filter (fun i => ¬ i.Prime ∧ IsPrimePow i) ⊆
      ((range (Nat.sqrt X + 1)) ×ˢ (range (Nat.log 2 X + 1))).image
        (fun q : ℕ × ℕ => q.1 ^ q.2) := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    obtain ⟨hiX, hnp, hpp⟩ := hi
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff i).mp hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hlt | hge
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hnp
        exact absurd hp hnp
      · exact hge
    have hle : p ^ k ≤ X := by omega
    rw [mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    rw [mem_product, mem_range, mem_range]
    constructor
    · have h1 : p ^ 2 ≤ X := le_trans (Nat.pow_le_pow_right hp.pos hk2) hle
      have h2 := Nat.le_sqrt'.mpr h1
      show p < Nat.sqrt X + 1
      omega
    · have h1 : 2 ^ k ≤ X := le_trans (Nat.pow_le_pow_left hp.two_le k) hle
      have h2 := Nat.le_log_of_pow_le (by norm_num) h1
      show k < Nat.log 2 X + 1
      omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((range (Nat.sqrt X + 1)) ×ˢ (range (Nat.log 2 X + 1))).card := card_image_le
    _ = _ := by rw [card_product, card_range, card_range]

open Classical in
lemma split (β : ℝ) (X : ℕ) :
    ‖∑ p ∈ Nat.primesLE X, f β p‖ ≤ ‖∑ i ∈ range (X + 1), w i • gL β i‖
      + (((Nat.sqrt X + 1) * (Nat.log 2 X + 1) : ℕ) : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (range (X + 1)) Nat.Prime
    (fun i => w i • gL β i)
  have hprime : ∑ i ∈ (range (X + 1)).filter Nat.Prime, w i • gL β i
      = ∑ p ∈ Nat.primesLE X, f β p := by
    have hdef : Nat.primesLE X = (range (X + 1)).filter Nat.Prime := rfl
    rw [hdef]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (mem_filter.mp hp).2
    have h2 : max p 2 = p := max_eq_left hp'.two_le
    have hlog : Real.log (p : ℝ) ≠ 0 := by
      have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
      exact (Real.log_pos h1).ne'
    unfold w gL
    rw [h2, vonMangoldt_apply_prime hp', Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      one_div, inv_mul_cancel₀ hlog, Complex.ofReal_one, one_mul]
  have hnon : ‖∑ i ∈ (range (X + 1)).filter (fun i => ¬ i.Prime), w i • gL β i‖
      ≤ (((Nat.sqrt X + 1) * (Nat.log 2 X + 1) : ℕ) : ℝ) := by
    calc _ ≤ ∑ i ∈ (range (X + 1)).filter (fun i => ¬ i.Prime),
          (if IsPrimePow i then (1 : ℝ) else 0) := by
          apply norm_sum_le_of_le
          intro i hi
          rw [norm_smul, Real.norm_of_nonneg (w_pos i).le, norm_gL]
          split_ifs with hpp
          · have hi2 : 2 ≤ i := hpp.two_le
            have hm : max i 2 = i := max_eq_left hi2
            have hl : 0 < Real.log (i : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < i))
            unfold w
            rw [hm, one_div, inv_mul_le_iff₀ hl, mul_one]
            exact vonMangoldt_le_log
          · rw [vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
      _ = (((range (X + 1)).filter (fun i => ¬ i.Prime ∧ IsPrimePow i)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.filter_filter]
      _ ≤ _ := by exact_mod_cast card_pp X
  have heq : ∑ i ∈ (range (X + 1)).filter Nat.Prime, w i • gL β i
      = ∑ i ∈ range (X + 1), w i • gL β i
        - ∑ i ∈ (range (X + 1)).filter (fun i => ¬ i.Prime), w i • gL β i := by
    rw [← hsplit]; ring
  rw [← hprime, heq]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hnon)

lemma count_bound (ε : ℝ) (hε : 0 < ε) (X : ℕ) (hX : 2 ≤ X) :
    (((Nat.sqrt X + 1) * (Nat.log 2 X + 1) : ℕ) : ℝ)
      ≤ 2 * (2 / ε + 1) * (X : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hX0 : (0 : ℝ) < X := by linarith
  have hs : ((Nat.sqrt X : ℕ) : ℝ) + 1 ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((Nat.sqrt X : ℕ) : ℝ) ≤ Real.sqrt X := Real.nat_sqrt_le_real_sqrt
    have h2 : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
    rw [← Real.sqrt_eq_rpow]
    linarith
  have hl : ((Nat.log 2 X : ℕ) : ℝ) + 1 ≤ (2 / ε + 1) * (X : ℝ) ^ ε := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 X) ≤ X := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
      have h := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h
    have h3 : Real.log X ≤ (X : ℝ) ^ ε / ε := Real.log_le_rpow_div hX0.le hε
    have h4 : (1 : ℝ) ≤ (X : ℝ) ^ ε := Real.one_le_rpow hX1 hε.le
    have h5 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hn : (0 : ℝ) ≤ Nat.log 2 X := Nat.cast_nonneg _
    have h6 := mul_nonneg hn (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)
    have h7 : (2 / ε + 1) * (X : ℝ) ^ ε = 2 * ((X : ℝ) ^ ε / ε) + (X : ℝ) ^ ε := by ring
    rw [h7]
    linarith
  have hexp : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ ε = (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
    (Real.rpow_add hX0 _ _).symm
  have hXe : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hX0.le _
  calc (((Nat.sqrt X + 1) * (Nat.log 2 X + 1) : ℕ) : ℝ)
      = (((Nat.sqrt X : ℕ) : ℝ) + 1) * (((Nat.log 2 X : ℕ) : ℝ) + 1) := by push_cast; ring
    _ ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * ((2 / ε + 1) * (X : ℝ) ^ ε) :=
        mul_le_mul hs hl (by positivity) (by positivity)
    _ = 2 * (2 / ε + 1) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ ε) := by ring
    _ = _ := by rw [hexp]

end OMA.A177800Unweight

open OMA.A177800Unweight in
theorem OMA.solution : OMA.R_oeis_a177800_R1_H1_R1.H2 := by
  intro η C hη hC hΛ
  have hA : ∀ (β : ℝ) (i : ℕ), 2 ≤ i →
      ‖∑ n ∈ range (i + 1), gL β n‖ ≤ C * (i : ℝ) ^ (1 - η) := by
    intro β i hi
    have h0 := hΛ i β hi
    have heq1 : ∑ n ∈ Finset.Icc 1 i, (vonMangoldt n : ℝ) * ((-1 : ℂ) ^ (Nat.digits 2 n).sum)
          * Complex.exp (2 * Real.pi * Complex.I * β * n)
        = ∑ n ∈ Finset.Icc 1 i, gL β n :=
      Finset.sum_congr rfl (fun n _ => mul_assoc _ _ _)
    have heq2 : ∑ n ∈ Finset.Icc 1 i, gL β n = ∑ n ∈ range (i + 1), gL β n := by
      apply Finset.sum_subset
      · intro n hn
        rw [mem_Icc] at hn
        rw [mem_range]
        omega
      · intro n hn hn'
        rw [mem_range] at hn
        rw [mem_Icc] at hn'
        have hn0 : n = 0 := by omega
        subst hn0
        exact gL_zero β
    rw [heq1, heq2] at h0
    exact h0
  rcases lt_or_ge η 1 with hη1 | hη1
  · have hε : 0 < (1 - η) / 2 := by linarith
    refine ⟨2 * C + 2 * (2 / ((1 - η) / 2) + 1),
      add_pos (by positivity) (mul_pos two_pos (add_pos (div_pos two_pos hε) one_pos)), ?_⟩
    intro X β hX
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hX0 : (0 : ℝ) ≤ X := by linarith
    have hB : ∀ i, i ≤ X → ‖∑ n ∈ range (i + 1), gL β n‖ ≤ C * (X : ℝ) ^ (1 - η) := by
      intro i hi
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · have hz : ∑ n ∈ range (i + 1), gL β n = 0 := by
          apply Finset.sum_eq_zero
          intro n hn
          rw [mem_range] at hn
          have hcases : n = 0 ∨ n = 1 := by omega
          rcases hcases with rfl | rfl
          · exact gL_zero β
          · exact gL_one β
        rw [hz, norm_zero]
        exact mul_nonneg hC.le (Real.rpow_nonneg hX0 _)
      · refine (hA β i h2).trans ?_
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi) (by linarith)
    have hab := abel β X _ hB
    have hsp := split β X
    have hcb := count_bound ((1 - η) / 2) hε X hX
    have hexp : (1 / 2 : ℝ) + (1 - η) / 2 = 1 - η / 2 := by ring
    rw [hexp] at hcb
    have hlog2 : 1 / Real.log 2 ≤ 2 := by
      have h5 := Real.log_two_gt_d9
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hpow : (X : ℝ) ^ (1 - η) ≤ (X : ℝ) ^ (1 - η / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h1 : C * (X : ℝ) ^ (1 - η) * (1 / Real.log 2) ≤ 2 * C * (X : ℝ) ^ (1 - η / 2) := by
      calc C * (X : ℝ) ^ (1 - η) * (1 / Real.log 2)
          ≤ C * (X : ℝ) ^ (1 - η / 2) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hlog2
              (one_div_pos.mpr (Real.log_pos one_lt_two)).le
              (mul_nonneg hC.le (Real.rpow_nonneg hX0 _))
        _ = _ := by ring
    show ‖∑ p ∈ Nat.primesLE X, f β p‖ ≤ _
    calc ‖∑ p ∈ Nat.primesLE X, f β p‖
        ≤ ‖∑ i ∈ range (X + 1), w i • gL β i‖
          + (((Nat.sqrt X + 1) * (Nat.log 2 X + 1) : ℕ) : ℝ) := hsp
      _ ≤ 2 * C * (X : ℝ) ^ (1 - η / 2)
          + 2 * (2 / ((1 - η) / 2) + 1) * (X : ℝ) ^ (1 - η / 2) :=
          add_le_add (hab.trans h1) hcb
      _ = _ := by ring
  · exfalso
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈Real.exp (2 * C + 1)⌉₊ + 3)
    have hbound : ∀ i : ℕ, 2 ≤ i → ‖∑ n ∈ range (i + 1), gL 0 n‖ ≤ C := by
      intro i hi
      refine (hA 0 i hi).trans ?_
      have hle : (i : ℝ) ^ (1 - η) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ i))
          (by linarith)
      have hm := mul_le_mul_of_nonneg_left hle hC.le
      rw [mul_one] at hm
      exact hm
    have e1 := hbound p (by omega)
    have e2 := hbound (p - 1) (by omega)
    have hpp : p - 1 + 1 = p := by omega
    rw [hpp] at e2
    rw [Finset.sum_range_succ] at e1
    have hnorm : ‖gL 0 p‖ ≤ 2 * C := by
      have hd : gL 0 p = (∑ n ∈ range p, gL 0 n + gL 0 p) - ∑ n ∈ range p, gL 0 n := by ring
      rw [hd]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [norm_gL, vonMangoldt_apply_prime hp] at hnorm
    have hexp : Real.exp (2 * C + 1) ≤ p := by
      have h1 := Nat.le_ceil (Real.exp (2 * C + 1))
      have h2 : ((⌈Real.exp (2 * C + 1)⌉₊ : ℕ) : ℝ) ≤ p := by
        exact_mod_cast (by omega : ⌈Real.exp (2 * C + 1)⌉₊ ≤ p)
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    linarith
