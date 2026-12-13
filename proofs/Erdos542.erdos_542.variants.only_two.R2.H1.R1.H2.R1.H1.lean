import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1

/-! Average two harmonic tails, charging each omitted multiple at least 1/n. -/

open Finset Real

private def tailSet (a n p : ℕ) := (Ioc a n).filter (fun x => ¬ p ∣ x)

private theorem tail_bound (a n p : ℕ) (ha : 0 < a) (han : a ≤ n) (hp : 0 < p) :
    (∑ x ∈ tailSet a n p, (1 : ℝ) / x) + ((n / p - a / p : ℕ) : ℝ) / n ≤
      log (n / (a : ℝ)) := by
  have hn := ha.trans_le han
  have sub : (Ioc (a / p) (n / p)).image (fun i => i * p) ⊆
      (Ioc a n).filter (fun x => p ∣ x) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨h, g⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_lt_iff_lt_mul hp |>.mp h,
      (Nat.le_div_iff_mul_le hp).mp g⟩, dvd_mul_left _ _⟩
  have lower : ((n / p - a / p : ℕ) : ℝ) / n ≤
      ∑ x ∈ (Ioc a n).filter (fun x => p ∣ x), (1 : ℝ) / x := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (1 : ℝ) / x)
      sub (by intros; positivity))
    rw [sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_right hp h)]
    calc
      _ = ∑ _i ∈ Ioc (a / p) (n / p), (1 : ℝ) / n := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have h := mem_Ioc.mp hi
        have hi' : 0 < i := Nat.zero_lt_of_lt h.1
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (Nat.le_div_iff_mul_le hp).mp h.2)
  apply le_trans (add_le_add le_rfl lower)
  unfold tailSet
  rw [add_comm, sum_filter_add_sum_filter_not, log_div (by positivity) (by positivity),
    ← sum_Ico_sub (fun i : ℕ => log i) han]
  have shift : Ioc a n = Ico (a + 1) (n + 1) := by ext; simp
  rw [shift, ← sum_Ico_add]
  apply sum_le_sum
  intro i hi
  have h := ha.trans_le (mem_Ico.mp hi).1
  have l := one_sub_inv_le_log_of_pos (show 0 < ((i + 1 : ℕ) : ℝ) / i by positivity)
  rw [log_div (by positivity) (by positivity), inv_div] at l
  rw [Nat.add_comm 1]
  apply le_trans _ l
  push_cast
  field_simp
  linarith

private theorem log_bound : log (25 / 8 * (49 / 24)) ≤ 232 / 125 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1.H1 := by
  intro n p hp h7 hs _
  have hn : 49 ≤ n := by nlinarith
  let A := tailSet (n / 3) n p
  let B := tailSet (n / 2) n p
  let D := A \ B
  have sub : B ⊆ A := by
    intro x hx
    simp only [A, B, tailSet, mem_filter, mem_Ioc] at *
    exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
  have dm (x : ℕ) : x ∈ D ↔ n < 3 * x ∧ 2 * x ≤ n ∧ ¬ p ∣ x := by
    simp only [D, A, B, tailSet, mem_sdiff, mem_filter, mem_Ioc]
    by_cases h : p ∣ x <;> simp [h] <;> omega
  have odd (x : ℕ) : ¬ p ∣ 2 * x ↔ ¬ p ∣ x := by
    rw [hp.dvd_mul]
    have h : ¬ p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    simp [h]
  have ds : D.image (fun x => 2 * x) ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have h := (dm x).mp hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h.2.1⟩, (odd x).mpr h.2.2⟩
  have eq : (Icc 1 n).filter
      (fun m => n < 3 * m ∧ ¬ p ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n)) =
      A \ D.image (fun x => 2 * x) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_sdiff, A, tailSet, mem_Ioc, mem_image, dm]
    constructor
    · rintro ⟨hi, h, g, e⟩
      refine ⟨⟨⟨by omega, hi.2⟩, g⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      omega
    · rintro ⟨⟨hi, g⟩, e⟩
      refine ⟨⟨by omega, hi.2⟩, by omega, g, ?_⟩
      rintro ⟨x, rfl⟩
      by_contra h
      exact e ⟨x, ⟨by omega, hi.2, (odd x).mp g⟩, rfl⟩
  rw [eq]
  have dbl : (∑ x ∈ D.image (fun x => (2 * x : ℕ)), (1 : ℝ) / x) =
      (∑ x ∈ D, (1 : ℝ) / x) / 2 := by
    rw [sum_image (fun i _ j _ h => by omega), Finset.sum_div]
    apply sum_congr rfl
    intro x _
    push_cast
    simp [div_eq_mul_inv, mul_comm]
  have hA := sum_sdiff (f := fun x : ℕ => (1 : ℝ) / x) ds
  rw [dbl] at hA
  have hB : (∑ x ∈ D, (1 : ℝ) / x) + (∑ x ∈ B, (1 : ℝ) / x) =
      ∑ x ∈ A, (1 : ℝ) / x := sum_sdiff sub
  have pos : 0 < n := by omega
  have pa : 0 < n / 3 := by omega
  have pb : 0 < n / 2 := by omega
  have la := tail_bound (n / 3) n p pa (by omega) hp.pos
  have lb := tail_bound (n / 2) n p pb (by omega) hp.pos
  have logs : log ((n : ℝ) / ↑(n / 3 : ℕ)) + log ((n : ℝ) / ↑(n / 2 : ℕ)) ≤
      232 / 125 := by
    rw [← log_mul (by positivity) (by positivity)]
    apply le_trans _ log_bound
    apply Real.log_le_log (by positivity)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show n * 8 ≤ 25 * (n / 3) by omega)
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show n * 24 ≤ 49 * (n / 2) by omega)
  have count : 1 / (p : ℝ) ≤ ((n / p - n / 3 / p : ℕ) : ℝ) / n +
      ((n / p - n / 2 / p : ℕ) : ℝ) / n := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have q : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr hs
    have r := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (n / p))
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul n 2, Nat.mul_comm 3 p,
      Nat.mul_comm 2 p, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact_mod_cast r.le.trans (Nat.mul_le_mul_right p
      (show n / p + 1 ≤ n / p - n / p / 3 + (n / p - n / p / 2) by omega))
  have small : 1 / (p : ℝ) ≤ 1 / 7 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h7)
  dsimp [A, B] at hA hB ⊢
  linarith only [hA, hB, la, lb, logs, count, small]
