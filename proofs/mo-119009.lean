import OMAStatements.S_mo_119009
import Mathlib
-- Credit: @pankajarm

open PowerSeries Finset

theorem oma_x109w4_split (F : ℕ → ℝ) (m : ℕ) :
    ∑ a ∈ range (2 * m + 1), F a =
      ∑ i ∈ range (m + 1), F (2 * i) + ∑ i ∈ range m, F (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => F (2 * i)), sum_range_succ (fun i => F (2 * i + 1))]
    rw [sum_range_succ (fun i => F (2 * i)) (m + 1), sum_range_succ (fun i => F (2 * i)) m, show 2 * (m + 1) = 2 * m + 2 by ring]
    ring

theorem oma_x109w4_coef (r : PowerSeries ℝ) (e : ℕ → ℝ)
    (hodd : ∀ j, ¬ Even j → coeff j r = 0) (hev : ∀ j, coeff (2 * j) r = e j) (m : ℕ) :
    coeff (m + m) (d⁄dX ℝ r * d⁄dX ℝ r + r * r) =
      ∑ i ∈ range m, e (i + 1) * (2 * (i : ℝ) + 2) * (e (m - i) * (2 * ((m - i : ℕ) : ℝ))) +
      ∑ i ∈ range (m + 1), e i * e (m - i) := by
  rw [map_add, coeff_mul, coeff_mul]
  simp only [coeff_derivative]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (m + m).succ = 2 * m + 1 by omega, oma_x109w4_split, oma_x109w4_split]
  have hz1 : ∑ i ∈ range (m + 1), coeff (2 * i + 1) r * ((2 * i : ℕ) + 1 : ℝ) *
      (coeff (m + m - 2 * i + 1) r * (((m + m - 2 * i : ℕ) : ℝ) + 1)) = 0 := by
    apply sum_eq_zero; intro i _
    rw [hodd (2 * i + 1) (by rintro ⟨l, hl⟩; omega)]; ring
  have hz2 : ∑ i ∈ range m, coeff (2 * i + 1) r * coeff (m + m - (2 * i + 1)) r = 0 := by
    apply sum_eq_zero; intro i _
    rw [hodd (2 * i + 1) (by rintro ⟨l, hl⟩; omega)]; ring
  dsimp only
  rw [hz1, hz2, zero_add, add_zero]
  congr 1
  · apply sum_congr rfl; intro i hi
    rw [mem_range] at hi
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hev,
      show m + m - (2 * i + 1) + 1 = 2 * (m - i) by omega, hev]
    have : ((m + m - (2 * i + 1) : ℕ) : ℝ) + 1 = 2 * ((m - i : ℕ) : ℝ) := by
      rw [show m + m - (2 * i + 1) = 2 * (m - i) - 1 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [this]; push_cast; ring
  · apply sum_congr rfl; intro i hi
    rw [mem_range] at hi
    rw [hev, show m + m - 2 * i = 2 * (m - i) by omega, hev]

theorem oma_x109w4_kzero (R : ℕ → ℝ) (h2 : R 2 = 0) (h4 : R 4 = 0)
    (hrec : ∀ n : ℕ, 3 ≤ n →
      R (2 * n) = -R (2 * n - 2) / (8 * n) - 1 / (4 * 0 * n) *
        ∑ i ∈ Finset.Icc 1 (n - 2),
          (R (2 * i) + 4 * (i + 1) * (n - i) * R (2 * i + 2)) * R (2 * n - 2 * i)) :
    ∀ n, 1 ≤ n → R (2 * n) = 0 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simpa using h2
      · simpa using h4
    · rw [hrec (n + 1) (by omega), show 2 * (n + 1) - 2 = 2 * n by omega, ih (by omega)]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_119009.main := by
  intro k R hR2 hR4 hrec r hr
  have hodd : ∀ j, ¬ Even j → coeff j r = 0 := by
    intro j h; rw [hr]; simp [h]
  set e : ℕ → ℝ := fun j => if 1 ≤ j then R (2 * j) else 0 with he
  have hev : ∀ j, coeff (2 * j) r = e j := by
    intro j; rw [hr]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp [he]
    · rw [if_pos ⟨even_two_mul j, by omega⟩]; simp [he, show 1 ≤ j by omega]
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply]; simpa [he] using hev 0
  ext N
  rw [pow_two, pow_two, coeff_C_mul, coeff_X_pow]
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    rw [oma_x109w4_coef r e hodd hev m]
    rcases eq_or_ne k 0 with rfl | hk
    · have hz := oma_x109w4_kzero R (by simpa using hR2) (by simpa using hR4) hrec
      have he0 : ∀ j, e j = 0 := by
        intro j; simp only [he]; split_ifs with h
        · exact hz j h
        · rfl
      simp [he0]
    have e0 : e 0 = 0 := by simp [he]
    have e1 : e 1 = k / 2 := by simp [he, hR2]
    have e2 : e 2 = -k / 32 := by simp [he, hR4]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h | h | h | h
    · subst h; simp [e0]
    · subst h; simp [sum_range_succ, e0, e1]; ring
    · subst h; simp [sum_range_succ, e0, e1, e2]; ring
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    rw [if_neg (by omega), mul_zero]
    have hr := hrec (n + 3) (by omega)
    rw [show Icc 1 (n + 3 - 2) = Ico 1 (n + 2) by ext x; simp; omega, sum_Ico_eq_sum_range,
      show n + 2 - 1 = n + 1 by omega, show 2 * (n + 3) - 2 = 2 * (n + 2) by omega] at hr
    set T := ∑ j ∈ range (n + 1), (R (2 * (1 + j)) + 4 * (((1 + j : ℕ) : ℝ) + 1) *
      (((n + 3 : ℕ) : ℝ) - ((1 + j : ℕ) : ℝ)) * R (2 * (1 + j) + 2)) * R (2 * (n + 3) - 2 * (1 + j))
      with hT
    rw [sum_range_succ', sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ']
    have hmid : ∑ j ∈ range (n + 1), e (j + 1 + 1) * (2 * ((j + 1 : ℕ) : ℝ) + 2) *
        (e (n + 3 - (j + 1)) * (2 * ((n + 3 - (j + 1) : ℕ) : ℝ))) +
        ∑ j ∈ range (n + 1), e (j + 1) * e (n + 3 - (j + 1)) = T := by
      rw [hT, ← sum_add_distrib]
      apply sum_congr rfl; intro j hj
      rw [mem_range] at hj
      have q1 : n + 3 - (j + 1) = n + 2 - j := by omega
      have q2 : 2 * (n + 3) - 2 * (1 + j) = 2 * (n + 2 - j) := by omega
      have q3 : 2 * (1 + j) + 2 = 2 * (j + 1 + 1) := by ring
      have q4 : 1 + j = j + 1 := by ring
      have q5 : ((n + 2 - j : ℕ) : ℝ) = (n : ℝ) + 2 - j := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [q1, q2, q3, q4, q5]
      simp only [he, if_pos (show 1 ≤ j + 1 + 1 by omega), if_pos (show 1 ≤ j + 1 by omega),
        if_pos (show 1 ≤ n + 2 - j by omega)]
      push_cast; ring
    have e3 : e (n + 3) = R (2 * (n + 3)) := by simp [he]
    have e4 : e (n + 2) = R (2 * (n + 2)) := by simp [he]
    rw [sum_range_succ, sum_range_succ] at hmid
    rw [sum_range_succ (fun k => e (k + 1) * e (n + 3 - (k + 1))) (n + 1)]
    have hr' : 4 * k * (n + 3) * R (2 * (n + 3)) = -k * R (2 * (n + 2)) / 2 - T := by
      rw [hr]; push_cast; field_simp; ring
    rw [sum_range_succ (fun k => e (k + 1) * e (n + 3 - (k + 1))) n]
    have q1 : n + 3 - (n + 1) = 2 := by omega
    have q2 : n + 3 - (n + 1 + 1) = 1 := by omega
    have q3 : n + 1 + 1 + 1 = n + 3 := by omega
    have q4 : n + 1 + 1 = n + 2 := by omega
    have q5 : n + 3 - (n + 3) = 0 := by omega
    rw [q1, q2, q3, q4, q5, Nat.sub_zero, zero_add, e0, e1, e3, e4] at ⊢
    rw [q1, q4, e4] at hmid
    push_cast at hmid ⊢
    linear_combination hr' + hmid
  · subst hm
    rw [if_neg (by omega), mul_zero, map_add, coeff_mul, coeff_mul]
    simp only [coeff_derivative]
    rw [sum_eq_zero, sum_eq_zero, add_zero]
    · intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.even_or_odd p.1 with ⟨l, hl⟩ | ⟨l, hl⟩
      · rw [hodd p.2 (by rintro ⟨l', hl'⟩; omega)]; ring
      · rw [hodd p.1 (by rintro ⟨l', hl'⟩; omega)]; ring
    · intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.even_or_odd p.1 with ⟨l, hl⟩ | ⟨l, hl⟩
      · rw [hodd (p.1 + 1) (by rintro ⟨l', hl'⟩; omega)]; ring
      · rw [hodd (p.2 + 1) (by rintro ⟨l', hl'⟩; omega)]; ring
