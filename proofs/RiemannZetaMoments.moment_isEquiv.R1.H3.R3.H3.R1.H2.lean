import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H3_R1

-- Step RiemannZetaMoments.moment_isEquiv.R1.H3.R3.H3.R1.H2: hypothesis H2 of reduction RiemannZetaMoments.moment_isEquiv.R1.H3.R3.H3.R1
-- Credit: @cenyejinxi
-- H2 := ∀ (Q : ℕ → ℝ) (c : ℝ), Tendsto Q atTop (𝓝 c) →     ∀ d : ℕ, 2 ≤ d → ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,       (log ((j:ℝ)+1) - log j) * (Q j - Q (j/d))) atTop (𝓝 L)

namespace OMA.RZMH2

section

open Finset Real Filter Topology

theorem tele (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (log ((j:ℝ) + 1) - log j) = log b - log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ih]
    push_cast
    ring

theorem w_nonneg (j : ℕ) : 0 ≤ log ((j:ℝ) + 1) - log j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · have hj : (0:ℝ) < j := by exact_mod_cast h
    have := Real.log_le_log hj (show (j:ℝ) ≤ (j:ℝ) + 1 by linarith)
    linarith

theorem block (d i : ℕ) (hd : 0 < d) (hi : 0 < i) :
    ∑ j ∈ Ico (d * i) (d * i + d), (log ((j:ℝ) + 1) - log j) = log ((i:ℝ) + 1) - log i := by
  rw [tele _ _ (Nat.le_add_right _ _)]
  have h1 : ((d * i + d : ℕ) : ℝ) = (d : ℝ) * ((i : ℝ) + 1) := by push_cast; ring
  have h2 : ((d * i : ℕ) : ℝ) = (d : ℝ) * (i : ℝ) := by push_cast; ring
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [h1, h2, Real.log_mul hd' hi1, Real.log_mul hd' hi']
  ring

theorem const_block (Q : ℕ → ℝ) (d N n : ℕ) (hlo : d * N ≤ n) (hhi : n ≤ d * N + d) :
    ∑ j ∈ Ico (d * N) n, (log ((j:ℝ) + 1) - log j) * Q (j / d) =
      (log (n:ℝ) - log ((d * N : ℕ) : ℝ)) * Q N := by
  have hc : ∀ j ∈ Ico (d * N) n, (log ((j:ℝ) + 1) - log j) * Q (j / d) =
      (log ((j:ℝ) + 1) - log j) * Q N := by
    intro j hj
    rw [mem_Ico] at hj
    congr 2
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact hj.1
    · rw [add_mul, one_mul, mul_comm]; omega
  rw [sum_congr rfl hc, ← sum_mul, tele _ _ hlo]

theorem gsum (Q : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (N : ℕ) (hN : 16 ≤ N) :
    ∑ j ∈ Ico (d * 16) (d * N), (log ((j:ℝ) + 1) - log j) * Q (j / d) =
      ∑ i ∈ Ico 16 N, (log ((i:ℝ) + 1) - log i) * Q i := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hle : d * 16 ≤ d * N := Nat.mul_le_mul_left d hN
    rw [show d * (N + 1) = d * N + d by ring, ← sum_Ico_consecutive _ hle (Nat.le_add_right _ _), ih,
      sum_Ico_succ_top hN, const_block Q d N (d * N + d) (Nat.le_add_right _ _) le_rfl]
    congr 1
    have h := block d N hd (by omega)
    rw [tele _ _ (Nat.le_add_right _ _)] at h
    rw [h]

theorem key (Q : ℕ → ℝ) (c : ℝ) (d : ℕ) (hd0 : 0 < d) (n N : ℕ) (hN16 : 16 ≤ N)
    (hlo : d * N ≤ n) (hhi : n < d * N + d) :
    ∑ j ∈ Finset.Ico 16 n, (log ((j:ℝ)+1) - log j) * (Q j - Q (j/d)) -
        (c * log d - ∑ j ∈ Ico 16 (d * 16), (log ((j:ℝ) + 1) - log j) * Q (j / d)) =
      ∑ j ∈ Ico N n, (log ((j:ℝ)+1) - log j) * (Q j - c) +
        (c - Q N) * (log (n:ℝ) - log d - log N) := by
  have hNn : N ≤ n := le_trans (Nat.le_mul_of_pos_left N hd0) hlo
  have h16d : 16 ≤ d * 16 := Nat.le_mul_of_pos_left 16 hd0
  have hd16N : d * 16 ≤ d * N := Nat.mul_le_mul_left d hN16
  have hsplit1 : ∑ j ∈ Ico 16 n, (log ((j:ℝ)+1) - log j) * Q j =
      ∑ j ∈ Ico 16 N, (log ((j:ℝ)+1) - log j) * Q j +
        ∑ j ∈ Ico N n, (log ((j:ℝ)+1) - log j) * Q j :=
    (sum_Ico_consecutive _ hN16 hNn).symm
  have hsplit2 : ∑ j ∈ Ico 16 n, (log ((j:ℝ)+1) - log j) * Q (j / d) =
      ∑ j ∈ Ico 16 (d * 16), (log ((j:ℝ)+1) - log j) * Q (j / d) +
        ∑ j ∈ Ico (d * 16) (d * N), (log ((j:ℝ)+1) - log j) * Q (j / d) +
        ∑ j ∈ Ico (d * N) n, (log ((j:ℝ)+1) - log j) * Q (j / d) := by
    rw [sum_Ico_consecutive _ h16d hd16N, sum_Ico_consecutive _ (h16d.trans hd16N) hlo]
  rw [gsum Q d hd0 N hN16, const_block Q d N n hlo hhi.le] at hsplit2
  have hsum : ∑ j ∈ Ico 16 n, (log ((j:ℝ)+1) - log j) * (Q j - Q (j/d)) =
      ∑ j ∈ Ico 16 n, (log ((j:ℝ)+1) - log j) * Q j -
        ∑ j ∈ Ico 16 n, (log ((j:ℝ)+1) - log j) * Q (j / d) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hsum2 : ∑ j ∈ Ico N n, (log ((j:ℝ)+1) - log j) * (Q j - c) =
      ∑ j ∈ Ico N n, (log ((j:ℝ)+1) - log j) * Q j - (log (n:ℝ) - log N) * c := by
    rw [← tele N n hNn, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact this.ne'
  have hd0' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hlogdN : log ((d * N : ℕ) : ℝ) = log d + log N := by
    push_cast
    exact Real.log_mul hd0' hN0
  rw [hsum, hsplit1, hsplit2, hsum2, hlogdN]
  ring

theorem main (Q : ℕ → ℝ) (c : ℝ) (hQ : Tendsto Q atTop (𝓝 c)) (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1) - log j) * (Q j - Q (j/d))) atTop
      (𝓝 (c * log d - ∑ j ∈ Ico 16 (d * 16), (log ((j:ℝ) + 1) - log j) * Q (j / d))) := by
  have hd0 : 0 < d := by omega
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  have hlogd : 0 < log (d:ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hKpos : 0 < log (2:ℝ) + log d := by linarith
  have hK0 : log (2:ℝ) + log d ≠ 0 := hKpos.ne'
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (4 * (log (2:ℝ) + log d)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact div_pos hε (by linarith)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hQ δ hδ
  refine ⟨d * (N0 + 16), fun n hn => ?_⟩
  have hN : N0 + 16 ≤ n / d := (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hn)
  have hlo : d * (n / d) ≤ n := Nat.mul_div_le n d
  have hhi : n < d * (n / d) + d := by
    have := Nat.lt_mul_div_succ n hd0
    rw [mul_add, mul_one] at this
    exact this
  generalize n / d = N at hN hlo hhi
  rw [Real.dist_eq, key Q c d hd0 n N (by omega) hlo hhi]
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnR1 : (d:ℝ) * N ≤ n := by exact_mod_cast hlo
  have hdN : d ≤ d * N := Nat.le_mul_of_pos_right d (by omega)
  have hnR2 : (n:ℝ) ≤ 2 * d * N := by
    have h1 : n ≤ 2 * d * N := by linarith
    exact_mod_cast h1
  have hlogn1 : log d + log N ≤ log n := by
    rw [← Real.log_mul hdpos.ne' hNpos.ne']
    exact Real.log_le_log (mul_pos hdpos hNpos) hnR1
  have hlogn2 : log n ≤ log 2 + log d + log N := by
    rw [← Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) hdpos.ne',
      ← Real.log_mul (mul_pos two_pos hdpos).ne' hNpos.ne']
    exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hnR2
  have hNn : N ≤ n := le_trans (Nat.le_mul_of_pos_left N hd0) hlo
  have hA : |∑ j ∈ Ico N n, (log ((j:ℝ)+1) - log j) * (Q j - c)| ≤ δ * (log n - log N) := by
    rw [← tele N n hNn, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul, abs_of_nonneg (w_nonneg j), mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ (w_nonneg j)
    have := hN0 j (by rw [mem_Ico] at hj; omega)
    rw [Real.dist_eq] at this
    exact this.le
  have hB : |(c - Q N) * (log (n:ℝ) - log d - log N)| ≤ δ * (log 2 + log d) := by
    rw [abs_mul]
    have h1 : |c - Q N| ≤ δ := by
      have := hN0 N (by omega)
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this.le
    have h2 : |log (n:ℝ) - log d - log N| ≤ log 2 + log d := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul h1 h2 (abs_nonneg _) hδ.le
  have hC : δ * (log n - log N) ≤ δ * (log 2 + log d) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hE : δ * (log 2 + log d) = ε / 4 := by
    rw [hδdef]; field_simp
  calc |∑ j ∈ Ico N n, (log ((j:ℝ)+1) - log j) * (Q j - c) +
        (c - Q N) * (log (n:ℝ) - log d - log N)|
      ≤ |∑ j ∈ Ico N n, (log ((j:ℝ)+1) - log j) * (Q j - c)| +
        |(c - Q N) * (log (n:ℝ) - log d - log N)| := abs_add_le _ _
    _ ≤ δ * (log 2 + log d) + δ * (log 2 + log d) := by linarith
    _ < ε := by linarith

end

end OMA.RZMH2

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H3_R1.H2 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H3_R1.H2
  intro Q c hQ d hd
  exact ⟨_, OMA.RZMH2.main Q c hQ d hd⟩
