import OMAReductions.R_oeis_a263171_R1
import Mathlib.Tactic

private lemma count_between_zero (a b : ℕ) (hab : a < b)
    (hnone : ∀ m, a < m → m < b → ¬ m.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime (a + 1) := by
  have haux : ∀ k, a + 1 + k ≤ b → Nat.count Nat.Prime (a + 1 + k) = Nat.count Nat.Prime (a + 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, Nat.count_succ, ih (by omega)]
      have hnp : ¬ (a + 1 + k).Prime := hnone (a + 1 + k) (by omega) (by omega)
      simp [hnp]
  have := haux (b - (a + 1)) (by omega)
  rwa [show a + 1 + (b - (a + 1)) = b by omega] at this

private lemma quad_ok (n p0 p1 p2 p3 : ℕ)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hgt2 : 2 < p0) (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hgap : p2 - p1 = 2 * n) (heq : p1 - p0 = p3 - p2)
    (hn1 : ∀ m, p0 < m → m < p1 → ¬ m.Prime)
    (hn2 : ∀ m, p1 < m → m < p2 → ¬ m.Prime)
    (hn3 : ∀ m, p2 < m → m < p3 → ¬ m.Prime) :
    ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime (i + 2) - Nat.nth Nat.Prime (i + 1) = 2 * n ∧
      Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i = Nat.nth Nat.Prime (i + 3) - Nat.nth Nat.Prime (i + 2) := by
  let i := Nat.count Nat.Prime p0
  have hi1 : 1 ≤ i := by
    have : Nat.count Nat.Prime 3 ≤ Nat.count Nat.Prime p0 := Nat.count_monotone Nat.Prime (by omega)
    have h3 : Nat.count Nat.Prime 3 = 1 := by decide
    omega
  have h_p0 : Nat.nth Nat.Prime i = p0 := Nat.nth_count hp0
  have hc1 : Nat.count Nat.Prime p1 = i + 1 := by
    rw [count_between_zero p0 p1 h01 hn1, Nat.count_succ]; simp [i, hp0]
  have h_p1 : Nat.nth Nat.Prime (i + 1) = p1 := by rw [← hc1]; exact Nat.nth_count hp1
  have hc2 : Nat.count Nat.Prime p2 = i + 2 := by
    rw [count_between_zero p1 p2 h12 hn2, Nat.count_succ, hc1]; simp [hp1]
  have h_p2 : Nat.nth Nat.Prime (i + 2) = p2 := by rw [← hc2]; exact Nat.nth_count hp2
  have hc3 : Nat.count Nat.Prime p3 = i + 3 := by
    rw [count_between_zero p2 p3 h23 hn3, Nat.count_succ, hc2]; simp [hp2]
  have h_p3 : Nat.nth Nat.Prime (i + 3) = p3 := by rw [← hc3]; exact Nat.nth_count hp3
  exact ⟨i, hi1, by rw [h_p2, h_p1, hgap], by rw [h_p1, h_p0, h_p3, h_p2, heq]⟩

theorem OMA.solution : OMA.R_oeis_a263171_R1.H1 := by
  intro n h1 h35
  interval_cases n
  · exact quad_ok 1 7 11 13 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 2 5 7 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 3 251 257 263 269 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 4 353 359 367 373 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 5 137 139 149 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 6 2393 2399 2411 2417 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 7 109 113 127 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 8 1931 1933 1949 1951 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 9 1753 1759 1777 1783 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 10 883 887 907 911 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 11 3733 3739 3761 3767 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 12 7351 7369 7393 7411 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 13 12007 12011 12037 12041 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 14 2969 2971 2999 3001 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 15 8887 8893 8923 8929 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 16 27697 27701 27733 27737 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 17 1321 1327 1361 1367 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 18 22811 22817 22853 22859 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 19 38377 38393 38431 38447 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 20 62987 62989 63029 63031 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 21 183823 183829 183871 183877 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 22 15679 15683 15727 15731 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 23 124001 124021 124067 124087 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 24 180563 180569 180617 180623 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 25 45887 45893 45943 45949 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 26 48677 48679 48731 48733 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 27 100847 100853 100907 100913 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 28 178693 178697 178753 178757 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 29 152993 153001 153059 153067 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 30 557087 557093 557153 557159 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 31 34057 34061 34123 34127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 32 367949 367957 368021 368029 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 33 294551 294563 294629 294641 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 34 134507 134513 134581 134587 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
  · exact quad_ok 35 173357 173359 173429 173431 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) rfl rfl (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num) (fun m h1 h2 => by interval_cases m <;> norm_num)
