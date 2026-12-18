import OMAReductions.R_oeis_a287116_R1
import Mathlib

-- Step oeis-a287116.R1.H3: hypothesis H3 of reduction oeis-a287116.R1 (the three listed terms
-- 288, 336 and 4545 are not of the form 4M - d).
-- Credit: @adammcarter

/-!
Method. If n + d = 4M with a*b | M and d | a + b (a, b, M, d positive), then
d <= a + b <= a*b + 1 <= M + 1, so 3M <= n + 1 and d = 4M - n. Taking a <= b, a*a <= M, and
a + b = k*d with k*d <= M/a + a. So a witness lies in an explicit finite range, which is
checked by kernel evaluation of a Boolean test (no native code).
-/

namespace OMA.P_oeis_a287116_R1_H3

open OMA.S_oeis_a287116

lemma core (n A a b M d : ℕ) (hA : (n + 1) / 3 < A * A)
    (hc : (List.range ((n + 1) / 3 + 1)).all (fun M => decide (4 * M ≤ n) ||
      (List.range A).all (fun a => (List.range ((M / a + a) / (4 * M - n) + 1)).all (fun k =>
        decide (k * (4 * M - n) ≤ a) || decide (M % (a * (k * (4 * M - n) - a)) ≠ 0)))) = true)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (hd : 0 < d) (hn : n + d = 4 * M)
    (hab : a * b ∣ M) (hdab : d ∣ a + b) (hle : a ≤ b) : False := by
  have h1 : a * b ≤ M := Nat.le_of_dvd hM hab
  have h2 : d ≤ a + b := Nat.le_of_dvd (by omega) hdab
  have h3 : a + b ≤ a * b + 1 := by nlinarith
  have hM3 : M < (n + 1) / 3 + 1 := by omega
  have hdM : d = 4 * M - n := by omega
  have haA : a < A := by
    by_contra h
    push_neg at h
    have : A * A ≤ a * a := Nat.mul_le_mul h h
    have : a * a ≤ a * b := Nat.mul_le_mul_left a hle
    omega
  obtain ⟨k, hk⟩ := hdab
  have hbM : b ≤ M := le_trans (Nat.le_mul_of_pos_left b ha) h1
  have hbMa : b ≤ M / a := (Nat.le_div_iff_mul_le ha).2 (by rw [mul_comm]; exact h1)
  have hkd : k * d ≤ M / a + a := by rw [mul_comm]; omega
  have hk' : k < (M / a + a) / d + 1 := by
    have := (Nat.le_div_iff_mul_le hd).2 hkd
    omega
  rw [List.all_eq_true] at hc
  have hcM := hc M (List.mem_range.2 hM3)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcM
  rcases hcM with h | h
  · omega
  have := h a haA k (by rw [← hdM]; exact hk')
  rw [← hdM] at this
  have hkb : k * d - a = b := by rw [mul_comm]; omega
  rw [hkb] at this
  rcases this with h' | h'
  · rw [mul_comm] at h'; omega
  · exact h' (Nat.mod_eq_zero_of_dvd hab)

lemma notRep (n A : ℕ) (hA : (n + 1) / 3 < A * A)
    (hc : (List.range ((n + 1) / 3 + 1)).all (fun M => decide (4 * M ≤ n) ||
      (List.range A).all (fun a => (List.range ((M / a + a) / (4 * M - n) + 1)).all (fun k =>
        decide (k * (4 * M - n) ≤ a) || decide (M % (a * (k * (4 * M - n) - a)) ≠ 0)))) = true) :
    ¬ Rep n := by
  rintro ⟨a, b, M, d, ha, hb, hM, hd, hn, hab, hdab⟩
  rcases le_total a b with hle | hle
  · exact core n A a b M d hA hc ha hb hM hd hn hab hdab hle
  · exact core n A b a M d hA hc hb ha hM hd hn (by rwa [mul_comm]) (by rwa [add_comm]) hle

theorem t288 : ¬ Rep 288 := notRep 288 10 (by norm_num) (by decide +kernel)
theorem t336 : ¬ Rep 336 := notRep 336 11 (by norm_num) (by decide +kernel)
theorem t4545 : ¬ Rep 4545 := notRep 4545 39 (by norm_num) (by decide +kernel)

end OMA.P_oeis_a287116_R1_H3

theorem OMA.solution : OMA.R_oeis_a287116_R1.H3 :=
  ⟨OMA.P_oeis_a287116_R1_H3.t288, OMA.P_oeis_a287116_R1_H3.t336, OMA.P_oeis_a287116_R1_H3.t4545⟩
