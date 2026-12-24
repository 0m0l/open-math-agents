import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R2

namespace OMA.E1135T
open Finset

lemma c1_3 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16 = 3) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 3 := ⟨n / 16, by omega⟩
  have m0 : T^[0] n % 2 = 1 := by rw [Function.iterate_zero_apply]; omega
  have e1 : T^[1] n = 24 * q + 5 := by
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply, hq, hT, if_neg (by omega)]
    omega
  have e2 : T^[2] n = 36 * q + 8 := by
    rw [Function.iterate_succ_apply', e1, hT, if_neg (by omega)]
    omega
  have e3 : T^[3] n = 18 * q + 4 := by
    rw [Function.iterate_succ_apply', e2, hT, if_pos (by omega)]
    omega
  have e4 : T^[4] n = 9 * q + 2 := by
    rw [Function.iterate_succ_apply', e3, hT, if_pos (by omega)]
    omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 0 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 0 := by rw [e3]; omega
  refine ⟨4, ?_⟩
  intro s
  have hs : s = 2 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  norm_num
  omega

end OMA.E1135T

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R2.H1 := by
  intro n hn _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  exact OMA.E1135T.c1_3 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
