import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1
import Mathlib

open Finset

lemma OMA.E1135U.L (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 32 = 11 ∨ n % 32 = 23) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  have k (x : ℕ) : (if x % 2 = 1 then 1 else 0) = x % 2 := by split_ifs <;> omega
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id, card_filter, sum_range_succ,
    range_zero, sum_empty, k]
  generalize ha : T n = a
  generalize hb : T a = b
  generalize hc : T b = c
  generalize hd : T c = d
  generalize he : T d = e
  rw [hT] at ha hb hc hd he
  rcases h with h | h <;> split_ifs at ha <;> try omega
  all_goals split_ifs at hb <;> try omega
  all_goals split_ifs at hc <;> try omega
  all_goals split_ifs at hd <;> try omega
  all_goals split_ifs at he <;> omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hn _ hr
  exact OMA.E1135U.L _ (fun _ => rfl) n hn (by simpa using hr)
