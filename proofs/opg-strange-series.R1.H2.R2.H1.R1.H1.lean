import OMAReductions.R_opg_strange_series_R1_H2_R2_H1_R1
-- Step opg-strange-series.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction opg-strange-series.R1.H2.R2.H1.R1
-- Credit: @lennyRug

namespace OMA.StrangeAux

def TT (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

def LL : List ℕ := [231, 287, 347, 367, 383, 423, 507, 583, 615, 815, 879, 923, 935, 999, 1019, 1311, 1371, 1391, 1435, 1447, 1531, 1607, 1647, 1703, 1787, 1823, 1839, 1947, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2631, 2863, 2907, 2971, 2975, 3047, 3119, 3143, 3359, 3419, 3439, 3495, 3559, 3579, 3655, 3675, 3887, 3911, 3995, 4071]

lemma step (k a b : ℕ) : ∃ c, ∀ q, TT (2 ^ (k + 1) * a * q + b) = 2 ^ k * c * q + TT b := by
  have e : ∀ c q : ℕ, 2 ^ (k + 1) * c * q = 2 * (2 ^ k * c * q) := fun c q => by ring
  by_cases hb : b % 2 = 0
  · refine ⟨a, fun q => ?_⟩
    have h1 : (2 ^ (k + 1) * a * q + b) % 2 = 0 := by rw [e]; omega
    unfold TT
    rw [if_pos h1, if_pos hb, e]
    omega
  · refine ⟨3 * a, fun q => ?_⟩
    have h1 : ¬ (2 ^ (k + 1) * a * q + b) % 2 = 0 := by rw [e]; omega
    have e2 : 2 ^ k * (3 * a) * q = 3 * (2 ^ k * a * q) := by ring
    unfold TT
    rw [if_neg h1, if_neg hb, e, e2]
    omega

lemma iter (r : ℕ) : ∀ i ≤ 12, ∃ c, ∀ q, TT^[i] (4096 * q + r) = 2 ^ (12 - i) * c * q + TT^[i] r := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, fun q => by norm_num⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨c', hc'⟩ := step (12 - (i + 1)) c (TT^[i] r)
    refine ⟨c', fun q => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc q,
      show 12 - i = 12 - (i + 1) + 1 by omega, hc' q]

lemma parity (r q i : ℕ) (hi : i < 12) : TT^[i] (4096 * q + r) % 2 = TT^[i] r % 2 := by
  obtain ⟨c, hc⟩ := iter r i (by omega)
  rw [hc q, show 12 - i = (11 - i) + 1 by omega,
    show 2 ^ (11 - i + 1) * c * q = 2 * (2 ^ (11 - i) * c * q) by ring]
  omega

set_option maxRecDepth 100000 in
lemma fin : ∀ r ∈ LL, ∃ j ∈ List.range 13, 1 ≤ j ∧
    27 * ((Finset.range j).filter (fun i => TT^[i] r % 2 = 1)).card ≤ 17 * j := by
  decide

end OMA.StrangeAux

open OMA.StrangeAux in
theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R2_H1_R1.H1 := by
  intro n hn
  obtain ⟨j, hjm, hj1, hjb⟩ := fin (n % 4096) hn
  have hj13 : j < 13 := List.mem_range.mp hjm
  refine ⟨j, hj1, by omega, ?_⟩
  have key : ∀ i ∈ Finset.range j, (TT^[i] n % 2 = 1 ↔ TT^[i] (n % 4096) % 2 = 1) := by
    intro i hi
    have hi' : i < 12 := by have := Finset.mem_range.mp hi; omega
    have h := parity (n % 4096) (n / 4096) i hi'
    rw [Nat.div_add_mod n 4096] at h
    rw [h]
  have key2 := Finset.filter_congr key
  show 27 * ((Finset.range j).filter (fun i => TT^[i] n % 2 = 1)).card ≤ 17 * j
  rw [key2]
  exact hjb
