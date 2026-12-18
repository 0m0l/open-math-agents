/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @max-otc (upstream commit 04014bc39f1497c7f0f43dcb39a617e5835598f3).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a334625.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a334625

open OMA.S_oeis_a334625 PowerSeries

set_option maxRecDepth 10000 in
def cycle240 : List ℕ :=
  [0,4,8,12,10,14,6,22,38,30,34,26,42,58,74,66,70,68,72,64,56,48,52,50,54,46,62,78,94,86,90,82,98,114,106,110,102,118,134,150,
  142,158,174,166,182,198,190,194,186,178,170,162,154,146,138,130,122,126,124,125,123,127,119,111,103,95,87,79,83,75,91,107,99,115,131,147,163,155,159,157,
  161,153,169,185,177,193,209,201,217,233,225,229,221,237,205,173,189,181,197,165,133,149,117,85,101,93,109,77,45,61,53,57,49,41,33,37,29,21,25,23,
  27,31,35,39,43,47,51,55,59,63,67,71,69,73,65,81,97,89,105,121,113,129,145,137,141,139,143,135,151,167,183,175,179,171,187,203,195,199,191,207,
  223,239,231,235,227,219,211,215,213,214,212,216,220,224,228,232,236,234,238,230,222,226,218,210,202,206,204,208,200,192,196,188,180,184,176,168,172,164,156,160,
  152,144,148,140,132,136,128,120,112,116,108,100,104,96,88,80,84,76,92,60,28,44,36,40,32,24,16,20,18,19,17,15,13,11,9,7,5,3,1,2].map Nat.succ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cycle240_good : Good cycle240 := by
  have hc : ∀ i : Fin cycle240.length,
      let x := cycle240.getD i.val 0
      let y := cycle240.getD ((i.val + 1) % cycle240.length) 0
      let z := cycle240.getD ((i.val + 2) % cycle240.length) 0
      2 * y = x + z ∨ 2 * x = y + z ∨ 2 * z = x + y := by decide
  exact fun i hi => hc ⟨i, hi⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cycle240_bound : 240 ≤ a 240 := by
  unfold a
  apply le_csSup
  · refine ⟨241, ?_⟩
    rintro k ⟨l, hn, hr, rfl, _, _⟩
    have hs : l.toFinset ⊆ Finset.range 241 := by
      intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hr x (List.mem_toFinset.mp hx)).2)
    simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_card hs
  · have hr : cycle240.all (fun x => decide (1 ≤ x ∧ x ≤ 240)) = true := by decide
    have hmem : ∀ x ∈ cycle240, 1 ≤ x ∧ x ≤ 240 := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hr
    exact ⟨cycle240, by decide, hmem, by decide, by decide, cycle240_good⟩

lemma predicted240 (f : ℕ → ℤ) (h : (let x : PowerSeries ℤ := X
    mk f * ((1 - x)^2 * (1 + x) * (1 - x + x^2) * (1 + x + x^2)) =
    3 * x^3 * (1 + x^6 + x^10 - x^12))) : f 240 = 237 := by
  let b : PowerSeries ℤ := mk fun n => (↑(n / 6) : ℤ) + 1
  let x : PowerSeries ℤ := X
  have hb : b * (1 - x^6) = mk 1 := by
    ext n
    simp [mul_sub, x, coeff_mul_X_pow', b]
    split <;> omega
  have hb' : b * (1 - x^6) * (1 - x) = 1 := by
    rw [hb]
    exact mk_one_mul_one_sub_eq_one ℤ
  have he : mk f = (b * x^3 + b*x^9 + b*x^13 - b*x^15) * 3 := by
    calc
      mk f = mk f * (b * (1 - x^6) * (1 - x)) := by rw [hb', mul_one]
      _ = mk f * ((1-x)^2 * (1+x) * (1-x+x^2) * (1+x+x^2)) * b := by ring
      _ = _ := by rw [show mk f * ((1-x)^2 * (1+x) * (1-x+x^2) * (1+x+x^2)) = _ from h]; ring
  rw [show (3 : PowerSeries ℤ) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one] at he
  have hh := congrArg (coeff (R := ℤ) 240) he
  norm_num [x, b, coeff_mul_X_pow'] at hh
  exact hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334625.main) := by
  intro h
  have he := predicted240 (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) h.1
  norm_num at he
  have hb := cycle240_bound
  omega
