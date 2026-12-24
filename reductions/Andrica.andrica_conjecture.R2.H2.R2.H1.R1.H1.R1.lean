import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# Bounded Andrica reduction at the prime-gap computation cutoff

Target: Andrica.andrica_conjecture.R2.H2.R2.H1.R1.H1.
This three-part reduction exposes the finite low interval as H1.
The cutoff-crossing case is discharged in the reduction itself.
-/

namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1_H1_R1

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : Nat.Prime q)
    (factors : List ℕ) (hprime : ∀ a ∈ factors, Nat.Prime a)
    (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil =>
    simp only [List.prod_nil] at hd
    exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons a tail ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime a (by simp))).mp h
      simp [heq]
    · exact List.mem_cons_of_mem a (ih (fun b hb => hprime b (by simp [hb])) h)

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_6421 : Nat.Prime 6421 := by norm_num
private theorem prime_192631 : Nat.Prime 192631 := by
  apply lucas_primality 192631 (3 : ZMod 192631)
  · reduce_mod_char
  · intro q hq hd
    have hfactor : (192631 : ℕ) - 1 = ([2, 3, 5, 6421] : List ℕ).prod := by
      norm_num [List.prod_cons]
    have hmem := prime_mem_of_dvd_prod hq [2, 3, 5, 6421] (by
      intro f hf
      have hf' : f ∈ ([2, 3, 5, 6421] : List ℕ) := by simpa using hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_6421
    ) (hfactor ▸ hd)
    have hmem' : q ∈ ([2, 3, 5, 6421] : List ℕ) := by simpa using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl | rfl
    · change (3 : ZMod 192631) ^ 96315 ≠ 1
      have hres : (3 : ZMod 192631) ^ 96315 = 192630 := by reduce_mod_char
      rw [hres]
      decide
    · change (3 : ZMod 192631) ^ 64210 ≠ 1
      have hres : (3 : ZMod 192631) ^ 64210 = 168064 := by reduce_mod_char
      rw [hres]
      decide
    · change (3 : ZMod 192631) ^ 38526 ≠ 1
      have hres : (3 : ZMod 192631) ^ 38526 = 4471 := by reduce_mod_char
      rw [hres]
      decide
    · change (3 : ZMod 192631) ^ 30 ≠ 1
      have hres : (3 : ZMod 192631) ^ 30 = 38151 := by reduce_mod_char
      rw [hres]
      decide

private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_7577 : Nat.Prime 7577 := by norm_num
private theorem prime_4318891 : Nat.Prime 4318891 := by
  apply lucas_primality 4318891 (2 : ZMod 4318891)
  · reduce_mod_char
  · intro q hq hd
    have hfactor : (4318891 : ℕ) - 1 = ([2, 3, 5, 19, 7577] : List ℕ).prod := by
      norm_num [List.prod_cons]
    have hmem := prime_mem_of_dvd_prod hq [2, 3, 5, 19, 7577] (by
      intro f hf
      have hf' : f ∈ ([2, 3, 5, 19, 7577] : List ℕ) := by simpa using hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_19
      · exact prime_7577
    ) (hfactor ▸ hd)
    have hmem' : q ∈ ([2, 3, 5, 19, 7577] : List ℕ) := by simpa using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 4318891) ^ 2159445 ≠ 1
      have hres : (2 : ZMod 4318891) ^ 2159445 = 4318890 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 4318891) ^ 1439630 ≠ 1
      have hres : (2 : ZMod 4318891) ^ 1439630 = 645656 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 4318891) ^ 863778 ≠ 1
      have hres : (2 : ZMod 4318891) ^ 863778 = 2893125 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 4318891) ^ 227310 ≠ 1
      have hres : (2 : ZMod 4318891) ^ 227310 = 33913 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 4318891) ^ 570 ≠ 1
      have hres : (2 : ZMod 4318891) ^ 570 = 1454400 := by reduce_mod_char
      rw [hres]
      decide

private theorem prime_2712263549 : Nat.Prime 2712263549 := by
  apply lucas_primality 2712263549 (2 : ZMod 2712263549)
  · reduce_mod_char
  · intro q hq hd
    have hfactor : (2712263549 : ℕ) - 1 = ([2, 2, 157, 4318891] : List ℕ).prod := by
      norm_num [List.prod_cons]
    have hmem := prime_mem_of_dvd_prod hq [2, 2, 157, 4318891] (by
      intro f hf
      have hf' : f ∈ ([2, 157, 4318891] : List ℕ) := by simpa using hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl | rfl
      · exact prime_2
      · exact prime_157
      · exact prime_4318891
    ) (hfactor ▸ hd)
    have hmem' : q ∈ ([2, 157, 4318891] : List ℕ) := by simpa using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl
    · change (2 : ZMod 2712263549) ^ 1356131774 ≠ 1
      have hres : (2 : ZMod 2712263549) ^ 1356131774 = 2712263548 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 2712263549) ^ 17275564 ≠ 1
      have hres : (2 : ZMod 2712263549) ^ 17275564 = 1741216279 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 2712263549) ^ 628 ≠ 1
      have hres : (2 : ZMod 2712263549) ^ 628 = 1808134972 := by reduce_mod_char
      rw [hres]
      decide

private theorem prime_181818181818181813 : Nat.Prime 181818181818181813 := by
  apply lucas_primality 181818181818181813 (5 : ZMod 181818181818181813)
  · reduce_mod_char
  · intro q hq hd
    have hfactor : (181818181818181813 : ℕ) - 1 = ([2, 2, 3, 29, 192631, 2712263549] : List ℕ).prod := by
      norm_num [List.prod_cons]
    have hmem := prime_mem_of_dvd_prod hq [2, 2, 3, 29, 192631, 2712263549] (by
      intro f hf
      have hf' : f ∈ ([2, 3, 29, 192631, 2712263549] : List ℕ) := by simpa using hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_29
      · exact prime_192631
      · exact prime_2712263549
    ) (hfactor ▸ hd)
    have hmem' : q ∈ ([2, 3, 29, 192631, 2712263549] : List ℕ) := by simpa using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 181818181818181813) ^ 90909090909090906 ≠ 1
      have hres : (5 : ZMod 181818181818181813) ^ 90909090909090906 = 181818181818181812 := by reduce_mod_char
      rw [hres]
      decide
    · change (5 : ZMod 181818181818181813) ^ 60606060606060604 ≠ 1
      have hres : (5 : ZMod 181818181818181813) ^ 60606060606060604 = 84112946960146131 := by reduce_mod_char
      rw [hres]
      decide
    · change (5 : ZMod 181818181818181813) ^ 6269592476489028 ≠ 1
      have hres : (5 : ZMod 181818181818181813) ^ 6269592476489028 = 39281777274836930 := by reduce_mod_char
      rw [hres]
      decide
    · change (5 : ZMod 181818181818181813) ^ 943867715052 ≠ 1
      have hres : (5 : ZMod 181818181818181813) ^ 943867715052 = 152438262233383475 := by reduce_mod_char
      rw [hres]
      decide
    · change (5 : ZMod 181818181818181813) ^ 67035588 ≠ 1
      have hres : (5 : ZMod 181818181818181813) ^ 67035588 = 139435411886849949 := by reduce_mod_char
      rw [hres]
      decide

private theorem prime_3999999999999999887 : Nat.Prime 3999999999999999887 := by
  apply lucas_primality 3999999999999999887 (5 : ZMod 3999999999999999887)
  · reduce_mod_char
  · intro q hq hd
    have hfactor : (3999999999999999887 : ℕ) - 1 = ([2, 11, 181818181818181813] : List ℕ).prod := by
      norm_num [List.prod_cons]
    have hmem := prime_mem_of_dvd_prod hq [2, 11, 181818181818181813] (by
      intro f hf
      have hf' : f ∈ ([2, 11, 181818181818181813] : List ℕ) := by simpa using hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl | rfl
      · exact prime_2
      · exact prime_11
      · exact prime_181818181818181813
    ) (hfactor ▸ hd)
    have hmem' : q ∈ ([2, 11, 181818181818181813] : List ℕ) := by simpa using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl
    · change (5 : ZMod 3999999999999999887) ^ 1999999999999999943 ≠ 1
      have hres : (5 : ZMod 3999999999999999887) ^ 1999999999999999943 = 3999999999999999886 := by reduce_mod_char
      rw [hres]
      decide
    · change (5 : ZMod 3999999999999999887) ^ 363636363636363626 ≠ 1
      have hres : (5 : ZMod 3999999999999999887) ^ 363636363636363626 = 3681267109334236754 := by reduce_mod_char
      rw [hres]
      decide
    · change (5 : ZMod 3999999999999999887) ^ 22 ≠ 1
      have hres : (5 : ZMod 3999999999999999887) ^ 22 = 2384185791015625 := by reduce_mod_char
      rw [hres]
      decide

private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_166667 : Nat.Prime 166667 := by
  apply lucas_primality 166667 (2 : ZMod 166667)
  · reduce_mod_char
  · intro q hq hd
    have hfactor : (166667 : ℕ) - 1 = ([2, 167, 499] : List ℕ).prod := by
      norm_num [List.prod_cons]
    have hmem := prime_mem_of_dvd_prod hq [2, 167, 499] (by
      intro f hf
      have hf' : f ∈ ([2, 167, 499] : List ℕ) := by simpa using hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl | rfl
      · exact prime_2
      · exact prime_167
      · exact prime_499
    ) (hfactor ▸ hd)
    have hmem' : q ∈ ([2, 167, 499] : List ℕ) := by simpa using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl
    · change (2 : ZMod 166667) ^ 83333 ≠ 1
      have hres : (2 : ZMod 166667) ^ 83333 = 166666 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 166667) ^ 998 ≠ 1
      have hres : (2 : ZMod 166667) ^ 998 = 74933 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 166667) ^ 334 ≠ 1
      have hres : (2 : ZMod 166667) ^ 334 = 80229 := by reduce_mod_char
      rw [hres]
      decide

private theorem prime_26209 : Nat.Prime 26209 := by norm_num
private theorem prime_32779 : Nat.Prime 32779 := by norm_num
private theorem prime_1000000000000000009 : Nat.Prime 1000000000000000009 := by
  apply lucas_primality 1000000000000000009 (7 : ZMod 1000000000000000009)
  · reduce_mod_char
  · intro q hq hd
    have hfactor : (1000000000000000009 : ℕ) - 1 = ([2, 2, 2, 3, 3, 97, 166667, 26209, 32779] : List ℕ).prod := by
      norm_num [List.prod_cons]
    have hmem := prime_mem_of_dvd_prod hq [2, 2, 2, 3, 3, 97, 166667, 26209, 32779] (by
      intro f hf
      have hf' : f ∈ ([2, 3, 97, 166667, 26209, 32779] : List ℕ) := by simpa using hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_97
      · exact prime_166667
      · exact prime_26209
      · exact prime_32779
    ) (hfactor ▸ hd)
    have hmem' : q ∈ ([2, 3, 97, 166667, 26209, 32779] : List ℕ) := by simpa using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 1000000000000000009) ^ 500000000000000004 ≠ 1
      have hres : (7 : ZMod 1000000000000000009) ^ 500000000000000004 = 1000000000000000008 := by reduce_mod_char
      rw [hres]
      decide
    · change (7 : ZMod 1000000000000000009) ^ 333333333333333336 ≠ 1
      have hres : (7 : ZMod 1000000000000000009) ^ 333333333333333336 = 727798406590373000 := by reduce_mod_char
      rw [hres]
      decide
    · change (7 : ZMod 1000000000000000009) ^ 10309278350515464 ≠ 1
      have hres : (7 : ZMod 1000000000000000009) ^ 10309278350515464 = 584123636273436716 := by reduce_mod_char
      rw [hres]
      decide
    · change (7 : ZMod 1000000000000000009) ^ 5999988000024 ≠ 1
      have hres : (7 : ZMod 1000000000000000009) ^ 5999988000024 = 903248958353131369 := by reduce_mod_char
      rw [hres]
      decide
    · change (7 : ZMod 1000000000000000009) ^ 38154832309512 ≠ 1
      have hres : (7 : ZMod 1000000000000000009) ^ 38154832309512 = 938084551756318736 := by reduce_mod_char
      rw [hres]
      decide
    · change (7 : ZMod 1000000000000000009) ^ 30507337014552 ≠ 1
      have hres : (7 : ZMod 1000000000000000009) ^ 30507337014552 = 522353648759289692 := by reduce_mod_char
      rw [hres]
      decide

private theorem prime_4000000000000000037 : Nat.Prime 4000000000000000037 := by
  apply lucas_primality 4000000000000000037 (2 : ZMod 4000000000000000037)
  · reduce_mod_char
  · intro q hq hd
    have hfactor : (4000000000000000037 : ℕ) - 1 = ([2, 2, 1000000000000000009] : List ℕ).prod := by
      norm_num [List.prod_cons]
    have hmem := prime_mem_of_dvd_prod hq [2, 2, 1000000000000000009] (by
      intro f hf
      have hf' : f ∈ ([2, 1000000000000000009] : List ℕ) := by simpa using hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl
      · exact prime_2
      · exact prime_1000000000000000009
    ) (hfactor ▸ hd)
    have hmem' : q ∈ ([2, 1000000000000000009] : List ℕ) := by simpa using hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl
    · change (2 : ZMod 4000000000000000037) ^ 2000000000000000018 ≠ 1
      have hres : (2 : ZMod 4000000000000000037) ^ 2000000000000000018 = 4000000000000000036 := by reduce_mod_char
      rw [hres]
      decide
    · change (2 : ZMod 4000000000000000037) ^ 4 ≠ 1
      have hres : (2 : ZMod 4000000000000000037) ^ 4 = 16 := by reduce_mod_char
      rw [hres]
      decide

/-- A consecutive prime pair crossing the published computation cutoff
has gap at most 150. The two prime witnesses need not be consecutive. -/
theorem crossingGap {p q : ℕ} (hp : p ≤ 4000000000000000000)
    (hq : 4000000000000000000 < q)
    (hnone : ∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) :
    q - p ≤ 150 := by
  have hleft : 3999999999999999887 ≤ p := by
    apply Nat.le_of_not_gt
    intro h
    exact hnone _ h (by omega) prime_3999999999999999887
  have hright : q ≤ 4000000000000000037 := by
    apply Nat.le_of_not_gt
    intro h
    exact hnone _ (by omega) h prime_4000000000000000037
  omega

end OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1_H1_R1



namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1_H1_R1

private theorem squareOfBound {p q g : ℕ}
    (hgap : q - p ≤ g) (hsize : (g - 1) ^ 2 < 4 * p) :
    (q - p - 1) ^ 2 < 4 * p := by
  have hdiff : q - p - 1 ≤ g - 1 := by omega
  have hsquare : (q - p - 1) ^ 2 ≤ (g - 1) ^ 2 := by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using Nat.mul_le_mul hdiff hdiff
  exact lt_of_le_of_lt hsquare hsize

/-- The finite low interval, checked by prime anchors. -/
def H1 : Prop :=
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 127 ≤ p → p < 599851 →
    p < q → (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) →
    (q - p - 1) ^ 2 < 4 * p

/-- The part inside the published computation ending at 4 × 10^18. -/
def H2 : Prop :=
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 599851 ≤ p →
    q ≤ 4000000000000000000 → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) → q - p ≤ 1550

/-- Above the cutoff, a much looser bound suffices. -/
def H3 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 4000000000000000000 < p → p < 2 ^ 64 →
    ∃ r : ℕ, Nat.Prime r ∧ p < r ∧ r ≤ p + 4000000000

theorem main : H1 → H2 → H3 → OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3 p q hp hq hlo hhi hpq hnone
  by_cases hsmall : p < 599851
  · exact h1 p q hp hq hlo hsmall hpq hnone
  have hpLarge : 599851 ≤ p := Nat.le_of_not_gt hsmall
  by_cases hqLow : q ≤ 4000000000000000000
  · apply squareOfBound (h2 p q hp hq hpLarge hqLow hpq hnone)
    calc
      (1550 - 1 : ℕ) ^ 2 < 4 * 599851 := by norm_num
      _ ≤ 4 * p := Nat.mul_le_mul_left 4 hpLarge
  by_cases hpLow : p ≤ 4000000000000000000
  · apply squareOfBound (crossingGap hpLow (by omega) hnone)
    calc
      (150 - 1 : ℕ) ^ 2 < 4 * 599851 := by norm_num
      _ ≤ 4 * p := Nat.mul_le_mul_left 4 hpLarge
  have hpHigh : 4000000000000000000 < p := by omega
  obtain ⟨r, hr, hpr, hrle⟩ := h3 p hp hpHigh hhi
  have hqr : q ≤ r := Nat.le_of_not_gt (fun h => hnone r hpr h hr)
  have hgap : q - p ≤ 4000000000 := by omega
  apply squareOfBound hgap
  calc
    (4000000000 - 1 : ℕ) ^ 2 < 4 * 4000000000000000000 := by norm_num
    _ ≤ 4 * p := Nat.mul_le_mul_left 4 (Nat.le_of_lt hpHigh)

end OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1_H1_R1
