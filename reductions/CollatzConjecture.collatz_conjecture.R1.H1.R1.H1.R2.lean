import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1

/-! Reduction using a refined residue split and a linear contraction bound. -/

-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2

open CollatzConjecture

lemma collatzStep_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  simp [collatzStep, he]

lemma collatzStep_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have ho : ¬ Even n := by
    rw [Nat.even_iff]
    omega
  simp [collatzStep, ho]

lemma even_add_odd_eq (n t : ℕ) :
    ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card +
    ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have hni : t ∉ Finset.range t := by simp
    by_cases h : collatzStep^[t] n % 2 = 0
    · have hm : t ∉ (Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0) := by simp [hni]
      simp [h, Finset.card_insert_of_notMem hm]
      omega
    · have h1 : collatzStep^[t] n % 2 = 1 := by omega
      have hm : t ∉ (Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1) := by simp [hni]
      simp [h1, Finset.card_insert_of_notMem hm]
      omega

lemma pow41_base : 3 ^ 41 < 2 ^ 65 := by decide

lemma contract_of_linear_65_106 {n t : ℕ} (ht : 1 ≤ t)
    (hlin : 65 * t ≤ 106 * ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card) :
    3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
    2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
  set e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  set o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  have hsum : e + o = t := by dsimp [e, o]; exact even_add_odd_eq n t
  by_cases ho : o = 0
  · have hepos : 0 < e := by omega
    have hpow : 1 < 2 ^ e := (Nat.one_lt_pow_iff (by omega : e ≠ 0)).2 (by decide)
    simpa [ho] using hpow
  · have ho_pos : 0 < o := by omega
    have hlin' : 65 * o ≤ 41 * e := by omega
    have hpow : (3 ^ 41) ^ o < (2 ^ 65) ^ o :=
      Nat.pow_lt_pow_left pow41_base (Nat.ne_of_gt ho_pos)
    have hpow' : 3 ^ (41 * o) < 2 ^ (65 * o) := by
      simpa only [pow_mul] using hpow
    have hpow'' : 3 ^ (41 * o) < 2 ^ (41 * e) :=
      lt_of_lt_of_le hpow' (Nat.pow_le_pow_right (by decide) hlin')
    have hbase : 3 ^ o < 2 ^ e := by
      by_contra! hle
      rw [Nat.mul_comm 41 o, Nat.mul_comm 41 e, pow_mul, pow_mul] at hpow''
      exact not_lt_of_ge (Nat.pow_le_pow_left hle 41) hpow''
    simpa [e, o] using hbase

lemma step_not_dvd_three {n : ℕ} (h : ¬ 3 ∣ n) : ¬ 3 ∣ collatzStep n := by
  by_cases he : n % 2 = 0
  · rw [collatzStep_even he]
    intro hd
    have hn : n = 2 * (n / 2) := by omega
    rcases hd with ⟨k, hk⟩
    exact h ⟨2 * k, by rw [hn, hk]; omega⟩
  · rw [collatzStep_odd (by omega)]
    intro hd
    have : 3 ∣ 1 := by omega
    norm_num at this

lemma iterate_not_dvd_three_of_odd {n : ℕ} (hodd : n % 2 = 1) (t : ℕ) (ht : 1 ≤ t) :
    ¬ 3 ∣ collatzStep^[t] n := by
  have hfirst : ¬ 3 ∣ collatzStep n := by
    rw [collatzStep_odd hodd]
    intro hd
    have : 3 ∣ 1 := by omega
    norm_num at this
  have hiter : collatzStep^[t] n = collatzStep^[t - 1] (collatzStep n) := by
    calc
      collatzStep^[t] n = collatzStep^[(t - 1) + 1] n := by congr 1; omega
      _ = collatzStep^[t - 1] (collatzStep n) := Function.iterate_succ_apply collatzStep (t - 1) n
  rw [hiter]
  have hgen : ∀ k : ℕ, ¬ 3 ∣ collatzStep^[k] (collatzStep n) := by
    intro k
    induction k with
    | zero => simpa using hfirst
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step_not_dvd_three ih
  exact hgen (t - 1)

lemma mod256_split_13 {n : ℕ}
    (h128 : n % 128 = 27 ∨ n % 128 = 31 ∨ n % 128 = 39 ∨ n % 128 = 47 ∨ n % 128 = 63 ∨ n % 128 = 71 ∨ n % 128 = 79 ∨ n % 128 = 91 ∨ n % 128 = 95 ∨ n % 128 = 103 ∨ n % 128 = 111 ∨ n % 128 = 123 ∨ n % 128 = 127) :
    n % 256 ∈ ([39, 79, 95, 123, 175, 199, 219] : List ℕ) ∨
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) := by
  have hlt : n % 256 < 256 := Nat.mod_lt _ (by omega)
  have hmod : n % 128 = (n % 256) % 128 := by omega
  interval_cases r : n % 256 <;> simp_all

def H1 : Prop :=
  ∀ n : ℕ,
    n % 256 ∈ ([39, 79, 95, 123, 175, 199, 219] : List ℕ) →
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 13 ∧
      65 * t ≤ 106 * ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ t : ℕ, n ≤ collatzStep^[t] n) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ t : ℕ, 1 ≤ t → ¬ 3 ∣ collatzStep^[t] n) →
    ∃ t : ℕ, 1 ≤ t ∧
      65 * t ≤ 106 * ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 n hn h128 hge hunb
  rcases mod256_split_13 h128 with hsmall | hlarge
  · obtain ⟨t, ht1, _, hlin⟩ := h1 n hsmall
    exact ⟨t, contract_of_linear_65_106 ht1 hlin⟩
  · have hodd : n % 2 = 1 := by
      rcases h128 with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    obtain ⟨t, ht, hlin⟩ := h2 n hn hlarge hge hunb (iterate_not_dvd_three_of_odd hodd)
    exact ⟨t, contract_of_linear_65_106 ht hlin⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2
