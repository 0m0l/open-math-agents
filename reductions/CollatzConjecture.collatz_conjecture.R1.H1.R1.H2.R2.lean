import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1

/-! Reduction via a short Farey corridor for parity counts. -/

-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2

open CollatzConjecture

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

lemma ratio_mono {e o a b : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (h : 2 ^ e * b ^ o ≤ (3 * b + 1) ^ o) :
    2 ^ e * a ^ o ≤ (3 * a + 1) ^ o := by
  have hlin : (3 * b + 1) * a ≤ (3 * a + 1) * b := by nlinarith
  have hpow : (3 * b + 1) ^ o * a ^ o ≤ (3 * a + 1) ^ o * b ^ o := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hlin o
  have hmul : (2 ^ e * a ^ o) * b ^ o ≤ (3 * a + 1) ^ o * b ^ o := by
    calc (2 ^ e * a ^ o) * b ^ o
        = (2 ^ e * b ^ o) * a ^ o := by ring
      _ ≤ (3 * b + 1) ^ o * a ^ o := Nat.mul_le_mul_right _ h
      _ ≤ (3 * a + 1) ^ o * b ^ o := hpow
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hb o)

lemma lower_conv_19_12 : 2 ^ 19 < 3 ^ 12 := by decide

lemma upper_conv_10000 : (3 * 10000 + 1) ^ 5 < 2 ^ 8 * 10000 ^ 5 := by decide

lemma farey_bounds_10000 {n t : ℕ} (hn : 10000 ≤ n)
    (hlow : 3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card)
    (hup : 2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
      n ^ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤
      (3 * n + 1) ^ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card) :
    17 ≤ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card ∧
    27 ≤ ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card ∧
    44 ≤ t ∧
    19 * ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
      12 * ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card ∧
    5 * ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card <
      8 * ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card := by
  set e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  set o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  have hsum : e + o = t := by dsimp [e, o]; exact even_add_odd_eq n t
  have ho : 0 < o := by
    by_contra hz
    have ho0 : o = 0 := by omega
    change 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o at hup
    change 3 ^ o < 2 ^ e at hlow
    rw [ho0] at hup
    have hu : 2 ^ e ≤ 1 := by simpa using hup
    have he0 : e = 0 := by
      by_contra he
      have hp : 1 < 2 ^ e :=
        (Nat.one_lt_pow_iff (by omega : e ≠ 0)).2 (by decide)
      omega
    rw [he0, ho0] at hlow
    norm_num at hlow
  have hratio : 2 ^ e * 10000 ^ o ≤ (3 * 10000 + 1) ^ o :=
    ratio_mono (by omega) (by omega) hup
  have hlowfarey : 19 * o < 12 * e := by
    by_contra hbad
    have hp1 : (2 ^ 19) ^ o < (3 ^ 12) ^ o := Nat.pow_lt_pow_left lower_conv_19_12 (Nat.ne_of_gt ho)
    have hp2 : (3 ^ o) ^ 12 < (2 ^ e) ^ 12 := Nat.pow_lt_pow_left hlow (by decide)
    have hleft : 2 ^ (19 * o) < 3 ^ (12 * o) := by simpa only [pow_mul] using hp1
    have hright : 3 ^ (12 * o) < 2 ^ (12 * e) := by
      simpa only [← pow_mul, Nat.mul_comm o 12, Nat.mul_comm e 12] using hp2
    have hmono : 2 ^ (12 * e) ≤ 2 ^ (19 * o) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hhighfarey : 5 * e < 8 * o := by
    have hupper := upper_conv_10000
    have hpow := Nat.pow_le_pow_left hratio 5
    by_contra hbad
    have hmono : 2 ^ (8 * o) * 10000 ^ (5 * o) ≤ 2 ^ (5 * e) * 10000 ^ (5 * o) := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hx : (3 * 10000 + 1) ^ (5 * o) <
        (2 ^ 8 * 10000 ^ 5) ^ o := by
      have h := Nat.pow_lt_pow_left hupper (Nat.ne_of_gt ho)
      simpa only [pow_mul] using h
    have : False := by
      have hp : 2 ^ (5 * e) * 10000 ^ (5 * o) ≤ (3 * 10000 + 1) ^ (5 * o) := by
        simpa only [mul_pow, ← pow_mul, Nat.mul_comm e 5, Nat.mul_comm o 5] using hpow
      have hq : (2 ^ 8 * 10000 ^ 5) ^ o = 2 ^ (8 * o) * 10000 ^ (5 * o) := by
        calc
          (2 ^ 8 * 10000 ^ 5) ^ o = (2 ^ 8) ^ o * (10000 ^ 5) ^ o := by rw [mul_pow]
          _ = 2 ^ (8 * o) * 10000 ^ (5 * o) := by rw [pow_mul, pow_mul]
      omega
    exact this.elim
  have hcounts : 17 ≤ o ∧ 27 ≤ e ∧ 44 ≤ t := by omega
  exact ⟨hcounts.1, hcounts.2.1, hcounts.2.2, hlowfarey, hhighfarey⟩

lemma mod256_split_13 {n : ℕ}
    (h128 : n % 128 = 27 ∨ n % 128 = 31 ∨ n % 128 = 39 ∨ n % 128 = 47 ∨ n % 128 = 63 ∨ n % 128 = 71 ∨ n % 128 = 79 ∨ n % 128 = 91 ∨ n % 128 = 95 ∨ n % 128 = 103 ∨ n % 128 = 111 ∨ n % 128 = 123 ∨ n % 128 = 127) :
    n % 256 ∈ ([39, 79, 95, 123, 175, 199, 219] : List ℕ) ∨
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) := by
  have hlt : n % 256 < 256 := Nat.mod_lt _ (by omega)
  have hmod : n % 128 = (n % 256) % 128 := by omega
  interval_cases r : n % 256 <;> simp_all

def H1 : Prop :=
  (∀ n e o : ℕ, 0 < n → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    3 * n * (2 ^ e - 3 ^ o) ≤ o * 2 ^ e) ∧
  (∀ n : ℕ, n % 256 ∈ ([39, 79, 95, 123, 175, 199, 219] : List ℕ) →
    ∃ s : ℕ, s ≤ 13 ∧ collatzStep^[s] n < n)

def H2 : Prop :=
  ∃ M : ℕ, 10000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n →
      n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      17 ≤ o → 27 ≤ e → 44 ≤ t → 19 * o < 12 * e → 5 * e < 8 * o →
      3 ^ o < 2 ^ e → 3 * n * (2 ^ e - 3 ^ o) ≤ o * 2 ^ e → False

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨M, hM, hcore⟩ := h2
  refine ⟨M, hM, ?_⟩
  intro n t hn h128 hge e o hlow hup
  obtain ⟨ho17, he27, ht44, hfarey1, hfarey2⟩ :=
    farey_bounds_10000 (le_trans hM hn) hlow hup
  rcases mod256_split_13 h128 with hsmall | hlarge
  · obtain ⟨s, hs, hdrop⟩ := h1.2 n hsmall
    exact not_lt_of_ge (hge s (by omega)) hdrop
  · exact hcore n t hn hlarge hge ho17 he27 ht44 hfarey1 hfarey2 hlow
      (h1.1 n e o (by omega) hlow hup)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2
