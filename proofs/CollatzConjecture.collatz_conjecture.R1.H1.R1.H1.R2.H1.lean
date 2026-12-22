import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2

/-! Modular parity invariance for the finite residue certificate. -/

-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1

private def evenCount (r m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => CollatzConjecture.collatzStep^[i] r % 2 = 0)).card

lemma parity_of_mod_pow_pos {a b d : ℕ} (hd : 1 ≤ d) (h : a % 2 ^ d = b % 2 ^ d) :
    a % 2 = b % 2 := by
  have hdvd : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
  rw [← Nat.mod_mod_of_dvd a hdvd, h, Nat.mod_mod_of_dvd b hdvd]

lemma mod_div_two {a b d : ℕ} (h : a % 2 ^ (d + 1) = b % 2 ^ (d + 1))
    (ha : a % 2 = 0) (hb : b % 2 = 0) : (a / 2) % 2 ^ d = (b / 2) % 2 ^ d := by
  have ha' : a = 2 * (a / 2) := by omega
  have hb' : b = 2 * (b / 2) := by omega
  have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
  rw [ha', hb', hp, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  omega

lemma mod_three_mul_add_one {a b m : ℕ} (h : a % m = b % m) :
    (3 * a + 1) % m = (3 * b + 1) % m := by
  simp [Nat.add_mod, Nat.mul_mod, h]

lemma even_card_mono {x a b : ℕ} (hab : a ≤ b) :
    ((Finset.range a).filter (fun j => collatzStep^[j] x % 2 = 0)).card ≤
    ((Finset.range b).filter (fun j => collatzStep^[j] x % 2 = 0)).card := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hab, hj.2⟩

lemma terras_invariance_aux (n r k m : ℕ) (hmod : n % 2 ^ k = r % 2 ^ k)
    (he : ∀ i < m, ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 0)).card < k) :
    collatzStep^[m] n % 2 ^ (k - ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card) =
      collatzStep^[m] r % 2 ^ (k - ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card) ∧
    ((Finset.range m).filter (fun j => collatzStep^[j] n % 2 = 0)).card =
      ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card ∧
    ((Finset.range m).filter (fun j => collatzStep^[j] n % 2 = 1)).card =
      ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 1)).card := by
  induction m with
  | zero => simpa using hmod
  | succ m ih =>
    obtain ⟨hcong, heq_e, heq_o⟩ := ih (fun i hi => he i (Nat.lt_succ_of_lt hi))
    have hlt_k : ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card < k :=
      he m (Nat.lt_succ_self m)
    have hpar : collatzStep^[m] n % 2 = collatzStep^[m] r % 2 :=
      parity_of_mod_pow_pos (by omega) hcong
    have hm_not : m ∉ Finset.range m := by simp
    have hstep_n : collatzStep^[m + 1] n = collatzStep (collatzStep^[m] n) :=
      Function.iterate_succ_apply' collatzStep m n
    have hstep_r : collatzStep^[m + 1] r = collatzStep (collatzStep^[m] r) :=
      Function.iterate_succ_apply' collatzStep m r
    by_cases hev_r : collatzStep^[m] r % 2 = 0
    · have hev_n : collatzStep^[m] n % 2 = 0 := by omega
      have hne_r : ¬ (collatzStep^[m] r % 2 = 1) := by omega
      have hne_n : ¬ (collatzStep^[m] n % 2 = 1) := by omega
      have her' : ((Finset.range (m + 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card =
          ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hev_r, Finset.card_insert_of_notMem]
        simp [hm_not]
      have hen' : ((Finset.range (m + 1)).filter (fun j => collatzStep^[j] n % 2 = 0)).card =
          ((Finset.range m).filter (fun j => collatzStep^[j] n % 2 = 0)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hev_n, Finset.card_insert_of_notMem]
        simp [hm_not]
      have hor' : ((Finset.range (m + 1)).filter (fun j => collatzStep^[j] r % 2 = 1)).card =
          ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 1)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hne_r]
      have hon' : ((Finset.range (m + 1)).filter (fun j => collatzStep^[j] n % 2 = 1)).card =
          ((Finset.range m).filter (fun j => collatzStep^[j] n % 2 = 1)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hne_n]
      rw [her', hen', hor', hon', hstep_n, hstep_r, collatzStep_even hev_n, collatzStep_even hev_r]
      refine ⟨?_, by omega, heq_o⟩
      set d := k - (((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card + 1)
      have hd : k - ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card = d + 1 := by
        dsimp [d]; omega
      rw [hd] at hcong
      exact mod_div_two hcong hev_n hev_r
    · have hodd_r : collatzStep^[m] r % 2 = 1 := by omega
      have hodd_n : collatzStep^[m] n % 2 = 1 := by omega
      have hne_n : ¬ (collatzStep^[m] n % 2 = 0) := by omega
      have her' : ((Finset.range (m + 1)).filter (fun j => collatzStep^[j] r % 2 = 0)).card =
          ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 0)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hev_r]
      have hen' : ((Finset.range (m + 1)).filter (fun j => collatzStep^[j] n % 2 = 0)).card =
          ((Finset.range m).filter (fun j => collatzStep^[j] n % 2 = 0)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hne_n]
      have hor' : ((Finset.range (m + 1)).filter (fun j => collatzStep^[j] r % 2 = 1)).card =
          ((Finset.range m).filter (fun j => collatzStep^[j] r % 2 = 1)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hodd_r, Finset.card_insert_of_notMem]
        simp [hm_not]
      have hon' : ((Finset.range (m + 1)).filter (fun j => collatzStep^[j] n % 2 = 1)).card =
          ((Finset.range m).filter (fun j => collatzStep^[j] n % 2 = 1)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hodd_n, Finset.card_insert_of_notMem]
        simp [hm_not]
      rw [her', hen', hor', hon', hstep_n, hstep_r, collatzStep_odd hodd_n, collatzStep_odd hodd_r]
      exact ⟨mod_three_mul_add_one hcong, heq_e, by omega⟩

private lemma check_elim_7 : ∀ r ∈ ([39, 79, 95, 123, 175, 199, 219] : List ℕ),
    65 * 13 ≤ 106 * evenCount r 13 ∧ ∀ i ∈ List.range 13, evenCount r i < 8 := by
  decide

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2.H1 := by
  intro n hn
  have hc := check_elim_7 (n % 256) hn
  have hmod : n % 2 ^ 8 = (n % 256) % 2 ^ 8 := by norm_num
  have he : ∀ i < 13, evenCount (n % 256) i < 8 := by
    intro i hi
    exact hc.2 i (List.mem_range.mpr hi)
  have heq : evenCount n 13 = evenCount (n % 256) 13 := by
    simpa [evenCount] using (terras_invariance_aux n (n % 256) 8 13 hmod he).2.1
  have htarget : 65 * 13 ≤ 106 * evenCount n 13 := by
    rw [heq]
    exact hc.1
  exact ⟨13, by omega, by omega, by simpa [evenCount] using htarget⟩
