import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1

-- Proof of OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1.H3:
-- (1) Every term among a(1), ..., a(66) has decimal digit sum + 1 ≤ 19 (max is 19 at a(66) = 99),
--     certified via a fueled decimal digit sum and a kernel-decidable table check.
--     Hence any first trigger for a prime p > 19 occurs at index i ≥ 66.
-- (2) At the first trigger i for a prime p > 19, p has not appeared among a(1), ..., a(i+1)
--     (otherwise some earlier divisor d ∣ p would force d = p by primality and positivity of
--     digit sums, contradicting minimality of i). Thus p is the least unused positive multiple
--     of p, giving a(i+2) = p.

private def prefix66 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 14, 18, 20, 15, 21, 28, 11,
   27, 30, 32, 36, 40, 25, 48, 13, 35, 45, 50, 42, 49, 56, 60, 63, 70, 64, 22, 55,
   33, 77, 75, 26, 54, 80, 72, 90, 100, 34, 88, 17, 81, 110, 39, 52, 96, 112, 65, 84,
   78, 128, 108, 120, 44, 99]

private def dsum (n : ℕ) : ℕ := n % 10 + (n / 10) % 10 + (n / 10 / 10) % 10

private lemma dsum_eq_digits_sum {n : ℕ} (hn : n < 1000) :
    (Nat.digits 10 n).sum = dsum n := by
  unfold dsum
  by_cases h0 : n = 0
  · subst h0
    simp
  · rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), List.sum_cons]
    by_cases h1 : n / 10 = 0
    · simp [h1]
    · rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n / 10), List.sum_cons]
      by_cases h2 : n / 10 / 10 = 0
      · simp [h2]
      · rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n / 10 / 10), List.sum_cons]
        have h3 : n / 10 / 10 / 10 = 0 := by omega
        simp [h3]
        omega

private def checkPrev (l : List ℕ) (d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => l.contains ((k + 1) * d) && checkPrev l d k

private lemma checkPrev_sound {l : List ℕ} {d q : ℕ} (h : checkPrev l d q = true) :
    ∀ k : ℕ, 0 < k → k ≤ q → k * d ∈ l := by
  induction q with
  | zero =>
    intro k hk hle
    omega
  | succ q ih =>
    simp only [checkPrev, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    intro k hk hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h.1
    · exact ih h.2 k hk (by omega)

private def stepOk (l : List ℕ) (v : ℕ) : Bool :=
  let d := dsum (l.headD 0) + 1
  decide (l.headD 0 < 1000) &&
    decide (0 < v) &&
    !l.contains v &&
    decide (v % d = 0) &&
    checkPrev l d (v / d - 1)

private def checkTableAux : List ℕ → List ℕ → Bool
  | _, [] => true
  | rev, v :: rest => stepOk rev v && checkTableAux (v :: rev) rest

private lemma next_eq_of_stepOk {l : List ℕ} {v : ℕ} (h : stepOk l v = true) :
    OMA.S_oeis_a380494.next l = v := by
  unfold stepOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨hlt, hpos⟩, hnot⟩, hmod⟩, hprev⟩ := h
  set d := dsum (l.headD 0) + 1
  have hd : (Nat.digits 10 (l.headD 0)).sum + 1 = d := by
    rw [dsum_eq_digits_sum hlt]
  have hdvd : d ∣ v := Nat.dvd_of_mod_eq_zero hmod
  unfold OMA.S_oeis_a380494.next
  rw [hd]
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpos, hnot, hdvd⟩
  · have hmem :
        sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ d ∣ m} ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ d ∣ m} :=
      Nat.sInf_mem ⟨v, hpos, hnot, hdvd⟩
    by_contra hlt'
    obtain ⟨k, hk⟩ := hmem.2.2
    have hkm : k * d = sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ d ∣ m} := by
      rw [mul_comm, ← hk]
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      have := hmem.1
      omega
    have hk_le : k ≤ v / d - 1 := by
      have hv_eq : v = d * (v / d) := (Nat.mul_div_cancel' hdvd).symm
      have hkl : k * d < (v / d) * d := by
        rw [hkm, Nat.mul_comm (v / d) d, ← hv_eq]
        omega
      have hklt : k < v / d := Nat.lt_of_mul_lt_mul_right hkl
      omega
    exact hmem.2.1 (hkm ▸ checkPrev_sound hprev k hkpos hk_le)

private lemma checkTable_sound :
    ∀ (k : ℕ) (rev rest : List ℕ),
      OMA.S_oeis_a380494.terms k = rev →
      checkTableAux rev rest = true →
      ∀ j : ℕ, j < rest.length →
        OMA.S_oeis_a380494.terms (k + 1 + j) = (rest.take (j + 1)).reverse ++ rev := by
  intro k rev rest hrev hok
  induction rest generalizing k rev with
  | nil =>
    intro j hj
    simp at hj
  | cons v rest ih =>
    simp only [checkTableAux, Bool.and_eq_true] at hok
    have hstep : OMA.S_oeis_a380494.next rev = v := next_eq_of_stepOk hok.1
    have hnext : OMA.S_oeis_a380494.terms (k + 1) = v :: rev := by
      simp [OMA.S_oeis_a380494.terms, hrev, hstep]
    intro j hj
    cases j with
    | zero =>
      simpa using hnext
    | succ j' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      have hrec := ih (k + 1) (v :: rev) hnext hok.2 j' hj
      have hidx : k + 1 + (j' + 1) = k + 1 + 1 + j' := by omega
      rw [hidx, hrec]
      simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]

private lemma prefix66_ok : checkTableAux [1] prefix66.tail = true := rfl

private lemma prefix66_bound :
    ∀ x ∈ prefix66, x < 1000 ∧ dsum x + 1 ≤ 19 := by
  decide

private lemma terms_length (k : ℕ) : (OMA.S_oeis_a380494.terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [OMA.S_oeis_a380494.terms, ih]

private lemma a_succ_succ (k : ℕ) :
    OMA.S_oeis_a380494.a (k + 2) = OMA.S_oeis_a380494.next (OMA.S_oeis_a380494.terms k) := by
  unfold OMA.S_oeis_a380494.a
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false]
  change ((OMA.S_oeis_a380494.terms (k + 2)).reverse).getD (k + 1) 0 =
    OMA.S_oeis_a380494.next (OMA.S_oeis_a380494.terms k)
  rw [show OMA.S_oeis_a380494.terms (k + 2) =
      OMA.S_oeis_a380494.next (OMA.S_oeis_a380494.terms (k + 1)) ::
        OMA.S_oeis_a380494.terms (k + 1) from rfl,
    List.reverse_cons]
  have hlen1 : (OMA.S_oeis_a380494.terms (k + 1)).reverse.length = k + 2 := by
    rw [List.length_reverse, terms_length]
  rw [List.getD_append _ _ _ _ (by omega)]
  rw [show OMA.S_oeis_a380494.terms (k + 1) =
      OMA.S_oeis_a380494.next (OMA.S_oeis_a380494.terms k) ::
        OMA.S_oeis_a380494.terms k from rfl,
    List.reverse_cons]
  have hlen0 : (OMA.S_oeis_a380494.terms k).reverse.length = k + 1 := by
    rw [List.length_reverse, terms_length]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hlen0]

private lemma a_succ_eq_headD (k : ℕ) :
    OMA.S_oeis_a380494.a (k + 1) = (OMA.S_oeis_a380494.terms k).headD 0 := by
  cases k with
  | zero =>
    unfold OMA.S_oeis_a380494.a
    simp [OMA.S_oeis_a380494.terms, List.reverse_cons]
  | succ m =>
    rw [a_succ_succ m]
    rfl

private lemma next_mem (l : List ℕ) :
    0 < OMA.S_oeis_a380494.next l ∧
    OMA.S_oeis_a380494.next l ∉ l ∧
    ((Nat.digits 10 (l.headD 0)).sum + 1) ∣ OMA.S_oeis_a380494.next l := by
  unfold OMA.S_oeis_a380494.next
  have hne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ ((Nat.digits 10 (l.headD 0)).sum + 1) ∣ m}).Nonempty := by
    set d := (Nat.digits 10 (l.headD 0)).sum + 1
    refine ⟨d * (l.sum + 1), by positivity, ?_, dvd_mul_right d _⟩
    intro hmem
    have hle : d * (l.sum + 1) ≤ l.sum := List.le_sum_of_mem hmem
    have hge : l.sum + 1 ≤ d * (l.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact Nat.sInf_mem hne

private lemma a_succ_pos (k : ℕ) : 0 < OMA.S_oeis_a380494.a (k + 1) := by
  cases k with
  | zero =>
    unfold OMA.S_oeis_a380494.a
    simp [OMA.S_oeis_a380494.terms, List.reverse_cons]
  | succ m =>
    rw [a_succ_succ m]
    exact (next_mem _).1

private lemma digits_sum_pos {n : ℕ} (hn : 0 < n) : 0 < (Nat.digits 10 n).sum := by
  by_contra h0
  have hsum : (Nat.digits 10 n).sum = 0 := by omega
  have hall : ∀ d ∈ Nat.digits 10 n, d = 0 := by
    intro d hd
    have hle : d ≤ (Nat.digits 10 n).sum := List.le_sum_of_mem hd
    omega
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  exact Nat.getLast_digit_ne_zero 10 (by omega) (hall _ (List.getLast_mem hne))

private lemma mem_terms_iff (k m : ℕ) :
    m ∈ OMA.S_oeis_a380494.terms k ↔ ∃ j ≤ k, OMA.S_oeis_a380494.a (j + 1) = m := by
  induction k with
  | zero =>
    constructor
    · intro hm
      simp [OMA.S_oeis_a380494.terms] at hm
      exact ⟨0, le_rfl, by simp [OMA.S_oeis_a380494.a, OMA.S_oeis_a380494.terms, hm]⟩
    · rintro ⟨j, hj, h⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp [OMA.S_oeis_a380494.a, OMA.S_oeis_a380494.terms] at h ⊢
      exact h.symm
  | succ k ih =>
    constructor
    · intro hm
      rw [show OMA.S_oeis_a380494.terms (k + 1) =
          OMA.S_oeis_a380494.next (OMA.S_oeis_a380494.terms k) ::
            OMA.S_oeis_a380494.terms k from rfl,
        List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact ⟨k + 1, le_rfl, a_succ_succ k⟩
      · obtain ⟨j, hj, h⟩ := ih.mp hm'
        exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rw [show OMA.S_oeis_a380494.terms (k + 1) =
          OMA.S_oeis_a380494.next (OMA.S_oeis_a380494.terms k) ::
            OMA.S_oeis_a380494.terms k from rfl,
        List.mem_cons]
      rcases eq_or_lt_of_le hj with rfl | hlt
      · left
        rw [← h, a_succ_succ k]
      · right
        exact ih.mpr ⟨j, by omega, h⟩

private lemma a_mem_prefix66 {i : ℕ} (hi : i < 66) :
    OMA.S_oeis_a380494.a (i + 1) ∈ prefix66 := by
  cases i with
  | zero =>
    unfold OMA.S_oeis_a380494.a
    simp [OMA.S_oeis_a380494.terms, prefix66]
  | succ j =>
    have hj : j < prefix66.tail.length := by
      have hlen : prefix66.tail.length = 65 := by decide
      omega
    have ht := checkTable_sound 0 [1] prefix66.tail rfl prefix66_ok j hj
    rw [show 0 + 1 + j = j + 1 by omega] at ht
    have hhead : OMA.S_oeis_a380494.a (j + 2) ∈ OMA.S_oeis_a380494.terms (j + 1) := by
      rw [a_succ_eq_headD (j + 1)]
      have hlen_pos : 0 < (OMA.S_oeis_a380494.terms (j + 1)).length := by
        rw [terms_length]; omega
      cases h : OMA.S_oeis_a380494.terms (j + 1) with
      | nil => simp [h] at hlen_pos
      | cons x xs => simp
    rw [ht, List.mem_append] at hhead
    rcases hhead with h1 | h2
    · rw [List.mem_reverse] at h1
      exact List.mem_of_mem_tail (List.mem_of_mem_take h1)
    · simp only [List.mem_singleton] at h2
      rw [show j + 1 + 1 = j + 2 from rfl, h2]
      decide

theorem OMA.solution : OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro p i hp19 _hp113 hp_prime htrig hmin
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hi : i < 66 := by omega
    have hmem : OMA.S_oeis_a380494.a (i + 1) ∈ prefix66 := a_mem_prefix66 hi
    obtain ⟨h1000, hbd⟩ := prefix66_bound _ hmem
    rw [← dsum_eq_digits_sum h1000] at hbd
    omega
  · rw [a_succ_succ i]
    have hp_not_mem : p ∉ OMA.S_oeis_a380494.terms i := by
      intro hmem
      obtain ⟨j, hj, haj⟩ := (mem_terms_iff i p).mp hmem
      cases j with
      | zero =>
        unfold OMA.S_oeis_a380494.a at haj
        simp [OMA.S_oeis_a380494.terms] at haj
        omega
      | succ j' =>
        have hdvd : ((Nat.digits 10 (OMA.S_oeis_a380494.a (j' + 1))).sum + 1) ∣ p := by
          rw [← haj, a_succ_succ j', a_succ_eq_headD j']
          exact (next_mem _).2.2
        rcases hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
        · have hpos := digits_sum_pos (a_succ_pos j')
          omega
        · exact hmin j' (by omega) heq
    have hd :
        (Nat.digits 10 ((OMA.S_oeis_a380494.terms i).headD 0)).sum + 1 = p := by
      rw [← a_succ_eq_headD i]
      exact htrig
    have hnext := next_mem (OMA.S_oeis_a380494.terms i)
    rw [hd] at hnext
    apply le_antisymm
    · unfold OMA.S_oeis_a380494.next
      rw [hd]
      exact Nat.sInf_le ⟨by omega, hp_not_mem, dvd_refl p⟩
    · exact Nat.le_of_dvd hnext.1 hnext.2.2
