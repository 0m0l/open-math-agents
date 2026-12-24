import OMAReductions.R_oeis_a373998_R1_H3_R1

open OMA.S_oeis_a373998

private lemma le_list_sum : ∀ {x : ℕ} {L : List ℕ}, x ∈ L → x ≤ L.sum
  | _, [], h => by cases h
  | _, _ :: _, List.Mem.head _ => Nat.le_add_right _ _
  | _, _ :: _, List.Mem.tail _ h => le_trans (le_list_sum h) (Nat.le_add_left _ _)

private def TermsInv (L : List ℕ) (k : ℕ) : Prop :=
  L.length = k + 4 ∧
  L.Nodup ∧
  (∀ x ∈ L, 0 < x) ∧
  1 < L.getD 0 0 ∧ 1 < L.getD 1 0 ∧ 1 < L.getD 2 0 ∧
  Nat.Coprime (L.getD 0 0) (L.getD 1 0) ∧
  Nat.Coprime (L.getD 0 0) (L.getD 2 0) ∧
  Nat.Coprime (L.getD 1 0) (L.getD 2 0)

private lemma inv_terms (k : ℕ) : TermsInv (terms k) k := by
  induction k with
  | zero =>
    refine ⟨rfl, by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
    intro x hx
    simp [terms] at hx
    omega
  | succ k ih =>
    rcases ih with ⟨hlen, hnod, hpos, h0, h1, h2, hc01, hc02, hc12⟩
    have hshape : ∃ u v w rest, terms k = u :: v :: w :: rest := by
      rcases h : terms k with _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩
      · simp [h] at hlen
      · simp [h] at hlen
      · simp [h] at hlen
      · exact ⟨u, v, w, rest, rfl⟩
    obtain ⟨u, v, w, rest, hL⟩ := hshape
    rw [hL] at hlen hnod hpos h0 h1 h2 hc01 hc02 hc12
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 hc01 hc02 hc12
    let S : Set ℕ :=
      {m : ℕ | 0 < m ∧ m ∉ u :: v :: w :: rest ∧
        Nat.Coprime m u ∧ Nat.Coprime m v ∧
        ∃ x ∈ rest.cons w, 1 < Nat.gcd m x}
    have hS_ne : S.Nonempty := by
      obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes ((u :: v :: w :: rest).sum + 1)
      have hq_pos : 0 < q := hq_prime.pos
      have hu_lt : u < q := by
        have := le_list_sum (L := u :: v :: w :: rest) (x := u) (by simp)
        omega
      have hv_lt : v < q := by
        have := le_list_sum (L := u :: v :: w :: rest) (x := v) (by simp)
        omega
      have hq_cu : Nat.Coprime q u :=
        hq_prime.coprime_iff_not_dvd.mpr fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      have hq_cv : Nat.Coprime q v :=
        hq_prime.coprime_iff_not_dvd.mpr fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      refine ⟨w * q, ?_, ?_, ?_, ?_, w, by simp, ?_⟩
      · exact Nat.mul_pos (by omega) hq_pos
      · intro hmem
        have hle := le_list_sum hmem
        have hwq : q ≤ w * q := Nat.le_mul_of_pos_left q (by omega)
        omega
      · exact Nat.Coprime.mul_left hc02.symm hq_cu
      · exact Nat.Coprime.mul_left hc12.symm hq_cv
      · rw [Nat.gcd_eq_right (dvd_mul_right w q)]
        exact h2
    have hmem_next : next (terms k) ∈ S := by
      have heq : next (terms k) = sInf S := by
        simp [next, hL, S]
      rw [heq]
      exact Nat.sInf_mem hS_ne
    obtain ⟨hm_pos, hm_notmem, hm_cu, hm_cv, x, _, hx_gcd⟩ := hmem_next
    have hm_gt : 1 < next (terms k) :=
      lt_of_lt_of_le hx_gcd (Nat.gcd_le_left x hm_pos)
    rw [hL] at hm_pos hm_notmem hm_cu hm_cv hm_gt
    show TermsInv (next (terms k) :: terms k) (k + 1)
    rw [hL]
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hm_notmem, hnod⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hm_pos
      · exact hpos y hy'
    · simpa using hm_gt
    · simpa using h0
    · simpa using h1
    · simpa using hm_cu
    · simpa using hm_cv
    · simpa using hc01

private lemma a_eq_getElem (k n : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k + 4) :
    a n = (terms k)[k + 4 - n]'(by have := (inv_terms k).1; omega) := by
  induction k with
  | zero =>
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [a, terms]
  | succ k ih =>
    by_cases htop : n = k + 5
    · subst htop
      have hn4 : ¬ (k + 5 ≤ 4) := by omega
      have hsub : k + 5 - 4 = k + 1 := by omega
      simp [a, hn4, hsub, terms]
    · have hle : n ≤ k + 4 := by omega
      have hidx : k + 1 + 4 - n = (k + 4 - n) + 1 := by omega
      rw [ih hle]
      simp [terms, hidx]

theorem OMA.solution : OMA.R_oeis_a373998_R1_H3_R1.H1 := by
  constructor
  · intro n hn
    change 1 ≤ n at hn
    have heq := a_eq_getElem n n hn (by omega)
    have hlen : n + 4 - n < (terms n).length := by have := (inv_terms n).1; omega
    have hmem : (terms n)[n + 4 - n]'hlen ∈ terms n := List.getElem_mem hlen
    have hpos : 0 < a n := by
      rw [heq]
      exact (inv_terms n).2.2.1 _ hmem
    change 1 ≤ a n
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    change 1 ≤ n₁ at hn₁
    change 1 ≤ n₂ at hn₂
    let k := max n₁ n₂
    have hk1 : n₁ ≤ k + 4 := by omega
    have hk2 : n₂ ≤ k + 4 := by omega
    have hlen1 : k + 4 - n₁ < (terms k).length := by have := (inv_terms k).1; omega
    have hlen2 : k + 4 - n₂ < (terms k).length := by have := (inv_terms k).1; omega
    have h1 := a_eq_getElem k n₁ hn₁ hk1
    have h2 := a_eq_getElem k n₂ hn₂ hk2
    have hget : (terms k)[k + 4 - n₁]'hlen1 = (terms k)[k + 4 - n₂]'hlen2 := by
      rw [← h1, ← h2, heq]
    have hidx : k + 4 - n₁ = k + 4 - n₂ :=
      (List.Nodup.getElem_inj_iff (inv_terms k).2.1).mp hget
    omega
