import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1

/-! A prime in the top third via comparison of two binomial coefficients. -/
open Nat Finset

namespace Interval288

private lemma transfer {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hs : 6*n < p^2)
    (lo : n < p) (hi : p ≤ 4*n) :
    (choose (6*n) (2*n)).factorization p ≤ (choose (3*n) n).factorization p := by
  rw [factorization_choose hp (by omega) (log_lt_of_lt_pow (by omega) hs),
      factorization_choose hp (by omega) (log_lt_of_lt_pow (by omega)
        (show 3*n < p^2 by omega))]
  apply card_le_card
  intro i h
  simp only [mem_filter, mem_Ico] at h ⊢
  obtain rfl : i = 1 := by omega
  refine ⟨h.1, ?_⟩
  simp only [pow_one, show 6*n-2*n = 4*n by omega, show 3*n-n = 2*n by omega,
    Nat.mod_eq_of_lt lo] at h ⊢
  by_cases a : 2*n < p
  · rw [Nat.mod_eq_of_lt a] at h ⊢
    rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have e : 2*n % p = 2*n-p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at h ⊢
    by_contra! bad
    rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    omega

private lemma growth (k : ℕ) (hk : 32 ≤ k) : (8*k+8)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

private lemma estimate (n r : ℕ) (hn : 10964 ≤ n)
    (hr : r ≤ ((range (Nat.sqrt (6*n)+1)).filter Nat.Prime).card + 3) :
    2*n * ((6*n)^r * 4^n) < 6^n := by
  let t := Nat.sqrt (6*n)
  have ht : 256 ≤ t := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hc := SylvesterSchurOMA.three_pc_lt (k := t) (by omega)
  change r ≤ ((range (t+1)).filter Nat.Prime).card + 3 at hr
  have he : 6*n ≤ 2^(t/8) := by
    refine le_trans ?_ (growth _ (by omega))
    exact (Nat.lt_succ_sqrt' (6*n)).le.trans (Nat.pow_le_pow_left (by change t+1 ≤ _; omega) 2)
  have hx : t/8 * (r+1) ≤ n/2 := by
    have hs : t^2 ≤ 6*n := Nat.sqrt_le' _
    have h := Nat.mul_le_mul (show 8*(t/8) ≤ t by omega) (show 2*(r+1) ≤ t by omega)
    nlinarith [Nat.mod_add_div n 2, Nat.mod_lt n (by decide : 0 < 2)]
  calc
    _ ≤ (6*n)^(r+1) * 4^n := by rw [pow_succ', ← mul_assoc]; gcongr; omega
    _ ≤ (2^(t/8))^(r+1) * 4^n := by gcongr
    _ ≤ 2^(n/2) * 4^n := by rw [← pow_mul]; gcongr ; norm_num
    _ < 6^n := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [mul_pow, ← pow_mul, pow_right_comm 4, pow_right_comm 6]
      calc
        _ ≤ 2^n * (4^2)^n := by gcongr <;> omega
        _ < _ := by rw [← mul_pow]; exact Nat.pow_lt_pow_left (by decide) (by omega)

end Interval288

open Interval288

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H1 := by
  intro b hb
  let n := b / 6
  have hn : 10964 ≤ n := by unfold n; omega
  have hb' : 6*n ≤ b ∧ b < 6*n+6 := by unfold n; omega
  by_contra! no
  let A := choose (3*n) n
  have ha : 0 < A := choose_pos (by omega)
  have lower : 6^n ≤ 2*n*A := by
    have h := SylvesterSchurOMA.lower_bound (N := 3*n) (k := n) (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*n)^n by positivity)
    calc
      _ = 4^n * (3*n)^n := by rw [← mul_pow, ← mul_pow]; ring
      _ ≤ _ := h.trans (by unfold A; exact le_of_eq (by ring))
  have square : A*A ≤ choose (6*n) (2*n) := by
    rw [show 6*n = 3*n+3*n by omega, Nat.add_choose_eq]
    refine Finset.single_le_sum (f := fun ij : ℕ × ℕ => choose (3*n) ij.1 * choose (3*n) ij.2) (a := (n,n)) (fun _ _ => Nat.zero_le _) ?_
    simp [two_mul]
  let S := range (6*n+1)
  let B := ((range (Nat.sqrt (6*n)+1)).filter Nat.Prime) ∪ Icc (4*n+1) (4*n+3)
  have cardB : B.card ≤ ((range (Nat.sqrt (6*n)+1)).filter Nat.Prime).card + 3 := by
    apply (Finset.card_union_le _ _).trans
    rw [Nat.card_Icc]
    omega
  let T := S.filter fun p => p ∉ B
  have bound : choose (6*n) (2*n) ≤ (6*n)^B.card * (4^n*A) := by
    rw [← Nat.prod_pow_factorization_choose _ _ (by omega),
      ← Finset.prod_filter_mul_prod_filter_not S (· ∈ B)]
    apply Nat.mul_le_mul
    · calc
        _ ≤ ∏ _p ∈ S.filter (· ∈ B), 6*n :=
          Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega)
        _ ≤ _ := by
          rw [prod_const]
          exact Nat.pow_le_pow_right (by omega) (card_le_card fun _ h => (mem_filter.mp h).2)
    calc
      _ ≤ ∏ p ∈ T, (if p.Prime ∧ p ≤ n then p else 1) * p ^ A.factorization p := by
        apply Finset.prod_le_prod'
        intro p h
        simp only [S, B, mem_filter, mem_range, mem_union, mem_Icc] at h
        by_cases hp : p.Prime
        · have hs : 6*n < p^2 := Nat.sqrt_lt'.mp (by by_contra! hle; exact h.2 (.inl ⟨by omega, hp⟩))
          have hi : p ≤ 4*n := by have := no p hp (by omega); omega
          have pos := hp.pos
          by_cases lo : p ≤ n
          · rw [if_pos ⟨hp, lo⟩]
            calc
              _ ≤ p^1 := Nat.pow_le_pow_right pos (Nat.factorization_choose_le_one hs)
              _ ≤ _ := by rw [pow_one]; exact Nat.le_mul_of_pos_right _ (by positivity)
          · rw [if_neg (by tauto), one_mul]
            exact Nat.pow_le_pow_right pos (transfer (by omega) hp hs (by omega) hi)
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp, hp]
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
        apply Nat.mul_le_mul
        · apply le_trans _ (primorial_le_four_pow n)
          change _ ≤ ∏ p ∈ (range (n+1)).filter Nat.Prime, p
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p h
            have hh := (mem_filter.mp h).2
            exact mem_filter.mpr ⟨mem_range.mpr (by omega), hh.1⟩
          · exact fun p h _ => (mem_filter.mp h).2.pos
        · apply le_trans (b := ∏ p ∈ S, p ^ A.factorization p)
          · apply Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
            intro p _ _
            by_cases hp : p.Prime
            · exact Nat.one_le_pow _ _ hp.pos
            · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
          · apply le_of_eq
            conv_rhs => unfold A; rw [← Nat.prod_pow_factorization_choose _ _ (by omega)]
            symm
            apply Finset.prod_subset
            · exact range_mono (by omega)
            · intro p _ h
              rw [mem_range] at h
              rw [Nat.factorization_choose_eq_zero_of_lt (by omega), pow_zero]
  have le : A ≤ (6*n)^B.card * 4^n := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [mul_assoc]
    exact square.trans bound
  exact (estimate n B.card hn cardB).not_ge (lower.trans (Nat.mul_le_mul_left _ le))
