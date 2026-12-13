import OMAReductions.R_Erdos396_erdos_396_R40

open Finset

private theorem carry_iff {n x m : ℕ} (hx : x ≤ n) (hm : 0 < m) :
    m ≤ x%m + (n-x)%m ↔ n%m < x%m := by
  have h := Nat.mod_add_mod_eq (a := x) (b := n-x) (c := m)
  rw [Nat.add_sub_of_le hx] at h
  have hlt := Nat.mod_lt (n-x) hm
  by_cases h' : x%m + (n-x)%m < m <;> simp [h'] at h <;> omega

private def dom (p n : ℕ) := Ico 1 (Nat.log p (2*n) + 1)

private theorem borrows {k n p : ℕ} (hkn : k < n) (hp : p.Prime) :
    (n.choose (k+1)).factorization p = ((dom p n).filter (fun j => n % p^j < (k+1) % p^j)).card := by
  unfold dom
  rw [Nat.factorization_choose hp (Nat.succ_le_of_lt hkn) (by
    exact (Nat.log_mono_right (by omega : n ≤ 2*n)).trans_lt (Nat.lt_succ_self _))]
  congr 1
  ext j
  simp only [mem_filter]
  rw [carry_iff (Nat.succ_le_of_lt hkn) (pow_pos hp.pos _)]

private theorem doubles {n p : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p = ((dom p n).filter (fun j => p^j ≤ 2*(n % p^j))).card := by
  unfold dom
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
  simp [two_mul]

private theorem big_desc {k n p : ℕ} (hk : k < n) (hp : p.Prime) (hb : 2*(k+1) ≤ p) :
    (n.descFactorial (k+1)).factorization p = ((dom p n).filter fun j => n % p^j < k+1).card := by
  have hp' : k+1 < p := by omega
  have hd : ¬ p ∣ (k+1).factorial := by
    rw [hp.dvd_factorial]
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul (Nat.factorial_ne_zero _)
    (Nat.choose_ne_zero (Nat.succ_le_of_lt hk))]
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hd, zero_add, borrows hk hp]
  congr 1
  ext j
  simp only [mem_filter]
  constructor <;> intro ⟨hj, h⟩ <;> refine ⟨hj, ?_⟩ <;> try
    have hj' : 1 ≤ j := (mem_Ico.mp hj).1
    have hpow : p ≤ p^j := by simpa using Nat.pow_le_pow_right hp.pos hj'
    rwa [Nat.mod_eq_of_lt (hp'.trans_le hpow)] at *

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n p hk hp; exact borrows hk hp
  · intro k n p hk hp hb
    have hs : (n.descFactorial (k+1)).factorization p + n.centralBinom.factorization p ≤ Nat.log p (2*n) := by
      rw [big_desc hk hp hb, doubles hp]
      have hdis : Disjoint ((dom p n).filter (fun j => n%p^j < k+1))
          ((dom p n).filter (fun j => p^j ≤ 2*(n%p^j))) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        have h := mem_filter.mp hj
        have h' := (mem_filter.mp hj').2
        have hpos : 1 ≤ j := (mem_Ico.mp h.1).1
        have hpow : p ≤ p^j := by simpa using Nat.pow_le_pow_right hp.pos hpos
        omega
      rw [← Finset.card_union_of_disjoint hdis]
      have h' := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
        ((dom p n).filter (fun j => n%p^j < k+1)) ∪ ((dom p n).filter (fun j => p^j ≤ 2*(n%p^j))) ⊆ dom p n)
      simpa [dom, Nat.card_Ico] using h'
    refine ⟨hs, fun hv => ?_⟩
    exact Nat.pow_le_of_le_log (by omega) (by omega)
  · intro k n hk
    rw [← Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr (by omega)).ne'
      (Nat.centralBinom_ne_zero _)]
    constructor
    · intro h
      exact ⟨fun p hp _ => h p hp, fun p hp hb => by simpa only [big_desc hk hp hb, doubles hp, dom] using h p hp⟩
    · rintro ⟨hsmall, hbig⟩ p hp
      by_cases h : p < 2*(k+1)
      · exact hsmall p hp h
      · simpa only [big_desc hk hp (le_of_not_gt h), doubles hp, dom] using hbig p hp (le_of_not_gt h)
