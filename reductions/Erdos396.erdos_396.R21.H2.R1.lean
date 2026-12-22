import OMAReductions.R_Erdos396_erdos_396_R21

namespace OMA.R_Erdos396_erdos_396_R21_H2_R1

open Finset

/-- A terminal string of maximal digits forces carries throughout the string. -/
def H1 : Prop :=
  ∀ p n a : ℕ, p.Prime → p ^ a ∣ n + 1 →
    a ≤ n.centralBinom.factorization p

/-- Find a block ending just before a multiple of the small prime powers.
For each term divisible by a large prime power, doubling that term must
produce at least as many carries as the exponent of the power. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 4 * k + 2 →
      p ^ (k + 1 + (k + 1).factorial.factorization p) ∣ n + 1) ∧
    (∀ i p a : ℕ, i ≤ k → p.Prime → 4 * k + 2 < p → p ^ a ∣ n - i →
      ∃ S : Finset ℕ, a ≤ S.card ∧
        ∀ j ∈ S, 0 < j ∧ p ^ j ≤ 2 * ((n - i) % p ^ j))

lemma carries {p n : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : ∀ j ∈ S, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)) :
    S.card ≤ n.centralBinom.factorization p := by
  let b := Nat.log p (n + n) + S.sup id + 1
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n + n) < b by unfold b; omega)]
  apply card_le_card
  intro j hj
  obtain ⟨hj0, hjc⟩ := h j hj
  have hjs : j ≤ S.sup id := le_sup (f := id) hj
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj0, by unfold b; omega⟩, by omega⟩

theorem terminal_digits : H1 := by
  intro p n a hp hd
  have hc := carries (n := n) hp (Ico 1 (a + 1))
  rw [Nat.card_Ico, Nat.add_sub_cancel] at hc
  apply hc
  intro j hj
  obtain ⟨hl, hu⟩ := mem_Ico.mp hj
  have hq : 2 ≤ p ^ j := hp.two_le.trans (le_self_pow₀ hp.pos (by omega))
  have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hd
  refine ⟨hl, ?_⟩
  by_contra! hlt
  have he := Nat.mod_eq_zero_of_dvd hdj
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p ^ j by omega),
    Nat.mod_eq_of_lt (show n % p ^ j + 1 < p ^ j by omega)] at he
  omega

/-- Adding fewer than p units to a multiple of p cannot wrap at any
positive power of p, so it preserves each existing carry. -/
lemma shift {x d p j : ℕ} (hp : p.Prime) (hx : p ∣ x) (hd : d < p)
    (hj : 0 < j) : x % p ^ j ≤ (x + d) % p ^ j := by
  have hpow : p ∣ p ^ j := dvd_pow_self _ hj.ne'
  have hpos : 0 < p ^ j := pow_pos hp.pos _
  have hr := Nat.mod_lt x hpos
  have hm : p ∣ x % p ^ j := by
    rw [Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub hx (dvd_mul_of_dvd_left hpow _)
  have hg := Nat.le_of_dvd (show 0 < p ^ j - x % p ^ j by omega) (Nat.dvd_sub hpow hm)
  have hlt := hd.trans_le hg
  have hsum : x % p ^ j + d < p ^ j := by
    rw [Nat.add_comm]
    exact (Nat.add_lt_add_right hlt _).trans_eq (Nat.sub_add_cancel hr.le)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (hd.trans_le (Nat.le_of_dvd hpos hpow)),
    Nat.mod_eq_of_lt hsum]
  exact Nat.le_add_right _ _

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R21.H2 := by
  intro h1 h2 k prog
  obtain ⟨n, hn, hs, hl⟩ := h2 k
  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp hb
    have hd := hs p hp hb
    rw [prog p n hp hn ((pow_dvd_pow p (Nat.le_add_right _ _)).trans hd)]
    exact (Nat.le_add_left _ _).trans (h1 p n _ hp hd)
  intro p hp hb hd
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
  rw [OMA.R_Erdos396_erdos_396_R21.descFactorial_factorization_eq_sum (by omega)]
  have hex : ∃ i ∈ range (k + 1), p ∣ n - i := by
    by_contra! h
    have hv := hp.factorization_pos_of_dvd
      (OMA.R_Erdos396_erdos_396_R21.descFactorial_ne_zero_of_le (by omega)) hd
    rw [OMA.R_Erdos396_erdos_396_R21.descFactorial_factorization_eq_sum (by omega),
      sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd (h i hi))] at hv
    omega
  obtain ⟨i, hi, hdi⟩ := hex
  have hik := mem_range.mp hi
  rw [sum_eq_single_of_mem i hi]
  · obtain ⟨S, hc, hS⟩ := hl i p ((n - i).factorization p) (by omega) hp hb
      ((hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)
    refine hc.trans (carries hp S ?_)
    intro j hj
    obtain ⟨hj0, hjc⟩ := hS j hj
    have hm := shift (d := i + (k + 1)) hp hdi (by omega) hj0
    rw [show n - i + (i + (k + 1)) = n + (k + 1) by omega] at hm
    exact ⟨hj0, by omega⟩
  · intro t ht hne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdt
    have htk := mem_range.mp ht
    rcases lt_or_gt_of_ne hne with h | h
    · have := Nat.le_of_dvd (show 0 < (n - t) - (n - i) by omega) (Nat.dvd_sub hdt hdi)
      omega
    · have := Nat.le_of_dvd (show 0 < (n - i) - (n - t) by omega) (Nat.dvd_sub hdi hdt)
      omega

end OMA.R_Erdos396_erdos_396_R21_H2_R1
