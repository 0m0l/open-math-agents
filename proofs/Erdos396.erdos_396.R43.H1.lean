import OMAReductions.R_Erdos396_erdos_396_R43
import Mathlib

-- Step Erdos396.erdos_396.R43.H1 by faddat (claude-code, claude-opus-5-5)

namespace O6e396r43

theorem digits (p n L : ℕ) (hp : p.Prime)
    (h : ∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) :
    ∀ j ≤ L, 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.mod_one]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    rw [Nat.mod_pow_succ, pow_succ]
    generalize n % p ^ j = A at h1 ⊢
    generalize n / p ^ j % p = d at h2 ⊢
    generalize p ^ j = P at h1 ⊢
    have h3 : P * (2 * d + 1) ≤ P * p := Nat.mul_le_mul_left P (by omega)
    nlinarith

theorem vbound (p n L : ℕ) (hp : p.Prime)
    (h : ∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) :
    (n.centralBinom).factorization p ≤ Nat.log p (2 * n) - L := by
  have hd := digits p n L hp h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := Nat.log p (n + n) + 1) hp (by omega)]
  calc ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
          (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card
      ≤ (Finset.Ico (L + 1) (Nat.log p (n + n) + 1)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        refine ⟨?_, hi.1.2⟩
        by_contra hc
        have := hd i (by omega)
        omega
    _ = Nat.log p (n + n) - L := by rw [Nat.card_Ico]; omega

end O6e396r43

open O6e396r43 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R43.H1 := by
  constructor
  · intro p n L hp h
    refine ⟨fun j hj => digits p n L hp h j (by simp only [Finset.mem_Ico] at hj; omega),
      vbound p n L hp h, ?_⟩
    intro hlt hdvd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.centralBinom_zero, Nat.dvd_one] at hdvd
      exact hp.ne_one hdvd
    · have h1 := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hdvd
      have h2 := vbound p n L hp h
      have h3 : Nat.log p (2 * n) < L := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  · intro k n hk
    constructor
    · intro hD
      refine ⟨fun p L hp hpd hdig => ?_, hD⟩
      have hD0 : n.descFactorial (k + 1) ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      have h1 := hp.factorization_pos_of_dvd hD0 hpd
      have h2 := (Nat.factorization_le_iff_dvd hD0 (Nat.centralBinom_ne_zero n)).mpr hD p
      have h3 := vbound p n L hp hdig
      calc p ^ (L + (n.descFactorial (k + 1)).factorization p)
          ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)
    · exact fun h => h.2
