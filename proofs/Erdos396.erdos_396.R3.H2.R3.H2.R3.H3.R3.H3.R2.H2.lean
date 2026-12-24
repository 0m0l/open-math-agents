import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2

/-!
# Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R2.H2

Kummer's theorem (padicValNat_choose') counts the carries of n + n in base p. If p^e divides
n + 1, the last e digits of n are p - 1, so there are at least e carries. For n = p^e - 1 there
are exactly e, and for n = p^e - 1 + p^L with L > e there are at most e + 1.
When k + 1 < p^e, the valuation of n - i equals that of i + 1 for i at most k, because their sum
is a multiple of p^e. The block sum is then the valuation of (k + 1)!.
Conversely, if p^e is at most k + 1, the term i = p^e - 1 of n = p^e - 1 + p^L is p^L. Its
valuation L exceeds e + 1. Taking n = p^e - 1 bounds the valuation of (k + 1)! by e.
-/

open Finset

private theorem mod_of_dvd_succ {q n : ℕ} (hq : 0 < q) (h : q ∣ n + 1) : n % q = q - 1 := by
  have hr : n % q < q := Nat.mod_lt _ hq
  have h2 : (n % q + 1) % q = 0 := by
    rw [Nat.mod_add_mod]
    first
      | exact Nat.mod_eq_zero_of_dvd h
      | exact (Nat.dvd_iff_mod_eq_zero ..).mp h
      | exact Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ hq)
  rcases Nat.lt_or_ge (n % q + 1) q with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h2
    omega
  · omega

private theorem lower (p n e : ℕ) (hp : p.Prime) (h : p ^ e ∣ n + 1) :
    e ≤ padicValNat p n.centralBinom := by
  have := Fact.mk hp
  have hc := padicValNat_choose' (p := p) (n := n) (k := n)
    (b := max (Nat.log p (n + n)) e + 1) (by omega)
  rw [show n.centralBinom = (n + n).choose n by rw [Nat.centralBinom, two_mul], hc]
  calc e = (Ico 1 (e + 1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hi.1, by omega⟩, ?_⟩
      have hq : 2 ≤ p ^ i := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
      have hd : p ^ i ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans h
      have := mod_of_dvd_succ (by omega) hd
      omega

private theorem upper (p n : ℕ) (hp : p.Prime) (T : Finset ℕ)
    (hT : ∀ i, 1 ≤ i → i ∉ T → n % p ^ i + n % p ^ i < p ^ i) :
    padicValNat p n.centralBinom ≤ T.card := by
  have := Fact.mk hp
  have hc := padicValNat_choose' (p := p) (n := n) (k := n) (b := Nat.log p (n + n) + 1) (by omega)
  rw [show n.centralBinom = (n + n).choose n by rw [Nat.centralBinom, two_mul], hc]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Ico] at hi
  by_contra hiT
  have := hT i hi.1.1 hiT
  omega

private theorem caseA (p e : ℕ) (hp : p.Prime) : padicValNat p (p ^ e - 1).centralBinom ≤ e := by
  have hu := upper p (p ^ e - 1) hp (Ico 1 (e + 1)) (by
    intro i hi1 hiT
    simp only [Finset.mem_Ico, not_and, not_lt] at hiT
    have hie : e + 1 ≤ i := hiT hi1
    have h1 : p ^ e * 2 ≤ p ^ i := by
      calc p ^ e * 2 ≤ p ^ e * p := Nat.mul_le_mul_left _ hp.two_le
        _ = p ^ (e + 1) := (pow_succ p e).symm
        _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hie
    have h0 : 0 < p ^ e := pow_pos hp.pos e
    rw [Nat.mod_eq_of_lt (by omega)]
    omega)
  simpa using hu

private theorem caseB (p e L : ℕ) (hp : p.Prime) (heL : e + 1 ≤ L) :
    padicValNat p (p ^ e - 1 + p ^ L).centralBinom ≤ e + 1 := by
  have hp2 := hp.two_le
  have h0 : 0 < p ^ e := pow_pos hp.pos e
  have hA : p ^ e * 2 ≤ p ^ L := by
    calc p ^ e * 2 ≤ p ^ e * p := Nat.mul_le_mul_left _ hp2
      _ = p ^ (e + 1) := (pow_succ p e).symm
      _ ≤ p ^ L := Nat.pow_le_pow_right hp.pos heL
  have hu := upper p (p ^ e - 1 + p ^ L) hp (Ico 1 (e + 1) ∪ {L + 1}) (by
    intro i hi1 hiT
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, not_or, not_and,
      not_lt] at hiT
    have hie : e + 1 ≤ i := hiT.1 hi1
    have hiL : i ≠ L + 1 := hiT.2
    have h1 : p ^ e * 2 ≤ p ^ i := by
      calc p ^ e * 2 ≤ p ^ e * p := Nat.mul_le_mul_left _ hp2
        _ = p ^ (e + 1) := (pow_succ p e).symm
        _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hie
    rcases Nat.lt_or_ge L i with hLi | hiL'
    · have h2 : p ^ L * 2 * 2 ≤ p ^ i := by
        calc p ^ L * 2 * 2 ≤ p ^ L * p * p := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) hp2
          _ = p ^ (L + 2) := by ring
          _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos (by omega)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hsplit : p ^ e - 1 + p ^ L = p ^ e - 1 + p ^ i * p ^ (L - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hiL']
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega)
  calc _ ≤ _ := hu
    _ ≤ (Ico 1 (e + 1)).card + ({L + 1} : Finset ℕ).card := Finset.card_union_le _ _
    _ = e + 1 := by simp

private theorem val_eq {p e a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (hbe : b < p ^ e)
    (h : p ^ e ∣ a + b) : padicValNat p a = padicValNat p b := by
  have := Fact.mk hp
  have hbt : p ^ padicValNat p b ∣ b := pow_padicValNat_dvd
  have hte : padicValNat p b < e := by
    by_contra hc
    push Not at hc
    have h1 : p ^ e ≤ p ^ padicValNat p b := Nat.pow_le_pow_right hp.pos hc
    have h2 : p ^ padicValNat p b ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hbt
    omega
  have hta : p ^ padicValNat p b ∣ a :=
    (Nat.dvd_add_left hbt).mp ((Nat.pow_dvd_pow p hte.le).trans h)
  apply le_antisymm
  · by_contra hc
    push Not at hc
    have h1 : p ^ (padicValNat p b + 1) ∣ a := (padicValNat_dvd_iff_le ha).mpr hc
    have h2 : p ^ (padicValNat p b + 1) ∣ a + b := (Nat.pow_dvd_pow p hte).trans h
    have h3 := (padicValNat_dvd_iff_le hb).mp ((Nat.dvd_add_right h1).mp h2)
    omega
  · exact (padicValNat_dvd_iff_le ha).mp hta

private theorem fact_val (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  have := Fact.mk hp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero m), add_comm]

private theorem sum_eq (p e k n : ℕ) (hp : p.Prime) (hkn : k < n) (hlt : k + 1 < p ^ e)
    (h : p ^ e ∣ n + 1) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (k + 1).factorial := by
  rw [← fact_val p hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  exact val_eq (e := e) hp (by omega) (by omega) (by omega)
    (by rw [show n - i + (i + 1) = n + 1 by omega]; exact h)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2.H2 := by
  intro k p e hp
  have := Fact.mk hp
  have hp2 := hp.two_le
  have h0 : 0 < p ^ e := pow_pos hp.pos e
  constructor
  · intro H
    have hlt : k + 1 < p ^ e := by
      by_contra hge
      push Not at hge
      have hL2 : e + k + 2 < 2 ^ (e + k + 2) := by
        first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow _ | exact Nat.lt_pow_self (by norm_num)
      have hL3 : 2 ^ (e + k + 2) ≤ p ^ (e + k + 2) := Nat.pow_le_pow_left hp2 _
      have hn : k < p ^ e - 1 + p ^ (e + k + 2) := by omega
      have hdvd : p ^ e ∣ p ^ e - 1 + p ^ (e + k + 2) + 1 := by
        have : p ^ e - 1 + p ^ (e + k + 2) + 1 = p ^ e * (1 + p ^ (k + 2)) := by
          rw [mul_add, mul_one, ← pow_add, show e + (k + 2) = e + k + 2 by omega]
          omega
        rw [this]
        exact Dvd.intro _ rfl
      have h1 := H _ hn hdvd
      have h2 := caseB p e (e + k + 2) hp (by omega)
      have hmem : p ^ e - 1 ∈ range (k + 1) := by
        rw [Finset.mem_range]
        omega
      have h3 := Finset.single_le_sum
        (f := fun i => padicValNat p (p ^ e - 1 + p ^ (e + k + 2) - i))
        (fun i _ => Nat.zero_le _) hmem
      simp only [Nat.add_sub_cancel_left, padicValNat.prime_pow] at h3
      omega
    refine ⟨hlt, ?_⟩
    have h1 := H (p ^ e - 1) (by omega) (by rw [Nat.sub_add_cancel h0])
    rw [sum_eq p e k (p ^ e - 1) hp (by omega) hlt (by rw [Nat.sub_add_cancel h0])] at h1
    have := caseA p e hp
    omega
  · rintro ⟨hlt, hfac⟩ n hkn hdvd
    rw [sum_eq p e k n hp hkn hlt hdvd]
    exact hfac.trans (lower p n e hp hdvd)
