import OMAReductions.R_oeis_a275458_R1

open Finset

namespace A275458H1

lemma cnt (q a r n : ℕ) (hq : 0 < q) (hc : Nat.Coprime 9 q) (hr : r < q) (h : q ∣ 9 * r + a) :
    ((range n).filter (fun k => q ∣ 9 * k + a)).card = n / q + if r < n % q then 1 else 0 := by
  have key : ∀ k, q ∣ 9 * k + a ↔ k ≡ r [MOD q] := by
    intro k
    constructor
    · intro hk
      have h1 : 9 * k + a ≡ 9 * r + a [MOD q] :=
        ((Nat.modEq_zero_iff_dvd).2 hk).trans ((Nat.modEq_zero_iff_dvd).2 h).symm
      have h2 : 9 * k ≡ 9 * r [MOD q] := Nat.ModEq.add_right_cancel' a h1
      exact Nat.ModEq.cancel_left_of_coprime hc.symm h2
    · intro hk
      have h1 : 9 * k + a ≡ 9 * r + a [MOD q] := (hk.mul_left 9).add_right a
      exact (Nat.modEq_zero_iff_dvd).1 (h1.trans ((Nat.modEq_zero_iff_dvd).2 h))
  have h0 := Nat.count_modEq_card n hq r
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt hr] at h0
  rw [← h0]
  congr 1
  apply Finset.filter_congr
  intro k _
  exact key k

lemma core (q n r4 r5 r7 r6 : ℕ) (hq : 0 < q) (hc : Nat.Coprime 9 q)
    (h4 : r4 < q) (h5 : r5 < q) (h7 : r7 < q) (h6 : r6 < q)
    (d4 : q ∣ 9 * r4 + 4) (d5 : q ∣ 9 * r5 + 5) (d7 : q ∣ 9 * r7 + 7) (d6 : q ∣ 9 * r6 + 6)
    (hmin : r4 ≤ r6 ∨ r5 ≤ r6 ∨ r7 ≤ r6) :
    ((range n).filter (fun k => q ∣ 9 * k + 6)).card + 2 * (n / q) ≤
      ((range n).filter (fun k => q ∣ 9 * k + 4)).card +
        ((range n).filter (fun k => q ∣ 9 * k + 5)).card +
        ((range n).filter (fun k => q ∣ 9 * k + 7)).card := by
  rw [cnt q 6 r6 n hq hc h6 d6, cnt q 4 r4 n hq hc h4 d4, cnt q 5 r5 n hq hc h5 d5,
    cnt q 7 r7 n hq hc h7 d7]
  split_ifs <;> omega

lemma perq (q n : ℕ) (hq : 0 < q) (hc : Nat.Coprime 9 q) :
    ((range n).filter (fun k => q ∣ 3 * k + 2)).card +
        2 * ((range n).filter (fun k => q ∣ k + 1)).card ≤
      ((range n).filter (fun k => q ∣ 9 * k + 4)).card +
        ((range n).filter (fun k => q ∣ 9 * k + 5)).card +
        ((range n).filter (fun k => q ∣ 9 * k + 7)).card := by
  have h3 : Nat.Coprime q 3 := (Nat.Coprime.coprime_dvd_left (by norm_num : 3 ∣ 9) hc).symm
  have e6 : (range n).filter (fun k => q ∣ 3 * k + 2) =
      (range n).filter (fun k => q ∣ 9 * k + 6) := by
    apply Finset.filter_congr
    intro k _
    have : 9 * k + 6 = (3 * k + 2) * 3 := by ring
    rw [this, h3.dvd_mul_right]
  rw [e6, Nat.card_multiples]
  have hnd : ¬ 3 ∣ q := by
    intro hd
    have := Nat.Coprime.eq_one_of_dvd h3.symm hd
    omega
  obtain ⟨m, hm⟩ : ∃ m, q = 9 * m + q % 9 := ⟨q / 9, by omega⟩
  have hcl : q % 9 = 1 ∨ q % 9 = 2 ∨ q % 9 = 4 ∨ q % 9 = 5 ∨ q % 9 = 7 ∨ q % 9 = 8 := by omega
  rcases hcl with h | h | h | h | h | h <;> rw [h] at hm
  · exact core q n (4 * m) (5 * m) (7 * m) (6 * m) hq hc (by omega) (by omega) (by omega)
      (by omega) ⟨4, by omega⟩ ⟨5, by omega⟩ ⟨7, by omega⟩ ⟨6, by omega⟩ (by omega)
  · exact core q n (2 * m) (7 * m + 1) (8 * m + 1) (3 * m) hq hc (by omega) (by omega) (by omega)
      (by omega) ⟨2, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨3, by omega⟩ (by omega)
  · exact core q n m (8 * m + 3) (4 * m + 1) (6 * m + 2) hq hc (by omega) (by omega) (by omega)
      (by omega) ⟨1, by omega⟩ ⟨8, by omega⟩ ⟨4, by omega⟩ ⟨6, by omega⟩ (by omega)
  · exact core q n (8 * m + 4) m (5 * m + 2) (3 * m + 1) hq hc (by omega) (by omega) (by omega)
      (by omega) ⟨8, by omega⟩ ⟨1, by omega⟩ ⟨5, by omega⟩ ⟨3, by omega⟩ (by omega)
  · exact core q n (7 * m + 5) (2 * m + 1) m (6 * m + 4) hq hc (by omega) (by omega) (by omega)
      (by omega) ⟨7, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨6, by omega⟩ (by omega)
  · exact core q n (5 * m + 4) (4 * m + 3) (2 * m + 1) (3 * m + 2) hq hc (by omega) (by omega)
      (by omega) (by omega) ⟨5, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by omega)

lemma fac_prod (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (hf : ∀ k, 0 < f k) (n B : ℕ)
    (hB : ∀ k < n, f k < p ^ B) :
    (∏ k ∈ range n, f k).factorization p =
      ∑ j ∈ Ico 1 B, ((range n).filter (fun k => p ^ j ∣ f k)).card := by
  rw [Nat.factorization_prod (fun k _ => (hf k).ne'), Finsupp.finsetSum_apply]
  have h1 : ∀ k ∈ range n, (f k).factorization p = ∑ j ∈ Ico 1 B, if p ^ j ∣ f k then 1 else 0 := by
    intro k hk
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (hf k) (hB k (mem_range.1 hk)),
      Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.card_filter]

def P (d a n : ℕ) : ℕ := ∏ k ∈ range n, (d * k + a)

lemma P_succ (d a n : ℕ) : P d a (n + 1) = P d a n * (d * n + a) := Finset.prod_range_succ _ _

lemma P_pos (d a n : ℕ) (ha : 0 < a) : 0 < P d a n :=
  Finset.prod_pos (fun k _ => by omega)

lemma dvd_main (n : ℕ) :
    P 3 2 n * n.factorial ^ 2 ∣ 3 ^ n * P 9 4 n * P 9 5 n * P 9 7 n := by
  have p2 := P_pos 3 2 n (by norm_num)
  have p4 := P_pos 9 4 n (by norm_num)
  have p5 := P_pos 9 5 n (by norm_num)
  have p7 := P_pos 9 7 n (by norm_num)
  have pf := Nat.factorial_pos n
  have p3 : 0 < 3 ^ n := by positivity
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul p2.ne' (by positivity), Nat.factorization_pow,
    Nat.factorization_mul (by positivity) p7.ne', Nat.factorization_mul (by positivity) p5.ne',
    Nat.factorization_mul p3.ne' p4.ne', Nat.factorization_pow]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h3 : p = 3
  · subst h3
    have z : (P 3 2 n).factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      rw [P, Nat.prime_three.prime.dvd_finsetProd_iff] at hd
      obtain ⟨k, _, hk⟩ := hd
      omega
    have hfac : 2 * (n.factorial).factorization 3 ≤ n := by
      rw [Nat.factorization_def _ Nat.prime_three]
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have := sub_one_mul_padicValNat_factorial (p := 3) n
      omega
    rw [z, Nat.prime_three.factorization_self]
    omega
  · have hcop : ∀ j, Nat.Coprime 9 (p ^ j) := by
      intro j
      have : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm h3)
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9]
      exact Nat.Coprime.pow 2 j this
    have hB : ∀ k < n, 9 * k + 7 < p ^ (9 * n + 8) := by
      intro k hk
      have := Nat.lt_pow_self (n := 9 * n + 8) hp.one_lt
      omega
    have e2 : (P 3 2 n).factorization p = ∑ j ∈ Ico 1 (9 * n + 8),
        ((range n).filter (fun k => p ^ j ∣ 3 * k + 2)).card :=
      fac_prod p hp (fun k => 3 * k + 2) (fun k => by omega) n _
        (fun k hk => by have := hB k hk; omega)
    have e4 : (P 9 4 n).factorization p = ∑ j ∈ Ico 1 (9 * n + 8),
        ((range n).filter (fun k => p ^ j ∣ 9 * k + 4)).card :=
      fac_prod p hp (fun k => 9 * k + 4) (fun k => by omega) n _
        (fun k hk => by have := hB k hk; omega)
    have e5 : (P 9 5 n).factorization p = ∑ j ∈ Ico 1 (9 * n + 8),
        ((range n).filter (fun k => p ^ j ∣ 9 * k + 5)).card :=
      fac_prod p hp (fun k => 9 * k + 5) (fun k => by omega) n _
        (fun k hk => by have := hB k hk; omega)
    have e7 : (P 9 7 n).factorization p = ∑ j ∈ Ico 1 (9 * n + 8),
        ((range n).filter (fun k => p ^ j ∣ 9 * k + 7)).card :=
      fac_prod p hp (fun k => 9 * k + 7) (fun k => by omega) n _
        (fun k hk => by have := hB k hk; omega)
    have e1 : (n.factorial).factorization p = ∑ j ∈ Ico 1 (9 * n + 8),
        ((range n).filter (fun k => p ^ j ∣ k + 1)).card := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      exact fac_prod p hp (fun k => k + 1) (fun k => by omega) n _
        (fun k hk => by have := hB k hk; omega)
    rw [e2, e4, e5, e7, e1]
    have hle : ∑ j ∈ Ico 1 (9 * n + 8), (((range n).filter (fun k => p ^ j ∣ 3 * k + 2)).card +
        2 * ((range n).filter (fun k => p ^ j ∣ k + 1)).card) ≤
        ∑ j ∈ Ico 1 (9 * n + 8), (((range n).filter (fun k => p ^ j ∣ 9 * k + 4)).card +
          ((range n).filter (fun k => p ^ j ∣ 9 * k + 5)).card +
          ((range n).filter (fun k => p ^ j ∣ 9 * k + 7)).card) :=
      Finset.sum_le_sum (fun j _ => perq (p ^ j) n (pow_pos hp.pos j) (hcop j))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    omega

end A275458H1

open A275458H1

theorem OMA.solution : OMA.R_oeis_a275458_R1.H1 := by
  intro b hb0 hrec n
  have key : ∀ n, b n * ((P 3 2 n * n.factorial ^ 2 : ℕ) : ℚ) =
      ((3 ^ n * P 9 4 n * P 9 5 n * P 9 7 n : ℕ) : ℚ) := by
    intro n
    induction n with
    | zero => simp [P, hb0]
    | succ m ih =>
      have h := hrec m
      rw [P_succ, P_succ, P_succ, P_succ, Nat.factorial_succ, pow_succ]
      push_cast at ih h ⊢
      linear_combination ((P 3 2 m : ℚ) * (m.factorial : ℚ) ^ 2) * h +
        3 * (9 * (m : ℚ) + 4) * (9 * m + 5) * (9 * m + 7) * ih
  obtain ⟨c, hc⟩ := dvd_main n
  refine ⟨(c : ℤ), ?_⟩
  have hk := key n
  rw [hc] at hk
  have hD : ((P 3 2 n * n.factorial ^ 2 : ℕ) : ℚ) ≠ 0 := by
    have := P_pos 3 2 n (by norm_num)
    have := Nat.factorial_pos n
    positivity
  have h2 : b n * ((P 3 2 n * n.factorial ^ 2 : ℕ) : ℚ) =
      (c : ℚ) * ((P 3 2 n * n.factorial ^ 2 : ℕ) : ℚ) := by
    rw [hk]; push_cast; ring
  have h3 := mul_right_cancel₀ hD h2
  rw [h3]
  simp
