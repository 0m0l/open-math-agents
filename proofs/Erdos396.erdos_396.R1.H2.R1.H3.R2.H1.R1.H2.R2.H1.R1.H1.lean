import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2_H1_R1
import Mathlib

/-!
# Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R2.H1.R1.H1

Proof (proverW64 for @YevhenDiachenko0), valid for every prime `p ≥ 5`.
(a) Kummer (Mathlib `padicValNat_choose'`): `v_p(C(2q,q))` counts the positions `i ≥ 1` with
`p^i ≤ 2 (q mod p^i)`; every base-`p` digit `≥ (p+1)/2` gives such a position, so
`v_p(C(2q,q)) ≥ bigCnt q` (`bigCnt_le`).
(b) Split `q < p^(r+1)` by its last digit (`card_split`). With `H(r,j) = #{q < p^r : bigCnt q < j}` and
`F(r,j) = #{q < p^r : q ≠ 0, bigCnt q < v_p(q) + j}` one gets `4^r H(r,j) ≤ (3p+1)^r 2^j` and
`4^r F(r,j) ≤ 2 (3p+1)^r 2^j` by induction on `r`; with `3p+1 ≤ 4(p-1)` the count is at most `2 (p-1)^r`.
-/

namespace E396Count
open Finset

/-- Number of base-`p` digits `≥ (p+1)/2` among the lowest `k` digits of `q`. -/
def bigCnt (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, q => (if (p + 1) / 2 ≤ q % p then 1 else 0) + bigCnt p k (q / p)

/-- Each big digit forces a carry when doubling: the carry set of `q` contains position `1` when
the lowest digit is big, and the shifted carry set of `q / p`. -/
theorem bigCnt_le (p : ℕ) (hp : 2 ≤ p) : ∀ k q : ℕ,
    bigCnt p k q ≤ #{i ∈ Ico 1 (k + 1) | p ^ i ≤ 2 * (q % p ^ i)} := by
  intro k
  induction k with
  | zero => intro q; simp [bigCnt]
  | succ k ih =>
    intro q
    have hshift : #{i ∈ Ico 1 (k + 1) | p ^ i ≤ 2 * ((q / p) % p ^ i)} ≤
        #{i ∈ Ico 2 (k + 2) | p ^ i ≤ 2 * (q % p ^ i)} := by
      apply card_le_card_of_injOn (fun i => i + 1)
      · intro i hi
        simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hi ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hm : q % p ^ (i + 1) = q % p + p * (q / p % p ^ i) := by
          rw [pow_succ', Nat.mod_mul]
        rw [hm, pow_succ']
        calc p * p ^ i ≤ p * (2 * (q / p % p ^ i)) := Nat.mul_le_mul_left p hi.2
          _ = 2 * (p * (q / p % p ^ i)) := by ring
          _ ≤ 2 * (q % p + p * (q / p % p ^ i)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
      · intro a _ b _ h; simpa using h
    have hsplit : #{i ∈ Ico 1 (k + 2) | p ^ i ≤ 2 * (q % p ^ i)} =
        #{i ∈ Ico 1 2 | p ^ i ≤ 2 * (q % p ^ i)} + #{i ∈ Ico 2 (k + 2) | p ^ i ≤ 2 * (q % p ^ i)} := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext i; simp only [mem_filter, mem_union, mem_Ico]; omega
      · rw [disjoint_left]; intro i h1 h2; simp only [mem_filter, mem_Ico] at h1 h2; omega
    have hfirst : (if (p + 1) / 2 ≤ q % p then 1 else 0) ≤ #{i ∈ Ico 1 2 | p ^ i ≤ 2 * (q % p ^ i)} := by
      split_ifs with h
      · apply card_pos.mpr
        refine ⟨1, ?_⟩
        simp only [mem_filter, mem_Ico, pow_one]
        refine ⟨by omega, by omega⟩
      · exact Nat.zero_le _
    show (if (p + 1) / 2 ≤ q % p then 1 else 0) + bigCnt p k (q / p) ≤ _
    rw [hsplit]
    have := ih (q / p)
    omega


theorem sum_split (p N : ℕ) (g : ℕ → ℕ) :
    ∑ x ∈ range (p * N), g x = ∑ d ∈ range p, ∑ q ∈ range N, g (p * q + d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]

theorem card_split (p N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #{q ∈ range (p * N) | P q} = ∑ d ∈ range p, #{q ∈ range N | P (p * q + d)} := by
  rw [card_filter, sum_split]
  simp only [card_filter]

theorem bigCnt_succ (p r q d : ℕ) (hd : d < p) :
    bigCnt p (r + 1) (p * q + d) = (if (p + 1) / 2 ≤ d then 1 else 0) + bigCnt p r q := by
  have h1 : (p * q + d) % p = d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have h2 : (p * q + d) / p = q := by
    have hp : 0 < p := by omega
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hd, zero_add]
  simp only [bigCnt, h1, h2]

theorem sum_ite_split (p c A B : ℕ) (hc : c ≤ p) :
    ∑ d ∈ range p, (if c ≤ d then A else B) = c * B + (p - c) * A := by
  rw [← sum_range_add_sum_Ico _ hc]
  have e1 : ∑ d ∈ range c, (if c ≤ d then A else B) = ∑ _d ∈ range c, B := by
    apply sum_congr rfl; intro d hd; rw [if_neg (by simp at hd; omega)]
  have e2 : ∑ d ∈ Ico c p, (if c ≤ d then A else B) = ∑ _d ∈ Ico c p, A := by
    apply sum_congr rfl; intro d hd; rw [if_pos (by simp at hd; omega)]
  rw [e1, e2, sum_const, sum_const, card_range, Nat.card_Ico, smul_eq_mul, smul_eq_mul]

/-- Count of `q < p^r` with fewer than `j` big digits. -/
theorem H_bound (p : ℕ) (hp5 : 5 ≤ p) (hodd : p % 2 = 1) : ∀ r j : ℕ,
    4 ^ r * #{q ∈ range (p ^ r) | bigCnt p r q < j} ≤ (3 * p + 1) ^ r * 2 ^ j := by
  intro r
  induction r with
  | zero =>
    intro j
    simp only [pow_zero, one_mul]
    calc #{q ∈ range 1 | bigCnt p 0 q < j} ≤ #(range 1) := card_filter_le _ _
      _ = 1 := card_range 1
      _ ≤ 2 ^ j := Nat.one_le_two_pow
  | succ r ih =>
    intro j
    rcases j with _ | j
    · simp
    have hc : (p + 1) / 2 ≤ p := by omega
    rw [show p ^ (r + 1) = p * p ^ r by ring, card_split]
    have hterm : ∀ d ∈ range p, #{q ∈ range (p ^ r) | bigCnt p (r + 1) (p * q + d) < j + 1} =
        (if (p + 1) / 2 ≤ d then #{q ∈ range (p ^ r) | bigCnt p r q < j}
          else #{q ∈ range (p ^ r) | bigCnt p r q < j + 1}) := by
      intro d hd
      have hd' : d < p := mem_range.mp hd
      split_ifs with hb
      · congr 1; ext q; simp only [mem_filter, bigCnt_succ p r q d hd', if_pos hb]
        exact and_congr_right fun _ => by omega
      · congr 1; ext q; simp only [mem_filter, bigCnt_succ p r q d hd', if_neg hb]
        exact and_congr_right fun _ => by omega
    rw [sum_congr rfl hterm, sum_ite_split p _ _ _ hc]
    have i1 := ih j
    have i2 := ih (j + 1)
    set X := #{q ∈ range (p ^ r) | bigCnt p r q < j}
    set Y := #{q ∈ range (p ^ r) | bigCnt p r q < j + 1}
    set T := (3 * p + 1) ^ r
    have hcp : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hpc : 2 * (p - (p + 1) / 2) = p - 1 := by omega
    calc 4 ^ (r + 1) * ((p + 1) / 2 * Y + (p - (p + 1) / 2) * X)
        = 4 * ((p + 1) / 2) * (4 ^ r * Y) + 4 * (p - (p + 1) / 2) * (4 ^ r * X) := by ring
      _ ≤ 4 * ((p + 1) / 2) * (T * 2 ^ (j + 1)) + 4 * (p - (p + 1) / 2) * (T * 2 ^ j) := by
          gcongr
      _ = T * 2 ^ j * (4 * (2 * ((p + 1) / 2)) + 2 * (2 * (p - (p + 1) / 2))) := by ring
      _ = T * 2 ^ j * (6 * p + 2) := by rw [hcp, hpc]; congr 1; omega
      _ = (3 * p + 1) ^ (r + 1) * 2 ^ (j + 1) := by rw [pow_succ, pow_succ]; ring


theorem H_zero (p r : ℕ) : #{q ∈ range (p ^ r) | bigCnt p r q < 0} = 0 := by simp

theorem H_pred (p : ℕ) (hp5 : 5 ≤ p) (hodd : p % 2 = 1) (r j : ℕ) :
    2 * (4 ^ r * #{q ∈ range (p ^ r) | bigCnt p r q < j - 1}) ≤ (3 * p + 1) ^ r * 2 ^ j := by
  rcases j with _ | j
  · simp
  · have := H_bound p hp5 hodd r j
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    linarith

theorem fact_mul (p q : ℕ) (hp : p.Prime) (hq : q ≠ 0) :
    (p * q).factorization p = q.factorization p + 1 := by
  rw [Nat.factorization_mul hp.ne_zero hq, Finsupp.add_apply, hp.factorization_self]
  ring

theorem fact_add (p q d : ℕ) (hp : p.Prime) (hd0 : 0 < d) (hd : d < p) :
    (p * q + d).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have : p ∣ d := (Nat.dvd_add_right (dvd_mul_right p q)).mp h
  exact absurd (Nat.le_of_dvd hd0 this) (by omega)

theorem F_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hodd : p % 2 = 1) : ∀ r j : ℕ,
    4 ^ r * #{q ∈ range (p ^ r) | q ≠ 0 ∧ bigCnt p r q < q.factorization p + j} ≤
      2 * (3 * p + 1) ^ r * 2 ^ j := by
  intro r
  induction r with
  | zero => intro j; simp [Finset.filter_singleton]
  | succ r ih =>
    intro j
    have hc : (p + 1) / 2 ≤ p := by omega
    have hc1 : ¬ (p + 1) / 2 ≤ 0 := by omega
    rw [show p ^ (r + 1) = p * p ^ r by ring, card_split]
    set F := #{q ∈ range (p ^ r) | q ≠ 0 ∧ bigCnt p r q < q.factorization p + (j + 1)}
    set H := #{q ∈ range (p ^ r) | bigCnt p r q < j}
    set H' := #{q ∈ range (p ^ r) | bigCnt p r q < j - 1}
    have hterm : ∀ d ∈ range p,
        #{q ∈ range (p ^ r) | p * q + d ≠ 0 ∧
          bigCnt p (r + 1) (p * q + d) < (p * q + d).factorization p + j} ≤
        (if d = 0 then F else 0) + (if (p + 1) / 2 ≤ d then H' else H) := by
      intro d hd
      have hd' : d < p := mem_range.mp hd
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · rw [if_pos rfl, if_neg hc1]
        refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
        intro q hq
        have hb0 : bigCnt p (r + 1) (p * q) = bigCnt p r q := by
          have := bigCnt_succ p r q 0 hd'
          rw [if_neg hc1, zero_add, add_zero] at this
          exact this
        simp only [mem_filter, add_zero, hb0] at hq ⊢
        have hq0 : q ≠ 0 := by rintro rfl; simp at hq
        rw [fact_mul p q hp hq0] at hq
        exact ⟨hq.1, hq0, by omega⟩
      · rw [if_neg (by omega), zero_add]
        split_ifs with hb
        · apply card_le_card
          intro q hq
          simp only [mem_filter, bigCnt_succ p r q d hd', if_pos hb, fact_add p q d hp hd0 hd'] at hq ⊢
          exact ⟨hq.1, by omega⟩
        · apply card_le_card
          intro q hq
          simp only [mem_filter, bigCnt_succ p r q d hd', if_neg hb, fact_add p q d hp hd0 hd'] at hq ⊢
          exact ⟨hq.1, by omega⟩
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib, sum_ite_eq' (range p) 0 (fun _ => F), if_pos (mem_range.mpr (by omega)),
      sum_ite_split p _ _ _ hc] at hsum
    have i1 := ih (j + 1)
    have i2 := H_bound p hp5 hodd r j
    have i3 := H_pred p hp5 hodd r j
    set T := (3 * p + 1) ^ r
    have hcp : 2 * ((p + 1) / 2) = p + 1 := by omega
    calc 4 ^ (r + 1) * ∑ d ∈ range p, #{q ∈ range (p ^ r) | p * q + d ≠ 0 ∧
          bigCnt p (r + 1) (p * q + d) < (p * q + d).factorization p + j}
        ≤ 4 ^ (r + 1) * (F + ((p + 1) / 2 * H + (p - (p + 1) / 2) * H')) := by gcongr
      _ = 4 * (4 ^ r * F) + 4 * ((p + 1) / 2) * (4 ^ r * H) +
            2 * (p - (p + 1) / 2) * (2 * (4 ^ r * H')) := by ring
      _ ≤ 4 * (2 * T * 2 ^ (j + 1)) + 4 * ((p + 1) / 2) * (T * 2 ^ j) +
            2 * (p - (p + 1) / 2) * (T * 2 ^ j) := by gcongr
      _ = T * 2 ^ j * (16 + 2 * (2 * ((p + 1) / 2)) + 2 * (p - (p + 1) / 2)) := by ring
      _ ≤ T * 2 ^ j * (2 * (3 * p + 1)) := by
          apply Nat.mul_le_mul_left
          omega
      _ = 2 * (3 * p + 1) ^ (r + 1) * 2 ^ j := by rw [pow_succ]; ring

theorem main_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (r : ℕ) :
    #{q ∈ range (p ^ r) | q.centralBinom.factorization p < q.factorization p} ≤ 2 * (p - 1) ^ r := by
  have hodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h2 | h2 <;> omega
    · exact h
  have : Fact p.Prime := ⟨hp⟩
  have hsub : {q ∈ range (p ^ r) | q.centralBinom.factorization p < q.factorization p} ⊆
      {q ∈ range (p ^ r) | q ≠ 0 ∧ bigCnt p r q < q.factorization p + 0} := by
    intro q hq
    simp only [mem_filter, mem_range, add_zero] at hq ⊢
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    refine ⟨hq.1, hq0, lt_of_le_of_lt ?_ hq.2⟩
    have hk := bigCnt_le p (by omega) r q
    have hlog : Nat.log p (q + q) < r + 1 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_succ]
      have := hq.1
      nlinarith
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_def _ hp,
      padicValNat_choose' hlog]
    simpa only [two_mul] using hk
  have hF := F_bound p hp hp5 hodd r 0
  have hc := card_le_card hsub
  have h34 : 3 * p + 1 ≤ 4 * (p - 1) := by omega
  have hpow : (3 * p + 1) ^ r ≤ 4 ^ r * (p - 1) ^ r := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h34 r
  have h4 : 0 < 4 ^ r := by positivity
  have : 4 ^ r * #{q ∈ range (p ^ r) | q.centralBinom.factorization p < q.factorization p} ≤
      4 ^ r * (2 * (p - 1) ^ r) := by
    calc _ ≤ 4 ^ r * #{q ∈ range (p ^ r) | q ≠ 0 ∧ bigCnt p r q < q.factorization p + 0} := by gcongr
      _ ≤ 2 * (3 * p + 1) ^ r * 2 ^ 0 := hF
      _ ≤ 4 ^ r * (2 * (p - 1) ^ r) := by rw [pow_zero, mul_one]; nlinarith
  exact Nat.le_of_mul_le_mul_left this h4

end E396Count

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2_H1_R1.H1 := by
  intro p hp h19 _ r
  exact E396Count.main_bound p hp (by omega) r
