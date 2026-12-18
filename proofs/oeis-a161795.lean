import OMAStatements.S_oeis_a161795
import Mathlib

-- Problem: oeis-a161795
-- Upstream: https://oeis.org/A161795
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux161795
open OMA.S_oeis_a161795

theorem mono {N M : ℕ} (h : N ≤ M) : maxGap N ≤ maxGap M := by
  unfold maxGap
  apply Finset.sup_mono
  intro pq hpq
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq ⊢
  exact ⟨⟨by omega, by omega⟩, hpq.2⟩

theorem lower (N p q : ℕ) (hp : p < N) (hq : q < N) (pp : p.Prime) (qp : q.Prime) (hlt : p < q)
    (hno : ∀ r ∈ Finset.Ioo p q, ¬ r.Prime) : q - p ≤ maxGap N := by
  unfold maxGap
  have hm : (p, q) ∈ (Finset.range N ×ˢ Finset.range N).filter (fun pq : ℕ × ℕ =>
      pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ ∀ r ∈ Finset.Ioo pq.1 pq.2, ¬ r.Prime) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hp, hq⟩, pp, qp, hlt, hno⟩
  exact Finset.le_sup (f := fun pq : ℕ × ℕ => pq.2 - pq.1) hm

theorem upper (N v : ℕ)
    (hc : ∀ p ∈ Finset.range N, p.Prime → ∃ r ∈ Finset.Ioc p (p + v), r.Prime ∨ N ≤ r) :
    maxGap N ≤ v := by
  unfold maxGap
  apply Finset.sup_le
  rintro ⟨p, q⟩ hpq
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
  obtain ⟨⟨hp, hq⟩, pp, qp, hlt, hno⟩ := hpq
  by_contra hcon
  have hcon' : v < q - p := not_le.1 hcon
  obtain ⟨r, hr, hr'⟩ := hc p (Finset.mem_range.2 hp) pp
  rw [Finset.mem_Ioc] at hr
  rcases hr' with h | h
  · exact hno r (Finset.mem_Ioo.2 ⟨hr.1, by omega⟩) h
  · omega

theorem amono {a b : ℕ} (h : a ≤ b) : A161794 a ≤ A161794 b := by
  unfold A161794; apply mono; exact Nat.pow_le_pow_left (by omega) 2

theorem ncard_eq (a b v : ℕ) (ha : 1 ≤ a) (_hab : a ≤ b) (hlo : v ≤ A161794 a)
    (hhi : A161794 b ≤ v) (hprev : a = 1 ∨ A161794 (a - 1) < v) (hnext : v < A161794 (b + 1)) :
    Set.ncard {n : ℕ | 1 ≤ n ∧ A161794 n = v} = b + 1 - a := by
  have hs : {n : ℕ | 1 ≤ n ∧ A161794 n = v} = ↑(Finset.Icc a b) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hn
        rcases hprev with h | h
        · omega
        · have := amono (show n ≤ a - 1 by omega); omega
      · by_contra hn
        have := amono (show b + 1 ≤ n by omega); omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, le_antisymm ?_ ?_⟩
      · exact (amono h2).trans hhi
      · exact hlo.trans (amono h1)
  rw [hs, Set.ncard_coe_finset, Nat.card_Icc]

theorem L1 : 1 ≤ A161794 1 := lower 4 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide)
theorem U1 : A161794 1 ≤ 1 := upper 4 1 (by decide +kernel)
theorem L2 : 2 ≤ A161794 2 := lower 9 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide)
theorem U2 : A161794 2 ≤ 2 := upper 9 2 (by decide +kernel)
theorem L3 : 4 ≤ A161794 3 := lower 16 7 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem U4 : A161794 4 ≤ 4 := upper 25 4 (by decide +kernel)
theorem L5 : 6 ≤ A161794 5 := lower 36 23 29 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel)
theorem U8 : A161794 8 ≤ 6 := upper 81 6 (by decide +kernel)
theorem L9 : 8 ≤ A161794 9 := lower 100 89 97 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel)
theorem U10 : A161794 10 ≤ 8 := upper 121 8 (by decide +kernel)
theorem L11 : 14 ≤ A161794 11 := lower 144 113 127 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel)
theorem U22 : A161794 22 ≤ 14 := upper 529 14 (by decide +kernel)
theorem L23 : 18 ≤ A161794 23 := lower 576 523 541 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel)

end OMA.Aux161795

open OMA.Aux161795 OMA.S_oeis_a161795 in
theorem OMA.solution : type_of% @OMA.S_oeis_a161795.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ncard_eq 1 1 1 le_rfl le_rfl L1 U1 (Or.inl rfl) (lt_of_lt_of_le (by norm_num) L2)
  · exact ncard_eq 2 2 2 (by norm_num) le_rfl L2 U2 (Or.inr (lt_of_le_of_lt U1 (by norm_num)))
      (lt_of_lt_of_le (by norm_num) L3)
  · exact ncard_eq 3 4 4 (by norm_num) (by norm_num) L3 U4
      (Or.inr (lt_of_le_of_lt U2 (by norm_num))) (lt_of_lt_of_le (by norm_num) L5)
  · exact ncard_eq 5 8 6 (by norm_num) (by norm_num) L5 U8
      (Or.inr (lt_of_le_of_lt U4 (by norm_num))) (lt_of_lt_of_le (by norm_num) L9)
  · exact ncard_eq 9 10 8 (by norm_num) (by norm_num) L9 U10
      (Or.inr (lt_of_le_of_lt U8 (by norm_num))) (lt_of_lt_of_le (by norm_num) L11)
  · exact ncard_eq 11 22 14 (by norm_num) (by norm_num) L11 U22
      (Or.inr (lt_of_le_of_lt U10 (by norm_num))) (lt_of_lt_of_le (by norm_num) L23)
