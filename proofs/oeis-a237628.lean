import OMAStatements.S_oeis_a237628
import Mathlib
-- Credit: @pankajarm

namespace OMA.A237628Aux
open OMA.S_oeis_a237628

theorem drop (n m p : ℕ) (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m) (hc : covers n m)
    (hq : ∀ q : ℕ, q.Prime → q ∣ m → ∀ k, 3 ≤ k → k ≤ n → q ≤ 2 * k → q ∣ m / p) :
    0 < m / p ∧ covers n (m / p) ∧ m / p < m := by
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos, ?_, Nat.div_lt_self hm hp.one_lt⟩
  intro k hk1 hk2
  obtain ⟨a, b, ha, hb, had, hbd, hab⟩ := hc k hk1 hk2
  exact ⟨a, b, ha, hb, hq a ha had k hk1 hk2 (by omega), hq b hb hbd k hk1 hk2 (by omega), hab⟩

end OMA.A237628Aux

open OMA.S_oeis_a237628 OMA.A237628Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a237628.main := by
  intro n hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m, _, hc, _⟩ k hk1 hk2
    obtain ⟨p, q, hp, hq, _, _, h⟩ := hc k hk1 hk2
    exact ⟨p, q, hp, hq, h⟩
  · intro hg
    have hex : ∃ m, 0 < m ∧ covers n m := by
      refine ⟨(2 * n).factorial, Nat.factorial_pos _, ?_⟩
      intro k hk1 hk2
      obtain ⟨p, q, hp, hq, h⟩ := hg k hk1 hk2
      have := hp.two_le; have := hq.two_le
      exact ⟨p, q, hp, hq, Nat.dvd_factorial hp.pos (by omega),
        Nat.dvd_factorial hq.pos (by omega), h⟩
    classical
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
    intro z hz hcz
    exact Nat.find_min' hex ⟨hz, hcz⟩
  · rintro m ⟨hm, hc, hmin⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      obtain ⟨t, ht⟩ := hpp
      have hpm : p ∣ m := ⟨p * t, by rw [ht]; ring⟩
      have hdiv : m / p = p * t := by
        rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      obtain ⟨h1, h2, h3⟩ := drop n m p hp hm hpm hc (by
        intro q hq hqm _ _ _ _
        rw [hdiv]
        rw [ht, mul_assoc] at hqm
        rcases (Nat.Prime.dvd_mul hq).mp hqm with h | h
        · exact Dvd.dvd.mul_right h t
        · exact h)
      have := hmin _ h1 h2
      omega
    · intro p hpf
      have hp := Nat.prime_of_mem_primeFactors hpf
      have hpm := Nat.dvd_of_mem_primeFactors hpf
      by_contra hbig
      push Not at hbig
      obtain ⟨h1, h2, h3⟩ := drop n m p hp hm hpm hc (by
        intro q hq hqm k _ hk2 hqk
        have hdiv : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
        rw [hdiv] at hqm
        rcases (Nat.Prime.dvd_mul hq).mp hqm with h | h
        · exfalso
          have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
          omega
        · exact h)
      have := hmin _ h1 h2
      omega
    · intro r
      choose P Q hP hQ hPd hQd hsum using hc
      have hm0 : m ≠ 0 := by omega
      have key : (Finset.Icc 3 n).card ≤ (m.primeFactors.sym2).card := by
        refine Finset.card_le_card_of_injOn
          (fun k => if h : 3 ≤ k ∧ k ≤ n then s(P k h.1 h.2, Q k h.1 h.2) else s(0, 0)) ?_ ?_
        · intro k hk
          have hk' : 3 ≤ k ∧ k ≤ n := Finset.mem_Icc.mp hk
          simp only [hk', and_self, dite_true]
          rw [Finset.mem_coe, Finset.mk_mem_sym2_iff]
          exact ⟨Nat.mem_primeFactors.mpr ⟨hP _ _ _, hPd _ _ _, hm0⟩,
            Nat.mem_primeFactors.mpr ⟨hQ _ _ _, hQd _ _ _, hm0⟩⟩
        · intro k hk k' hk' heq
          have hk1 : 3 ≤ k ∧ k ≤ n := Finset.mem_Icc.mp hk
          have hk2 : 3 ≤ k' ∧ k' ≤ n := Finset.mem_Icc.mp hk'
          simp only [hk1, hk2, and_self, dite_true] at heq
          have e1 := hsum k hk1.1 hk1.2
          have e2 := hsum k' hk2.1 hk2.2
          rcases Sym2.eq_iff.mp heq with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      rw [Finset.card_sym2, Nat.card_Icc, Nat.choose_two_right] at key
      have : (m.primeFactors.card + 1) * (m.primeFactors.card + 1 - 1) =
          r * (r + 1) := by simp only [r, Nat.add_sub_cancel]; ring
      omega
