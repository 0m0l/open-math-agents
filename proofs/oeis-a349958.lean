import OMAStatements.S_oeis_a349958
import Mathlib

-- Problem: oeis-a349958, the first row of Pascal's triangle containing a multiple of n is
-- row n exactly for prime powers.
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
--
-- Prime powers p^k: row p^k contains C(p^k, 1); for m < p^k the exponent of p in C(m, j) is
-- at most log_p m < k. Other n > 1: with p the least prime factor, u = p^a its full power,
-- W = n / u > 1 (odd and coprime to p) and U = 2u, the Chinese remainder theorem gives
-- m1 < 2n with U | m1 and W | m1 - 1; put m2 = 2n + 1 - m1. Neither is 0, 1 or n, so one of
-- them lies in [2, n), and 2n | m (m - 1) gives n | C(m, 2).

namespace A349958

/-- For `n > 1` that is not a prime power there is a row `m < n` containing a multiple. -/
lemma small_row (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ IsPrimePow n) :
    ∃ m, 2 ≤ m ∧ m < n ∧ 2 * n ∣ m * (m - 1) := by
  have hn0 : n ≠ 0 := by omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  set a := n.factorization p
  have ha : 0 < a := hp.factorization_pos_of_dvd hn0 hpn
  set u := p ^ a
  set W := n / u
  have huW : u * W = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcopW : Nat.Coprime p W := Nat.coprime_ordCompl hp hn0
  have hu0 : 0 < u := pow_pos hp.pos a
  have hW1 : W ≠ 1 := fun h => hnp ((isPrimePow_nat_iff _).2 ⟨p, a, hp, ha, by rw [← huW, h, mul_one]⟩)
  have hWodd : ¬ 2 ∣ W := fun h2 => (Nat.prime_two.coprime_iff_not_dvd).1
    ((Nat.minFac_eq_two_iff n).2 (huW ▸ Dvd.dvd.mul_left h2 u) ▸ hcopW) h2
  have hco : Nat.Coprime (2 * u) W :=
    Nat.Coprime.mul_left (Nat.prime_two.coprime_iff_not_dvd.2 hWodd) (hcopW.pow_left a)
  have hUW : 2 * u * W = 2 * n := by rw [mul_assoc, huW]
  set m1 := (Nat.chineseRemainder hco 0 1 : ℕ)
  have hmod := (Nat.chineseRemainder hco 0 1).2
  have hlt : m1 < 2 * n := hUW ▸ Nat.chineseRemainder_lt_mul hco 0 1 (by omega) (by rintro h; simp [h] at huW; omega)
  have hU1 : 2 * u ∣ m1 := Nat.modEq_zero_iff_dvd.1 hmod.1
  have hm1pos : 1 ≤ m1 := Nat.pos_of_ne_zero fun h =>
    hW1 (Nat.dvd_one.1 ((Nat.modEq_iff_dvd' (Nat.zero_le 1)).1 (h ▸ hmod.2)))
  have hW1' : W ∣ m1 - 1 := (Nat.modEq_iff_dvd' hm1pos).1 hmod.2.symm
  have hm1ne1 : m1 ≠ 1 := fun h => by have := Nat.le_of_dvd (by omega) hU1; omega
  have hm1nen : m1 ≠ n := fun h => hWodd (Nat.dvd_of_mul_dvd_mul_left hu0
    (by rw [mul_comm u 2, huW, ← h]; exact hU1))
  have hm1nen1 : m1 ≠ n + 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1
    ((Nat.dvd_add_right hpn).1 (h ▸ (dvd_pow_self p ha.ne').trans ((Dvd.intro_left 2 rfl).trans hU1))))
  rcases Nat.lt_or_ge m1 n with hcase | hcase
  · exact ⟨m1, by omega, hcase, hUW ▸ mul_dvd_mul hU1 hW1'⟩
  · refine ⟨2 * n + 1 - m1, by omega, by omega, ?_⟩
    exact (hUW.symm.trans (mul_comm _ _)).dvd.trans (mul_dvd_mul
      (by rw [show 2 * n + 1 - m1 = 2 * n - (m1 - 1) by omega]; exact Nat.dvd_sub (Dvd.intro_left _ hUW) hW1')
      (by rw [show 2 * n + 1 - m1 - 1 = 2 * n - m1 by omega]; exact Nat.dvd_sub ⟨W, hUW.symm⟩ hU1))

end A349958

open OMA.S_oeis_a349958 in
theorem OMA.solution : type_of% @OMA.S_oeis_a349958.main := by
  intro n hn
  constructor
  · intro h
    by_contra hnp
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have := h.2 (show 0 ∈ {row : ℕ | containsMultiple n row} from ⟨0, le_rfl, by simp [show n = 1 by omega]⟩)
      omega
    · obtain ⟨m, hm2, hmn, c, hc⟩ := A349958.small_row n h2 hnp
      have := h.2 (show m ∈ {row : ℕ | containsMultiple n row} from ⟨2, hm2, ⟨c, by
        rw [Nat.choose_two_right, hc, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]⟩⟩)
      omega
  · intro h
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    refine ⟨⟨1, Nat.one_le_pow _ _ hp.pos, by rw [Nat.choose_one_right]⟩, fun m ⟨j, hj, hd⟩ => ?_⟩
    by_contra hlt
    have := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hj).ne').1 hd
    have := @Nat.factorization_choose_le_log p m j
    have := Nat.log_lt_of_lt_pow' hk.ne' (not_le.1 hlt)
    omega
