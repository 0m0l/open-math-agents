import OMAReductions.R_oeis_a087319_R1
import Mathlib

-- Step oeis-a087319.R1.H1: tau(27^k + 1) ≠ tau(27) and tau(45^k + 1) ≠ tau(45) for every k.
-- Credit: @NickLeko (claude-code, model unknown)
-- For 27, with x = 3^k (k ≥ 1) and x^2 = x + y: 27^k + 1 = (x + 1)(y + 1) has the five divisors
-- 1 < 2 < x + 1 < 2(y + 1) < (x + 1)(y + 1), while tau(27) = 4. For 45: 45^k + 1 = 2m with m odd,
-- so tau = 6 forces tau(m) = 3; the product formula then makes every exponent of m equal to 2, so
-- m is a square, and 2 s^2 ≢ 1 = 45^k + 1 (mod 3).

namespace A087319H1

open OMA.S_oeis_a087319

theorem five_divs (x : ℕ) (hx : 3 ≤ x) (hodd : x % 2 = 1) : 5 ≤ tau (x ^ 3 + 1) := by
  obtain ⟨y, hy⟩ : ∃ y, x ^ 2 = x + y := ⟨x ^ 2 - x, by nlinarith [Nat.sub_add_cancel (show x ≤ x ^ 2 by nlinarith)]⟩
  have hy2 : 2 * x ≤ y := by nlinarith
  have hN : x ^ 3 + 1 = (x + 1) * (y + 1) := by
    have h2 := hy
    zify at h2 ⊢
    linear_combination ((x : ℤ) + 1) * h2
  obtain ⟨c, hc⟩ : ∃ c, x + 1 = 2 * c := ⟨(x + 1) / 2, by omega⟩
  rw [hN]
  set L : List ℕ := [1, 2, x + 1, 2 * (y + 1), (x + 1) * (y + 1)] with hL
  have hpw : L.Pairwise (· < ·) := by
    simp only [hL, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    have k1 : 3 * (y + 1) ≤ (x + 1) * (y + 1) := Nat.mul_le_mul_right (y + 1) (by omega)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals first | omega | nlinarith | exact ⟨by nlinarith, fun _ h => h.elim⟩
  have hnd : L.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hsub : L.toFinset ⊆ Nat.divisors ((x + 1) * (y + 1)) := by
    intro d hd
    have hne : (x + 1) * (y + 1) ≠ 0 := by positivity
    rw [Nat.mem_divisors]
    refine ⟨?_, hne⟩
    simp only [hL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · rw [hc]; exact ⟨c * (y + 1), by ring⟩
    · exact Dvd.intro _ rfl
    · rw [hc]; exact ⟨c, by ring⟩
    · exact dvd_refl _
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  simpa [tau, hL] using this

theorem tau27 (k : ℕ) : tau (27 ^ k + 1) ≠ tau 27 := by
  have h27 : tau 27 = 4 := by decide
  rw [h27]
  rcases k with _ | k
  · decide
  · have hx : 3 ≤ 3 ^ (k + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hodd : 3 ^ (k + 1) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h := five_divs _ hx hodd
    rw [show (27 : ℕ) ^ (k + 1) = (3 ^ (k + 1)) ^ 3 by
      rw [← pow_mul, show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul, mul_comm]]
    omega

theorem sq_of_three (m : ℕ) (hm : m ≠ 0) (h : (Nat.divisors m).card = 3) : ∃ s, m = s ^ 2 := by
  rw [Nat.card_divisors hm] at h
  have he : ∀ p ∈ m.primeFactors, m.factorization p = 2 := by
    intro p hp
    have hd : m.factorization p + 1 ∣ 3 := h ▸ Finset.dvd_prod_of_mem _ hp
    have hpos : 0 < m.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hle2 : m.factorization p ≤ 2 := by omega
    interval_cases hfp : m.factorization p <;> simp_all
  refine ⟨∏ p ∈ m.primeFactors, p, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun p hp => by rw [he p hp])

theorem tau45 (k : ℕ) : tau (45 ^ k + 1) ≠ tau 45 := by
  have h45 : tau 45 = 6 := by decide
  rw [h45]
  rcases k with _ | k
  · decide
  · intro h
    set N := 45 ^ (k + 1) + 1 with hN
    have h4 : N % 4 = 2 := by
      rw [hN, Nat.add_mod, Nat.pow_mod]; norm_num
    have h3 : N % 3 = 1 := by
      rw [hN, Nat.add_mod, Nat.pow_mod]; norm_num
    obtain ⟨m, hm⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
    have hmodd : m % 2 = 1 := by omega
    have hcop : Nat.Coprime 2 m := by
      rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hmodd
    have hm3 : (Nat.divisors m).card = 3 := by
      have := Nat.Coprime.card_divisors_mul hcop
      rw [← hm] at this
      simp only [tau] at h
      have h2 : (Nat.divisors 2).card = 2 := by decide
      rw [h2] at this
      omega
    obtain ⟨s, rfl⟩ := sq_of_three m (by omega) hm3
    have : (2 * s ^ 2) % 3 ≠ 1 := by
      have hs := Nat.mod_lt s (show 3 > 0 by norm_num)
      rw [Nat.mul_mod, Nat.pow_mod]
      interval_cases s % 3 <;> norm_num
    omega

end A087319H1

theorem OMA.solution : OMA.R_oeis_a087319_R1.H1 := by
  intro n hn k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact A087319H1.tau27 k
  · exact A087319H1.tau45 k
