import OMAReductions.R_mo_21003_R1
import Mathlib

/-!
# mo-21003, R1.H1: rationals whose valuations are all divisible by an odd `d`

Write `q = ± a / b` in lowest terms.  Since `a` and `b` are coprime, for each prime `p` one of
`v_p(a)`, `v_p(b)` vanishes, so `d` divides both.  A positive integer all of whose valuations are
divisible by `d` is a `d`-th power (`m = ∏ p ^ (v_p / d)`), so `a = A ^ d`, `b = B ^ d`, and
`q = (± A / B) ^ d` because `d` is odd.
-/

namespace ValPowMo21003

theorem nat_pow (n d : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → d ∣ padicValNat p n) : ∃ m : ℕ, m ^ d = n := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ →₀ ℕ,
      g = Finsupp.mapRange (fun e => e / d) (Nat.zero_div d) n.factorization := ⟨_, rfl⟩
  have hprime : ∀ p ∈ g.support, p.Prime := by
    intro p hp
    rw [hg] at hp
    have hp' : p ∈ n.factorization.support := Finsupp.support_mapRange hp
    rw [Nat.support_factorization] at hp'
    exact Nat.prime_of_mem_primeFactors hp'
  have hm0 : g.prod (fun p e => p ^ e) ≠ 0 := by
    rw [Finsupp.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (hprime p hp).ne_zero
  refine ⟨g.prod (fun p e => p ^ e), ?_⟩
  apply Nat.eq_of_factorization_eq (pow_ne_zero d hm0) hn
  intro p
  rw [Nat.factorization_pow, Nat.prod_pow_factorization_eq_self hprime, Finsupp.smul_apply,
    smul_eq_mul, hg, Finsupp.mapRange_apply]
  by_cases hp : p.Prime
  · rw [Nat.factorization_def n hp]
    exact Nat.mul_div_cancel' (h p hp)
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    simp

theorem rat_pow (d : ℕ) (hd : Odd d) (q : ℚ) (hq : q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (d : ℤ) ∣ padicValRat p q) : ∃ s : ℚ, s ^ d = q := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have ha0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum
  have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  have hboth : ∀ p : ℕ, p.Prime →
      d ∣ padicValNat p q.num.natAbs ∧ d ∣ padicValNat p q.den := by
    intro p hp
    have h1 := h p hp
    unfold padicValRat padicValInt at h1
    by_cases hpb : p ∣ q.den
    · have hpa : ¬ p ∣ q.num.natAbs := by
        intro hpa
        have hg := Nat.dvd_gcd hpa hpb
        rw [hcop] at hg
        exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
      rw [padicValNat.eq_zero_of_not_dvd hpa] at h1
      refine ⟨by rw [padicValNat.eq_zero_of_not_dvd hpa]; exact dvd_zero d, ?_⟩
      have h2 : (d : ℤ) ∣ (padicValNat p q.den : ℤ) := by simpa using h1
      exact Int.natCast_dvd_natCast.mp h2
    · rw [padicValNat.eq_zero_of_not_dvd hpb] at h1
      refine ⟨?_, by rw [padicValNat.eq_zero_of_not_dvd hpb]; exact dvd_zero d⟩
      have h2 : (d : ℤ) ∣ (padicValNat p q.num.natAbs : ℤ) := by simpa using h1
      exact Int.natCast_dvd_natCast.mp h2
  obtain ⟨A, hA⟩ := nat_pow _ d ha0 (fun p hp => (hboth p hp).1)
  obtain ⟨B, hB⟩ := nat_pow _ d q.den_ne_zero (fun p hp => (hboth p hp).2)
  rcases le_or_gt 0 q.num with hpos | hneg
  · refine ⟨(A : ℚ) / B, ?_⟩
    have hc : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos]
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, hA, hB, hc]
    exact q.num_div_den
  · refine ⟨-((A : ℚ) / B), ?_⟩
    have hc : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
    rw [hd.neg_pow, div_pow, ← Nat.cast_pow, ← Nat.cast_pow, hA, hB, hc, neg_div, neg_neg]
    exact q.num_div_den

end ValPowMo21003

theorem OMA.solution : OMA.R_mo_21003_R1.H1 := by
  intro d hd q hq h
  exact ValPowMo21003.rat_pow d hd q hq h
