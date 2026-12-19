import OMAReductions.R_Erdos396_erdos_396_R46
import Mathlib

-- Step Erdos396.erdos_396.R46.H1: hypothesis H1 of reduction Erdos396.erdos_396.R46

/-!
# Erdos396.erdos_396.R46.H1

Legendre: `(p - 1) * v_p(m!) = m - s_p(m)`. With `n! = (n - k - 1)! * n.descFactorial (k + 1)` and
`(2n)! = centralBinom n * n! * n!` this gives both digit-sum identities; the comparison of
valuations is the comparison after multiplying by `p - 1 > 0`; `s_p(2n) ≥ 1` gives the floor;
and divisibility is the pointwise comparison of factorizations.
-/

namespace E396R46

theorem leg (p m : ℕ) (hp : p.Prime) :
    (p - 1) * (m.factorial).factorization p = m - (p.digits m).sum := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact sub_one_mul_padicValNat_factorial m

theorem spos (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) : 1 ≤ (p.digits m).sum := by
  haveI := Fact.mk hp
  have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) hm
  rw [sub_one_mul_padicValNat_factorial m] at h1
  omega

theorem core (p k n : ℕ) (hp : p.Prime) (hkn : k < n) :
    (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
      (k + 1) + (p.digits (n - (k + 1))).sum ∧
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
        3 * (p.digits n).sum) := by
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hc0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hfd : (n.factorial).factorization p =
      ((n - (k + 1)).factorial).factorization p + (n.descFactorial (k + 1)).factorization p := by
    rw [← Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega),
      Nat.factorization_mul (Nat.factorial_ne_zero _) hd0, Finsupp.add_apply]
  have hfc : ((2 * n).factorial).factorization p =
      (n.centralBinom).factorization p + (n.factorial).factorization p +
        (n.factorial).factorization p := by
    have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at e
    rw [← e, Nat.factorization_mul (mul_ne_zero hc0 (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), Nat.factorization_mul hc0 (Nat.factorial_ne_zero _),
      Finsupp.add_apply, Finsupp.add_apply]
  have l1 := leg p n hp
  have l2 := leg p (n - (k + 1)) hp
  have l3 := leg p (2 * n) hp
  have b1 := Nat.digit_sum_le p n
  have b2 := Nat.digit_sum_le p (n - (k + 1))
  have b3 := Nat.digit_sum_le p (2 * n)
  have m1 : (p - 1) * (n.factorial).factorization p =
      (p - 1) * ((n - (k + 1)).factorial).factorization p +
        (p - 1) * (n.descFactorial (k + 1)).factorization p := by
    rw [hfd, mul_add]
  have m2 : (p - 1) * ((2 * n).factorial).factorization p =
      (p - 1) * (n.centralBinom).factorization p + (p - 1) * (n.factorial).factorization p +
        (p - 1) * (n.factorial).factorization p := by
    rw [hfc, mul_add, mul_add]
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hiff : (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      (p - 1) * (n.descFactorial (k + 1)).factorization p ≤
        (p - 1) * (n.centralBinom).factorization p :=
    ⟨fun h => Nat.mul_le_mul_left _ h, fun h => Nat.le_of_mul_le_mul_left h hp1⟩
  rw [hiff]
  clear hiff hfd hfc
  generalize (p - 1) * (n.descFactorial (k + 1)).factorization p = a at *
  generalize (p - 1) * (n.centralBinom).factorization p = c at *
  generalize (p - 1) * (n.factorial).factorization p = fn at *
  generalize (p - 1) * ((n - (k + 1)).factorial).factorization p = fm at *
  generalize (p - 1) * ((2 * n).factorial).factorization p = f2 at *
  generalize (p.digits n).sum = sn at *
  generalize (p.digits (n - (k + 1))).sum = sm at *
  generalize (p.digits (2 * n)).sum = s2 at *
  refine ⟨by omega, by omega, by omega⟩

end E396R46

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R46.H1 := by
  refine ⟨fun p k n hp hkn => ?_, fun k n hkn => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := E396R46.core p k n hp hkn
    refine ⟨h1, h2, h3, fun hle => ?_⟩
    have h4 := h3.mp hle
    have h5 := E396R46.spos p (2 * n) hp (by omega)
    omega
  · have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have hc0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
    rw [← Nat.factorization_le_iff_dvd hd0 hc0, Finsupp.le_def]
    constructor
    · intro h p hp _
      exact (E396R46.core p k n hp hkn).2.2.mp (h p)
    · intro h p
      by_cases hp : p.Prime
      · by_cases hdv : p ∣ n.descFactorial (k + 1)
        · exact (E396R46.core p k n hp hkn).2.2.mpr (h p hp hdv)
        · rw [Nat.factorization_eq_zero_of_not_dvd hdv]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
