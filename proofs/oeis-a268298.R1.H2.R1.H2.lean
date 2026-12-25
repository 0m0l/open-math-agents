import OMAReductions.R_oeis_a268298_R1_H2_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

/-- Once powers of three are excluded from the quotient, the second
coordinate is exactly p^i for a unique positive exponent i ≤ r. -/
private theorem reindex (k p r : ℕ) (hp : p.Prime) (h : 3 < p) :
    let N := 3^k * p^r
    (∑ b ∈ (N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2)).erase (N,1),
      ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) =
      (↑(∑ i ∈ Icc 1 r, (3^(k+1)*p^(r-i)).choose (p^i-1)) : ℤ) -
      ↑(∑ i ∈ Icc 1 r, (p^i).choose (3^(k+1)*p^(r-i)-1)) := by
  intro N
  have hpodd := hp.odd_of_ne_two (by omega)
  have hp0 := hp.pos
  have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 h.ne
  have hprod (i : ℕ) (hi : i ≤ r) : 3^k * p^(r-i) * p^i = N := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  symm
  refine sum_bij (fun i _ => (3^k * p^(r-i), p^i)) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨hprod i hi₂, by unfold N; positivity⟩, ?_⟩⟩
    · intro he
      have he' : p^i = 1 := congrArg Prod.snd he
      exact (one_lt_pow₀ hp.one_lt (by omega)).ne' he'
    · exact Nat.prime_three.coprime_iff_not_dvd.mp (h3.pow_right i)
  · intro i _ j _ he
    exact Nat.pow_right_injective hp.two_le (congrArg Prod.snd he)
  · rintro ⟨d,e⟩ he
    obtain ⟨hne, hb⟩ := mem_erase.mp he
    obtain ⟨hb', hnd⟩ := mem_filter.mp hb
    have hde : d * e = N := (Nat.mem_divisorsAntidiagonal.mp hb').1
    have hdv : e ∣ 3^k * p^r := ⟨d, hde.symm.trans (mul_comm d e)⟩
    have hc : e.Coprime (3^k) := Nat.prime_three.coprime_pow_of_not_dvd hnd
    obtain ⟨i, hi, eq⟩ := (Nat.dvd_prime_pow hp).mp (hc.dvd_of_dvd_mul_left hdv)
    subst e
    have hd : 3^k * p^(r-i) = d :=
      mul_right_cancel₀ (pow_ne_zero i hp.ne_zero) ((hprod i hi).trans hde.symm)
    refine ⟨i, mem_Icc.mpr ⟨?_, hi⟩, Prod.ext hd rfl⟩
    by_contra! hi₀
    have : i = 0 := by omega
    subst i
    simp only [pow_zero, mul_one] at hde
    exact hne (Prod.ext hde (pow_zero p))
  · intro i _
    have hs : Even (p^i-1) := Nat.Odd.sub_odd (hpodd.pow) (by decide)
    have ht : Odd (3^k*p^(r-i)) := (Odd.pow (by decide : Odd (3:ℕ))).mul hpodd.pow
    simp only [hs.neg_one_pow, ht.neg_one_pow, one_mul, neg_one_mul, sub_eq_add_neg,
      ← mul_assoc 3 (3^k), ← pow_succ' 3]

theorem OMA.solution : OMA.R_oeis_a268298_R1_H2_R1.H2 :=
  reindex
