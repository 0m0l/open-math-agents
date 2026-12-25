import OMAReductions.R_oeis_a268298_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

private def term (d e : ℕ) : ℤ :=
  (-1:ℤ)^(e-1)*((3*d).choose (e-1) : ℤ) + (-1:ℤ)^d*(e.choose (3*d-1) : ℤ)

private theorem expandPairs (k L p m : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hL : 0 < L) (hne : ¬ 3 ∣ L) (hlt : L < p) :
    let N := 3^k * L * p^(2*m+1)
    (∑ b ∈ N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2), term b.1 b.2) =
      ∑ t ∈ L.divisors, ∑ i ∈ range (2*m+2),
        term (3^k*(L/t)*p^(2*m+1-i)) (t*p^i) := by
  intro N
  have hp0 := hp.pos
  have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 hp3.ne
  have hprod (t i : ℕ) (ht : t ∣ L) (hi : i ≤ 2*m+1) :
      3^k*(L/t)*p^(2*m+1-i)*(t*p^i) = N := by
    rw [mul_mul_mul_comm, mul_assoc (3^k), Nat.div_mul_cancel ht,
      ← pow_add, Nat.sub_add_cancel hi]
  -- Taking the part prime to p recovers the cofactor divisor.
  have recover (t u i j : ℕ) (ht : t ∣ L) (heq : t*p^i = u*p^j) : t ∣ u := by
    have ht0 := Nat.pos_of_dvd_of_pos ht hL
    have htp : ¬ p ∣ t := Nat.not_dvd_of_pos_of_lt ht0 ((Nat.le_of_dvd hL ht).trans_lt hlt)
    have hc : t.Coprime (p^j) := hp.coprime_pow_of_not_dvd htp
    exact hc.dvd_of_dvd_mul_right ⟨p^i, heq.symm⟩
  rw [← sum_product']
  symm
  refine sum_bij (fun x _ => (3^k*(L/x.1)*p^(2*m+1-x.2), x.1*p^x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨t,i⟩ hti
    obtain ⟨ht, hi⟩ := mem_product.mp hti
    have htL := Nat.dvd_of_mem_divisors ht
    have hi' : i ≤ 2*m+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    refine mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨hprod t i htL hi', by unfold N; positivity⟩, ?_⟩
    intro hx
    rcases Nat.prime_three.dvd_mul.mp hx with h | h
    · exact hne (h.trans htL)
    · exact (Nat.prime_three.coprime_iff_not_dvd.mp (h3.pow_right i)) h
  · rintro ⟨t,i⟩ hti ⟨u,j⟩ huj heq
    have he : t*p^i = u*p^j := congrArg Prod.snd heq
    have ht := Nat.dvd_of_mem_divisors (mem_product.mp hti).1
    have hu := Nat.dvd_of_mem_divisors (mem_product.mp huj).1
    have htu : t = u := Nat.dvd_antisymm (recover t u i j ht he) (recover u t j i hu he.symm)
    subst u
    have ht0 : t ≠ 0 := (Nat.pos_of_dvd_of_pos ht hL).ne'
    exact Prod.ext rfl (Nat.pow_right_injective hp.two_le (mul_left_cancel₀ ht0 he))
  · rintro ⟨d,e⟩ hb
    obtain ⟨hb', hnd⟩ := mem_filter.mp hb
    have hde : d * e = N := (Nat.mem_divisorsAntidiagonal.mp hb').1
    have he0 : e ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hb'
    have hdv : e ∣ 3^k * (L*p^(2*m+1)) := by
      rw [← mul_assoc]
      exact ⟨d, hde.symm.trans (mul_comm d e)⟩
    have hc : e.Coprime (3^k) := Nat.prime_three.coprime_pow_of_not_dvd hnd
    obtain ⟨t,b,ht,hbp,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (hc.dvd_of_dvd_mul_left hdv)
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hbp
    have hd : 3^k*(L/t)*p^(2*m+1-i) = d :=
      mul_right_cancel₀ he0 ((hprod t i ht hi).trans hde.symm)
    exact ⟨(t,i), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ht, hL.ne'⟩,
      mem_range.mpr (Nat.lt_succ_of_le hi)⟩, Prod.ext hd rfl⟩
  · intro _ _
    rfl

theorem OMA.solution : OMA.R_oeis_a268298_R1_H1_R1.H2 :=
  expandPairs
