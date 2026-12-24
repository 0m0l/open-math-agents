import OMAReductions.R_oeis_a400171_R1

/-!
The leading prime digit has exact valuation one below its exponent.
The smaller repeated primes each divide the lower logarithm, and the next
place bounds the leading exponent using the strict lower-digit inequality.
-/

namespace OMA.R_oeis_a400171_R1_H2_R1
open OMA.S_oeis_a400171 OMA.R_oeis_a400171_R1
open scoped BigOperators
private theorem derivative_dvd_of_square {k p : ℕ} (hp : p.Prime) (hpk : p^2∣k) :
    p ∣ arithmeticDerivative k := by
  unfold arithmeticDerivative
  apply Finset.dvd_sum
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqk := Nat.dvd_of_mem_primeFactors hq
  have hqmul : k/q*q = k := Nat.div_mul_cancel hqk
  have hterm : p∣k/q := by
    by_cases he : q=p
    · subst q
      obtain ⟨t,ht⟩ := hpk
      have hk' : k=(p*t)*p := by rw [ht,pow_two]; ac_rfl
      rw [hk',Nat.mul_div_cancel _ hp.pos]
      exact dvd_mul_right _ _
    · have hd : p∣k := dvd_trans (dvd_pow_self p (by decide : (2:ℕ)≠0)) hpk
      rw [← hqmul] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact h
      · exact False.elim (he (((Nat.dvd_prime hqp).mp h).resolve_left hp.ne_one).symm)
  exact hterm.mul_left _

/-- A single top prime contributes a nonzero residue at that prime. -/
def H1 : Prop := ∀ q r : ℕ, q.Prime → r ≠ 0 →
    (∀ p ∈ r.primeFactors, p < q ∧ r.factorization p < p) →
    q * arithmeticDerivative r + r = primorialLog r + primorial (q-1) →
    ¬ q ∣ primorialLog r + primorial (q-1) →
    (∀ p ∈ r.primeFactors, 2 ≤ r.factorization p → p ∣ primorialLog r) →
    Squarefree r

/-- A repeated top prime must pass the exact valuation and digit budget. -/
def H2 : Prop := ∀ q r a : ℕ, q.Prime → r ≠ 0 → 2 ≤ a → a < q →
    (∀ p ∈ r.primeFactors, p < q ∧ r.factorization p < p) →
    q^a * arithmeticDerivative r + r*(a*q^(a-1)) = primorialLog r + a*primorial (q-1) →
    q^(a-1) ∣ primorialLog r + a*primorial (q-1) →
    ¬ q^a ∣ primorialLog r + a*primorial (q-1) →
    ((primorialLog r + a*primorial (q-1)) / q^(a-1)) % q = (r*a) % q →
    q^(a-2) < primorial (q-1) →
    (∀ p ∈ r.primeFactors, 2 ≤ r.factorization p → p ∣ primorialLog r) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a400171_R1.H2 := by
  intro hsingle hrepeat q r a hq hr ha hsmall hrest _ w d hdmod hddiv
  have hdecomp := Nat.mod_add_div d w
  rw [hdmod,hddiv,Nat.mul_comm w a] at hdecomp
  have deq : d = primorialLog r + a*w := hdecomp.symm
  have hqr : ¬ q ∣ r := fun hp =>
    (lt_irrefl q) (hrest q (hq.mem_primeFactors hp hr)).1
  have hqa : q^a = q^(a-1)*q := by rw [←pow_succ]; congr 1; omega
  have hdf : d = q^(a-1) * (q*arithmeticDerivative r + r*a) := by
    dsimp only [d]
    rw [hqa]
    ring
  have zdiv : q^(a-1) ∣ primorialLog r + a*w := by
    rw [←deq,hdf]
    exact dvd_mul_right _ _
  have znext : ¬ q^a ∣ primorialLog r + a*w := by
    intro hn
    rw [←deq,hdf,hqa] at hn
    have h := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos _) hn
    have h' : q ∣ r*a := (Nat.dvd_add_iff_left (dvd_mul_right q (arithmeticDerivative r))).mpr (by rwa [Nat.add_comm])
    rcases hq.dvd_mul.mp h' with h | h
    · exact hqr h
    · exact (Nat.not_dvd_of_pos_of_lt ha hsmall) h
  have lower (p : ℕ) (hp : p ∈ r.primeFactors) (he : 2 ≤ r.factorization p) :
      p ∣ primorialLog r := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have hp2 := (pp.pow_dvd_iff_le_factorization hr).mpr he
    have hD := derivative_dvd_of_square pp hp2
    have hP := Nat.dvd_of_mem_primeFactors hp
    have hsum : p ∣ d := dvd_add (hD.mul_left _) (hP.mul_right _)
    have hW : p ∣ a*w := (pp.dvd_primorial_iff.mpr
      (show p ≤ q-1 by have := (hrest p hp).1; omega)).mul_left _
    rw [deq] at hsum
    exact (Nat.dvd_add_iff_right hW).mpr (by rwa [Nat.add_comm])
  by_cases he : a=1
  · have hz : q*arithmeticDerivative r+r = primorialLog r+w := by
      simpa [d,he] using deq
    have hn : ¬ q ∣ primorialLog r+w := by simpa [he] using znext
    exact ⟨he,hsingle q r hq hr hrest hz hn lower⟩
  · have ha2 : 2 ≤ a := by omega
    have lo := lower_digits_lt hrest
    have hlt : primorialLog r + a*w < q*w := by
      change primorialLog r < w at lo
      calc
        _ < w + a*w := Nat.add_lt_add_right lo _
        _ = (a+1)*w := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hpos : 0 < primorialLog r + a*w := Nat.add_pos_right _
      (Nat.mul_pos ha (primorial_pos _))
    have hpow := (Nat.le_of_dvd hpos zdiv).trans_lt hlt
    have hp1 : q^(a-1) = q*q^(a-2) := by rw [←pow_succ']; congr 1; omega
    rw [hp1] at hpow
    have hbud := Nat.lt_of_mul_lt_mul_left hpow
    have hres : ((primorialLog r + a*w) / q^(a-1)) % q = (r*a) % q := by
      rw [←deq,hdf,Nat.mul_div_cancel_left _ (pow_pos hq.pos _),
        Nat.mul_add_mod_self_left]
    exact False.elim (hrepeat q r a hq hr ha2 hsmall hrest deq zdiv znext hres hbud lower)

end OMA.R_oeis_a400171_R1_H2_R1
