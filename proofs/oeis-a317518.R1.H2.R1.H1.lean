import OMAReductions.R_oeis_a317518_R1_H2_R1
import Mathlib

/-!
A square highly composite number is at most 900. For a large exponent at 2,
Bertrand's postulate supplies a smaller competitor with at least as many
divisors. For a small exponent at 2, comparing the divisor counts after
replacing prime factors bounds the support or yields a smaller competitor.
-/

private theorem hcnSmallCardPow {p r : ℕ} (hp : p.Prime) (hc : p.Coprime r) (a : ℕ) :
    (p^a*r).divisors.card = (a+1)*r.divisors.card := by
  rw [(hc.pow_left a).card_divisors_mul, Nat.divisors_prime_pow hp]
  simp

/-- The change in divisor count on multiplying by a prime power. -/
private theorem hcnSmallCardShift {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (k : ℕ) :
    (p^k*m).divisors.card * (m.factorization p+1) =
      m.divisors.card * (k+m.factorization p+1) := by
  let a := m.factorization p
  let r := m/(p^a)
  have hc : p.Coprime r := Nat.coprime_ordCompl hp hm
  have hsplit : p^a*r=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hmcard : m.divisors.card = (a+1)*r.divisors.card := by
    rw [← hsplit]
    exact hcnSmallCardPow hp hc a
  have hpm : p^k*m = p^(k+a)*r := by rw [pow_add, mul_assoc, hsplit]
  rw [hpm, hcnSmallCardPow hp hc, hmcard]
  change ((k+a+1)*r.divisors.card)*(a+1) = (a+1)*r.divisors.card*(k+a+1)
  ring

private theorem hcnSmallTwo {n p : ℕ}
    (hn : 0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card)
    (hp : p.Prime) (h7 : 7 ≤ p) (hp2 : p^2 ∣ n)
    (h2 : n.factorization 2 ≤ 2) (h3 : n.factorization 3 ≤ 2) : False := by
  obtain ⟨r, hnr⟩ := hp2
  have hn0 := hn.1.ne'
  have hr0 : r ≠ 0 := by rintro rfl; simp at hnr; omega
  have hrn : r ∣ n := hnr ▸ dvd_mul_left _ _
  have hv := (Nat.factorization_le_iff_dvd hr0 hn0).mpr hrn
  have ha : r.factorization 2 ≤ 2 := (hv 2).trans h2
  have hb : r.factorization 3 ≤ 2 := (hv 3).trans h3
  have factor3 : (16*r).factorization 3 = r.factorization 3 := by
    rw [Nat.factorization_mul (by decide : 16 ≠ 0) hr0, Finsupp.add_apply]
    have hzero : (16 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  let t := (16*r).divisors.card
  let v := (48*r).divisors.card
  let u := r.divisors.card
  let w := n.divisors.card
  have gain2 : t * (r.factorization 2+1) = u * (4+r.factorization 2+1) := by
    simpa only [t,u,show (2:ℕ)^4=16 by decide] using hcnSmallCardShift Nat.prime_two hr0 4
  have gain3 : v * (r.factorization 3+1) = t * (1+r.factorization 3+1) := by
    have hs := hcnSmallCardShift Nat.prime_three (mul_ne_zero (by decide : 16 ≠ 0) hr0) 1
    rw [factor3, pow_one, ← mul_assoc, show (3:ℕ)*16=48 by decide] at hs
    exact hs
  have loss : w * (r.factorization p+1) = u * (2+r.factorization p+1) := by
    simpa only [w, u, hnr] using hcnSmallCardShift hp hr0 2
  have hgt : 7*u ≤ 3*t := by
    rcases (by omega : r.factorization 2 = 0 ∨ r.factorization 2 = 1 ∨ r.factorization 2 = 2) with h|h|h <;>
      rw [h] at gain2 <;> omega
  have hgv : 4*t ≤ 3*v := by
    rcases (by omega : r.factorization 3 = 0 ∨ r.factorization 3 = 1 ∨ r.factorization 3 = 2) with h|h|h <;>
      rw [h] at gain3 <;> omega
  have hl : w ≤ 3*u := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos (r.factorization p))
    nlinarith
  have hsize : 48*r < n := by
    rw [hnr]
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pos_of_ne_zero hr0)
  have bad : v < w := hn.2 _ (mul_pos (by decide) (Nat.pos_of_ne_zero hr0)) hsize
  omega

private theorem hcnSmallSupport {n : ℕ} (hn : n ≠ 0)
    (hbound : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5 ∧ n.factorization q ≤ 2) :
    n ≤ 900 := by
  apply Nat.le_of_dvd (by decide)
  apply (Nat.factorization_le_iff_dvd hn (by decide : 900 ≠ 0)).mp
  intro q
  by_cases hz : n.factorization q = 0
  · simp [hz]
  have hq : q.Prime := by
    by_contra hnq
    exact hz (Nat.factorization_eq_zero_of_not_prime n hnq)
  obtain ⟨hq5,he⟩ := hbound q hq (Nat.dvd_of_factorization_pos hz)
  have hq2 := hq.two_le
  apply he.trans
  apply (hq.pow_dvd_iff_le_factorization (by decide : 900 ≠ 0)).mp
  interval_cases q
  · decide
  · decide
  · norm_num at hq
  · decide

private theorem hcnExpLeTwo {n q : ℕ} (hn : OMA.S_oeis_a317518.HighlyComposite n)
    (hq : q.Prime) : n.factorization q ≤ n.factorization 2 := by
  by_contra! hlt
  have hne : q ≠ 2 := by rintro rfl; omega
  have hq2 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hne)
  obtain ⟨t, rfl⟩ := Nat.dvd_of_factorization_pos (show n.factorization q ≠ 0 by omega)
  have ht : t ≠ 0 := by
    rintro rfl
    have hnpos := hn.1
    simp at hnpos
  have hfac : (q*t).factorization = q.factorization + t.factorization :=
    Nat.factorization_mul hq.ne_zero ht
  rw [hfac] at hlt
  simp [hq.factorization, Ne.symm hne] at hlt
  have he : t.factorization 2 ≤ t.factorization q := by omega
  have hrec := hn.2 (2*t) (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero ht))
    (Nat.mul_lt_mul_of_pos_right hq2 (Nat.pos_of_ne_zero ht))
  have hq' := hcnSmallCardShift hq ht 1
  have htwo := hcnSmallCardShift Nat.prime_two ht 1
  simp only [pow_one] at hq' htwo
  have hi : (1+t.factorization q+1)*(t.factorization 2+1) ≤
      (1+t.factorization 2+1)*(t.factorization q+1) := by nlinarith only [he]
  have bound : (q*t).divisors.card * ((t.factorization q+1)*(t.factorization 2+1)) ≤
      (2*t).divisors.card * ((t.factorization q+1)*(t.factorization 2+1)) := calc
    _ = t.divisors.card * ((1+t.factorization q+1)*(t.factorization 2+1)) := by
      rw [← mul_assoc, hq', mul_assoc]
    _ ≤ t.divisors.card * ((1+t.factorization 2+1)*(t.factorization q+1)) :=
      Nat.mul_le_mul_left _ hi
    _ = _ := by rw [← mul_assoc, ← htwo, mul_assoc, mul_comm (t.factorization 2+1)]
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right hrec (by positivity))

/-- Replace one factor each of 2 and the largest prime p with the next prime.
    With the stated exponents this lowers the integer without losing divisors. -/
private theorem hcnBertrand {n p : ℕ} (hn : OMA.S_oeis_a317518.HighlyComposite n)
    (hp : p.Prime) (hodd : 2 < p) (h2 : 3 ≤ n.factorization 2)
    (hb : 2 ≤ n.factorization p) (hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) : False := by
  let a := n.factorization 2 - 3
  let b := n.factorization p - 2
  have ha : n.factorization 2 = a+3 := by dsimp [a]; omega
  have hb' : n.factorization p = b+2 := by dsimp [b]; omega
  let u := n / 2^n.factorization 2
  let r := u / p^u.factorization p
  have hun : u ∣ n := Nat.ordCompl_dvd n 2
  have hru : r ∣ u := Nat.ordCompl_dvd u p
  have huPos : 0 < u := Nat.ordCompl_pos 2 hn.1.ne'
  have hrPos : 0 < r := Nat.ordCompl_pos p huPos.ne'
  have hup : u.factorization p = n.factorization p := by
    change (n / 2^n.factorization 2).factorization p = _
    rw [Nat.factorization_ordCompl n 2]
    simp [ne_of_gt hodd]
  have h2u : Nat.Coprime 2 u := Nat.coprime_ordCompl Nat.prime_two hn.1.ne'
  have h2r : Nat.Coprime 2 r := h2u.of_dvd_right hru
  have hpr : Nat.Coprime p r := Nat.coprime_ordCompl hp huPos.ne'
  have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (ne_of_lt hodd)
  have hn' : n = 2^(a+3)*(p^(b+2)*r) := by
    have hnu : 2^(n.factorization 2)*u = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    have hur : p^(u.factorization p)*r = u := Nat.ordProj_mul_ordCompl_eq_self u p
    rw [ha] at hnu
    rw [hup, hb'] at hur
    rw [hur]
    exact hnu.symm
  obtain ⟨q, hq, hpq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hql : q < 2*p := by
    apply lt_of_le_of_ne hqle
    intro he
    have hdiv : 2 ∣ q := by rw [he]; exact dvd_mul_right _ _
    exact Nat.not_prime_of_dvd_of_lt hdiv (by decide) (by omega) hq
  let x := 2^(a+2)*(p^(b+1)*r)
  have hnx : n = (2*p)*x := by
    rw [hn']; dsimp [x]
    rw [show a+3 = (a+2)+1 by omega, show b+2 = (b+1)+1 by omega,
      pow_succ (2 : ℕ) (a+2), pow_succ p (b+1)]
    ring
  have hxPos : 0 < x :=
    Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (pow_pos hp.pos _) hrPos)
  have hqn : q.Coprime n := hq.coprime_iff_not_dvd.mpr (fun hd => (hmax q hq hd).not_gt hpq)
  have hqx : q.Coprime x := hqn.of_dvd_right (by rw [hnx]; exact dvd_mul_left _ _)
  have hm : (q*x) < n := by rw [hnx]; exact Nat.mul_lt_mul_of_pos_right hql hxPos
  have hlt := hn.2 (q*x) (Nat.mul_pos hq.pos hxPos) hm
  have hcardN : n.divisors.card = (a+4)*((b+3)*r.divisors.card) := by
    rw [hn', hcnSmallCardPow Nat.prime_two ((h2p.pow_right _).mul_right h2r),
      hcnSmallCardPow hp hpr]
  have hcardM : (q*x).divisors.card = 2*((a+3)*((b+2)*r.divisors.card)) := by
    have hqc := hcnSmallCardPow hq hqx 1
    simp only [pow_one, Nat.reduceAdd] at hqc
    rw [hqc]
    dsimp [x]
    rw [hcnSmallCardPow Nat.prime_two ((h2p.pow_right _).mul_right h2r),
      hcnSmallCardPow hp hpr]
  rw [hcardN, hcardM] at hlt
  have hcomparison : 2*((a+3)*((b+2)*r.divisors.card)) =
      (a+4)*((b+3)*r.divisors.card) + (a*b+a+2*b)*r.divisors.card := by ring
  omega

private theorem hcnPureTwo {n : ℕ} (hn : OMA.S_oeis_a317518.HighlyComposite n)
    (h2 : 3 ≤ n.factorization 2) (hs : n.primeFactors = {2}) : False := by
  let a := n.factorization 2 - 3
  have ha : n.factorization 2 = a + 3 := by dsimp [a]; omega
  have he : n = 2 ^ (a + 3) := by
    simpa [hs, ha] using Nat.prod_primeFactors_pow_factorization hn.1.ne'
  have hm : 3 * 2 ^ (a + 1) < n := by
    have hpow : (2 : ℕ) ^ (a + 3) = 2 ^ (a + 1) * 4 := pow_add 2 (a + 1) 2
    rw [he, hpow]
    have hpos : 0 < (2 : ℕ) ^ (a + 1) := by positivity
    omega
  have hrec := hn.2 (3 * 2 ^ (a + 1)) (by positivity) hm
  have hc : Nat.Coprime 3 (2 ^ (a + 1)) := (show Nat.Coprime 3 2 by decide).pow_right _
  have hthree : (3 : ℕ).divisors.card = 2 := by decide
  rw [hc.card_divisors_mul, hthree, he] at hrec
  simp [Nat.divisors_prime_pow Nat.prime_two] at hrec
  omega

private theorem hcnLargeSquareImpossible {n : ℕ}
    (hn : OMA.S_oeis_a317518.HighlyComposite n) (large : 900 < n)
    (hsq : IsSquare n) : False := by
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hne : n.primeFactors.Nonempty := ⟨q, hq.mem_primeFactors hqn hn.1.ne'⟩
  let p := n.primeFactors.max' hne
  have hpm : p ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpm
  have hmax (r : ℕ) (hr : r.Prime) (hrd : r ∣ n) : r ≤ p :=
    Finset.le_max' _ _ (hr.mem_primeFactors hrd hn.1.ne')
  obtain ⟨r, hr⟩ := hsq
  have hpr : p ∣ r := by
    rw [hr] at hpd
    exact (hp.dvd_mul.mp hpd).elim id id
  have hp2 : p ^ 2 ∣ n := by rw [hr, pow_two]; exact Nat.mul_dvd_mul hpr hpr
  have hb : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.1.ne').mp hp2
  by_cases h2 : 3 ≤ n.factorization 2
  · by_cases he : p = 2
    · apply hcnPureTwo hn h2
      apply Finset.ext
      intro s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs
        obtain ⟨hspr, hsd, _⟩ := Nat.mem_primeFactors.mp hs
        have hle := hmax s hspr hsd
        have hlo := hspr.two_le
        omega
      · rintro rfl
        simpa [he] using hpm
    · exact hcnBertrand hn hp (by have h := hp.two_le; omega) h2 hb hmax
  · have hcap (s : ℕ) (hs : s.Prime) : n.factorization s ≤ 2 := by
      have h := hcnExpLeTwo hn hs
      omega
    by_cases h7 : 7 ≤ p
    · exact hcnSmallTwo hn hp h7 hp2 (by omega) (hcap 3 Nat.prime_three)
    · have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
      have hbound := hcnSmallSupport hn.1.ne' (fun s hs hsd =>
        ⟨(hmax s hs hsd).trans (by omega), hcap s hs⟩)
      omega

theorem OMA.solution : OMA.R_oeis_a317518_R1_H2_R1.H1 := by
  intro n hn hrec s he
  exact hcnLargeSquareImpossible hrec (by omega) ((isSquare_iff_exists_sq n).mpr ⟨s, he⟩)
