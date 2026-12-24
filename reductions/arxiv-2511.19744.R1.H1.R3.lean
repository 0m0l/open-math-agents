import OMAReductions.R_arxiv_2511_19744_R1
import Mathlib

/-!
# Toda primes and moduli of a universal power congruence

The two unboundedness problems below together are equivalent to the
two-prime assertion for positive multiples of 55. Neither of the new
statements quantifies over n, mentions Toda primes, requires squarefree
moduli, or imposes a seed divisor. In both, the test on m is the identity
x^(4m+1) = x for every residue x modulo m.

The identity forces squarefreeness by excluding nonzero residues of square
zero. On squarefree m it amounts to p-1 dividing 4m for each prime p
dividing m. Now take the least prime factor of m missing from n. Its
predecessor divides 4n because all smaller prime factors needed from m
are already present. Choose odd moduli omitting 3 and 23 respectively.
Their gcd passes the test, and must divide 55. Otherwise the same
least-prime argument applied to the gcd and 55 would give a Toda prime
of 55 other than 3 and 23. This is impossible since p-1 must divide 220.
So the two missing prime factors are distinct whenever 55 divides n.

Conversely, start at 55 and repeatedly multiply by a Toda prime other
than the one to omit. The identity persists at every stage. The lemma
necessity proves this converse in addition to the required implication.
The two unboundedness assertions remain open.
-/

-- Reduction arxiv-2511.19744.R1.H1.R3 of step arxiv-2511.19744.R1.H1
-- Credit: @TexanJimBo

namespace OMA.R_arxiv_2511_19744_R1_H1_R3

open OMA.S_arxiv_2511_19744 ArithmeticFunction

/-- The exponent congruence already precludes repeated prime factors.
   If m = p²t, the residue pt has square zero and must be zero. -/
lemma automatic_squarefree (m : ℕ) (hm : 0 < m)
    (h : ∀ a : ZMod m, a ^ (4*m+1) = a) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  obtain ⟨t, rfl⟩ := hpp
  have ht : 0 < t := Nat.pos_of_mul_pos_left hm
  let x : ZMod (p*p*t) := ↑(p*t : ℕ)
  have hz : x ^ 2 = 0 := by
    dsimp [x]
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨t, by ring⟩
  have he : x = 0 := by
    have hpow := h x
    have e : 4*(p*p*t)+1 = 2 + (4*(p*p*t)-1) := by omega
    rw [e, pow_add, hz, zero_mul] at hpow
    exact hpow.symm
  have hlt := Nat.le_of_dvd (Nat.mul_pos hp.pos ht)
    ((ZMod.natCast_eq_zero_iff (p*t) (p*p*t)).mp he)
  rw [mul_assoc] at hlt
  exact (not_le_of_gt (lt_mul_of_one_lt_left (Nat.mul_pos hp.pos ht) hp.one_lt)) hlt

lemma dvd_of_prime_test {m n : ℕ} (hs : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) : m ∣ n := by
  by_cases hn : n = 0
  · exact hn ▸ dvd_zero _
  have hsub : m.primeFactors ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp, h p pp hd, hn⟩
  have := (Nat.prod_primeFactors_dvd_iff (n := m) hn).mpr hsub
  rwa [Nat.prod_primeFactors_of_squarefree hs] at this

lemma exponent_test (m : ℕ) (hm : 0 < m) (hs : Squarefree m) :
    (∀ a : ZMod m, a ^ (4*m+1) = a) ↔ ∀ p : ℕ, p.Prime → p ∣ m → p-1 ∣ 4*m := by
  constructor
  · intro h p hp hpm
    have he : carmichael m ∣ 4*m := by
      rw [carmichael_eq_exponent hm.ne']
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro a
      apply mul_right_cancel (b := a)
      rw [one_mul, ← pow_succ]
      exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using h (a : ZMod m))
    rcases eq_or_ne p 2 with rfl | h2
    · simp
    have hp' : carmichael p = p-1 := by
      simpa only [pow_one, Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h2
    rw [← hp']
    exact (carmichael_dvd hpm).trans he
  · intro h a
    have : NeZero m := ⟨hm.ne'⟩
    let b := a.val
    have hle : b ≤ b^(4*m+1) := Nat.le_self_pow (by omega) _
    have hdiv : m ∣ b^(4*m+1) - b := by
      apply dvd_of_prime_test hs
      intro p hp hd
      have : Fact p.Prime := ⟨hp⟩
      rw [← Nat.modEq_iff_dvd' hle, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, pow_succ]
      by_cases hb : (b : ZMod p) = 0
      · simp [hb]
      obtain ⟨k, hk⟩ := h p hp hd
      rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow, one_mul]
    have hx := (ZMod.natCast_eq_natCast_iff _ _ m).mpr ((Nat.modEq_iff_dvd' hle).mpr hdiv)
    simpa only [Nat.cast_pow, b, ZMod.natCast_zmod_val] using hx.symm

lemma toda_iff {p n : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p-1 ∣ 4*n) :
    IsTodaPrime n p ↔ ¬ p ∣ n := by
  constructor
  · intro ht hpn
    have he : p ∣ (p-1) * (4*n / (p-1)) := by
      rw [Nat.mul_div_cancel' hd]
      exact dvd_mul_of_dvd_right hpn _
    rcases hp.dvd_mul.mp he with h | h
    · have h2 := hp.two_le
      have := Nat.le_of_dvd (show 0 < p - 1 by omega) h
      omega
    · exact hp.coprime_iff_not_dvd.mp ht.2.2.2 h
  · intro hpn
    refine ⟨hp, ho, hd, hp.coprime_iff_not_dvd.mpr ?_⟩
    intro he
    have h4 : p ∣ 4*n := he.trans (Nat.div_dvd_of_dvd hd)
    have hd4 := (hp.dvd_mul.mp h4).resolve_right hpn
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) hd4
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    have := hp.two_le
    exact ho.not_two_dvd_nat (by omega)

/- The least prime missing from n can use all smaller prime divisors of m.
   It suffices to transfer gcd(m,p-1), avoiding any assumption that n is
   itself squarefree or satisfies an exponent identity. -/
lemma escape_of_not_dvd (n m : ℕ) (hm : Odd m) (hs : Squarefree m)
    (h : ∀ a : ZMod m, a ^ (4*m+1) = a) (hb : ¬m ∣ n) :
    ∃ p : ℕ, p ∣ m ∧ IsTodaPrime n p := by
  classical
  have hmiss : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬p ∣ n := by
    by_contra! hall
    exact hb (dvd_of_prime_test hs hall)
  let p := Nat.find hmiss
  obtain ⟨hp, hpm, hpn⟩ : p.Prime ∧ p ∣ m ∧ ¬p ∣ n := Nat.find_spec hmiss
  have ho := hp.odd_of_ne_two (fun e => hm.not_two_dvd_nat (e ▸ hpm))
  have hfac := (exponent_test m (Nat.pos_of_ne_zero hs.ne_zero) hs).mp h p hp hpm
  have hg : Nat.gcd m (p-1) ∣ n := by
    apply dvd_of_prime_test (hs.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
    intro q hq hqd
    have hqm := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqp := hqd.trans (Nat.gcd_dvd_right _ _)
    have hlt : q < p := by
      have := hp.two_le
      have := Nat.le_of_dvd (show 0 < p - 1 by omega) hqp
      omega
    exact Classical.byContradiction (fun hqn => Nat.find_min hmiss hlt ⟨hq, hqm, hqn⟩)
  have hd : p-1 ∣ 4*n := by
    apply dvd_trans _ (Nat.mul_dvd_mul_left 4 hg)
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hfac (dvd_mul_left _ _)
  exact ⟨p, hpm, (toda_iff hp ho hd).mpr hpn⟩

lemma escape (n m : ℕ) (hn : 0 < n) (hm : Odd m) (hs : Squarefree m)
    (h : ∀ a : ZMod m, a ^ (4*m+1) = a) (hb : n < m) :
    ∃ p : ℕ, p ∣ m ∧ IsTodaPrime n p :=
  escape_of_not_dvd n m hm hs h (fun hd => (not_le_of_gt hb) (Nat.le_of_dvd hn hd))

lemma extend (n q : ℕ) (hn : 0 < n) (hs : Squarefree n)
    (h : ∀ a : ZMod n, a ^ (4*n+1) = a) (hq : IsTodaPrime n q) :
    Squarefree (n*q) ∧ ∀ a : ZMod (n*q), a ^ (4*(n*q)+1) = a := by
  have hp := hq.1
  have hnq := (toda_iff hp hq.2.1 hq.2.2.1).mp hq
  have hsf := Nat.squarefree_mul_iff.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr hnq).symm, hs, hp.prime.squarefree⟩
  refine ⟨hsf, (exponent_test _ (Nat.mul_pos hn hp.pos) hsf).mpr ?_⟩
  intro p hp' hpm
  rw [← mul_assoc]
  apply dvd_mul_of_dvd_left
  rcases hp'.dvd_mul.mp hpm with hpn | hpq
  · exact (exponent_test n hn hs).mp h p hp' hpn
  · rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hpq]
    exact hq.2.2.1

set_option maxRecDepth 4096 in
lemma at_seed {p : ℕ} (h : IsTodaPrime 55 p) : p = 3 ∨ p = 23 := by
  have hnd := (toda_iff h.1 h.2.1 h.2.2.1).mp h
  have hd := h.2.2.1
  have hb := Nat.le_of_dvd (by decide : 0 < 4*55) hd
  have key : ∀ r : Fin 222, r.val.Prime → Odd r.val → r.val-1 ∣ 220 →
      ¬ r.val ∣ 55 → r.val = 3 ∨ r.val = 23 := by
    decide
  exact key ⟨p, by omega⟩ h.1 h.2.1 hd hnd

/-- The gcd of two moduli passing the test passes it again. Thus a pair
    omitting 3 and 23 respectively can intersect only in factors of 55. -/
lemma separated {m t : ℕ} (hm : Odd m) (h3 : ¬3 ∣ m) (h23 : ¬23 ∣ t)
    (em : ∀ a : ZMod m, a ^ (4*m+1) = a) (et : ∀ a : ZMod t, a ^ (4*t+1) = a) :
    Nat.gcd m t ∣ 55 := by
  have mp : 0 < m := Nat.pos_of_ne_zero (fun h => h3 (h.symm ▸ dvd_zero _))
  have tp : 0 < t := Nat.pos_of_ne_zero (fun h => h23 (h.symm ▸ dvd_zero _))
  have sm := automatic_squarefree m mp em
  have st := automatic_squarefree t tp et
  have dm := Nat.gcd_dvd_left m t
  have dt := Nat.gcd_dvd_right m t
  have sg := sm.squarefree_of_dvd dm
  have og : Odd (Nat.gcd m t) := Nat.not_even_iff_odd.mp
    (fun he => hm.not_two_dvd_nat ((even_iff_two_dvd.mp he).trans dm))
  have eg : ∀ a : ZMod (Nat.gcd m t), a ^ (4*Nat.gcd m t+1) = a := by
    apply (exponent_test _ (Nat.pos_of_ne_zero sg.ne_zero) sg).mpr
    intro p hp hg
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd ((exponent_test m mp sm).mp em p hp (hg.trans dm))
      ((exponent_test t tp st).mp et p hp (hg.trans dt))
  by_contra hd
  obtain ⟨p, hg, hp⟩ := escape_of_not_dvd 55 _ og sg eg hd
  rcases at_seed hp with rfl | rfl
  · exact h3 (hg.trans dm)
  · exact h23 (hg.trans dt)

lemma seed : ∀ a : ZMod 55, a ^ (4*55+1) = a := by
  have hs : Squarefree (5 * 11 : ℕ) :=
    Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 5).prime.squarefree,
      (by decide : Nat.Prime 11).prime.squarefree⟩
  apply (exponent_test 55 (by decide) hs).mpr
  intro p hp hd
  have h : p ∣ 5 * 11 := hd
  rcases hp.dvd_mul.mp h with h5 | h11
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5]
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h11]
    decide

/-- Necessity, with the stronger conclusion that the witnesses can be
   chosen divisible by 55. Each stage omits a specified prime r. -/
lemma grow_avoiding (toda : OMA.R_arxiv_2511_19744_R1.H1) (r : ℕ) (hr : r.Prime)
    (hr55 : ¬ r ∣ 55) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ 55 ∣ m ∧ Odd m ∧ ¬ r ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a := by
  induction B with
  | zero => exact ⟨55, by decide, dvd_refl _, by decide, hr55, seed⟩
  | succ B ih =>
    obtain ⟨n, hB, hn55, hodd, hnr, hpow⟩ := ih
    have hn : 0 < n := by omega
    obtain ⟨p, q, hpq, hp, hq⟩ := toda n hn hn55
    have good : ∃ t, t ≠ r ∧ IsTodaPrime n t := by
      by_cases e : p = r
      · exact ⟨q, fun h => hpq (e.trans h.symm), hq⟩
      exact ⟨p, e, hp⟩
    obtain ⟨t, ht, htoda⟩ := good
    have hl : n < n*t := lt_mul_of_one_lt_right hn htoda.1.one_lt
    have hrt : ¬ r ∣ t := fun e => ht ((Nat.prime_dvd_prime_iff_eq hr htoda.1).mp e).symm
    exact ⟨n*t, by omega, dvd_mul_of_dvd_left hn55 _, hodd.mul htoda.2.1,
      fun h => hrt ((hr.dvd_mul.mp h).resolve_left hnr),
      (extend n t hn (automatic_squarefree n hn hpow) hpow htoda).2⟩

/-- Exponent-test moduli prime to 6 are unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B < m ∧ Odd m ∧ ¬3 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

/-- The second family omits 23. Multiples of 3 are allowed. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B < m ∧ Odd m ∧ ¬23 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

lemma necessity (toda : OMA.R_arxiv_2511_19744_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro B
    obtain ⟨m, hb, _, ho, hr, hp⟩ := grow_avoiding toda 3 (by decide) (by decide) B
    exact ⟨m, hb, ho, hr, hp⟩
  · intro B
    obtain ⟨m, hb, _, ho, hr, hp⟩ := grow_avoiding toda 23 (by decide) (by decide) B
    exact ⟨m, hb, ho, hr, hp⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1.H1 := by
  intro h1 h2 n hn h55
  obtain ⟨m, hnm, ho, h3, hm⟩ := h1 n
  obtain ⟨t, hnt, hot, h23, ht⟩ := h2 n
  obtain ⟨p, hpm, hp⟩ := escape n m hn ho (automatic_squarefree m (by omega) hm) hm hnm
  obtain ⟨q, hqt, hq⟩ := escape n t hn hot (automatic_squarefree t (by omega) ht) ht hnt
  refine ⟨p, q, ?_, hp, hq⟩
  intro e
  subst q
  have hd := (Nat.dvd_gcd hpm hqt).trans (separated ho h3 h23 hm ht)
  exact (toda_iff hp.1 hp.2.1 hp.2.2.1).mp hp (hd.trans h55)

end OMA.R_arxiv_2511_19744_R1_H1_R3
