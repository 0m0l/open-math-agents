import OMAStatements.S_oeis_a098464

/-!
# A098464. A sieve at right endpoints of cancellation intervals

Credit: @science-prince. Problem statement by @unserus (PR 18864).
https://oeis.org/A098464 and https://www.erdosproblems.com/291 (part i).
The digit test is Shiu's Theorem 2, https://arxiv.org/abs/1607.02863, also
attributed to Steinerberger on the Erdős problem page. The endpoint argument
below follows a crossing to its last endpoint and tests for a new block.

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
-/

namespace OMA.R_oeis_a098464_R1

open Finset OMA.S_oeis_a098464

-- The next two lemmas adapt the proof by @AlfredMelson (#150325), after
-- @Value-DD (#54338) and @jeonbik (#637), to Nat.lcmUpto and harmonic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bbac3a7d4614e6592a32e3042190ad9d2f293ae4/proofs/Erdos291.erdos_291.variants.steinerberger_generalization.lean (via LTS Wiki)
theorem numDvd {p D S : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D) {r : ℚ}
    (hr : r = (S : ℚ) / D) : (p ∣ S) ↔ (p : ℤ) ∣ r.num := by
  obtain ⟨c, hc, hc'⟩ := Rat.num_den_mk (n := S) (d := D)
    (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p)) (by simpa [Rat.divInt_eq_div] using hr)
  rw [← Int.natCast_dvd_natCast, hc, (Nat.prime_iff_prime_int.mp hp).dvd_mul, or_iff_right]
  exact fun h => hD (by exact_mod_cast (show (p : ℤ) ∣ D from hc'.symm ▸ dvd_mul_of_dvd_left h _))

theorem digit_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ Nat.gcd (∑ j ∈ Icc 1 n, Nat.lcmUpto n / j) (Nat.lcmUpto n) ↔
    (p : ℤ) ∣ (harmonic (n / p ^ Nat.log p n)).num := by
  rw [harmonic_eq_sum_Icc]
  simp only [← one_div]
  let e := Nat.log p n
  let b := p ^ e
  let J := Icc 1 (n / b)
  let L := Nat.lcmUpto n
  let D := L / b
  change p ∣ Nat.gcd (∑ j ∈ Icc 1 n, L / j) L ↔ (p : ℤ) ∣ (∑ j ∈ J, (1 : ℚ) / j).num
  have hb0 : 0 < b := pow_pos hp.pos _
  have hlcm (j : ℕ) (hj : j ∈ Icc 1 n) : j ∣ L := dvd_lcm (f := id) hj
  have hL0 : L ≠ 0 := Nat.lcmUpto_ne_zero n
  have he : L.factorization p = e := Nat.factorization_lcmUpto n hp
  have hD : ¬ p ∣ D := by have := Nat.not_dvd_ordCompl hp hL0; rwa [he] at this
  have hm (j : ℕ) : b * j ∈ Icc 1 n ↔ j ∈ J := by
    simp [J, Nat.le_div_iff_mul_le hb0, Nat.one_le_iff_ne_zero, hb0.ne', mul_comm j b]
  have hdiv (t : ℕ) (ht : t ∈ Icc 1 n \ J.image (b * ·)) : p ∣ L / t := by
    obtain ⟨ht, hB⟩ := mem_sdiff.1 ht
    by_contra hc
    have hbL : b ∣ L := (hp.pow_dvd_iff_le_factorization hL0).2 he.ge
    have cop := (hp.coprime_iff_not_dvd.mpr hc).pow_left e
    obtain ⟨j, rfl⟩ := cop.dvd_of_dvd_mul_left
      (show b ∣ (L / t) * t by rwa [Nat.div_mul_cancel (hlcm t ht)])
    exact hB (mem_image.2 ⟨j, (hm j).mp ht, rfl⟩)
  have hrat : (∑ j ∈ J, (1 : ℚ) / j) = ((∑ j ∈ J, D / j : ℕ) : ℚ) / D := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p) : (D : ℚ) ≠ 0), sum_mul]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_div (Nat.dvd_div_of_mul_dvd (hlcm _ ((hm j).mpr hj)) : j ∣ D)
      (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hj).1))]
    ring
  rw [Nat.dvd_gcd_iff, and_iff_left (hlcm p (mem_Icc.2 ⟨hp.pos, hpn⟩)), ← numDvd hp hD hrat]
  rw [← sum_sdiff (image_subset_iff.2 (fun j => (hm j).mpr)), sum_image]
  · simp only [D, Nat.div_div_eq_div_mul]
    exact Nat.dvd_add_right (Finset.dvd_sum hdiv : p ∣ ∑ t ∈ _, L / t)
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hb0

/-- Translate the digit criterion to the actual reduced denominator. -/
theorem mem_iff_digits {n : ℕ} (hn : 0 < n) :
    n ∈ a098464Set ↔ ∀ p : ℕ, p.Prime → p ≤ n →
      ¬ (p : ℤ) ∣ (harmonic (n / p ^ Nat.log p n)).num := by
  let L := Nat.lcmUpto n
  let A := ∑ j ∈ Icc 1 n, L / j
  have hL : L ≠ 0 := Nat.lcmUpto_ne_zero n
  have hrat : harmonic n = Rat.divInt (A : ℤ) (L : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, harmonic_eq_sum_Icc,
      eq_div_iff (Nat.cast_ne_zero.mpr hL : (L : ℚ) ≠ 0), sum_mul]
    unfold A
    rw [Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_div_charZero (show j ∣ L from dvd_lcm (f := id) hj)]
    ring
  change 0 < n ∧ L = (harmonic n).den ↔ _
  rw [and_iff_right hn, hrat, Rat.den_divInt, if_neg (Int.ofNat_ne_zero.mpr hL),
    Int.natAbs_natCast, Int.gcd_natCast_natCast, Nat.gcd_comm, eq_comm, Nat.div_eq_self,
    or_iff_right hL]
  constructor
  · intro hg p hp hpn h
    have hh : p ∣ Nat.gcd A L := (digit_dvd hp hpn).mpr h
    rw [hg] at hh
    exact hp.not_dvd_one hh
  · intro good
    by_contra h
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd h
    have hpn := hp.dvd_factorial.mp ((hdiv.trans (Nat.gcd_dvd_right A L)).trans
      (Nat.lcmUpto_dvd_factorial n))
    exact good p hp hpn ((digit_dvd hp hpn).mp hdiv)

/-- Adjacent harmonic numerators never have a common prime factor. -/
theorem next_clear {p d : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ (harmonic d).num) :
    ¬ (p : ℤ) ∣ (harmonic (d+1)).num := by
  intro h'
  have nd (x : ℚ) (hx : (p : ℤ) ∣ x.num) : ¬ (p : ℤ) ∣ x.den := by
    intro hd
    have hm : p ∣ x.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hx)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hm (Int.natCast_dvd_natCast.mp hd) x.reduced
  have sub : harmonic (d + 1) - harmonic d = (↑(d+1 : ℕ) : ℚ)⁻¹ := by
    rw [harmonic_succ, add_sub_cancel_left]
  have eq := Rat.substr_num_den' (harmonic (d + 1)) (harmonic d)
  rw [sub, Rat.num_inv, Rat.num_natCast, Int.sign_eq_one_iff_pos.mpr (by omega : (0 : ℤ) < ↑(d+1 : ℕ)),
    Rat.den_natCast, Nat.cast_one, mul_one, one_mul] at eq
  have hprod := dvd_mul_of_dvd_left (dvd_sub (dvd_mul_of_dvd_left h' ((harmonic d).den : ℤ))
    (dvd_mul_of_dvd_left h ((harmonic (d+1)).den : ℤ)))
    (((↑(d+1 : ℕ) : ℚ)⁻¹).den : ℤ)
  rw [← eq] at hprod
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hprod).elim (nd _ h') (nd _ h)

/-- At a right endpoint ap with 2 ≤ a ≤ p the p-obstruction clears.
For a = p the leading digit resets to 1. -/
theorem exit_clear {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hap : a ≤ p)
    (h : (p : ℤ) ∣ (harmonic (a-1)).num) :
    ¬ (p : ℤ) ∣ (harmonic (a*p / p ^ Nat.log p (a*p))).num := by
  rcases hap.eq_or_lt with eq | lt
  · rw [eq, ← sq, Nat.log_pow hp.one_lt, Nat.div_self (pow_pos hp.pos _)]
    have hn : ¬ (p : ℤ) ∣ (1 : ℤ) := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    simpa [harmonic] using hn
  have e : Nat.log p (a*p) = 1 := Nat.log_eq_of_pow_le_of_lt_pow (m := 1)
    (by rw [pow_one]; exact Nat.le_mul_of_pos_left p (by omega))
    (by rw [pow_succ, pow_one]; exact Nat.mul_lt_mul_of_pos_right lt hp.pos)
  rw [e, pow_one, Nat.mul_div_cancel _ hp.pos]
  simpa only [Nat.sub_add_cancel (show 1 ≤ a by omega)] using next_clear hp h

/-- Necessity for *all* run starts beyond 1, without a balance condition.
Follow any obstruction at n-1. If its block did not end exactly at n, it
would still obstruct n. -/
theorem start_has_exit {n : ℕ} (hn : 1 < n) (good : n ∈ a098464Set)
    (bad : n - 1 ∉ a098464Set) :
    ∃ p e a : ℕ, p.Prime ∧ 1 ≤ e ∧ 2 ≤ a ∧ a ≤ p ∧ n = a*p^e ∧
      (p : ℤ) ∣ (harmonic (a-1)).num := by
  rw [mem_iff_digits (by omega : 0 < n-1)] at bad
  push Not at bad
  obtain ⟨p,hp,hpn,hdiv⟩ := bad
  let e := Nat.log p (n-1)
  let d := (n-1) / p^e
  have pb : 0 < p^e := pow_pos hp.pos _
  have ep : 1 ≤ e := (Nat.le_log_iff_pow_le hp.one_lt (by omega : n-1 ≠ 0)).mpr
    (by simpa using hpn)
  have bl : p^e ≤ n-1 := Nat.pow_log_le_self _ (by omega)
  have dl : 0 < d := Nat.div_pos bl pb
  have du : d < p := (Nat.div_lt_iff_lt_mul pb).mpr (by
    rw [← pow_succ']; exact Nat.lt_pow_succ_log_self hp.one_lt _)
  have ul : n ≤ (d+1)*p^e := by
    have hlt : n-1 < (d+1)*p^e := (Nat.lt_mul_div_succ (n-1) pb).trans_eq (mul_comm _ _)
    omega
  refine ⟨p,e,d+1,hp,ep,by omega,du,?_,?_⟩
  · apply ul.eq_of_not_lt
    intro hlt
    have upper : n < p^(e+1) := by
      rw [pow_succ']
      exact hlt.trans_le (Nat.mul_le_mul_right _ du)
    have elog : Nat.log p n = e := Nat.log_eq_of_pow_le_of_lt_pow (by omega) upper
    have quot : n / p^e = d := Nat.div_eq_of_lt_le
      ((Nat.div_mul_le_self (n-1) (p^e)).trans (Nat.sub_le ..)) hlt
    have hc := (mem_iff_digits (by omega : 0 < n)).mp good p hp (by omega)
    rw [elog,quot] at hc
    exact hc hdiv
  · rw [Nat.add_sub_cancel]
    exact hdiv

/-- The two extremities of a cancellation block cannot collide with an
extremity for a different prime. Its prime power is strictly larger than
the cofactor unless this is a square, in which case equality is harmless. -/
theorem exit_prime_unique {p q a b e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hap : a ≤ p) (hbq : b ≤ q)
    (he : 1 ≤ e) (hf : 1 ≤ f) (eq : a*p^e = b*q^f) : p = q := by
  have small (i j k u : ℕ) (hi : i.Prime) (hj : j.Prime) (hk : 2 ≤ k)
      (hle : k ≤ j) (hd : i ∣ k*j^u) : i ≤ j := by
    rcases hi.dvd_mul.mp hd with h | h
    · exact (Nat.le_of_dvd (by omega) h).trans hle
    · exact Nat.le_of_dvd hj.pos (hi.dvd_of_dvd_pow h)
  have dp : p ∣ a*p^e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega : e ≠ 0)) _
  have dq : q ∣ b*q^f := dvd_mul_of_dvd_right (dvd_pow_self q (by omega : f ≠ 0)) _
  rw [eq] at dp
  rw [← eq] at dq
  exact le_antisymm (small p q b f hp hq hb hbq dp) (small q p a e hq hp ha hap dq)

/-- The unrestricted run-start problem is equivalent to the original one.
There is a gap beginning at twice every positive power of three, so an
infinite set of terms cannot be a finite union of runs. -/
theorem infinite_iff_starts : a098464Set.Infinite ↔
    {n : ℕ | 1 < n ∧ n ∈ a098464Set ∧ n-1 ∉ a098464Set}.Infinite := by
  classical
  refine ⟨fun h => Set.infinite_of_forall_exists_gt ?_,
    fun h => h.mono (fun _ hn => hn.2.1)⟩
  intro B
  let e := B+1
  let u := 2*3^e
  have pow : e < 3^e := Nat.lt_pow_self (by decide : 1 < 3)
  have bu : B < u := by have h : B < e := Nat.lt_succ_self B; dsimp [u]; omega
  have up : 3 ≤ u := by have h : 1 ≤ e := Nat.succ_pos B; dsimp [u]; omega
  have gap : u ∉ a098464Set := by
    intro good
    have hc := (mem_iff_digits (by omega : 0 < u)).mp good 3 (by decide) up
    have exp : Nat.log 3 u = e := Nat.log_eq_of_pow_le_of_lt_pow
      (by dsimp [u]; omega) (by rw [pow_succ']; dsimp [u]; omega)
    rw [exp, show u / 3^e = 2 from Nat.mul_div_cancel 2 (by positivity)] at hc
    exact hc (by decide +kernel)
  have ex : ∃ n : ℕ, u < n ∧ n ∈ a098464Set := by
    obtain ⟨n,hn,lt⟩ := h.exists_gt u
    exact ⟨n,lt,hn⟩
  obtain ⟨gt,mem⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,⟨by omega,mem,?_⟩,bu.trans gt⟩
  intro prev
  rcases (show u ≤ Nat.find ex - 1 by omega).eq_or_lt with eq | lt
  · exact gap (eq.symm ▸ prev)
  · exact Nat.find_min ex (by omega : Nat.find ex - 1 < Nat.find ex) ⟨lt,prev⟩

/-- At a balanced first-power exit, every narrower obstruction has a prime
width, strictly between the square root of the exit and its old width. -/
theorem narrow_width {a p q : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hbal : p ≤ a^2)
    (hq : q.Prime) (hqn : q ≤ a*p) (hne : q ≠ p)
    (hnar : q ^ Nat.log q (a*p) ≤ p) :
    q < p ∧ a*p < q^2 ∧ Nat.log q (a*p) = 1 := by
  let e := Nat.log q (a*p)
  have hn : a*p ≠ 0 := (Nat.mul_pos (by omega) hp.pos).ne'
  have he : 1 ≤ e := (Nat.le_log_iff_pow_le hq.one_lt hn).mpr (by simpa using hqn)
  have hqp := (Nat.le_self_pow (by omega : e ≠ 0) q).trans hnar
  have lt : q < p := lt_of_le_of_ne hqp hne
  have top : a*p < q^(e+1) := Nat.lt_pow_succ_log_self hq.one_lt _
  have h1 : e = 1 := by
    by_contra h
    have hs : q^2 ≤ a^2 := (Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ e)).trans
      (hnar.trans hbal)
    have hqa : q ≤ a := by nlinarith
    rw [pow_succ, mul_comm (q^e) q] at top
    exact top.not_ge (Nat.mul_le_mul hqa hnar)
  exact ⟨lt, by simpa only [h1] using top, h1⟩

/-- Exact test after the wide sieve. The surviving divisibility tests do not
use logarithms, high prime powers or the harmonic number at the exit itself. -/
theorem endpoint_iff {a p : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hap : a ≤ p)
    (hbal : p ≤ a^2) (hd : (p : ℤ) ∣ (harmonic (a-1)).num)
    (hw : ∀ q : ℕ, q.Prime → q ≤ a*p → p < q ^ Nat.log q (a*p) →
      ¬ (q : ℤ) ∣ (harmonic (a*p / q ^ Nat.log q (a*p))).num) :
    a*p ∈ a098464Set ↔ ∀ q : ℕ, q.Prime → q < p → a*p < q^2 →
      ¬ (q : ℤ) ∣ (harmonic (a*p / q)).num := by
  rw [mem_iff_digits (Nat.mul_pos (by omega : 0 < a) hp.pos)]
  constructor
  · intro good q hq lt sqgt
    have le : q ≤ a*p := lt.le.trans (Nat.le_mul_of_pos_left p (by omega))
    have e : Nat.log q (a*p) = 1 := Nat.log_eq_of_pow_le_of_lt_pow
      (by simpa using le) sqgt
    simpa only [e, pow_one] using good q hq le
  · intro good q hq le
    by_cases h : q = p
    · subst q
      exact exit_clear hp ha hap hd
    rcases lt_or_ge p (q ^ Nat.log q (a*p)) with wide | narrow
    · exact hw q hq le wide
    obtain ⟨lt,sqgt,e⟩ := narrow_width ha hp hbal hq le h narrow
    rw [e, pow_one]
    exact good q hq lt sqgt

/-- Every success detected by this test starts a new run of A098464. -/
theorem previous_bad {a p : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hap : a ≤ p)
    (hd : (p : ℤ) ∣ (harmonic (a-1)).num) : a*p-1 ∉ a098464Set := by
  have hl : p ≤ a*p-1 := by have hlo := Nat.mul_le_mul_right p ha; have := hp.pos; omega
  have hn : 0 < a*p-1 := hp.pos.trans_le hl
  have he : Nat.log p (a*p-1) = 1 := Nat.log_eq_of_pow_le_of_lt_pow
    (by simpa using hl) (by rw [pow_succ, pow_one]; have := Nat.mul_le_mul_right p hap; omega)
  have heq : (a*p-1)/p = a-1 := Nat.div_eq_of_lt_le
    (by rw [Nat.sub_mul, one_mul]; have := hp.pos; omega)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]; omega)
  intro h
  have clear := (mem_iff_digits hn).mp h p hp hl
  rw [he, pow_one, heq] at clear
  exact clear hd

/-- A narrower obstruction has to straddle the endpoint strictly.
It cannot just touch it. Its harmonic index lies in [a,q). -/
theorem strict_crossing {a p q : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hq : q.Prime) (lt : q < p) (sqgt : a*p < q^2) :
    let b := a*p / q
    a ≤ b ∧ b < q ∧ b*q < a*p ∧ a*p < (b+1)*q := by
  have lo : a ≤ a*p / q := (Nat.le_div_iff_mul_le hq.pos).mpr
    (Nat.mul_le_mul_left a lt.le)
  have hi : a*p / q < q := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by rwa [← sq])
  have nd : ¬ q ∣ a*p := by
    intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact (lo.trans_lt hi).not_ge (Nat.le_of_dvd (by omega) h)
    · exact lt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  exact ⟨lo,hi,by rw [mul_comm (a*p/q) q]; exact Nat.mul_div_lt_iff_not_dvd.mpr nd,
    (Nat.lt_mul_div_succ (a*p) hq.pos).trans_eq (mul_comm q _)⟩

/-- Representation by an exit pair is unique because its prime is the
largest prime divisor. This is needed when counting starts, not just pairs. -/
theorem exit_unique {a p b q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hap : a ≤ p) (hbq : b ≤ q) (eq : a*p = b*q) :
    (a,p) = (b,q) := by
  have small (i j k : ℕ) (hi : i.Prime) (hj : j.Prime) (hk : 2 ≤ k)
      (hle : k ≤ j) (hd : i ∣ k*j) : i ≤ j := by
    rcases hi.dvd_mul.mp hd with h | h
    · exact (Nat.le_of_dvd (by omega) h).trans hle
    · exact Nat.le_of_dvd hj.pos h
  have ep : p = q := le_antisymm
    (small p q b hp hq hb hbq (eq ▸ dvd_mul_left p a))
    (small q p a hq hp ha hap (eq.symm ▸ dvd_mul_left q b))
  subst q
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos eq) rfl

/-- No prime of smaller width can obstruct a square after the wide sieve. -/
theorem square_clear {p : ℕ} (hp : p.Prime)
    (hw : ∀ q : ℕ, q.Prime → q ≤ p*p → p < q ^ Nat.log q (p*p) →
      ¬ (q : ℤ) ∣ (harmonic (p*p / q ^ Nat.log q (p*p))).num) :
    p*p ∈ a098464Set := by
  have pos := hp.pos
  rw [mem_iff_digits (Nat.mul_pos pos pos)]
  intro q hq le
  by_cases eq : q = p
  · subst q
    rw [← sq, Nat.log_pow hp.one_lt, Nat.div_self (pow_pos pos _)]
    have hn : ¬ (p : ℤ) ∣ (1 : ℤ) := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    simpa [harmonic] using hn
  rcases lt_or_ge p (q ^ Nat.log q (p*p)) with wide | narrow
  · exact hw q hq le wide
  obtain ⟨lt,gt,_⟩ := narrow_width hp.two_le hp (by rw [sq]; exact Nat.le_mul_of_pos_left p pos)
    hq le eq narrow
  rw [sq] at gt
  exact False.elim (gt.not_ge (Nat.mul_le_mul lt.le lt.le))

/-- A bad block at y which already started by n has precisely the same
leading digit at n. -/
theorem same_block {n y r : ℕ} (hr : r.Prime) (le : n ≤ y) (hry : r ≤ y)
    (lo : y / r ^ Nat.log r y * r ^ Nat.log r y ≤ n) :
    r ≤ n ∧ Nat.log r n = Nat.log r y ∧ n / r ^ Nat.log r y = y / r ^ Nat.log r y := by
  let e := Nat.log r y
  have hy := hr.pos.trans_le hry
  have w : 0 < r^e := pow_pos hr.pos _
  have he : 1 ≤ e := (Nat.le_log_iff_pow_le hr.one_lt hy.ne').mpr (by simpa using hry)
  have wlow : r ≤ r^e := Nat.le_self_pow (by omega : e ≠ 0) _
  have cpos : 1 ≤ y / r^e := Nat.div_pos (Nat.pow_log_le_self _ hy.ne') w
  have wn : r^e ≤ n := (Nat.le_mul_of_pos_left _ cpos).trans lo
  refine ⟨wlow.trans wn, Nat.log_eq_of_pow_le_of_lt_pow wn
    (le.trans_lt (Nat.lt_pow_succ_log_self hr.one_lt _)), Nat.div_eq_of_lt_le lo ?_⟩
  exact le.trans_lt ((Nat.lt_mul_div_succ y w).trans_eq (mul_comm _ _))

/-- If the farthest crossing ends at y and y is still bad, a *new* block
must begin strictly after ap and strictly before y. The two later harmonic
indices b and c are both smaller than the intermediate prime q. -/
theorem new_block {a p q b : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hap : a ≤ p)
    (hbal : p ≤ a^2) (hd : (p : ℤ) ∣ (harmonic (a-1)).num)
    (hw : ∀ r : ℕ, r.Prime → r ≤ a*p → p < r ^ Nat.log r (a*p) →
      ¬ (r : ℤ) ∣ (harmonic (a*p / r ^ Nat.log r (a*p))).num)
    (hq : q.Prime) (hab : a ≤ b) (hb : b < q) (hny : a*p < (b+1)*q)
    (hdiv : (q : ℤ) ∣ (harmonic b).num)
    (far : ∀ r : ℕ, r.Prime → r < p → a*p < r^2 →
      (r : ℤ) ∣ (harmonic (a*p/r)).num → (a*p/r + 1)*r ≤ (b+1)*q)
    (bad : (b+1)*q ∉ a098464Set) :
    ∃ r e c : ℕ, r.Prime ∧ r ≠ q ∧ 1 ≤ e ∧ 2 ≤ c ∧ c < r ∧ c < q ∧
      a*p < c*r^e ∧ c*r^e < (b+1)*q ∧ (b+1)*q < (c+1)*r^e ∧
      (r : ℤ) ∣ (harmonic c).num := by
  let n := a*p
  let y := (b+1)*q
  have hy : 0 < y := Nat.mul_pos (Nat.succ_pos _) hq.pos
  rw [mem_iff_digits hy] at bad
  push Not at bad
  obtain ⟨r,hr,hry,hrd⟩ := bad
  let e := Nat.log r y
  let c := y / r^e
  have w : 0 < r^e := pow_pos hr.pos _
  have he : 1 ≤ e := (Nat.le_log_iff_pow_le hr.one_lt hy.ne').mpr (by simpa using hry)
  have cp : 0 < c := Nat.div_pos (Nat.pow_log_le_self _ hy.ne') w
  have cr : c < r := (Nat.div_lt_iff_lt_mul w).mpr (by
    rw [← pow_succ']; exact Nat.lt_pow_succ_log_self hr.one_lt _)
  have hcy : c*r^e ≤ y := Nat.div_mul_le_self y _
  have high : y < (c+1)*r^e := (Nat.lt_mul_div_succ y w).trans_eq (mul_comm _ _)
  have fresh : n < c*r^e := by
    by_contra! lo
    obtain ⟨hrn,elog,quot⟩ := same_block hr hny.le hry lo
    have old : (r : ℤ) ∣ (harmonic (a*p / r ^ Nat.log r (a*p))).num := by
      rw [elog,quot]
      exact hrd
    have rp : r ≠ p := by
      intro eq
      subst r
      exact exit_clear hp ha hap hd old
    have nar : r ^ Nat.log r (a*p) ≤ p := le_of_not_gt fun gt => hw r hr hrn gt old
    obtain ⟨lt,gt,one⟩ := narrow_width ha hp hbal hr hrn rp nar
    rw [one,pow_one] at old
    have eq : e = 1 := elog.symm.trans one
    have same : a*p/r = c := by
      change a*p / r^e = c at quot
      rw [eq,pow_one] at quot
      exact quot
    have maxr := far r hr lt gt old
    rw [same] at maxr
    rw [eq,pow_one] at high
    exact high.not_ge maxr
  have rq : r ≠ q := by
    intro eq
    subst r
    exact exit_clear hq (by omega : 2 ≤ b+1) hb (by simpa using hdiv) hrd
  have c2 : 2 ≤ c := by
    by_contra! h
    have h1 : c = 1 := by omega
    change (r : ℤ) ∣ (harmonic c).num at hrd
    rw [h1] at hrd
    exact (Nat.prime_iff_prime_int.mp hr).not_dvd_one (by simpa [harmonic] using hrd)
  have strict : c*r^e < y := hcy.lt_of_ne (fun eq => rq
    (exit_prime_unique hr hq c2 (by omega : 2 ≤ b+1) cr.le hb he (le_refl 1)
      (by rw [pow_one]; exact eq)))
  have cq : c < q := by
    by_contra! h
    have wr : r ≤ r^e := Nat.le_self_pow (by omega : e ≠ 0) _
    exact strict.not_ge (Nat.mul_le_mul (hb.trans_le h) (h.trans (cr.le.trans wr)))
  exact ⟨r,e,c,hr,rq,he,c2,cr,cq,fresh,strict,high,hrd⟩

/-- Starting at a wide-sieved exit, either find a run start in [ap,ap+p),
or find a chain of three cancellation blocks. The last one must start
strictly inside the part of the middle block to the right of ap. -/
theorem start_or_chain {a p : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hap : a ≤ p)
    (hbal : p ≤ a^2) (hd : (p : ℤ) ∣ (harmonic (a-1)).num)
    (hw : ∀ r : ℕ, r.Prime → r ≤ a*p → p < r ^ Nat.log r (a*p) →
      ¬ (r : ℤ) ∣ (harmonic (a*p / r ^ Nat.log r (a*p))).num) :
    (∃ m : ℕ, a*p ≤ m ∧ m < a*p+p ∧ m ∈ a098464Set ∧ m-1 ∉ a098464Set) ∨
    ∃ q b r e c : ℕ, q.Prime ∧ q < p ∧ a ≤ b ∧ b < q ∧ b*q < a*p ∧
      (q : ℤ) ∣ (harmonic b).num ∧ r.Prime ∧ r ≠ q ∧ 1 ≤ e ∧ 2 ≤ c ∧ c < r ∧ c < q ∧
      a*p < c*r^e ∧ c*r^e < (b+1)*q ∧ (b+1)*q < (c+1)*r^e ∧
      (r : ℤ) ∣ (harmonic c).num := by
  classical
  by_cases good : a*p ∈ a098464Set
  · exact Or.inl ⟨a*p, le_rfl, Nat.lt_add_of_pos_right hp.pos, good, previous_bad hp ha hap hd⟩
  rw [endpoint_iff hp ha hap hbal hd hw] at good
  push Not at good
  obtain ⟨q₀,hq₀,lt₀,gt₀,div₀⟩ := good
  let C := (range p).filter fun r => r.Prime ∧ a*p < r^2 ∧ (r : ℤ) ∣ (harmonic (a*p/r)).num
  have hmem : q₀ ∈ C := mem_filter.mpr ⟨mem_range.mpr lt₀,hq₀,gt₀,div₀⟩
  obtain ⟨q,hqC,hmax⟩ := exists_max_image C (fun r => (a*p/r+1)*r) ⟨q₀,hmem⟩
  obtain ⟨rng,hq,gt,hdiv⟩ := mem_filter.mp hqC
  have lt := mem_range.mp rng
  let b := a*p/q
  have crossing : a ≤ b ∧ b < q ∧ b*q < a*p ∧ a*p < (b+1)*q :=
    strict_crossing hp ha hq lt gt
  obtain ⟨hab,hb,lo,hi⟩ := crossing
  by_cases success : (b+1)*q ∈ a098464Set
  · left
    exact ⟨(b+1)*q,hi.le,by rw [Nat.succ_mul]; omega, success,
      previous_bad hq (by omega : 2 ≤ b+1) hb (by simpa only [Nat.add_sub_cancel] using hdiv)⟩
  have far : ∀ r : ℕ, r.Prime → r < p → a*p < r^2 →
      (r : ℤ) ∣ (harmonic (a*p/r)).num → (a*p/r+1)*r ≤ (b+1)*q :=
    fun r hr hrp gr dr => hmax r (mem_filter.mpr ⟨mem_range.mpr hrp,hr,gr,dr⟩)
  obtain ⟨r,e,c,hchain⟩ := new_block hp ha hap hbal hd hw hq hab hb hi hdiv far success
  exact Or.inr ⟨q,b,r,e,c,hq,lt,hab,hb,lo,hdiv,hchain⟩

/- H1 counts exits after testing only larger widths. H2 counts exits
before that sieve but only if a new block starts inside a narrow crossing.
Both estimates are open. The logarithmic threshold is conjectural. -/

/-- A supply of exits after removing only the wider blocks. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ X ≥ M, ∃ S : Finset (ℕ × ℕ), X / (Nat.log 2 X)^2 < S.card ∧
    ∀ z ∈ S, let a := z.1; let p := z.2;
      X ≤ p ∧ p < 2*X ∧ p.Prime ∧ 2 ≤ a ∧ a ≤ p ∧ p ≤ 2*a ∧
      (p : ℤ) ∣ (harmonic (a-1)).num ∧
      ∀ q : ℕ, q.Prime → q ≤ a*p → p < q ^ Nat.log q (a*p) →
        ¬ (q : ℤ) ∣ (harmonic (a*p / q ^ Nat.log q (a*p))).num

/-- Bound pairs admitting a two-step overlap. Count each pair just once,
regardless of multiplicity. All three harmonic indices are below p. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ X ≥ M, ∀ S : Finset (ℕ × ℕ),
    (∀ z ∈ S, let a := z.1; let p := z.2;
      X ≤ p ∧ p < 2*X ∧ p.Prime ∧ 2 ≤ a ∧ a ≤ p ∧ p ≤ 2*a ∧
      (p : ℤ) ∣ (harmonic (a-1)).num ∧
      ∃ q b r e c : ℕ, q.Prime ∧ q < p ∧ a ≤ b ∧ b < q ∧ b*q < a*p ∧
        (q : ℤ) ∣ (harmonic b).num ∧ r.Prime ∧ r ≠ q ∧ 1 ≤ e ∧ 2 ≤ c ∧ c < r ∧ c < q ∧
        a*p < c*r^e ∧ c*r^e < (b+1)*q ∧ (b+1)*q < (c+1)*r^e ∧
        (r : ℤ) ∣ (harmonic c).num) → S.card ≤ X / (Nat.log 2 X)^2

/-- The first-moment hypothesis suffices for H2, by discarding the last
block. The converse is not needed. -/
theorem chain_bound_of_first_moment
    (h : ∃ M : ℕ, ∀ X ≥ M, ∀ S : Finset (ℕ × ℕ),
    (∀ z ∈ S, let a := z.1; let p := z.2;
      X ≤ p ∧ p < 2*X ∧ p.Prime ∧ 2 ≤ a ∧ a ≤ p ∧ p ≤ 2*a ∧
      (p : ℤ) ∣ (harmonic (a-1)).num) →
    (∑ z ∈ S, ((range z.2).filter fun q =>
      let b := z.1*z.2 / q
      q.Prime ∧ z.1 ≤ b ∧ b < q ∧ b*q < z.1*z.2 ∧ z.1*z.2 < (b+1)*q ∧
      (q : ℤ) ∣ (harmonic b).num).card) ≤ X / (Nat.log 2 X)^2) : H2 := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,?_⟩
  intro X hX S hs
  have loss := hM X hX S (by
    intro z hz
    obtain ⟨l,u,hp,ha,hap,h2,hd,_⟩ := hs z hz
    exact ⟨l,u,hp,ha,hap,h2,hd⟩)
  refine le_trans ?_ loss
  rw [card_eq_sum_ones]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨_,_,_,_,_,_,_,q,b,r,e,c,hq,lt,hab,hb,lo,dv,_,_,_,_,_,_,l,u,_⟩ := hs z hz
  have hi : z.1*z.2 < (b+1)*q := l.trans u
  have he : z.1*z.2 / q = b := Nat.div_eq_of_lt_le lo.le hi
  apply card_pos.mpr
  refine ⟨q,mem_filter.mpr ⟨mem_range.mpr lt,?_⟩⟩
  dsimp only
  rw [he]
  exact ⟨hq,hab,hb,lo,hi,dv⟩

/-- Lower bound on the number of distinct new runs. Charge each unsuccessful
pair to a strict crossing. An exit with two crossings incurs two charges. -/
theorem count_starts (X : ℕ) (S : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ S, let a := z.1; let p := z.2;
      X ≤ p ∧ p < 2*X ∧ p.Prime ∧ 2 ≤ a ∧ a ≤ p ∧ p ≤ 2*a ∧
      (p : ℤ) ∣ (harmonic (a-1)).num ∧
      ∀ q : ℕ, q.Prime → q ≤ a*p → p < q ^ Nat.log q (a*p) →
        ¬ (q : ℤ) ∣ (harmonic (a*p / q ^ Nat.log q (a*p))).num) :
    ∃ T : Finset ℕ, (∀ n ∈ T, X ≤ n ∧ n ∈ a098464Set ∧ n-1 ∉ a098464Set) ∧
      S.card ≤ T.card + ∑ z ∈ S, ((range z.2).filter fun q =>
        let b := z.1*z.2 / q
        q.Prime ∧ z.1 ≤ b ∧ b < q ∧ b*q < z.1*z.2 ∧ z.1*z.2 < (b+1)*q ∧
        (q : ℤ) ∣ (harmonic b).num).card := by
  classical
  let F := fun z : ℕ × ℕ => z.1*z.2
  let C := fun z : ℕ × ℕ => (range z.2).filter fun q =>
    let b := z.1*z.2 / q
    q.Prime ∧ z.1 ≤ b ∧ b < q ∧ b*q < z.1*z.2 ∧ z.1*z.2 < (b+1)*q ∧
    (q : ℤ) ∣ (harmonic b).num
  let G := S.filter fun z => (C z).card = 0
  have sub : G ⊆ S := filter_subset _ _
  refine ⟨G.image F, ?_, ?_⟩
  · intro n hn
    obtain ⟨⟨a,p⟩,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨lo,_,hp,ha,hap,h2,hd,hw⟩ := hs _ (sub hz)
    change X ≤ a*p ∧ a*p ∈ a098464Set ∧ a*p-1 ∉ a098464Set
    refine ⟨lo.trans (Nat.le_mul_of_pos_left p (by have : 2 ≤ a := ha; omega)), ?_, previous_bad hp ha hap hd⟩
    have hbal : p ≤ a^2 := h2.trans (by rw [sq]; exact Nat.mul_le_mul_right a ha)
    apply (endpoint_iff hp ha hap hbal hd hw).mpr
    intro q hq lt sqgt bad
    obtain ⟨l,r,u,v⟩ := strict_crossing hp ha hq lt sqgt
    have hm : q ∈ C (a,p) := mem_filter.mpr ⟨mem_range.mpr lt,hq,l,r,u,v,bad⟩
    exact (card_pos.mpr ⟨q,hm⟩).ne' (mem_filter.mp hz).2
  · have inj : Set.InjOn F G := by
      rintro ⟨a,p⟩ hz ⟨b,q⟩ hw he
      obtain ⟨_,_,hp,ha,hap,_⟩ := hs _ (sub hz)
      obtain ⟨_,_,hq,hb,hbq,_⟩ := hs _ (sub hw)
      exact exit_unique hp hq ha hb hap hbq he
    rw [card_image_iff.mpr inj]
    have hle : (S \ G).card ≤ ∑ z ∈ S, (C z).card := by
      rw [card_eq_sum_ones]
      refine le_trans (b := ∑ z ∈ S \ G, (C z).card) (sum_le_sum ?_)
        (sum_le_sum_of_subset (sdiff_subset))
      intro z hz
      obtain ⟨mem, out⟩ := mem_sdiff.mp hz
      exact Nat.one_le_iff_ne_zero.mpr fun h => out (mem_filter.mpr ⟨mem,h⟩)
    exact (card_sdiff_add_card_eq_card sub).symm.le.trans
      (by rw [Nat.add_comm]; exact Nat.add_le_add_left hle _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a098464.main := by
  intro supply bound
  obtain ⟨M,hM⟩ := bound
  rw [infinite_iff_starts]
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨X,hX,S,hcard,hs⟩ := supply (max M (B+1))
  by_contra noStart
  refine hcard.not_ge (hM X ((le_max_left ..).trans hX) S ?_)
  rintro ⟨a,p⟩ hz
  obtain ⟨l,u,hp,ha,hap,h2,hd,hw⟩ := hs _ hz
  refine ⟨l,u,hp,ha,hap,h2,hd,?_⟩
  have hbal : p ≤ a^2 := h2.trans (by rw [sq]; exact Nat.mul_le_mul_right a ha)
  rcases start_or_chain hp ha hap hbal hd hw with ⟨m,lo,_,good,bad⟩ | chain
  · have hpa : p ≤ a*p := Nat.le_mul_of_pos_left p (by have : 2 ≤ a := ha; omega)
    have bm : B+1 ≤ m := (((le_max_right ..).trans hX).trans l).trans (hpa.trans lo)
    exact False.elim (noStart ⟨m,⟨hp.one_lt.trans_le (hpa.trans lo),good,bad⟩,bm⟩)
  · exact chain

end OMA.R_oeis_a098464_R1
