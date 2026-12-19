import FormalConjectures.ErdosProblems.«700»

/-! A radix-borrow sieve for equality in the prime-power bound. -/

namespace OMA
open Finset

-- A borrow occurs at a boundary precisely when the lower digits of b exceed those of a.
def borrows (p a b : ℕ) : ℕ :=
  ((Ico 1 (Nat.log p a + 1)).filter fun i => a % p^i < b % p^i).card

def large (n d : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ n.factorization p < d

def critical (n d : ℕ) : Prop := large n d ∧ ∀ p ∈ d.primeFactors, ¬ large n (d / p)

lemma rem_lt_iff {a b m : ℕ} (hab : b ≤ a) (hm : 0 < m) :
    a % m < b % m ↔ m ≤ b % m + (a-b) % m := by
  have hr := Nat.mod_lt b hm
  have hs := Nat.mod_lt (a-b) hm
  have he : a % m = (b % m + (a-b) % m) % m := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hab]
  rw [he]
  by_cases h : m ≤ b % m + (a-b) % m
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : b % m + (a-b) % m - m < m)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : b % m + (a-b) % m < m)]
    omega

lemma borrows_eq {p a b : ℕ} (hp : p.Prime) (hb : b ≤ a) :
    borrows p a b = (a.choose b).factorization p := by
  rw [Nat.factorization_choose hp hb (Nat.lt_succ_self (Nat.log p a))]
  unfold borrows
  congr 1
  ext i
  simp only [mem_filter]
  rw [rem_lt_iff hb (pow_pos hp.pos i)]

lemma choose_factor_balance {n k p : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (n.choose k).factorization p + k.factorization p =
      n.factorization p + ((n-1).choose (k-1)).factorization p := by
  have hn : n ≠ 0 := by omega
  have he : k * n.choose k = n * (n-1).choose (k-1) := by
    have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel hk] at h
    rw [mul_comm k, ← h]
  have hc := (Nat.choose_pos hkn).ne'
  have hc' := (Nat.choose_pos (show k-1 ≤ n-1 by omega)).ne'
  have hh := congrArg (fun x : ℕ => x.factorization p) he
  change (k * n.choose k).factorization p = (n * (n-1).choose (k-1)).factorization p at hh
  simp only [Nat.factorization_mul hk.ne' hc, Nat.factorization_mul hn hc', Finsupp.add_apply] at hh
  omega

lemma divisor_pos {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : 0 < d :=
  Nat.pos_of_ne_zero (fun h => hn.ne' (by simpa [h] using hd))

-- A removed divisor must divide the index. Only its own prime bases need testing.
lemma removal {n k d : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hd : d ∣ n) :
    d ∣ n / n.gcd (n.choose k) ↔
      ∃ t, k = d*t ∧ ∀ p ∈ d.primeFactors, borrows p (n-1) (k-1) ≤ t.factorization p := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hd0 := divisor_pos hn hd
  have hc := (Nat.choose_pos hkn).ne'
  have hg : n.gcd (n.choose k) ∣ n := Nat.gcd_dvd_left _ _
  have hg0 := divisor_pos hn hg
  have hD := Nat.div_pos (Nat.le_of_dvd hn hg) hg0
  rw [← Nat.factorization_prime_le_iff_dvd hd0.ne' hD.ne', Nat.factorization_div hg,
    Nat.factorization_gcd hn.ne' hc]
  simp only [Finsupp.tsub_apply, Finsupp.inf_apply]
  have hval (p : ℕ) (hp : p.Prime) (hpd : p ∈ d.primeFactors) :
      d.factorization p ≤ n.factorization p - min (n.factorization p) ((n.choose k).factorization p) ↔
        d.factorization p + borrows p (n-1) (k-1) ≤ k.factorization p := by
    have hh := choose_factor_balance (p := p) hk hkn
    have hdp := (hp.dvd_iff_one_le_factorization hd0.ne').mp (Nat.dvd_of_mem_primeFactors hpd)
    rw [borrows_eq hp (by omega)]
    omega
  have hzero (p : ℕ) (hp : p.Prime) (hpd : p ∉ d.primeFactors) : d.factorization p = 0 := by
    by_contra h
    have hdvd := (hp.dvd_iff_one_le_factorization hd0.ne').mpr (by omega)
    exact hpd (hp.mem_primeFactors hdvd hd0.ne')
  have hmul (t : ℕ) (ht : k = d*t) (p : ℕ) :
      k.factorization p = d.factorization p + t.factorization p := by
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
    rw [ht, Nat.factorization_mul hd0.ne' ht0, Finsupp.add_apply]
  constructor
  · intro H
    have hdk : d ∣ k := (Nat.factorization_prime_le_iff_dvd hd0.ne' hk.ne').mp (by
      intro p hp
      by_cases hpd : p ∈ d.primeFactors
      · have := (hval p hp hpd).mp (H p hp)
        omega
      · simp [hzero p hp hpd])
    obtain ⟨t, ht⟩ := hdk
    refine ⟨t, ht, fun p hpd => ?_⟩
    have hh := (hval p (Nat.prime_of_mem_primeFactors hpd) hpd).mp (H p (Nat.prime_of_mem_primeFactors hpd))
    rw [hmul t ht p] at hh
    omega
  · rintro ⟨t, ht, H⟩ p hp
    by_cases hpd : p ∈ d.primeFactors
    · apply (hval p hp hpd).mpr
      have hh := H p hpd
      rw [hmul t ht p]
      omega
    · simp [hzero p hp hpd]

lemma Q_spec {n : ℕ} (hn : 1 < n) :
    ∃ p ∈ n.primeFactors, Erdos700.Q n = p ^ n.factorization p := by
  unfold Erdos700.Q
  exact Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr hn) _

lemma large_iff {n d : ℕ} (hn : 1 < n) : large n d ↔ Erdos700.Q n < d := by
  obtain ⟨p, hp, he⟩ := Q_spec hn
  exact ⟨fun h => he ▸ h p hp, fun h q hq => lt_of_le_of_lt (Finset.le_sup (f := fun r => r ^ n.factorization r) hq) h⟩

lemma power_dvd {p n : ℕ} (hn : 0 < n) (hp : p.Prime) : p ^ n.factorization p ∣ n :=
  (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl

lemma Q_dvd {n : ℕ} (hn : 1 < n) : Erdos700.Q n ∣ n := by
  obtain ⟨p, hp, he⟩ := Q_spec hn
  rw [he]
  exact power_dvd (by omega) (Nat.prime_of_mem_primeFactors hp)

lemma Q_big {n : ℕ} (hn : 1 < n) : 1 < Erdos700.Q n := by
  obtain ⟨p, hp, he⟩ := Q_spec hn
  have hp' := Nat.prime_of_mem_primeFactors hp
  have ha := (hp'.dvd_iff_one_le_factorization (show n ≠ 0 by omega)).mp (Nat.dvd_of_mem_primeFactors hp)
  rw [he]
  exact hp'.one_lt.trans_le (Nat.le_self_pow (by omega) p)

lemma lucas_power {p : ℕ} (hp : p.Prime) (a m : ℕ) :
    (p ^ a * m).choose (p ^ a) ≡ m [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction a with
  | zero => simpa using (Nat.ModEq.refl (n := p) m)
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    have hh : (p * (p ^ a * m)).choose (p * p ^ a) ≡
        ((p * (p ^ a * m)) % p).choose ((p * p ^ a) % p) *
        ((p * (p ^ a * m)) / p).choose ((p * p ^ a) / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at hh
    exact hh.trans ih

lemma upper {n : ℕ} (hn : 1 < n) (hQ : Erdos700.Q n < n) : Erdos700.f n ≤ n / Erdos700.Q n := by
  obtain ⟨p, hp, he⟩ := Q_spec hn
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hn0 : 0 < n := by omega
  set q := p ^ n.factorization p with hq
  have hq0 : 0 < q := pow_pos hp'.pos _
  have ha := (hp'.dvd_iff_one_le_factorization hn0.ne').mp (Nat.dvd_of_mem_primeFactors hp)
  have hq1 : 1 < q := hp'.one_lt.trans_le (Nat.le_self_pow (by omega) p)
  have hqd : q ∣ n := power_dvd hn0 hp'
  have hm : q * (n/q) = n := Nat.mul_div_cancel' hqd
  have hq2 : q ≤ n/2 := by
    have hm0 := Nat.div_pos (Nat.le_of_dvd hn0 hqd) hq0
    have hm2 : 2 ≤ n/q := by
      by_contra! h
      have hz : n/q = 1 := by omega
      rw [hz, mul_one] at hm
      omega
    have hh := Nat.mul_le_mul_left q hm2
    rw [hm, mul_comm q 2] at hh
    omega
  have hl := lucas_power hp' (n.factorization p) (n/q)
  change (q * (n/q)).choose q ≡ n/q [MOD p] at hl
  rw [hm] at hl
  have hpnot : ¬ p ∣ n.choose q := fun h =>
    Nat.not_dvd_ordCompl hp' hn0.ne' (Nat.modEq_zero_iff_dvd.mp (hl.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have hcop : q.Coprime (n.choose q) :=
    (Nat.coprime_pow_left_iff (by omega) _ _).mpr (hp'.coprime_iff_not_dvd.mpr hpnot)
  have hg := (hcop.of_dvd_right (Nat.gcd_dvd_right n (n.choose q))).symm
  have hgd : n.gcd (n.choose q) ∣ n/q := hg.dvd_mul_left.mp (by rw [hm]; exact Nat.gcd_dvd_left _ _)
  rw [he]
  exact (Erdos700.f_le n q hq1 hq2).trans (Nat.le_of_dvd (Nat.div_pos (by omega) hq0) hgd)

lemma quotient_lt {n g q : ℕ} (hn : 0 < n) (hg : g ∣ n) (hq : q ∣ n) :
    g < n / q ↔ q < n / g := by
  have hg0 := divisor_pos hn hg
  have hq0 := divisor_pos hn hq
  have he := Nat.div_mul_cancel hg
  have hf := Nat.div_mul_cancel hq
  constructor
  · intro h
    have hh := Nat.mul_lt_mul_of_pos_right h hq0
    rw [hf] at hh
    by_contra! hle
    have hh' := Nat.mul_le_mul_right g hle
    rw [he] at hh'
    rw [mul_comm q g] at hh'
    omega
  · intro h
    have hh := Nat.mul_lt_mul_of_pos_right h hg0
    rw [he] at hh
    by_contra! hle
    have hh' := Nat.mul_le_mul_right q hle
    rw [hf] at hh'
    rw [mul_comm q g] at hh
    omega

lemma exists_critical (n : ℕ) (d : ℕ) (hd : large n d) :
    ∃ e, e ∣ d ∧ critical n e := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hc : critical n d
    · exact ⟨d, dvd_refl d, hc⟩
    · have : ∃ p ∈ d.primeFactors, large n (d/p) := by
        by_contra! h
        exact hc ⟨hd, h⟩
      obtain ⟨p, hp, hpd⟩ := this
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
        (Nat.prime_of_mem_primeFactors hp).one_lt
      obtain ⟨e, he, hec⟩ := ih (d/p) hlt hpd
      exact ⟨e, he.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)), hec⟩

lemma composite_ge_four {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) : 4 ≤ n := by
  by_contra! h
  interval_cases n
  · exact hp Nat.prime_two
  · exact hp Nat.prime_three

lemma attained {n : ℕ} (hn : 4 ≤ n) :
    ∃ k, 1 < k ∧ k ≤ n/2 ∧ Erdos700.f n = n.gcd (n.choose k) := by
  obtain ⟨k, hk, hk', he⟩ := Nat.sInf_mem (show (Erdos700.fSet n).Nonempty from
    ⟨_, Erdos700.f_mem n 2 (by omega) (by omega)⟩)
  exact ⟨k, hk, hk', (Erdos700.f_eq n).trans he⟩

lemma f_ne_one {n : ℕ} (hn : 4 ≤ n) : Erdos700.f n ≠ 1 := by
  intro hf
  obtain ⟨k, hk, hk', he⟩ := attained hn
  have hD : n ∣ n / n.gcd (n.choose k) := by rw [← he, hf, Nat.div_one]
  obtain ⟨t, ht, _⟩ := (removal (by omega) (by omega) (dvd_refl n)).mp hD
  have hle := Nat.le_of_dvd (show 0 < k by omega) (show n ∣ k from ⟨t, ht⟩)
  omega

end OMA

-- Check only the divisibility-minimal divisors above the prime-power threshold,
-- and only their positive multiples up to half of n.
def OMA.answer : Set ℕ := {n | 1 < n ∧ OMA.large n n ∧
  ∀ d ∈ n.divisors, OMA.critical n d → ∀ t ∈ Finset.Icc 1 (n / 2 / d),
    ∃ p ∈ d.primeFactors, t.factorization p < OMA.borrows p (n-1) (d*t-1)}

theorem OMA.solution : Erdos700.erdos_700.variants.prime_power_divisor.answer = OMA.answer → type_of% @Erdos700.erdos_700.variants.prime_power_divisor := by
  intro h
  rw [h]
  ext n
  simp only [Set.mem_setOf_eq, OMA.answer]
  constructor
  · rintro ⟨hnp, hn, hf⟩
    have hn0 : 0 < n := by omega
    have hQd := OMA.Q_dvd hn
    have hQ := OMA.Q_big hn
    have hl : Erdos700.Q n < n := lt_of_le_of_ne (Nat.le_of_dvd hn0 hQd) (by
      intro he
      rw [he, Nat.div_self hn0] at hf
      exact OMA.f_ne_one (OMA.composite_ge_four hn hnp) hf)
    refine ⟨hn, (OMA.large_iff hn).mpr hl, ?_⟩
    intro d hd hc t ht
    have hdn := (Nat.mem_divisors.mp hd).1
    have hd0 := OMA.divisor_pos hn0 hdn
    have hdQ := (OMA.large_iff hn).mp hc.1
    have htB := Finset.mem_Icc.mp ht
    have hdt : d*t ≤ n/2 := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd0).mp htB.2
    have hdk := Nat.mul_le_mul_left d htB.1
    rw [mul_one] at hdk
    have hk1 : 1 < d*t := by omega
    by_contra! hbad
    have hdD := (OMA.removal (n := n) (k := d*t) (by omega) (by omega) hdn).mpr ⟨t, rfl, hbad⟩
    have hg := Nat.gcd_dvd_left n (n.choose (d*t))
    have hD0 := Nat.div_pos (Nat.le_of_dvd hn0 hg) (OMA.divisor_pos hn0 hg)
    have hlt := (OMA.quotient_lt hn0 hg hQd).mpr (hdQ.trans_le (Nat.le_of_dvd hD0 hdD))
    have hle := Erdos700.f_le n _ hk1 hdt
    omega
  · rintro ⟨hn, hlarge, hsieve⟩
    have hn0 : 0 < n := by omega
    have hnp : ¬ n.Prime := by
      intro hp
      have hx := hlarge n hp.mem_primeFactors_self
      rw [hp.factorization] at hx
      simpa using hx
    have hQd := OMA.Q_dvd hn
    refine ⟨hnp, hn, le_antisymm (OMA.upper hn ((OMA.large_iff hn).mp hlarge)) ?_⟩
    obtain ⟨k, hk, hk', he⟩ := OMA.attained (OMA.composite_ge_four hn hnp)
    rw [he]
    by_contra! hbad
    have hg := Nat.gcd_dvd_left n (n.choose k)
    have hDb := (OMA.quotient_lt hn0 hg hQd).mp hbad
    obtain ⟨d, hd, hc⟩ := OMA.exists_critical n _ ((OMA.large_iff hn).mpr hDb)
    have hdn := hd.trans (Nat.div_dvd_of_dvd hg)
    have hd0 := OMA.divisor_pos hn0 hdn
    obtain ⟨t, ht, hpass⟩ := (OMA.removal (by omega) (by omega) hdn).mp hd
    have ht1 : 1 ≤ t := by
      by_contra! h
      have hz : t = 0 := by omega
      rw [hz, mul_zero] at ht
      omega
    have ht2 : t ≤ n/2/d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm, ← ht] using hk')
    obtain ⟨p, hp, hlt⟩ := hsieve d (Nat.mem_divisors.mpr ⟨hdn, hn0.ne'⟩) hc t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)
    have hle := hpass p hp
    rw [← ht] at hlt
    omega
