import OMAReductions.R_mo_44865_R1_H2_R1
import Mathlib

/-!
# mo-44865.R1.H2.R1.H1: the deficit-one case

If `a` is the last maximiser of `d` below `n` and `d n + 1 = d a`, then `n ^ d n < a ^ d a`.

* `n ≤ 48`: a kernel-checked finite table.
* `n > 48`: the case is vacuous. Then `d a ≥ d 48 = 10`. If `d a` is even, `d n` is odd, so every exponent
  of `n` is even. If `d a` is odd, the same holds for `a`. A number with all exponents even and at least
  six divisors, other than 16, 36 and 144, has a smaller number with at least two more divisors
  (`sqWitness`), which contradicts the maximality of `d a`. The witness swaps a prime square for a missing
  prime: below a prime factor (case A), or Bertrand's prime above the largest prime (cases B1, B1'), or
  `4n/P` when all exponents are two (case B2). `n = 144` is handled directly with `a ≥ 120`.
-/

namespace OMA.S_mo_44865_R1_H2_R1_H1_proof

open OMA.S_mo_44865

theorem d_pp {p : ℕ} (hp : p.Prime) (e : ℕ) : d (p ^ e) = e + 1 := by
  unfold d; rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem d_mul {p e u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) : d (p ^ e * u) = (e + 1) * d u := by
  have hc : (p ^ e).Coprime u := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu)
  unfold d; rw [hc.card_divisors_mul]
  have := d_pp hp e; unfold d at this; rw [this]

theorem d_mul1 {q u : ℕ} (hq : q.Prime) (hu : ¬ q ∣ u) : d (q * u) = 2 * d u := by
  simpa using d_mul (e := 1) hq hu

theorem d_pos {u : ℕ} (hu : u ≠ 0) : 0 < d u :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu⟩

theorem d_eq_one {u : ℕ} (hu : u ≠ 0) (h : d u = 1) : u = 1 := by
  by_contra hne
  have h2 : ({1, u} : Finset ℕ) ⊆ u.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr hu
    · exact Nat.mem_divisors_self _ hu
  have := Finset.card_le_card h2
  rw [Finset.card_pair (Ne.symm hne)] at this
  unfold d at h; omega

theorem decomp {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ u, ¬ p ∣ u ∧ n = p ^ n.factorization p * u :=
  ⟨n / p ^ n.factorization p, Nat.not_dvd_ordCompl hp hn, (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩

/-- Exponent facts for a prime factor of a number with all exponents even. -/
theorem exp_facts {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hpn : p ∣ n)
    (hev : ∀ p, Even (n.factorization p)) :
    2 ≤ n.factorization p ∧ n.factorization p ≠ 3 := by
  have hpos := hp.factorization_pos_of_dvd hn hpn
  obtain ⟨k, hk⟩ := hev p
  omega

/-- Case A: a missing prime below a prime factor. -/
theorem caseA {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hqp : q < p) (hev : ∀ p, Even (n.factorization p)) (hd : 6 ≤ d n) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 2 ≤ d j := by
  obtain ⟨he2, -⟩ := exp_facts hp hn hpn hev
  obtain ⟨u, hpu, hnu⟩ := decomp hp hn
  set e := n.factorization p with he
  have hu0 : u ≠ 0 := by rintro rfl; simp at hnu; exact hn hnu
  have hqu : ¬ q ∣ u := fun h => hqn (hnu ▸ Dvd.dvd.mul_left h _)
  have hpqu : ¬ p ∣ q * u := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h; omega
    · exact hpu h
  refine ⟨p ^ (e - 1) * (q * u), ?_, ?_, ?_⟩
  · exact Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hu0))
  · have hsplit : n = p ^ (e - 1) * (p * u) := by
      rw [hnu, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hqp (Nat.pos_of_ne_zero hu0))
      (pow_pos hp.pos _)
  · have hdn : d n = (e + 1) * d u := by rw [hnu]; exact d_mul hp hpu
    have hdj : d (p ^ (e - 1) * (q * u)) = e * (2 * d u) := by
      rw [d_mul hp hpqu, d_mul1 hq hqu, Nat.sub_add_cancel (by omega)]
    rw [hdn, hdj]; rw [hdn] at hd
    have hdu := d_pos hu0
    rcases Nat.lt_or_ge (d u) 2 with h1 | h1
    · have : d u = 1 := by omega
      rw [this] at hd ⊢; omega
    · nlinarith


theorem fac_pow_mul {p e u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) (hu0 : u ≠ 0) :
    (p ^ e * u).factorization p = e := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hu]
  simp

theorem fac_other {p r f w : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hw0 : w ≠ 0) :
    (r ^ f * w).factorization p = w.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hw0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hr.factorization]
  simp [Finsupp.single_apply, Ne.symm hpr]

/-- Case B1': the largest prime has exponent at least four. -/
theorem caseB1' {n P q : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hPn : P ∣ n) (he : 4 ≤ n.factorization P)
    (hq : q.Prime) (hqn : ¬ q ∣ n) (hqP : q < P * P) (hPq : P < q) :
    (∃ j, 0 < j ∧ j < n ∧ d n + 2 ≤ d j) ∨ n = P ^ 4 := by
  obtain ⟨u, hPu, hnu⟩ := decomp hP hn
  set e := n.factorization P with he'
  have hu0 : u ≠ 0 := by rintro rfl; simp at hnu; exact hn hnu
  have hqu : ¬ q ∣ u := fun h => hqn (hnu ▸ Dvd.dvd.mul_left h _)
  have hPqu : ¬ P ∣ q * u := by
    intro h
    rcases (Nat.Prime.dvd_mul hP).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hP hq).mp h; omega
    · exact hPu h
  have hdn : d n = (e + 1) * d u := by rw [hnu]; exact d_mul hP hPu
  have hdu := d_pos hu0
  rcases Nat.lt_or_ge (d u) 2 with h1 | h1
  · rcases Nat.lt_or_ge e 5 with h5 | h5
    · right
      have : u = 1 := d_eq_one hu0 (by omega)
      rw [hnu, this, show e = 4 by omega]; simp
    · left
      refine ⟨P ^ (e - 2) * (q * u), ?_, ?_, ?_⟩
      · exact Nat.mul_pos (pow_pos hP.pos _) (Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hu0))
      · have hsplit : n = P ^ (e - 2) * (P * P * u) := by
          rw [hnu, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ, show e - 2 + 1 + 1 = e by omega]
        rw [hsplit]
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hqP (Nat.pos_of_ne_zero hu0))
          (pow_pos hP.pos _)
      · have hdj : d (P ^ (e - 2) * (q * u)) = (e - 1) * (2 * d u) := by
          rw [d_mul hP hPqu, d_mul1 hq hqu, show e - 2 + 1 = e - 1 by omega]
        rw [hdn, hdj, show d u = 1 by omega]; omega
  · left
    refine ⟨P ^ (e - 2) * (q * u), ?_, ?_, ?_⟩
    · exact Nat.mul_pos (pow_pos hP.pos _) (Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hu0))
    · have hsplit : n = P ^ (e - 2) * (P * P * u) := by
        rw [hnu, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ, show e - 2 + 1 + 1 = e by omega]
      rw [hsplit]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hqP (Nat.pos_of_ne_zero hu0))
        (pow_pos hP.pos _)
    · have hdj : d (P ^ (e - 2) * (q * u)) = (e - 1) * (2 * d u) := by
        rw [d_mul hP hPqu, d_mul1 hq hqu, show e - 2 + 1 = e - 1 by omega]
      rw [hdn, hdj]
      obtain ⟨k, hk⟩ : ∃ k, e = k + 4 := ⟨e - 4, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, d u = t + 2 := ⟨d u - 2, by omega⟩
      rw [hk, ht, show k + 4 - 1 = k + 3 by omega]; nlinarith

/-- Case B1: the largest prime has exponent two and another prime has exponent at least four. -/
theorem caseB1 {n P r q : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hPn : P ∣ n) (heP : n.factorization P = 2)
    (hr : r.Prime) (hrP : r ≠ P) (hf : 4 ≤ n.factorization r)
    (hq : q.Prime) (hqn : ¬ q ∣ n) (hqPr : q < P * r) (hPq : P < q) (hrq : r < q) :
    (∃ j, 0 < j ∧ j < n ∧ d n + 2 ≤ d j) ∨ n = r ^ 4 * P ^ 2 := by
  obtain ⟨w, hrw, hnw⟩ := decomp hr hn
  set f := n.factorization r with hf'
  have hw0 : w ≠ 0 := by rintro rfl; simp at hnw; exact hn hnw
  have hPw : P ∣ w := by
    have : P ∣ r ^ f * w := hnw ▸ hPn
    rcases (Nat.Prime.dvd_mul hP).mp this with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hP hr).mp (hP.dvd_of_dvd_pow h)) (Ne.symm hrP)
    · exact h
  obtain ⟨u, hPu, hwu⟩ := decomp hP hw0
  have hg : w.factorization P = 2 := by
    rw [← heP, hnw, fac_other hP hr (Ne.symm hrP) hw0]
  rw [hg] at hwu
  have hu0 : u ≠ 0 := by rintro rfl; simp at hwu; exact hw0 hwu
  have hnu : n = r ^ f * (P ^ 2 * u) := by rw [hnw, hwu]
  have hru : ¬ r ∣ u := fun h => hrw (hwu ▸ Dvd.dvd.mul_left h _)
  have hqu : ¬ q ∣ u := fun h => hqn (hnu ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
  have hPqu : ¬ P ∣ q * u := by
    intro h
    rcases (Nat.Prime.dvd_mul hP).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hP hq).mp h; omega
    · exact hPu h
  have hrPqu : ¬ r ∣ P * (q * u) := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact hrP ((Nat.prime_dvd_prime_iff_eq hr hP).mp h)
    · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h; omega
      · exact hru h
  have hrPu : ¬ r ∣ P ^ 2 * u := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact hrP ((Nat.prime_dvd_prime_iff_eq hr hP).mp (hr.dvd_of_dvd_pow h))
    · exact hru h
  have hdn : d n = (f + 1) * (3 * d u) := by
    rw [hnu, d_mul hr hrPu, d_mul hP hPu]
  have hdj : d (r ^ (f - 1) * (P * (q * u))) = f * (2 * (2 * d u)) := by
    rw [d_mul hr hrPqu, d_mul1 hP hPqu, d_mul1 hq hqu, Nat.sub_add_cancel (by omega)]
  have hlt : r ^ (f - 1) * (P * (q * u)) < n := by
    have hsplit : n = r ^ (f - 1) * (P * (r * P) * u) := by
      have hrf : r ^ f = r ^ (f - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hnu, hrf]; ring
    rw [hsplit]
    apply Nat.mul_lt_mul_of_pos_left _ (pow_pos hr.pos _)
    rw [mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ hP.pos
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pos_of_ne_zero hu0)
  have hpos : 0 < r ^ (f - 1) * (P * (q * u)) :=
    Nat.mul_pos (pow_pos hr.pos _) (Nat.mul_pos hP.pos (Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hu0)))
  have hdu := d_pos hu0
  rcases Nat.lt_or_ge (d u) 2 with h1 | h1
  · rcases Nat.lt_or_ge f 5 with h5 | h5
    · right
      have : u = 1 := d_eq_one hu0 (by omega)
      rw [hnu, this, show f = 4 by omega]; ring
    · left
      refine ⟨_, hpos, hlt, ?_⟩
      rw [hdn, hdj, show d u = 1 by omega]; omega
  · left
    refine ⟨_, hpos, hlt, ?_⟩
    rw [hdn, hdj]
    obtain ⟨k, hk⟩ : ∃ k, f = k + 4 := ⟨f - 4, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, d u = t + 2 := ⟨d u - 2, by omega⟩
    rw [hk, ht]; nlinarith

/-- Case B2: every exponent is two and the largest prime is at least five. -/
theorem caseB2 {n P : ℕ} (hn : n ≠ 0) (hP : P.Prime) (hPn : P ∣ n) (heP : n.factorization P = 2)
    (h2 : n.factorization 2 = 2) (h3 : 3 ∣ n) (hP5 : 5 ≤ P) :
    ∃ j, 0 < j ∧ j < n ∧ d n + 2 ≤ d j := by
  obtain ⟨w, h2w, hnw⟩ := decomp Nat.prime_two hn
  rw [h2] at hnw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hnw; exact hn hnw
  have hPw : P ∣ w := by
    have : P ∣ 2 ^ 2 * w := hnw ▸ hPn
    rcases (Nat.Prime.dvd_mul hP).mp this with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp (hP.dvd_of_dvd_pow h); omega
    · exact h
  obtain ⟨u, hPu, hwu⟩ := decomp hP hw0
  have hg : w.factorization P = 2 := by
    rw [← heP, hnw, fac_other hP Nat.prime_two (by omega) hw0]
  rw [hg] at hwu
  have hu0 : u ≠ 0 := by rintro rfl; simp at hwu; exact hw0 hwu
  have h2u : ¬ 2 ∣ u := fun h => h2w (hwu ▸ Dvd.dvd.mul_left h _)
  have h3u : 3 ∣ u := by
    have : 3 ∣ 2 ^ 2 * (P ^ 2 * u) := hwu ▸ hnw ▸ h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h); omega
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hP).mp
          (Nat.prime_three.dvd_of_dvd_pow h); omega
      · exact h
  have hdu : 2 ≤ d u := by
    have := d_pos hu0
    by_contra hlt
    have := d_eq_one hu0 (by omega)
    rw [this] at h3u; omega
  have h2Pu : ¬ 2 ∣ P ^ 2 * u := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hP).mp (Nat.prime_two.dvd_of_dvd_pow h); omega
    · exact h2u h
  have h2Pu1 : ¬ 2 ∣ P * u := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hP).mp h; omega
    · exact h2u h
  refine ⟨2 ^ 4 * (P * u), ?_, ?_, ?_⟩
  · exact Nat.mul_pos (by norm_num) (Nat.mul_pos hP.pos (Nat.pos_of_ne_zero hu0))
  · rw [hnw, hwu]
    have : 0 < u := Nat.pos_of_ne_zero hu0
    have : 16 * (P * u) < 4 * (P ^ 2 * u) := by
      have : 4 * (P ^ 2 * u) = 4 * P * (P * u) := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    simpa using this
  · rw [hnw, hwu, d_mul Nat.prime_two h2Pu, d_mul hP hPu, d_mul Nat.prime_two h2Pu1, d_mul1 hP hPu]
    omega

theorem odd_d_even_exp {n : ℕ} (hn : n ≠ 0) (h : Odd (d n)) : ∀ p, Even (n.factorization p) := by
  intro p
  by_cases hp : p ∈ n.primeFactors
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h2 : 2 ∣ ∏ x ∈ n.primeFactors, (n.factorization x + 1) :=
      (even_iff_two_dvd.mp hodd.add_one).trans (Finset.dvd_prod_of_mem _ hp)
    unfold d at h; rw [Nat.card_divisors hn] at h
    exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h2)
  · have : n.factorization p = 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.notMem_support_iff.mp hp
    rw [this]; exact ⟨0, rfl⟩

theorem d4 : d 4 = 3 := by unfold d; decide
theorem d16 : d 16 = 5 := by unfold d; decide
theorem d36 : d 36 = 9 := by unfold d; decide
theorem d48 : d 48 = 10 := by unfold d; decide
theorem d120 : d 120 = 16 := by unfold d; decide
theorem d144 : d 144 = 15 := by unfold d; decide
theorem d1 : d 1 = 1 := by unfold d; decide

theorem small_case_list : ∀ n ∈ List.range 49, ∀ a ∈ List.range n,
    (n.divisors.card + 1 = a.divisors.card) → 0 < a →
    (∀ j ∈ List.range n, 0 < j → j.divisors.card ≤ a.divisors.card) →
    n ^ n.divisors.card < a ^ a.divisors.card := by
  decide +kernel

theorem small_case : ∀ n < 49, ∀ a < n, (d n + 1 = d a) → 0 < a →
    (∀ j < n, 0 < j → d j ≤ d a) → n ^ d n < a ^ d a := by
  intro n hn a ha h1 h2 h3
  exact small_case_list n (List.mem_range.mpr hn) a (List.mem_range.mpr ha) h1 h2
    (fun j hj hj0 => h3 j (List.mem_range.mp hj) hj0)

/-- Square witness: a number > 1 with all exponents even, at least six divisors, and not 16, 36, 144,
has a smaller number with at least two more divisors. -/
theorem sqWitness {n : ℕ} (hn : 1 < n) (hev : ∀ p, Even (n.factorization p)) (hd : 6 ≤ d n)
    (h16 : n ≠ 16) (h36 : n ≠ 36) (h144 : n ≠ 144) : ∃ j, 0 < j ∧ j < n ∧ d n + 2 ≤ d j := by
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  set P := n.primeFactors.max' hne with hPdef
  have hPmem : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hP : P.Prime := Nat.prime_of_mem_primeFactors hPmem
  have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hPmem
  have hmax : ∀ s, s.Prime → s ∣ n → s ≤ P := fun s hs hsn =>
    Finset.le_max' _ s (Nat.mem_primeFactors.mpr ⟨hs, hsn, hn0⟩)
  by_cases hA : ∃ q p, q.Prime ∧ ¬ q ∣ n ∧ p.Prime ∧ p ∣ n ∧ q < p
  · obtain ⟨q, p, hq, hqn, hp, hpn, hqp⟩ := hA
    exact caseA hn0 hp hpn hq hqn hqp hev hd
  push Not at hA
  have hbelow : ∀ s, s.Prime → s < P → s ∣ n := by
    intro s hs hsP; by_contra h; have := hA s P hs h hP hPn; omega
  obtain ⟨q, hq, hPq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
  have hqn : ¬ q ∣ n := fun h => by have := hmax q hq h; omega
  have hq2' : q < 2 * P := by
    rcases Nat.lt_or_ge q (2 * P) with h | h
    · exact h
    · exfalso
      have hq2P : q = 2 * P := by omega
      have := hq.eq_one_or_self_of_dvd 2 ⟨P, hq2P⟩
      have := hP.two_le; omega
  have hP2 := hP.two_le
  obtain ⟨he2, he3⟩ := exp_facts hP hn0 hPn hev
  rcases Nat.lt_or_ge (n.factorization P) 4 with he4 | he4
  · have heP : n.factorization P = 2 := by omega
    by_cases hr : ∃ r, r.Prime ∧ r ∣ n ∧ r ≠ P ∧ 4 ≤ n.factorization r
    · obtain ⟨r, hr, hrn, hrP, hrf⟩ := hr
      have hrP' : r < P := lt_of_le_of_ne (hmax r hr hrn) hrP
      have hr2 := hr.two_le
      rcases caseB1 hn0 hP hPn heP hr hrP hrf hq hqn (by nlinarith) hPq (by omega) with h | h
      · exact h
      · exfalso
        rcases Nat.lt_or_ge P 5 with hP5 | hP5
        · interval_cases P
          · omega
          · interval_cases r
            · exact h144 (by rw [h]; norm_num)
          · exact absurd hP (by norm_num)
        · have h2n := hbelow 2 Nat.prime_two (by omega)
          have h3n := hbelow 3 Nat.prime_three (by omega)
          rw [h] at h2n h3n
          have k2 : 2 = r ∨ 2 = P := by
            rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2n with h | h
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.prime_two.dvd_of_dvd_pow h))
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hP).mp (Nat.prime_two.dvd_of_dvd_pow h))
          have k3 : 3 = r ∨ 3 = P := by
            rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3n with h | h
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.prime_three.dvd_of_dvd_pow h))
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hP).mp (Nat.prime_three.dvd_of_dvd_pow h))
          omega
    · push Not at hr
      have hall : ∀ r, r.Prime → r ∣ n → n.factorization r = 2 := by
        intro r hr' hrn
        by_cases hrP : r = P
        · rw [hrP]; exact heP
        · have := hr r hr' hrn hrP
          obtain ⟨a2, a3⟩ := exp_facts hr' hn0 hrn hev
          omega
      rcases Nat.lt_or_ge P 5 with hP5 | hP5
      · exfalso
        -- n = 4 or n = 36
        obtain ⟨w, h2w, hnw⟩ := decomp Nat.prime_two hn0
        have h2n : 2 ∣ n := by
          rcases Nat.lt_or_ge 2 P with h | h
          · exact hbelow 2 Nat.prime_two h
          · have : P = 2 := by omega
            rw [← this]; exact hPn
        rw [hall 2 Nat.prime_two h2n] at hnw
        have hw0 : w ≠ 0 := by rintro rfl; simp at hnw; exact hn0 hnw
        interval_cases P
        · -- P = 2: w = 1
          have hw1 : w = 1 := by
            by_contra hw1
            obtain ⟨s, hs, hsw⟩ := Nat.exists_prime_and_dvd hw1
            have hsn : s ∣ n := hnw ▸ Dvd.dvd.mul_left hsw _
            have := hmax s hs hsn
            have := hs.two_le
            have : s = 2 := by omega
            exact h2w (this ▸ hsw)
          rw [hnw, hw1] at hd; norm_num [d4] at hd
        · -- P = 3
          have h3w : 3 ∣ w := by
            have : 3 ∣ 2 ^ 2 * w := hnw ▸ hPn
            rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h | h
            · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
                (Nat.prime_three.dvd_of_dvd_pow h); omega
            · exact h
          obtain ⟨u, h3u, hwu⟩ := decomp Nat.prime_three hw0
          have hg : w.factorization 3 = 2 := by
            rw [← hall 3 Nat.prime_three hPn, hnw, fac_other Nat.prime_three Nat.prime_two (by omega) hw0]
          rw [hg] at hwu
          have hu1 : u = 1 := by
            by_contra hu1
            obtain ⟨s, hs, hsu⟩ := Nat.exists_prime_and_dvd hu1
            have hsn : s ∣ n := hnw ▸ hwu ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_left hsu _) _
            have := hmax s hs hsn
            have := hs.two_le
            have h2u : ¬ 2 ∣ u := fun h => h2w (hwu ▸ Dvd.dvd.mul_left h _)
            interval_cases s
            · exact h2u hsu
            · exact h3u hsu
          exact h36 (by rw [hnw, hwu, hu1]; norm_num)
        · exact absurd hP (by norm_num)
      · exact caseB2 hn0 hP hPn heP (hall 2 Nat.prime_two (hbelow 2 Nat.prime_two (by omega)))
          (hbelow 3 Nat.prime_three (by omega)) hP5
  · rcases caseB1' hn0 hP hPn he4 hq hqn (by nlinarith) hPq with h | h
    · exact h
    · exfalso
      rcases Nat.lt_or_ge 2 P with h2P | h2P
      · have h2n := hbelow 2 Nat.prime_two h2P
        rw [h] at h2n
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hP).mp (Nat.prime_two.dvd_of_dvd_pow h2n)
        omega
      · have : P = 2 := by omega
        exact h16 (by rw [h, this]; norm_num)

/-- The deficit-one step. -/
theorem H1proof : ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 1 = d a → n ^ d n < a ^ d a := by
  intro a n ha han hcount hlast hdef
  by_cases hsmall : n ≤ 48
  · exact small_case n (by omega) a han hdef ha (fun j hj hj0 => hcount j hj0 hj)
  · push Not at hsmall
    have hd48 : 10 ≤ d a := d48 ▸ hcount 48 (by norm_num) hsmall
    rcases Nat.even_or_odd (d a) with hev | hodd
    · have hnodd : Odd (d n) := by
        obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
      have hexp := odd_d_even_exp (by omega) hnodd
      by_cases h144 : n = 144
      · subst h144
        rw [d144] at hdef ⊢
        have h120 : 120 ≤ a := hlast 120 (by norm_num) (by norm_num) (by rw [d120]; omega)
        rw [← hdef]
        calc (144 : ℕ) ^ 15 < 120 ^ 16 := by norm_num
          _ ≤ a ^ 16 := Nat.pow_le_pow_left h120 16
      · obtain ⟨j, hj0, hjn, hj⟩ := sqWitness (by omega) hexp (by omega) (by omega) (by omega) h144
        have := hcount j hj0 hjn
        omega
    · exfalso
      have hexp := odd_d_even_exp (by omega) hodd
      have ha16 : a ≠ 16 := by rintro rfl; rw [d16] at hd48; omega
      have ha36 : a ≠ 36 := by rintro rfl; rw [d36] at hd48; omega
      have ha1 : 1 < a := by
        rcases Nat.lt_or_ge 1 a with h | h
        · exact h
        · have : a = 1 := by omega
          subst this; rw [d1] at hd48; omega
      by_cases h144 : a = 144
      · subst h144
        have := hcount 120 (by norm_num) (by omega)
        rw [d120, d144] at this; omega
      · obtain ⟨j, hj0, hja, hj⟩ := sqWitness ha1 hexp (by omega) ha16 ha36 h144
        have := hcount j hj0 (hja.trans han)
        omega

end OMA.S_mo_44865_R1_H2_R1_H1_proof

theorem OMA.solution : OMA.R_mo_44865_R1_H2_R1.H1 :=
  OMA.S_mo_44865_R1_H2_R1_H1_proof.H1proof

