import OMAReductions.R_oeis_a364297_R1

-- Step oeis-a364297.R1.H2: hypothesis H2 of reduction oeis-a364297.R1
-- Credit: @go6602
-- H2 := (∀ p : ℕ, p.Prime → (a p = b p ↔ ∃ m : ℕ, p = 2^m-1)) ∧ (∀ p e : ℕ, p.Prime → Odd p → 2 ≤ e → a (p^e) ≠ b (p^e))

namespace OeisA364297H2

open OMA.S_oeis_a364297

private lemma nth_prime (j : ℕ) : (Nat.nth Nat.Prime j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma count_nth_prime (j : ℕ) : Nat.count Nat.Prime (Nat.nth Nat.Prime j) = j :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_zero]
    · exact (nth_prime 0).two_le
    · exact ⟨2, Nat.prime_two⟩
  rw [← hc]
  exact Nat.nth_count Nat.prime_two

private lemma shift_zero : shift 0 = 1 := by
  simp [shift]

private lemma shift_one : shift 1 = 1 := by
  simp [shift]

private lemma shift_pos (n : ℕ) : 0 < shift n := by
  unfold shift
  rw [Finsupp.prod]
  exact Finset.prod_pos fun p _ => pow_pos (nth_prime _).pos _

private lemma shift_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    shift (p ^ e) = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ e := by
  unfold shift
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (by simp)

private lemma shift_iter_nth_pow (j e i : ℕ) :
    shift^[i] ((Nat.nth Nat.Prime j) ^ e) = (Nat.nth Nat.Prime (j + i)) ^ e := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift_prime_pow (nth_prime (j + i)) e, count_nth_prime]
    ring_nf

private lemma odd_shift (n : ℕ) : Odd (shift n) := by
  unfold shift
  rw [Finsupp.prod]
  have hfac : ∀ p : ℕ, Odd ((Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ (n.factorization p)) := by
    intro p
    have hgt : 2 < Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
      rw [← nth_prime_zero]
      exact nth_prime_strictMono (Nat.succ_pos _)
    exact ((nth_prime _).odd_of_ne_two (by omega)).pow
  induction n.factorization.support using Finset.induction_on with
  | empty => exact odd_one
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (hfac p).mul ih

private lemma two_le_shift {n : ℕ} (hn : 2 ≤ n) : 2 ≤ shift n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  obtain ⟨p, hp, hpn⟩ : ∃ p, p.Prime ∧ p ∣ n :=
    ⟨n.minFac, Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
  have hmem : p ∈ n.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hp, hpn, hn0⟩
  have hpow_ge : 2 ≤ (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ (n.factorization p) := by
    have he1 : 1 ≤ n.factorization p := by
      have := Finsupp.mem_support_iff.mp hmem
      omega
    have hp2 : 2 ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := (nth_prime _).two_le
    calc
      2 ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := hp2
      _ = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ (n.factorization p) :=
        Nat.pow_le_pow_right (by omega) he1
  have hdvd : (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ (n.factorization p) ∣ shift n := by
    unfold shift
    rw [Finsupp.prod]
    exact Finset.dvd_prod_of_mem _ hmem
  exact hpow_ge.trans (Nat.le_of_dvd (shift_pos n) hdvd)

/-- `shift k = q ^ e` (with `q` prime, `e ≥ 1`) forces `k = p ^ e` for a prime `p`. -/
private lemma shift_eq_prime_pow {k q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    (hk : shift k = q ^ e) :
    ∃ p : ℕ, p.Prime ∧ k = p ^ e ∧ q = Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
  have hqe : 2 ≤ q ^ e := by
    calc
      2 ≤ q := hq.two_le
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; rw [shift_zero] at hk; omega
  have hk1 : k ≠ 1 := by
    intro h1; subst h1; rw [shift_one] at hk; omega
  obtain ⟨p0, hp0, hp0k⟩ : ∃ p, p.Prime ∧ p ∣ k :=
    ⟨k.minFac, Nat.minFac_prime hk1, Nat.minFac_dvd k⟩
  have hmem0 : p0 ∈ k.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hp0, hp0k, hk0⟩
  have hall_eq : ∀ p ∈ k.factorization.support,
      Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
    intro p hp_mem
    have hpos : 1 ≤ k.factorization p := by
      have := Finsupp.mem_support_iff.mp hp_mem
      omega
    have hdvd_pow : (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ (k.factorization p) ∣ q ^ e := by
      rw [← hk]
      unfold shift
      rw [Finsupp.prod]
      exact Finset.dvd_prod_of_mem _ hp_mem
    have hdvd_one : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ∣ q ^ e :=
      dvd_trans (dvd_pow_self _ (by omega)) hdvd_pow
    exact (Nat.prime_dvd_prime_iff_eq (nth_prime _) hq).mp
      ((nth_prime _).dvd_of_dvd_pow hdvd_one)
  have hsupp : k.factorization.support = {p0} := by
    ext p
    simp only [Finset.mem_singleton]
    constructor
    · intro hp_mem
      have h1 := hall_eq p hp_mem
      have h2 := hall_eq p0 hmem0
      have hinj : Nat.count Nat.Prime p + 1 = Nat.count Nat.Prime p0 + 1 :=
        nth_prime_strictMono.injective (h1.trans h2.symm)
      have hceq : Nat.count Nat.Prime p = Nat.count Nat.Prime p0 := by omega
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Nat.support_factorization k ▸ hp_mem)).1
      rw [← Nat.nth_count hp_prime, ← Nat.nth_count hp0, hceq]
    · rintro rfl
      exact hmem0
  have hk_pow : k = p0 ^ (k.factorization p0) := by
    have hprod := Nat.prod_factorization_pow_eq_self hk0
    rw [Finsupp.prod, hsupp, Finset.prod_singleton] at hprod
    exact hprod.symm
  have hq_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime p0 + 1) = q := hall_eq p0 hmem0
  have he_eq : k.factorization p0 = e := by
    have hsh : shift k = q ^ (k.factorization p0) := by
      conv_lhs => rw [hk_pow]
      rw [shift_prime_pow hp0, hq_eq]
    rw [hk] at hsh
    exact Nat.pow_right_injective hq.two_le hsh.symm
  refine ⟨p0, hp0, ?_, hq_eq.symm⟩
  rw [hk_pow, he_eq]

private lemma shift_iter_eq_prime_pow :
    ∀ i k q e : ℕ, q.Prime → 1 ≤ e → shift^[i] k = q ^ e →
      ∃ p : ℕ, p.Prime ∧ k = p ^ e := by
  intro i
  induction i with
  | zero =>
    intro k q e hq _ hk
    simp only [Function.iterate_zero, id_eq] at hk
    exact ⟨q, hq, hk⟩
  | succ i ih =>
    intro k q e hq he hk
    rw [Function.iterate_succ_apply'] at hk
    obtain ⟨r, hr, hiter, _⟩ := shift_eq_prime_pow hq he hk
    exact ih k r e hr he hiter

private lemma b_prime_pow {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    b (q ^ e) = 2 ^ e := by
  unfold b
  have hmem : 2 ^ e ∈ {k : ℕ | ∃ i : ℕ, shift^[i] k = q ^ e} := by
    refine ⟨Nat.count Nat.Prime q, ?_⟩
    have h2 : (2 : ℕ) = Nat.nth Nat.Prime 0 := nth_prime_zero.symm
    rw [h2, shift_iter_nth_pow, zero_add, Nat.nth_count hq]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨2 ^ e, hmem⟩ ?_
    rintro k ⟨i, hi⟩
    obtain ⟨p, hp, rfl⟩ := shift_iter_eq_prime_pow i k q e hq he hi
    exact Nat.pow_le_pow_left hp.two_le e

private lemma b_eq_two_pow_iff {n e : ℕ} (he : 1 ≤ e) :
    b n = 2 ^ e ↔ ∃ q : ℕ, q.Prime ∧ n = q ^ e := by
  constructor
  · intro hbn
    have hne : {k : ℕ | ∃ i : ℕ, shift^[i] k = n}.Nonempty :=
      ⟨n, 0, by simp⟩
    have hmem : b n ∈ {k : ℕ | ∃ i : ℕ, shift^[i] k = n} := Nat.sInf_mem hne
    rw [hbn] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine ⟨Nat.nth Nat.Prime i, nth_prime i, ?_⟩
    rw [← hi]
    have h2 : (2 : ℕ) = Nat.nth Nat.Prime 0 := nth_prime_zero.symm
    rw [h2, shift_iter_nth_pow, zero_add]
  · rintro ⟨q, hq, rfl⟩
    exact b_prime_pow hq he

private lemma g_even {k : ℕ} (hk : 1 ≤ k) : g (2 * k) = 2 * g k := by
  have hge2 : 2 ≤ 2 * k := by omega
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 2 := ⟨2 * k - 2, by omega⟩
  rw [hm, g]
  have hev : (m + 2) % 2 = 0 := by omega
  rw [if_pos hev, ← hm, show (2 * k) / 2 = k by omega]

private lemma g_odd {k : ℕ} (hk : 1 ≤ k) : g (2 * k + 1) = shift (g k) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * k + 1 = m + 2 := ⟨2 * k - 1, by omega⟩
  rw [hm, g]
  have hodd : (m + 2) % 2 ≠ 0 := by omega
  rw [if_neg hodd, ← hm, show (2 * k + 1) / 2 = k by omega]

private lemma two_le_g : ∀ n : ℕ, 1 ≤ n → 2 ≤ g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; simp [g]
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk1 : 1 ≤ k := by omega
        rw [show k + k = 2 * k by omega, g_even hk1]
        have := ih k (by omega) hk1
        omega
      · have hk1 : 1 ≤ k := by omega
        rw [g_odd hk1]
        exact two_le_shift (ih k (by omega) hk1)

/-- `g n = 2 ^ e` (with `n ≥ 1, e ≥ 1`) holds iff `n = 2 ^ (e - 1)`. -/
private lemma g_eq_two_pow_iff :
    ∀ n : ℕ, 1 ≤ n → ∀ e : ℕ, 1 ≤ e → (g n = 2 ^ e ↔ n = 2 ^ (e - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn e he
    by_cases h1 : n = 1
    · subst h1
      simp only [g]
      constructor
      · intro h2e
        have he1 : e = 1 := by
          have : 2 ^ 1 = 2 ^ e := by simpa using h2e
          exact (Nat.pow_right_injective (by decide : 2 ≤ 2) this).symm
        subst he1; norm_num
      · intro hpow
        have : e - 1 = 0 := by
          by_contra hne
          have hge : 2 ≤ 2 ^ (e - 1) := by
            calc
              2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have he1 : e = 1 := by omega
        subst he1; norm_num
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk1 : 1 ≤ k := by omega
        rw [show k + k = 2 * k by omega, g_even hk1]
        constructor
        · intro hmul
          have hgk2 : 2 ≤ g k := two_le_g k hk1
          have he2 : 2 ≤ e := by
            by_contra hlt
            have he1 : e = 1 := by omega
            subst he1
            omega
          have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
          have hgk : g k = 2 ^ (e - 1) := by omega
          have hk_eq := (ih k (by omega) hk1 (e - 1) (by omega)).mp hgk
          rw [hk_eq]
          conv_rhs => rw [show e - 1 = (e - 1 - 1) + 1 by omega, pow_succ, mul_comm]
        · intro hneq
          have he2 : 2 ≤ e := by
            by_contra hlt
            have he1 : e = 1 := by omega
            subst he1
            have h20 : 2 ^ (1 - 1) = 1 := rfl
            omega
          have hk_eq : k = 2 ^ (e - 1 - 1) := by
            have hsplit : 2 ^ (e - 1) = 2 * 2 ^ (e - 1 - 1) := by
              conv_lhs => rw [show e - 1 = (e - 1 - 1) + 1 by omega, pow_succ, mul_comm]
            omega
          have hgk := (ih k (by omega) hk1 (e - 1) (by omega)).mpr hk_eq
          rw [hgk]
          conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
      · have hk1 : 1 ≤ k := by omega
        rw [g_odd hk1]
        constructor
        · intro hsh
          exfalso
          have hodd := odd_shift (g k)
          rw [hsh] at hodd
          have hev : Even (2 ^ e) := by
            refine ⟨2 ^ (e - 1), ?_⟩
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
            ring
          exact Nat.not_even_iff_odd.mpr hodd hev
        · intro hneq
          exfalso
          have hge2 : 2 ≤ 2 * k + 1 := by omega
          have he2 : 2 ≤ e := by
            by_contra hlt
            have he1 : e = 1 := by omega
            subst he1
            have h20 : 2 ^ (1 - 1) = 1 := rfl
            omega
          have hev : Even (2 ^ (e - 1)) := by
            refine ⟨2 ^ (e - 2), ?_⟩
            conv_lhs => rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
            ring
          rw [← hneq] at hev
          obtain ⟨t, ht⟩ := hev
          omega

/-- `g n` is a prime `e`-th power iff `n + 1 = (2^(e-1) + 1) * 2^r` for some `r`. -/
private lemma g_eq_prime_pow_iff :
    ∀ n : ℕ, 1 ≤ n → ∀ e : ℕ, 1 ≤ e →
      ((∃ q : ℕ, q.Prime ∧ g n = q ^ e) ↔ ∃ r : ℕ, n + 1 = (2 ^ (e - 1) + 1) * 2 ^ r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn e he
    by_cases h1 : n = 1
    · subst h1
      simp only [g]
      constructor
      · rintro ⟨q, hq, hq2⟩
        have hq_eq : q = 2 := by
          have hdvd : q ∣ 2 := by
            have : q ∣ q ^ e := dvd_pow_self q (by omega)
            rwa [← hq2] at this
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd
        subst hq_eq
        have he1 : e = 1 := by
          have : 2 ^ 1 = 2 ^ e := by simpa using hq2
          exact (Nat.pow_right_injective (by decide : 2 ≤ 2) this).symm
        subst he1
        exact ⟨0, by norm_num⟩
      · rintro ⟨r, hr⟩
        have he1 : e = 1 := by
          by_contra hne
          have h2e : 2 ≤ 2 ^ (e - 1) := by
            calc
              2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
          nlinarith
        subst he1
        exact ⟨2, Nat.prime_two, by norm_num⟩
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk1 : 1 ≤ k := by omega
        rw [show k + k = 2 * k by omega]
        constructor
        · rintro ⟨q, hq, hqeq⟩
          rw [g_even hk1] at hqeq
          have hq2 : q = 2 := by
            have h2dvd : 2 ∣ q ^ e := ⟨g k, hqeq.symm⟩
            exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
              (Nat.prime_two.dvd_of_dvd_pow h2dvd)).symm
          subst hq2
          rw [← g_even hk1] at hqeq
          have hn_pow := (g_eq_two_pow_iff (2 * k) (by omega) e he).mp hqeq
          exact ⟨0, by rw [hn_pow]; simp⟩
        · rintro ⟨r, hr⟩
          have hr0 : r = 0 := by
            by_contra hne
            have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 hne
            have h2sum : 2 ∣ 2 * k + 1 := by
              rw [hr]
              exact dvd_mul_of_dvd_right h2dvd _
            omega
          subst hr0
          simp only [pow_zero, mul_one] at hr
          have hn_pow : 2 * k = 2 ^ (e - 1) := by omega
          exact ⟨2, Nat.prime_two, (g_eq_two_pow_iff (2 * k) (by omega) e he).mpr hn_pow⟩
      · have hk1 : 1 ≤ k := by omega
        rw [g_odd hk1]
        constructor
        · rintro ⟨q, hq, hsh⟩
          obtain ⟨p, hp, hgk, _⟩ := shift_eq_prime_pow hq he hsh
          obtain ⟨r, hr⟩ := (ih k (by omega) hk1 e he).mp ⟨p, hp, hgk⟩
          refine ⟨r + 1, ?_⟩
          rw [pow_succ, ← mul_assoc, show 2 * k + 1 + 1 = (k + 1) * 2 by omega, hr]
        · rintro ⟨r, hr⟩
          have hr_pos : 1 ≤ r := by
            by_cases he1 : e = 1
            · subst he1
              simp only [Nat.sub_self, pow_zero] at hr
              by_contra h0
              have hr0 : r = 0 := by omega
              subst hr0
              omega
            · have hev_pow : 2 ∣ 2 ^ (e - 1) := dvd_pow_self 2 (by omega)
              have hodd_fac : Odd (2 ^ (e - 1) + 1) := by
                obtain ⟨t, ht⟩ := hev_pow
                exact ⟨t, by omega⟩
              by_contra h0
              have hr0 : r = 0 := by omega
              subst hr0
              simp only [pow_zero, mul_one] at hr
              obtain ⟨t, ht⟩ := hodd_fac
              omega
          have hk_eq : k + 1 = (2 ^ (e - 1) + 1) * 2 ^ (r - 1) := by
            have hsplit : 2 ^ r = 2 ^ (r - 1) * 2 := by
              conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
            rw [hsplit, ← mul_assoc] at hr
            omega
          obtain ⟨p, hp, hgk⟩ := (ih k (by omega) hk1 e he).mpr ⟨r - 1, hk_eq⟩
          refine ⟨Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1), nth_prime _, ?_⟩
          rw [hgk, shift_prime_pow hp e]

private lemma three_dvd_two_pow_odd_add_one (k : ℕ) : 3 ∣ 2 ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨4 * t - 1, ?_⟩
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      ring
    have ht1 : 1 ≤ t := by
      have : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    omega

private lemma odd_pow_add_one_factor {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) (k : ℕ) :
    ∃ Q : ℕ, Odd Q ∧ p ^ (2 * k + 1) + 1 = (p + 1) * Q := by
  induction k with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ k ih =>
    obtain ⟨Q, hQodd, hQeq⟩ := ih
    have hQpos : 1 ≤ Q := by
      obtain ⟨t, ht⟩ := hQodd
      omega
    have hle : p ≤ p ^ 2 * Q := by nlinarith
    refine ⟨p ^ 2 * Q - p + 1, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hp
      obtain ⟨v, hv⟩ := hQodd
      have h1 : p ^ 2 * Q = 2 * ((2 * u ^ 2 + 2 * u) * (2 * v + 1) + v) + 1 := by
        rw [hu, hv]; ring
      refine ⟨(2 * u ^ 2 + 2 * u) * (2 * v + 1) + v - u, ?_⟩
      omega
    · zify [hle]
      have hQeqZ : (p : ℤ) ^ (2 * k + 1) + 1 = ((p : ℤ) + 1) * (Q : ℤ) := by
        exact_mod_cast hQeq
      have hpowZ : (p : ℤ) ^ (2 * (k + 1) + 1) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
      rw [hpowZ]
      nlinarith

private lemma prod_lt_pow_add_one {p : ℕ} (hp3 : 3 ≤ p) :
    ∀ k : ℕ, (p + 1) * (2 ^ (k + 2) + 1) < p ^ (k + 3) + 1 := by
  intro k
  induction k with
  | zero =>
    norm_num
    have hp2 : 9 ≤ p ^ 2 := by nlinarith
    have hp3' : 9 * p ≤ p ^ 3 := by nlinarith
    nlinarith
  | succ k ih =>
    have hpow_ge : 27 ≤ p ^ (k + 3) := by
      calc
        27 = 3 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
        _ ≤ p ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep1 : (p + 1) * (2 ^ (k + 3) + 1) < 2 * ((p + 1) * (2 ^ (k + 2) + 1)) := by
      have : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ, mul_comm]
      nlinarith
    have hstep2 : 2 * (p ^ (k + 3) + 1) ≤ p ^ (k + 4) := by
      have : p ^ (k + 4) = p * p ^ (k + 3) := by rw [pow_succ, mul_comm]
      nlinarith
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 3 = k + 4 by omega]
    omega

/-- No odd prime power `p ^ e` (`e ≥ 2`) satisfies `p ^ e + 1 = (2 ^ (e - 1) + 1) * 2 ^ r`. -/
private lemma no_prime_pow_eq {p e r : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 2 ≤ e)
    (heq : p ^ e + 1 = (2 ^ (e - 1) + 1) * 2 ^ r) : False := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hodd
    omega
  rcases Nat.even_or_odd e with ⟨t, rfl⟩ | ⟨k, rfl⟩
  · have ht1 : 1 ≤ t := by omega
    have h3 : 3 ∣ 2 ^ (t + t - 1) + 1 := by
      have : t + t - 1 = 2 * (t - 1) + 1 := by omega
      rw [this]
      exact three_dvd_two_pow_odd_add_one (t - 1)
    have h3p : 3 ∣ (p ^ t) ^ 2 + 1 := by
      have hsq : p ^ (t + t) = (p ^ t) ^ 2 := by rw [← pow_mul, show t * 2 = t + t by omega]
      rw [← hsq, heq]
      exact dvd_mul_of_dvd_left h3 _
    obtain ⟨u, hu⟩ := h3p
    have hmod : (p ^ t) % 3 = 0 ∨ (p ^ t) % 3 = 1 ∨ (p ^ t) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have : (p ^ t) ^ 2 % 3 = 0 := by
        rw [sq, Nat.mul_mod, h0]
      omega
    · have : (p ^ t) ^ 2 % 3 = 1 := by
        rw [sq, Nat.mul_mod, h1]
      omega
    · have : (p ^ t) ^ 2 % 3 = 1 := by
        rw [sq, Nat.mul_mod, h2]
      omega
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨Q, hQodd, hQeq⟩ := odd_pow_add_one_factor hodd hp3 k
    have hQdvd : Q ∣ (2 ^ (2 * k + 1 - 1) + 1) * 2 ^ r := by
      refine ⟨p + 1, ?_⟩
      rw [← heq, hQeq, mul_comm]
    have hcop : Nat.Coprime Q (2 ^ r) :=
      (Nat.coprime_two_right.mpr hQodd).pow_right r
    have hQdvd_odd : Q ∣ 2 ^ (2 * k + 1 - 1) + 1 := hcop.dvd_of_dvd_mul_right hQdvd
    have hQle : Q ≤ 2 ^ (2 * k + 1 - 1) + 1 :=
      Nat.le_of_dvd (Nat.succ_pos _) hQdvd_odd
    have hmul_le : p ^ (2 * k + 1) + 1 ≤ (p + 1) * (2 ^ (2 * k + 1 - 1) + 1) := by
      rw [hQeq]
      exact Nat.mul_le_mul_left (p + 1) hQle
    have hlt := prod_lt_pow_add_one hp3 (2 * k - 2)
    have he1 : 2 * k - 2 + 2 = 2 * k + 1 - 1 := by omega
    have he2 : 2 * k - 2 + 3 = 2 * k + 1 := by omega
    rw [he1, he2] at hlt
    omega

end OeisA364297H2

theorem OMA.solution : OMA.R_oeis_a364297_R1.H2 := by
  constructor
  · intro p hp
    have hbp : OMA.S_oeis_a364297.b p = 2 ^ 1 := by
      simpa using OeisA364297H2.b_prime_pow hp (le_refl 1)
    change OMA.S_oeis_a364297.b (OMA.S_oeis_a364297.g p) = OMA.S_oeis_a364297.b p ↔
      ∃ m : ℕ, p = 2 ^ m - 1
    rw [hbp, OeisA364297H2.b_eq_two_pow_iff (le_refl 1)]
    rw [OeisA364297H2.g_eq_prime_pow_iff p hp.one_lt.le 1 (le_refl 1)]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r + 1, ?_⟩
      simp only [Nat.sub_self, pow_zero] at hr
      have : 2 ^ (r + 1) = (1 + 1) * 2 ^ r := by rw [pow_succ]; ring
      omega
    · rintro ⟨m, hm⟩
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm' : m = 0 ∨ m = 1 := by omega
        rcases hm' with rfl | rfl
        · norm_num at hm; exact hp.ne_zero hm
        · norm_num at hm; exact hp.ne_one hm
      refine ⟨m - 1, ?_⟩
      simp only [Nat.sub_self, pow_zero]
      have hpow : 2 ^ m = (1 + 1) * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega
  · intro p e hp hodd he hab
    have hbp : OMA.S_oeis_a364297.b (p ^ e) = 2 ^ e :=
      OeisA364297H2.b_prime_pow hp (by omega)
    change OMA.S_oeis_a364297.b (OMA.S_oeis_a364297.g (p ^ e)) =
      OMA.S_oeis_a364297.b (p ^ e) at hab
    rw [hbp, OeisA364297H2.b_eq_two_pow_iff (by omega)] at hab
    have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    obtain ⟨r, hr⟩ := (OeisA364297H2.g_eq_prime_pow_iff (p ^ e) hpe1 e (by omega)).mp hab
    exact OeisA364297H2.no_prime_pow_eq hp hodd he hr
