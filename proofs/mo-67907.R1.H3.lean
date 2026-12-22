import OMAReductions.R_mo_67907_R1

/-!
Proof of `mo-67907.R1.H3` (proverW44, for YevhenDiachenko0).

For `n ≥ 2` let `p = nth Prime (n - 1)` and let `m = 3 · 5 · … · p` be the product of the odd
primes up to `p`. We show that `I = p / 2` is feasible for `m` and that the feasible set is
bounded above, so `p / 2 ≤ jlin m`.

* Feasible point: count the integers `x ∈ (0, ⌊p/2⌋]` by `gcd(x, m)`. The integers coprime to `m`
  are powers of two (every odd prime below `p` divides `m`), and there are at most `n - 1` of
  them because `nth Prime i ≤ 2 ^ (i + 1)` (Bertrand's postulate). Their unit masses are moved onto
  distinct primes of `m`, which changes each row by at most one.
* Bounded above: Möbius inversion gives `a 1 = ∑_{e ∣ m} μ(e) S(e)`, so
  `I · φ(m) / m ≤ τ(m)` (bound noted by proverW41 in the team notes).
-/

namespace OMA.ProverW44.Mo67907

open OMA.S_mo_67907 Finset

lemma sum_moebius_divisors (D : ℕ) :
    ∑ e ∈ D.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) = if D = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f D) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

lemma sum_moebius_mul_div (m : ℕ) (hm : 0 < m) :
    ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) * ((m / e : ℕ) : ℝ) =
      (m.totient : ℝ) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
      (f := fun n => (n.totient : ℝ)) (g := fun n => (n : ℝ))).1 (by
        intro n _
        exact_mod_cast Nat.sum_totient n) m hm
  rw [← Nat.sum_divisorsAntidiagonal
    (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * ((b : ℕ) : ℝ))]
  exact key

lemma moebius_S (m : ℕ) (hm : 0 < m) (a : ℕ → ℝ) :
    ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) *
      ∑ D ∈ m.divisors.filter (e ∣ ·), a D = a 1 := by
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hD : ∀ D ∈ m.divisors,
      (∑ e ∈ m.divisors, if e ∣ D then ((ArithmeticFunction.moebius e : ℤ) : ℝ) * a D else 0) =
        if D = 1 then a D else 0 := by
    intro D hDm
    rw [← Finset.sum_filter]
    have hfil : m.divisors.filter (· ∣ D) = D.divisors := by
      have hDm' := Nat.dvd_of_mem_divisors hDm
      have hD0 : D ≠ 0 := (Nat.pos_of_mem_divisors hDm).ne'
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨h, hD0⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨h.trans hDm', hm.ne'⟩, h⟩
    rw [hfil, ← Finset.sum_mul, sum_moebius_divisors]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hD, Finset.sum_ite_eq']
  simp [hm.ne']

lemma feasible_le (m : ℕ) (hm : 0 < m) (I : ℝ) (hI : Feasible m I) :
    I ≤ (m.divisors.card : ℝ) * m := by
  obtain ⟨a, _, ha1, hS⟩ := hI
  have h0 := moebius_S m hm a
  rw [ha1] at h0
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsplit : ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) * (I / e) =
      I * (m.totient : ℝ) / m := by
    rw [← sum_moebius_mul_div m hm, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    have he' : e ∣ m := Nat.dvd_of_mem_divisors he
    have hepos : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
    rw [Nat.cast_div he' hepos.ne']
    field_simp
  have hbound : ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) *
      (I / e - ∑ D ∈ m.divisors.filter (e ∣ ·), a D) ≤ m.divisors.card := by
    calc _ ≤ ∑ e ∈ m.divisors, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro e he
          have hrow := hS e he
          have hmu : |((ArithmeticFunction.moebius e : ℤ) : ℝ)| ≤ 1 := by
            have := ArithmeticFunction.abs_moebius_le_one (n := e)
            exact_mod_cast this
          calc _ ≤ |((ArithmeticFunction.moebius e : ℤ) : ℝ) *
                (I / e - ∑ D ∈ m.divisors.filter (e ∣ ·), a D)| := le_abs_self _
            _ = |((ArithmeticFunction.moebius e : ℤ) : ℝ)| *
                |I / e - ∑ D ∈ m.divisors.filter (e ∣ ·), a D| := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul hmu (abs_le.2 ⟨hrow.1, hrow.2⟩) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = m.divisors.card := by simp
  have heq : ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) *
      (I / e - ∑ D ∈ m.divisors.filter (e ∣ ·), a D) = I * m.totient / m := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hsplit, h0, sub_zero]
  rw [heq, div_le_iff₀ hmpos] at hbound
  have htot : (1 : ℝ) ≤ m.totient := by
    have : 0 < m.totient := Nat.totient_pos.2 hm
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ m.divisors.card := Nat.cast_nonneg _
  by_contra hcon
  rw [not_le] at hcon
  have hI0 : 0 ≤ I := le_trans (mul_nonneg hc0 hmpos.le) hcon.le
  have : I * 1 ≤ I * m.totient := mul_le_mul_of_nonneg_left htot hI0
  linarith

lemma feasible_of_card (m N : ℕ) (hm : 0 < m) (I : ℝ) (hNI : (N : ℝ) ≤ I) (hIN : I ≤ N + 1)
    (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ∣ m)
    (hcard : ((Ioc 0 N).filter (fun x => Nat.Coprime x m)).card ≤ P.card) :
    Feasible m I := by
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hcard
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ∣ m := fun q hq => hP q (hQP hq)
  let a : ℕ → ℝ := fun D =>
    (((Ioc 0 N).filter (fun x => Nat.gcd x m = D ∧ Nat.gcd x m ≠ 1)).card : ℝ) +
      (if D ∈ Q then 1 else 0)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro D
    apply add_nonneg (Nat.cast_nonneg _)
    split_ifs <;> norm_num
  · have h1 : ((Ioc 0 N).filter (fun x => Nat.gcd x m = 1 ∧ Nat.gcd x m ≠ 1)) = ∅ := by
      ext x
      simp
    have h1Q : (1 : ℕ) ∉ Q := fun h => Nat.not_prime_one (hQ 1 h).1
    simp only [a, h1, h1Q]
    simp
  · intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hA : ∑ D ∈ m.divisors.filter (d ∣ ·),
        (((Ioc 0 N).filter (fun x => Nat.gcd x m = D ∧ Nat.gcd x m ≠ 1)).card : ℝ) =
        (((Ioc 0 N).filter (fun x => Nat.gcd x m ≠ 1 ∧ d ∣ x)).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Nat.gcd x m)
        (t := m.divisors.filter (d ∣ ·))]
      · apply Finset.sum_congr rfl
        intro D hD
        have hdD : d ∣ D := (Finset.mem_filter.1 hD).2
        rw [Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro x _
        constructor
        · rintro ⟨h2, h1⟩
          refine ⟨⟨h1, ?_⟩, h2⟩
          have hgx : D ∣ x := by
            rw [← h2]
            exact Nat.gcd_dvd_left x m
          exact dvd_trans hdD hgx
        · rintro ⟨⟨h1, _⟩, h2⟩
          exact ⟨h2, h1⟩
      · intro x hx
        have hx' := Finset.mem_filter.1 hx
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right x m, hm.ne'⟩, Nat.dvd_gcd hx'.2.2 hdm⟩
    have hB : ∑ D ∈ m.divisors.filter (d ∣ ·), (if D ∈ Q then (1 : ℝ) else 0) =
        ((Q.filter (d ∣ ·)).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 2
      ext q
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, h⟩, hq⟩
        exact ⟨hq, h⟩
      · rintro ⟨hq, h⟩
        exact ⟨⟨⟨(hQ q hq).2, hm.ne'⟩, h⟩, hq⟩
    have hS : ∑ D ∈ m.divisors.filter (d ∣ ·), a D =
        (((Ioc 0 N).filter (fun x => Nat.gcd x m ≠ 1 ∧ d ∣ x)).card : ℝ) +
          ((Q.filter (d ∣ ·)).card : ℝ) := by
      simp only [a]
      rw [Finset.sum_add_distrib, hA, hB]
    rw [hS]
    by_cases hd1 : d = 1
    · subst hd1
      have e1 : ((Ioc 0 N).filter (fun x => Nat.gcd x m ≠ 1 ∧ 1 ∣ x)).card +
          ((Ioc 0 N).filter (fun x => Nat.Coprime x m)).card = N := by
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := Ioc 0 N) (fun x => Nat.Coprime x m)
        rw [Nat.card_Ioc, Nat.sub_zero] at hsplit
        have hc : ((Ioc 0 N).filter (fun x => Nat.gcd x m ≠ 1 ∧ 1 ∣ x)) =
            ((Ioc 0 N).filter (fun x => ¬ Nat.Coprime x m)) := by
          apply Finset.filter_congr
          intro x _
          simp [Nat.Coprime]
        rw [hc]
        omega
      have e2 : Q.filter (1 ∣ ·) = Q := Finset.filter_true_of_mem (fun q _ => one_dvd q)
      rw [e2, hQcard]
      have e1' : (((Ioc 0 N).filter (fun x => Nat.gcd x m ≠ 1 ∧ 1 ∣ x)).card : ℝ) +
          (((Ioc 0 N).filter (fun x => Nat.Coprime x m)).card : ℝ) = N := by
        exact_mod_cast e1
      simp only [Nat.cast_one, div_one]
      constructor <;> linarith
    · have hA' : ((Ioc 0 N).filter (fun x => Nat.gcd x m ≠ 1 ∧ d ∣ x)) =
          (Ioc 0 N).filter (d ∣ ·) := by
        apply Finset.filter_congr
        intro x _
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          intro hg
          have : d ∣ Nat.gcd x m := Nat.dvd_gcd h hdm
          rw [hg] at this
          exact hd1 (Nat.dvd_one.1 this)
      rw [hA', Nat.Ioc_filter_dvd_card_eq_div]
      have hQle : (Q.filter (d ∣ ·)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro q1 hq1 q2 hq2
        have hq1' := Finset.mem_filter.1 hq1
        have hq2' := Finset.mem_filter.1 hq2
        have e1 := (Nat.dvd_prime (hQ q1 hq1'.1).1).1 hq1'.2
        have e2 := (Nat.dvd_prime (hQ q2 hq2'.1).1).1 hq2'.2
        rcases e1 with h | h
        · exact absurd h hd1
        rcases e2 with h' | h'
        · exact absurd h' hd1
        rw [← h, ← h']
      have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have k1 : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
      have k2 : (N : ℝ) + 1 ≤ ((N / d : ℕ) : ℝ) * d + d := by
        have h : N + 1 ≤ N / d * d + d := Nat.lt_div_mul_add hdpos
        exact_mod_cast h
      have hc0 : (0 : ℝ) ≤ ((Q.filter (d ∣ ·)).card : ℝ) := Nat.cast_nonneg _
      have hc1 : ((Q.filter (d ∣ ·)).card : ℝ) ≤ 1 := by exact_mod_cast hQle
      have l1 : ((N / d : ℕ) : ℝ) ≤ I / d := by
        rw [le_div_iff₀ hdR]
        linarith
      have l2 : I / d ≤ ((N / d : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hdR]
        linarith
      constructor <;> linarith

lemma nth_prime_le_two_pow (i : ℕ) : Nat.nth Nat.Prime i ≤ 2 ^ (i + 1) := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    obtain ⟨r, hr, hlt, hle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime i) (Nat.prime_nth_prime i).ne_zero
    have hcount : i < Nat.count Nat.Prime r := by
      by_contra hc
      rw [not_lt] at hc
      have h := (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).2 hc
      rw [Nat.nth_count hr] at h
      omega
    have hle' : Nat.nth Nat.Prime (i + 1) ≤ r := by
      have h := (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).2 hcount
      rwa [Nat.nth_count hr] at h
    calc Nat.nth Nat.Prime (i + 1) ≤ r := hle'
      _ ≤ 2 * Nat.nth Nat.Prime i := hle
      _ ≤ 2 * 2 ^ (i + 1) := by omega
      _ = 2 ^ (i + 1 + 1) := by ring

theorem main_H3 : OMA.R_mo_67907_R1.H3 := by
  unfold OMA.R_mo_67907_R1.H3
  intro n hn
  set p := Nat.nth Nat.Prime (n - 1) with hp
  set m := ∏ i ∈ Finset.range (n - 1), Nat.nth Nat.Prime (i + 1) with hm
  have hmpos : 0 < m := OMA.R_mo_67907_R1.tail_pos (n - 1)
  have hpprime : p.Prime := Nat.prime_nth_prime (n - 1)
  have hp2 : p ≠ 2 := by
    intro h
    have h' : Nat.nth Nat.Prime (n - 1) = Nat.nth Nat.Prime 0 := by
      rw [Nat.nth_prime_zero_eq_two]
      exact h
    have := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective h'
    omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.1 (hpprime.odd_of_ne_two hp2)
  set P := (Finset.range (n - 1)).image (fun i => Nat.nth Nat.Prime (i + 1)) with hP
  have hPcard : P.card = n - 1 := by
    rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
    intro i j h
    exact Nat.succ_injective ((Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective h)
  have hPprop : ∀ q ∈ P, q.Prime ∧ q ∣ m := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨Nat.prime_nth_prime _, Finset.dvd_prod_of_mem _ hi⟩
  have hplt : p < 2 ^ n := by
    have h1 : p ≤ 2 ^ n := by
      have := nth_prime_le_two_pow (n - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : 2 ∣ p := by
        rw [h]
        exact dvd_pow_self 2 (by omega)
      omega
  have hBsub : (Ioc 0 (p / 2)).filter (fun x => Nat.Coprime x m) ⊆
      (Finset.range (n - 1)).image (fun j => 2 ^ j) := by
    intro x hx
    obtain ⟨hxI, hxc⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx0, hxN⟩ := Finset.mem_Ioc.1 hxI
    have hall : ∀ {r : ℕ}, r.Prime → r ∣ x → r = 2 := by
      intro r hr hrx
      by_contra hr2
      have hrle : r ≤ x := Nat.le_of_dvd hx0 hrx
      have hrp : r < p := by omega
      have ht : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
      have ht0 : Nat.count Nat.Prime r ≠ 0 := by
        intro h0
        rw [h0, Nat.nth_prime_zero_eq_two] at ht
        exact hr2 ht.symm
      have htn : Nat.count Nat.Prime r < n - 1 := by
        have h3 : Nat.nth Nat.Prime (Nat.count Nat.Prime r) < Nat.nth Nat.Prime (n - 1) := by
          rw [ht]
          exact hrp
        exact (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).lt_iff_lt.1 h3
      have hrm : r ∣ m := by
        have hmem : Nat.count Nat.Prime r - 1 ∈ Finset.range (n - 1) :=
          Finset.mem_range.2 (by omega)
        have h := Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime (i + 1)) hmem
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0), ht] at h
      have hg : r ∣ Nat.gcd x m := Nat.dvd_gcd hrx hrm
      rw [Nat.Coprime.gcd_eq_one hxc] at hg
      exact hr.one_lt.ne' (Nat.dvd_one.1 hg)
    have hx2 : x = 2 ^ x.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hx0.ne' hall
    refine Finset.mem_image.2 ⟨x.primeFactorsList.length, Finset.mem_range.2 ?_, hx2.symm⟩
    have h1 : 2 ^ (x.primeFactorsList.length + 1) ≤ p := by
      rw [pow_succ]
      rw [hx2] at hxN
      omega
    have h2 : 2 ^ (x.primeFactorsList.length + 1) < 2 ^ n := lt_of_le_of_lt h1 hplt
    have h3 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).1 h2
    omega
  have hcard : ((Ioc 0 (p / 2)).filter (fun x => Nat.Coprime x m)).card ≤ P.card := by
    rw [hPcard]
    calc _ ≤ ((Finset.range (n - 1)).image (fun j => 2 ^ j)).card := Finset.card_le_card hBsub
      _ ≤ (Finset.range (n - 1)).card := Finset.card_image_le
      _ = n - 1 := Finset.card_range _
  have hfeas : Feasible m ((p : ℝ) / 2) := by
    apply feasible_of_card m (p / 2) hmpos ((p : ℝ) / 2) _ _ P hPprop hcard
    · exact Nat.cast_div_le
    · have h1 : p ≤ 2 * (p / 2) + 1 := by omega
      have h2 : (p : ℝ) ≤ 2 * ((p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith
  have hbdd : BddAbove {I | Feasible m I} :=
    ⟨(m.divisors.card : ℝ) * m, fun I hI => feasible_le m hmpos I hI⟩
  have hle := le_csSup hbdd hfeas
  show (p : ℝ) ≤ 2 * sSup {I | Feasible m I}
  linarith

end OMA.ProverW44.Mo67907

theorem OMA.solution : OMA.R_mo_67907_R1.H3 := OMA.ProverW44.Mo67907.main_H3
