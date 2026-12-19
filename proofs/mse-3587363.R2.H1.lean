import OMAReductions.R_mse_3587363_R2

/-!
Square displacement classification using quadratic
reciprocity, prime factorization, and Wilson's theorem.
Mathematical reference: Krasniqi, arXiv:2610.25661v1,
Theorems 2.6 and 2.8.

The square criterion is proved directly by a finite
product of prime powers with halved exponents.
-/

private theorem noPrimeShift
    {n k m : ℕ}
    (hn : 8 ≤ n)
    (hk : 3 < k)
    (hkn : k < n)
    (heq : n.factorial + k = m ^ 2) :
    ¬ k.Prime := by
  intro hp
  letI : Fact k.Prime := ⟨hp⟩
  letI : NeZero k := ⟨by omega⟩
  have hp2 : k ≠ 2 := by omega
  have hpodd : k % 2 = 1 :=
    hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have h8 : 8 ∣ n.factorial :=
    Nat.dvd_factorial (by decide) hn
  have hmod₀ : m ^ 2 % 8 = k % 8 := by
    rw [← heq]
    simpa only [
      Nat.mod_eq_zero_of_dvd h8,
      zero_add,
      Nat.mod_mod
    ] using Nat.add_mod n.factorial k 8
  have hmod :
      ((m % 8) * (m % 8)) % 8 = k % 8 := by
    calc
      ((m % 8) * (m % 8)) % 8 =
          m ^ 2 % 8 := by
            simpa only [pow_two] using
              (Nat.mul_mod m m 8).symm
      _ = k % 8 := hmod₀
  have hp8 : k % 8 = 1 := by
    have hm8 : m % 8 < 8 :=
      Nat.mod_lt _ (by decide)
    interval_cases h : m % 8 <;>
      norm_num [h] at hmod <;> omega
  have hp4 : k % 4 = 1 := by omega

  have hall :
      ∀ u : ℕ, u < k → IsSquare (u : ZMod k) := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu
      by_cases hu0 : u = 0
      · subst u
        exact ⟨0, by simp⟩
      by_cases hu1 : u = 1
      · subst u
        exact ⟨1, by simp⟩
      by_cases hup : u.Prime
      · by_cases hu2 : u = 2
        · subst u
          simpa using
            (ZMod.exists_sq_eq_two_iff
              (p := k) hp2).mpr (Or.inl hp8)
        · letI : Fact u.Prime := ⟨hup⟩
          have hdiv : u ∣ n.factorial :=
            Nat.dvd_factorial hup.pos (by omega)
          have hz : (n.factorial : ZMod u) = 0 :=
            (ZMod.natCast_eq_zero_iff
              n.factorial u).mpr hdiv
          have he := congrArg
            (fun z : ℕ => (z : ZMod u)) heq
          push_cast at he
          have hs : IsSquare (k : ZMod u) := by
            refine ⟨(m : ZMod u), ?_⟩
            simpa only [hz, zero_add, pow_two]
              using he
          exact
            (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
              (p := k) (q := u) hp4 hu2).mpr hs
      · obtain ⟨v, w, hv, hw, hvw⟩ :=
          (Nat.not_prime_iff_exists_mul_eq
            (show 2 ≤ u by omega)).mp hup
        obtain ⟨x, hx⟩ :=
          ih v hv (lt_trans hv hu)
        obtain ⟨y, hy⟩ :=
          ih w hw (lt_trans hw hu)
        refine ⟨x * y, ?_⟩
        rw [← hvw, Nat.cast_mul, hx, hy]
        ring

  obtain ⟨x, hx⟩ :=
    quadraticChar_exists_neg_one
      (F := ZMod k) (by
        rw [ZMod.ringChar_zmod_n]
        exact hp2)
  have hs := hall x.val (ZMod.val_lt x)
  rw [ZMod.natCast_zmod_val] at hs
  exact
    (quadraticChar_neg_one_iff_not_isSquare.mp hx) hs

private theorem squareFromEvenFactors
    {a : ℕ}
    (ha : a ≠ 0)
    (heven : ∀ p : ℕ, p.Prime → Even (a.factorization p)) :
    IsSquare a := by
  classical
  let s : Finset ℕ := a.factorization.support
  let f : ℕ → ℕ := fun p => p ^ (a.factorization p / 2)
  refine ⟨s.prod f, ?_⟩
  calc
    a = a.factorization.prod (fun p e => p ^ e) :=
      (Nat.prod_factorization_pow_eq_self ha).symm
    _ = s.prod (fun p => f p * f p) := by
      change
        a.factorization.support.prod
          (fun p => p ^ a.factorization p) =
        a.factorization.support.prod
          (fun p => f p * f p)
      apply Finset.prod_congr rfl
      intro p hp
      have hprime : p.Prime := by
        by_contra hnp
        have hz : a.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_prime a hnp
        exact (Finsupp.mem_support_iff.mp hp) hz
      obtain ⟨v, hv⟩ := heven p hprime
      have hhalf : a.factorization p / 2 = v := by
        omega
      dsimp only [f]
      rw [hhalf, hv, pow_add]
    _ = s.prod f * s.prod f :=
      Finset.prod_mul_distrib

private theorem squareFactors
    {k t m : ℕ}
    (hk : k ≠ 0)
    (hm : k * (t + 1) = m ^ 2)
    (hcop :
      ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ t + 1) :
    IsSquare k ∧ IsSquare (t + 1) := by
  have hval (p : ℕ) :
      k.factorization p + (t + 1).factorization p =
        m.factorization p + m.factorization p := by
    have h := congrArg
      (fun z : ℕ => z.factorization p) hm
    simpa only [
      Nat.factorization_mul hk (Nat.succ_ne_zero t),
      Nat.factorization_pow,
      two_nsmul,
      Finsupp.add_apply
    ] using h
  constructor
  · apply squareFromEvenFactors hk
    intro p hp
    by_cases hd : p ∣ k
    · have hz : (t + 1).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          (hcop p hp hd)
      refine ⟨m.factorization p, ?_⟩
      have h := hval p
      rw [hz, add_zero] at h
      exact h
    · have hz : k.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hd
      exact ⟨0, by simpa only [Nat.zero_add] using hz⟩
  · apply squareFromEvenFactors (Nat.succ_ne_zero t)
    intro p hp
    by_cases hd : p ∣ k
    · have hz : (t + 1).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          (hcop p hp hd)
      exact ⟨0, by simpa only [Nat.zero_add] using hz⟩
    · have hz : k.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hd
      refine ⟨m.factorization p, ?_⟩
      have h := hval p
      rw [hz, zero_add] at h
      exact h

private theorem largePrimeFactor
    {n k t d q : ℕ}
    (hk : 3 < k)
    (hkn : k < n)
    (hq : q.Prime)
    (hqd : q ∣ d)
    (hqn : n < q)
    (hfac : n.factorial = k * t)
    (htd : t + 1 = d ^ 2) :
    n + 2 < q := by
  by_contra! hsmall
  letI : Fact q.Prime := ⟨hq⟩
  have hd0 : (d : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff d q).mpr hqd

  have ht0 : ((t + 1 : ℕ) : ZMod q) = 0 := by
    rw [htd, Nat.cast_pow, hd0]
    norm_num

  have ht0' : (t : ZMod q) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using ht0

  have hnat : n.factorial + k = k * (t + 1) := by
    rw [hfac, mul_add, mul_one]

  have hcast :=
    congrArg (fun z : ℕ => (z : ZMod q)) hnat
  push_cast at hcast
  have hsum :
      (n.factorial : ZMod q) + (k : ZMod q) = 0 := by
    rw [hcast, ht0', mul_zero]

  have hw := ZMod.wilsons_lemma q

  rcases (show q = n + 1 ∨ q = n + 2 by omega)
    with hq1 | hq2

  · have hpred : q - 1 = n := by omega
    have hf : (n.factorial : ZMod q) = -1 := by
      simpa only [hpred] using hw
    rw [hf] at hsum
    have hk1 : (k : ZMod q) = 1 := by
      linear_combination hsum
    have hz : ((k - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (show 1 ≤ k by omega),
        Nat.cast_one, hk1, sub_self]
    have hdv : q ∣ k - 1 :=
      (ZMod.natCast_eq_zero_iff (k - 1) q).mp hz
    have hle :=
      Nat.le_of_dvd (show 0 < k - 1 by omega) hdv
    omega

  · have hpred : q - 1 = n + 1 := by omega
    have hw' :
        ((n + 1 : ℕ) : ZMod q) *
          (n.factorial : ZMod q) = -1 := by
      simpa only [
        hpred, Nat.factorial_succ, Nat.cast_mul
      ] using hw

    have hz :
        ((n + 1 : ℕ) : ZMod q) + 1 = 0 := by
      calc
        ((n + 1 : ℕ) : ZMod q) + 1 =
            ((n + 2 : ℕ) : ZMod q) := by
              push_cast <;> ring
        _ = (q : ZMod q) :=
          congrArg
            (fun z : ℕ => (z : ZMod q)) hq2.symm
        _ = 0 := ZMod.natCast_self q

    have hneg :
        ((n + 1 : ℕ) : ZMod q) = -1 := by
      linear_combination hz

    rw [hneg, neg_one_mul] at hw'

    have hf : (n.factorial : ZMod q) = 1 := by
      simpa using congrArg
        (fun z : ZMod q => -z) hw'

    rw [hf] at hsum
    have hkneg : (k : ZMod q) = -1 := by
      linear_combination hsum

    have hk0 : ((k + 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add, Nat.cast_one,
        hkneg, neg_add_cancel]

    have hdv : q ∣ k + 1 :=
      (ZMod.natCast_eq_zero_iff (k + 1) q).mp hk0

    have hle :=
      Nat.le_of_dvd (show 0 < k + 1 by omega) hdv
    omega

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mse_3587363_R2.H1 := by
  intro n k m hn hk hkn heq

  have hnp : ¬ k.Prime :=
    noPrimeShift hn hk hkn heq

  obtain ⟨u, hu⟩ :=
    Nat.factorial_dvd_factorial
      (show k ≤ n by omega)

  let t : ℕ := (k - 1).factorial * u

  have hfac : n.factorial = k * t := by
    calc
      n.factorial = k.factorial * u := hu
      _ = (k * (k - 1).factorial) * u := by
        rw [Nat.mul_factorial_pred
          (show k ≠ 0 by omega)]
      _ = k * t := by
        simp only [t, mul_assoc]

  have hmul : k * (t + 1) = m ^ 2 := by
    rw [mul_add, mul_one, ← hfac, heq]

  have hnot :
      ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ t + 1 := by
    intro p hp hpk hpt
    have hle :=
      Nat.le_of_dvd (show 0 < k by omega) hpk
    have hne : p ≠ k := by
      intro h
      exact hnp (h ▸ hp)
    have hlt : p < k := lt_of_le_of_ne hle hne
    have hd : p ∣ (k - 1).factorial :=
      Nat.dvd_factorial hp.pos (by omega)
    have hdt : p ∣ t := by
      dsimp [t]
      exact dvd_mul_of_dvd_left hd _
    have hone : p ∣ 1 := by
      simpa using Nat.dvd_sub hpt hdt
    exact hp.ne_one (Nat.eq_one_of_dvd_one hone)

  obtain ⟨hks, hts⟩ :=
    squareFactors (show k ≠ 0 by omega) hmul hnot

  obtain ⟨c, hc⟩ := hks
  obtain ⟨d, hd⟩ := hts

  have hkc : k = c ^ 2 := by
    simpa only [pow_two] using hc

  have htd : t + 1 = d ^ 2 := by
    simpa only [pow_two] using hd

  have hc2 : 2 ≤ c := by
    by_contra! h
    interval_cases c <;> norm_num at hkc <;> omega

  have hcop : Nat.Coprime d n.factorial := by
    apply Nat.coprime_of_dvd'
    intro p hp hpd hpf
    have hpt1 : p ∣ t + 1 := by
      rw [htd, pow_two]
      exact dvd_mul_of_dvd_left hpd _
    rw [hfac] at hpf
    rcases hp.dvd_mul.mp hpf with hpk | hpt
    · exact False.elim (hnot p hp hpk hpt1)
    · simpa using Nat.dvd_sub hpt1 hpt

  have htwo : 2 ∣ n.factorial :=
    Nat.dvd_factorial (by decide) (by omega)

  have hodd : Odd d :=
    Nat.coprime_two_right.mp
      (Nat.Coprime.coprime_dvd_right htwo hcop)

  have hd1 : d ≠ 1 := by
    intro h
    rw [h] at htd
    norm_num at htd
    have ht : t = 0 := by omega
    have hf := Nat.factorial_pos n
    rw [hfac, ht, mul_zero] at hf
    omega

  obtain ⟨q, hq, hqd⟩ :=
    Nat.exists_prime_and_dvd hd1

  have hqn : n < q := by
    by_contra! h
    have hqf : q ∣ n.factorial :=
      Nat.dvd_factorial hq.pos h
    exact
      (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨q, hq, hqd, hqf⟩) hcop

  have hqbig : n + 2 < q :=
    largePrimeFactor hk hkn hq hqd hqn hfac htd

  have hfinal :
      n.factorial = c ^ 2 * (d ^ 2 - 1) := by
    rw [hfac, hkc, ← htd]
    simp

  exact
    ⟨c, d, hc2, hkc, hodd, hcop,
      ⟨q, hq, hqbig, hqd⟩, hfinal⟩
