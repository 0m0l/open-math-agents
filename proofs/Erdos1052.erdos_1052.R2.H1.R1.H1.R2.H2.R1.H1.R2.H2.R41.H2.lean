import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H2_R41

set_option maxHeartbeats 2000000 in
private theorem L1_aux1 (p a m : ℕ) (hp : p.Prime) (ha : 0 < a)
    (hm : m ≠ 0) (hpa : p ∣ a) (hpm : ¬ p ∣ m)
    (hac : ∀ x : ℕ, ¬ p ∣ x → Nat.Coprime a x) :
    a + 1 ∣
      ((a * m).divisors.filter (fun d => Nat.Coprime d (a * m / d))).sum
        (fun d => d) := by
  let U (x : ℕ) := x.divisors.filter (fun d => Nat.Coprime d (x / d))
  let T := U m
  change a + 1 ∣ (U (a * m)).sum (fun d => d)
  have ham : a * m ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt ha) hm

  have memU (x d : ℕ) (hx : x ≠ 0) :
      d ∈ U x ↔ ∃ e : ℕ, d * e = x ∧ Nat.Coprime d e := by
    change d ∈ x.divisors.filter (fun t => Nat.Coprime t (x / t)) ↔ _
    rw [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      exact ⟨x / d, by simpa only [Nat.mul_comm] using Nat.div_mul_cancel hd, hc⟩
    · rintro ⟨e, he, hc⟩
      have hd : 0 < d := by
        apply Nat.pos_of_ne_zero
        intro hz
        apply hx
        simpa only [hz, Nat.zero_mul] using he.symm
      have hq : x / d = e := by
        rw [← he]
        first
        | exact Nat.mul_div_cancel_left _ hd
        | simpa only [Nat.mul_comm] using Nat.mul_div_cancel e hd
        | exact?
      exact ⟨⟨⟨e, he.symm⟩, hx⟩, by simpa only [hq] using hc⟩

  have copMul {x y z : ℕ} (hy : Nat.Coprime x y) (hz : Nat.Coprime x z) :
      Nat.Coprime x (y * z) := by
    first
    | exact hy.mul_right hz
    | exact Nat.coprime_mul_iff_right.mpr ⟨hy, hz⟩
    | exact?
  have copDvd {x y z : ℕ} (hc : Nat.Coprime x z) (hd : y ∣ z) :
      Nat.Coprime x y := by
    change Nat.gcd x y = 1
    change Nat.gcd x z = 1 at hc
    apply Nat.dvd_one.mp
    rw [← hc]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left x y)
      (dvd_trans (Nat.gcd_dvd_right x y) hd)
  have strip {x : ℕ} (hc : Nat.Coprime x a) (hd : x ∣ a * m) :
      x ∣ m := by
    first
    | exact hc.dvd_of_dvd_mul_left hd
    | exact hc.dvd_of_dvd_mul_right (by simpa only [Nat.mul_comm] using hd)
    | exact?

  have small {d : ℕ} (hd : d ∈ T) : d ∈ U (a * m) ∧ ¬ p ∣ d := by
    obtain ⟨e, he, hc⟩ := (memU m d hm).mp hd
    have hpd : ¬ p ∣ d := fun h => hpm (dvd_trans h ⟨e, he.symm⟩)
    refine ⟨(memU (a * m) d ham).mpr ⟨a * e, ?_, copMul (hac d hpd).symm hc⟩, hpd⟩
    calc
      d * (a * e) = a * (d * e) := by ac_rfl
      _ = a * m := congrArg (fun z => a * z) he
  have large {d : ℕ} (hd : d ∈ T) : a * d ∈ U (a * m) := by
    obtain ⟨e, he, hc⟩ := (memU m d hm).mp hd
    have hpe : ¬ p ∣ e := fun h =>
      hpm (dvd_trans h ⟨d, by simpa only [Nat.mul_comm] using he.symm⟩)
    refine (memU (a * m) (a * d) ham).mpr
      ⟨e, ?_, (copMul (hac e hpe).symm hc.symm).symm⟩
    calc
      (a * d) * e = a * (d * e) := Nat.mul_assoc a d e
      _ = a * m := congrArg (fun z => a * z) he

  have hset : U (a * m) = T ∪ T.image (fun d => a * d) := by
    ext d
    rw [Finset.mem_union]
    constructor
    · intro hd
      obtain ⟨e, he, hc⟩ := (memU (a * m) d ham).mp hd
      by_cases hpd : p ∣ d
      · have hpe : ¬ p ∣ e := by
          intro h
          have hg := Nat.dvd_gcd hpd h
          change Nat.gcd d e = 1 at hc
          rw [hc] at hg
          exact hp.ne_one (Nat.dvd_one.mp hg)
        have hepos : 0 < e := by
          apply Nat.pos_of_ne_zero
          intro hz
          apply ham
          simpa only [hz, Nat.mul_zero] using he.symm
        obtain ⟨b, hb⟩ :=
          strip (hac e hpe).symm ⟨d, by simpa only [Nat.mul_comm] using he.symm⟩
        have hbe : b * e = m := by simpa only [Nat.mul_comm] using hb.symm
        have hmul : d * e = (a * b) * e := calc
          d * e = a * m := he
          _ = a * (b * e) := congrArg (fun z => a * z) hbe.symm
          _ = (a * b) * e := (Nat.mul_assoc a b e).symm
        have hdb : d = a * b := by
          first
          | exact Nat.eq_of_mul_eq_mul_right hepos hmul
          | exact?
        have hbd : b ∣ d := ⟨a, by simpa only [Nat.mul_comm] using hdb⟩
        exact Or.inr (Finset.mem_image.mpr
          ⟨b, (memU m b hm).mpr ⟨e, hbe, (copDvd hc.symm hbd).symm⟩, hdb.symm⟩)
      · have hdpos : 0 < d := by
          apply Nat.pos_of_ne_zero
          intro hz
          apply ham
          simpa only [hz, Nat.zero_mul] using he.symm
        obtain ⟨b, hb⟩ := strip (hac d hpd).symm ⟨e, he.symm⟩
        have hmul : d * e = d * (a * b) := calc
          d * e = a * m := he
          _ = a * (d * b) := congrArg (fun z => a * z) hb
          _ = d * (a * b) := by ac_rfl
        have heb : e = a * b := by
          first
          | exact Nat.eq_of_mul_eq_mul_left hdpos hmul
          | exact?
        have hbd : b ∣ e := ⟨a, by simpa only [Nat.mul_comm] using heb⟩
        exact Or.inl ((memU m d hm).mpr ⟨b, hb.symm, copDvd hc hbd⟩)
    · rintro (hd | hd)
      · exact (small hd).1
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
        exact large hb

  have hdis : Disjoint T (T.image (fun d => a * d)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hd'
    exact (small hd).2 (dvd_trans hpa ⟨b, rfl⟩)

  have himage :
      (T.image (fun d => a * d)).sum (fun d => d) =
        T.sum (fun d => a * d) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    first
    | exact Nat.eq_of_mul_eq_mul_left ha hxy
    | exact?

  refine ⟨T.sum (fun d => d), ?_⟩
  rw [hset, Finset.sum_union hdis, himage, ← Finset.mul_sum]
  simp only [Nat.add_mul, Nat.one_mul, Nat.add_comm]

set_option maxHeartbeats 2000000 in
theorem L1 : ∀ (n p : ℕ), Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors →
    p ^ n.factorization p + 1 ∣ 2 * n := by
  intro n p hn hp
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have hpp : p.Prime := by
    first
    | exact Nat.prime_of_mem_primeFactors hp
    | have h := Nat.mem_primeFactors.mp hp
      tauto
    | exact?
  have hsupp (x : ℕ) : x.factorization.support = x.primeFactors := by
    first
    | rfl
    | exact Nat.support_factorization
    | exact Nat.support_factorization x
    | exact?

  let a := p ^ n.factorization p
  have ha : 0 < a := pow_pos hpp.pos _
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  have had : a ∣ n := by
    change p ^ n.factorization p ∣ n
    first
    | exact Nat.ordProj_dvd n p
    | exact Nat.ordProj_dvd p n
    | exact (hpp.pow_dvd_iff_le_factorization hn0).2 le_rfl
    | have hprod : n.primeFactors.prod (fun q => q ^ n.factorization q) = n := by
        first
        | exact Nat.factorization_prod_pow_eq_self hn0
        | simpa only [Finsupp.prod, hsupp] using Nat.factorization_prod_pow_eq_self hn0
        | exact?
      calc
        p ^ n.factorization p ∣ n.primeFactors.prod (fun q => q ^ n.factorization q) :=
          Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp
        _ = n := hprod
  obtain ⟨m, hnm⟩ := had
  have hm : m ≠ 0 := by
    intro hz
    exact hn0 (by simpa only [hz, Nat.mul_zero] using hnm)

  have hp1 : p.factorization p = 1 := by
    first
    | simpa [hpp.factorization]
    | simpa [Nat.factorization_prime hpp]
    | exact?
  have haf : a.factorization p = n.factorization p := by
    change (p ^ n.factorization p).factorization p = n.factorization p
    first
    | simpa [Nat.factorization_pow, Finsupp.smul_apply, hp1, nsmul_eq_mul]
    | simpa [Nat.factorization_pow, Finsupp.smul_apply, hp1, Nat.nsmul_eq_mul]
    | rw [Nat.factorization_pow, Finsupp.smul_apply, hp1]
      first
      | exact Nat.mul_one _
      | exact Nat.one_mul _
      | simp

  have hmf : m.factorization p = 0 := by
    have h : n.factorization p = a.factorization p + m.factorization p := calc
      n.factorization p = (a * m).factorization p :=
        congrArg (fun x : ℕ => x.factorization p) hnm
      _ = _ := by rw [Nat.factorization_mul ha0 hm, Finsupp.add_apply]
    rw [haf] at h
    omega
  have hpm : ¬ p ∣ m := by
    intro hd
    have hmem : p ∈ m.primeFactors := by
      apply Nat.mem_primeFactors.mpr
      tauto
    rw [← hsupp m] at hmem
    exact (Finsupp.mem_support_iff.mp hmem) hmf

  have hpa : p ∣ a := by
    have hf : n.factorization p ≠ 0 := by
      rw [← hsupp n] at hp
      exact Finsupp.mem_support_iff.mp hp
    have hk : n.factorization p = (n.factorization p - 1) + 1 := by omega
    change p ∣ p ^ n.factorization p
    rw [hk, pow_succ]
    exact ⟨p ^ (n.factorization p - 1), Nat.mul_comm _ _⟩
  have hac (x : ℕ) (hx : ¬ p ∣ x) : Nat.Coprime a x := by
    have hc : Nat.Coprime p x := hpp.coprime_iff_not_dvd.mpr hx
    change Nat.Coprime (p ^ n.factorization p) x
    first
    | exact hc.pow_left _
    | exact hc.pow_left
    | exact?

  have hproper (d : ℕ) :
      d ∈ Erdos1052.properUnitaryDivisors n ↔
        d ∣ n ∧ d ≠ n ∧ Nat.Coprime d (n / d) := by
    have hlt (hd : d ∣ n) : d < n ↔ d ≠ n :=
      ⟨Nat.ne_of_lt, lt_of_le_of_ne (Nat.le_of_dvd hn.2 hd)⟩
    have hne : n ≠ d ↔ d ≠ n :=
      ⟨fun h e => h e.symm, fun h e => h e.symm⟩
    unfold Erdos1052.properUnitaryDivisors
    try unfold Erdos1052.unitaryDivisors
    by_cases hd : d ∣ n
    · have hd0 : d ≠ 0 := by
        intro hz
        obtain ⟨k, hk⟩ := hd
        apply hn0
        simpa only [hz, Nat.zero_mul] using hk
      have hd1 : 1 ≤ d := by omega
      simp [Nat.mem_properDivisors, Nat.mem_divisors, hd, hn0, hlt hd, hne, hd1,
        Nat.Coprime, Nat.gcd_comm (n / d) d] <;> tauto
    · simp [Nat.mem_properDivisors, Nat.mem_divisors, hd, hn0] <;> tauto

  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    intro h
    exact ((hproper n).mp h).2.1 rfl
  have hself : Nat.Coprime n (n / n) := by
    simp [Nat.div_self hn.2]
  have hsplit :
      n.divisors.filter (fun d => Nat.Coprime d (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, hproper]
    by_cases h : d = n
    · subst d
      simp [hn0, hself] <;> exact hself
    · simp [h, hn0]

  have hproperSum : (Erdos1052.properUnitaryDivisors n).sum (fun d => d) = n :=
    hn.1
  have hsum :
      (n.divisors.filter (fun d => Nat.Coprime d (n / d))).sum (fun d => d) =
        2 * n := by
    rw [hsplit, Finset.sum_insert hnot, hproperSum, two_mul]
  change a + 1 ∣ 2 * n
  rw [← hsum]
  have hd := L1_aux1 p a m hpp ha hm hpa hpm hac
  rw [hnm]
  exact hd

theorem L2 : ∀ (p q : ℕ), p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → q ∣ p + 1 → q < p := by
  intro p q hp hp2 hq hq2 hd
  have hnp : ¬ 2 ∣ p := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hnq : ¬ q ∣ 2 := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hmod : p % 2 ≠ 0 := by
    intro h
    exact hnp (Nat.dvd_iff_mod_eq_zero.mpr h)
  have heven : (p + 1) % 2 = 0 := by omega
  have heq : p + 1 = 2 * ((p + 1) / 2) := by omega
  rw [heq] at hd
  have hhalf : q ∣ (p + 1) / 2 := (hq.dvd_mul.mp hd).resolve_left hnq
  have hpge : 2 ≤ p := hp.two_le
  have hpos : 0 < (p + 1) / 2 := by omega
  have hlt : (p + 1) / 2 < p := by omega
  exact lt_of_le_of_lt (Nat.le_of_dvd hpos hhalf) hlt

theorem L3 : ∀ (m : ℕ), m ≠ 0 → (∀ q ∈ m.primeFactors, q = 2) → ∃ c : ℕ, m = 2 ^ c := by
  intro m hm h
  have hprod : m = m.primeFactors.prod (fun q => q ^ m.factorization q) :=
    Nat.prod_primeFactors_pow_factorization hm
  by_cases h2 : 2 ∈ m.primeFactors
  · have hs : m.primeFactors = {2} := by
      apply Finset.ext
      intro q
      rw [Finset.mem_singleton]
      constructor
      · exact h q
      · rintro rfl
        exact h2
    exact ⟨m.factorization 2, by simpa [hs] using hprod⟩
  · have hs : m.primeFactors = ∅ := by
      apply Finset.ext
      intro q
      constructor
      · intro hq
        have hq2 : q = 2 := h q hq
        subst q
        exact (h2 hq).elim
      · intro hq
        simp at hq
    exact ⟨0, by simpa [hs] using hprod⟩

theorem L4 : ∀ (n p : ℕ), Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c := by
  intro n p hn hp hp2 hmin hfac
  have hd : p + 1 ∣ 2 * n := by
    simpa only [hfac, pow_one] using L1 n p hn hp
  apply L3 (p + 1) (Nat.succ_ne_zero p)
  intro q hq
  by_contra hq2
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ p + 1 := (Nat.mem_primeFactors.mp hq).2.1
  have hq_not_dvd_two : ¬ q ∣ 2 := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)
  have hqdn : q ∣ n :=
    (hqp.dvd_mul.mp (dvd_trans hqd hd)).resolve_left hq_not_dvd_two
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, hqdn, hn.2.ne'⟩
  exact (not_lt_of_ge (hmin q hqn hq2))
    (L2 p q (Nat.prime_of_mem_primeFactors hp) hp2 hqp hq2 hqd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  exact L4 n p hn hp hp2 hmin hfac
