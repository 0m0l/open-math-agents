import OMAStatements.S_oeis_a231570

/-!
Separate the relaxed Carmichael condition into three disjoint classes beyond
the ordinary Carmichael numbers. The arithmetic characterization is proved
here: all n are odd, every prime p|n satisfies p-1|3(n-1), and only 3 may
repeat (with exponent at most 2). Distinct-prime semiprimes are exactly
p(3p-2) with p and 3p-2 prime; none is Carmichael. The remaining classes
are numbers divisible by 9 and squarefree nonsemiprimes with a prime factor
violating Korselt's criterion. Normalize the three counts by the ordinary
Carmichael count. Finite limits, with the third positive, suffice for the
desired nontrivial density, whose value is the reciprocal of one plus the
sum of those limits.
-/
namespace OMA.R_oeis_a231570_R1
open OMA.S_oeis_a231570
open Filter
open scoped Topology

open ArithmeticFunction
private theorem lam_eq {n : ℕ} (hn : n≠0) : lam n = carmichael n :=
  (carmichael_eq_exponent hn).symm

private theorem carmichael_iff (n : ℕ) :
    IsCarmichael n ↔ 1<n ∧ ¬n.Prime ∧ lam n ∣ n-1 := by
  constructor
  · rintro ⟨hn,hp,h⟩
    letI : NeZero n := ⟨by omega⟩
    refine ⟨hn,hp,?_⟩
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro u
    apply Units.ext
    have hu := h u.val.val (ZMod.val_coe_unit_coprime u)
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ n).mpr hu
    push_cast at hcast
    simpa [ZMod.natCast_zmod_val] using hcast
  · rintro ⟨hn,hp,h⟩
    refine ⟨hn,hp,?_⟩
    intro b hb
    let u := ZMod.unitOfCoprime b hb
    have hpow := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp h) u
    have hv := congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) hpow
    simp [u] at hv
    exact (ZMod.natCast_eq_natCast_iff _ _ n).mp (by simpa using hv)

private theorem carmi_inseq {n : ℕ} (h : IsCarmichael n) : InSeq n := by
  obtain ⟨hn,hp,hd⟩ := (carmichael_iff n).mp h
  exact ⟨hn,hp,by rw [show 3*n-3=3*(n-1) by omega]; exact dvd_mul_of_dvd_right hd _⟩

private theorem lam_prime (p : ℕ) (hp : p.Prime) : lam p=p-1 := by
  rw [lam_eq hp.ne_zero]
  by_cases h : p=2
  · subst p
    simpa using (carmichael_two_pow_of_le_two (n:=1) (by decide))
  · have hl := carmichael_pow_of_prime_ne_two 1 hp h
    simpa [Nat.totient_prime hp] using hl

private theorem lam_dvd_of_dvd {a b : ℕ} (hb : b≠0) (h : a∣b) : lam a ∣ lam b := by
  rw [lam_eq (ne_zero_of_dvd_ne_zero hb h),lam_eq hb]
  exact carmichael_dvd h

private theorem prime_minus_one_dvd {n p : ℕ} (hn : n≠0) (hp : p.Prime) (hd : p∣n) :
    p-1 ∣ lam n := by
  rw [←lam_prime p hp]
  exact lam_dvd_of_dvd hn hd

private theorem even_lam {n : ℕ} (hn : 2<n) : 2 ∣ lam n := by
  letI : NeZero n := ⟨by omega⟩
  have hnt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  letI := hnt
  have h := Monoid.order_dvd_exponent (-1 : (ZMod n)ˣ)
  rw [←orderOf_units,Units.coe_neg_one,orderOf_neg_one,ringChar.eq (ZMod n) n,if_neg (by omega : n≠2)] at h
  exact h

private theorem inseq_odd {n : ℕ} (h : InSeq n) : Odd n := by
  obtain ⟨hn,hp,hd⟩ := h
  have hn2 : 2<n := by
    by_contra! hh
    have h2 : n=2 := by omega
    exact hp (by rw [h2]; exact Nat.prime_two)
  have h2 := (even_lam hn2).trans hd
  obtain ⟨k,hk⟩ := h2
  exact Nat.odd_iff.mpr (by omega)


private theorem repeated_prime {n p : ℕ} (hs : InSeq n) (hp : p.Prime) (hd : p^2∣n) : p=3 := by
  have hn := hs.1
  have hn0 : n≠0 := by omega
  have hodd := inseq_odd hs
  have hp2 : p≠2 := by
    intro he
    have h2 : 2∣n := by rw [←he]; exact (dvd_pow_self _ (by decide : 2≠0)).trans hd
    exact hodd.not_two_dvd_nat h2
  have hlam : lam (p^2)=p*(p-1) := by
    rw [lam_eq (pow_ne_zero _ hp.ne_zero),carmichael_pow_of_prime_ne_two 2 hp hp2,Nat.totient_prime_pow hp (by decide)]
    norm_num
  have hplam : p∣lam n := (dvd_mul_right p (p-1)).trans (hlam ▸ lam_dvd_of_dvd hn0 hd)
  have hpd := hplam.trans hs.2.2
  have hpn : p∣n := (dvd_pow_self _ (by decide : 2≠0)).trans hd
  have h3n : p∣3*n := dvd_mul_of_dvd_right hpn _
  have h3 := Nat.dvd_sub h3n hpd
  rw [show 3*n-(3*n-3)=3 by omega] at h3
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3

private theorem no_27 {n : ℕ} (hs : InSeq n) : ¬27∣n := by
  intro h
  have hn := hs.1
  have hlam27 : lam 27=18 := by
    rw [show 27=3^3 by decide,lam_eq (by decide),carmichael_pow_of_prime_ne_two 3 Nat.prime_three (by decide)]
    decide
  have h9 : 9∣lam n := (show 9∣18 by decide).trans (hlam27 ▸ lam_dvd_of_dvd (by omega : n≠0) h)
  have hd : 9∣3*n-3 := h9.trans hs.2.2
  have h9n : 9∣3*n := dvd_mul_of_dvd_right ((show 9∣27 by decide).trans h) _
  have hh := Nat.dvd_sub h9n hd
  rw [show 3*n-(3*n-3)=3 by omega] at hh
  norm_num at hh


private theorem inseq_criterion (n : ℕ) :
    InSeq n ↔ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → p^2∣n → p=3) ∧ ¬27∣n := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,inseq_odd h,?_,fun _ hp hd => repeated_prime h hp hd,no_27 h⟩
    intro p hp hd
    exact (prime_minus_one_dvd (by have := h.1; omega) hp hd).trans h.2.2
  · rintro ⟨hn,hp,ho,hd,hrep,h27⟩
    refine ⟨hn,hp,?_⟩
    letI : NeZero n := ⟨by omega⟩
    rw [lam_eq (by omega),carmichael_factorization n,Finset.lcm_dvd_iff]
    intro p hp'
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp'
    have hep : 0<n.factorization p := hprime.factorization_pos_of_dvd (by omega) hdiv
    have hp2 : p≠2 := by intro he; exact ho.not_two_dvd_nat (he ▸ hdiv)
    by_cases he : n.factorization p=1
    · rw [he,pow_one,←lam_eq hprime.ne_zero,lam_prime _ hprime]
      exact hd p hprime hdiv
    · have hd2 := (hprime.pow_dvd_iff_le_factorization (by omega : n≠0)).mpr
          (show 2≤n.factorization p by omega)
      have h3 : p=3 := hrep p hprime hd2
      subst p
      have he2 : n.factorization 3=2 := by
        by_contra! hne
        have h3le : 3≤n.factorization 3 := by omega
        exact h27 ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr h3le)
      rw [he2,carmichael_pow_of_prime_ne_two 2 Nat.prime_three (by decide)]
      change 6∣3*n-3
      obtain ⟨k,hk⟩ := ho
      refine ⟨k,?_⟩
      omega

private theorem reduce_factor (p q : ℕ) (hp : 1≤p) (hq : 1≤q) :
    p-1∣3*(p*q)-3 ↔ p-1∣3*(q-1) := by
  have he : 3*(p*q)-3=3*(q-1)+(p-1)*(3*q) := by
    have hprod : p*q=(p-1)*q+q := by
      calc
        p*q = (p-1+1)*q := by rw [Nat.sub_add_cancel hp]
        _ = _ := by ring
    have hbig : 3*(p*q)=(p-1)*(3*q)+3*q := by rw [hprod]; ring
    omega
  rw [he,← Nat.dvd_add_iff_left (dvd_mul_right _ _)]

private theorem semiprime_inseq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p<q) :
    InSeq (p*q) ↔ q=3*p-2 := by
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun h => (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hl : lam (p*q)=Nat.lcm (p-1) (q-1) := by
    rw [lam_eq (mul_ne_zero hp.ne_zero hq.ne_zero),carmichael_mul hcop,
      ←lam_eq hp.ne_zero,←lam_eq hq.ne_zero,lam_prime p hp,lam_prime q hq]
  have hcomp : ¬(p*q).Prime := by
    intro h
    have hh := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_right p q)
    nlinarith
  have hbig : 1<p*q := by nlinarith
  constructor
  · intro h
    have h1 := (Nat.dvd_lcm_left (p-1) (q-1)).trans (hl ▸ h.2.2)
    have h2 := (Nat.dvd_lcm_right (p-1) (q-1)).trans (hl ▸ h.2.2)
    have h1' := (reduce_factor p q (by omega) (by omega)).mp h1
    rw [mul_comm p q] at h2
    obtain ⟨r,hr⟩ := (reduce_factor q p (by omega) (by omega)).mp h2
    have hr0 : 0<r := by
      by_contra! hc
      have hrz : r=0 := by omega
      simp [hrz] at hr
      omega
    have hr3 : r<3 := by
      by_contra! hc
      have hle := Nat.mul_le_mul_left (q-1) hc
      omega
    interval_cases r
    · norm_num at hr
      omega
    · obtain ⟨s,hs⟩ := h1'
      have hmul : (p-1)*(2*s) = (p-1)*9 := by
        nlinarith [congrArg (fun z : ℕ => 2*z) hs,congrArg (fun z : ℕ => 3*z) hr]
      have hh := Nat.eq_of_mul_eq_mul_left (show 0<p-1 by omega) hmul
      omega
  · intro he
    refine ⟨hbig,hcomp,?_⟩
    rw [hl,Nat.lcm_dvd_iff]
    constructor
    · apply (reduce_factor p q (by omega) (by omega)).mpr
      refine ⟨9,?_⟩
      omega
    · rw [mul_comm p q]
      apply (reduce_factor q p (by omega) (by omega)).mpr
      exact ⟨1,by omega⟩

private theorem semiprime_not_carmichael (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p<q) :
    ¬ IsCarmichael (p*q) := by
  intro h
  have hd := (carmichael_iff _).mp h
  have hq1 := hq.one_lt
  have hp1 := hp.one_lt
  have hdiv := (prime_minus_one_dvd (mul_ne_zero hp.ne_zero hq.ne_zero) hq (dvd_mul_left q p)).trans hd.2.2
  have he : p*q-1=p-1+(q-1)*p := by
    have hprod : p*q=(q-1)*p+p := by
      calc
        p*q = (q-1+1)*p := by rw [Nat.sub_add_cancel (by omega : 1≤q),mul_comm]
        _ = _ := by ring
    omega
  rw [he,←Nat.dvd_add_iff_left (dvd_mul_right _ _)] at hdiv
  exact (not_le_of_gt (show p-1<q-1 by omega)) (Nat.le_of_dvd (by omega) hdiv)


private theorem nine_not_carmichael {n : ℕ} (hn : 1<n) (h9 : 9∣n) : ¬ IsCarmichael n := by
  intro h
  have hl : lam 9=6 := by
    rw [show 9=3^2 by decide,lam_eq (by decide),carmichael_pow_of_prime_ne_two 2 Nat.prime_three (by decide)]
    decide
  have h3l : 3∣lam n := (show 3∣6 by decide).trans (hl ▸ lam_dvd_of_dvd (by omega : n≠0) h9)
  have h3d := h3l.trans ((carmichael_iff n).mp h).2.2
  have h3n : 3∣n := (show 3∣9 by decide).trans h9
  have hh := Nat.dvd_sub h3n h3d
  rw [show n-(n-1)=1 by omega] at hh
  norm_num at hh

private theorem carmi_criterion (n : ℕ) :
    IsCarmichael n ↔ 1<n ∧ ¬n.Prime ∧
      (∀ p : ℕ, p.Prime → ¬p^2∣n) ∧
      ∀ p : ℕ, p.Prime → p∣n → p-1∣n-1 := by
  constructor
  · intro h
    obtain ⟨hn,hp,hl⟩ := (carmichael_iff n).mp h
    refine ⟨hn,hp,?_,?_⟩
    · intro p hp' hdiv
      have h3 := repeated_prime (carmi_inseq h) hp' hdiv
      subst p
      exact nine_not_carmichael hn hdiv h
    · intro p hp' hdiv
      exact (prime_minus_one_dvd (by omega) hp' hdiv).trans hl
  · rintro ⟨hn,hp,hsq,hpdiv⟩
    apply (carmichael_iff n).mpr
    refine ⟨hn,hp,?_⟩
    letI : NeZero n := ⟨by omega⟩
    rw [lam_eq (by omega),carmichael_factorization n,Finset.lcm_dvd_iff]
    intro p hp'
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp'
    have hpos := hprime.factorization_pos_of_dvd (by omega : n≠0) hdiv
    have he : n.factorization p=1 := by
      by_contra! hne
      exact hsq p hprime ((hprime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
    rw [he,pow_one,←lam_eq hprime.ne_zero,lam_prime _ hprime]
    exact hpdiv p hprime hdiv

private theorem semiprime_squarefree (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p<q) :
    ∀ r : ℕ, r.Prime → ¬r^2 ∣ p*q := by
  intro r hr hd
  have hrd : r∣p*q := (dvd_pow_self _ (by decide : 2≠0)).trans hd
  rcases hr.dvd_mul.mp hrd with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
    subst r
    rw [pow_two] at hd
    have hpq := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
  · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    subst r
    rw [pow_two,mul_comm p q] at hd
    have hqp := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
    exact (ne_of_gt hlt) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)

set_option maxRecDepth 4096 in
private theorem carmi561 : IsCarmichael 561 := by
  have h : lam 561=80 := by
    rw [show 561=3*(11*17) by decide,lam_eq (by decide),carmichael_mul (by decide),
      carmichael_mul (by decide),←lam_eq (by decide : 3≠0),←lam_eq (by decide : 11≠0),
      ←lam_eq (by decide : 17≠0),lam_prime 3 (by decide),lam_prime 11 (by decide),lam_prime 17 (by decide)]
    decide
  apply (carmichael_iff 561).mpr
  rw [h]
  decide


private theorem partition_count (x : ℕ) :
    ({n : ℕ | n ≤ x ∧ InSeq n}).ncard =
    ({n : ℕ | n ≤ x ∧ IsCarmichael n}).ncard + ({n : ℕ | n ≤ x ∧ (∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2))}).ncard +
    ({n : ℕ | n ≤ x ∧ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → p^2∣n → p=3) ∧ ¬27∣n ∧ 9∣n}).ncard + ({n : ℕ | n ≤ x ∧ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → ¬p^2∣n) ∧
      (∃ p : ℕ, p.Prime ∧ p∣n ∧ ¬p-1∣n-1) ∧ ¬(∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2))}).ncard := by
  classical
  let C := {n : ℕ | n ≤ x ∧ IsCarmichael n}
  let S := {n : ℕ | n ≤ x ∧ (∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2))}
  let R := {n : ℕ | n ≤ x ∧ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → p^2∣n → p=3) ∧ ¬27∣n ∧ 9∣n}
  let T := {n : ℕ | n ≤ x ∧ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → ¬p^2∣n) ∧
      (∃ p : ℕ, p.Prime ∧ p∣n ∧ ¬p-1∣n-1) ∧ ¬(∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2))}
  let B := {n : ℕ | n ≤ x ∧ InSeq n}
  change B.ncard = C.ncard+S.ncard+R.ncard+T.ncard
  have hCS : Disjoint C S := by
    rw [Set.disjoint_left]
    rintro n ⟨hn,hc⟩ ⟨_,p,hp,hq,rfl⟩
    have hlt : p<3*p-2 := by have := hp.two_le; omega
    exact semiprime_not_carmichael p (3*p-2) hp hq hlt hc
  have hCR : Disjoint C R := by
    rw [Set.disjoint_left]
    rintro n ⟨hn,hc⟩ ⟨_,hgt,_,_,_,_,_,h9⟩
    exact nine_not_carmichael hgt h9 hc
  have hCT : Disjoint C T := by
    rw [Set.disjoint_left]
    rintro n ⟨hn,hc⟩ ⟨_,_,_,_,_,_,⟨p,hp,hd,hbad⟩,_⟩
    exact hbad (((carmi_criterion n).mp hc).2.2.2 p hp hd)
  have hSR : Disjoint S R := by
    rw [Set.disjoint_left]
    rintro n ⟨_,p,hp,hq,rfl⟩ ⟨_,_,_,_,_,_,_,h9⟩
    have hlt : p<3*p-2 := by have := hp.two_le; omega
    exact semiprime_squarefree p (3*p-2) hp hq hlt 3 Nat.prime_three h9
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro n ⟨_,hs⟩ ⟨_,_,_,_,_,_,_,hnt⟩
    exact hnt hs
  have hRT : Disjoint R T := by
    rw [Set.disjoint_left]
    rintro n ⟨_,_,_,_,_,_,_,h9⟩ ⟨_,_,_,_,_,hsq,_,_⟩
    exact hsq 3 Nat.prime_three h9
  have he : B = ((C∪S)∪R)∪T := by
    ext n
    constructor
    · rintro ⟨hn,hb⟩
      by_cases hc : IsCarmichael n
      · exact Or.inl (Or.inl (Or.inl ⟨hn,hc⟩))
      by_cases hs : ∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2)
      · exact Or.inl (Or.inl (Or.inr ⟨hn,hs⟩))
      obtain ⟨hgt,hp,ho,hdiv,hrep,h27⟩ := (inseq_criterion n).mp hb
      by_cases h9 : 9∣n
      · exact Or.inl (Or.inr ⟨hn,hgt,hp,ho,hdiv,hrep,h27,h9⟩)
      · have hsq : ∀ p : ℕ, p.Prime → ¬p^2∣n := by
          intro p hp hd
          have he := hrep p hp hd
          subst p
          exact h9 hd
        have hbad : ∃ p : ℕ, p.Prime ∧ p∣n ∧ ¬p-1∣n-1 := by
          by_contra! hn'
          exact hc ((carmi_criterion n).mpr ⟨hgt,hp,hsq,hn'⟩)
        exact Or.inr ⟨hn,hgt,hp,ho,hdiv,hsq,hbad,hs⟩
    · rintro (((hc|hs)|hr)|ht)
      · exact ⟨hc.1,carmi_inseq hc.2⟩
      · obtain ⟨hn,p,hp,hq,rfl⟩ := hs
        have hlt : p<3*p-2 := by have := hp.two_le; omega
        exact ⟨hn,(semiprime_inseq p (3*p-2) hp hq hlt).mpr rfl⟩
      · obtain ⟨hn,hgt,hp,ho,hd,hrep,h27,h9⟩ := hr
        exact ⟨hn,(inseq_criterion n).mpr ⟨hgt,hp,ho,hd,hrep,h27⟩⟩
      · obtain ⟨hn,hgt,hp,ho,hd,hsq,_,_⟩ := ht
        refine ⟨hn,(inseq_criterion n).mpr ⟨hgt,hp,ho,hd,?_,?_⟩⟩
        · intro p hp hdiv
          exact (hsq p hp hdiv).elim
        · intro h27
          exact hsq 3 Nat.prime_three ((show 9∣27 by decide).trans h27)
  have hfC : C.Finite := (Set.finite_Iic x).subset (fun _ h => h.1)
  have hfS : S.Finite := (Set.finite_Iic x).subset (fun _ h => h.1)
  have hfR : R.Finite := (Set.finite_Iic x).subset (fun _ h => h.1)
  have hfT : T.Finite := (Set.finite_Iic x).subset (fun _ h => h.1)
  have hd1 : Disjoint (C∪S) R := Set.disjoint_union_left.mpr ⟨hCR,hSR⟩
  have hd2 : Disjoint ((C∪S)∪R) T := Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_left.mpr ⟨hCT,hST⟩,hRT⟩
  rw [he,Set.ncard_union_eq hd2 ((hfC.union hfS).union hfR) hfT,
    Set.ncard_union_eq hd1 (hfC.union hfS) hfR,Set.ncard_union_eq hCS hfC hfS]

def H1 : Prop :=
  ∃ a : ℝ, 0≤a ∧ Tendsto
    (fun x : ℕ => (({n : ℕ | n ≤ x ∧ (∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2))}).ncard : ℝ) / (({n : ℕ | n ≤ x ∧ IsCarmichael n}).ncard : ℝ))
    atTop (nhds a)

def H2 : Prop :=
  ∃ a : ℝ, 0≤a ∧ Tendsto
    (fun x : ℕ => (({n : ℕ | n ≤ x ∧ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → p^2∣n → p=3) ∧ ¬27∣n ∧ 9∣n}).ncard : ℝ) / (({n : ℕ | n ≤ x ∧ IsCarmichael n}).ncard : ℝ))
    atTop (nhds a)

def H3 : Prop :=
  ∃ a : ℝ, 0<a ∧ Tendsto
    (fun x : ℕ => (({n : ℕ | n ≤ x ∧ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → ¬p^2∣n) ∧
      (∃ p : ℕ, p.Prime ∧ p∣n ∧ ¬p-1∣n-1) ∧ ¬(∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2))}).ncard : ℝ) / (({n : ℕ | n ≤ x ∧ IsCarmichael n}).ncard : ℝ))
    atTop (nhds a)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a231570.main := by
  intro h1 h2 h3
  obtain ⟨s,hs,hsl⟩ := h1
  obtain ⟨r,hr,hrl⟩ := h2
  obtain ⟨t,ht,htl⟩ := h3
  let C (x : ℕ) : ℝ := (({n : ℕ | n ≤ x ∧ IsCarmichael n}).ncard : ℝ)
  let S (x : ℕ) : ℝ := (({n : ℕ | n ≤ x ∧ (∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2))}).ncard : ℝ)
  let R (x : ℕ) : ℝ := (({n : ℕ | n ≤ x ∧ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → p^2∣n → p=3) ∧ ¬27∣n ∧ 9∣n}).ncard : ℝ)
  let T (x : ℕ) : ℝ := (({n : ℕ | n ≤ x ∧ 1<n ∧ ¬n.Prime ∧ Odd n ∧
      (∀ p : ℕ, p.Prime → p∣n → p-1∣3*n-3) ∧
      (∀ p : ℕ, p.Prime → ¬p^2∣n) ∧
      (∃ p : ℕ, p.Prime ∧ p∣n ∧ ¬p-1∣n-1) ∧ ¬(∃ p : ℕ, p.Prime ∧ (3*p-2).Prime ∧ n=p*(3*p-2))}).ncard : ℝ)
  let B (x : ℕ) : ℝ := (({n : ℕ | n ≤ x ∧ InSeq n}).ncard : ℝ)
  change Tendsto (fun x => S x / C x) atTop (nhds s) at hsl
  change Tendsto (fun x => R x / C x) atTop (nhds r) at hrl
  change Tendsto (fun x => T x / C x) atTop (nhds t) at htl
  have hpart (x : ℕ) : B x = C x + S x + R x + T x := by
    dsimp [C,S,R,T,B]
    exact_mod_cast partition_count x
  have hC (x : ℕ) (hx : 561 ≤ x) : 0 < C x := by
    have hmem : (561:ℕ) ∈ {n : ℕ | n ≤ x ∧ IsCarmichael n} := ⟨hx,carmi561⟩
    have hle : ({561} : Set ℕ).ncard ≤ ({n : ℕ | n ≤ x ∧ IsCarmichael n}).ncard :=
      Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hmem) ((Set.finite_Iic x).subset (fun _ h => h.1))
    simp at hle
    dsimp [C]
    exact_mod_cast (show 0 < ({n : ℕ | n ≤ x ∧ IsCarmichael n}).ncard by omega)
  let a := 1+s+r+t
  have ha : 1 < a := by dsimp [a]; linarith
  refine ⟨1/a,div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr ha,?_⟩
  have hsum : Tendsto (fun x => 1+S x/C x+R x/C x+T x/C x) atTop (nhds a) :=
    ((tendsto_const_nhds.add hsl).add hrl).add htl
  have hlim : Tendsto (fun x => 1/(1+S x/C x+R x/C x+T x/C x)) atTop (nhds (1/a)) :=
    tendsto_const_nhds.div hsum (by linarith : a ≠ 0)
  change Tendsto (fun x => C x / B x) atTop (nhds (1/a))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (561:ℕ)] with x hx
  have hc := hC x hx
  have hb : B x ≠ 0 := by
    have hs' : 0 ≤ S x := by positivity
    have hr' : 0 ≤ R x := by positivity
    have ht' : 0 ≤ T x := by positivity
    rw [hpart]
    linarith
  have heq : 1+S x/C x+R x/C x+T x/C x = B x/C x := by
    rw [hpart]
    field_simp [hc.ne']
  rw [heq]
  field_simp [hc.ne',hb]

end OMA.R_oeis_a231570_R1
