import OMAReductions.R_oeis_a392732_R2

/-!
# Primality below the 6n-12 threshold for triangular powers

OEIS A392732 (ii), https://oeis.org/A392732. Parent reduction R2 by
@balacccpbule-ux supplies tri_no_collision and tail_period. The pair and
local order arguments extend my R2.H1.R1 and R2.H3.R1 (receipts 98288,
98263). Here we use minimality, a half-period bound for mixed moduli,
a separate odd prime power construction and the mod 8 restriction.

small_prime and eventual_prime are independent of both remaining goals.
-/

namespace OMA.R_oeis_a392732_R2_H2_R1

open ArithmeticFunction Filter OMA.S_oeis_a392732
lemma build_pair (m N x y L : ℕ) (hn : 128 ≤ N) (hm : m < 6*N)
    (hx : 0 < x) (hl : 4*x + N ≤ 4*y) (hu : x+y+1 ≤ 2*N)
    (ho : Odd (x+y)) (hd : 2 * L ∣ x*y) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ N ∧ m < 2^(i*(i-1)/2) ∧
      L ∣ j*(j-1)/2 - i*(i-1)/2 := by
  obtain ⟨r, hr⟩ := ho
  let i := (y+1-x)/2
  let j := i+x
  have hij : j+i-1 = y := by dsimp [j,i]; omega
  have hi : N ≤ 8*i := by dsimp [i]; omega
  have hle : j ≤ N := by dsimp [j,i]; omega
  have hij' : i < j := by dsimp [j]; omega
  refine ⟨i, j, by omega, hij', hle, ?_, ?_⟩
  · have hbig := Nat.mul_le_mul_left i (show 6 ≤ i-1 by omega)
    have hpow : i < 2^i := Nat.lt_two_pow_self
    have hle' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i+6 ≤ i*(i-1)/2 by omega)
    rw [pow_add] at hle'
    norm_num at hle'
    omega
  · have he : j*(j-1) = i*(i-1) + x*y := by
      rw [← hij]
      zify [show 1 ≤ i by omega, show 1 ≤ j by omega, show 1 ≤ j+i by omega]
      dsimp [j]
      ring
    have hi2 := Nat.div_mul_cancel (Nat.even_mul_pred_self i).two_dvd
    have hj2 := Nat.div_mul_cancel (Nat.even_mul_pred_self j).two_dvd
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rwa [show 2*(j*(j-1)/2 - i*(i-1)/2) = x*y by omega]


/-- Split a period P*d into its dyadic and odd parts. Assign the odd
factor to the shifted sum for large d and to the gap otherwise. -/
lemma make_collision (m n P d : ℕ) (hn : 128 ≤ n) (hm : m < 6*n)
    (hp : 0 < P) (hd : Odd d) (hpd : P*d+6 ≤ 3*n) (hs : P+1 ≤ n)
    (hodd : 2*d+6 ≤ 3*n) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ m < 2^(i*(i-1)/2) ∧
      P*d ∣ j*(j-1)/2 - i*(i-1)/2 := by
  obtain ⟨r,hr⟩ := hd
  by_cases hh : n < 2*d
  · have ht : P < 8 := by
      by_contra! hu
      have := Nat.mul_le_mul_right d hu
      omega
    have hsum : 2*P+d+1 ≤ 2*n := by omega
    refine build_pair m n (2*P) d (P*d) hn (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [Nat.odd_iff]; omega
    · rw [mul_assoc]
  by_cases hl : n ≤ 4*P
  · have ht : d < 16 := by
      by_contra! hu
      have := Nat.mul_le_mul_left P hu
      omega
    have hsum : d+2*P+1 ≤ 2*n := by
      by_cases h2 : 5*P ≤ 4*n
      · omega
      have hsmall : d < 5 := by
        by_contra! hh'
        have := Nat.mul_le_mul_left P hh'
        omega
      by_cases h3 : P+2 ≤ n
      · omega
      have ht' : d < 3 := by
        by_contra! hh'
        have := Nat.mul_le_mul_left P hh'
        omega
      omega
    refine build_pair m n d (2*P) (P*d) hn (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · rw [Nat.odd_iff]; omega
    · rw [mul_comm d _, mul_assoc]
  let y := (n - n % (2*P)) + 2*P
  have hy : 2*P ∣ y := dvd_add (Nat.dvd_sub_mod n) (dvd_refl _)
  have hy' : 2 ∣ y := (dvd_mul_right 2 P).trans hy
  have hrange : n < y ∧ y ≤ n+2*P := by
    have := Nat.mod_lt n (by omega : 0 < 2*P)
    dsimp [y]; omega
  refine build_pair m n d y (P*d) hn (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · rw [Nat.odd_iff]; omega
  · rw [← mul_assoc, mul_comm d _]
    exact Nat.mul_dvd_mul_right hy d

lemma unit_period (c : ℤ) (p e : ℕ) (hp : p.Prime) (hpc : ¬ (p : ℤ) ∣ c) :
    orderOf (c : ZMod (p^e)) ∣ carmichael (p^e) := by
  have hcop := ((Nat.prime_iff_prime_int.mp hp).irreducible.isCoprime_or_dvd c).resolve_right hpc
  have hunit : IsUnit (c : ZMod (p^e)) :=
    (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr
      (by exact_mod_cast (hcop.pow_left : IsCoprime ((p:ℤ)^e) c))
  obtain ⟨u, hu⟩ := hunit
  apply orderOf_dvd_of_pow_eq_one
  rw [← hu]
  exact congrArg (fun z : (ZMod (p^e))ˣ => (z : ZMod (p^e))) (pow_carmichael u)

lemma local_agreement (c : ℤ) (p e a b : ℕ) (hp : p.Prime) (hab : a ≤ b)
    (hsize : p^e < 2^a)
    (hd : (if (p : ℤ) ∣ c then 1 else orderOf (c : ZMod (p^e))) ∣ b-a) :
    (p:ℤ)^e ∣ c^b-c^a := by
  have he : e ≤ a := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left hp.two_le e
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
    omega
  split at hd
  next hpc =>
    have ht : (p:ℤ)^e ∣ c^a := (pow_dvd_pow_of_dvd hpc e).trans (pow_dvd_pow c he)
    exact dvd_sub (ht.trans (pow_dvd_pow c hab)) ht
  next hpc =>
    obtain ⟨q,hq⟩ := hd
    have hpow : (c : ZMod (p^e))^a = (c : ZMod (p^e))^b := by
      have hb : b = a + orderOf (c : ZMod (p^e))*q := by omega
      rw [hb, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
    have hh : (↑(p^e : ℕ) : ℤ) ∣ c^b-c^a := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      push_cast
      exact hpow
    simpa using hh

/-- At prime factors dividing the base, the powers eventually vanish.
The remaining prime powers contribute the actual multiplicative orders. -/
lemma period_data (m : ℕ) (hm : 0 < m) (c : ℤ) :
    ∃ f : ℕ → ℕ, (∀ p ∈ m.primeFactors, f p ∣ carmichael (p^m.factorization p)) ∧
      (∀ p ∈ m.primeFactors, f p = if (p : ℤ) ∣ c then 1 else
        orderOf (c : ZMod (p^m.factorization p))) ∧
      (∀ a b : ℕ, a ≤ b → m < 2^a → m.primeFactors.lcm f ∣ b-a →
        c^a ≡ c^b [ZMOD (m : ℤ)]) := by
  let f := fun p : ℕ => if (p : ℤ) ∣ c then 1 else orderOf (c : ZMod (p^m.factorization p))
  refine ⟨f, ?_, fun _ _ => rfl, ?_⟩
  · intro p hp
    dsimp [f]; split
    · exact one_dvd _
    · exact unit_period c p _ (Nat.prime_of_mem_primeFactors hp) (by assumption)
  intro a b hab hsize hd
  rw [Int.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpm
  by_cases he : e = 0
  · simp [he]
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p he).trans hpm, hm.ne'⟩
  have hu := (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)).trans_lt hsize
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  apply dvd_trans (pow_dvd_pow (p:ℤ) ((hp.pow_dvd_iff_le_factorization hm.ne').mp hpm))
  exact local_agreement c p _ a b hp hab hu ((Finset.dvd_lcm (f := f) hmem).trans hd)

lemma car_pos {m : ℕ} (hm : 0 < m) : 0 < carmichael m :=
  Nat.pos_of_dvd_of_pos (carmichael_dvd_totient m) (Nat.totient_pos.mpr hm)

lemma large_local (k p e : ℕ) (hk : 64 ≤ 2^k + 1) (hp : p.Prime)
    (he : 0 < e) (hlt : p^e < 4*2^k) (hd : 2^k ∣ carmichael (p^e)) :
    e = 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ p = j * 2^k + 1 := by
  by_cases h2 : p = 2
  · subst p
    by_cases hh : e ≤ 2
    · rw [carmichael_two_pow_of_le_two hh] at hd
      have hle := Nat.le_of_dvd (by positivity : 0 < 2^(e-1)) hd
      have hs := Nat.pow_le_pow_right (by decide : 0 < 2) (show e-1 ≤ 1 by omega)
      norm_num at hs
      omega
    · rw [carmichael_two_pow_of_ne_two (by omega : e ≠ 2)] at hd
      have hu := Nat.le_of_dvd (by positivity : 0 < 2^(e-2)) hd
      have hpow : (2:ℕ)^e = 4 * 2^(e-2) := by
        calc
          _ = (2:ℕ)^(2+(e-2)) := by rw [show 2+(e-2)=e by omega]
          _ = _ := by rw [pow_add]; rfl
      omega
  rw [carmichael_pow_of_prime_ne_two _ hp h2, Nat.totient_prime_pow hp he] at hd
  have hc := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two h2)).pow k (e-1)
  have hpd := hc.dvd_of_dvd_mul_left hd
  have hpl := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hpd
  have he1 : e = 1 := by
    by_contra! hne
    have hle := Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)
    have hs : 4*p ≤ p^2 := by nlinarith [show 4 ≤ p by omega]
    omega
  rw [he1, pow_one] at hlt
  obtain ⟨j, hj⟩ := hpd
  refine ⟨he1, j, ?_, ?_, ?_⟩
  · by_contra! heq
    rw [show j = 0 by omega, mul_zero] at hj
    omega
  · by_contra! heq
    have := Nat.mul_le_mul_left (2^k) (show 4 ≤ j by omega)
    omega
  · rw [mul_comm]; omega

lemma large_period (m n k : ℕ) (c : ℤ) (hm : 0 < m) (hn : 64 ≤ n)
    (hl : m < 6*n) (hs : n ≤ 2^k) (hmix : ¬ IsPrimePow m) (f : ℕ → ℕ)
    (hf : ∀ p ∈ m.primeFactors, f p ∣ carmichael (p^m.factorization p))
    (he : ∀ p ∈ m.primeFactors, f p = if (p : ℤ) ∣ c then 1 else
      orderOf (c : ZMod (p^m.factorization p)))
    (hd : 2^k ∣ m.primeFactors.lcm f) :
    ∃ p j : ℕ, p.Prime ∧ p ∣ m ∧ 1 ≤ j ∧ j ≤ 3 ∧ p = j*2^k+1 ∧
      0 < orderOf (c : ZMod p) ∧ 2^k ∣ orderOf (c : ZMod p) := by
  have hpos (p : ℕ) (hp : p ∈ m.primeFactors) : f p ≠ 0 :=
    (Nat.pos_of_dvd_of_pos (hf p hp)
      (car_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))).ne'
  have hkp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hs
    omega
  have hne : m.primeFactors.lcm f ≠ 0 := Finset.lcm_ne_zero_iff.mpr hpos
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hne, Finset.factorization_lcm hpos] at hd
  have hw : ∃ p ∈ m.primeFactors, k ≤ (f p).factorization 2 := by
    by_contra! h
    exact hd.not_gt ((Finset.sup_lt_iff hkp).mpr h)
  obtain ⟨p,hp,hk⟩ := hw
  have hpk := (Nat.prime_two.pow_dvd_iff_le_factorization (hpos p hp)).mpr hk
  obtain ⟨hpr,hpm,_⟩ := Nat.mem_primeFactors.mp hp
  have hlt : p^m.factorization p < 4*2^k := by
    by_contra! hh
    have heq := Nat.eq_of_dvd_of_lt_two_mul hm.ne' (Nat.ordProj_dvd m p) (by omega)
    exact hmix ((isPrimePow_nat_iff m).mpr
      ⟨p,_,hpr,hpr.factorization_pos_of_dvd hm.ne' hpm,heq.symm⟩)
  obtain ⟨he1,j,hj,hju,hej⟩ := large_local k p (m.factorization p) (by omega) hpr
    (hpr.factorization_pos_of_dvd hm.ne' hpm) (by omega) (hpk.trans (hf p hp))
  have hnp := hpos p hp
  rw [he p hp, he1, pow_one] at hpk hnp
  split at hpk
  · have := Nat.le_of_dvd (by decide : 0 < 1) hpk
    omega
  next hpc =>
    rw [if_neg hpc] at hnp
    exact ⟨p,j,hpr,hpm,hj,hju,hej,Nat.pos_of_ne_zero hnp,hpk⟩

lemma prime_separates (c : ℤ) (p k : ℕ) (ho : 0 < orderOf (c : ZMod p))
    (hd : 2^k ∣ orderOf (c : ZMod p)) : Separates c (2^k) p := by
  intro i hi j hj hne h
  obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  push_cast at he
  have hmod := Nat.ModEq.of_dvd hd ((orderOf_pos_iff.mp ho).pow_eq_pow_iff_modEq.mp he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact OMA.R_oeis_a392732_R2.tri_no_collision _ _ _ hi hlt hj' hmod
  · exact OMA.R_oeis_a392732_R2.tri_no_collision _ _ _ hj hgt hi' hmod.symm

lemma half_period (m : ℕ) (hm : 1 < m) (hmix : ¬ IsPrimePow m) :
    ∃ u : ℕ, 0 < u ∧ carmichael m ∣ u ∧ 2 ∣ u ∧ 2*u ≤ m := by
  obtain ⟨a,b,ha,hb,hcop,rfl⟩ : ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧ m = a*b := by
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have he := hp.factorization_pos_of_dvd (by omega : m ≠ 0) (Nat.minFac_dvd m)
    have heq := Nat.ordProj_mul_ordCompl_eq_self m p
    refine ⟨p^m.factorization p,m/p^m.factorization p,one_lt_pow₀ hp.one_lt he.ne',?_,
      (Nat.coprime_ordCompl hp (by omega : m ≠ 0)).pow_left _,heq.symm⟩
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hh|hh
    · rw [hh,mul_zero] at heq; omega
    rw [hh,mul_one] at heq
    exact hmix ((isPrimePow_nat_iff m).mpr ⟨p,_,hp,he,heq⟩)
  have ha' := Nat.totient_pos.mpr (by omega : 0 < a)
  have hb' := Nat.totient_pos.mpr (by omega : 0 < b)
  refine ⟨a.totient.lcm b.totient,Nat.lcm_pos ha' hb',?_,?_,?_⟩
  · rw [carmichael_mul hcop]
    exact Nat.lcm_dvd ((carmichael_dvd_totient a).trans (Nat.dvd_lcm_left _ _))
      ((carmichael_dvd_totient b).trans (Nat.dvd_lcm_right _ _))
  · by_cases h : 2 < a
    · exact (Nat.totient_even h).two_dvd.trans (Nat.dvd_lcm_left _ _)
    have h' : 2 < b := by
      by_contra! hh
      rw [show a = 2 by omega, show b = 2 by omega] at hcop
      contradiction
    exact (Nat.totient_even h').two_dvd.trans (Nat.dvd_lcm_right _ _)
  by_cases h : a = 2
  · subst a
    simpa [Nat.totient_prime Nat.prime_two] using Nat.mul_le_mul_left 2 (Nat.totient_le b)
  by_cases h' : b = 2
  · subst b
    simpa [Nat.totient_prime Nat.prime_two,mul_comm] using Nat.mul_le_mul_left 2 (Nat.totient_le a)
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b.totient ha')
    (Nat.dvd_gcd (Nat.totient_even (by omega : 2 < a)).two_dvd
      (Nat.totient_even (by omega : 2 < b)).two_dvd)
  apply (Nat.mul_le_mul_right _ hg).trans
  rw [Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (Nat.totient_le a) (Nat.totient_le b)

lemma mixed_factor (c : ℤ) (n m : ℕ) (hn : 128 ≤ n) (hm : 1 < m)
    (hl : m+12 ≤ 6*n) (hs : Separates c n m) (hmix : ¬ IsPrimePow m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ Separates c n p := by
  obtain ⟨u,hu,hcar,heven,hhalf⟩ := half_period m hm hmix
  obtain ⟨f,hf,he,hper⟩ := period_data m (by omega) c
  have hd : m.primeFactors.lcm f ∣ u := Finset.lcm_dvd fun p hp =>
    (hf p hp).trans ((carmichael_dvd (Nat.ordProj_dvd m p)).trans hcar)
  obtain ⟨k,d,hodd,heq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_of_dvd_of_pos hd hu).ne'
  rw [heq] at hd
  by_cases hh : n ≤ 2^k
  · obtain ⟨p,j,hp,hpm,_,_,_,ho,hk⟩ := large_period m n k c (by omega) (by omega)
      (by omega) hh hmix f hf he (by rw [heq]; exact dvd_mul_right _ _)
    refine ⟨p,hp,hpm,?_⟩
    intro i hi l hl'
    exact prime_separates c p k ho hk i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans hh⟩) l
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl').1,(Finset.mem_Icc.mp hl').2.trans hh⟩)
  have hpd := Nat.le_of_dvd hu hd
  have hb := Nat.le_of_dvd hu ((Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd
    heven ((dvd_mul_left d (2^k)).trans hd))
  obtain ⟨i,j,hi,hij,hj,hsize,hdiv⟩ :=
    make_collision m n (2^k) d hn (by omega) (by positivity) hodd (by omega) (by omega) (by omega)
  have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
  rw [heq] at hper
  exact (hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩)
    hij.ne (hper _ _ hle hsize hdiv)).elim

/-- Place the odd prime power q in the shifted sum and twice p-1 in the gap. -/
lemma odd_power (c : ℤ) (n p e : ℕ) (hn : 128 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hl : p^(e+1)+12 ≤ 6*n) : ¬ Separates c n (p^(e+1)) := by
  let q := p^e
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq : p ≤ q := by simpa using Nat.pow_le_pow_right hp.pos he
  have hmul : p*q+12 ≤ 6*n := by simpa [q,pow_succ',mul_comm] using hl
  have hodd := (hp.odd_of_ne_two hp2).pow (n := e)
  have hqo : Odd q := hodd
  rw [Nat.odd_iff] at hqo
  have hy : ∃ y : ℕ, q ∣ y ∧ y%2 = 1 ∧ 4*(2*(p-1))+n ≤ 4*y ∧
      2*(p-1)+y+1 ≤ 2*n := by
    by_cases hh : n < 2*q
    · have hs : p < 12 := by
        by_contra! h
        have := Nat.mul_le_mul_right q h
        omega
      refine ⟨q,dvd_refl _,hqo,by omega,?_⟩
      by_cases ht : p = 3
      · subst p; omega
      have := Nat.mul_le_mul_right q (by omega : 4 ≤ p)
      omega
    let y := n-n%(2*q)+q
    have hdiv : 2*q ∣ n-n%(2*q) := Nat.dvd_sub_mod _
    have hmod := Nat.mod_lt n (by omega : 0 < 2*q)
    have hy : n < y+q ∧ y ≤ n+q := by dsimp [y]; omega
    have hp4 : 4*p ≤ n := by
      by_contra! h
      have h24 : 24 ≤ p := by omega
      nlinarith [Nat.mul_le_mul_left p hq,Nat.mul_le_mul_left p h24]
    refine ⟨y,dvd_add ((dvd_mul_left q 2).trans hdiv) (dvd_refl _),?_,?_,by omega⟩
    · have := (dvd_mul_right 2 q).trans hdiv
      dsimp [y]; omega
    by_cases ht : 4*q ≤ n
    · omega
    have he' : 2 ≤ e := by
      by_contra! h
      have : q = p := by dsimp [q]; rw [show e = 1 by omega, pow_one]
      omega
    have hp8 : 8*p ≤ n := by
      have hpow : p^2 ≤ q := Nat.pow_le_pow_right hp.pos he'
      by_contra! h
      have := Nat.mul_le_mul_left p (by omega : 4 ≤ p)
      nlinarith
    omega
  obtain ⟨y,hd,ho,hlow,hup⟩ := hy
  have hphi : (p^(e+1)).totient = q*(p-1) := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
  obtain ⟨i,j,hi,hij,hj,hsize,hdiv⟩ := build_pair (p^(e+1)) n (2*(p-1)) y
    (p^(e+1)).totient hn (by omega) (by omega) hlow hup (by rw [Nat.odd_iff]; omega)
    (by rw [hphi,mul_comm q,← mul_assoc]; exact Nat.mul_dvd_mul_left _ hd)
  have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
  intro hs
  exact hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩)
    hij.ne (OMA.R_oeis_a392732_R2.tail_period c _ _ _ (pow_pos hp.pos _) hle hsize
      ((carmichael_dvd_totient _).trans hdiv))

lemma lift_square (c : ℤ) (hc : ¬ 2 ∣ c) (h : c % 8 ≠ 3) (h' : (-c) % 8 ≠ 3)
    (r : ℕ) : (2:ℤ)^(r+4) ∣ c^(2^(r+1) : ℕ) - 1 := by
  induction r with
  | zero =>
    obtain ⟨a,ha⟩ : ∃ a : ℤ, c = 8*a+1 ∨ c = 8*a-1 := by
      refine ⟨(c+1)/8,?_⟩
      omega
    norm_num
    rcases ha with ha|ha
    · exact ⟨4*a^2+a,by rw [ha]; ring⟩
    · exact ⟨4*a^2-a,by rw [ha]; ring⟩
  | succ r ih =>
    let x := c^(2^(r+1) : ℕ)
    have hd : (2:ℤ)^(r+4) ∣ x-1 := ih
    have he : (2:ℤ) ∣ x-1 := (dvd_pow_self 2 (by omega : r+4 ≠ 0)).trans hd
    have he' : (2:ℤ) ∣ x+1 := by omega
    rw [show r.succ+4 = r+4+1 by omega, pow_succ, show r.succ+1 = r+1+1 by omega,
      pow_succ 2 (r+1),pow_mul]
    change _ ∣ x^2 - 1
    rw [show x^2-1 = (x-1)*(x+1) by ring]
    exact mul_dvd_mul hd he'

lemma two_power (c : ℤ) (n e : ℕ) (hn : 128 ≤ n)
    (h : c % 8 ≠ 3) (h' : (-c) % 8 ≠ 3)
    (hl : 2^e+12 ≤ 6*n) : ¬ Separates c n (2^e) := by
  let r := e-4
  let P : ℕ := 2^(r+1)
  have hp : 0 < P := by dsimp [P]; positivity
  have hsmall : 4*P ≤ 3*n := by
    by_cases he : 4 ≤ e
    · have hm : 2^e = 8*P := by
        change 2^e = 8*2^(r+1)
        conv => lhs; rw [show e = 3+(r+1) by dsimp [r]; omega, pow_add]
        rfl
      omega
    · have : P = 2 := by simp [P,r, Nat.sub_eq_zero_of_le (by omega : e ≤ 4)]
      omega
  obtain ⟨i,j,hi,hij,hj,hsize,hdiv⟩ := make_collision (2^e) n P 1 hn
    (by omega) hp odd_one (by omega) (by omega) (by omega)
  rw [mul_one] at hdiv
  have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
  intro hs
  apply hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩) hij.ne
  by_cases hc : (2:ℤ) ∣ c
  · rw [Int.modEq_iff_dvd]
    push_cast
    have he : e ≤ i*(i-1)/2 := by
      by_contra! hh
      exact hsize.not_ge (Nat.pow_le_pow_right (by decide) hh.le)
    have hd := (pow_dvd_pow_of_dvd hc e).trans (pow_dvd_pow c he)
    exact dvd_sub (hd.trans (pow_dvd_pow c hle)) hd
  have hu : 1 ≡ c^P [ZMOD (↑(2^e : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    push_cast
    exact (pow_dvd_pow (2:ℤ) (by dsimp [r]; omega : e ≤ r+4)).trans (lift_square c hc h h' r)
  obtain ⟨t,ht⟩ := hdiv
  have hh := (hu.pow t).mul_left (c^(i*(i-1)/2))
  rw [one_pow,mul_one,← pow_mul,← pow_add,
    show i*(i-1)/2+P*t = j*(j-1)/2 by omega] at hh
  exact hh

/-- The infimum is attained, even for negative bases. -/
lemma attained (c : ℤ) (n : ℕ) (hc : 1 < |c|) :
    0 < D c n ∧ Separates c n (D c n) := by
  let I := Finset.Icc 1 n
  let f := fun i : ℕ => c^(i*(i-1)/2)
  let g := fun i j : ℕ => (f j - f i).natAbs
  let M := ∑ i ∈ I, ∑ j ∈ I, g i j
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ Separates c n m})
  refine ⟨M+1,Nat.succ_pos _,?_⟩
  intro i hi j hj hne h
  have hbound : g i j ≤ M :=
    (Finset.single_le_sum (f := g i) (fun _ _ => Nat.zero_le _) hj).trans
      (Finset.single_le_sum (f := fun k => ∑ l ∈ I, g k l) (fun _ _ => Nat.zero_le _) hi)
  have hpos : 0 < g i j := by
    apply Int.natAbs_pos.mpr
    apply sub_ne_zero.mpr
    intro heq
    have habs := congrArg Int.natAbs heq
    dsimp [f] at habs
    rw [Int.natAbs_pow,Int.natAbs_pow] at habs
    rw [← Int.natCast_natAbs] at hc
    have ht := Nat.pow_right_injective (by omega : 2 ≤ c.natAbs) habs
    have hn : n < 2^n := Nat.lt_two_pow_self
    obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact OMA.R_oeis_a392732_R2.tri_no_collision n i j hi hlt (by omega) (by rw [ht])
    · exact OMA.R_oeis_a392732_R2.tri_no_collision n j i hj hgt (by omega) (by rw [ht])
  rw [Int.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast] at h
  exact (Nat.le_of_dvd hpos h).not_gt (Nat.lt_succ_of_le hbound)

/-- In the whole window, minimality excludes each type of composite modulus. -/
theorem small_prime (c : ℤ) (n : ℕ) (hc : 1 < |c|) (h : c % 8 ≠ 3) (h' : (-c) % 8 ≠ 3)
    (hn : 128 ≤ n) (hl : D c n + 12 ≤ 6*n) : (D c n).Prime := by
  obtain ⟨hm,hs⟩ := attained c n hc
  have h1 : 1 < D c n := by
    by_contra! hh
    rw [show D c n = 1 by omega] at hs
    exact hs 1 (Finset.mem_Icc.mpr (by omega)) 2 (Finset.mem_Icc.mpr (by omega))
      (by decide) (by simp [Int.ModEq])
  by_cases hpow : IsPrimePow (D c n)
  · obtain ⟨p,k,hp,hk,heq⟩ := (isPrimePow_nat_iff _).mp hpow
    rw [← heq] at hs hl ⊢
    by_cases h2 : p = 2
    · subst p; exact (two_power c n k hn h h' hl hs).elim
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases he : e = 0
    · simpa [he] using hp
    exact (odd_power c n p e hn hp h2 (by omega) hl hs).elim
  obtain ⟨p,hp,hdiv,hsep⟩ := mixed_factor c n _ hn h1 hl hs hpow
  have hle : D c n ≤ p := Nat.sInf_le
    (show p ∈ {m : ℕ | 0 < m ∧ Separates c n m} from ⟨hp.pos,hsep⟩)
  rwa [le_antisymm hle (Nat.le_of_dvd hm hdiv)]

/-- For each allowed base, even an eventual strict upper bound of 5n suffices.
In particular part (i) would imply eventual primality in part (ii). -/
theorem eventual_prime (c : ℤ) (hc : 1 < |c|) (h : c % 8 ≠ 3) (h' : (-c) % 8 ≠ 3)
    (hlim : Tendsto (fun n : ℕ => (D c n : ℝ) / n) atTop (nhds 4)) :
    ∀ᶠ n : ℕ in atTop, (D c n).Prime := by
  filter_upwards [eventually_ge_atTop 128, (tendsto_order.mp hlim).2 5 (by norm_num)]
    with n hn hu
  have ht : (D c n : ℝ) / n < 5 := hu
  have hn' : 0 < n := by omega
  rw [div_lt_iff₀ (by positivity)] at ht
  have ht' : D c n < 5*n := by exact_mod_cast ht
  exact small_prime c n hc h h' hn (by omega)

/-- Finite certificates for the short prefixes. -/
def H1 : Prop := ∀ c : ℤ, 1 < |c| → c % 8 ≠ 3 → (-c) % 8 ≠ 3 →
  ∀ n : ℕ, c.natAbs+1 < n → n < 128 →
    ∃ p : ℕ, p.Prime ∧ Separates c n p ∧ ∀ m : ℕ, 0 < m → m < p → ¬ Separates c n m

/-- Dominate only the composite separators above the window by a smaller prime. -/
def H2 : Prop := ∀ c : ℤ, 1 < |c| → c % 8 ≠ 3 → (-c) % 8 ≠ 3 →
  ∀ n : ℕ, c.natAbs+1 < n → 128 ≤ n →
    ∀ m : ℕ, 6*n < m+12 → ¬ m.Prime → Separates c n m →
      ∃ p : ℕ, p.Prime ∧ p < m ∧ Separates c n p

theorem necessary (H : OMA.R_oeis_a392732_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro c hc h h' n hn _
    refine ⟨D c n,H c hc h h' n hn,(attained c n hc).2,?_⟩
    intro m hm hlt hs
    exact hlt.not_ge (Nat.sInf_le
      (show m ∈ {a : ℕ | 0 < a ∧ Separates c n a} from ⟨hm,hs⟩))
  intro c hc h h' n hn hn' m hlarge hcomp hs
  have hle : D c n ≤ m := Nat.sInf_le
    (show m ∈ {a : ℕ | 0 < a ∧ Separates c n a} from ⟨by omega,hs⟩)
  have hp := H c hc h h' n hn
  exact ⟨D c n,hp,lt_of_le_of_ne hle (by rintro he; exact hcomp (he ▸ hp)),(attained c n hc).2⟩

theorem main : H1 → H2 → OMA.R_oeis_a392732_R2.H2 := by
  intro h1 h2 c hc h h' n hn
  obtain ⟨hm,hs⟩ := attained c n hc
  by_cases hsmall : n < 128
  · obtain ⟨p,hp,hsep,hmin⟩ := h1 c hc h h' n hn hsmall
    have hle : D c n ≤ p := Nat.sInf_le
      (show p ∈ {a : ℕ | 0 < a ∧ Separates c n a} from ⟨hp.pos,hsep⟩)
    have hge : p ≤ D c n := le_of_not_gt fun ht => hmin _ hm ht hs
    rwa [le_antisymm hle hge]
  by_cases hl : D c n+12 ≤ 6*n
  · exact small_prime c n hc h h' (by omega) hl
  by_contra hcomp
  obtain ⟨p,hp,hlt,hsep⟩ := h2 c hc h h' n hn (by omega) _ (by omega) hcomp hs
  exact hlt.not_ge (Nat.sInf_le
    (show p ∈ {a : ℕ | 0 < a ∧ Separates c n a} from ⟨hp.pos,hsep⟩))

end OMA.R_oeis_a392732_R2_H2_R1

