import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H2_R1

-- Credit: @para1lel

/-
# Lower bounds for the high-quotient branch of A076495

Write n = 2m. The odd cofactor m is a square coprime to 3 and
3σ(m) = 2km + 5 with k congruent to 2 modulo 3. The strict Euler
product bound gives a large minimum support, even though the
exponents are unrestricted.

The finite arithmetic below computes only the count and two products
on a comparison set. It suffices to retain every prime in the interval.
The comparison allows extra factors. Beyond the finite range, spacing
in the two classes modulo six gives a cubic inequality in k.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

private def keep (p : ℕ) : Bool :=
  if p ≤ 89 then decide p.Prime else decide (Nat.gcd p 23768741896345550770650537601358310 = 1)

private def segment (u : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, p => if p < u && keep p then (1,p,p-1) else (0,1,1)
  | j+1, p =>
    let a := segment u j p
    let b := segment u j (p+2^j)
    (a.1 + b.1, a.2.1 * b.2.1, a.2.2 * b.2.2)

private def certificate (a k c u j : ℕ) : Bool :=
  let t := segment u j a
  decide (t.1 = c ∧ 3*t.2.1 < 2*k*t.2.2)

private theorem cert52 : certificate 5 5 52 257 8 = true := by decide +kernel

private theorem cert177 : certificate 7 5 177 1087 11 = true := by decide +kernel

private theorem cert491 : certificate 11 5 491 3541 12 = true := by decide +kernel

private theorem cert993 : certificate 5 8 993 7879 13 = true := by decide +kernel

private lemma keep_prime {p : ℕ} (hp : p.Prime) : keep p = true := by
  unfold keep
  split
  · simp [hp]
  · exact decide_eq_true (show p.Coprime 23768741896345550770650537601358310 from
      Nat.Coprime.of_dvd_right (by decide +kernel : 23768741896345550770650537601358310 ∣ (89 : ℕ).factorial)
        (hp.coprime_factorial_of_lt (by omega)))

private lemma segment_spec (u j p : ℕ) :
    let s := (Ico p (p+2^j)).filter (fun x => x < u ∧ keep x = true)
    segment u j p = (s.card, ∏ q ∈ s, q, ∏ q ∈ s, (q-1)) := by
  induction j generalizing p with
  | zero =>
    simp only [pow_zero, Nat.Ico_succ_singleton, segment, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : p < u ∧ keep p = true <;> simp [Finset.filter_singleton, h]
  | succ j ih =>
    have he : p+2^(j+1) = p+2^j+2^j := by rw [pow_succ]; omega
    have hd := Ico_disjoint_Ico_consecutive p (p+2^j) (p+2^j+2^j)
    have hd' := Disjoint.mono (filter_subset (fun x => x < u ∧ keep x = true) _)
      (filter_subset (fun x => x < u ∧ keep x = true) _) hd
    dsimp only
    rw [he, ← Ico_union_Ico_eq_Ico (Nat.le_add_right p (2^j)) (Nat.le_add_right _ _),
      filter_union, card_union_of_disjoint hd', prod_union hd', prod_union hd', segment, ih, ih]

private def factor (p : ℕ) : ℚ := p / ((p-1 : ℕ) : ℚ)

private lemma factor_nonneg (p : ℕ) : 0 ≤ factor p := by unfold factor; positivity

private lemma factor_anti {p q : ℕ} (hp : 2 ≤ p) (hle : p ≤ q) : factor q ≤ factor p := by
  unfold factor
  rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < q-1))
    (by exact_mod_cast (by omega : 0 < p-1))]
  have h : q*(p-1) ≤ p*(q-1) := by
    linarith only [hle, congrArg (fun z => q*z) (Nat.sub_add_cancel (by omega : 1 ≤ p)),
      congrArg (fun z => p*z) (Nat.sub_add_cancel (by omega : 1 ≤ q))]
  exact_mod_cast h

private lemma factor_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ factor p := by
  unfold factor
  rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < p-1)), one_mul]
  exact_mod_cast Nat.sub_le _ _

private lemma comparison {a k c u j : ℕ} (cert : certificate a k c u j = true)
    (ha : 2 ≤ a) (hau : a ≤ u) (hj : u ≤ a+2^j)
    {s : Finset ℕ} (h : ∀ p ∈ s, a ≤ p ∧ p.Prime) (hc : s.card ≤ c) :
    3 * (∏ p ∈ s, factor p) < 2*k := by
  let T := (Ico a (a+2^j)).filter (fun x => x < u ∧ keep x = true)
  have ht : T.card = c ∧ 3*(∏ p ∈ T, p) < 2*k*∏ p ∈ T, (p-1) := by
    unfold certificate at cert
    rw [segment_spec] at cert
    exact of_decide_eq_true cert
  have hsize : (s \ T).card ≤ (T \ s).card := by
    rw [card_sdiff, card_sdiff, inter_comm T s, ht.1]
    exact Nat.sub_le_sub_right hc _
  have comp : (∏ p ∈ s \ T, factor p) ≤ ∏ p ∈ T \ s, factor p := by
    calc
      _ ≤ ∏ _p ∈ s \ T, factor u := by
        apply prod_le_prod (fun p _ => factor_nonneg p)
        intro p hp
        obtain ⟨hs,ht'⟩ := mem_sdiff.mp hp
        apply factor_anti (ha.trans hau)
        by_contra! hu
        exact ht' (mem_filter.mpr ⟨mem_Ico.mpr ⟨(h p hs).1, hu.trans_le hj⟩,
          hu,keep_prime (h p hs).2⟩)
      _ ≤ ∏ _p ∈ T \ s, factor u := by
        rw [prod_const, prod_const]
        exact pow_le_pow_right₀ (factor_one (ha.trans hau)) hsize
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => factor_nonneg u)
        intro p hp
        obtain ⟨hr,hl,_⟩ := mem_filter.mp (mem_sdiff.mp hp).1
        exact factor_anti (ha.trans (mem_Ico.mp hr).1) hl.le
  have all : (∏ p ∈ s, factor p) ≤ ∏ p ∈ T, factor p := by
    rw [← prod_sdiff (inter_subset_left (s₁ := s) (s₂ := T)),
      ← prod_sdiff (inter_subset_right (s₁ := s) (s₂ := T)),
      sdiff_inter_self_left, sdiff_inter_self_right]
    exact mul_le_mul_of_nonneg_right comp (prod_nonneg (fun p _ => factor_nonneg p))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left all (by norm_num : (0:ℚ) ≤ 3))
  have hpos : 0 < ∏ p ∈ T, (p-1) := by
    apply prod_pos
    intro p hp
    have := (mem_Ico.mp (mem_filter.mp hp).1).1
    omega
  unfold factor
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← mul_div_assoc,
    div_lt_iff₀ (by exact_mod_cast hpos)]
  exact_mod_cast ht.2

private def power (n p : ℕ) := p ^ (n.factorization p + 1)

private lemma geometric {n p : ℕ} (hp : p.Prime) :
    power n p - 1 = sigma 1 (p ^ n.factorization p) * (p-1) := by
  have h := geom_sum_mul_add (p-1) (n.factorization p+1)
  rw [Nat.sub_add_cancel (show 1 ≤ p from hp.pos)] at h
  rw [power, sigma_one_apply_prime_pow hp, ← h, Nat.add_sub_cancel]

private lemma sig_prod {n : ℕ} (hn : 0 < n) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn.ne']
  simp [Finsupp.prod, Nat.support_factorization]

private lemma euler {m k : ℕ} (hm : 0 < m) (hs : 3*sigma 1 m = 2*k*m+5) :
    2*(k : ℚ) < 3 * ∏ p ∈ m.primeFactors, factor p := by
  have aux : sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤ m * ∏ p ∈ m.primeFactors, p := by
    rw [sig_prod hm, ← prod_mul_distrib]
    have hx : m * (∏ p ∈ m.primeFactors, p) = ∏ p ∈ m.primeFactors, power m p := by
      simp only [power, pow_succ, prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm.ne']
    rw [hx]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    rw [← geometric (Nat.prime_of_mem_primeFactors hp)]
    exact Nat.sub_le _ _
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    prod_pos (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have h : 2*k*(∏ p ∈ m.primeFactors, (p-1)) < 3*∏ p ∈ m.primeFactors, p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le m)
    calc
      _ = 2*k*m*(∏ p ∈ m.primeFactors, (p-1)) := by ring
      _ < 3*sigma 1 m*(∏ p ∈ m.primeFactors, (p-1)) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ ≤ _ := by linarith only [aux]
  unfold factor
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← mul_div_assoc,
    lt_div_iff₀ (by exact_mod_cast hpos)]
  exact_mod_cast h

/- The increasing list of primes above 3 lies in the two classes ±1 modulo 6.
   Assign successive admissible integers the ranks 3 apart. -/
private def rank (p : ℕ) := if p%6 = 1 then p-2 else p-3

private lemma residues {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) : p%6 = 1 ∨ p%6 = 5 := by
  have h2 := hp.eq_two_or_odd
  have h3 : ¬ 3 ∣ p := fun he =>
    (by omega : p ≠ 3) (((Nat.dvd_prime hp).mp he).resolve_left (by decide)).symm
  rcases h2 with he | he
  · omega
  · omega

private lemma rank_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h : p < q) :
    rank p + 3 ≤ rank q := by
  have := residues hp h5
  have := residues hq (by omega)
  unfold rank
  split_ifs <;> omega

private lemma cube {p b : ℕ} (hp : 5 ≤ p) (h : b ≤ rank p) :
    factor p ^ 3 * b ≤ (b:ℚ) + 3 := by
  have hle : b ≤ p-2 := by unfold rank at h; split at h <;> omega
  have hpos : 0 < (((p-1 : ℕ) : ℚ)) := by exact_mod_cast (by omega : 0 < p-1)
  unfold factor
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (((p-1 : ℕ) : ℚ)) ^ 3)]
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hq : (b:ℚ) ≤ (p:ℚ)-2 := by
    have h' : b+2 ≤ p := by omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast h')
  have hp' : (5:ℚ) ≤ p := by exact_mod_cast hp
  have haux : (0:ℚ) ≤ (p:ℚ)^3 - (p-1:ℚ)^3 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _)
  linarith only [hp', mul_le_mul_of_nonneg_right hq haux]

private lemma tail (s : Finset ℕ) (b : ℕ) (hb : 0 < b)
    (h : ∀ p ∈ s, 5 ≤ p ∧ p.Prime ∧ b ≤ rank p) :
    (∏ p ∈ s, factor p)^3 * b ≤ (b:ℚ) + 3*s.card := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert p s hmin ih =>
    have hn : p ∉ s := fun hp => lt_irrefl p (hmin p hp)
    obtain ⟨hp,hpr,hr⟩ := h p (mem_insert_self _ _)
    have hrec := ih (b+3) (by omega) (by
      intro q hq
      obtain ⟨hq5,hqr,_⟩ := h q (mem_insert_of_mem hq)
      exact ⟨hq5,hqr,le_trans (Nat.add_le_add_right hr 3) (rank_step hpr hqr hp (hmin q hq))⟩)
    rw [prod_insert hn, card_insert_of_notMem hn, mul_pow, mul_comm (_ ^ 3), mul_assoc]
    have hn0 := prod_nonneg (s := s) (f := factor) (fun p _ => factor_nonneg p)
    apply le_trans (mul_le_mul_of_nonneg_left (cube hp hr) (pow_nonneg hn0 3))
    push_cast at hrec ⊢
    linarith only [hrec]

private lemma small_primes (s : Finset ℕ) (h : ∀ p ∈ s, 5 ≤ p ∧ p.Prime) :
    (s.filter (fun p => p < 7879)).card ≤ 993 := by
  let T := (Ico 5 (5+2^13)).filter (fun x => x < 7879 ∧ keep x = true)
  have ht : T.card = 993 := by
    have ht := cert993
    unfold certificate at ht
    rw [segment_spec] at ht
    exact (of_decide_eq_true ht).1
  rw [← ht]
  apply card_le_card
  intro p hp
  obtain ⟨hs,hu⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(h p hs).1,by omega⟩,hu,keep_prime (h p hs).2⟩

/-- Beyond the finite comparison, the two residue classes modulo six
    give a cubic inequality uniform in the numerator and denominator. -/
private lemma scaled {s : Finset ℕ} (h : ∀ p ∈ s, 5 ≤ p ∧ p.Prime) {l r : ℕ}
    (hr : 0 < r) (hk : 8*r ≤ l)
    (he : 2*(l:ℚ) < 3*(r:ℚ) * ∏ p ∈ s, factor p) :
    994 ≤ s.card ∧ 7877*l^3 < 512*r^3*(7877+3*(s.card-993)) := by
  have hc : 994 ≤ s.card := by
    by_contra! hlt
    have hx := comparison cert993 (by decide) (by decide) (by decide) h (by omega)
    have hr' : (0:ℚ) < r := by exact_mod_cast hr
    have hk' : (8:ℚ)*r ≤ l := by exact_mod_cast hk
    push_cast at hx
    linarith only [he, hk', mul_lt_mul_of_pos_left hx hr']
  refine ⟨hc,?_⟩
  obtain ⟨u,hbase,hus,hu⟩ := exists_subsuperset_card_eq (filter_subset _ s)
    (small_primes s h) (by omega : 993 ≤ s.card)
  have hx := comparison cert993 (by decide) (by decide) (by decide)
    (s := u) (fun p hp => h p (hus hp)) hu.le
  have hy := tail (s \ u) 7877 (by decide) (by
    intro p hp
    obtain ⟨hps,hn⟩ := mem_sdiff.mp hp
    have hl : 7879 ≤ p := le_of_not_gt fun hh => hn (hbase (mem_filter.mpr ⟨hps,hh⟩))
    refine ⟨(h p hps).1,(h p hps).2,?_⟩
    unfold rank
    split <;> omega)
  rw [card_sdiff_of_subset hus,hu] at hy
  rw [← prod_sdiff hus] at he
  have hpos : (0:ℚ) ≤ ∏ p ∈ s \ u, factor p := prod_nonneg (fun p _ => factor_nonneg p)
  have hl : (l:ℚ) < 8*r*(∏ p ∈ s \ u, factor p) := by
    push_cast at hx
    have hi := mul_le_mul_of_nonneg_left hx.le
      (mul_nonneg (Nat.cast_nonneg (α := ℚ) r) hpos)
    linarith only [he,hi]
  have h' : 7877*(l:ℚ)^3 < 512*(r:ℚ)^3*(7877+3*((s.card-993:ℕ):ℚ)) := by
    have hm := pow_lt_pow_left₀ hl (Nat.cast_nonneg _) (by decide : (3:ℕ) ≠ 0)
    rw [Nat.cast_ofNat] at hy
    linarith only [hm, mul_le_mul_of_nonneg_left hy (pow_nonneg (Nat.cast_nonneg (α := ℚ) r) 3)]
  exact_mod_cast h'

private lemma hits (s : Finset ℕ) (f : ℕ → ℕ) (hd : 5 ∣ ∏ p ∈ s, f p) :
    ∃ p ∈ s, 5 ∣ f p := by
  induction s using Finset.induction_on with
  | empty => simp at hd
  | @insert x s hx ih =>
    rw [prod_insert hx] at hd
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp hd with h | h
    · exact ⟨x,mem_insert_self x s,h⟩
    obtain ⟨p,hp,hf⟩ := ih h
    exact ⟨p,mem_insert_of_mem hp,hf⟩

private lemma odd_root {p a : ℕ} (ha : Odd a) (h : p^a ≡ 1 [MOD 5]) : p ≡ 1 [MOD 5] := by
  have hp : p%5 ≠ 0 := by
    intro he
    have hu : 5 ∣ p^a := dvd_pow (Nat.dvd_of_mod_eq_zero he) (by have := Nat.odd_iff.mp ha; omega)
    exact (by decide : ¬ 1 ≡ 0 [MOD 5]) (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hu))
  have h4 : p^4 ≡ 1 [MOD 5] := by
    rw [Nat.ModEq, Nat.pow_mod]
    have := Nat.mod_lt p (by decide : 0 < 5)
    generalize p%5 = u at *
    interval_cases u <;> first | decide | contradiction
  have hr : p^(a%4) ≡ 1 [MOD 5] := by
    have hh := (h4.pow (a/4)).mul_left (p^(a%4))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hh
    exact hh.symm.trans h
  have ho := Nat.odd_iff.mp ha
  rcases (show a%4 = 1 ∨ a%4 = 3 by omega) with hu|hu
  · rwa [hu,pow_one] at hr
  rw [hu] at hr
  have hh := hr.mul_right p
  rw [one_mul, ← pow_succ] at hh
  exact hh.symm.trans h4

/-- For 5 ∣ k some prime in the support must supply a factor of 5 to σ(m).
    In the square case both this prime and its exponent are constrained. -/
private lemma forced {m : ℕ} (hm : 0 < m) (hsq : IsSquare m) (hd : 5 ∣ sigma 1 m) :
    ∃ p ∈ m.primeFactors, p%5 = 1 ∧ m.factorization p%5 = 4 := by
  rw [sig_prod hm] at hd
  obtain ⟨p,hp,hd⟩ := hits _ _ hd
  have hh := Nat.prime_of_mem_primeFactors hp
  have h1 : p^(m.factorization p+1) ≡ 1 [MOD 5] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (one_le_pow₀ hh.one_le)]
    rw [show p ^ (m.factorization p + 1) = power m p from rfl, geometric hh]
    exact dvd_mul_of_dvd_left hd _
  have hev : Even (m.factorization p) := by
    obtain ⟨a,rfl⟩ := hsq
    have ha : a ≠ 0 := by intro h; simp [h] at hm
    rw [Nat.factorization_mul ha ha, Finsupp.add_apply]
    exact ⟨_,rfl⟩
  have hp1 := odd_root (hev.add_one) h1
  rw [sigma_one_apply_prime_pow hh] at hd
  have hsum : (∑ i ∈ range (m.factorization p+1), p^i) ≡
      (∑ i ∈ range (m.factorization p+1), 1^i) [MOD 5] :=
    Nat.ModEq.sum fun i _ => hp1.pow i
  simp only [one_pow,sum_const,card_range,smul_eq_mul,mul_one] at hsum
  have h5 := Nat.modEq_zero_iff_dvd.mp (hsum.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact ⟨p,hp,hp1,by omega⟩

private lemma least {a m : ℕ} (ha : a ≤ m.minFac) : ∀ p ∈ m.primeFactors, a ≤ p ∧ p.Prime := by
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact ⟨ha.trans (Nat.minFac_le_of_dvd h.two_le (Nat.dvd_of_mem_primeFactors hp)),h⟩

private lemma add_five {m k : ℕ} (hl : 7 ≤ m.minFac) (hk : 8 ≤ k)
    (he : 2*(k:ℚ) < 3 * ∏ p ∈ m.primeFactors, factor p) :
    7877*(5*k)^3 < 512*4^3*(7877+3*(m.primeFactors.card+1-993)) := by
  have hn : 5 ∉ m.primeFactors := fun h => (by have := (least hl 5 h).1; omega)
  have hall : ∀ p ∈ insert 5 m.primeFactors, 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · decide
    obtain ⟨h1,h2⟩ := least hl p h
    exact ⟨by omega,h2⟩
  have hr : 2*((5*k:ℕ):ℚ) < 3*((4:ℕ):ℚ)*∏ p ∈ insert 5 m.primeFactors, factor p := by
    rw [prod_insert hn,show factor 5 = 5/4 by norm_num [factor]]
    push_cast
    linarith only [he]
  have hh := (scaled hall (by decide : 0 < 4) (by omega : 8*4 ≤ 5*k) hr).2
  rwa [card_insert_of_notMem hn] at hh

private lemma add_both {m k : ℕ} (hl : 11 ≤ m.minFac) (hk : 8 ≤ k)
    (he : 2*(k:ℚ) < 3 * ∏ p ∈ m.primeFactors, factor p) :
    7877*(35*k)^3 < 512*24^3*(7877+3*(m.primeFactors.card+2-993)) := by
  have hn : 7 ∉ m.primeFactors := fun h => (by have := (least hl 7 h).1; omega)
  have hn' : 5 ∉ insert 7 m.primeFactors := by
    have h : 5 ∉ m.primeFactors := fun h => (by have := (least hl 5 h).1; omega)
    simp [h]
  have hall : ∀ p ∈ insert 5 (insert 7 m.primeFactors), 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · decide
    rcases mem_insert.mp h with rfl|h
    · decide
    obtain ⟨h1,h2⟩ := least hl p h
    exact ⟨by omega,h2⟩
  have hr : 2*((35*k:ℕ):ℚ) < 3*((24:ℕ):ℚ)*∏ p ∈ insert 5 (insert 7 m.primeFactors), factor p := by
    rw [prod_insert hn',prod_insert hn,show factor 5 = 5/4 by norm_num [factor],
      show factor 7 = 7/6 by norm_num [factor]]
    push_cast
    linarith only [he]
  have hh := (scaled hall (by decide : 0 < 24) (by omega : 8*24 ≤ 35*k) hr).2
  rwa [card_insert_of_notMem hn',card_insert_of_notMem hn] at hh

/-- Quotient 5. At least 53 odd prime factors are necessary, with larger
    bounds in the absence of 5 or both 5 and 7. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 5 ≤ m.minFac → 53 ≤ m.primeFactors.card →
    (7 ≤ m.minFac → 178 ≤ m.primeFactors.card) →
    (11 ≤ m.minFac → 492 ≤ m.primeFactors.card) →
    (∃ p ∈ m.primeFactors, p%5 = 1 ∧ m.factorization p%5 = 4) →
    3*sigma 1 m ≠ 10*m+5

/-- Higher quotients. The shifted cubic bounds compare with the 993-prime
    prefix, padding the support with any missing factors among 5 and 7. -/
def H2 : Prop :=
  ∀ m k : ℕ, Odd m → IsSquare m → 5 ≤ m.minFac → 8 ≤ k → k%3 = 2 →
    994 ≤ m.primeFactors.card →
    7877*k^3 < 512*(7877+3*(m.primeFactors.card-993)) →
    (7 ≤ m.minFac → 7877*(5*k)^3 < 512*4^3*(7877+3*(m.primeFactors.card+1-993))) →
    (11 ≤ m.minFac → 7877*(35*k)^3 < 512*24^3*(7877+3*(m.primeFactors.card+2-993))) →
    (5 ∣ k → ∃ p ∈ m.primeFactors, p%5 = 1 ∧ m.factorization p%5 = 4) →
    3*sigma 1 m ≠ 2*k*m+5

open OMA.R_OeisA76495_conjecture_R2_H3_R1 in
theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n he hc hod hmod h3n hlo _ hrem
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hm : 0 < m := by omega
  have h1m : m ≠ 1 := by
    intro heq
    subst m
    norm_num at hc
  have hp := Nat.minFac_prime h1m
  have h5 : 5 ≤ m.minFac := by
    have hh := Nat.minFac_dvd m
    have hpo := Nat.odd_iff.mp (ho.of_dvd_nat hh)
    have hne : m.minFac ≠ 3 := by
      intro h
      rw [h] at hh
      exact h3n (dvd_mul_of_dvd_right hh 2)
    have := hp.two_le
    omega
  rw [sigma_two_mul ho] at hod hrem hlo
  have hsq := square_of_odd_sigma m ho (Nat.odd_mul.mp hod).2
  let k := 3*sigma 1 m / (2*m)
  have hk : 5 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 2*m)).mpr hlo
  have hs : 3*sigma 1 m = 2*k*m+5 := by
    have ht := Nat.div_add_mod (3*sigma 1 m) (2*m)
    rw [hrem] at ht
    exact ht.symm.trans (by unfold k; ring)
  have hm1 : m%3 = 1 := by
    obtain ⟨r,hr⟩ := hsq
    have hr3 : r%3 ≠ 0 := by
      intro heq
      apply h3n
      rw [hr]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero heq) r) 2
    rw [hr, Nat.mul_mod]
    rcases (show r%3 = 1 ∨ r%3 = 2 by omega) with h|h <;> simp [h]
  have hk3 : k%3 = 2 := by
    have ht : (2*k*m)%3 = (2*k)%3 := by rw [Nat.mul_mod,hm1,mul_one,Nat.mod_mod]
    omega
  have hw (h : 5 ∣ k) : ∃ p ∈ m.primeFactors, p%5 = 1 ∧ m.factorization p%5 = 4 := by
    apply forced hm hsq
    have hh : 5 ∣ 2*k*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) m
    omega
  have hue := euler hm hs
  rcases (show k = 5 ∨ 8 ≤ k by omega) with h|h
  · rw [h] at hue hs
    have ht : 53 ≤ m.primeFactors.card := by
      by_contra! hb
      exact (comparison cert52 (by decide) (by decide) (by decide) (least h5) (by omega)).not_ge hue.le
    have ht7 (h7 : 7 ≤ m.minFac) : 178 ≤ m.primeFactors.card := by
      by_contra! hb
      exact (comparison cert177 (by decide) (by decide) (by decide) (least h7) (by omega)).not_ge hue.le
    have ht11 (h11 : 11 ≤ m.minFac) : 492 ≤ m.primeFactors.card := by
      by_contra! hb
      exact (comparison cert491 (by decide) (by decide) (by decide) (least h11) (by omega)).not_ge hue.le
    exact h1 m ho hsq h5 ht ht7 ht11 (hw (by rw [h])) hs
  have hmul : 2*(k:ℚ) < 3*((1:ℕ):ℚ)*∏ p ∈ m.primeFactors, factor p := by simpa using hue
  obtain ⟨hc',hcu⟩ := scaled (least h5) (by decide : 0 < 1) (by omega : 8*1 ≤ k) hmul
  simp only [one_pow,mul_one] at hcu
  exact h2 m k ho hsq h5 h hk3 hc' hcu (fun h7 => add_five h7 h hue)
    (fun h11 => add_both h11 h hue) hw hs

end OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1_H2_R1
