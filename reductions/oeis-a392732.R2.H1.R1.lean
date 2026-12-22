import OMAReductions.R_oeis_a392732_R2

/-!
# Small discriminators of triangular powers

A reduction of OEIS A392732, part (i), formalized in R2 by @balacccpbule-ux.
The prime obstruction is motivated by Mauricio Montiel (2026),
https://doi.org/10.5281/zenodo.24634298. We prove a converse classification
including composite moduli, and obtain a sharp additive bound for base 2.

The index construction extends our R2.H3 argument (receipt 98263).
The prime-power congruence proof adapts the parent reduction's tail_period,
and prime_separates uses its tri_no_collision.
-/

namespace OMA.R_oeis_a392732_R2_H1_R1

open ArithmeticFunction Filter OMA.S_oeis_a392732

lemma build_pair (m N x y L : ℕ) (hn : 64 ≤ N) (hm : m < 4*N)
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
      (show i+5 ≤ i*(i-1)/2 by omega)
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
lemma make_collision (m n P d : ℕ) (hn : 64 ≤ n) (hm : m+5 < 4*n)
    (hp : 0 < P) (hd : Odd d) (hpd : P*d ≤ m) (hs : P+2 ≤ n)
    (hodd : 2*d < m ∨ d ≤ 2) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ m < 2^(i*(i-1)/2) ∧
      P*d ∣ j*(j-1)/2 - i*(i-1)/2 := by
  obtain ⟨r,hr⟩ := hd
  by_cases hh : n < 2*d
  · have ht : P < 8 := by
      by_contra! hu
      have := Nat.mul_le_mul_right d hu
      omega
    have hsum : 2*P+d+1 ≤ 2*n := by
      by_cases h2 : P ≤ 2
      · omega
      · have := Nat.mul_le_mul_right d (by omega : 3 ≤ P)
        omega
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
    (hl : m+5 < 4*n) (hs : n ≤ 2^k+1) (f : ℕ → ℕ)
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
  have hlt := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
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

/-- Every separator more than five below 4n has an exceptional prime divisor. -/
lemma classify (c : ℤ) (n m : ℕ) (hn : 64 ≤ n) (hm : 0 < m)
    (hl : m+5 < 4*n) (hs : Separates c n m) :
    ∃ k p j : ℕ, n ≤ 2^k+1 ∧ p.Prime ∧ p ∣ m ∧ 1 ≤ j ∧ j ≤ 3 ∧ p = j*2^k+1 ∧
      0 < orderOf (c : ZMod p) ∧ 2^k ∣ orderOf (c : ZMod p) := by
  obtain ⟨f,hf,he,hper⟩ := period_data m hm c
  have hd : m.primeFactors.lcm f ∣ m.totient := by
    apply Finset.lcm_dvd
    intro p hp
    exact (hf p hp).trans ((carmichael_dvd (Nat.ordProj_dvd m p)).trans
      (carmichael_dvd_totient m))
  have hp := Nat.totient_pos.mpr hm
  obtain ⟨k,d,hodd,heq⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.pos_of_dvd_of_pos hd hp).ne'
  have ht := Nat.totient_le m
  rw [heq] at hd
  by_cases hh : n ≤ 2^k+1
  · obtain ⟨p,j,hw⟩ := large_period m n k c hm hn hl hh f hf he (by rw [heq]; exact dvd_mul_right _ _)
    exact ⟨k,p,j,hh,hw⟩
  have hu := (Nat.le_of_dvd hp hd).trans ht
  have hb : 2*d < m ∨ d ≤ 2 := by
    have hd' := (dvd_mul_left d (2^k)).trans hd
    by_cases hm2 : 2 < m
    · have ht2 := (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd
        (Nat.totient_even hm2).two_dvd hd'
      exact Or.inl ((Nat.le_of_dvd hp ht2).trans_lt (Nat.totient_lt m (by omega)))
    · exact Or.inr ((Nat.le_of_dvd hp hd').trans (by omega))
  obtain ⟨i,j,hi,hij,hj,hsize,hdiv⟩ :=
    make_collision m n (2^k) d hn hl (by positivity) hodd hu (by omega) hb
  have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
  rw [heq] at hper
  exact (hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩)
    hij.ne (hper _ _ hle hsize hdiv)).elim

/-- Euler's criterion leaves only j=2, where 2^(k+1) is minus one. -/
lemma base_two_order (k p j : ℕ) (hk : 64 ≤ 2^k+1) (hp : p.Prime)
    (hj : 1 ≤ j) (hu : j ≤ 3) (he : p = j*2^k+1) :
    ¬ 2^k ∣ orderOf ((2 : ℤ) : ZMod p) := by
  have hk4 : 4 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 3 by omega)
    norm_num at this
    omega
  have hlarge : 2*(k+1) < 2^k := by
    clear hk he
    induction k, hk4 using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  have hp8 : p % 8 = 1 := by
    have h8 : 8 ∣ 2^k := pow_dvd_pow 2 (by omega : 3 ≤ k)
    have := dvd_mul_of_dvd_right h8 j
    omega
  have ht : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  norm_num
  intro hd
  have hne : (2 : ZMod p) ≠ 0 := by
    have hz : ¬ p ∣ 2 := fun h => ht (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hz)
  have hsq := (ZMod.exists_sq_eq_two_iff ht).mpr (.inl hp8)
  have hpow := (ZMod.euler_criterion p hne).mp hsq
  have hdiv := hd.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hj2 : j = 2 := by
    obtain ⟨r,hr⟩ := hdiv
    interval_cases j
    · simp only [one_mul] at he
      by_cases h : r = 0
      · simp [h] at hr; omega
      · have := Nat.le_mul_of_pos_right (2^k) (by omega : 0 < r); omega
    · rfl
    · by_cases h : r ≤ 1
      · have := Nat.mul_le_mul_left (2^k) h; omega
      · have := Nat.mul_le_mul_left (2^k) (show 2 ≤ r by omega); omega
  have hpm : (2 : ZMod p)^(k+1) = -1 := by
    rw [hj2] at he
    have hz : ((2 * 2^k + 1 : ℕ) : ZMod p) = 0 := by rw [← he]; exact ZMod.natCast_self p
    push_cast at hz
    rw [pow_succ, mul_comm]
    exact eq_neg_of_add_eq_zero_left hz
  have hs : (2 : ZMod p)^(2*(k+1)) = 1 := by
    rw [mul_comm, pow_mul, hpm]; norm_num
  exact hlarge.not_ge (Nat.le_of_dvd (by omega) (hd.trans (orderOf_dvd_of_pow_eq_one hs)))

lemma base_two_witness (n : ℕ) : Separates 2 n (2^(n*n+1)) := by
  intro i hi j hj hne h
  obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  have hb (r : ℕ) (hr : r ≤ n) : (2:ℕ)^(r*(r-1)/2) < 2^(n*n+1) := by
    apply Nat.pow_lt_pow_right (by decide)
    have := Nat.mul_le_mul hr (show r-1 ≤ n by omega)
    omega
  have hmod : (2:ℕ)^(i*(i-1)/2) ≡ 2^(j*(j-1)/2) [MOD 2^(n*n+1)] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact h
  rw [Nat.ModEq, Nat.mod_eq_of_lt (hb i hi'), Nat.mod_eq_of_lt (hb j hj')] at hmod
  have he := Nat.pow_right_injective (by decide : 1 < 2) hmod
  have hn : n < 2^n := Nat.lt_two_pow_self
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply OMA.R_oeis_a392732_R2.tri_no_collision n i j hi hlt (by omega)
    rw [he]
  · apply OMA.R_oeis_a392732_R2.tri_no_collision n j i hj hgt (by omega)
    rw [he]

theorem base_two_floor (n : ℕ) (hn : 64 ≤ n) : 4*n ≤ D 2 n + 5 := by
  have hm : D 2 n ∈ {d : ℕ | 0 < d ∧ Separates 2 n d} :=
    Nat.sInf_mem ⟨2^(n*n+1), by positivity, base_two_witness n⟩
  by_contra! h
  obtain ⟨k,p,j,hk,hp,_,hj,hu,he,_,hd⟩ := classify 2 n _ hn hm.1 h hm.2
  exact base_two_order k p j (by omega) hp hj hu he hd

set_option maxHeartbeats 4000000 in
lemma small_check :
    (List.range 247).all (fun r =>
      let n := max 9 ((r+6)/4 + 1)
      (List.range n).any fun i => (List.range i).any fun j =>
        decide ((2:ℕ)^((i+1)*i/2) % (r+1) = (2:ℕ)^((j+1)*j/2) % (r+1))) = true := by
  decide +kernel

lemma small_floor (n m : ℕ) (hn : 9 ≤ n) (hu : n < 64) (hm : 0 < m)
    (hs : Separates 2 n m) : 4*n ≤ m+5 := by
  by_contra! h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hw := List.all_eq_true.mp small_check r (List.mem_range.mpr (by omega))
  obtain ⟨i,hi,hj⟩ := List.any_eq_true.mp hw
  obtain ⟨j,hj,he⟩ := List.any_eq_true.mp hj
  rw [List.mem_range] at hi hj
  have hmod : (2:ℕ)^((i+1)*i/2) ≡ (2:ℕ)^((j+1)*j/2) [MOD r+1] :=
    of_decide_eq_true he
  apply hs (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    (j+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
  simpa using Int.natCast_modEq_iff.mpr hmod

/-- The OEIS sequence itself is at least 4n-5 from n=9 onwards. -/
theorem two_lower (n : ℕ) (hn : 9 ≤ n) : 4*n ≤ D 2 n + 5 := by
  by_cases hu : 64 ≤ n
  · exact base_two_floor n hu
  have hm : D 2 n ∈ {d : ℕ | 0 < d ∧ Separates 2 n d} :=
    Nat.sInf_mem ⟨2^(n*n+1), by positivity, base_two_witness n⟩
  exact small_floor n _ hn (by omega) hm.1 hm.2

set_option maxHeartbeats 2000000 in
lemma sharp_example : D 2 88 = 347 := by
  have hcheck : (List.range 88).all (fun i => (List.range 88).all fun j =>
      decide ((2:ℕ)^((i+1)*i/2) % 347 = (2:ℕ)^((j+1)*j/2) % 347 → i = j)) = true := by
    decide +kernel
  have hs : Separates 2 88 347 := by
    intro i hi j hj hne h
    rw [Finset.mem_Icc] at hi hj
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hab := List.all_eq_true.mp hcheck a (List.mem_range.mpr (by omega))
    have heq := of_decide_eq_true (List.all_eq_true.mp hab b (List.mem_range.mpr (by omega)))
    have hh : (2:ℕ)^((a+1)*a/2) ≡ (2:ℕ)^((b+1)*b/2) [MOD 347] := by
      apply Int.natCast_modEq_iff.mp
      simpa using h
    exact hne (congrArg Nat.succ (heq hh))
  have hm : 347 ∈ {m : ℕ | 0 < m ∧ Separates 2 88 m} := ⟨by decide,hs⟩
  have hu : D 2 88 ≤ 347 := Nat.sInf_le hm
  have := two_lower 88 (by decide)
  omega

lemma before_threshold : D 2 8 + 5 < 4*8 := by
  have hs : Separates 2 8 17 := by
    intro i hi j hj hne
    rw [Finset.mem_Icc] at hi hj
    obtain ⟨hi,hi'⟩ := hi
    obtain ⟨hj,hj'⟩ := hj
    interval_cases i <;> interval_cases j <;> first | exact (hne rfl).elim | decide
  have hm : 17 ∈ {m : ℕ | 0 < m ∧ Separates 2 8 m} := ⟨by decide,hs⟩
  have hu : D 2 8 ≤ 17 := Nat.sInf_le hm
  omega

/-- Eventually, no prime in these three families carries the given
power of two in the multiplicative order of the fixed base. -/
def H1 : Prop :=
  ∀ c : ℤ, 1 < |c| → ∃ B : ℕ, ∀ k p j : ℕ, B ≤ 2^k → p.Prime →
    1 ≤ j → j ≤ 3 → p = j*2^k+1 → 0 < orderOf (c : ZMod p) →
    ¬ 2^k ∣ orderOf (c : ZMod p)

/-- A separating modulus exists in every fixed right neighborhood of 4n
on the relative scale, for all sufficiently large n. -/
def H2 : Prop :=
  ∀ c : ℤ, 1 < |c| → ∀ b : ℝ, 4 < b → ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, 4*n < m ∧ (m : ℝ) < b*n ∧ Separates c n m

lemma eventual_floor (h : H1) (c : ℤ) (hc : 1 < |c|) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → Separates c n m → 4*n ≤ m+5 := by
  obtain ⟨B,hB⟩ := h c hc
  filter_upwards [eventually_ge_atTop (B+64)] with n hn m hm hs
  by_contra! hl
  obtain ⟨k,p,j,hk,hp,_,hj,hu,he,ho,hd⟩ := classify c n m (by omega) hm hl hs
  exact hB k p j (by omega) hp hj hu he ho hd

lemma eventually_above (a b r : ℝ) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, a*n+r < b*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r/(b-a)))]
    with n hn
  have hmul := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  linarith

lemma mem_D (c : ℤ) (n : ℕ) (h : 0 < D c n) : 0 < D c n ∧ Separates c n (D c n) := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ Separates c n m})
  by_contra he
  rw [D, Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at h
  omega

lemma positive_D (h : OMA.R_oeis_a392732_R2.H1) (c : ℤ) (hc : 1 < |c|) :
    ∀ᶠ n : ℕ in atTop, 0 < D c n := by
  filter_upwards [(tendsto_order.mp (h c hc)).1 0 (by norm_num), eventually_gt_atTop 0]
    with n hn hn0
  have hpos : (0 : ℝ) < (D c n : ℝ) / n := hn
  rw [lt_div_iff₀ (by positivity), zero_mul] at hpos
  exact_mod_cast hpos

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

lemma necessary_orders (h : OMA.R_oeis_a392732_R2.H1) : H1 := by
  intro c hc
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((tendsto_order.mp (h c hc)).1 (7/2) (by norm_num))
  refine ⟨B+3, ?_⟩
  intro k p j hk hp hj hu he ho hd
  have hmem : p ∈ {m : ℕ | 0 < m ∧ Separates c (2^k) m} :=
    ⟨hp.pos, prime_separates c p k ho hd⟩
  have hle : D c (2^k) ≤ p := Nat.sInf_le hmem
  have ht : (7:ℝ)/2 < (D c (2^k) : ℝ) / ((2^k : ℕ) : ℝ) := hB _ (by omega)
  have hg := (lt_div_iff₀ (by positivity)).mp ht
  have hu' := Nat.mul_le_mul_right (2^k) hu
  have hb : 2 * D c (2^k) ≤ 7 * 2^k := by omega
  have hb' : 2 * (D c (2^k) : ℝ) ≤ 7 * ((2^k : ℕ) : ℝ) := by exact_mod_cast hb
  linarith only [hg,hb']

lemma necessary_window (h : OMA.R_oeis_a392732_R2.H1) : H2 := by
  intro c hc b hb
  let a := (b+4)/2
  have ha : 4 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a]; linarith
  have hfar := (positive_D h c hc).and
    ((eventual_floor (necessary_orders h) c hc).and ((tendsto_order.mp (h c hc)).2 a ha))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hfar
  filter_upwards [eventually_ge_atTop N, eventually_above a b (a*9) hab] with n hn hgap
  obtain ⟨hp,hfloor,hu⟩ := hN (n+9) (by omega)
  obtain ⟨_,hs⟩ := mem_D c (n+9) hp
  have hl := hfloor _ hp hs
  refine ⟨D c (n+9), by omega, ?_, ?_⟩
  · have hu' : (D c (n+9) : ℝ) / ((n+9 : ℕ) : ℝ) < a := hu
    rw [div_lt_iff₀ (by positivity)] at hu'
    push_cast at hu'
    linarith
  · intro i hi j hj
    exact hs i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (by omega)⟩) j
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by omega)⟩)

theorem necessary (h : OMA.R_oeis_a392732_R2.H1) : H1 ∧ H2 :=
  ⟨necessary_orders h, necessary_window h⟩

theorem main : H1 → H2 → OMA.R_oeis_a392732_R2.H1 := by
  intro h1 h2 c hc
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventual_floor h1 c hc, h2 c hc 5 (by norm_num),
      eventually_above a 4 5 ha, eventually_gt_atTop 0] with n hl hu hgap hn
    obtain ⟨m,hlo,_,hs⟩ := hu
    have hmem : D c n ∈ {d : ℕ | 0 < d ∧ Separates c n d} :=
      Nat.sInf_mem ⟨m, by omega, hs⟩
    have hf : 4 * (n : ℝ) ≤ (D c n : ℝ) + 5 := by
      exact_mod_cast hl _ hmem.1 hmem.2
    change a < (D c n : ℝ) / n
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hf,hgap]
  · intro b hb
    filter_upwards [h2 c hc b hb, eventually_gt_atTop 0] with n hu hn
    obtain ⟨m,hlo,hhi,hs⟩ := hu
    have hmem : m ∈ {d : ℕ | 0 < d ∧ Separates c n d} := ⟨by omega, hs⟩
    have hle : D c n ≤ m := Nat.sInf_le hmem
    change (D c n : ℝ) / n < b
    exact (div_lt_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr hle).trans_lt hhi)

end OMA.R_oeis_a392732_R2_H1_R1

