import OMAStatements.S_oeis_a391938

/-!
# Three cofactor equations for A391938

Credit: @vavo. Write m for the primorial logarithm of k. Removing one
prime r from m leaves the equation k = b + r D(b). For a repeated
prime, the digit at that prime determines the whole power to remove.

The odd squarefree case with squarefree m has a stronger restriction.
The two largest primes in m must both exceed every prime of k unless
k = 5. The proof uses the parity of the missing prime product, an
upper bound on the sum of primorial weights, and a tighter interval
in Bertrand's postulate. See desk notes #2568915, #2569398, #2569709.
-/

namespace OMA.R_oeis_a391938_R3

open OMA.S_oeis_a391938 Nat Finset

/-- With both integers squarefree and k odd, two prime factors above
the entire support of k suffice as the unknowns over a smaller cofactor. -/
def H1 : Prop :=
  ∀ k b q r : ℕ, NoPP k → ¬ 2 ∣ k → Squarefree k → Squarefree (primorialLog k) →
    q.Prime → r.Prime → q < r → (∀ p ∈ k.primeFactors, p < q) →
    primorialLog k = b*(q*r) → k ≠ b*(q+r) + q*r*arithDeriv b

/-- For the other squarefree logarithms, remove the largest prime.
The two factors in the logarithm are coprime to the proposed output. -/
def H2 : Prop :=
  ∀ k b r : ℕ, NoPP k → (2 ∣ k ∨ ¬ Squarefree k) →
    Squarefree (primorialLog k) → (primorialLog k).Coprime k →
    r.Prime → (∀ p ∈ b.primeFactors, p < r) →
    primorialLog k = b*r → k ≠ b + r*arithDeriv b

/-- A repeated prime in the logarithm has multiplicity one greater
than its digit in k. Remove the whole prime power in this case. -/
def H3 : Prop :=
  ∀ k b q : ℕ, NoPP k → q.Prime → q ∣ k → ¬ q ∣ b →
    let e := k.factorization q
    e+1 < q → primorialLog k = q^(e+1)*b →
    k ≠ q^e * ((e+1)*b + q*arithDeriv b)

theorem drop_digit {m p : ℕ} (hm : m ≠ 0) (hp : Nat.Prime p) (hd : p ∣ m)
    (nopp : NoPP (arithDeriv m)) :
    m.factorization p = (arithDeriv m).factorization p + 1 := by
  have pm := Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩
  have ne : m.factorization p ≠ 0 := by
    rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero ne
  have power := Nat.ordProj_dvd m p
  rw [he] at power
  have unit : p ^ e ∣ m / p := Nat.dvd_div_of_mul_dvd (by rwa [← pow_succ'])
  have high : ¬ p ^ (e+1) ∣ m / p := by
    intro h
    have u := Nat.mul_dvd_mul_right h p
    rw [Nat.div_mul_cancel hd,← pow_succ,← show m.factorization p = e+1 from he] at u
    exact Nat.pow_succ_factorization_not_dvd hm hp u
  let t := ∑ q ∈ m.primeFactors.erase p, m.factorization q * (m/q)
  have diff : p^(e+1) ∣ t := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨neq,mem⟩ := mem_erase.mp hq
    have cop := ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors mem)).mpr
      (Ne.symm neq)).pow_left (e+1)
    apply dvd_mul_of_dvd_right
    exact cop.dvd_of_dvd_mul_right (by rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors mem)])
  have formula : arithDeriv m = (e+1)*(m/p) + t := by
    unfold arithDeriv
    rw [← Finset.add_sum_erase _ _ pm,he]
  have lo : p ^ e ∣ arithDeriv m := by
    rw [formula]
    exact dvd_add (dvd_mul_of_dvd_right unit _) (Nat.pow_dvd_of_le_of_pow_dvd (by omega) diff)
  have lim : e < p := by
    by_contra! bad
    exact nopp p hp (Nat.pow_dvd_of_le_of_pow_dvd bad lo)
  have hi : ¬p^(e+1) ∣ arithDeriv m := by
    rw [formula,← Nat.dvd_add_iff_left diff]
    intro h
    by_cases hpe : e+1 = p
    · apply nopp p hp
      rw [formula]
      apply Nat.pow_dvd_of_le_of_pow_dvd (le_of_eq hpe.symm)
      exact dvd_add h diff
    · have cop := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ e+1 by
        intro dv
        have := Nat.le_of_dvd (by omega) dv
        omega)
      exact high ((cop.pow_left (e+1)).dvd_of_dvd_mul_left h)
  have nz : arithDeriv m ≠ 0 := fun h => hi (h.symm ▸ dvd_zero _)
  have ge : e ≤ (arithDeriv m).factorization p := by
    by_contra! bad
    exact Nat.pow_succ_factorization_not_dvd nz hp (Nat.pow_dvd_of_le_of_pow_dvd bad lo)
  have le : (arithDeriv m).factorization p ≤ e := by
    by_contra! bad
    exact hi (Nat.pow_dvd_of_le_of_pow_dvd bad (Nat.ordProj_dvd _ _))
  omega

lemma digit_pos {x p : ℕ} (h : p ∈ x.primeFactors) : 0 < x.factorization p :=
  Nat.pos_of_ne_zero (by rwa [← Finsupp.mem_support_iff,Nat.support_factorization])

lemma log_lb {k P : ℕ} (hit : P ∈ k.primeFactors) :
    primorial (P-1) ≤ primorialLog k := by
  have le := Nat.mul_le_mul_right (primorial (P-1)) (show 1 ≤ k.factorization P from digit_pos hit)
  rw [one_mul] at le
  exact le.trans (Finset.single_le_sum (f:=fun p => k.factorization p * primorial (p-1))
    (fun _ _ => Nat.zero_le _) hit)

-- Product rule adapted to this summand order from @KKKkr-coder, A392873 note #1155089.
theorem arithDeriv_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithDeriv (a * b) = arithDeriv a * b + a * arithDeriv b := by
  classical
  let P := a.primeFactors ∪ b.primeFactors
  have sum_on_union (n : ℕ) (h : n.primeFactors ⊆ P) :
      arithDeriv n = ∑ p ∈ P, n.factorization p * (n / p) := by
    unfold arithDeriv
    apply Finset.sum_subset h
    intro p _ hp
    rw [← Nat.support_factorization] at hp
    simp [Finsupp.notMem_support_iff.mp hp]
  rw [sum_on_union a Finset.subset_union_left, sum_on_union b Finset.subset_union_right]
  unfold arithDeriv
  rw [Nat.primeFactors_mul ha hb, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  change (∑ p ∈ P, (a * b).factorization p * (a * b / p)) =
    ∑ p ∈ P, (a.factorization p * (a / p) * b + a * (b.factorization p * (b / p)))
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.add_mul]
  congr 1
  · by_cases hd : p ∣ a
    · rw [Nat.mul_comm a b, Nat.mul_div_assoc b hd]
      ring
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · by_cases hd : p ∣ b
    · rw [Nat.mul_div_assoc a hd]
      ring
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

lemma prime_one {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  simp [arithDeriv, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]

lemma prime_primorial (p : ℕ) (pp : p.Prime) :
    primorial p = p * primorial (p-1) := by
  have eq : primesLE p = insert p (primesLE (p-1)) := by
    ext q
    simp only [mem_primesLE,mem_insert]
    have := pp.pos
    constructor
    · rintro ⟨h,u⟩
      exact or_iff_not_imp_left.mpr (fun ne => ⟨by omega,u⟩)
    · rintro (rfl|⟨h,u⟩)
      · exact ⟨le_rfl,pp⟩
      · exact ⟨by omega,u⟩
  rw [primorial_eq_prod_primesLE,eq,prod_insert,← primorial_eq_prod_primesLE]
  simp only [mem_primesLE]
  have := pp.pos
  omega

/-
Adapted from Mathlib.NumberTheory.Bertrand, Patrick Stevens and Bolton Bailey.
Copyright (c) 2020 Patrick Stevens. Released under Apache 2.0.
-/

theorem improved (n : ℕ) (large : 512 ≤ n) :
    ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2*n-2 := by
  by_contra! no
  have npos : 0 < n := by omega
  have n2pos : 1 ≤ 2*n := by omega
  let S := {p ∈ Finset.range (2*n+1) | Nat.Prime p}
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  let s := Nat.sqrt (2*n)
  let A := {p ∈ S | p ≤ s ∨ n < p}
  have uniq (p : ℕ) (hp : p ∈ S) (gt : n < p) : p = 2*n-1 := by
    obtain ⟨le, pp⟩ := mem_filter.mp hp
    have h := no p pp gt
    rw [mem_range] at le
    have := pp.eq_two_or_odd
    omega
  have card : A.card ≤ s := by
    have h : (Icc 1 s).card = s := by rw [Nat.card_Icc,Nat.add_sub_cancel]
    have sp : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
    rw [← h]
    apply Finset.card_le_card_of_injOn (fun p => if n < p then 1 else p)
    · intro p hp
      obtain ⟨hp,d⟩ := mem_filter.mp hp
      have l := (mem_filter.mp hp).2.two_le
      simp only [mem_coe,mem_Icc]
      split <;> omega
    · intro p hp q hq e
      have pp := (mem_filter.mp hp).1
      have qp := (mem_filter.mp hq).1
      have := (mem_filter.mp pp).2.two_le
      have := (mem_filter.mp qp).2.two_le
      dsimp only at e
      split_ifs at e with a b c
      · exact (uniq p pp a).trans (uniq q qp b).symm
      all_goals omega
  have prod : n.centralBinom = ∏ p ∈ S, f p := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    symm
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    dsimp [f]
    rw [factorization_eq_zero_of_not_prime _ h,pow_zero]
  have small : ∏ p ∈ A, f p ≤ (2*n)^s := by
    refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    rw [prod_const]
    exact pow_right_mono₀ n2pos card
  let B := {p ∈ S | ¬ (p ≤ s ∨ n < p)}
  have other : ∏ p ∈ B, f p ≤ 4^(2*n/3) := by
    refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    rw [primorial_eq_prod_primesLE]
    have restr : ∏ p ∈ B, f p = ∏ p ∈ B.filter (· ≤ 2*n/3), f p := by
      symm
      apply prod_subset (filter_subset _ _)
      intro p hp hm
      have le : p ≤ n := by have := (mem_filter.mp hp).2; omega
      have gt : 2*n < 3*p := by simp only [mem_filter,hp,true_and] at hm;omega
      dsimp [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) le gt,pow_zero]
    rw [restr]
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hp).1
      refine (pow_right_mono₀ (mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (show s < p by omega))
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p h
      obtain ⟨mem,le⟩ := mem_filter.mp h
      exact mem_primesLE.mpr ⟨le,(mem_filter.mp (mem_filter.mp mem).1).2⟩
    · exact fun p hp _ => (mem_primesLE.mp hp).2.one_lt.le
  have bound : n.centralBinom ≤ (2*n)^s * 4^(2*n/3) := by
    rw [prod,← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ s ∨ n < p)]
    exact Nat.mul_le_mul small other
  have high := Nat.four_pow_lt_mul_centralBinom n (by omega)
  apply high.not_ge
  exact (Nat.mul_le_mul_left _ bound).trans (by rw [← mul_assoc];exact bertrand_main_inequality large)

theorem close_prime (n : ℕ) (hn : 6 ≤ n) :
    ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2*n-2 := by
  by_cases big : 512 ≤ n
  · exact improved n big
  by_cases h7 : n < 7
  · exact ⟨7,by norm_num,h7,by omega⟩
  by_cases h11 : n < 11
  · exact ⟨11,by norm_num,h11,by omega⟩
  by_cases h19 : n < 19
  · exact ⟨19,by norm_num,h19,by omega⟩
  by_cases h31 : n < 31
  · exact ⟨31,by norm_num,h31,by omega⟩
  by_cases h59 : n < 59
  · exact ⟨59,by norm_num,h59,by omega⟩
  by_cases h113 : n < 113
  · exact ⟨113,by norm_num,h113,by omega⟩
  by_cases h223 : n < 223
  · exact ⟨223,by norm_num,h223,by omega⟩
  by_cases h443 : n < 443
  · exact ⟨443,by norm_num,h443,by omega⟩
  exact ⟨521,by norm_num,by omega,by omega⟩

theorem total_bound (n : ℕ) (hn : 7 ≤ n) : (n-1)*((∑ q ∈ primesLE n, primorial (q-1)) + 3) < 2*primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 14
    · interval_cases n <;> decide
    obtain ⟨p,pp,lo,hi⟩ := close_prime (n/2+1) (by omega)
    have hp := mem_primesLE.mpr (show p ≤ n ∧ p.Prime from ⟨by omega,pp⟩)
    let r := (primesLE n).max' ⟨p,hp⟩
    have hr : r ∈ primesLE n := max'_mem _ _
    obtain ⟨le,rp⟩ := mem_primesLE.mp hr
    have pr : p ≤ r := le_max' _ _ hp
    have eq : primesLE n = primesLE r := by
      apply Subset.antisymm _ (primesLE_mono le)
      exact fun q h => mem_primesLE.mpr ⟨le_max' _ _ h,(mem_primesLE.mp h).2⟩
    have eq' : primesLE r = insert r (primesLE (r-1)) := by
      have e := primesLE_succ (r-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r),if_pos rp] at e
      exact e
    have t : ((∑ q ∈ primesLE n, primorial (q-1)) + 3) = primorial (r-1) + ((∑ q ∈ primesLE (r-1), primorial (q-1)) + 3) := by
      rw [eq,eq',sum_insert,add_assoc]
      simp only [mem_primesLE]
      omega
    have e : primorial n = r * primorial (r-1) := by
      rw [primorial_eq_prod_primesLE,eq,← primorial_eq_prod_primesLE,prime_primorial _ rp]
    have prev := ih (r-1) (by omega) (by omega)
    have less : (n-1) ≤ 2*(r-1-1) := by omega
    rw [t,e]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ less) ?_
    have z : (r-1-1) * primorial (r-1) + 2 * primorial (r-1) = r * primorial (r-1) := by
      rw [← add_mul,show r-1-1+2=r by omega]
    rw [mul_add,mul_assoc,mul_assoc]
    omega

lemma cubic (n : ℕ) (hn : 13 ≤ n) : 2*(n+1)^3 ≤ primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 26
    · interval_cases n <;> decide
    obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
    have h := ih (p-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hp.one_lt.le] at h
    have g := primorial_mono (show p ≤ n by omega)
    rw [prime_primorial p hp] at g
    calc
      _ ≤ 2*(2*p)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 8*(2*p^3) := by ring
      _ ≤ p * primorial (p-1) := Nat.mul_le_mul (by omega) h
      _ ≤ _ := g

theorem room (P : ℕ) (pp : P.Prime) (big : 13 ≤ P) :
    (P-2)*(((∑ q ∈ primesLE (P-1), primorial (q-1)) + 3) + 4*P) < 2*primorial (P-1) := by
  by_cases small : P < 17
  · interval_cases P <;> decide
  let n := P-1
  have hn : 16 ≤ n := by omega
  have even : n % 2 = 0 := by have := pp.eq_two_or_odd;omega
  obtain ⟨p,hp,lo,hi⟩ := close_prime (n/2+1) (by omega)
  have mem := mem_primesLE.mpr (show p ≤ n ∧ p.Prime from ⟨by omega,hp⟩)
  let r := (primesLE n).max' ⟨p,mem⟩
  have hr : r ∈ primesLE n := max'_mem _ _
  obtain ⟨le,rp⟩ := mem_primesLE.mp hr
  have pr : p ≤ r := le_max' _ _ mem
  have eq : primesLE n = primesLE r := by
    apply Subset.antisymm _ (primesLE_mono le)
    exact fun q h => mem_primesLE.mpr ⟨le_max' _ _ h,(mem_primesLE.mp h).2⟩
  have eq' : primesLE r = insert r (primesLE (r-1)) := by
    have e := primesLE_succ (r-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r),if_pos rp] at e
    exact e
  have t : ((∑ q ∈ primesLE n, primorial (q-1)) + 3) = primorial (r-1) + ((∑ q ∈ primesLE (r-1), primorial (q-1)) + 3) := by
    rw [eq,eq',sum_insert,add_assoc]
    simp only [mem_primesLE]
    omega
  have e : primorial n = r * primorial (r-1) := by
    rw [primorial_eq_prod_primesLE,eq,← primorial_eq_prod_primesLE,prime_primorial _ rp]
  have prev := total_bound (r-1) (by omega)
  have less : n ≤ 2*(r-1-1) := by omega
  have first : n*((∑ q ∈ primesLE n, primorial (q-1)) + 3) < 2*primorial n := by
    rw [t,e]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ less) ?_
    have z : (r-1-1) * primorial (r-1) + 2 * primorial (r-1) = r * primorial (r-1) := by
      rw [← add_mul,show r-1-1+2=r by omega]
    rw [mul_add,mul_assoc,mul_assoc]
    omega
  have square := cubic n (by omega)
  rw [show n+1=P by omega] at square
  have tiny : (P-2)*(n*(4*P)) ≤ 2*primorial n := by
    calc
      _ ≤ P*(P*(4*P)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
      _ = 2*(2*P^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ square
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  have h := Nat.mul_lt_mul_of_pos_left first (show 0 < P-2 by omega)
  have z : n * (2 * primorial n) = (P-2) * (2 * primorial n) + 2 * primorial n := by
    rw [← succ_mul,show (P-2).succ=n by omega]
  change n*((P-2)*(((∑ q ∈ primesLE n, primorial (q-1)) + 3) + 4*P)) < n*(2*primorial n)
  rw [z,mul_left_comm n,mul_add n,mul_add]
  exact Nat.add_lt_add_of_lt_of_le h tiny

lemma upper_odd {k P : ℕ} (odd : ¬ 2 ∣ k) (hsquare : Squarefree k)
    (hit : P ∈ k.primeFactors) (maximal : ∀ p ∈ k.primeFactors, p ≤ P) :
    primorialLog k + 4 ≤ primorial (P-1) + ((∑ q ∈ primesLE (P-1), primorial (q-1)) + 3) := by
  have pp := prime_of_mem_primeFactors hit
  have ne : 2 ∉ k.primeFactors := fun h => odd (Nat.dvd_of_mem_primeFactors h)
  have sub : insert 2 k.primeFactors ⊆ primesLE P := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact mem_primesLE.mpr ⟨pp.two_le,prime_two⟩
    · exact mem_primesLE.mpr ⟨maximal _ h,prime_of_mem_primeFactors h⟩
  have le : (∑ p ∈ insert 2 k.primeFactors, primorial (p-1)) ≤
      ∑ p ∈ primesLE P, primorial (p-1) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have e := primesLE_succ (P-1)
  rw [Nat.sub_add_cancel pp.one_lt.le,if_pos pp] at e
  have absent : P ∉ primesLE (P-1) := by
    simp only [mem_primesLE]
    have := pp.pos
    omega
  rw [sum_insert ne, e, sum_insert absent,show primorial (2-1) = 1 by decide] at le
  have small : primorialLog k ≤ ∑ p ∈ k.primeFactors, primorial (p-1) := by
    apply sum_le_sum
    intro p _
    simpa using Nat.mul_le_mul_right (primorial (p-1)) (hsquare.natFactorization_le_one p)
  omega

lemma squeeze {P B H d m a S : ℕ} (pp : P.Prime) (big : 13 ≤ P)
    (low : B ≤ m) (high : m ≤ B + S) (slack : (P-2)*(S+4*P) < 2*B)
    (pos : 0 < H) (pa : 0 < a) (ad : a ≤ 2*d) (odd : ¬ 2 ∣ H*d)
    (eq : P*B = H*(d*m+a*a)) : False := by
  have lt : H*d < P := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    rw [eq,mul_add H,←mul_assoc H d]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ low)
      (Nat.lt_add_of_pos_right (Nat.mul_pos pos (Nat.mul_pos pa pa)))
  have gap : H*d ≤ P-2 := by have := pp.eq_two_or_odd; omega
  have bound : a*a ≤ d*(4*P) := by
    have le : d ≤ H*d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ H from pos)
    calc
      _ ≤ (2*d)*(2*P) := Nat.mul_le_mul ad (by omega)
      _ = _ := by ring
  have lim : P*B < P*B := by
    calc
      _ = H*(d*m+a*a) := eq
      _ ≤ H*(d*(B+S)+d*(4*P)) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left d high) bound)
      _ = H*d*(B+(S+4*P)) := by ring
      _ ≤ (P-2)*(B+(S+4*P)) := Nat.mul_le_mul_right _ gap
      _ < (P-2)*B+2*B := by rw [mul_add (P-2) B]; exact Nat.add_lt_add_left slack _
      _ = P*B := by rw [← add_mul,Nat.sub_add_cancel pp.two_le]
  exact lt_irrefl _ lim

theorem single_outside {k P a t H : ℕ} (odd : ¬ 2 ∣ k) (hsquare : Squarefree k)
    (hit : P ∈ k.primeFactors) (maximal : ∀ p ∈ k.primeFactors, p ≤ P) (large : 13 ≤ P)
    (fix : A373842 k = k) (eq : primorialLog k = a*t) (ht : t.Prime)
    (even : 2 ∣ a) (fac : primorial P = a*H*k) : False := by
  have pp := prime_of_mem_primeFactors hit
  have pos := primorial_pos P
  rw [fac] at pos
  have hp : 0 < H := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
  have ap : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
  have not4 : ¬ 4 ∣ a*H := by
    intro h
    have h' : 2*2 ∣ primorial P := by rw [fac];exact dvd_mul_of_dvd_left h _
    exact (by decide : ¬ IsUnit (2 : ℕ)) (squarefree_primorial _ 2 h')
  have hh : ¬ 2 ∣ H := fun h => not4 (Nat.mul_dvd_mul even h)
  have da : a ≤ 2*arithDeriv a ∧ ¬ 2 ∣ arithDeriv a := by
    obtain ⟨b,rfl⟩ := even
    have bn : b ≠ 0 := fun e => by simp [e] at ap
    rw [arithDeriv_mul (by decide) bn, prime_one prime_two,one_mul]
    have nb : ¬ 2 ∣ b := fun h => not4 (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 2) h) H)
    omega
  have up := upper_odd odd hsquare hit maximal
  apply squeeze pp large (log_lb hit) (S:=((∑ q ∈ primesLE (P-1), primorial (q-1)) + 3)) (by omega) (room P pp large)
    hp ap da.1 (fun h => (prime_two.dvd_mul.mp h).elim hh da.2)
  unfold A373842 at fix
  rw [eq,arithDeriv_mul ap.ne' ht.ne_zero,prime_one ht] at fix
  rw [←prime_primorial P pp,fac,eq,←fix]
  ring

lemma to_primorial {n P : ℕ} (hsquare : Squarefree n)
    (support : ∀ p ∈ n.primeFactors, p ≤ P) : n ∣ primorial P := by
  have sub : n.primeFactors ⊆ primesLE P := fun p h =>
    mem_primesLE.mpr ⟨support p h,prime_of_mem_primeFactors h⟩
  have dv := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub
  rwa [Nat.prod_primeFactors_of_squarefree hsquare,←primorial_eq_prod_primesLE] at dv

theorem two_outside {k P : ℕ} (nk : NoPP k) (odd : ¬ 2 ∣ k) (hsquare : Squarefree k)
    (hit : P ∈ k.primeFactors) (maximal : ∀ p ∈ k.primeFactors, p ≤ P) (large : 13 ≤ P)
    (fix : A373842 k = k) (sm : Squarefree (primorialLog k)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ P < q ∧ q < r ∧ q*r ∣ primorialLog k := by
  let m := primorialLog k
  have mg : 2 < m := by
    have z := primorial_mono (show 3 ≤ P-1 by omega)
    rw [show primorial 3 = 6 by decide] at z
    exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 2 < 6) z) (log_lb hit)
  have nz : m ≠ 0 := by omega
  have ev : 2 ∣ m := by
    apply Finset.dvd_sum
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have np : p ≠ 2 := by
      rintro rfl
      exact odd (Nat.dvd_of_mem_primeFactors hp)
    exact dvd_mul_of_dvd_right (prime_two.dvd_primorial_iff.mpr (by omega)) _
  have two := Nat.mem_primeFactors.mpr ⟨prime_two,ev,nz⟩
  let t := m.primeFactors.max' ⟨2,two⟩
  have ht : t ∈ m.primeFactors := max'_mem _ _
  obtain ⟨pt,dt,_⟩ := Nat.mem_primeFactors.mp ht
  have ma : ∀ p ∈ m.primeFactors, p ≤ t := fun p h => Finset.le_max' _ _ h
  have gt : 2 < t := by
    by_contra! le
    have small := to_primorial sm (P:=2) (fun p h => (ma p h).trans le)
    rw [primorial_two] at small
    exact (not_le_of_gt mg) (Nat.le_of_dvd (by decide) small)
  let a := m/t
  have eq : m = a*t := (Nat.div_mul_cancel dt).symm
  have an : a ≠ 0 := by intro e;rw [e,zero_mul] at eq;exact nz eq
  have da : a ∣ m := ⟨t,eq⟩
  have sa := Squarefree.squarefree_of_dvd da sm
  have ae : 2 ∣ a := by
    rw [eq,prime_two.dvd_mul] at ev
    exact ev.resolve_right (by have := pt.eq_two_or_odd;omega)
  have co : a.Coprime k := by
    apply Nat.coprime_of_dvd
    intro q hq ha hd
    have hqm := dvd_trans ha da
    have u := drop_digit nz hq hqm (by change NoPP (A373842 k);rw [fix]; exact nk)
    change m.factorization q = (A373842 k).factorization q + 1 at u
    rw [fix] at u
    have := digit_pos (Nat.mem_primeFactors.mpr ⟨hq,hd,(Nat.mem_primeFactors.mp hit).2.2⟩)
    have lim : m.factorization q ≤ 1 := sm.natFactorization_le_one q
    omega
  by_cases smooth : ∀ p ∈ a.primeFactors, p ≤ P
  · obtain ⟨H,hH⟩ := co.mul_dvd_of_dvd_of_dvd (to_primorial sa smooth) (to_primorial hsquare maximal)
    rw [mul_right_comm] at hH
    exact (single_outside odd hsquare hit maximal large fix eq pt ae hH).elim
  push Not at smooth
  obtain ⟨q,hq,lo⟩ := smooth
  have qp := Nat.prime_of_mem_primeFactors hq
  have dq := Nat.dvd_of_mem_primeFactors hq
  have d : q*t ∣ m := by rw [eq]; exact Nat.mul_dvd_mul_right dq t
  have le := ma q (Nat.mem_primeFactors.mpr ⟨qp,dvd_trans dq da,nz⟩)
  have ne : q ≠ t := by
    rintro rfl
    exact qp.ne_one (Nat.isUnit_iff.mp (sm _ d))
  exact ⟨q,t,qp,pt,lo,lt_of_le_of_ne le ne,d⟩

lemma short_base {k : ℕ} (odd : ¬ 2 ∣ k) (hsquare : Squarefree k)
    (fix : A373842 k = k) (sm : Squarefree (primorialLog k))
    (small : ∀ p ∈ k.primeFactors, p < 13) : k = 5 := by
  have sub : k.primeFactors ⊆ ({3,5,7,11} : Finset ℕ) := by
    intro p h
    have mp := Nat.mem_primesLE.mpr (show p ≤ 12 ∧ p.Prime from
      ⟨Nat.le_of_lt_succ (small p h),Nat.prime_of_mem_primeFactors h⟩)
    rw [show primesLE 12 = {2,3,5,7,11} by decide,mem_insert] at mp
    exact mp.resolve_left (fun e => odd (e ▸ Nat.dvd_of_mem_primeFactors h))
  have red : primorialLog k = ∑ p ∈ k.primeFactors, primorial (p-1) := by
    apply sum_congr rfl
    intro p h
    have e := le_antisymm (hsquare.natFactorization_le_one p) (digit_pos h)
    rw [e,one_mul]
  have calcD : arithDeriv (primorialLog k) =
      ∑ p ∈ (primorialLog k).primeFactors, primorialLog k / p := by
    apply sum_congr rfl
    intro p h
    have e := le_antisymm (sm.natFactorization_le_one p) (digit_pos h)
    rw [e,one_mul]
  have check : ∀ s ∈ ({3,5,7,11} : Finset ℕ).powerset,
      let m := ∑ q ∈ s, primorial (q-1)
      (∑ p ∈ m.primeFactors, m/p) = (∏ q ∈ s, q) → (∏ q ∈ s, q) = 5 := by
    decide +kernel
  have h := check k.primeFactors (mem_powerset.mpr sub)
  dsimp only at h
  rw [←red,← calcD,Nat.prod_primeFactors_of_squarefree hsquare] at h
  exact h fix

lemma dpow {q : ℕ} (pq : q.Prime) (e : ℕ) :
    arithDeriv (q^(e+1)) = (e+1)*q^e := by
  induction e with
  | zero => simp [prime_one pq]
  | succ e ih =>
    rw [pow_succ,arithDeriv_mul (pow_ne_zero _ pq.ne_zero) pq.ne_zero,ih,prime_one pq,pow_succ]
    ring

lemma repeat_case (exclude : H3) {k : ℕ} (nk : NoPP k)
    (fix : A373842 k = k) (nz : primorialLog k ≠ 0) (rep : ¬ Squarefree (primorialLog k)) : False := by
  rw [Nat.squarefree_iff_factorization_le_one nz] at rep
  push Not at rep
  obtain ⟨q,g⟩ := rep
  have hit : q ∈ (primorialLog k).primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hit
  unfold A373842 at fix
  have e := drop_digit nz pq dq (by rw [fix];exact nk)
  rw [fix] at e
  have hk : q ∣ k := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at e
    omega
  have d := Nat.ordProj_dvd (primorialLog k) q
  rw [e] at d
  obtain ⟨b,eq⟩ := d
  have bn : b ≠ 0 := fun x => nz (by rw [eq,x,mul_zero])
  have unit : ¬ q ∣ b := by
    intro h
    apply Nat.pow_succ_factorization_not_dvd nz pq
    rw [e,pow_succ,eq]
    exact Nat.mul_dvd_mul_left _ h
  have output : k = q^(k.factorization q) * ((k.factorization q+1)*b + q*arithDeriv b) := by
    rw [eq,arithDeriv_mul (pow_ne_zero _ pq.ne_zero) bn,dpow pq,pow_succ] at fix
    calc
      k = _ := fix.symm
      _ = _ := by ring
  have limit : k.factorization q + 1 < q := by
    by_contra! ge
    apply nk q pq
    by_cases h : k.factorization q ≥ q
    · exact Nat.pow_dvd_of_le_of_pow_dvd h (Nat.ordProj_dvd _ _)
    have eq' : k.factorization q+1=q := by omega
    conv => rhs;rw [output]
    rw [show q^q = q^(k.factorization q)*q by rw [←pow_succ,eq']]
    apply Nat.mul_dvd_mul_left
    rw [eq']
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  exact exclude k b q nk pq hk unit limit eq output


lemma simple_case (exclude : H2) {k : ℕ} (nk : NoPP k)
    (fix : A373842 k = k) (nz : primorialLog k ≠ 0) (sm : Squarefree (primorialLog k))
    (other : 2 ∣ k ∨ ¬ Squarefree k) : False := by
  have kn : k ≠ 0 := by intro e;exact nk 2 prime_two (by rw [e]; exact dvd_zero _)
  unfold A373842 at fix
  let m := primorialLog k
  have co : m.Coprime k := by
    apply Nat.coprime_of_dvd
    intro p hp hd hk
    have e := drop_digit nz hp hd (by rw [fix]; exact nk)
    rw [fix] at e
    have := digit_pos (Nat.mem_primeFactors.mpr ⟨hp,hk,kn⟩)
    have := sm.natFactorization_le_one p
    omega
  have non : m.primeFactors.Nonempty := by
    by_contra bad
    have z := Finset.not_nonempty_iff_eq_empty.mp bad
    change arithDeriv m = k at fix
    simp [arithDeriv,z] at fix
    exact kn fix.symm
  let r := m.primeFactors.max' non
  have hr : r ∈ m.primeFactors := max'_mem _ _
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨b,eq⟩ := d
  rw [mul_comm] at eq
  have bn : b ≠ 0 := fun h => nz (eq.trans (by rw [h,zero_mul]))
  have lt : ∀ p ∈ b.primeFactors, p < r := by
    intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    have pd := Nat.dvd_of_mem_primeFactors h
    have pm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp,by rw [eq];exact dvd_mul_of_dvd_left pd _,nz⟩
    apply lt_of_le_of_ne (Finset.le_max' _ _ pm)
    intro e
    change p = r at e
    have h' : p*p ∣ m := by rw [eq,←e];exact Nat.mul_dvd_mul_right pd p
    exact hp.ne_one (Nat.isUnit_iff.mp (sm _ h'))
  apply exclude k b r nk other sm co pr lt eq
  change arithDeriv m = k at fix
  rw [eq,arithDeriv_mul bn pr.ne_zero,prime_one pr] at fix
  rw [←fix]
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a391938.main := by
  intro long simple rep k _ ne
  refine ⟨fun ⟨nk,le⟩ => ⟨nk,lt_of_le_of_ne le ?_⟩,fun ⟨nk,lt⟩ => ⟨nk,lt.le⟩⟩
  intro e
  have fix := e.symm
  have nz : primorialLog k ≠ 0 := by
    intro h
    unfold A373842 at fix
    rw [h] at fix
    have z : k = 0 := by simpa [arithDeriv] using fix.symm
    exact nk 2 prime_two (by rw [z]; exact dvd_zero _)
  by_cases sm : Squarefree (primorialLog k)
  · by_cases other : 2 ∣ k ∨ ¬ Squarefree k
    · exact simple_case simple nk fix nz sm other
    push Not at other
    obtain ⟨odd,hsquare⟩ := other
    by_cases small : ∀ p ∈ k.primeFactors, p < 13
    · exact ne (short_base odd hsquare fix sm small)
    push Not at small
    obtain ⟨p,hp,big⟩ := small
    let P := k.primeFactors.max' ⟨p,hp⟩
    have hit : P ∈ k.primeFactors := max'_mem _ _
    have mx : ∀ x ∈ k.primeFactors, x ≤ P := fun x h => le_max' _ _ h
    obtain ⟨q,r,pq,pr,lo,lt,d⟩ := two_outside nk odd hsquare hit mx (big.trans (mx p hp)) fix sm
    obtain ⟨b,eq⟩ := d
    rw [mul_comm] at eq
    have bn : b ≠ 0 := fun h => nz (eq.trans (by rw [h,zero_mul]))
    apply long k b q r nk odd hsquare sm pq pr lt (fun x h => lt_of_le_of_lt (mx x h) lo) eq
    unfold A373842 at fix
    rw [eq,arithDeriv_mul bn (mul_ne_zero pq.ne_zero pr.ne_zero),
        arithDeriv_mul pq.ne_zero pr.ne_zero,prime_one pq,prime_one pr] at fix
    rw [←fix]
    ring
  · exact repeat_case rep nk fix nz sm

end OMA.R_oeis_a391938_R3
