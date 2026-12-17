import OMAStatements.S_oeis_a393840

/-!
# A393840 and prime factors of Fermat numbers

The registered sequence counts distinct prime factors attaining the minimum of
v₂(p − 1). The parity theorem of M. Křížek and J. Chleboun, Math. Bohem.
119 (1994), Theorem 10, counts those factors with multiplicity.
https://dml.cz/bitstream/handle/10338.dmlcz/126115/MathBohem_119-1994-4_11.pdf#page=8

For an even total of at least four prime factors, we prove the desired bound
when the valuations differ or when at least two factors are lost on removing
repetitions. A single repetition yields a squared base-two Wieferich divisor.
Three explicit divisors establish the bound at index twelve independently of
the unknown cofactor. Three minimum-valuation divisors of multiplicity one
force a fourth distinct minimum at index twelve. In the presence of the
second conjecture, any later Fermat number with at most four factors forces
a drop. Five factors can avoid such a drop only in a squarefree pattern with
four minimum primes. At index thirteen three known primes exceed the minimum
valuation. Monotonicity would require at least three distinct prime divisors
of the 2391-digit cofactor after removing the four published factors. In fact
it would have at least four different primes of valuation 15 or three of
valuation 16. The inequality holds through index thirteen. The remaining cases are H1–H3.
Factor data: http://www.prothsearch.com/fermat.html

Lean formalization: @TheBeems. Additional reuse credit appears below.
-/

namespace OMA.R_oeis_a393840_R1

open OMA.S_oeis_a393840

private theorem valuationTwo_dvd_iff {k x : ℕ} (hx : x ≠ 0) :
    2 ^ k ∣ x ↔ k ≤ padicValNat 2 x := by
  rw [padicValNat_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) k x]
  simp only [hx, false_or]

theorem min_val_le {n p : ℕ} (hp : p ∈ (Nat.fermatNumber n).primeFactors) :
    A228845 n ≤ padicValNat 2 (p - 1) := by
  unfold A228845
  exact Nat.sInf_le (show padicValNat 2 (p - 1) ∈
    {m : ℕ | ∃ q ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (q - 1) = m}
    from ⟨p, hp, rfl⟩)

theorem min_val_attained (n : ℕ) :
    ∃ p ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (p - 1) = A228845 n := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr
    (lt_trans (by decide : 1 < 2) (Nat.two_lt_fermatNumber n))
  have hne : {m : ℕ | ∃ q ∈ (Nat.fermatNumber n).primeFactors,
      padicValNat 2 (q - 1) = m}.Nonempty := ⟨_, p, hp, rfl⟩
  exact Nat.sInf_mem hne

theorem min_val_pos (n : ℕ) : 0 < A228845 n := by
  obtain ⟨p, hp, hmin⟩ := min_val_attained n
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := (Nat.odd_fermatNumber n).ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp1 : 1 < p := hprime.one_lt
  have hdvd : 2 ^ 1 ∣ p - 1 := by
    rw [pow_one]
    exact even_iff_two_dvd.mp (hprime.even_sub_one hp2)
  have hpos := (valuationTwo_dvd_iff (show p - 1 ≠ 0 by omega)).mp hdvd
  omega

theorem factor_mod {n p : ℕ} (hp : p ∈ (Nat.fermatNumber n).primeFactors) :
    p ≡ (if padicValNat 2 (p - 1) = A228845 n then 1 + 2 ^ A228845 n else 1)
      [MOD 2 ^ (A228845 n + 1)] := by
  have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hne : p - 1 ≠ 0 := by omega
  have hle := min_val_le hp
  by_cases he : padicValNat 2 (p - 1) = A228845 n
  · simp only [if_pos he]
    obtain ⟨t, ht⟩ := (valuationTwo_dvd_iff hne).mpr hle
    have hodd : Odd t := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨q, hq⟩
      have hdvd : 2 ^ (A228845 n + 1) ∣ p - 1 := by
        refine ⟨q, ?_⟩
        rw [ht, hq, pow_succ]
        ring
      have hnext := (valuationTwo_dvd_iff hne).mp hdvd
      omega
    obtain ⟨q, hq⟩ := hodd
    have hrepr : p = (1 + 2 ^ A228845 n) + 2 ^ (A228845 n + 1) * q := by
      calc
        p = (p - 1) + 1 := by omega
        _ = _ := by
          rw [ht, hq, pow_succ]
          ring
    have hbound : 1 + 2 ^ A228845 n ≤ p := by
      rw [hrepr]
      exact Nat.le_add_right _ _
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hbound).mpr
    exact ⟨q, by rw [hrepr, Nat.add_sub_cancel_left]⟩
  · simp only [if_neg he]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mpr
    exact (valuationTwo_dvd_iff hne).mpr (by omega)

theorem fermat_mod {n p : ℕ} (hp : p ∈ (Nat.fermatNumber n).primeFactors)
    (hproper : p < Nat.fermatNumber n) :
    Nat.fermatNumber n ≡ 1 [MOD 2 ^ (A228845 n + 1)] := by
  have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hdiv : 2 ^ A228845 n ∣ p - 1 :=
    (valuationTwo_dvd_iff (show p - 1 ≠ 0 by omega)).mpr (min_val_le hp)
  have hpow := Nat.le_of_dvd (show 0 < p - 1 by omega) hdiv
  have hlt : 2 ^ A228845 n < 2 ^ (2 ^ n) := by
    unfold Nat.fermatNumber at hproper
    omega
  have hex : A228845 n + 1 ≤ 2 ^ n :=
    Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : (1 : ℕ) < 2)).mp hlt)
  have hdivF : 2 ^ (A228845 n + 1) ∣ 2 ^ (2 ^ n) := by
    refine ⟨2 ^ (2 ^ n - (A228845 n + 1)), ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hex]
  have hbound : 1 ≤ Nat.fermatNumber n :=
    le_trans (by decide : 1 ≤ 2) (Nat.two_lt_fermatNumber n).le
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' hbound).mpr
  simpa only [Nat.fermatNumber, Nat.add_sub_cancel] using hdivF

/-- A product congruent to one has an even number of factors with residue 1 + 2^k. -/
theorem parity_of_two_residues (k : ℕ) (hk : 0 < k) (L : List ℕ)
    (hprod : L.prod ≡ 1 [MOD 2 ^ (k + 1)])
    (hres : ∀ p ∈ L, p ≡
      (if padicValNat 2 (p - 1) = k then 1 + 2 ^ k else 1) [MOD 2 ^ (k + 1)]) :
    Even ((L.filter (fun p => decide (padicValNat 2 (p - 1) = k))).length) := by
  let M : ℕ := 2 ^ (k + 1)
  let t : ZMod M := ((2 ^ k : ℕ) : ZMod M)
  let marked (p : ℕ) : Bool := decide (padicValNat 2 (p - 1) = k)
  have ht : t * t = 0 := by
    change ((2 ^ k : ℕ) : ZMod M) * ((2 ^ k : ℕ) : ZMod M) = 0
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
    exact pow_dvd_pow 2 (show k + 1 ≤ k + k by omega)
  have expand (A : List ℕ)
      (hA : ∀ p ∈ A, p ≡
        (if padicValNat 2 (p - 1) = k then 1 + 2 ^ k else 1) [MOD M]) :
      (A.prod : ZMod M) = 1 + ((A.filter marked).length : ZMod M) * t := by
    induction A with
    | nil => simp
    | cons p A ih =>
      have hRest (q : ℕ) (hq : q ∈ A) := hA q (List.mem_cons_of_mem _ hq)
      have hp := (ZMod.natCast_eq_natCast_iff _ _ M).mpr (hA p List.mem_cons_self)
      by_cases hMark : padicValNat 2 (p - 1) = k
      · have hp' : (p : ZMod M) = 1 + t := by simpa [t, hMark] using hp
        have hLen : ((p :: A).filter marked).length = (A.filter marked).length + 1 := by
          simp [marked, hMark]
        rw [List.prod_cons, Nat.cast_mul, hp', ih hRest, hLen, Nat.cast_add, Nat.cast_one]
        calc
          (1 + t) * (1 + ((A.filter marked).length : ZMod M) * t) =
              1 + (((A.filter marked).length : ZMod M) + 1) * t +
                ((A.filter marked).length : ZMod M) * (t * t) := by ring
          _ = _ := by simp [ht]
      · have hp' : (p : ZMod M) = 1 := by simpa [hMark] using hp
        have hLen : ((p :: A).filter marked).length = (A.filter marked).length := by simp [marked, hMark]
        rw [List.prod_cons, Nat.cast_mul, hp', ih hRest, hLen, one_mul]
  have hProdCast : (L.prod : ZMod M) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff L.prod 1 M).mpr hprod
  have hex := expand L hres
  rw [hProdCast] at hex
  have hzero : ((L.filter marked).length : ZMod M) * t = 0 := add_eq_left.mp hex.symm
  have hdiv : M ∣ (L.filter marked).length * 2 ^ k := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul]
    exact hzero
  have hcancel : 2 * 2 ^ k ∣ (L.filter marked).length * 2 ^ k := by
    simpa only [M, pow_succ'] using hdiv
  change Even ((L.filter marked).length)
  exact even_iff_two_dvd.mpr ((mul_dvd_mul_iff_right (by positivity : (2 : ℕ) ^ k ≠ 0)).mp hcancel)

theorem count_distinct_le (n : ℕ) : a n ≤ (Nat.fermatNumber n).primeFactors.card := by
  unfold a
  exact Finset.card_filter_le _ _

/-- A proper prime factor allows the congruence argument to count the minimum
valuation with multiplicity. -/
theorem count_le_even_weight (n : ℕ) {q : ℕ}
    (hq : q ∈ (Nat.fermatNumber n).primeFactors) (hproper : q < Nat.fermatNumber n) :
    let c := ((Nat.fermatNumber n).primeFactorsList.filter
      (fun p => decide (padicValNat 2 (p - 1) = A228845 n))).length
    Even c ∧ a n ≤ c ∧ c ≤ A046052 n := by
  let L : List ℕ := (Nat.fermatNumber n).primeFactorsList
  let marked (p : ℕ) : Bool := decide (padicValNat 2 (p - 1) = A228845 n)
  have hF : 0 < Nat.fermatNumber n := (by decide : 0 < 2).trans (Nat.two_lt_fermatNumber n)
  have hProd : L.prod ≡ 1 [MOD 2 ^ (A228845 n + 1)] := by
    change (Nat.fermatNumber n).primeFactorsList.prod ≡ 1 [MOD 2 ^ (A228845 n + 1)]
    rw [Nat.prod_primeFactorsList hF.ne']
    exact fermat_mod hq hproper
  have hFactor : ∀ p ∈ L, p ≡
      (if padicValNat 2 (p - 1) = A228845 n then 1 + 2 ^ A228845 n else 1)
      [MOD 2 ^ (A228845 n + 1)] := by
    intro p hp
    exact factor_mod (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have heven : Even ((L.filter marked).length) :=
    parity_of_two_residues (A228845 n) (min_val_pos n) L hProd hFactor

  have hFiltered :
      (L.filter marked).toFinset =
        (Nat.fermatNumber n).primeFactors.filter (fun p => padicValNat 2 (p - 1) = A228845 n) := by
    ext p
    simp only [L, List.mem_toFinset, List.mem_filter, Finset.mem_filter, marked, decide_eq_true_eq,
      Nat.mem_primeFactors_iff_mem_primeFactorsList]
  have hCard : a n ≤ (L.filter marked).length := by
    unfold a
    rw [← hFiltered]
    exact List.toFinset_card_le _
  have hSplit : L.length = (L.filter marked).length + (L.filter (fun p => !marked p)).length :=
    List.length_eq_length_filter_add (l := L) marked
  change Even ((L.filter marked).length) ∧ a n ≤ (L.filter marked).length ∧
    (L.filter marked).length ≤ L.length
  exact ⟨heven, hCard, by omega⟩

theorem few_factors (n : ℕ) (h : A046052 n ≤ 3) : a n ≤ 2 := by
  by_cases hPrime : (Nat.fermatNumber n).Prime
  · have hc := count_distinct_le n
    rw [hPrime.primeFactors, Finset.card_singleton] at hc
    omega
  · have hF : 1 < Nat.fermatNumber n := (by decide : 1 < 2).trans (Nat.two_lt_fermatNumber n)
    obtain ⟨q, hqP, hqD⟩ := Nat.exists_prime_and_dvd (show Nat.fermatNumber n ≠ 1 by omega)
    have hproper : q < Nat.fermatNumber n := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqD) ?_
      intro hqeq
      exact hPrime (hqeq ▸ hqP)
    have hq : q ∈ (Nat.fermatNumber n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqP, hqD, by omega⟩
    obtain ⟨⟨j, hj⟩, hCount, hTotal⟩ := count_le_even_weight n hq hproper
    omega

/-- If the minimal valuation does not occur at every prime, the complementary part of
the prime factorization has even positive length, counted with multiplicity. -/
theorem mixed_valuation_bound (n m : ℕ) (hm : 1 < m) (hΩ : A046052 n = 2 * m)
    (hmix : ∃ q ∈ (Nat.fermatNumber n).primeFactors,
      padicValNat 2 (q - 1) ≠ A228845 n) : a n + 1 < A046052 n := by
  let L : List ℕ := (Nat.fermatNumber n).primeFactorsList
  let marked (p : ℕ) : Bool := decide (padicValNat 2 (p - 1) = A228845 n)
  let c : ℕ := (L.filter marked).length
  obtain ⟨q, hq, hqne⟩ := hmix
  have hF : 0 < Nat.fermatNumber n := (by decide : 0 < 2).trans (Nat.two_lt_fermatNumber n)
  obtain ⟨hqP, hqD, _⟩ := Nat.mem_primeFactors.mp hq
  have hproper : q < Nat.fermatNumber n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hF hqD) ?_
    intro hqeq
    have hprime : (Nat.fermatNumber n).Prime := hqeq ▸ hqP
    have hone : A046052 n = 1 := ArithmeticFunction.cardFactors_apply_prime hprime
    omega
  have hWeight := count_le_even_weight n hq hproper
  change Even c ∧ a n ≤ c ∧ c ≤ L.length at hWeight
  obtain ⟨⟨j, hj⟩, hCard, _⟩ := hWeight

  have hqL : q ∈ L := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq
  have hOther : q ∈ L.filter (fun p => !marked p) :=
    List.mem_filter.mpr ⟨hqL, by simp [marked, hqne]⟩
  have hPos : 0 < (L.filter (fun p => !marked p)).length := by
    refine List.length_pos_iff.mpr ?_
    intro hempty
    simpa [hempty] using hOther
  have hSplit : L.length = c + (L.filter (fun p => !marked p)).length :=
    List.length_eq_length_filter_add (l := L) marked
  change L.length = 2 * m at hΩ
  have hOtherTwo : 2 ≤ (L.filter (fun p => !marked p)).length := by omega
  change a n + 1 < L.length
  omega

theorem count_eq_distinct_of_uniform (n : ℕ)
    (uniform : ∀ p ∈ (Nat.fermatNumber n).primeFactors,
      padicValNat 2 (p - 1) = A228845 n) :
    a n = (Nat.fermatNumber n).primeFactors.card := by
  unfold a
  rw [Finset.filter_eq_self.mpr uniform]

/-- At even multiplicity at least four, failure of the strict bound requires
uniform valuation and at most one excess factor counted with multiplicity. -/
theorem failure_iff_uniform_and_count (n m : ℕ) (hm : 1 < m) (hΩ : A046052 n = 2 * m) :
    (¬ (a n + 1 < A046052 n)) ↔
      (∀ p ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (p - 1) = A228845 n) ∧
        A046052 n ≤ (Nat.fermatNumber n).primeFactors.card + 1 := by
  constructor
  · intro hFailure
    have uniform : ∀ p ∈ (Nat.fermatNumber n).primeFactors,
        padicValNat 2 (p - 1) = A228845 n := by
      intro p hp
      by_contra hne
      exact hFailure (mixed_valuation_bound n m hm hΩ ⟨p, hp, hne⟩)
    refine ⟨uniform, ?_⟩
    rw [← count_eq_distinct_of_uniform n uniform]
    exact le_of_not_gt hFailure
  · rintro ⟨uniform, hcount⟩
    rw [count_eq_distinct_of_uniform n uniform]
    exact not_lt_of_ge hcount

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H1.R1.lean#L264-L277 (via LTS Wiki)
private lemma wieferich_from_power {q a e : ℕ} (hd : q^e ∣ 2^a+1) (ha : 2*a ∣ q-1) :
    q^e ∣ 2^(q-1)-1 := by
  obtain ⟨k,hk⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) (q^e)).mpr hd
  push_cast at hz
  have hn : (2:ZMod (q^e))^a = -1 := eq_neg_of_add_eq_zero_left hz
  have he : (2:ZMod (q^e))^(q-1) = 1 := by
    rw [hk, mul_comm 2 a, pow_mul, pow_mul, hn]
    norm_num
  have hcast : ((2^(q-1)-1:ℕ):ZMod (q^e))=0 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) _) : 1≤2^(q-1))]
    push_cast
    rw [he,sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/-- A deficit in distinct prime factors produces a squared Wieferich divisor. -/
theorem repeated_wieferich (n : ℕ) (h : (Nat.fermatNumber n).primeFactors.card < A046052 n) :
    ∃ p ∈ (Nat.fermatNumber n).primeFactors,
      p^2 ∣ Nat.fermatNumber n ∧ p^2 ∣ 2^(p-1)-1 := by
  let F := Nat.fermatNumber n
  have hF : 0 < F := (by decide : 0 < 3).trans_le (Nat.three_le_fermatNumber n)
  change F.primeFactors.card < F.primeFactorsList.length at h
  have nonsquarefree : ¬ Squarefree F := by
    intro hs
    have hn := (Nat.squarefree_iff_nodup_primeFactorsList hF.ne').mp hs
    have same : F.primeFactors.card = F.primeFactorsList.length := by
      rw [← Nat.toFinset_factors]
      exact List.toFinset_card_of_nodup hn
    exact (ne_of_lt h) same
  have hn : 1 < n := by
    by_contra! small
    change ¬ Squarefree (Nat.fermatNumber n) at nonsquarefree
    interval_cases n
    · exact nonsquarefree (show Squarefree (Nat.fermatNumber 0) from
        (by decide : (Nat.fermatNumber 0).Prime).squarefree)
    · exact nonsquarefree (show Squarefree (Nat.fermatNumber 1) from
        (by decide : (Nat.fermatNumber 1).Prime).squarefree)
  obtain ⟨p, hp, hpMul⟩ : ∃ p : ℕ, p.Prime ∧ p * p ∣ F := by
    by_contra none
    refine nonsquarefree (Nat.squarefree_iff_prime_squarefree.mpr ?_)
    intro q hq hqd
    exact none ⟨q, hq, hqd⟩
  have hpSq : p^2 ∣ Nat.fermatNumber n := by simpa only [F, pow_two] using hpMul
  have hpDvd : p ∣ Nat.fermatNumber n := (dvd_mul_right p p).trans hpMul
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt n p hn hp hpDvd
  have exponentDvd : 2 * 2 ^ n ∣ p - 1 := by
    refine ⟨2 * k, ?_⟩
    calc
      p - 1 = k * 2 ^ (n + 2) := by omega
      _ = (2 * 2 ^ n) * (2 * k) := by norm_num [pow_add] <;> ring
  refine ⟨p, hp.mem_primeFactors hpDvd hF.ne', hpSq, ?_⟩
  exact wieferich_from_power (by simpa only [Nat.fermatNumber] using hpSq) exponentDvd

theorem a_at_prime (n : ℕ) (h : (Nat.fermatNumber n).Prime) : a n = 1 := by
  obtain ⟨p, hp, he⟩ := min_val_attained n
  rw [h.primeFactors, Finset.mem_singleton] at hp
  subst p
  have hu : ∀ q ∈ (Nat.fermatNumber n).primeFactors,
      padicValNat 2 (q-1) = A228845 n := by
    intro q hq
    rw [h.primeFactors, Finset.mem_singleton] at hq
    simpa only [hq] using he
  rw [count_eq_distinct_of_uniform n hu, h.primeFactors, Finset.card_singleton]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem a_five : a 5 = 2 := by
  have hp : Nat.Prime 641 := by norm_num1
  have hq : Nat.Prime 6700417 := by norm_num1
  have hprod : Nat.fermatNumber 5 = 641 * 6700417 := by norm_num [Nat.fermatNumber]
  have hs : (Nat.fermatNumber 5).primeFactors = {641, 6700417} := by
    rw [hprod, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext u
    simp
  have hv : padicValNat 2 (641 - 1) = 7 := by decide +kernel
  have hw : padicValNat 2 (6700417 - 1) = 7 := by decide +kernel
  obtain ⟨p, hp', he⟩ := min_val_attained 5
  rw [hs] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  have hmin : A228845 5 = 7 := by
    rcases hp' with rfl | rfl
    · exact he.symm.trans hv
    · exact he.symm.trans hw
  rw [a, hs, hmin]
  decide +kernel

theorem not_monotone_of_later_prime {n : ℕ} (hn : 5 < n)
    (hp : (Nat.fermatNumber n).Prime) : ¬ Monotone a := by
  intro mono
  have hh := mono hn.le
  rw [a_five, a_at_prime n hp] at hh
  omega

-- Every prime divisor of F₁₂ is at least 2^14 + 1, so a nontrivial divisor below
-- the square of this bound is itself prime.
private theorem twelve_small_factor {d : ℕ} (hd₁ : 2 ≤ d) (hd₂ : d < 16385 ^ 2)
    (hd : d ∣ Nat.fermatNumber 12) : d ∈ (Nat.fermatNumber 12).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨?_, hd, ?_⟩
  · refine Nat.prime_def_le_sqrt.mpr ⟨hd₁, fun m hm hms hmd => ?_⟩
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt 12 q (by decide) hq
      (hqm.trans (hmd.trans hd))
    have hkn : k ≠ 0 := by
      intro he
      subst k
      simp only [zero_mul, zero_add] at hk
      exact hq.ne_one hk
    have hqmin : 16385 ≤ q := by
      change q = k * 16384 + 1 at hk
      omega
    have hql := Nat.le_of_dvd (show 0 < m by omega) hqm
    exact (not_le_of_gt (Nat.sqrt_lt'.mpr hd₂)) (hqmin.trans (hql.trans hms))
  · have := Nat.two_lt_fermatNumber 12
    omega

private theorem twelve_exact_valuation {p k : ℕ} (hp : 1 < p)
    (hd : 2 ^ k ∣ p - 1) (hnd : ¬ 2 ^ (k + 1) ∣ p - 1) :
    padicValNat 2 (p - 1) = k := by
  have hval (i : ℕ) : 2 ^ i ∣ p - 1 ↔ i ≤ padicValNat 2 (p - 1) := by
    have hn : p - 1 ≠ 0 := by omega
    simpa only [hn, false_or] using
      padicValNat_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) i (p - 1)
  have hl := (hval k).mp hd
  have hu : ¬ k + 1 ≤ padicValNat 2 (p - 1) := fun h => hnd ((hval (k + 1)).mpr h)
  omega

/-- Three published small factors of `F₁₂` suffice for the strict inequality.
Factor values: https://www.fermatsearch.org/factors/faclist.php -/
theorem twelve_bound : a 12 + 1 < A046052 12 := by
  let F : Finset ℕ := (Nat.fermatNumber 12).primeFactors
  let M := F.filter (fun p => padicValNat 2 (p - 1) = A228845 12)
  have ha : 114689 ∈ F := twelve_small_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hb : 26017793 ∈ F := twelve_small_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hc : 63766529 ∈ F := twelve_small_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hva : padicValNat 2 (114689 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hvb : padicValNat 2 (26017793 - 1) = 16 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hvc : padicValNat 2 (63766529 - 1) = 16 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hmin : A228845 12 ≤ 14 := by simpa only [hva] using min_val_le (n := 12) ha
  have hnot {p : ℕ} (hv : padicValNat 2 (p - 1) = 16) : p ∉ M := by
    intro hp
    have he := (Finset.mem_filter.mp hp).2
    change padicValNat 2 (p - 1) = A228845 12 at he
    omega
  have hbni : 26017793 ∉ insert 63766529 M := by
    simpa only [Finset.mem_insert, (by decide : (26017793 : ℕ) ≠ 63766529), false_or]
      using hnot (p := 26017793) hvb
  have hsub : insert 26017793 (insert 63766529 M) ⊆ F := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hb
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hc
    exact (Finset.mem_filter.mp hp).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hbni,
    Finset.card_insert_of_notMem (hnot (p := 63766529) hvc)] at hcard
  have hcount : F.card ≤ A046052 12 := by
    change (Nat.fermatNumber 12).primeFactorsList.toFinset.card ≤
      (Nat.fermatNumber 12).primeFactorsList.length
    exact List.toFinset_card_le _
  change M.card + 1 < A046052 12
  omega

-- Check the 2200 candidates 16384*k+1 in blocks of a hundred.
private theorem twelve_anchor_prime_factor {d : ℕ} (h₂ : 2 ≤ d)
    (hbound : d < (2201 * 16384 + 1) ^ 2) (hd : d ∣ Nat.fermatNumber 12)
    (htrial : ((List.range 22).all (fun j => (List.range 100).all (fun i =>
      decide (d % ((100 * j + i + 1) * 16384 + 1) ≠ 0)))) = true) :
    d ∈ (Nat.fermatNumber 12).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨?_, hd, ?_⟩
  · refine Nat.prime_def_le_sqrt.mpr ⟨h₂, fun m hm hms hmd => ?_⟩
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt 12 q (by decide) hq
      (hqm.trans (hmd.trans hd))
    change q = k * 16384 + 1 at hk
    have hqlo := hq.one_lt
    have hqm' := Nat.le_of_dvd (show 0 < m by omega) hqm
    have hqhi := lt_of_le_of_lt (hqm'.trans hms) (Nat.sqrt_lt'.mpr hbound)
    have hklo : 1 ≤ k := by omega
    have hkhi : k ≤ 2200 := by omega
    let j := (k - 1) / 100
    let i := (k - 1) % 100
    have hj : j ∈ List.range 22 := List.mem_range.mpr (by dsimp [j]; omega)
    have hi : i ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hindex : 100 * j + i + 1 = k := by
      dsimp [j, i]
      have := Nat.mod_add_div (k - 1) 100
      omega
    have hblock := List.all_eq_true.mp htrial j hj
    have htest := List.all_eq_true.mp hblock i hi
    have hnot : d % ((100 * j + i + 1) * 16384 + 1) ≠ 0 := of_decide_eq_true htest
    apply hnot
    rw [hindex, ← hk]
    exact Nat.dvd_iff_mod_eq_zero.mp (hqm.trans hmd)
  · have := Nat.two_lt_fermatNumber 12
    omega

private theorem twelve_anchor_val_le {p : ℕ} (hp : p ∈ (Nat.fermatNumber 12).primeFactors) :
    14 ≤ padicValNat 2 (p - 1) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp₁ := hprime.one_lt
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt 12 p (by decide) hprime
    (Nat.dvd_of_mem_primeFactors hp)
  have hdiv : 2 ^ 14 ∣ p - 1 := by
    refine ⟨k, ?_⟩
    change p = k * 16384 + 1 at hk
    change p - 1 = 16384 * k
    omega
  exact (valuationTwo_dvd_iff (show p - 1 ≠ 0 by omega)).mp hdiv

private theorem twelve_anchor_one_mem : 114689 ∈ (Nat.fermatNumber 12).primeFactors :=
  twelve_small_factor (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))

private theorem twelve_anchor_two_mem : 190274191361 ∈ (Nat.fermatNumber 12).primeFactors :=
  twelve_anchor_prime_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide +kernel)

private theorem twelve_anchor_three_mem : 1256132134125569 ∈ (Nat.fermatNumber 12).primeFactors :=
  twelve_anchor_prime_factor (by decide) (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide +kernel)

private theorem twelve_anchor_min : A228845 12 = 14 := by
  have hv : padicValNat 2 (114689 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  obtain ⟨p, hp, hval⟩ := min_val_attained 12
  refine le_antisymm ?_ (hval ▸ twelve_anchor_val_le hp)
  simpa only [hv] using min_val_le (n := 12) twelve_anchor_one_mem

/-- In an even list, three different entries of multiplicity one leave a fourth distinct entry. -/
theorem even_length_four_of_three_once (L : List ℕ) {x y z : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : L.count x = 1) (hy : L.count y = 1) (hz : L.count z = 1)
    (heven : Even L.length) : 4 ≤ L.toFinset.card := by
  have hxmem : x ∈ L := List.count_pos_iff.mp (by omega)
  have hymem : y ∈ L := List.count_pos_iff.mp (by omega)
  have hzmem : z ∈ L := List.count_pos_iff.mp (by omega)
  have hsub : ({x, y, z} : Finset ℕ) ⊆ L.toFinset := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr hxmem
    · exact List.mem_toFinset.mpr hymem
    · exact List.mem_toFinset.mpr hzmem
  have hthree : ({x, y, z} : Finset ℕ).card = 3 := by
    have hnx : x ∉ insert y ({z} : Finset ℕ) := by simp [hxy, hxz]
    have hny : y ∉ ({z} : Finset ℕ) := by simp [hyz]
    rw [Finset.card_insert_of_notMem hnx, Finset.card_insert_of_notMem hny, Finset.card_singleton]
  by_contra! hsmall
  have same : L.toFinset = ({x, y, z} : Finset ℕ) :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have nodup : L.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro r
    by_cases hr : r ∈ L
    · have hmem : r ∈ L.toFinset := List.mem_toFinset.mpr hr
      rw [same] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> omega
    · simp [List.count_eq_zero_of_not_mem hr]
  have hlen := List.toFinset_card_of_nodup nodup
  rw [same, hthree] at hlen
  obtain ⟨k, hk⟩ := heven
  omega

private theorem fermat_min_filter_count_one {n p : ℕ}
    (hp : p ∈ (Nat.fermatNumber n).primeFactors) (hmin : padicValNat 2 (p - 1) = A228845 n)
    (hnsq : ¬ p ^ 2 ∣ Nat.fermatNumber n) :
    ((Nat.fermatNumber n).primeFactorsList.filter
      (fun q => decide (padicValNat 2 (q - 1) = A228845 n))).count p = 1 := by
  let F := Nat.fermatNumber n
  let marked (q : ℕ) : Bool := decide (padicValNat 2 (q - 1) = A228845 n)
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hF : F ≠ 0 := by
    have := Nat.two_lt_fermatNumber n
    dsimp [F]
    omega
  have hpos : 0 < F.factorization p := by
    rw [← Nat.primeFactorsList_count_eq]
    exact List.count_pos_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
  have hmax : ¬ 2 ≤ F.factorization p := fun h =>
    hnsq ((hpPrime.pow_dvd_iff_le_factorization hF).mpr h)
  have mark : marked p = true := by simp [marked, hmin]
  change (F.primeFactorsList.filter marked).count p = 1
  rw [List.count_filter mark, Nat.primeFactorsList_count_eq]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem twelve_at_least_four_minimal : 4 ≤ a 12 := by
  let F := Nat.fermatNumber 12
  let marked (p : ℕ) : Bool := decide (padicValNat 2 (p - 1) = A228845 12)
  let L := F.primeFactorsList.filter marked
  have hxSq : ¬ (114689 : ℕ) ^ 2 ∣ F := by decide +kernel
  have hySq : ¬ (190274191361 : ℕ) ^ 2 ∣ F := by decide +kernel
  have hzSq : ¬ (1256132134125569 : ℕ) ^ 2 ∣ F := by decide +kernel
  have hxVal : padicValNat 2 (114689 - 1) = 14 := by decide +kernel
  have hyVal : padicValNat 2 (190274191361 - 1) = 14 := by decide +kernel
  have hzVal : padicValNat 2 (1256132134125569 - 1) = 14 := by decide +kernel
  have hx : L.count 114689 = 1 :=
    fermat_min_filter_count_one twelve_anchor_one_mem (hxVal.trans twelve_anchor_min.symm) hxSq
  have hy : L.count 190274191361 = 1 :=
    fermat_min_filter_count_one twelve_anchor_two_mem (hyVal.trans twelve_anchor_min.symm) hySq
  have hz : L.count 1256132134125569 = 1 :=
    fermat_min_filter_count_one twelve_anchor_three_mem (hzVal.trans twelve_anchor_min.symm) hzSq
  have heven : Even L.length :=
    (count_le_even_weight 12 twelve_anchor_one_mem (by decide +kernel)).1
  have hCard := even_length_four_of_three_once L
    (x := 114689) (y := 190274191361) (z := 1256132134125569)
    (by decide) (by decide) (by decide) hx hy hz heven
  have hfiltered : L.toFinset =
      F.primeFactors.filter (fun p => padicValNat 2 (p - 1) = A228845 12) := by
    ext p
    simp only [L, marked, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
      decide_eq_true_eq, Nat.mem_primeFactors_iff_mem_primeFactorsList]
  rw [hfiltered] at hCard
  exact hCard

/-- With five prime factors counted with multiplicity and at least four distinct
minimum-valuation factors, the minimum count is four and the Fermat number is squarefree. -/
theorem five_profile (n : ℕ) (hf : A046052 n = 5) (ha : 4 ≤ a n) :
    a n = 4 ∧ Squarefree (Nat.fermatNumber n) := by
  let F : ℕ := Nat.fermatNumber n
  let L : List ℕ := F.primeFactorsList
  let marked (p : ℕ) : Bool := decide (padicValNat 2 (p - 1) = A228845 n)
  let c : ℕ := (L.filter marked).length
  have hF : 1 < F := (by decide : 1 < 2).trans (Nat.two_lt_fermatNumber n)
  obtain ⟨p, hpP, hpD⟩ := Nat.exists_prime_and_dvd hF.ne'
  have hproper : p < F := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpD) ?_
    intro hpEq
    have hprime : F.Prime := hpEq ▸ hpP
    have hone : A046052 n = 1 := ArithmeticFunction.cardFactors_apply_prime hprime
    omega
  have hp : p ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpD, by omega⟩
  have hWeight := count_le_even_weight n hp hproper
  change Even c ∧ a n ≤ c ∧ c ≤ L.length at hWeight
  obtain ⟨⟨j, hj⟩, hCount, hTotal⟩ := hWeight
  change L.length = 5 at hf
  have hc : c = 4 := by omega
  have hOthers : L.length = c + (L.filter (fun q => !marked q)).length :=
    List.length_eq_length_filter_add (l := L) marked
  have hNonempty : L.filter (fun q => !marked q) ≠ [] := by
    refine List.length_pos_iff.mp ?_
    omega
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hNonempty
  obtain ⟨hqL, hqOther⟩ := List.mem_filter.mp hq
  have hqne : padicValNat 2 (q - 1) ≠ A228845 n := by
    intro hqEq
    simp [marked, hqEq] at hqOther
  have hqF : q ∈ F.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hqL
  have hCardLower : a n < F.primeFactors.card := by
    unfold a
    change (F.primeFactors.filter (fun r => padicValNat 2 (r - 1) = A228845 n)).card <
      F.primeFactors.card
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro hEq
    have hqMin : q ∈ F.primeFactors.filter (fun r => padicValNat 2 (r - 1) = A228845 n) :=
      hEq.symm ▸ hqF
    exact hqne (Finset.mem_filter.mp hqMin).2
  have hCardUpper : F.primeFactors.card ≤ L.length := List.toFinset_card_le L
  have hCardEq : F.primeFactors.card = L.length := by omega
  refine ⟨by omega, ?_⟩
  apply (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
    (by omega : F ≠ 0)).mp
  rw [ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply,
    ← List.card_toFinset]
  exact hCardEq

theorem add_card_nonminimal_le (n : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ∈ (Nat.fermatNumber n).primeFactors ∧
      padicValNat 2 (p - 1) ≠ A228845 n) : a n + S.card ≤ A046052 n := by
  let F : Finset ℕ := (Nat.fermatNumber n).primeFactors
  let M := F.filter (fun p => padicValNat 2 (p - 1) = A228845 n)
  have hdisj : Disjoint M S := by
    rw [Finset.disjoint_left]
    intro p hp hs
    exact (hS p hs).2 (Finset.mem_filter.mp hp).2
  have hsub : M ∪ S ⊆ F := by
    intro p hp
    rcases Finset.mem_union.mp hp with hm | hs
    · exact (Finset.mem_filter.mp hm).1
    · exact (hS p hs).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have htotal : F.card ≤ A046052 n := by
    change (Nat.fermatNumber n).primeFactorsList.toFinset.card ≤
      (Nat.fermatNumber n).primeFactorsList.length
    exact List.toFinset_card_le _
  change M.card + S.card ≤ A046052 n
  exact hcard.trans htotal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/proofs/oeis-a263979.R1.H1.lean#L6-L10 (via LTS Wiki)
private theorem thirteen_binary_power {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/proofs/oeis-a263979.R1.H1.lean#L14-L29 (via LTS Wiki)
private theorem thirteen_pratt (p w : ℕ) (f : List ({q : ℕ // q.Prime} × ℕ))
    (factorization : (f.map (fun x => (x.1 : ℕ) ^ x.2)).prod = p - 1)
    (check : npowBinRec (p - 1) (w : ZMod p) = 1 ∧
      f.all (fun x => decide (npowBinRec ((p - 1) / (x.1 : ℕ)) (w : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (w : ZMod p)
  · rw [← thirteen_binary_power]
    exact check.1
  · intro q hq hd
    rw [← factorization] at hd
    obtain ⟨b, hb, hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨⟨⟨r, hr⟩, e⟩, hme, rfl⟩ := List.mem_map.mp hb
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hdiv)
    subst q
    rw [← thirteen_binary_power]
    exact of_decide_eq_true ((List.all_eq_true.mp check.2) _ hme)

private theorem thirteen_prime_752107 : Nat.Prime 752107 :=
  thirteen_pratt _ 2 [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1),
    (⟨103, by norm_num1⟩, 1), (⟨1217, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_2710954639361 : Nat.Prime 2710954639361 :=
  thirteen_pratt _ 3 [(⟨2, Nat.prime_two⟩, 16), (⟨5, by norm_num1⟩, 1),
    (⟨11, by norm_num1⟩, 1), (⟨752107, thirteen_prime_752107⟩, 1)]
    (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_1001017 : Nat.Prime 1001017 :=
  thirteen_pratt _ 7 [(⟨2, Nat.prime_two⟩, 3), (⟨3, by norm_num1⟩, 2),
    (⟨13903, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_1069660739759 : Nat.Prime 1069660739759 :=
  thirteen_pratt _ 17 [(⟨2, Nat.prime_two⟩, 1), (⟨13, by norm_num1⟩, 1),
    (⟨73, by norm_num1⟩, 1), (⟨563, by norm_num1⟩, 1), (⟨1001017, thirteen_prime_1001017⟩, 1)]
    (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_2663848877152141313 : Nat.Prime 2663848877152141313 :=
  thirteen_pratt _ 3 [(⟨2, Nat.prime_two⟩, 17), (⟨19, by norm_num1⟩, 1),
    (⟨1069660739759, thirteen_prime_1069660739759⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_525050549 : Nat.Prime 525050549 :=
  thirteen_pratt _ 3 [(⟨2, Nat.prime_two⟩, 2), (⟨11, by norm_num1⟩, 1),
    (⟨2687, by norm_num1⟩, 1), (⟨4441, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_3603109844542291969 : Nat.Prime 3603109844542291969 :=
  thirteen_pratt _ 11 [(⟨2, Nat.prime_two⟩, 19), (⟨3, by norm_num1⟩, 1),
    (⟨4363, by norm_num1⟩, 1), (⟨525050549, thirteen_prime_525050549⟩, 1)]
    (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_51309697 : Nat.Prime 51309697 :=
  thirteen_pratt _ 7 [(⟨2, Nat.prime_two⟩, 7), (⟨3, by norm_num1⟩, 1),
    (⟨41, by norm_num1⟩, 1), (⟨3259, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_879919 : Nat.Prime 879919 :=
  thirteen_pratt _ 3 [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨13, by norm_num1⟩, 1),
    (⟨29, by norm_num1⟩, 1), (⟨389, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_11878566851267 : Nat.Prime 11878566851267 :=
  thirteen_pratt _ 2 [(⟨2, Nat.prime_two⟩, 1), (⟨19, by norm_num1⟩, 1), (⟨563, by norm_num1⟩, 1),
    (⟨631, by norm_num1⟩, 1), (⟨879919, thirteen_prime_879919⟩, 1)]
    (by decide +kernel) (by decide +kernel)

private theorem thirteen_prime_319546020820551643220672513 : Nat.Prime 319546020820551643220672513 :=
  thirteen_pratt _ 3 [(⟨2, Nat.prime_two⟩, 19), (⟨51309697, thirteen_prime_51309697⟩, 1),
    (⟨11878566851267, thirteen_prime_11878566851267⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem thirteen_mem {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.fermatNumber 13) :
    p ∈ (Nat.fermatNumber 13).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨hp, hd, ?_⟩
  have := Nat.two_lt_fermatNumber 13
  omega

private theorem thirteen_first_mem : 2710954639361 ∈ (Nat.fermatNumber 13).primeFactors :=
  thirteen_mem thirteen_prime_2710954639361 (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))

private theorem thirteen_second_mem : 2663848877152141313 ∈ (Nat.fermatNumber 13).primeFactors :=
  thirteen_mem thirteen_prime_2663848877152141313 (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))

private theorem thirteen_third_mem : 3603109844542291969 ∈ (Nat.fermatNumber 13).primeFactors :=
  thirteen_mem thirteen_prime_3603109844542291969 (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))

private theorem thirteen_fourth_mem :
    319546020820551643220672513 ∈ (Nat.fermatNumber 13).primeFactors :=
  thirteen_mem thirteen_prime_319546020820551643220672513
    (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))

private theorem thirteen_min_le : A228845 13 ≤ 16 := by
  have h : padicValNat 2 (2710954639361 - 1) = 16 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  simpa only [h] using min_val_le (n := 13) thirteen_first_mem

/-- Three published prime divisors of `F₁₃` have valuation strictly above the minimum.
Factor values: https://www.fermatsearch.org/factors/faclist.php -/
theorem thirteen_three_higher : a 13 + 3 ≤ A046052 13 := by
  let higher : Finset ℕ := {2663848877152141313, 3603109844542291969, 319546020820551643220672513}
  have hcard : higher.card = 3 := by decide
  rw [← hcard]
  apply add_card_nonminimal_le
  intro p hp
  change p ∈ ({2663848877152141313, 3603109844542291969, 319546020820551643220672513} : Finset ℕ) at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨thirteen_second_mem, ?_⟩
    have h : padicValNat 2 (2663848877152141313 - 1) = 17 :=
      twelve_exact_valuation (by decide) (by decide) (by decide)
    rw [h]
    have := thirteen_min_le
    omega
  · refine ⟨thirteen_third_mem, ?_⟩
    have h : padicValNat 2 (3603109844542291969 - 1) = 19 :=
      twelve_exact_valuation (by decide) (by decide) (by decide)
    rw [h]
    have := thirteen_min_le
    omega
  · refine ⟨thirteen_fourth_mem, ?_⟩
    have h : padicValNat 2 (319546020820551643220672513 - 1) = 19 :=
      twelve_exact_valuation (by decide) (by decide) (by decide)
    rw [h]
    have := thirteen_min_le
    omega

theorem thirteen_bound : a 13 + 1 < A046052 13 := by
  have := thirteen_three_higher
  omega

/-- The minimum-valuation primes of a Fermat number are covered by those of a
divisor and those of the complementary factor, with the same valuation threshold. -/
theorem min_factor_cofactor_card_bound (n d : ℕ) (hdvd : d ∣ Nat.fermatNumber n) :
    a n ≤ (d.primeFactors.filter (fun q => padicValNat 2 (q - 1) = A228845 n)).card +
      ((Nat.fermatNumber n / d).primeFactors.filter
        (fun q => padicValNat 2 (q - 1) = A228845 n)).card := by
  let F := Nat.fermatNumber n
  let C := F / d
  let minimal (q : ℕ) : Prop := padicValNat 2 (q - 1) = A228845 n
  letI : DecidablePred minimal := fun q =>
    inferInstanceAs (Decidable (padicValNat 2 (q - 1) = A228845 n))
  have hF : F ≠ 0 := by
    have := Nat.two_lt_fermatNumber n
    dsimp [F]
    omega
  have hprod : d * C = F := Nat.mul_div_cancel' hdvd
  have hd : d ≠ 0 := fun h => hF (by simpa only [h, zero_mul] using hprod.symm)
  have hc : C ≠ 0 := fun h => hF (by simpa only [h, mul_zero] using hprod.symm)
  have hsub : F.primeFactors.filter minimal ⊆
      d.primeFactors.filter minimal ∪ C.primeFactors.filter minimal := by
    intro q hq
    obtain ⟨hq, hmin⟩ := Finset.mem_filter.mp hq
    rw [← hprod, Nat.primeFactors_mul hd hc, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, hmin⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hq, hmin⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- If a divisor has at most one minimum-valuation prime, all the other
minimum-valuation primes occur in the cofactor. -/
theorem min_factor_cofactor_bound (n d p : ℕ) (hdvd : d ∣ Nat.fermatNumber n)
    (honly : ∀ q ∈ d.primeFactors, padicValNat 2 (q - 1) = A228845 n → q = p) :
    a n ≤ ((Nat.fermatNumber n / d).primeFactors.filter
      (fun q => padicValNat 2 (q - 1) = A228845 n)).card + 1 := by
  have hsub : d.primeFactors.filter (fun q => padicValNat 2 (q - 1) = A228845 n) ⊆
      ({p} : Finset ℕ) := by
    intro q hq
    obtain ⟨hq, hmin⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_singleton.mpr (honly q hq hmin)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard
  have h := min_factor_cofactor_card_bound n d hdvd
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem thirteen_known_product_dvd :
    (2710954639361 * 2663848877152141313 * 3603109844542291969 *
      319546020820551643220672513 : ℕ) ∣ Nat.fermatNumber 13 :=
  Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)

private theorem thirteen_known_factor_valuation {p : ℕ}
    (hp : p ∈ (2710954639361 * 2663848877152141313 * 3603109844542291969 *
      319546020820551643220672513 : ℕ).primeFactors) :
    (padicValNat 2 (p - 1) = 16 ∧ p = 2710954639361) ∨
      padicValNat 2 (p - 1) = 17 ∨ padicValNat 2 (p - 1) = 19 := by
  have h1 := thirteen_prime_2710954639361
  have h2 := thirteen_prime_2663848877152141313
  have h3 := thirteen_prime_3603109844542291969
  have h4 := thirteen_prime_319546020820551643220672513
  rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero)
    h4.ne_zero, Nat.primeFactors_mul (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero,
    Nat.primeFactors_mul h1.ne_zero h2.ne_zero, h1.primeFactors, h2.primeFactors,
    h3.primeFactors, h4.primeFactors] at hp
  simp only [Finset.mem_union, Finset.mem_singleton] at hp
  rcases hp with ((rfl | rfl) | rfl) | rfl
  · exact Or.inl ⟨twelve_exact_valuation (by decide) (by decide) (by decide), rfl⟩
  · exact Or.inr (Or.inl (twelve_exact_valuation (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (twelve_exact_valuation (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (twelve_exact_valuation (by decide) (by decide) (by decide)))

private theorem thirteen_known_factor_of_minimal {p : ℕ}
    (hp : p ∈ (2710954639361 * 2663848877152141313 * 3603109844542291969 *
      319546020820551643220672513 : ℕ).primeFactors)
    (hval : padicValNat 2 (p - 1) = A228845 13) : p = 2710954639361 := by
  have hbound := thirteen_min_le
  rcases thirteen_known_factor_valuation hp with ⟨_, h⟩ | h | h
  · exact h
  · omega
  · omega

/-- The four published factors of F₁₃ contribute at most one minimum-valuation prime.
Factor values: https://www.fermatsearch.org/factors/faclist.php -/
theorem thirteen_a_le_cofactor_add_one :
    a 13 ≤ (Nat.fermatNumber 13 /
      (2710954639361 * 2663848877152141313 * 3603109844542291969 *
        319546020820551643220672513)).primeFactors.card + 1 := by
  let d : ℕ := 2710954639361 * 2663848877152141313 * 3603109844542291969 *
    319546020820551643220672513
  have h := min_factor_cofactor_bound 13 d 2710954639361 thirteen_known_product_dvd
    (fun _ hp hval => thirteen_known_factor_of_minimal hp hval)
  have hcard := Finset.card_le_card (Finset.filter_subset
    (fun q => padicValNat 2 (q - 1) = A228845 13) (Nat.fermatNumber 13 / d).primeFactors)
  exact h.trans (Nat.add_le_add_right hcard 1)

/-- Monotonicity forces three distinct prime divisors of the F₁₃ cofactor. -/
theorem thirteen_cofactor_under_monotone (hmono : Monotone a) :
    3 ≤ (Nat.fermatNumber 13 /
      (2710954639361 * 2663848877152141313 * 3603109844542291969 *
        319546020820551643220672513)).primeFactors.card := by
  have hstep : a 12 ≤ a 13 := hmono (by decide)
  have htwelve := twelve_at_least_four_minimal
  have hcofactor := thirteen_a_le_cofactor_add_one
  omega

/-- At most two distinct prime divisors of the F₁₃ cofactor suffice for nonmonotonicity. -/
theorem not_monotone_of_thirteen_cofactor_card_le_two
    (hcard : (Nat.fermatNumber 13 /
      (2710954639361 * 2663848877152141313 * 3603109844542291969 *
        319546020820551643220672513)).primeFactors.card ≤ 2) : ¬ Monotone a := by
  intro hmono
  have h := thirteen_cofactor_under_monotone hmono
  omega

theorem thirteen_minimum_valuation_cases : A228845 13 = 15 ∨ A228845 13 = 16 := by
  obtain ⟨p, hp, hmin⟩ := min_val_attained 13
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt 13 p (by decide) hprime
    (Nat.dvd_of_mem_primeFactors hp)
  have hp₁ := hprime.one_lt
  have hdvd : 2 ^ 15 ∣ p - 1 := by
    refine ⟨k, ?_⟩
    change p = k * 32768 + 1 at hk
    change p - 1 = 32768 * k
    omega
  have hlo := (valuationTwo_dvd_iff (show p - 1 ≠ 0 by omega)).mp hdvd
  have hhi := thirteen_min_le
  omega

/-- Monotonicity forces the F₁₃ cofactor to supply four different primes of
valuation 15, or three different primes of valuation 16. -/
theorem thirteen_cofactor_profile (hmono : Monotone a) :
    let C := Nat.fermatNumber 13 /
      (2710954639361 * 2663848877152141313 * 3603109844542291969 *
        319546020820551643220672513)
    (4 ≤ (C.primeFactors.filter (fun p => padicValNat 2 (p - 1) = 15)).card) ∨
      (3 ≤ (C.primeFactors.filter (fun p => padicValNat 2 (p - 1) = 16)).card) := by
  let d : ℕ := 2710954639361 * 2663848877152141313 * 3603109844542291969 *
    319546020820551643220672513
  let C := Nat.fermatNumber 13 / d
  change (4 ≤ (C.primeFactors.filter (fun p => padicValNat 2 (p - 1) = 15)).card) ∨
    (3 ≤ (C.primeFactors.filter (fun p => padicValNat 2 (p - 1) = 16)).card)
  have ha : 4 ≤ a 13 := twelve_at_least_four_minimal.trans (hmono (by decide))
  rcases thirteen_minimum_valuation_cases with h15 | h16
  · left
    have hno : d.primeFactors.filter (fun p => padicValNat 2 (p - 1) = 15) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp hval
      rcases thirteen_known_factor_valuation hp with ⟨h, _⟩ | h | h <;> omega
    have hbound := min_factor_cofactor_card_bound 13 d thirteen_known_product_dvd
    rw [h15, hno, Finset.card_empty, zero_add] at hbound
    exact ha.trans hbound
  · right
    have hbound := min_factor_cofactor_bound 13 d 2710954639361 thirteen_known_product_dvd
      (fun _ hp hval => thirteen_known_factor_of_minimal hp hval)
    rw [h16] at hbound
    change 3 ≤ ((Nat.fermatNumber 13 / d).primeFactors.filter
      (fun p => padicValNat 2 (p - 1) = 16)).card
    omega

-- The certificate data below reuse the factorisations of p - 1 and Lucas bases
-- from the linked proofs. These certificates are checked using thirteen_pratt.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H2.R1.H1.R1.H1.lean#L117-L282 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H3.R1.H1.lean#L98-L124 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1.lean#L92-L356 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.lean#L23-L546 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.lean#L608-L656 (via LTS Wiki)

private theorem early_prime_6700417 : Nat.Prime 6700417 :=
  thirteen_pratt _ 5
    [(⟨2, Nat.prime_two⟩, 7), (⟨3, by norm_num1⟩, 1), (⟨17449, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_274177 : Nat.Prime 274177 :=
  thirteen_pratt _ 5
    [(⟨2, Nat.prime_two⟩, 8), (⟨3, by norm_num1⟩, 2), (⟨7, by norm_num1⟩, 1),
      (⟨17, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_166571 : Nat.Prime 166571 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨5, by norm_num1⟩, 1), (⟨16657, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_2998279 : Nat.Prime 2998279 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 2), (⟨166571, early_prime_166571⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_67280421310721 : Nat.Prime 67280421310721 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 8), (⟨5, by norm_num1⟩, 1), (⟨47, by norm_num1⟩, 1),
      (⟨373, by norm_num1⟩, 1), (⟨2998279, early_prime_2998279⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_1896229 : Nat.Prime 1896229 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 2), (⟨3, by norm_num1⟩, 2), (⟨52673, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_18533742247 : Nat.Prime 18533742247 :=
  thirteen_pratt _ 6
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 3), (⟨181, by norm_num1⟩, 1),
      (⟨1896229, early_prime_1896229⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_116503103764643 : Nat.Prime 116503103764643 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨7, by norm_num1⟩, 1), (⟨449, by norm_num1⟩, 1),
      (⟨18533742247, early_prime_18533742247⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_59649589127497217 : Nat.Prime 59649589127497217 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 9), (⟨116503103764643, early_prime_116503103764643⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_6939437 : Nat.Prime 6939437 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 2), (⟨7, by norm_num1⟩, 1), (⟨139, by norm_num1⟩, 1),
      (⟨1783, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_55515497 : Nat.Prime 55515497 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 3), (⟨6939437, early_prime_6939437⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_733803839347 : Nat.Prime 733803839347 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨2203, by norm_num1⟩, 1),
      (⟨55515497, early_prime_55515497⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 :=
  thirteen_pratt _ 21
    [(⟨2, Nat.prime_two⟩, 9), (⟨3, by norm_num1⟩, 5), (⟨5, by norm_num1⟩, 1),
      (⟨12497, by norm_num1⟩, 1), (⟨733803839347, early_prime_733803839347⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_3853149761 : Nat.Prime 3853149761 :=
  thirteen_pratt _ 6
    [(⟨2, Nat.prime_two⟩, 6), (⟨5, by norm_num1⟩, 1), (⟨719, by norm_num1⟩, 1),
      (⟨16747, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_1238926361552897 : Nat.Prime 1238926361552897 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 11), (⟨157, by norm_num1⟩, 1), (⟨3853149761, early_prime_3853149761⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_876769 : Nat.Prime 876769 :=
  thirteen_pratt _ 7
    [(⟨2, Nat.prime_two⟩, 5), (⟨3, by norm_num1⟩, 1), (⟨9133, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_31618624099079 : Nat.Prime 31618624099079 :=
  thirteen_pratt _ 17
    [(⟨2, Nat.prime_two⟩, 1), (⟨1789, by norm_num1⟩, 1), (⟨10079, by norm_num1⟩, 1),
      (⟨876769, early_prime_876769⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_10608557 : Nat.Prime 10608557 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 2), (⟨7, by norm_num1⟩, 1), (⟨223, by norm_num1⟩, 1),
      (⟨1699, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_100297 : Nat.Prime 100297 :=
  thirteen_pratt _ 13
    [(⟨2, Nat.prime_two⟩, 3), (⟨3, by norm_num1⟩, 2), (⟨7, by norm_num1⟩, 1),
      (⟨199, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_1604753 : Nat.Prime 1604753 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 4), (⟨100297, early_prime_100297⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_41723579 : Nat.Prime 41723579 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨13, by norm_num1⟩, 1), (⟨1604753, early_prime_1604753⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_83447159 : Nat.Prime 83447159 :=
  thirteen_pratt _ 11
    [(⟨2, Nat.prime_two⟩, 1), (⟨41723579, early_prime_41723579⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_25353082741699 : Nat.Prime 25353082741699 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 2), (⟨16879, by norm_num1⟩, 1),
      (⟨83447159, early_prime_83447159⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_10948139 : Nat.Prime 10948139 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨23, by norm_num1⟩, 1), (⟨29, by norm_num1⟩, 2),
      (⟨283, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_6130957841 : Nat.Prime 6130957841 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 4), (⟨5, by norm_num1⟩, 1), (⟨7, by norm_num1⟩, 1),
      (⟨10948139, early_prime_10948139⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_220714482277 : Nat.Prime 220714482277 :=
  thirteen_pratt _ 5
    [(⟨2, Nat.prime_two⟩, 2), (⟨3, by norm_num1⟩, 2), (⟨6130957841, early_prime_6130957841⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_9243081088796207 : Nat.Prime 9243081088796207 :=
  thirteen_pratt _ 5
    [(⟨2, Nat.prime_two⟩, 1), (⟨20939, by norm_num1⟩, 1),
      (⟨220714482277, early_prime_220714482277⟩, 1)] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem early_prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 :=
  thirteen_pratt _ 11
    [(⟨2, Nat.prime_two⟩, 4), (⟨3, by norm_num1⟩, 1), (⟨8861, by norm_num1⟩, 1),
      (⟨10608557, early_prime_10608557⟩, 1), (⟨25353082741699, early_prime_25353082741699⟩, 1),
      (⟨9243081088796207, early_prime_9243081088796207⟩, 1)] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem early_prime_F8large : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 :=
  thirteen_pratt _ 43
    [(⟨2, Nat.prime_two⟩, 11), (⟨3, by norm_num1⟩, 1), (⟨5, by norm_num1⟩, 1),
      (⟨7, by norm_num1⟩, 1), (⟨13, by norm_num1⟩, 1),
      (⟨31618624099079, early_prime_31618624099079⟩, 1),
      (⟨1057372046781162536274034354686893329625329, early_prime_1057372046781162536274034354686893329625329⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_2424833 : Nat.Prime 2424833 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 16), (⟨37, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_82488781 : Nat.Prime 82488781 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 2), (⟨3, by norm_num1⟩, 5), (⟨5, by norm_num1⟩, 1),
      (⟨11, by norm_num1⟩, 1), (⟨1543, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_45177623 : Nat.Prime 45177623 :=
  thirteen_pratt _ 5
    [(⟨2, Nat.prime_two⟩, 1), (⟨7, by norm_num1⟩, 1), (⟨47, by norm_num1⟩, 1),
      (⟨68659, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_1084262953 : Nat.Prime 1084262953 :=
  thirteen_pratt _ 5
    [(⟨2, Nat.prime_two⟩, 3), (⟨3, by norm_num1⟩, 1), (⟨45177623, early_prime_45177623⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_1143290228161321 : Nat.Prime 1143290228161321 :=
  thirteen_pratt _ 26
    [(⟨2, Nat.prime_two⟩, 3), (⟨3, by norm_num1⟩, 2), (⟨5, by norm_num1⟩, 1),
      (⟨29, by norm_num1⟩, 1), (⟨101, by norm_num1⟩, 1), (⟨1084262953, early_prime_1084262953⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_594163 : Nat.Prime 594163 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 3), (⟨11003, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_212923 : Nat.Prime 212923 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 3), (⟨3943, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_72174509311 : Nat.Prime 72174509311 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨5, by norm_num1⟩, 1),
      (⟨11299, by norm_num1⟩, 1), (⟨212923, early_prime_212923⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_514601075709020317 : Nat.Prime 514601075709020317 :=
  thirteen_pratt _ 5
    [(⟨2, Nat.prime_two⟩, 2), (⟨3, by norm_num1⟩, 1), (⟨594163, early_prime_594163⟩, 1),
      (⟨72174509311, early_prime_72174509311⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_43226490359557706629 : Nat.Prime 43226490359557706629 :=
  thirteen_pratt _ 6
    [(⟨2, Nat.prime_two⟩, 2), (⟨3, by norm_num1⟩, 1), (⟨7, by norm_num1⟩, 1),
      (⟨514601075709020317, early_prime_514601075709020317⟩, 1)] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem early_prime_F9middle : Nat.Prime 7455602825647884208337395736200454918783366342657 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 11), (⟨19, by norm_num1⟩, 1), (⟨47, by norm_num1⟩, 1),
      (⟨82488781, early_prime_82488781⟩, 1), (⟨1143290228161321, early_prime_1143290228161321⟩, 1),
      (⟨43226490359557706629, early_prime_43226490359557706629⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_40644377 : Nat.Prime 40644377 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 3), (⟨71, by norm_num1⟩, 1), (⟨163, by norm_num1⟩, 1),
      (⟨439, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_8094811 : Nat.Prime 8094811 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨5, by norm_num1⟩, 1),
      (⟨47, by norm_num1⟩, 1), (⟨5741, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_17338437577121 : Nat.Prime 17338437577121 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 5), (⟨5, by norm_num1⟩, 1), (⟨11, by norm_num1⟩, 1),
      (⟨1217, by norm_num1⟩, 1), (⟨8094811, early_prime_8094811⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_173897 : Nat.Prime 173897 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 3), (⟨21737, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_1746751 : Nat.Prime 1746751 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨5, by norm_num1⟩, 3),
      (⟨17, by norm_num1⟩, 1), (⟨137, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_204707 : Nat.Prime 204707 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨19, by norm_num1⟩, 1), (⟨5387, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_2865899 : Nat.Prime 2865899 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨7, by norm_num1⟩, 1), (⟨204707, early_prime_204707⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_12088361983 : Nat.Prime 12088361983 :=
  thirteen_pratt _ 6
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨19, by norm_num1⟩, 1),
      (⟨37, by norm_num1⟩, 1), (⟨2865899, early_prime_2865899⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_9446329 : Nat.Prime 9446329 :=
  thirteen_pratt _ 17
    [(⟨2, Nat.prime_two⟩, 3), (⟨3, by norm_num1⟩, 3), (⟨101, by norm_num1⟩, 1),
      (⟨433, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_37785317 : Nat.Prime 37785317 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 2), (⟨9446329, early_prime_9446329⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_7871739519977 : Nat.Prime 7871739519977 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 3), (⟨26041, by norm_num1⟩, 1), (⟨37785317, early_prime_37785317⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_1392542208042011209 : Nat.Prime 1392542208042011209 :=
  thirteen_pratt _ 11
    [(⟨2, Nat.prime_two⟩, 3), (⟨3, by norm_num1⟩, 5), (⟨7, by norm_num1⟩, 1),
      (⟨13, by norm_num1⟩, 1), (⟨7871739519977, early_prime_7871739519977⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_41856465617 : Nat.Prime 41856465617 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 4), (⟨7, by norm_num1⟩, 3), (⟨487, by norm_num1⟩, 1),
      (⟨15661, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_47967509597083 : Nat.Prime 47967509597083 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨191, by norm_num1⟩, 1),
      (⟨41856465617, early_prime_41856465617⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_53531740710344629 : Nat.Prime 53531740710344629 :=
  thirteen_pratt _ 2
    [(⟨2, Nat.prime_two⟩, 2), (⟨3, by norm_num1⟩, 2), (⟨31, by norm_num1⟩, 1),
      (⟨47967509597083, early_prime_47967509597083⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_3088888502468305782559 : Nat.Prime 3088888502468305782559 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨59, by norm_num1⟩, 1),
      (⟨163, by norm_num1⟩, 1), (⟨53531740710344629, early_prime_53531740710344629⟩, 1)] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem early_prime_F9large_aux : Nat.Prime 16975143302271505426897585653131126520182328037821729720833840187223 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 3), (⟨13, by norm_num1⟩, 1),
      (⟨1531, by norm_num1⟩, 1), (⟨173897, early_prime_173897⟩, 1),
      (⟨1746751, early_prime_1746751⟩, 1), (⟨12088361983, early_prime_12088361983⟩, 1),
      (⟨1392542208042011209, early_prime_1392542208042011209⟩, 1),
      (⟨3088888502468305782559, early_prime_3088888502468305782559⟩, 1)] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem early_prime_F9large : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 11), (⟨1129, by norm_num1⟩, 1), (⟨26813, by norm_num1⟩, 1),
      (⟨40644377, early_prime_40644377⟩, 1), (⟨17338437577121, early_prime_17338437577121⟩, 1),
      (⟨16975143302271505426897585653131126520182328037821729720833840187223, early_prime_F9large_aux⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_45592577 : Nat.Prime 45592577 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 12), (⟨11131, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_6487031809 : Nat.Prime 6487031809 :=
  thirteen_pratt _ 7
    [(⟨2, Nat.prime_two⟩, 14), (⟨3, by norm_num1⟩, 2), (⟨29, by norm_num1⟩, 1),
      (⟨37, by norm_num1⟩, 1), (⟨41, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_319489 : Nat.Prime 319489 :=
  thirteen_pratt _ 23
    [(⟨2, Nat.prime_two⟩, 13), (⟨3, by norm_num1⟩, 1), (⟨13, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_136752547 : Nat.Prime 136752547 :=
  thirteen_pratt _ 3
    [(⟨2, Nat.prime_two⟩, 1), (⟨3, by norm_num1⟩, 1), (⟨7, by norm_num1⟩, 1),
      (⟨151, by norm_num1⟩, 1), (⟨21563, by norm_num1⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_prime_167988556341760475137 : Nat.Prime 167988556341760475137 :=
  thirteen_pratt _ 5
    [(⟨2, Nat.prime_two⟩, 14), (⟨3, by norm_num1⟩, 1), (⟨373, by norm_num1⟩, 1),
      (⟨67003, by norm_num1⟩, 1), (⟨136752547, early_prime_136752547⟩, 1)] (by decide +kernel) (by decide +kernel)

private theorem early_count_from_list (n : ℕ) (ps : List ℕ)
    (hprod : ps.prod = Nat.fermatNumber n) (hprime : ∀ p ∈ ps, p.Prime) :
    A046052 n = ps.length := by
  change (Nat.fermatNumber n).primeFactorsList.length = ps.length
  exact (Nat.primeFactorsList_unique hprod hprime).length_eq.symm

/-- The factorisation lengths for the first ten Fermat numbers are at most three. -/
theorem early_omega_le_three (n : ℕ) (hn : n ≤ 9) : A046052 n ≤ 3 := by
  interval_cases n
  · have h := early_count_from_list 0 [3] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      norm_num1)
    change A046052 0 = 1 at h
    omega
  · have h := early_count_from_list 1 [5] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      norm_num1)
    change A046052 1 = 1 at h
    omega
  · have h := early_count_from_list 2 [17] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      norm_num1)
    change A046052 2 = 1 at h
    omega
  · have h := early_count_from_list 3 [257] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      norm_num1)
    change A046052 3 = 1 at h
    omega
  · have h := early_count_from_list 4 [65537] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      norm_num1)
    change A046052 4 = 1 at h
    omega
  · have h := early_count_from_list 5 [641, 6700417] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · norm_num1
      · exact early_prime_6700417)
    change A046052 5 = 2 at h
    omega
  · have h := early_count_from_list 6 [274177, 67280421310721] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact early_prime_274177
      · exact early_prime_67280421310721)
    change A046052 6 = 2 at h
    omega
  · have h := early_count_from_list 7 [59649589127497217, 5704689200685129054721] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact early_prime_59649589127497217
      · exact early_prime_5704689200685129054721)
    change A046052 7 = 2 at h
    omega
  · have h := early_count_from_list 8 [1238926361552897,
        93461639715357977769163558199606896584051237541638188580280321] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact early_prime_1238926361552897
      · exact early_prime_F8large)
    change A046052 8 = 2 at h
    omega
  · have h := early_count_from_list 9 [2424833,
        7455602825647884208337395736200454918783366342657,
        741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737] (by decide +kernel) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact early_prime_2424833
      · exact early_prime_F9middle
      · exact early_prime_F9large)
    change A046052 9 = 3 at h
    omega

private theorem early_mem {n p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.fermatNumber n) :
    p ∈ (Nat.fermatNumber n).primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨hp, hd, ?_⟩
  have := Nat.two_lt_fermatNumber n
  omega

private theorem early_mixed_pair {n p q : ℕ}
    (hp : p ∈ (Nat.fermatNumber n).primeFactors)
    (hq : q ∈ (Nat.fermatNumber n).primeFactors)
    (hv : padicValNat 2 (p - 1) < padicValNat 2 (q - 1)) :
    ∃ r ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (r - 1) ≠ A228845 n := by
  refine ⟨q, hq, ?_⟩
  have hmin := min_val_le hp
  omega

private theorem early_mixed_ten :
    ∃ r ∈ (Nat.fermatNumber 10).primeFactors, padicValNat 2 (r - 1) ≠ A228845 10 := by
  have hp : 45592577 ∈ (Nat.fermatNumber 10).primeFactors :=
    early_mem early_prime_45592577 (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hq : 6487031809 ∈ (Nat.fermatNumber 10).primeFactors :=
    early_mem early_prime_6487031809 (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hv : padicValNat 2 (45592577 - 1) = 12 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hw : padicValNat 2 (6487031809 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  exact early_mixed_pair hp hq (by rw [hv, hw] <;> decide)

private theorem early_mixed_eleven :
    ∃ r ∈ (Nat.fermatNumber 11).primeFactors, padicValNat 2 (r - 1) ≠ A228845 11 := by
  have hp : 319489 ∈ (Nat.fermatNumber 11).primeFactors :=
    early_mem early_prime_319489 (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hq : 167988556341760475137 ∈ (Nat.fermatNumber 11).primeFactors :=
    early_mem early_prime_167988556341760475137 (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  have hv : padicValNat 2 (319489 - 1) = 13 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  have hw : padicValNat 2 (167988556341760475137 - 1) = 14 :=
    twelve_exact_valuation (by decide) (by decide) (by decide)
  exact early_mixed_pair hp hq (by rw [hv, hw] <;> decide)

/-- The second conjecture holds at every index up to thirteen. -/
theorem early_bound (n m : ℕ) (hn : n ≤ 13) (hm : 1 < m) (hΩ : A046052 n = 2 * m) :
    a n + 1 < A046052 n := by
  by_cases he : n ≤ 9
  · have hb := early_omega_le_three n he
    omega
  have hlow : 10 ≤ n := by omega
  interval_cases n
  · exact mixed_valuation_bound 10 m hm hΩ early_mixed_ten
  · exact mixed_valuation_bound 11 m hm hΩ early_mixed_eleven
  · exact twelve_bound
  · exact thirteen_bound

/-- A remaining drop when every later Fermat number has at least five prime factors
with multiplicity, and there is no Fermat prime after index five. -/
def H1 : Prop :=
  (∀ n : ℕ, 5 < n → ¬ (Nat.fermatNumber n).Prime) →
    (let C := Nat.fermatNumber 13 /
        (2710954639361 * 2663848877152141313 * 3603109844542291969 *
          319546020820551643220672513)
     (4 ≤ (C.primeFactors.filter (fun p => padicValNat 2 (p-1) = 15)).card) ∨
       (3 ≤ (C.primeFactors.filter (fun p => padicValNat 2 (p-1) = 16)).card)) →
    (∀ n : ℕ, 12 < n → 5 ≤ A046052 n ∧
      (A046052 n = 5 → a n = 4 ∧ Squarefree (Nat.fermatNumber n))) →
    ∃ n : ℕ, 5 ≤ n ∧ a (n+1) < a n

/-- An even factorization into at least four distinct primes has a nonminimal valuation. -/
def H2 : Prop :=
  ∀ n m : ℕ, 13 < n → 1 < m → A046052 n = 2*m →
    (Nat.fermatNumber n).primeFactors.card = 2*m →
    ∃ p ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (p-1) ≠ A228845 n

/-- The one-repetition case with a squared base-two Wieferich divisor. -/
def H3 : Prop :=
  ∀ n m : ℕ, 13 < n → 1 < m → A046052 n = 2*m →
    (Nat.fermatNumber n).primeFactors.card + 1 = 2*m →
    (∃ p ∈ (Nat.fermatNumber n).primeFactors, p^2 ∣ Nat.fermatNumber n ∧ p^2 ∣ 2^(p-1)-1) →
    ∃ q ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (q-1) ≠ A228845 n

theorem bound_of_remaining (h₂ : H2) (h₃ : H3) (n m : ℕ) (hm : 1 < m)
    (hΩ : A046052 n = 2*m) : a n + 1 < A046052 n := by
  by_cases hn : n ≤ 13
  · exact early_bound n m hn hm hΩ
  by_contra hf
  obtain ⟨hu, hgap⟩ := (failure_iff_uniform_and_count n m hm hΩ).mp hf
  have hcard : (Nat.fermatNumber n).primeFactors.card ≤ A046052 n := by
    change (Nat.fermatNumber n).primeFactorsList.toFinset.card ≤
      (Nat.fermatNumber n).primeFactorsList.length
    exact List.toFinset_card_le _
  by_cases hdist : (Nat.fermatNumber n).primeFactors.card = 2*m
  · obtain ⟨q, hq, hne⟩ := h₂ n m (by omega) hm hΩ hdist
    exact hne (hu q hq)
  · have hrep := repeated_wieferich n (by omega)
    obtain ⟨q, hq, hne⟩ := h₃ n m (by omega) hm hΩ (by omega) hrep
    exact hne (hu q hq)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393840.main := by
  intro h₁ h₂ h₃
  have hb := bound_of_remaining h₂ h₃
  refine ⟨?_, hb⟩
  intro mono
  have hnoprime (n : ℕ) (hn : 5 < n) (hp : (Nat.fermatNumber n).Prime) : False :=
    not_monotone_of_later_prime hn hp mono
  have hmany (n : ℕ) (hn : 12 < n) : 5 ≤ A046052 n ∧
      (A046052 n = 5 → a n = 4 ∧ Squarefree (Nat.fermatNumber n)) := by
    have hlarge := le_trans twelve_at_least_four_minimal (mono hn.le)
    refine ⟨?_, fun hf => five_profile n hf hlarge⟩
    by_contra! hsmall
    by_cases ht : A046052 n ≤ 3
    · have := few_factors n ht
      omega
    · have := hb n 2 (by decide) (by omega)
      omega
  obtain ⟨n, _, hd⟩ := h₁ hnoprime (thirteen_cofactor_profile mono) hmany
  exact hd.not_ge (mono (Nat.le_succ n))

end OMA.R_oeis_a393840_R1
