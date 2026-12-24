import OMAReductions.R_oeis_a228947_R1_H3_R1

-- Reduction of OEIS A228947 for odd m divisible by 3.
-- The imported mod-3 geometric sum lemma is due to @rickmanelius (PR 21629).
-- For the squarefree case see Iannucci, J. Integer Sequences 20 (2017), Theorem 6.
-- https://cs.uwaterloo.ca/journals/JIS/VOL20/Iannucci/ian5.pdf

namespace OMA.R_oeis_a228947_R1_H3_R1_H1_R2

open ArithmeticFunction

/- Put m = 3^a u with 3 not dividing u.  Eliminate a rather than searching
over all its possible values.  The first case has a = 1.  In the second,
k is recovered from the exponents in u and the totient, and equals 2a-1.
Both tests are on the part of m coprime to 3 alone. -/

def H1 : Prop := ∀ u : ℕ, Odd u → ¬ 3 ∣ u → 3 ≤ u.primeFactors.card →
    (∃ p ∈ u.primeFactors, p % 3 = 1) →
    ¬ (∀ p ∈ u.primeFactors, ∃ j : ℕ, 2 * u.factorization p + 1 = 3^(j+1)) →
    ¬ 5 ∣ u → ¬ 7 ∣ u →
    (∑ p ∈ u.primeFactors, if p % 3 = 1 then padicValNat 3 (2 * u.factorization p + 1) else 0) =
      1 + padicValNat 3 (6*u^2 + 4*Nat.totient (u^2)) →
    13 * ArithmeticFunction.sigma 1 (u^2) ≠ 9*u^2 + 6*Nat.totient (u^2)

def H2 : Prop := ∀ u : ℕ, Odd u → ¬ 3 ∣ u → 3 ≤ u.primeFactors.card →
    (∃ p ∈ u.primeFactors, p % 3 = 1) →
    ¬ 5 ∣ u → ¬ 7 ∣ u → ¬ 11 ∣ u → ¬ 13 ∣ u →
    let S := ArithmeticFunction.sigma 1 (u^2)
    let T := 6*u^2 + 4*Nat.totient (u^2)
    let k := (∑ p ∈ u.primeFactors,
      if p % 3 = 1 then padicValNat 3 (2 * u.factorization p + 1) else 0) - padicValNat 3 T
    3 ≤ k → Odd k → 242*S ≤ 27*T →
    ((∃ j : ℕ, k+2 = 3^(j+1)) →
      (∀ p ∈ u.primeFactors, ∃ j : ℕ, 2 * u.factorization p + 1 = 3^(j+1)) →
      u.primeFactors.card ≤ k+1) →
    3^k * (9*S - T) ≠ S

lemma geom_pos (p k : ℕ) : 0 < ∑ i ∈ Finset.range (k + 1), p ^ i := by
  exact Finset.sum_pos' (fun _ _ => by omega)
    ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

lemma geom_order (p k : ℕ) (hp : p.Prime) :
    padicValNat 3 (∑ i ∈ Finset.range (2 * k + 1), p ^ i) =
      if p % 3 = 1 then padicValNat 3 (2 * k + 1) else 0 := by
  have h := hp.one_lt
  split
  next h1 =>
    have hlt := padicValNat.pow_sub_pow (p := 3) (by decide) h
      (by omega) (by omega) (n := 2 * k + 1) (by omega)
    rw [one_pow, ← geom_sum_mul_of_one_le h.le,
      padicValNat.mul (geom_pos p (2*k)).ne' (by omega)] at hlt
    omega
  next hn =>
    have hm := OMA.R_oeis_a228947_R1_H3_R1.geom_even_mod_three
      (p := p) (by omega) k
    exact padicValNat.eq_zero_of_not_dvd (by omega)

lemma sigma_three_order {u : ℕ} (hu : u ≠ 0) :
    padicValNat 3 (sigma 1 (u ^ 2)) =
      ∑ p ∈ u.primeFactors, if p % 3 = 1 then padicValNat 3 (2 * u.factorization p + 1) else 0 := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hu),
    Nat.primeFactors_pow u (by decide : 2 ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
  rw [← Nat.factorization_def _ Nat.prime_three,
    Nat.factorization_prod (fun p _ => (geom_pos p _).ne'), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.factorization_def _ Nat.prime_three]
  exact geom_order _ _ (Nat.prime_of_mem_primeFactors hp)

lemma strip_three {a u : ℕ} (ha : 0 < a) (hu : ¬ 3 ∣ u)
    (h : sigma 1 ((3^a*u)^2) = (3^a*u)^2 + Nat.totient ((3^a*u)^2)) :
    let S := sigma 1 (u^2)
    3^(2*a-1) * (9*S - (6*u^2 + 4*Nat.totient (u^2))) = S := by
  have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr hu).pow_left a).pow 2 2
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc,
    ← pow_mul, mul_comm a 2, sigma_one_apply_prime_pow Nat.prime_three,
    Nat.totient_prime_pow Nat.prime_three (by omega)] at h
  have hgeom := geom_sum_mul_add (2 : ℕ) (2*a+1)
  have hp : (3:ℕ)^(2*a) = 3^(2*a-1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  change (∑ i ∈ Finset.range (2*a+1), 3 ^ i) * 2 + 1 = 3^(2*a+1) at hgeom
  rw [pow_succ, hp] at hgeom
  rw [hp] at h
  dsimp only
  rw [Nat.mul_sub]
  apply Nat.sub_eq_of_eq_add
  norm_num at h
  linarith only [h, congrArg (fun z : ℕ => z * sigma 1 (u^2)) hgeom]


lemma prime_bounds {p u : ℕ} (hp : p.Prime) (hd : p ∣ u) (hu : 0 < u) :
    (p^2+p+1)*u^2 ≤ p^2 * sigma 1 (u^2) ∧
    p * Nat.totient (u^2) ≤ (p-1)*u^2 := by
  have hp1 := hp.one_lt
  constructor
  · obtain ⟨v, rfl⟩ := hd
    have hv : v ≠ 0 := by rintro rfl; simp at hu
    have hv2 : 0 < v^2 := by positivity
    have h₁ : v^2 < p*v^2 := by simpa using Nat.mul_lt_mul_of_pos_right hp1 hv2
    have h₂ : p*v^2 < (p*v)^2 := by
      rw [mul_pow, sq p]
      exact Nat.mul_lt_mul_of_pos_right (by simpa using Nat.mul_lt_mul_of_pos_left hp1 hp.pos) hv2
    have hs : ({v^2, p*v^2, (p*v)^2} : Finset ℕ) ⊆ ((p*v)^2).divisors := by
      intro d h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      refine Nat.mem_divisors.mpr ⟨?_, pow_ne_zero 2 hu.ne'⟩
      rcases h with rfl | rfl | rfl
      · rw [mul_pow]; exact dvd_mul_left _ _
      · exact ⟨p, by ring⟩
      · exact dvd_refl _
    have he := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hs
    rw [Finset.sum_insert (by simp [h₁.ne, (h₁.trans h₂).ne]),
      Finset.sum_pair h₂.ne] at he
    rw [sigma_one_apply]
    calc
      _ = p^2 * (v^2 + (p*v^2 + (p*v)^2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ he
  · have hf := hp.factorization_pos_of_dvd (pow_ne_zero 2 hu.ne') (dvd_pow hd (by decide : 2 ≠ 0))
    let e := (u^2).factorization p
    let v := u^2 / p^e
    have he : 0 < e := hf
    have hv : p^e * v = u^2 := Nat.ordProj_mul_ordCompl_eq_self _ _
    have hc : Nat.Coprime (p^e) v := (Nat.coprime_ordCompl hp (pow_ne_zero 2 hu.ne')).pow_left _
    have ht : p * Nat.totient (p^e) = (p-1)*p^e := by
      rw [Nat.totient_prime_pow hp he, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he, mul_comm]
    calc
      _ = p * Nat.totient (p^e * v) := congrArg (fun z : ℕ => p * Nat.totient z) hv.symm
      _ = (p-1)*p^e * Nat.totient v := by rw [Nat.totient_mul hc, ← mul_assoc, ht]
      _ ≤ (p-1)*p^e * v := Nat.mul_le_mul_left _ (Nat.totient_le _)
      _ = _ := by rw [mul_assoc, hv]

lemma exclude_small {u : ℕ} (hu : 0 < u) {A B C : ℕ}
    (hb : A * sigma 1 (u^2) ≤ B * u^2 + C * Nat.totient (u^2))
    {p : ℕ} (hp : p.Prime) (h : B*p^2 + C*p*(p-1) < A*(p^2+p+1)) :
    ¬ p ∣ u := by
  intro hd
  obtain ⟨hs, ht⟩ := prime_bounds hp hd hu
  have hlt := Nat.mul_lt_mul_of_pos_right h (pow_pos hu 2)
  linarith only [hlt, Nat.mul_le_mul_left A hs, Nat.mul_le_mul_left (C*p) ht,
    Nat.mul_le_mul_left (p^2) hb]

lemma scalar {S T k : ℕ} (hs : 0 < S) (ht : 0 < T)
    (h : 3^k * (9*S - T) = S) :
    padicValNat 3 S = k + padicValNat 3 T ∧
    (k = 1 → 26*S = 3*T) ∧ (3 ≤ k → 242*S ≤ 27*T) := by
  have h₁ : T ≤ 9*S := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le, mul_zero] at h
    omega
  have he := congrArg (fun z : ℕ => z + 3^k*T) h
  rw [← Nat.mul_add, Nat.sub_add_cancel h₁] at he
  have hr : (9*3^k - 1)*S = 3^k*T := by
    rw [Nat.sub_mul, one_mul]
    apply Nat.sub_eq_of_eq_add
    linarith only [he]
  have hpow : 0 < 3^k := by positivity
  have hnot : ¬3 ∣ (9*3^k - 1) := by omega
  have hv := congrArg (padicValNat 3) hr
  rw [padicValNat.mul (show 9*3^k - 1 ≠ 0 by omega) hs.ne', padicValNat.eq_zero_of_not_dvd hnot, zero_add,
    padicValNat.mul hpow.ne' ht.ne', padicValNat.prime_pow] at hv
  refine ⟨hv, ?_, ?_⟩
  · intro hk1
    simpa only [hk1, pow_one] using hr
  · intro hk3
    have ht27 : 27 ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < 3) hk3
    have hl := Nat.mul_le_mul_right (9*S - T) ht27
    rw [h, Nat.mul_sub] at hl
    omega

/-- Once the cofactor is fixed, at most one positive exponent of three is possible. -/
lemma unique_exponent {u a b : ℕ} (hu : ¬ 3 ∣ u) (ha : 0 < a) (hb : 0 < b)
    (ea : sigma 1 ((3^a*u)^2) = (3^a*u)^2 + Nat.totient ((3^a*u)^2))
    (eb : sigma 1 ((3^b*u)^2) = (3^b*u)^2 + Nat.totient ((3^b*u)^2)) :
    a = b := by
  have hu0 : 0 < u := by omega
  have hs := sigma_pos 1 (u^2) (pow_ne_zero _ hu0.ne')
  have ht : 0 < 6*u^2 + 4*Nat.totient (u^2) := by positivity
  have va := (scalar hs ht (k := 2*a-1) (strip_three ha hu ea)).1
  have vb := (scalar hs ht (k := 2*b-1) (strip_three hb hu eb)).1
  omega



-- An extension of the squarefree argument in Iannucci (2017), Theorem 6.
lemma geom_ternary_factor {p q k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ ∑ i ∈ Finset.range (3 ^ k), q ^ i) : 3 ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hc
  have hpow : (q : ZMod p) ^ (3 ^ k) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hc, zero_mul]
  have h0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow
  by_contra h
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left k
  have hdiv := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow)
    (ZMod.orderOf_dvd_card_sub_one h0)
  rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hdiv
  rw [hdiv] at hc
  have hz : ((3 ^ k : ℕ) : ZMod p) = 0 := by simpa using hc
  have hp' := hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ p).mp hz)
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp')

/-- If each local divisor count for m² is a power of three, then a solution
    must have at most twice the exponent of three in m plus one distinct primes. -/
lemma no_ternary_shape (m : ℕ) (hm : m ≠ 0)
    (hc : 2 * m.factorization 3 + 2 ≤ m.primeFactors.card)
    (he : ∀ p ∈ m.primeFactors, ∃ k : ℕ, 2 * m.factorization p + 1 = 3 ^ (k+1)) :
    sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) := by
  intro h
  let S (p : ℕ) := ∑ i ∈ Finset.range (2 * m.factorization p + 1), p ^ i
  have hs : sigma 1 (m ^ 2) = ∏ p ∈ m.primeFactors, S p := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hm),
        Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
    simp only [S, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
  have ht : Nat.totient (m ^ 2) =
      m * (m / ∏ p ∈ m.primeFactors, p) * ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_pow m (by decide : 2 ≠ 0),
      sq, Nat.mul_div_assoc _ (Nat.prod_primeFactors_dvd m)]
  have hprod : m ∣ ∏ p ∈ m.primeFactors, S p := by
    rw [← hs, h, ht, sq, mul_assoc m (m / _)]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  let t := m.primeFactors.erase 3
  have hall (p : ℕ) (hp : p ∈ t) : 3 ∣ p - 1 := by
    obtain ⟨hp3,hpm⟩ := Finset.mem_erase.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hpm
    obtain ⟨q,hq,hd⟩ := hp'.prime.exists_mem_finset_dvd
      ((Nat.dvd_of_mem_primeFactors hpm).trans hprod)
    obtain ⟨k,hk⟩ := he q hq
    unfold S at hd
    rw [hk] at hd
    exact geom_ternary_factor hp' hp3 hd
  have many (f : ℕ → ℕ) (hf : ∀ p ∈ t, 3 ∣ f p) :
      3 ^ (2 * m.factorization 3 + 1) ∣ ∏ p ∈ m.primeFactors, f p := by
    have hcard : 2 * m.factorization 3 + 1 ≤ t.card := by
      unfold t
      by_cases hmem : 3 ∈ m.primeFactors
      · rw [Finset.card_erase_of_mem hmem]
        omega
      · rw [Finset.erase_eq_of_notMem hmem]
        omega
    refine (pow_dvd_pow 3 hcard).trans ?_
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ f hf).trans
      (Finset.prod_dvd_prod_of_subset _ _ f (Finset.erase_subset _ _))
  have ht3 : 3 ^ (2 * m.factorization 3 + 1) ∣ Nat.totient (m ^ 2) := by
    rw [ht]
    exact dvd_mul_of_dvd_right (many (fun p => p - 1) hall) _
  have hs3 : 3 ^ (2 * m.factorization 3 + 1) ∣ sigma 1 (m ^ 2) := by
    rw [hs]
    apply many
    intro p hp
    have hpm := (Finset.mem_erase.mp hp).2
    obtain ⟨k,hk⟩ := he p hpm
    have hcon : p ≡ 1 [MOD 3] :=
      ((Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors hpm).one_le).mpr (hall p hp)).symm
    have hsum : S p ≡ (∑ _i ∈ Finset.range (2 * m.factorization p + 1), (1 : ℕ)) [MOD 3] := by
      apply Nat.ModEq.sum
      intro i _
      simpa only [one_pow] using hcon.pow i
    rw [hk, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
    exact (hsum.dvd_iff dvd_rfl).mpr (dvd_pow_self _ (by omega))
  rw [h] at hs3
  have hd := (Nat.dvd_add_left ht3).mp hs3
  have hh := (Nat.prime_three.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm)).mp hd
  simp [Nat.factorization_pow] at hh

lemma no_squarefree (m : ℕ) (ho : Odd m) (hc : 4 ≤ m.primeFactors.card)
    (h3 : 3 ∣ m) (hs : Squarefree m) :
    sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) := by
  have hm : m ≠ 0 := by obtain ⟨k, hk⟩ := ho; omega
  apply no_ternary_shape m hm
  · rwa [Nat.factorization_eq_one_of_squarefree hs Nat.prime_three h3]
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  exact ⟨0, rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1.H1 := by
  intro h₁ h₂ m ho hc h3 hex he
  have hm : m ≠ 0 := ho.pos.ne'
  let a := m.factorization 3
  let u := m / 3^a
  have ha : 0 < a := Nat.prime_three.factorization_pos_of_dvd hm h3
  have hu : ¬ 3 ∣ u := Nat.not_dvd_ordCompl Nat.prime_three hm
  have hu0 : 0 < u := Nat.ordCompl_pos 3 hm
  have hmu : 3^a*u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have huo : Odd u := Odd.of_dvd_nat ho (Nat.ordCompl_dvd m 3)
  have hf : m.primeFactors = insert 3 u.primeFactors := by
    calc
      _ = (3^a*u).primeFactors := congrArg Nat.primeFactors hmu.symm
      _ = _ := by
        rw [Nat.primeFactors_mul (by positivity) hu0.ne',
          Nat.primeFactors_prime_pow ha.ne' Nat.prime_three, Finset.singleton_union]
  have huc : 3 ≤ u.primeFactors.card := by
    have hn : 3 ∉ u.primeFactors := fun h => hu (Nat.dvd_of_mem_primeFactors h)
    rw [hf, Finset.card_insert_of_notMem hn] at hc
    omega
  have hue : ∃ p ∈ u.primeFactors, p % 3 = 1 := by
    obtain ⟨p,hp,hr⟩ := hex
    rw [hf, Finset.mem_insert] at hp
    exact ⟨p, hp.resolve_left (by omega), hr⟩
  have he' : sigma 1 ((3^a*u)^2) = (3^a*u)^2 + Nat.totient ((3^a*u)^2) := by
    rw [hmu]
    exact he
  have hs := strip_three ha hu he'
  have hpos := sigma_pos 1 (u^2) (pow_ne_zero _ hu0.ne')
  obtain ⟨hv,hl,hh⟩ := scalar hpos (T := 6*u^2 + 4*Nat.totient (u^2))
    (by positivity) (k := 2*a-1) hs
  rw [sigma_three_order hu0.ne'] at hv
  have hshape (hpow : ∃ j : ℕ, 2*a+1 = 3^(j+1))
      (hrest : ∀ p ∈ u.primeFactors, ∃ j : ℕ, 2 * u.factorization p + 1 = 3^(j+1)) :
      u.primeFactors.card ≤ 2*a := by
    by_contra! hmany
    refine no_ternary_shape m hm ?_ ?_ he
    · have hn : 3 ∉ u.primeFactors := fun h => hu (Nat.dvd_of_mem_primeFactors h)
      rw [hf, Finset.card_insert_of_notMem hn]
      change 2*a+2 ≤ _
      omega
    · intro p hp
      rw [hf, Finset.mem_insert] at hp
      rcases hp with rfl | hpu
      · exact hpow
      · have hne : p ≠ 3 := by
          rintro rfl
          exact hu (Nat.dvd_of_mem_primeFactors hpu)
        have heq : u.factorization p = m.factorization p := by
          have herase : u.factorization = m.factorization.erase 3 :=
            Nat.factorization_ordCompl m 3
          rw [herase, Finsupp.erase_ne hne]
        rw [← heq]
        exact hrest p hpu
  by_cases hlow : a = 1
  · have heq : 13 * sigma 1 (u^2) = 9*u^2 + 6*Nat.totient (u^2) := by
      have := hl (by omega)
      omega
    have hns : ¬ (∀ p ∈ u.primeFactors, ∃ j : ℕ, 2 * u.factorization p + 1 = 3^(j+1)) := by
      intro hsu
      have hlittle := hshape ⟨0, by rw [hlow]; decide⟩ hsu
      omega
    rw [hlow] at hv
    exact h₁ u huo hu huc hue hns
      (exclude_small hu0 heq.le (by decide : Nat.Prime 5) (by decide))
      (exclude_small hu0 heq.le (by decide : Nat.Prime 7) (by decide)) hv heq
  · have hbig : 3 ≤ 2*a-1 := by omega
    have hb : 242 * sigma 1 (u^2) ≤ 162*u^2 + 108*Nat.totient (u^2) := by
      have := hh hbig
      omega
    have htest := h₂ u huo hu huc hue
      (exclude_small hu0 hb (by decide : Nat.Prime 5) (by decide))
      (exclude_small hu0 hb (by decide : Nat.Prime 7) (by decide))
      (exclude_small hu0 hb (by decide : Nat.Prime 11) (by decide))
      (exclude_small hu0 hb (by decide : Nat.Prime 13) (by decide))
    dsimp only at htest
    rw [hv, Nat.add_sub_cancel] at htest
    refine htest hbig ⟨a-1, by omega⟩ (hh hbig) ?_ hs
    rw [show 2*a-1+2 = 2*a+1 by omega, show 2*a-1+1 = 2*a by omega]
    exact hshape

end OMA.R_oeis_a228947_R1_H3_R1_H1_R2
