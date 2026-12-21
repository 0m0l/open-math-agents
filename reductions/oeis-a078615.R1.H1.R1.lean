import OMAReductions.R_oeis_a078615_R1

/-!
# Bounding the simple prime by the high prime powers in De Koninck's equation

Credit: @para1lel. The divisor test is @yuka30240's #34992. The split
modulo three and the largest-prime divisibility argument follow @chillout222,
desk note #805668. See also Broughan, De Koninck, Kátai and Luca, JIS 15
(2012), 12.7.5, Lemma 1, and Yamada (arXiv:1906.10001), Theorem 1.2.
The cyclotomic lemma below is by @dk8827 (#1112, via the LTS Wiki).

Fix the exponent j+1 of 2 and the part h of s supported on 3 and repeated
primes. Write D = (2^(j+2)-1) σ(h²). We obtain a finite search for each
such pair, with no bound assumed on the simple prime p or the support of s.

* For b the product of the remaining primes 2 modulo 3, b² divides (p+1)D.
* The remaining primes 1 modulo 3 consume one factor of 3 each, so there
  are at most two. Their combined abundance is at most two.
* Raising the local bounds at primes of b to the seventh power gives
  p^13 rad(h)^28 ≤ 2 D^15. Thus first p, then b, can be enumerated.
* Without any terminal primes, a quotient determines p from b. Otherwise
  the largest terminal prime divides an explicit integer, and a quotient
  determines it once the smaller one (or 1) is specified.

The two uniform exclusions over h and j remain open.
-/

namespace OMA.R_oeis_a078615_R1_H1_R1
open ArithmeticFunction OMA.S_oeis_a078615 OMA.R_oeis_a078615_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega

private lemma rad_split (s : ℕ) (hs : Odd s) :
    ∃ (h : ℕ) (B C : Finset ℕ), 0 < h ∧
      (∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) ∧
      (∀ q ∈ B, q.Prime ∧ q % 3 = 2) ∧
      (∀ q ∈ C, q.Prime ∧ q % 3 = 1) ∧ Disjoint B C ∧
      h.Coprime ((∏ q ∈ B, q) * (∏ q ∈ C, q)) ∧
      s = h * ((∏ q ∈ B, q) * (∏ q ∈ C, q)) := by
  let S := s.primeFactors.filter fun q => q ≠ 3 ∧ ¬ q ^ 2 ∣ s
  obtain ⟨h, he⟩ : (∏ q ∈ S, q) ∣ s :=
    (Finset.prod_dvd_prod_of_subset S s.primeFactors (fun q => q)
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd s)
  have hd : h ∣ s := ⟨_, he.trans (mul_comm _ _)⟩
  have hco : h.Coprime (∏ q ∈ S, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hp, _, hn⟩ := Finset.mem_filter.mp hq
    apply Nat.Coprime.symm
    apply (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
    intro hqh
    apply hn
    rw [sq, he]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun p => p) hq) hqh
  let B := S.filter fun q => q % 3 = 2
  let C := S.filter fun q => ¬ q % 3 = 2
  have hprod : (∏ q ∈ B, q) * (∏ q ∈ C, q) = ∏ q ∈ S, q :=
    Finset.prod_filter_mul_prod_filter_not S (fun q => q % 3 = 2) (fun q => q)
  refine ⟨h, B, C, Nat.pos_of_dvd_of_pos hd hs.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hp, hqh, _⟩ := Nat.mem_primeFactors.mp hq
    have hqt := hco.of_dvd_left hqh
    refine or_iff_not_imp_left.mpr fun hne => ?_
    apply (hqt.pow_left 2).dvd_of_dvd_mul_left
    rw [← he]
    by_contra hn
    have hqs : q ∈ S := Finset.mem_filter.mpr
      ⟨hp.mem_primeFactors (hqh.trans hd) hs.pos.ne', hne, hn⟩
    exact hp.coprime_iff_not_dvd.mp hqt (Finset.dvd_prod_of_mem (fun p => p) hqs)
  · intro q hq
    obtain ⟨hqS, hmod⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1, hmod⟩
  · intro q hq
    obtain ⟨hqS, hmod⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqs, hne, _⟩ := Finset.mem_filter.mp hqS
    have hp := Nat.prime_of_mem_primeFactors hqs
    have hn : q % 3 ≠ 0 := fun hz => hne
      ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp (Nat.dvd_of_mod_eq_zero hz)).symm
    exact ⟨hp, by omega⟩
  · exact Finset.disjoint_left.mpr fun _ hb hc =>
      (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hb).2
  · rw [hprod]
    exact hco
  · rw [hprod]
    exact he.trans (mul_comm _ _)


private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega

private lemma cube_budget (C : Finset ℕ) (hc : ∀ q ∈ C, q.Prime ∧ q%3 = 1)
    (t : ℕ) (ht : Squarefree t) (hd : (∏ q ∈ C, (q^2+q+1)) ∣ 4*t^2) : C.card ≤ 2 := by
  have h3 : 3^C.card ∣ ∏ q ∈ C, (q^2+q+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have h := (hc q hq).2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (q^2), Nat.pow_mod, h]
  have hcop : (3^C.card).Coprime 4 := (show Nat.Coprime 3 4 by decide).pow_left _
  have hpow := hcop.dvd_of_dvd_mul_left (h3.trans hd)
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization (pow_ne_zero 2 ht.ne_zero)).mp hpow
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  have := (Nat.squarefree_iff_factorization_le_one ht.ne_zero).mp ht 3
  omega


/-- For primes at least five the local abundance has seventh power at
most the prime. The endpoint is 31⁷ < 5¹⁵. -/
private lemma inert_seventh (B : Finset ℕ) (hb : ∀ q ∈ B, 5 ≤ q) :
    (∏ q ∈ B, (q^2+q+1))^7 ≤ (∏ q ∈ B, q)^15 := by
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_le_prod' (fun q hq => ?_)
  have h := hb q hq
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 25^7)
  calc
    25^7 * (q^2+q+1)^7 = (25*(q^2+q+1))^7 := (mul_pow _ _ _).symm
    _ ≤ (31*q^2)^7 := Nat.pow_le_pow_left (by nlinarith) 7
    _ = 31^7 * q^14 := by ring
    _ ≤ (25^7 * q) * q^14 := by gcongr; omega
    _ = 25^7 * q^15 := by ring

private lemma last_ratio (C : Finset ℕ) (hc : ∀ q ∈ C, 5 ≤ q) (hn : C.card ≤ 2) :
    (∏ q ∈ C, (q^2+q+1)) ≤ 2*(∏ q ∈ C, q)^2 := by
  have h : 4^C.card * (∏ q ∈ C, (q^2+q+1)) ≤ 5^C.card * (∏ q ∈ C, q)^2 := by
    rw [← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro q hq
    have := hc q hq
    nlinarith
  have hpow : 5^C.card ≤ 2*4^C.card := by interval_cases C.card <;> decide
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^C.card by positivity)
  exact h.trans ((Nat.mul_le_mul_right _ hpow).trans_eq (by ring))

/-- Cancelling the last two square primes before bounding the inert
product keeps the estimate independent of the number of primes. -/
private lemma bootstrap_prime (p D a b c X Y : ℕ) (hp : 0 < p) (hb : 0 < b) (hc : 0 < c)
    (he : 4*a*p^2*b^2*c^2 = (p+1)*D*X*Y)
    (hi : b^2 ∣ (p+1)*D) (hd : 0 < D) (hx : X^7 ≤ b^15) (hy : Y ≤ 2*c^2) :
    p^13*a^14 ≤ 2*D^15 := by
  have h : a*p*b^2 ≤ D*X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*p*c^2 by positivity)
    calc
      a*p*b^2*(4*p*c^2) = 4*a*p^2*b^2*c^2 := by ring
      _ = _ := he
      _ ≤ (2*p)*D*X*(2*c^2) := by gcongr; omega
      _ = D*X*(4*p*c^2) := by ring
  have h7 : (a*p)^7 ≤ D^7*b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^14 by positivity)
    calc
      (a*p)^7*b^14 = (a*p*b^2)^7 := by ring
      _ ≤ (D*X)^7 := Nat.pow_le_pow_left h 7
      _ = D^7 * X^7 := mul_pow _ _ _
      _ ≤ D^7 * b^15 := Nat.mul_le_mul_left _ hx
      _ = D^7*b*b^14 := by ring
  have h2 := Nat.le_of_dvd (show 0 < (p+1)*D by positivity) hi
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    p^13*a^14*p = ((a*p)^7)^2 := by ring
    _ ≤ (D^7*b)^2 := Nat.pow_le_pow_left h7 2
    _ = D^14 * b^2 := by ring
    _ ≤ D^14 * ((2*p)*D) := Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_right D (by omega)))
    _ = 2*D^15*p := by ring

private lemma rt_split (C : Finset ℕ) (hp : ∀ q ∈ C, q.Prime ∧ q % 3 = 1)
    (hc : C.card ≤ 2) (hne : C ≠ ∅) :
    ∃ x y : ℕ, (x = 1 ∨ (x.Prime ∧ x % 3 = 1)) ∧ y.Prime ∧ y % 3 = 1 ∧ x < y ∧
      (∏ q ∈ C, q) = x * y ∧
      (∏ q ∈ C, (q ^ 2 + q + 1)) = (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  rcases (show C.card = 1 ∨ C.card = 2 by omega) with h | h
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨hy, hym⟩ := hp y (by simp)
    exact ⟨1, y, Or.inl rfl, hy, hym, hy.one_lt, by simp, by simp⟩
  · obtain ⟨x, y, hxy, rfl⟩ : ∃ x y : ℕ, x < y ∧ C = {x, y} := by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h
      rcases lt_or_gt_of_ne huv with huv | hvu
      · exact ⟨u, v, huv, rfl⟩
      · exact ⟨v, u, hvu, Finset.pair_comm u v⟩
    have hx := hp x (by simp)
    obtain ⟨hy, hym⟩ := hp y (by simp)
    refine ⟨x, y, Or.inr hx, hy, hym, hxy, Finset.prod_pair hxy.ne, ?_⟩
    rw [if_neg hx.1.ne_one, Finset.prod_pair hxy.ne]

private lemma rt_dvd {B K X y : ℕ} (hy : y.Prime) (hX : 0 < X) (hlt : X < y ^ 2)
    (he : B * y ^ 2 = K * X * (y ^ 2 + y + 1)) : y ∣ K := by
  have hco : y.Coprime (y ^ 2 + y + 1) := by
    refine hy.coprime_iff_not_dvd.mpr fun hd => hy.not_dvd_one ?_
    exact (Nat.dvd_add_iff_right (dvd_add (dvd_pow_self y (by decide : 2 ≠ 0))
      (dvd_refl y))).mpr hd
  have hd : y ^ 2 ∣ K * X := by
    apply (hco.pow_left 2).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_left _ _
  by_contra hn
  exact Nat.not_dvd_of_pos_of_lt hX hlt
    (((hy.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left hd)

private lemma rt_quotient {B U y : ℕ} (hu : 0 < U) (hy : 0 < y)
    (he : B * y ^ 2 = U * (y ^ 2 + y + 1)) :
    B > U ∧ y = 1 + U / (B - U) := by
  have hb : U < B := by
    apply Nat.lt_of_mul_lt_mul_right (a := y ^ 2)
    rw [he]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hu
  have hv : (B - U) * y ^ 2 = U * (y + 1) := by
    rw [Nat.sub_mul, he, add_assoc, Nat.mul_add, Nat.add_sub_cancel_left]
  refine ⟨hb, ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  have hd : U / (B - U) = t := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (t + 1))
      rw [← hv]
      nlinarith only [Nat.zero_le (B - U)]
    · apply Nat.lt_of_mul_lt_mul_right (a := t.succ + 1)
      rw [← hv]
      nlinarith only [Nat.sub_pos_of_lt hb, Nat.zero_le (t * (B - U))]
  omega

private lemma terminal_recovery (A K : ℕ) (C : Finset ℕ) (hk : 0 < K)
    (hp : ∀ q ∈ C, q.Prime ∧ q % 3 = 1) (hc : C.card ≤ 2)
    (he : A * (∏ q ∈ C, q) ^ 2 = K * (∏ q ∈ C, (q ^ 2 + q + 1))) :
    (C = ∅ ∧ A = K) ∨ ∃ x y : ℕ, (x = 1 ∨ (x.Prime ∧ x % 3 = 1)) ∧
      y.Prime ∧ y % 3 = 1 ∧ x < y ∧ y ∣ K ∧ (∏ q ∈ C, q) = x * y ∧
      (let U := K * (if x = 1 then 1 else x ^ 2 + x + 1)
       A * x ^ 2 > U ∧ y = 1 + U / (A * x ^ 2 - U) ∧ A * (x * y) ^ 2 = U * (y ^ 2 + y + 1)) := by
  by_cases h : C = ∅
  · exact Or.inl ⟨h, by simpa [h] using he⟩
  obtain ⟨x, y, hx, hy, hym, hxy, hp₁, hp₂⟩ := rt_split C hp hc h
  let X := if x = 1 then 1 else x ^ 2 + x + 1
  have hX : 0 < X := by unfold X; split <;> omega
  have hlt : X < y ^ 2 := by
    have hxpos : 0 < x := hx.elim (fun h => by omega) (fun h => h.1.pos)
    have hs : (x + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy 2
    unfold X
    split <;> nlinarith
  rw [hp₁, hp₂, ← mul_assoc] at he
  have he' : A * x ^ 2 * y ^ 2 = K * X * (y ^ 2 + y + 1) := by
    rw [mul_assoc, ← mul_pow]
    exact he
  obtain ⟨hb, hr⟩ := rt_quotient (Nat.mul_pos hk hX) hy.pos he'
  exact Or.inr ⟨x, y, hx, hy, hym, hxy, rt_dvd hy hX hlt he', hp₁, hb, hr, he⟩

private lemma radical_pair (s p : ℕ) (hp : p.Prime) (hn : ¬p ∣ s^2) :
    Squarefree (rad (s^2) * p) := by
  have hc : p.Coprime (rad (s^2)) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    apply (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq)).mpr
    rintro rfl
    exact hn (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.squarefree_mul hc.symm]
  refine ⟨?_,hp.squarefree⟩
  unfold rad
  rw [← Nat.radical_eq_prod_primeFactors]
  exact UniqueFactorizationMonoid.squarefree_radical

private lemma block_formulas (s h : ℕ) (B C : Finset ℕ)
    (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) (hc : ∀ q ∈ C, q.Prime ∧ q%3 = 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (∏ q ∈ C, q)))
    (hs : s = h * ((∏ q ∈ B, q) * (∏ q ∈ C, q))) :
    a (s^2) = a (h^2) * (∏ q ∈ B, q)^2 * (∏ q ∈ C, q)^2 ∧
    sigma 1 (s^2) = sigma 1 (h^2) * (∏ q ∈ B, (q^2+q+1)) * (∏ q ∈ C, (q^2+q+1)) := by
  have hb' : ∀ q ∈ B, q.Prime := fun q hq => (hb q hq).1
  have hc' : ∀ q ∈ C, q.Prime := fun q hq => (hc q hq).1
  have hbc : (∏ q ∈ B, q).Coprime (∏ q ∈ C, q) := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    apply (Nat.coprime_primes (hb' q hq) (hc' r hr)).mpr
    rintro rfl
    have := (hb q hq).2
    have := (hc q hr).2
    omega
  have h0 := (hcop.pow_left 2).pow_right 2
  rw [mul_pow] at h0
  have h1 := (hbc.pow_left 2).pow_right 2
  rw [hs, mul_pow, mul_pow, a_mul_of_coprime h0, a_mul_of_coprime h1,
    isMultiplicative_sigma.map_mul_of_coprime h0, isMultiplicative_sigma.map_mul_of_coprime h1,
    phi_product B hb', phi_product C hc']
  have aux (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) : a ((∏ q ∈ S, q)^2) = (∏ q ∈ S, q)^2 := by
    unfold a rad
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.primeFactors_prod hS]
  rw [aux B hb', aux C hc', mul_assoc, mul_assoc (sigma 1 (h^2))]
  exact ⟨rfl,rfl⟩

private lemma test_balance (s d j : ℕ) (hd : d ∣ 4*a (s^2))
    (hv : sigma 1 (s^2) ∣ (4*a (s^2)/d)*(d-1)^2)
    (he : (4*a (s^2)/d)*(d-1)^2/sigma 1 (s^2)+1 = 2^(j+2)) :
    4*(rad (s^2)*(d-1))^2 = d*(2^(j+2)-1)*sigma 1 (s^2) := by
  rw [← he, Nat.add_sub_cancel, mul_assoc d, Nat.div_mul_cancel hv, ← mul_assoc,
    Nat.mul_div_cancel' hd, mul_pow]
  unfold a
  ring


private lemma simple_quotient (p T Z : ℕ) (hp : 0 < p) (hz : 0 < Z)
    (he : Z*p^2 = (p+1)*T) : p = 1 + T/Z := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h : T/Z = r := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < r.succ+1 by omega)
      rw [← he]
      nlinarith only [hz]
    · apply Nat.lt_of_mul_lt_mul_left (a := r.succ+1)
      rw [← he]
      nlinarith only [hz, Nat.zero_le (Z*r)]
  omega

/-- No prime occurring just once in s is 1 modulo 3. -/
def H1 : Prop :=
  ∀ h j : ℕ, Odd h → (∀ q ∈ h.primeFactors, q = 3 ∨ q^2 ∣ h) →
    let D := (2^(j+2)-1) * sigma 1 (h^2)
    ∀ p : ℕ, p.Prime → p%8 = 3 → p^13 * a (h^2)^14 ≤ 2*D^15 →
    ∀ B : Finset ℕ, (∀ q ∈ B, q.Prime ∧ q%3 = 2 ∧ 5 ≤ q) →
      let b := ∏ q ∈ B, q
      let T := D * (∏ q ∈ B, (q^2+q+1))
      let Z := 4 * a (h^2) * b^2
      b^2 ∣ (p+1)*D → h.Coprime b → ¬p ∣ (h*b)^2 → 2 ≤ ((h*b)^2).primeFactors.card →
      p = 1 + T/Z → Z*p^2 ≠ (p+1)*T

/-- One or two primes occurring just once in s are 1 modulo 3.
The sentinel x = 1 is used for a singleton. -/
def H2 : Prop :=
  ∀ h j : ℕ, Odd h → (∀ q ∈ h.primeFactors, q = 3 ∨ q^2 ∣ h) →
    let D := (2^(j+2)-1) * sigma 1 (h^2)
    ∀ p : ℕ, p.Prime → p%8 = 3 → p^13 * a (h^2)^14 ≤ 2*D^15 →
    ∀ B : Finset ℕ, (∀ q ∈ B, q.Prime ∧ q%3 = 2 ∧ 5 ≤ q) →
      let b := ∏ q ∈ B, q
      let K := (p+1)*D * (∏ q ∈ B, (q^2+q+1))
      let A := 4 * a (h^2) * p^2 * b^2
      b^2 ∣ (p+1)*D → ∀ x : ℕ, (x = 1 ∨ (x.Prime ∧ x%3 = 1)) →
        let U := K * (if x = 1 then 1 else x^2+x+1)
        let y := 1 + U/(A*x^2-U)
        A*x^2 > U → x < y → y ∣ K → y.Prime → y%3 = 1 →
        h.Coprime (b*(x*y)) → ¬p ∣ (h*(b*(x*y)))^2 → 2 ≤ ((h*(b*(x*y)))^2).primeFactors.card →
        A*(x*y)^2 ≠ U*(y^2+y+1)

theorem main : H1 → H2 → OMA.R_oeis_a078615_R1.H1 := by
  intro h1 h2 s d hs u hcard hd hd8 hp hn t hv j he
  let p := d-1
  have hdp : d = p+1 := by unfold p; omega
  have hp8 : p%8 = 3 := by omega
  have hp' : p.Prime := hp
  obtain ⟨h,B,C,hh,hshape,hb,hc,_,hcop,hfac⟩ := rad_split s hs
  let b := ∏ q ∈ B, q
  let c := ∏ q ∈ C, q
  let X := ∏ q ∈ B, (q^2+q+1)
  let Y := ∏ q ∈ C, (q^2+q+1)
  let D := (2^(j+2)-1) * sigma 1 (h^2)
  have hD : 0 < D := Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (by omega : j+2 ≠ 0))) (sigma_pos_iff.mpr (by positivity))
  have hb0 : 0 < b := Finset.prod_pos fun q hq => (hb q hq).1.pos
  have hc0 : 0 < c := Finset.prod_pos fun q hq => (hc q hq).1.pos
  have hx : 0 < X := Finset.prod_pos fun _ _ => by omega
  have ho : Odd h := hs.of_dvd_nat ⟨b*c,hfac⟩
  have hb5 (q : ℕ) (hq : q ∈ B) : 5 ≤ q := by
    have hdq : q ∣ b := Finset.dvd_prod_of_mem _ hq
    have hodd := hs.of_dvd_nat (hdq.trans (show b ∣ s by rw [hfac]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
    have := (hb q hq).2
    rw [Nat.odd_iff] at hodd
    omega
  have hc5 (q : ℕ) (hq : q ∈ C) : 5 ≤ q := by
    have hq1 := (hc q hq).1.two_le
    have hq2 := (hc q hq).2
    have hq3 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) (hc 4 hq).1
    omega
  obtain ⟨hrad,hsig⟩ := block_formulas s h B C hb hc hcop hfac
  have hbal := test_balance s d j hd hv he
  have hraw : 4*(rad (s^2)*p)^2 = (p+1)*D*X*Y := by
    change 4*(rad (s^2)*p)^2 = d*(2^(j+2)-1)*sigma 1 (s^2) at hbal
    rw [hbal, hsig,hdp]
    unfold D X Y
    ring
  have hsize := cube_budget C hc _ (radical_pair s p hp' hn) (by rw [hraw]; exact dvd_mul_left _ _)
  have hprod : 4*a (h^2)*p^2*b^2*c^2 = (p+1)*D*X*Y := by
    rw [← hraw, mul_pow]
    change 4*a (h^2)*p^2*b^2*c^2 = 4*(a (s^2)*p^2)
    rw [hrad]
    unfold b c
    ring
  have hbd : b^2 ∣ (p+1)*D := by
    apply (inert_coprime B B hb).dvd_of_dvd_mul_right
    apply (inert_coprime B C hb).dvd_of_dvd_mul_right
    change b^2 ∣ (p+1)*D*X*Y
    rw [← hprod]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have bound := bootstrap_prime p D _ b c X Y hp'.pos hb0 hc0 hprod hbd hD
    (inert_seventh B hb5) (last_ratio C hc5 hsize)
  have bset (q : ℕ) (hq : q ∈ B) := And.intro (hb q hq).1 (And.intro (hb q hq).2 (hb5 q hq))
  change 2 ≤ (s^2).primeFactors.card at hcard
  change ¬p ∣ s^2 at hn
  change s = h*(b*c) at hfac
  change h.Coprime (b*c) at hcop
  rcases terminal_recovery (4*a (h^2)*p^2*b^2) ((p+1)*D*X) C (by positivity) hc hsize hprod with
    ⟨hC,hK⟩ | ⟨x,y,hx',hy,hy3,hxy,hdy,hcxy,hU,hyq,hr⟩
  · have hc1 : c = 1 := by simp [c,hC]
    rw [hc1,mul_one] at hfac hcop
    rw [hfac] at hn hcard
    have hz : 0 < 4*a (h^2)*b^2 := by unfold a; have := rad_pos (h^2); positivity
    have e : 4*a (h^2)*b^2*p^2 = (p+1)*(D*X) := by
      calc
        _ = 4*a (h^2)*p^2*b^2 := by ring
        _ = _ := hK.trans (by ring)
    exact h1 h j ho hshape p hp' hp8 bound B bset hbd hcop hn hcard
      (simple_quotient p _ _ hp'.pos hz e) e
  · change c = x*y at hcxy
    rw [hcxy] at hfac hcop
    rw [hfac] at hn hcard
    have step := h2 h j ho hshape p hp' hp8 bound B bset hbd x hx' hU
    rw [← hyq] at step
    exact step hxy hdy hy hy3 hcop hn hcard hr

end OMA.R_oeis_a078615_R1_H1_R1

