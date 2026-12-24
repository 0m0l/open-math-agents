import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1

/-!
For the branches with prefix 3² 5² 11² 67, use primitivity and size to force
five exponents to one. A middle interval of proper-divisor subset sums then
lifts along the four squarefree prime factors. This leaves two bounded
congruences for the first two primes and the product of the last two.
The original numerical bound was established computationally by Wenjie Fang
(arXiv:2207.12906).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R2
open Finset

theorem base_sigma : (∑ d ∈ (1824075 : ℕ).divisors, d) = 3644732 := by
  have h₁ : Nat.Coprime (3^2) (5^2) := by decide
  have h₂ : Nat.Coprime (3^2*5^2) (11^2) := by decide
  have h₃ : Nat.Coprime (3^2*5^2*11^2) (67^1) := by decide
  rw [show (1824075 : ℕ) = 3^2*5^2*11^2*67^1 by decide,
    h₃.sum_divisors_mul,h₂.sum_divisors_mul,h₁.sum_divisors_mul]
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 11),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 67)]
  decide

theorem base_coprime {p : ℕ} (hp : p.Prime) (h : 67 < p) : Nat.Coprime 1824075 p := by
  rw [show (1824075 : ℕ) = 3^2*5^2*11^2*67 by decide]
  repeat' apply Nat.Coprime.mul_left
  all_goals first | apply Nat.Coprime.pow_left | skip
  all_goals exact (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm

theorem sigma_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 67 < p) (hb : p < q) :
    (∑ d ∈ (1824075*p*q).divisors, d) = 3644732*(p+1)*(q+1) := by
  have cp := base_coprime hp ha
  have cq := (base_coprime hq (by omega)).mul_left (Nat.coprime_of_lt_prime hp.ne_zero hb hq).symm
  rw [cq.sum_divisors_mul,cp.sum_divisors_mul,base_sigma,Nat.Prime.divisors hp,Nat.Prime.divisors hq]
  simp [hp.ne_one.symm,hq.ne_one.symm,add_comm]

/-- Two tail primes at most 2100 already give an abundant divisor at the
minimal exponent of 67. -/
theorem small_pair_abundant {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 67 < p)
    (hb : p < q) (h : q ≤ 2100) : (1824075*p*q).Abundant := by
  rw [Nat.abundant_iff_sum_divisors,sigma_two hp hq ha hb]
  have h₁ := Nat.mul_le_mul_left p h
  have h₂ := Nat.mul_le_mul_left q (show p ≤ 2100 by omega)
  nlinarith

/-- At least two factors of 67 make the second tail prime small enough for
the abundant-divisor certificate. -/
theorem square_cap {p q r s n : ℕ} (hp : 1657 ≤ p) (_hq : p ≤ q) (hr : q ≤ r) (hs : r ≤ s)
    (hn : 1824075*67*p*q*r*s ≤ n) (hb : n < 10^21) : q ≤ 2100 := by
  by_contra! h
  have l := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left (1824075*67) hp) (show 2101 ≤ q by omega)) (show 2101 ≤ r by omega))
    (show 2101 ≤ s by omega)
  omega

/-- Every large tail prime appears only once below the size cutoff. -/
theorem tail_cap {p q r s x n : ℕ} (hp : 1657 ≤ p) (hq : 1657 ≤ q) (hr : 1657 ≤ r)
    (hs : 1657 ≤ s) (hx : 1657 ≤ x) (hn : 1824075*p*q*r*s*x ≤ n) (hb : n < 10^21) : False := by
  have l := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 1824075 hp) hq) hr) hs) hx
  omega

/-- In this branch, primitivity and the size bound force all five
unknown exponents to one. They also force the second tail prime above 2100. -/
theorem primitive_window {p q r s a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp0 : 1657 ≤ p) (hpq : p < q)
    (hqr : q ≤ r) (hrs : r ≤ s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (bound : 27225*67^a*p^b*q^c*r^d*s^e < 10^21)
    (prim : ∀ v ∈ (27225*67^a*p^b*q^c*r^d*s^e).properDivisors, v.Deficient) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ 2100 < q := by
  let n := 27225*67^a*p^b*q^c*r^d*s^e
  change n < _ at bound
  change ∀ v ∈ n.properDivisors, v.Deficient at prim
  have onepow (x f : ℕ) (_hx : 0 < x) (hf : 1 ≤ f) : x ∣ x^f := dvd_pow_self _ (by omega)
  have bigpow (x f : ℕ) (_hx : 0 < x) (hf : 2 ≤ f) : x*x ∣ x^f := by
    simpa [pow_two] using pow_dvd_pow x hf
  have pp : 0 < p := by omega
  have pq : 0 < q := by omega
  have pr : 0 < r := by omega
  have ps : 0 < s := by omega
  have hpos : 0 < n := by dsimp [n]; positivity
  have baseprod : 1824075*p*q*r*s ∣ n := by
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul_left 27225 (onepow 67 a (by decide) ha)) (onepow p b (by omega) hb))
      (onepow q c (by omega) hc)) (onepow r d (by omega) hd)) (onepow s e (by omega) he)
  have pair := dvd_trans (show 1824075*p*q ∣ 1824075*p*q*r*s from
      (dvd_mul_right _ r).trans (dvd_mul_right _ s)) baseprod
  have strict : 1824075*p*q < n := by
    have lo := Nat.le_of_dvd hpos baseprod
    have h₁ : 1824075*p*q < 1824075*p*q*r := lt_mul_of_one_lt_right (by positivity) (by omega)
    have h₂ : 1824075*p*q*r ≤ 1824075*p*q*r*s := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hqbound : 2100 < q := by
    by_contra! h
    have ab := small_pair_abundant hp hq (by omega) hpq h
    have de := prim _ (Nat.mem_properDivisors.mpr ⟨pair,strict⟩)
    exact (Nat.not_lt_of_ge ab.le) de
  have za : a = 1 := by
    by_contra! h
    have div : 1824075*67*p*q*r*s ∣ n := by
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul_left 27225 (bigpow 67 a (by decide) (by omega))) (onepow p b (by omega) hb))
        (onepow q c (by omega) hc)) (onepow r d (by omega) hd)) (onepow s e (by omega) he)
    have := square_cap hp0 hpq.le hqr hrs (Nat.le_of_dvd hpos div) bound
    omega
  have flat : ∀ x ∈ [p,q,r,s], ¬ 1824075*p*q*r*s*x ∣ n := by
    intro x hx hdiv
    have xmin : 1657 ≤ x := by simp at hx; rcases hx with h|h|h|h <;> omega
    exact tail_cap hp0 (by omega) (by omega) (by omega) xmin (Nat.le_of_dvd hpos hdiv) bound
  refine ⟨za,?_,?_,?_,?_,hqbound⟩
  · by_contra! h
    apply flat p (by simp)
    have div := (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 27225 (onepow 67 a (by decide) ha)) (bigpow p b (by omega) (by omega))) (onepow q c (by omega) hc)) (onepow r d (by omega) hd)) (onepow s e (by omega) he))
    dsimp [n]
    convert div using 1
    ring
  · by_contra! h
    apply flat q (by simp)
    have div := (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 27225 (onepow 67 a (by decide) ha)) (onepow p b (by omega) hb)) (bigpow q c (by omega) (by omega))) (onepow r d (by omega) hd)) (onepow s e (by omega) he))
    dsimp [n]
    convert div using 1
    ring
  · by_contra! h
    apply flat r (by simp)
    have div := (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 27225 (onepow 67 a (by decide) ha)) (onepow p b (by omega) hb)) (onepow q c (by omega) hc)) (bigpow r d (by omega) (by omega))) (onepow s e (by omega) he))
    dsimp [n]
    convert div using 1
    ring
  · by_contra! h
    apply flat s (by simp)
    have div := (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 27225 (onepow 67 a (by decide) ha)) (onepow p b (by omega) hb)) (onepow q c (by omega) hc)) (onepow r d (by omega) hd)) (bigpow s e (by omega) (by omega)))
    dsimp [n]
    convert div using 1
    ring

private theorem add_coin {L M B v : ℕ}
    (h : ∀ x : ℕ, 23 ≤ x → x ≤ L →
      ∃ t : Finset ℕ, (∀ u ∈ t, u ∣ B ∧ u ≤ M) ∧ (∑ u ∈ t, u) = x)
    (hd : v ∣ B) (hM : M < v) (hv : v + 23 ≤ L+1) :
    ∀ x : ℕ, 23 ≤ x → x ≤ L+v →
      ∃ t : Finset ℕ, (∀ u ∈ t, u ∣ B ∧ u ≤ v) ∧ (∑ u ∈ t, u) = x := by
  intro x hx hcap
  by_cases hs : x ≤ L
  · obtain ⟨t,ht,hsum⟩ := h x hx hs
    exact ⟨t,fun u hu => ⟨(ht u hu).1,(ht u hu).2.trans hM.le⟩,hsum⟩
  obtain ⟨t,ht,hsum⟩ := h (x-v) (by omega) (by omega)
  have hn : v ∉ t := fun hmem => hM.not_ge (ht v hmem).2
  refine ⟨insert v t,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨hd,le_rfl⟩
    · exact ⟨(ht u hu).1,(ht u hu).2.trans hM.le⟩
  · rw [sum_insert hn,hsum]; omega

theorem base_cover : ∀ x : ℕ, 23 ≤ x → x ≤ 200000 →
    ∃ t ⊆ (1824075 : ℕ).properDivisors, (∑ u ∈ t, u) = x := by
  let D : Finset ℕ := {1,3,5,9,11,15,25,33}
  have initial : ∀ x ∈ Icc 23 79, ∃ t ∈ D.powerset, (∑ u ∈ t, u) = x := by decide +kernel
  have valid : ∀ u ∈ D, u ∣ 1824075 ∧ u ≤ 33 := by decide
  have t0 (x : ℕ) (hx : 23 ≤ x) (h : x ≤ 79) :
      ∃ t : Finset ℕ, (∀ u ∈ t, u ∣ 1824075 ∧ u ≤ 33) ∧ (∑ u ∈ t, u) = x := by
    obtain ⟨t,ht,hs⟩ := initial x (mem_Icc.mpr ⟨hx,h⟩)
    exact ⟨t,fun u hu => valid u (mem_powerset.mp ht hu),hs⟩
  have t1 := add_coin (v := 45) t0 (by decide) (by decide) (by decide)
  have t2 := add_coin (v := 55) t1 (by decide) (by decide) (by decide)
  have t3 := add_coin (v := 67) t2 (by decide) (by decide) (by decide)
  have t4 := add_coin (v := 75) t3 (by decide) (by decide) (by decide)
  have t5 := add_coin (v := 99) t4 (by decide) (by decide) (by decide)
  have t6 := add_coin (v := 121) t5 (by decide) (by decide) (by decide)
  have t7 := add_coin (v := 165) t6 (by decide) (by decide) (by decide)
  have t8 := add_coin (v := 201) t7 (by decide) (by decide) (by decide)
  have t9 := add_coin (v := 225) t8 (by decide) (by decide) (by decide)
  have t10 := add_coin (v := 275) t9 (by decide) (by decide) (by decide)
  have t11 := add_coin (v := 335) t10 (by decide) (by decide) (by decide)
  have t12 := add_coin (v := 363) t11 (by decide) (by decide) (by decide)
  have t13 := add_coin (v := 495) t12 (by decide) (by decide) (by decide)
  have t14 := add_coin (v := 603) t13 (by decide) (by decide) (by decide)
  have t15 := add_coin (v := 605) t14 (by decide) (by decide) (by decide)
  have t16 := add_coin (v := 737) t15 (by decide) (by decide) (by decide)
  have t17 := add_coin (v := 825) t16 (by decide) (by decide) (by decide)
  have t18 := add_coin (v := 1005) t17 (by decide) (by decide) (by decide)
  have t19 := add_coin (v := 1089) t18 (by decide) (by decide) (by decide)
  have t20 := add_coin (v := 1675) t19 (by decide) (by decide) (by decide)
  have t21 := add_coin (v := 1815) t20 (by decide) (by decide) (by decide)
  have t22 := add_coin (v := 2211) t21 (by decide) (by decide) (by decide)
  have t23 := add_coin (v := 2475) t22 (by decide) (by decide) (by decide)
  have t24 := add_coin (v := 3015) t23 (by decide) (by decide) (by decide)
  have t25 := add_coin (v := 3025) t24 (by decide) (by decide) (by decide)
  have t26 := add_coin (v := 3685) t25 (by decide) (by decide) (by decide)
  have t27 := add_coin (v := 5025) t26 (by decide) (by decide) (by decide)
  have t28 := add_coin (v := 5445) t27 (by decide) (by decide) (by decide)
  have t29 := add_coin (v := 6633) t28 (by decide) (by decide) (by decide)
  have t30 := add_coin (v := 8107) t29 (by decide) (by decide) (by decide)
  have t31 := add_coin (v := 9075) t30 (by decide) (by decide) (by decide)
  have t32 := add_coin (v := 11055) t31 (by decide) (by decide) (by decide)
  have t33 := add_coin (v := 15075) t32 (by decide) (by decide) (by decide)
  have t34 := add_coin (v := 18425) t33 (by decide) (by decide) (by decide)
  have t35 := add_coin (v := 24321) t34 (by decide) (by decide) (by decide)
  have t36 := add_coin (v := 27225) t35 (by decide) (by decide) (by decide)
  have t37 := add_coin (v := 33165) t36 (by decide) (by decide) (by decide)
  have t38 := add_coin (v := 40535) t37 (by decide) (by decide) (by decide)
  intro x hx hl
  obtain ⟨t,ht,hs⟩ := t38 x hx (hl.trans (by decide))
  refine ⟨t,fun u hu => Nat.mem_properDivisors.mpr ⟨(ht u hu).1,(ht u hu).2.trans_lt (by decide)⟩,hs⟩

theorem lift_cover {N p L : ℕ} (hp : p.Prime) (hn : ¬p ∣ N) (wide : 23*p+23 ≤ L)
    (h : ∀ x : ℕ, 23 ≤ x → x ≤ L → ∃ t ⊆ N.properDivisors, (∑ u ∈ t, u) = x) :
    ∀ x : ℕ, 23 ≤ x → x ≤ L*p → ∃ t ⊆ (N*p).properDivisors, (∑ u ∈ t, u) = x := by
  intro x hx hu
  have lift₁ {t : Finset ℕ} (ht : t ⊆ N.properDivisors) : t ⊆ (N*p).properDivisors := by
    intro i hi
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (ht hi)
    exact Nat.mem_properDivisors.mpr ⟨hd.trans (dvd_mul_right _ _),hl.trans_le (Nat.le_mul_of_pos_right _ hp.pos)⟩
  by_cases hxL : x ≤ L
  · obtain ⟨t,ht,hs⟩ := h x hx hxL
    exact ⟨t,lift₁ ht,hs⟩
  let b := (x-23)/p
  let a := 23+(x-23)%p
  have hb : 23 ≤ b := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hb' : b ≤ L := Nat.le_of_mul_le_mul_right (by
    calc b*p ≤ x-23 := Nat.div_mul_le_self .. 
         _ ≤ L*p := by omega) hp.pos
  have ha : a ≤ L := by
    dsimp [a]; have := Nat.mod_lt (x-23) hp.pos
    omega
  obtain ⟨t,ht,hst⟩ := h a (by dsimp [a]; omega) ha
  obtain ⟨v,hv,hsv⟩ := h b hb hb'
  have disj : Disjoint t (v.image (fun i => i*p)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
    exact hn ((dvd_mul_left _ _).trans (Nat.mem_properDivisors.mp (ht hi)).1)
  refine ⟨t ∪ v.image (fun i => i*p),union_subset (lift₁ ht) ?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hv hj)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hd p,Nat.mul_lt_mul_of_pos_right hl hp.pos⟩
  · rw [sum_union disj,sum_image (by
      intro i _ j _ he; exact Nat.eq_of_mul_eq_mul_right hp.pos he),← sum_mul,hsv,hst]
    have he := Nat.mod_add_div (x-23) p
    dsimp [a,b]
    rw [Nat.mul_comm p] at he
    omega

private theorem obstruction {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (h₀ : 1657 ≤ p) (h₁ : p < q) (h₂ : q < r) (h₃ : r < s)
    (bound : 1824075*p*q*r*s < 10^21) (hw : (1824075*p*q*r*s).Weird) :
    (1822366*(p+1)*(q+1) ∣ 1824075*p*q*(r*s)+1) ∨
    (1822366*(p+1)*(q+1) ∣ 1824075*p*q*(r*s)+11) := by
  let N := 1824075*p*q*r*s
  let S := 3644732*(p+1)*(q+1)*(r+1)*(s+1)
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have pos : 0 < N := by dsimp [N]; positivity
  have cnr : (1824075*p*q).Coprime r :=
    ((base_coprime hr (by omega)).mul_left (Nat.coprime_of_lt_prime hp.ne_zero (by omega) hr).symm).mul_left
      (Nat.coprime_of_lt_prime hq.ne_zero h₂ hr).symm
  have cns : (1824075*p*q*r).Coprime s :=
    (((base_coprime hs (by omega)).mul_left (Nat.coprime_of_lt_prime hp.ne_zero (by omega) hs).symm).mul_left
      (Nat.coprime_of_lt_prime hq.ne_zero (by omega) hs).symm).mul_left (Nat.coprime_of_lt_prime hr.ne_zero h₃ hs).symm
  have sig : (∑ i ∈ N.divisors,i) = S := by
    dsimp [N,S]
    rw [cns.sum_divisors_mul,cnr.sum_divisors_mul,sigma_two hp hq (by omega) h₁,hr.divisors,hs.divisors]
    simp [hr.ne_one.symm,hs.ne_one.symm,add_comm]
  have hpc : p < 5000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1824075 h)
      (show 5000 ≤ q by omega)) (show 5000 ≤ r by omega)) (show 5000 ≤ s by omega)
    omega
  have hsc : s < 130000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1824075 h₀)
      (show 1657 ≤ q by omega)) (show 1657 ≤ r by omega)) h
    omega
  have g₁ := lift_cover hp ((hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega)).symm)) (L := 200000) (by omega) base_cover
  have cq := (base_coprime hq (by omega)).mul_left (Nat.coprime_of_lt_prime hp.ne_zero h₁ hq).symm
  have g₂ := lift_cover hq (hq.coprime_iff_not_dvd.mp cq.symm) (L := 200000*p) (by omega) g₁
  have l₂ : 200000*p ≤ 200000*p*q := Nat.le_mul_of_pos_right _ qp
  have l₃ : 200000*p*q ≤ 200000*p*q*r := Nat.le_mul_of_pos_right _ rp
  have g₃ := lift_cover hr (hr.coprime_iff_not_dvd.mp cnr.symm) (L := 200000*p*q) (by omega) g₂
  have g₄ := lift_cover hs (hs.coprime_iff_not_dvd.mp cns.symm) (L := 200000*p*q*r) (by omega) g₃
  have excessBound : S ≤ 2*N + 200000*p*q*r*s := by
    have mulBound (x : ℕ) (h : 100 ≤ x) : 100*(x+1) ≤ 101*x := by omega
    have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (mulBound p (by omega)) (mulBound q (by omega))) (mulBound r (by omega))) (mulBound s (by omega))
    dsimp [S,N]
    nlinarith only [est, Nat.zero_le (p*q*r*s)]
  let E := S-2*N
  have hab : 2*N < S := sig ▸ (Nat.abundant_iff_sum_divisors.mp hw.1)
  have total : (∑ i ∈ N.properDivisors,i) + N = S := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,sig]
  have forbid {t : Finset ℕ} (ht : t ⊆ N.properDivisors) (he : ∑ i ∈ t,i = E) : False := by
    apply hw.2
    refine ⟨pos,N.properDivisors \ t,sdiff_subset,?_⟩
    have h := sum_sdiff ht (f := id)
    change (∑ i ∈ N.properDivisors \ t,i) + (∑ i ∈ t,i) = (∑ i ∈ N.properDivisors,i) at h
    dsimp [E] at he
    omega
  have low : E < 23 := by
    by_contra! h
    obtain ⟨t,ht,he⟩ := g₄ E h (by dsimp [E];omega)
    exact forbid ht he
  let D : Finset ℕ := {1,3,5,9,11,15}
  have small : ∀ x ∈ Icc 0 21, x ≠ 2 → x ≠ 7 → ∃ t ∈ D.powerset, (∑ i ∈ t,i) = x := by decide +kernel
  have hD : ∀ i ∈ D, i ∣ 1824075 ∧ i < 1824075 := by decide
  have bdiv : 1824075 ∣ N := by dsimp [N]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  have e7 : E ≠ 7 := by
    intro eq
    have h : S = 2*N+7 := by dsimp [E] at eq; omega
    dsimp [S] at h
    have : 2 ∣ 3644732*(p+1)*(q+1)*(r+1)*(s+1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
    omega
  have cases : E=2 ∨ E=22 := by
    by_contra! hn
    obtain ⟨t,ht,h⟩ := small E (mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩) hn.1 e7
    apply forbid _ h
    intro i hi
    obtain ⟨hd,hl⟩ := hD i (mem_powerset.mp ht hi)
    exact Nat.mem_properDivisors.mpr ⟨hd.trans bdiv,hl.trans_le (Nat.le_of_dvd pos bdiv)⟩
  have split (c : ℕ) (he : E=2*c) : 1822366*(p+1)*(q+1) ∣ 1824075*p*q*(r*s)+c := by
    refine ⟨(r+1)*(s+1),?_⟩
    dsimp [E] at he
    have eq : S = 2*N+2*c := by omega
    dsimp [S,N] at eq
    nlinarith only [eq]
  exact cases.imp (fun e => split 1 e) (fun e => split 11 e)

/-- Bézout's identity fixes g*x modulo M. Since g divides the small
offset and x is size-bounded, the residue is its actual value. -/
theorem residue_value {p q x c : ℕ} (hp : 1657 ≤ p) (hq : 1657 ≤ q)
    (hc : 0 < c) (hc' : c ≤ 11) (hx : 1824075*p*q*x < 10^21)
    (hd : 1822366*(p+1)*(q+1) ∣ 1824075*p*q*x+c) :
    let A := 1824075*p*q
    let M := 1822366*(p+1)*(q+1)
    let g := A.gcd M
    g ∣ c ∧ (((-(c:ℤ)*A.gcdA M) % (M:ℤ)).toNat = g*x) := by
  intro A M g
  have hg : g ∣ c := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A M) x)).mpr
    ((Nat.gcd_dvd_right A M).trans hd)
  refine ⟨hg,?_⟩
  have hg' : g ≤ 11 := (Nat.le_of_dvd hc hg).trans hc'
  have lowA : 1824075*1657*1657 ≤ A := Nat.mul_le_mul (Nat.mul_le_mul_left 1824075 hp) hq
  have lowM : 1822366*1658*1658 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul_left 1822366 (by omega)) (by omega)
  have hxx : x < 200000000 := by
    by_contra! h
    have := Nat.mul_le_mul lowA h
    change A*x < _ at hx
    omega
  have small : g*x < M := by
    have := Nat.mul_le_mul hg' hxx.le
    omega
  obtain ⟨k,hk⟩ := hd
  change A*x+c=M*k at hk
  have eq : (A:ℤ)*x+c=(M:ℤ)*k := by exact_mod_cast hk
  have bez := Nat.gcd_eq_gcd_ab A M
  change (g:ℤ) = _ at bez
  have hcon : -(c:ℤ)*A.gcdA M ≡ (g:ℤ)*x [ZMOD (M:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨A.gcdB M*x + k*A.gcdA M,?_⟩
    linear_combination (x:ℤ)*bez + A.gcdA M*eq
  have sm : (g:ℤ)*x < M := by exact_mod_cast small
  rw [show (-(c:ℤ)*A.gcdA M) % (M:ℤ) = ((g:ℤ)*x) % (M:ℤ) from hcon,
    Int.emod_eq_of_lt (by positivity) sm]
  rw [← Nat.cast_mul]; rfl


/-- No small product lies in the residue class for excess two. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 1657 ≤ p → p < 5000 → p < q →
  2100 < q → q < 7000 →
  let A := 1824075*p*q
  let M := 1822366*(p+1)*(q+1)
  let g := A.gcd M
  let z := ((-(1:ℤ)*A.gcdA M) % (M:ℤ)).toNat
  A*q*q < 10^21 → g ∣ 1 → z ≤ q*q*g ∨ 10^21*g ≤ A*z

/-- The corresponding finite congruence for excess twenty-two. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 1657 ≤ p → p < 5000 → p < q →
  2100 < q → q < 7000 →
  let A := 1824075*p*q
  let M := 1822366*(p+1)*(q+1)
  let g := A.gcd M
  let z := ((-(11:ℤ)*A.gcdA M) % (M:ℤ)).toNat
  A*q*q < 10^21 → g ∣ 11 → z ≤ q*q*g ∨ 10^21*g ≤ A*z

theorem close_tuple (h1 : H1) (h2 : H2) {p q r s a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h₀ : 1657 ≤ p) (h₁ : p < q) (h₂ : q < r) (h₃ : r < s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (bound : 27225*67^a*p^b*q^c*r^d*s^e < 10^21)
    (hw : (27225*67^a*p^b*q^c*r^d*s^e).Weird)
    (prim : ∀ v ∈ (27225*67^a*p^b*q^c*r^d*s^e).properDivisors, v.Deficient) : False := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,hqmin⟩ := primitive_window hp hq h₀ h₁ h₂.le h₃.le ha hb hc hd he bound prim
  simp only [pow_one] at bound hw
  change 1824075*p*q*r*s < 10^21 at bound
  have hpmax : p < 5000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1824075 h)
      (show 5000 ≤ q by omega)) (show 5000 ≤ r by omega)) (show 5000 ≤ s by omega)
    omega
  have hqmax : q < 7000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1824075 h₀) h)
      (show 7000 ≤ r by omega)) (show 7000 ≤ s by omega)
    omega
  have hx : q*q < r*s := Nat.mul_lt_mul_of_lt_of_le h₂ (by omega) hs.pos
  have hsize : 1824075*p*q*(r*s) < 10^21 := by simpa only [← Nat.mul_assoc] using bound
  let A := 1824075*p*q
  let g := A.gcd (1822366*(p+1)*(q+1))
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by dsimp [A]; have := hp.pos; have := hq.pos; positivity)
  have reject {c z : ℕ} (hg : g ∣ c) (hz : z=g*(r*s))
      (test : A*q*q < 10^21 → g ∣ c → z ≤ q*q*g ∨ 10^21*g ≤ A*z) : False := by
    have minSize := Nat.mul_le_mul_left A hx.le
    rw [←Nat.mul_assoc] at minSize
    rcases test (minSize.trans_lt hsize) hg with h | h
    · have hlt := Nat.mul_lt_mul_of_pos_right hx gpos
      rw [hz,Nat.mul_comm g] at h
      omega
    · have hlt := Nat.mul_lt_mul_of_pos_right hsize gpos
      rw [hz, Nat.mul_comm g, ← Nat.mul_assoc] at h
      exact hlt.not_ge h
  obtain left | right := obstruction hp hq hr hs h₀ h₁ h₂ h₃ bound hw
  · obtain ⟨hg,he⟩ := residue_value h₀ (by omega) (c := 1) (by decide) (by decide) hsize left
    have test := h1 p q hp hq h₀ hpmax h₁ hqmin hqmax
    dsimp only at test he
    exact reject hg he test
  · obtain ⟨hg,he⟩ := residue_value h₀ (by omega) (c := 11) (by decide) (by decide) hsize right
    have test := h2 p q hp hq h₀ hpmax h₁ hqmin hqmax
    dsimp only at test he
    exact reject hg he test

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1.H4 := by
  intro h1 h2
  constructor
  · intro xs ys hh _
    dsimp only
    intro bound hw prim
    obtain ⟨match0,hys,hlen⟩ := hh
    obtain ⟨⟨p0,e0⟩,tail0,f0,match1,rfl⟩ := List.forall₂_cons_left_iff.mp match0
    obtain ⟨⟨p1,e1⟩,tail1,f1,match2,rfl⟩ := List.forall₂_cons_left_iff.mp match1
    obtain ⟨⟨p2,e2⟩,tail2,f2,match3,rfl⟩ := List.forall₂_cons_left_iff.mp match2
    obtain ⟨⟨p3,e3⟩,tail3,f3,match4,rfl⟩ := List.forall₂_cons_left_iff.mp match3
    obtain ⟨⟨p4,e4⟩,tail4,f4,match5,rfl⟩ := List.forall₂_cons_left_iff.mp match4
    obtain rfl := List.forall₂_nil_left_iff.mp match5
    rcases ys with _ | ⟨⟨p5,e5⟩,ys⟩
    · simp at hlen
    rcases ys with _ | ⟨⟨p6,e6⟩,ys⟩
    · simp at hlen
    rcases ys with _ | ⟨⟨p7,e7⟩,ys⟩
    · simp at hlen
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      rcases f0 with ⟨pr0,eq0,lo0,fix0⟩
      change 3 = p0 at eq0
      subst p0
      have eq0 : 2 = e0 := fix0 rfl
      subst e0
      rcases f1 with ⟨pr1,eq1,lo1,fix1⟩
      change 5 = p1 at eq1
      subst p1
      have eq1 : 2 = e1 := fix1 rfl
      subst e1
      rcases f2 with ⟨pr2,eq2,lo2,fix2⟩
      change 11 = p2 at eq2
      subst p2
      have eq2 : 2 = e2 := fix2 rfl
      subst e2
      rcases f3 with ⟨pr3,eq3,lo3,fix3⟩
      change 67 = p3 at eq3
      subst p3
      rcases f4 with ⟨pr4,eq4,lo4,fix4⟩
      change 1657 = p4 at eq4
      subst p4
      simp only [List.foldr_cons,List.foldr_nil,and_true] at hys
      rcases hys with ⟨cut5,_,pr5,_,lo5,cut6,_,pr6,_,lo6,cut7,_,pr7,_,lo7⟩
      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at bound hw prim
      simp only [← Nat.mul_assoc] at bound hw prim
      exact close_tuple h1 h2 pr4 pr5 pr6 pr7 (by omega) (by omega) (by omega) (by omega) lo3 lo4 lo5 lo6 lo7 bound hw prim
  · intro xs ys hh _
    dsimp only
    intro bound hw prim
    obtain ⟨match0,hys,hlen⟩ := hh
    obtain ⟨⟨p0,e0⟩,tail0,f0,match1,rfl⟩ := List.forall₂_cons_left_iff.mp match0
    obtain ⟨⟨p1,e1⟩,tail1,f1,match2,rfl⟩ := List.forall₂_cons_left_iff.mp match1
    obtain ⟨⟨p2,e2⟩,tail2,f2,match3,rfl⟩ := List.forall₂_cons_left_iff.mp match2
    obtain ⟨⟨p3,e3⟩,tail3,f3,match4,rfl⟩ := List.forall₂_cons_left_iff.mp match3
    obtain rfl := List.forall₂_nil_left_iff.mp match4
    rcases ys with _ | ⟨⟨p4,e4⟩,ys⟩
    · simp at hlen
    rcases ys with _ | ⟨⟨p5,e5⟩,ys⟩
    · simp at hlen
    rcases ys with _ | ⟨⟨p6,e6⟩,ys⟩
    · simp at hlen
    rcases ys with _ | ⟨⟨p7,e7⟩,ys⟩
    · simp at hlen
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      rcases f0 with ⟨pr0,eq0,lo0,fix0⟩
      change 3 = p0 at eq0
      subst p0
      have eq0 : 2 = e0 := fix0 rfl
      subst e0
      rcases f1 with ⟨pr1,eq1,lo1,fix1⟩
      change 5 = p1 at eq1
      subst p1
      have eq1 : 2 = e1 := fix1 rfl
      subst e1
      rcases f2 with ⟨pr2,eq2,lo2,fix2⟩
      change 11 = p2 at eq2
      subst p2
      have eq2 : 2 = e2 := fix2 rfl
      subst e2
      rcases f3 with ⟨pr3,eq3,lo3,fix3⟩
      change 67 = p3 at eq3
      subst p3
      simp only [List.foldr_cons,List.foldr_nil,and_true] at hys
      rcases hys with ⟨cut4,_,pr4,_,lo4,cut5,_,pr5,_,lo5,cut6,_,pr6,_,lo6,cut7,_,pr7,_,lo7⟩
      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at bound hw prim
      simp only [← Nat.mul_assoc] at bound hw prim
      exact close_tuple h1 h2 pr4 pr5 pr6 pr7 (by omega) (by omega) (by omega) (by omega) lo3 lo4 lo5 lo6 lo7 bound hw prim

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R2
