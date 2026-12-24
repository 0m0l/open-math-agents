import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1

-- Reduction OeisA63880.unique_primitive_108.R1.H2.R1.H3.R2 of step OeisA63880.unique_primitive_108.R1.H2.R1.H3
-- Credit: @bravehon8690

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R2


open OeisA63880 Finset
open scoped ArithmeticFunction.sigma

/-- A three-base problem with no primality requirement. -/
def H1 : Prop := ∀ p q r i j k : ℕ, 5 ≤ p → p < q → q < r →
    Odd p → Odd q → Odd r → 2 ≤ i → 2 ≤ j → 2 ≤ k →
    7 * (p^(i+1)-1) * (q^(j+1)-1) * (r^(k+1)-1) ≠
    10 * ((p-1)*(p^i+1)) * ((q-1)*(q^j+1)) * ((r-1)*(r^k+1))

/-- With four or more bases, each local denominator must be supplied
by the other numerator factors, up to the explicit multiplier 7(p+1). -/
def H2 : Prop := ∀ d : ℕ, Odd d → ¬ 3 ∣ d → d.Powerful → 4 ≤ d.primeFactors.card →
    (∃ q ∈ d.primeFactors, d.factorization q % 4 = 3) →
    (∀ p ∈ d.primeFactors, p^d.factorization p + 1 ∣
      7 * (p+1) * ∏ q ∈ d.primeFactors.erase p, (σ 1 (q ^ d.factorization q) : ℕ)) →
    7 * (∏ p ∈ d.primeFactors, (σ 1 (p ^ d.factorization p) : ℕ)) ≠
      10 * ∏ p ∈ d.primeFactors, (p ^ d.factorization p + 1)

-- The parent's product lemmas are private. Reused from @galkatz373,
-- crediting desenyon and PanPapag as in OeisA63880.unique_primitive_108.R1.H2.R1.
lemma splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

lemma unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

lemma sigma_usigma_prod (m : ℕ) (hm : 0 < m) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) ∧
    usigma m = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) := by
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨by simp, by simp [usigma, unitaryDivisors]; decide⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha0 : 0 < a := Nat.pos_of_mul_pos_left hm
    have hcop : (p ^ n).Coprime a := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hp_not_mem : p ∉ a.primeFactors := fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    have hpf : (p ^ n * a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero n hp.ne_zero) ha0.ne',
        Nat.primeFactors_pow p hn.ne', hp.primeFactors]
      simp
    have hfac_p : (p ^ n * a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
    have hfac_ne : ∀ r ∈ a.primeFactors, (p ^ n * a).factorization r = a.factorization r := by
      intro r hr
      have hrp : r ≠ p := fun h => hp_not_mem (h ▸ hr)
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
    obtain ⟨ihσ, ihu⟩ := ih ha0
    constructor
    · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ihσ,
        hpf, Finset.prod_insert hp_not_mem, hfac_p]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]
    · rw [mul_comm (p ^ n) a,
        unitarySum ha0 ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) hcop, ihu,
        mul_comm (p ^ n) a |>.symm, hpf, Finset.prod_insert hp_not_mem, hfac_p, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]

lemma geom {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (p-1) * (σ 1 (p^i) : ℕ) = p^(i+1)-1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have w := hp.one_le
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, mul_add, ih, Nat.sub_mul, one_mul, pow_succ p (i+1)]
    have := Nat.one_le_pow (i+1) p w
    have := Nat.mul_le_mul_right (p^(i+1)) w
    rw [mul_comm (p^(i+1)) p]
    omega

lemma localDvd {p : ℕ} (hp : p.Prime) (i a b : ℕ)
    (he : 7 * ((σ 1 (p^i) : ℕ) * a) = 10 * ((p^i+1)*b)) :
    p^i+1 ∣ 7*(p+1)*a := by
  have g : (p-1)*(σ 1 (p^i) : ℕ) + (p+1) = p*(p^i+1) := by
    rw [geom hp, pow_succ', mul_add, mul_one]
    have := pow_pos hp.pos (i+1)
    rw [pow_succ'] at this
    omega
  have h : p^i+1 ∣ 7 * ((σ 1 (p^i) : ℕ) * a) := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hh : p^i+1 ∣ (p-1)*(7 * ((σ 1 (p^i) : ℕ) * a)) + 7*(p+1)*a := by
    rw [show (p-1)*(7 * ((σ 1 (p^i) : ℕ) * a)) + 7*(p+1)*a =
      7*((p-1)*(σ 1 (p^i) : ℕ)+(p+1))*a by ring, g]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h (p-1))).mp hh

lemma triple {s : Finset ℕ} (hs : s.card = 3) :
    ∃ p q r, p < q ∧ q < r ∧ s = {p,q,r} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp hs
  subst s
  rcases lt_or_gt_of_ne hxy with h|h <;>
    rcases lt_or_gt_of_ne hxz with i|i <;>
    rcases lt_or_gt_of_ne hyz with j|j
  all_goals first
    | omega
    | exact ⟨x,y,z,by omega,by omega,rfl⟩
    | exact ⟨x,z,y,by omega,by omega,by ext; simp; tauto⟩
    | exact ⟨y,x,z,by omega,by omega,by ext; simp; tauto⟩
    | exact ⟨y,z,x,by omega,by omega,by ext; simp; tauto⟩
    | exact ⟨z,x,y,by omega,by omega,by ext; simp; tauto⟩
    | exact ⟨z,y,x,by omega,by omega,by ext; simp; tauto⟩

theorem main : H1 → H2 → OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1.H3 := by
  intro h1 h2 d z ho h3 hpw hc he _ _ hz hzd hz3
  have hd : d ≠ 0 := by rintro rfl; simp at ho
  obtain ⟨sf,uf⟩ := sigma_usigma_prod d (Nat.pos_of_ne_zero hd)
  rw [sf,uf] at he
  rcases hc.eq_or_lt with h|h
  · obtain ⟨p,q,r,pq,qr,e⟩ := triple h.symm
    have info (x) (hx : x ∈ d.primeFactors) :
        x.Prime ∧ Odd x ∧ 2 ≤ d.factorization x ∧ 5 ≤ x := by
      have ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hx
      have odd := ho.of_dvd_nat dvd
      refine ⟨prime,odd,(prime.pow_dvd_iff_le_factorization hd).mp (hpw x hx),?_⟩
      have := prime.two_le
      have : x ≠ 3 := by rintro rfl; contradiction
      obtain ⟨k,hk⟩ := odd
      omega
    obtain ⟨pp,po,pi,p5⟩ := info p (by simp [e])
    obtain ⟨qp,qo,qj,_⟩ := info q (by simp [e])
    obtain ⟨rp,ro,rk,_⟩ := info r (by simp [e])
    rw [e] at he
    simp only [prod_insert (show p ∉ ({q,r} : Finset ℕ) by simp; omega),
      prod_insert (show q ∉ ({r} : Finset ℕ) by simp; omega),prod_singleton] at he
    apply h1 p q r _ _ _ p5 pq qr po qo ro pi qj rk
    rw [← geom pp, ← geom qp, ← geom rp]
    convert congrArg (fun n : ℕ => n * ((p-1)*(q-1)*(r-1))) he using 1 <;> ring
  · apply h2 d ho h3 hpw h ⟨z,Nat.mem_primeFactors.mpr ⟨hz,hzd,hd⟩,hz3⟩ _ he
    intro p hpd
    rw [← mul_prod_erase _ _ hpd, ← mul_prod_erase _ (fun x => x ^ d.factorization x + 1) hpd] at he
    exact localDvd (Nat.mem_primeFactors.mp hpd).1 _ _ _ he

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R2
