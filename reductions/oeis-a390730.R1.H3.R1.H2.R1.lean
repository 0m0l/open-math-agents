import OMAReductions.R_oeis_a390730_R1_H3_R1

/-!
# One practical-number condition for both exceptional lifts of A390730

The two remaining questions use only practical multiples of 20. The same
four roots work for both multipliers after rescaling, by a comparison theorem
for divisor sums. In the second question the prime satisfies p^2 > 32*a,
and no representation with all roots divisible by p can suffice.

The comparison theorem and its proof are independent of the two hypotheses.
-/
-- Credit: @qtyan0721

namespace OMA.R_oeis_a390730_R1_H3_R1_H2_R1
open OMA.S_oeis_a390730
open ArithmeticFunction

/-- A balanced representation of squarefree kernels. -/
def H1 : Prop := ∀ a : ℕ, Squarefree a → a % 4 = 3 →
    ∃ w x y z : ℕ, a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (20*t) ∧ a ≤ 55*t^2)

/-- One isolated prime square, where a fully divisible solution is impossible. -/
def H2 : Prop := ∀ a p : ℕ, Squarefree a → a % 4 = 3 → p.Prime →
    a ≤ 55 * ((p-2)/42)^2 →
    (¬ ∃ w x y z : ℕ, a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ IsPractical (20*(p*t))) →
    ∃ w x y z : ℕ, p^2*a = w^2 + x^2 + y^2 + z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (20*t) ∧ p ≤ 42*t+1)

section Transfer


private lemma term_le {s : Finset ℕ} {i n : ℕ} (hi : i ∈ s)
    (h : ∑ j ∈ s, j = n) : i ≤ n := by
  rw [← h]
  exact Finset.single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi

private lemma cover {M : ℕ} (hM : IsPractical M) {n : ℕ} (hn : n < (∑ i ∈ M.divisors, i) + 1) :
    ∃ s ⊆ M.divisors, ∑ i ∈ s, i = n := by
  have aux (t : Finset ℕ) (ht : t ⊆ M.divisors)
      (init : ∀ a ∈ t, ∀ b ∈ M.divisors, b < a → b ∈ t)
      (m : ℕ) (hm : m ≤ ∑ i ∈ t, i) : ∃ s ⊆ t, ∑ i ∈ s, i = m := by
    induction t using Finset.induction_on_max generalizing m with
    | empty =>
      simp only [Finset.sum_empty] at hm
      exact ⟨∅, (fun _ h => h), by simp [Nat.eq_zero_of_le_zero hm]⟩
    | insert a t ha ih =>
      have ha' : a ∉ t := fun h => (lt_irrefl a) (ha a h)
      have haM := ht (Finset.mem_insert_self a t)
      rw [Finset.sum_insert ha'] at hm
      by_cases hma : m < a
      · obtain ⟨s, hs, e⟩ := hM.2 m
          (hma.le.trans (Nat.le_of_dvd hM.1 (Nat.dvd_of_mem_divisors haM)))
        exact ⟨s, fun b hb => init a (Finset.mem_insert_self a t) b (hs hb)
          (lt_of_le_of_lt (term_le hb e) hma), e⟩
      · have ht' : t ⊆ M.divisors := fun b hb => ht (Finset.mem_insert_of_mem hb)
        have low : ∀ j ∈ t, ∀ b ∈ M.divisors, b < j → b ∈ t := by
          intro j hj b hb hbj
          have hba := hbj.trans (ha j hj)
          exact (Finset.mem_insert.mp
            (init a (Finset.mem_insert_self a t) b hb hba)).resolve_left hba.ne
        obtain ⟨s, hs, e⟩ := ih ht' low (m-a) (by omega)
        refine ⟨insert a s, Finset.insert_subset_insert a hs, ?_⟩
        rw [Finset.sum_insert (show a ∉ s from fun h => ha' (hs h)), e]
        omega
  exact aux M.divisors (fun _ h => h) (fun _ _ _ hb _ => hb) n
    (by omega)

private lemma extend {M k : ℕ} (hM : IsPractical M) (hk : 0 < k)
    (hs : k ≤ (∑ i ∈ M.divisors, i) + 1) : IsPractical (k * M) := by
  have pos := Nat.mul_pos hk hM.1
  refine ⟨pos, ?_⟩
  intro n hn
  obtain ⟨s, h, e⟩ := cover hM (lt_of_lt_of_le (Nat.mod_lt n hk) hs)
  obtain ⟨t, g, f⟩ := hM.2 (n / k) (Nat.div_le_of_le_mul (by
    simpa [Nat.mul_comm] using hn))
  refine ⟨s ∪ t.image (k * ·), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors (h hi))
        (dvd_mul_left M k), pos.ne'⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors (g hb)),
        pos.ne'⟩
  · have hd : Disjoint s (t.image (k * ·)) := by
      rw [Finset.disjoint_left]
      intro i hi hit
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hit
      exact (not_lt_of_ge (Nat.le_mul_of_pos_right k (Nat.pos_of_mem_divisors (g hb))))
        (lt_of_le_of_lt (term_le hi e) (Nat.mod_lt n hk))
    rw [Finset.sum_union hd, Finset.sum_image, ← Finset.mul_sum, e, f, Nat.mod_add_div]
    exact fun _ _ _ _ h' => Nat.eq_of_mul_eq_mul_left hk h'


private lemma geom_shift (p a c : ℕ) :
    ∑ i ∈ Finset.range (a+c+1), p^i =
    (∑ i ∈ Finset.range c, p^i) + p^c * ∑ i ∈ Finset.range (a+1), p^i := by
  rw [show a+c+1 = c+(a+1) by omega, Finset.sum_range_add, Finset.mul_sum]
  simp only [pow_add]

private lemma geom_ratio (p a b c : ℕ) (h : b ≤ a) :
    (∑ i ∈ Finset.range (a+c+1), p^i) * (∑ i ∈ Finset.range (b+1), p^i) ≤
    (∑ i ∈ Finset.range (a+1), p^i) * (∑ i ∈ Finset.range (b+c+1), p^i) := by
  have ht : ∑ i ∈ Finset.range (b+1), p^i ≤ ∑ i ∈ Finset.range (a+1), p^i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [geom_shift p a c, geom_shift p b c, add_mul, mul_add]
  exact Nat.add_le_add (by rw [mul_comm]; exact Nat.mul_le_mul_right _ ht) (le_of_eq (by ring))

private lemma euler {n r : ℕ} (hd : n ∣ r) (hr : r ≠ 0) :
    sigma 1 n = ∏ p ∈ r.primeFactors, ∑ i ∈ Finset.range (n.factorization p+1), p^i := by
  have hn := ne_zero_of_dvd_ne_zero hr hd
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one]
  apply Finset.prod_subset (Nat.primeFactors_mono hd hr)
  intro p _ hp
  rw [← Nat.support_factorization] at hp
  simp [Finsupp.notMem_support_iff.mp hp]

/-- Multiplying the larger of two nested integers gives a smaller relative
increase in the sum of divisors. -/
theorem sigma_ratio {M d x : ℕ} (hM : 0 < M) (hd : d ∣ M) (hx : 0 < x) :
    sigma 1 (M*x) * sigma 1 d ≤ sigma 1 M * sigma 1 (d*x) := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hM.ne' hd
  have hr := (Nat.mul_pos hM hx).ne'
  rw [euler (dvd_refl _) hr, euler (hd.trans (dvd_mul_right M x)) hr,
    euler (dvd_mul_right M x) hr, euler (Nat.mul_dvd_mul_right hd x) hr,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p _
  simp only [Nat.factorization_mul hM.ne' hx.ne', Nat.factorization_mul hd0 hx.ne',
    Finsupp.add_apply]
  exact geom_ratio _ _ _ _ ((Nat.factorization_le_iff_dvd hd0 hM.ne').mpr hd p)

private lemma sigma_grow {x : ℕ} (hx : 0 < x) (d : ℕ) :
    x * sigma 1 d ≤ sigma 1 (x*d) := by
  rw [sigma_one_apply, sigma_one_apply, Finset.mul_sum]
  have hs : d.divisors.image (x * ·) ⊆ (x*d).divisors := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hb
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left x h, mul_ne_zero hx.ne' h0⟩
  have he := Finset.sum_le_sum_of_subset (f:=fun j : ℕ => j) hs
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hx h)] at he
  exact he

private lemma compare {M d b : ℕ} (hM : 0 < M) (hd : d ∣ M) (hb : 0 < b)
    (h : sigma 1 M ≤ b * sigma 1 d) {x : ℕ} (hx : 0 < x) :
    sigma 1 (M*x) ≤ sigma 1 (b*d*x) := by
  apply Nat.le_of_mul_le_mul_right _ (sigma_pos 1 d (ne_zero_of_dvd_ne_zero hM.ne' hd))
  calc
    _ ≤ _ := sigma_ratio hM hd hx
    _ ≤ b * sigma 1 d * sigma 1 (d*x) := Nat.mul_le_mul_right _ h
    _ = b * sigma 1 (d*x) * sigma 1 d := by ring
    _ ≤ _ := by
      rw [Nat.mul_assoc b d x]
      exact Nat.mul_le_mul_right _ (sigma_grow hb _)


/-- A necessary next-prime test directly from the representation of q-1. -/
theorem next_prime {a y : ℕ} (h : IsPractical (a*y)) (hy : y ≠ 1) :
    y.minFac ≤ sigma 1 a + 1 := by
  have ha := Nat.pos_of_mul_pos_right h.1
  have hp := Nat.pos_of_mul_pos_left h.1
  have hi := (Nat.minFac_le hp).trans (Nat.le_mul_of_pos_left y ha)
  obtain ⟨s, hs, he⟩ := h.2 (y.minFac-1) (by omega)
  have sub : s ⊆ a.divisors := by
    intro i hi
    have pos := Nat.pos_of_mem_divisors (hs hi)
    have ht := term_le hi he
    have hq := (Nat.minFac_prime hy).pos
    have co := Nat.coprime_of_lt_minFac (n:=y) pos.ne' (by omega)
    exact Nat.mem_divisors.mpr ⟨co.symm.dvd_of_dvd_mul_right
      (Nat.dvd_of_mem_divisors (hs hi)), ha.ne'⟩
  have := Finset.sum_le_sum_of_subset (f:=fun i : ℕ => i) sub
  rw [sigma_one_apply]
  omega

private lemma pass_factors {M N : ℕ}
    (hdom : ∀ x : ℕ, 0 < x → sigma 1 (M*x) ≤ sigma 1 (N*x))
    (y : ℕ) (x : ℕ) (hx : 0 < x) (h : IsPractical (M*x*y))
    (hst : IsPractical (N*x)) : IsPractical (N*x*y) := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y = 1
    · simpa [hy] using hst
    have hp := Nat.minFac_prime hy
    have hpos := Nat.pos_of_mul_pos_left h.1
    have hq := (next_prime h hy).trans (Nat.add_le_add_right (hdom x hx) 1)
    rw [sigma_one_apply] at hq
    have hw := extend hst hp.pos hq
    have e (m : ℕ) : m*(y.minFac*x)*(y/y.minFac) = m*x*y := by
      rw [show m*(y.minFac*x)*(y/y.minFac) = m*x*(y/y.minFac*y.minFac) by ring,
        Nat.div_mul_cancel (Nat.minFac_dvd y)]
    rw [← e N]
    apply ih _ (Nat.div_lt_self hpos hp.one_lt) _ (Nat.mul_pos hp.pos hx)
    · rwa [e]
    · rwa [Nat.mul_left_comm]

/-- General transfer test. For d dividing M, a practical b*d with
sigma(M) <= b*sigma(d) accepts every cofactor accepted by M.
No coprimality of x with either base is required. -/
theorem transfer {M d b x : ℕ} (hd : d ∣ M) (hn : IsPractical (b*d))
    (hs : sigma 1 M ≤ b * sigma 1 d) (hm : IsPractical (M*x)) :
    IsPractical (b*d*x) := by
  have hb := Nat.pos_of_mul_pos_right hn.1
  have hM := Nat.pos_of_mul_pos_right hm.1
  have hdom (y : ℕ) (hy : 0 < y) := compare hM hd hb hs hy
  simpa only [mul_one] using pass_factors hdom x 1 (by decide)
    (by simpa only [mul_one] using hm) (by simpa only [mul_one] using hn)

private lemma practical4 : IsPractical 4 := by
  refine ⟨by decide, ?_⟩
  have hall : ∀ i : Fin 5, ∃ s ⊆ (4 : ℕ).divisors, ∑ j ∈ s,j = i.val := by decide +kernel
  exact fun i hi => hall ⟨i,by omega⟩

private lemma sigma20 : sigma 1 20 = 42 := by
  rw [sigma_one_apply]
  decide +kernel

/-- In particular 20 can be replaced by any practical multiple of 4
starting at 24. This includes 28, even for x divisible by 5 or 7. -/
theorem lift_twenty {k x : ℕ} (hk : 6 ≤ k) (h : IsPractical (k*4))
    (hx : IsPractical (20*x)) : IsPractical (k*4*x) := by
  apply transfer (M:=20) (by decide) h _ hx
  rw [sigma20, show sigma 1 4 = 7 by rw [sigma_one_apply]; decide +kernel]
  omega

end Transfer


private lemma split_least {n : ℕ} (hn : ¬Squarefree n) :
    ∃ p a : ℕ, p.Prime ∧ n = p^2 * a ∧
      ∀ q : ℕ, q.Prime → q^2 ∣ n → p ≤ q := by
  classical
  have ex : ∃ p : ℕ, p.Prime ∧ p^2 ∣ n := by
    by_contra h
    exact hn (Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd =>
      h ⟨p, hp, by simpa only [sq] using hd⟩)
  obtain ⟨hp, a, ha⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, a, hp, ha, fun q hq hd => Nat.find_min' ex ⟨hq, hd⟩⟩


private lemma lift_root {p t : ℕ} (hp : 0 < p)
    (h : t = 0 ∨ (IsPractical (20*t) ∧ p ≤ 42*t+1)) :
    t = 0 ∨ IsPractical (20*(p*t)) := by
  rcases h with h0 | ⟨ht, hb⟩
  · exact Or.inl h0
  have ht0 := Nat.pos_of_mul_pos_left ht.1
  have hsum := sigma_grow ht0 20
  rw [sigma20, Nat.mul_comm t 20, sigma_one_apply] at hsum
  rw [Nat.mul_left_comm]
  right
  apply extend ht hp
  omega

private lemma rescale {a p k : ℕ} (hk : k ≤ p)
    (h : ∃ w x y z : ℕ, a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ IsPractical (20*(p*t))) :
    ∃ w x y z : ℕ, p^2*a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (20*t) ∧ k ≤ 42*t+1) := by
  obtain ⟨w,x,y,z,he,hr⟩ := h
  refine ⟨p*w,p*x,p*y,p*z,by rw [he];ring,?_⟩
  have aux (t : ℕ) (ht : t ∈ [w,x,y,z]) :
      p*t = 0 ∨ (IsPractical (20*(p*t)) ∧ k ≤ 42*(p*t)+1) := by
    rcases hr t ht with ht | ht
    · exact Or.inl (by rw [ht,mul_zero])
    by_cases h0 : t = 0
    · exact Or.inl (by rw [h0,mul_zero])
    have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero h0)
    exact Or.inr ⟨ht, by omega⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> apply aux <;> simp

private lemma first_lift (h1 : H1) (h2 : H2) {a p k : ℕ} (hs : Squarefree a)
    (ha : a % 4 = 3) (hp : p.Prime) (hk : k ≤ p) :
    ∃ w x y z : ℕ, p^2*a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (20*t) ∧ k ≤ 42*t+1) := by
  by_cases he : ∃ w x y z : ℕ, a = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ IsPractical (20*(p*t))
  · exact rescale hk he
  have cut : a ≤ 55*((p-2)/42)^2 := by
    by_contra! hc
    apply he
    obtain ⟨w,x,y,z,h,hr⟩ := h1 a hs ha
    refine ⟨w,x,y,z,h,?_⟩
    intro t ht
    apply lift_root hp.pos
    rcases hr t ht with ht0 | ⟨ht',hle⟩
    · exact Or.inl ht0
    right
    refine ⟨ht',?_⟩
    by_contra! hu
    have hv : t ≤ (p-2)/42 := by omega
    exact (not_le_of_gt hc) (hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 2)))
  obtain ⟨w,x,y,z,h,hr⟩ := h2 a p hs ha hp cut he
  refine ⟨w,x,y,z,h,?_⟩
  intro t ht
  exact (hr t ht).imp_right (fun q => ⟨q.1,hk.trans q.2⟩)

private lemma descend (h1 : H1) (h2 : H2) (n : ℕ) (hn : ¬Squarefree n)
    (hr : n % 4 = 3) (k : ℕ) (hk : ∀ q : ℕ, q.Prime → q^2 ∣ n → k ≤ q) :
    ∃ w x y z : ℕ, n = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ (IsPractical (20*t) ∧ k ≤ 42*t+1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    obtain ⟨p,a,hp,rfl,hmin⟩ := split_least hn
    have hk' := hk p hp (dvd_mul_right _ _)
    have he : ¬ 2 ∣ p := by
      rintro ⟨d,hd⟩
      have : p^2*a = 4*(d^2*a) := by rw [hd];ring
      omega
    have hmod : p^2 % 4 = 1 := by
      have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rw [sq, Nat.mul_mod]
      rcases h with e | e <;> rw [e]
    rw [Nat.mul_mod, hmod, one_mul, Nat.mod_mod] at hr
    by_cases hs : Squarefree a
    · exact first_lift h1 h2 hs hr hp hk'
    have hlt : a < p^2*a := by
      have ht : 1 < p^2 := lt_of_lt_of_le (show 1 < 2^2 by decide)
        (Nat.pow_le_pow_left hp.two_le 2)
      simpa using Nat.mul_lt_mul_of_pos_right ht (show 0 < a by omega)
    have hm (q : ℕ) (hq : q.Prime) (hd : q^2 ∣ a) :=
      hmin q hq (dvd_mul_of_dvd_right hd (p^2))
    obtain ⟨w,x,y,z,h,ht⟩ := ih a hlt hs hr p hm
    exact rescale hk' ⟨w,x,y,z,h,fun t ht' => lift_root hp.pos (ht t ht')⟩


private lemma normalized (h1 : H1) (h2 : H2) {n : ℕ} (hr : n % 4 = 3) :
    ∃ w x y z : ℕ, n = w^2+x^2+y^2+z^2 ∧
      ∀ t ∈ [w,x,y,z], t = 0 ∨ IsPractical (20*t) := by
  by_cases hs : Squarefree n
  · obtain ⟨w,x,y,z,e,h⟩ := h1 n hs hr
    exact ⟨w,x,y,z,e,fun t ht => (h t ht).imp_right And.left⟩
  obtain ⟨w,x,y,z,e,h⟩ := descend h1 h2 n hs hr 0 (fun _ _ _ => Nat.zero_le _)
  exact ⟨w,x,y,z,e,fun t ht => (h t ht).imp_right And.left⟩

/-- A single tuple for all the indicated multipliers, without the parent's other filters. -/
theorem simultaneous (h1 : H1) (h2 : H2) {n : ℕ} (hr : n % 4 = 3) :
    ∃ w x y z : ℕ, n = w^2+x^2+y^2+z^2 ∧
      ∀ k : ℕ, k = 5 ∨ (6 ≤ k ∧ IsPractical (k*4)) →
      ∀ t ∈ [w,x,y,z], 2*k*t ∈ S := by
  obtain ⟨w,x,y,z,e,hh⟩ := normalized h1 h2 hr
  refine ⟨w,x,y,z,e,?_⟩
  intro k hk t ht
  rcases hh t ht with rfl | hx
  · left
    simp
  right
  rw [show 2*(2*k*t) = k*4*t by ring]
  rcases hk with rfl | ⟨h,h'⟩
  · exact hx
  · exact lift_twenty h h' hx

theorem main : H1 → H2 → OMA.R_oeis_a390730_R1_H3_R1.H2 := by
  intro h1 h2 t k _ _ hc _ _ hk h8 _
  have ht : t = 4*(t/4) := by omega
  have hr : (t/4)%4 = 3 := by omega
  have hw : k = 5 ∨ (6 ≤ k ∧ IsPractical (k*4)) := by
    rcases hk with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨by decide, extend practical4 (by decide) (by decide +kernel)⟩
  obtain ⟨w,x,y,z,he,h⟩ := simultaneous h1 h2 hr
  have hm := h k hw
  refine ⟨2*k*w,hm w (by simp),2*k*x,hm x (by simp),
    2*k*y,hm y (by simp),2*k*z,hm z (by simp),?_⟩
  calc
    k^2*t = k^2*(4*(t/4)) := congrArg (k^2 * ·) ht
    _ = _ := by rw [he]; ring

end OMA.R_oeis_a390730_R1_H3_R1_H2_R1
