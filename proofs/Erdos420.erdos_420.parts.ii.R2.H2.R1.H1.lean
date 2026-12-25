import OMAReductions.R_Erdos420_erdos_420_parts_ii_R2_H2_R1

/-! Uniform divisor estimates for factorials under the short interval prime pattern. -/
open Finset Filter
open scoped ArithmeticFunction.sigma

namespace IntervalEstimate

lemma growth (c : ℕ) : ∃ N : ℕ, ∀ n ≥ N, let l := ⌊Real.log (n : ℝ)⌋₊
    c ≤ l ∧ l ^ 3 * l ^ 3 ≤ n ∧ n + l ≤ 2 ^ (5 * l) := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((c + 5040 : ℕ) : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : ((c + 5040 : ℕ) : ℝ) ≤ Real.log n := hN n (by omega)
  let l := ⌊Real.log (n : ℝ)⌋₊
  have hl : c + 5040 ≤ l := Nat.le_floor hh
  have hlog : 0 ≤ Real.log n := le_trans (by positivity) hh
  have hpow : l ^ 3 * l ^ 3 ≤ n := by
    have t := Real.pow_div_factorial_le_exp l (Nat.cast_nonneg (α := ℝ) l) 7
    have u := t.trans (Real.exp_le_exp.mpr (Nat.floor_le hlog))
    rw [Real.exp_log hn'] at u
    norm_num [Nat.factorial] at u
    have hl' : (5040 : ℝ) ≤ l := by exact_mod_cast (show 5040 ≤ l by omega)
    have w := mul_le_mul_of_nonneg_right hl' (show 0 ≤ (l : ℝ)^6 by positivity)
    exact_mod_cast (show (l : ℝ)^3 * (l : ℝ)^3 ≤ n by linarith)
  refine ⟨by omega, hpow, ?_⟩
  have hln : l ≤ n := le_trans (by
    calc
      l ≤ l ^ 6 := Nat.le_self_pow (by decide) _
      _ = l ^ 3 * l ^ 3 := by ring) hpow
  have hu : n ≤ 4 ^ (l + 1) := by
    have a : Real.log n ≤ (l : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have e := Real.exp_le_exp.mpr a
    rw [Real.exp_log hn', ← Nat.cast_succ, ← mul_one ((↑(l+1 : ℕ)) : ℝ), Real.exp_nat_mul] at e
    exact_mod_cast e.trans (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_three]) (l+1))
  calc
    n + l ≤ 2 * 4 ^ (l + 1) := by omega
    _ = 2 ^ (1 + 2 * (l + 1)) := by rw [pow_add 2, pow_mul]; norm_num
    _ ≤ 2 ^ (5 * l) := Nat.pow_le_pow_right (by decide) (by omega)

abbrev v (n p : ℕ) := n.factorial.factorization p

lemma large (n l k p : ℕ) (hp : p.Prime) (hn : k*k ≤ n) (hl : l ≤ k)
    (h : n < k*p) : v n p = n/p ∧ v (n+l) p = (n+l)/p ∧ (n+l)/p ≤ k := by
  have hkp : k < p := by
    by_contra! he
    exact h.not_ge ((Nat.mul_le_mul_left k he).trans hn)
  have ha : n+l < (k+1)*p := by rw [add_mul, one_mul]; omega
  have hs : n+l < p^2 := ha.trans_le (by rw [sq]; exact Nat.mul_le_mul_right p hkp)
  have aux (a : ℕ) (ha' : a < p^2) : v a p = a/p := by
    unfold v
    rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) ha')]
    simp [show Ico 1 2 = ({1} : Finset ℕ) by decide]
  exact ⟨aux n (by omega), aux _ hs, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).2 ha)⟩

lemma budget (s : Finset ℕ) (x : ℕ) (hx : x ≠ 0) :
    2 ^ (∑ p ∈ s, x.factorization p) ≤ x := by
  have h : ∑ p ∈ s, x.factorization p ≤ ∑ p ∈ x.primeFactors, x.factorization p := by
    calc
      _ = ∑ p ∈ s ∩ x.primeFactors, x.factorization p := by
        symm
        apply sum_subset (inter_subset_left)
        intro p hp hn
        exact Finsupp.notMem_support_iff.mp (show p ∉ x.factorization.support from
          fun h => hn (mem_inter.mpr ⟨hp,h⟩))
      _ ≤ _ := sum_le_sum_of_subset (inter_subset_right)
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
  rw [← prod_pow_eq_pow_sum]
  exact le_trans (prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _) (Nat.prod_primeFactors_pow_factorization hx).symm.le

/-- Bound the product change by charging each added exponent against the final product. -/
lemma loss (s : Finset ℕ) (a e : ℕ → ℕ) (k : ℕ)
    (h : ∀ p ∈ s, e p ≠ 0 → k ≤ a p) :
    k * (∏ p ∈ s, (a p + e p)) ≤ k * (∏ p ∈ s, a p) +
      (∑ p ∈ s, e p) * (∏ p ∈ s, (a p + e p)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    simp only [prod_insert hp, sum_insert hp]
    have hi := ih fun q hq => h q (mem_insert_of_mem hq)
    have he : k * e p ≤ e p * (a p + e p) := by
      by_cases hz : e p = 0
      · simp [hz]
      rw [mul_comm k]
      exact Nat.mul_le_mul_left _ ((h p (mem_insert_self ..) hz).trans (Nat.le_add_right ..))
    have ht := Nat.mul_le_mul_right (∏ q ∈ s, (a q + e q)) he
    have hu := Nat.mul_le_mul_left (a p) hi
    have hw := Nat.zero_le (e p * (∑ q ∈ s, e q) * (∏ q ∈ s, (a q + e q)))
    linarith only [ht, hu, hw]

lemma split (n b d : ℕ) (t : Finset ℕ) (p : ℕ → ℕ)
    (hsub : n.factorial.primeFactors ⊆ t)
    (hi : Set.InjOn p (↑(range d)))
    (ht : (range d).image p ⊆ t)
    (hv : ∀ i ∈ range d, v n (p i) + 1 = b + i) :
    σ 0 n.factorial = (∏ i ∈ range d, (b+i)) *
      ∏ q ∈ t \ (range d).image p, (v n q + 1) := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors (Nat.factorial_ne_zero _)]
  have he : (∏ i ∈ range d, (b+i)) = ∏ q ∈ (range d).image p, (v n q + 1) := by
    rw [prod_image hi]
    exact prod_congr rfl fun i h => (hv i h).symm
  rw [he, mul_comm, prod_sdiff ht]
  apply prod_subset hsub
  intro q _ hq
  simp [Finsupp.notMem_support_iff.mp (show q ∉ n.factorial.factorization.support from hq)]

lemma compare (a z k s m : ℕ) (hz : 0 < z) (ha : a ≤ z)
    (hl : k*z ≤ k*a + s*z) (hs : (m+2)*s < k) :
    ((m : ℤ)+1) * |(z : ℤ) - a| < a := by
  have h : (m+2)*s*z < k*z := Nat.mul_lt_mul_of_pos_right hs hz
  have w : (m+1)*z < (m+2)*a := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    linarith only [h, Nat.mul_le_mul_left (m+2) hl]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ha))]
  have w' : ((m : ℤ)+1)*z < (m+2)*a := by exact_mod_cast w
  linarith

lemma residual (n l m : ℕ) (s : Finset ℕ)
    (hc : 5*(m+2) < l) (hu : n+l ≤ 2^(5*l))
    (h : ∀ p ∈ s, v n p ≠ v (n+l) p → l^3 ≤ v n p + 1) :
    ((m : ℤ)+1) * |((∏ p ∈ s, (v (n+l) p + 1) : ℕ) : ℤ) -
      ((∏ p ∈ s, (v n p + 1) : ℕ) : ℤ)| < ((∏ p ∈ s, (v n p + 1) : ℕ) : ℤ) := by
  let x := (n+1).ascFactorial l
  have hx : x ≠ 0 := by
    intro he
    have hh : n.factorial*x = (n+l).factorial := Nat.factorial_mul_ascFactorial n l
    rw [he, mul_zero] at hh
    exact Nat.factorial_ne_zero _ hh.symm
  have he (p : ℕ) : v (n+l) p = v n p + x.factorization p := by
    unfold v
    rw [← Nat.factorial_mul_ascFactorial, Nat.factorization_mul (Nat.factorial_ne_zero _) hx]
    rfl
  apply compare _ _ (l^3) (∑ p ∈ s, x.factorization p)
  · exact prod_pos fun _ _ => by omega
  · exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => by rw [he]; omega
  · have h' := loss s (fun p => v n p + 1) x.factorization (l^3)
      (fun p hp e => h p hp (by rw [he]; omega))
    simp only [he, add_right_comm (v n _) _ 1]
    exact h'
  · have hb := (budget s x hx).trans ((Nat.ascFactorial_le_pow_add n l).trans
      (Nat.pow_le_pow_left hu l))
    rw [← pow_mul] at hb
    have ht := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hb
    calc
      _ ≤ (m+2)*(5*l*l) := Nat.mul_le_mul_left _ ht
      _ = 5*(m+2)*l^2 := by ring
      _ < l*l^2 := Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega : 0 < l) 2)
      _ = _ := by ring

end IntervalEstimate

open IntervalEstimate

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R1.H1 := by
  intro b d m hb _
  -- Absorb the shifted block into the requested precision.
  let M := (m+1) * (∏ i ∈ range d, (b+1+i))
  obtain ⟨N,hN⟩ := growth (b+d+5*(M+2)+1)
  refine ⟨N, fun n hn pat => ?_⟩
  let l := ⌊Real.log (n : ℝ)⌋₊
  let k := l^3
  obtain ⟨hc,hs,hu⟩ := hN n hn
  change b+d+5*(M+2)+1 ≤ l at hc
  have hl : l ≤ k := Nat.le_self_pow (by decide) _
  let P := fun j p : ℕ => p.Prime ∧ n < j*p ∧ j*p ≤ n+l
  have listed (i : ℕ) (hi : i ∈ range d) : ∃! p, P (b+i) p := by
    rw [mem_range] at hi
    rcases pat (b+i) (by omega) (show b+i ≤ k by omega) with h|h
    · exact h.1
    · exact (h.1 (by omega)).elim
  classical
  let p := fun i => if hi : i ∈ range d then (listed i hi).choose else 0
  have spec (i : ℕ) (hi : i ∈ range d) : P (b+i) (p i) := by
    simp only [p, dif_pos hi]
    exact (listed i hi).choose_spec.1
  have vals (i : ℕ) (hi : i ∈ range d) :
      v n (p i) + 1 = b+i ∧ v (n+l) (p i) = b+i := by
    obtain ⟨hp,h1,h2⟩ := spec i hi
    have hj : b+i ≤ k := by rw [mem_range] at hi; omega
    have hk := h1.trans_le (Nat.mul_le_mul_right _ hj)
    have ht : k < p i := by
      by_contra! he
      exact hk.not_ge ((Nat.mul_le_mul_left _ he).trans hs)
    obtain ⟨u,w,_⟩ := large n l k _ hp hs hl hk
    rw [u,w]
    have a := (Nat.div_lt_iff_lt_mul hp.pos).2 h1
    have z := (Nat.le_div_iff_mul_le hp.pos).2 h2
    have f : (n+l)/p i < n/p i + 2 := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, show n/p i + 2 = n/p i + 1 + 1 by omega,
        Nat.add_mul _ 1, one_mul]
      have g := (Nat.div_lt_iff_lt_mul hp.pos).1 (Nat.lt_succ_self (n/p i))
      exact Nat.add_lt_add g (hl.trans_lt ht)
    omega
  have inj : Set.InjOn p (↑(range d)) := by
    intro i hi j hj hij
    have a := (vals i hi).1
    rw [hij, (vals j hj).1] at a
    omega
  let t := (n+l).factorial.primeFactors
  let s := t \ (range d).image p
  have ht : (range d).image p ⊆ t := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    change p i ∈ (n+l).factorial.factorization.support
    apply Finsupp.mem_support_iff.mpr
    change v (n+l) (p i) ≠ 0
    rw [(vals i hi).2]
    omega
  have hrest (q : ℕ) (hq : q ∈ s) (hne : v n q ≠ v (n+l) q) : k ≤ v n q + 1 := by
    obtain ⟨hqt,hout⟩ := mem_sdiff.mp hq
    have hp := Nat.prime_of_mem_primeFactors hqt
    by_cases h : n < k*q
    · obtain ⟨u,w,hk⟩ := large n l k q hp hs hl h
      have hlt : n/q < (n+l)/q := by
        have := Nat.div_le_div_right (Nat.le_add_right n l) (c := q)
        omega
      let j := (n+l)/q
      have hj : P j q := ⟨hp, (Nat.div_lt_iff_lt_mul hp.pos).1 hlt, Nat.div_mul_le_self _ _⟩
      rcases pat j (by unfold j; omega) hk with h'|h'
      · obtain ⟨_,hj1,hj2⟩ := h'
        have hi : j-b ∈ range d := mem_range.mpr (by omega)
        exact (hout (mem_image.mpr ⟨_,hi,(listed _ hi).unique (spec _ hi)
          (by rw [show b+(j-b) = j by omega]; exact hj)⟩)).elim
      · exact (h'.2 ⟨q,hj⟩).elim
    · have hdiv := Nat.factorial_dvd_factorial (show q*k ≤ n by rw [mul_comm]; omega)
      have ha := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).2 hdiv q
      rw [Nat.factorization_factorial_mul hp] at ha
      unfold v
      omega
  have old := IntervalEstimate.split n b d t p
    (Nat.primeFactors_mono (Nat.factorial_dvd_factorial (Nat.le_add_right n l))
      (Nat.factorial_ne_zero _)) inj ht (fun i hi => (vals i hi).1)
  have new := IntervalEstimate.split (n+l) (b+1) d t p (by exact Subset.rfl) inj ht
    (fun i hi => by rw [(vals i hi).2]; omega)
  have hr := residual n l M s (by omega) hu hrest
  let A : ℤ := ∏ i ∈ range d, ((b : ℤ) + i)
  let B : ℤ := ∏ i ∈ range d, (((b+1 : ℕ) : ℤ) + i)
  have ha : 0 < A := OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R1.block_pos b d hb
  have hb' : 0 < B := OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R1.block_pos (b+1) d (by omega)
  have hM : (M : ℤ) = (m+1 : ℤ)*B := by
    unfold M B
    push_cast
    rfl
  rw [hM] at hr
  have aux (x y : ℤ) (hy : 0 ≤ y) (h : ((m+1 : ℤ)*B + 1)*|x| < y) :
      (m+1 : ℤ) * |A * B * x| < A * (A * y) := by
    rw [abs_mul, abs_of_pos (mul_pos ha hb')]
    have ht : (m+1 : ℤ)*B*|x| < A*y := by
      apply lt_of_lt_of_le _ (le_mul_of_one_le_left hy (by omega : 1 ≤ A))
      linarith [abs_nonneg x]
    exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left ht ha)
  have hh := aux _ _ (by positivity) hr
  rw [mul_sub] at hh
  rw [old,new]
  unfold A B s at hh
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] at hh ⊢
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hh ?_)
  · congr 2; ring
  · ring
