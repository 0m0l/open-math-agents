import OMAReductions.R_mo_515444_R1

-- Reduction mo-515444.R1.H2.R2 of step mo-515444.R1.H2
-- Credit: @kumagi

/-!
# A trace and value sieve for normalized Touchard polynomials

H1 is proved here. The logarithmic derivative of the previous polynomial
rules out a nonreal root in the Touchard recurrence. A monic factor g
with g(0) = 1 and degree d ≥ 2 satisfies both nextCoeff(g) ≥ d and
g(1) ≥ 2^d + |g(-1)|. Apply these inequalities to its complement as well.
The trace parameter t is the sum of the negatives of the selected roots.

H2 is the open arithmetic input. For each surviving choice of degree, trace
and values at ±1, it asks for one characteristic in which no Frobenius-stable
submultiset realizes all the data. Different choices may use different
primes. Roots in positive characteristic retain multiplicities.
-/

namespace OMA.R_mo_515444_R1_H2_R2

open Polynomial Finset

def H1 : Prop :=
  ∀ n : ℕ, ∀ z ∈ ((∑ j ∈ range (n+1), C (Nat.stirlingSecond (n+1) (j+1) : ℤ) * X^j).map
    (Int.castRingHom ℂ)).roots, z.im = 0 ∧ z.re < 0

def H2 : Prop :=
  ∀ n d : ℕ, 4 ≤ n → 2 ≤ d → 2*d ≤ n → ((n+1).Prime → Even d) →
    let P := (∑ j ∈ range (n+1), C (Nat.stirlingSecond (n+1) (j+1) : ℤ) * X^j)
    ∀ t b c : ℤ, (d : ℤ) ≤ t → t + ((n-d : ℕ) : ℤ) ≤ P.nextCoeff →
      2^d + |c| ≤ b → (∃ u v : ℤ, 2^(n-d) + |v| ≤ u ∧ b*u = P.eval 1 ∧ c*v = P.eval (-1)) →
      ∃ (p : ℕ) (_ : p.Prime) (K : Type) (_ : Field K) (_ : CharP K p) (_ : IsAlgClosed K),
        ∀ s : Multiset K, s ≤ (P.map (Int.castRingHom K)).roots →
          s.card = d → s.map (fun z => z^p) = s → s.sum = -(t : K) →
          (s.map (fun z => -z)).prod = 1 → (s.map (fun z => 1-z)).prod = (b : K) →
          (s.map (fun z => -1-z)).prod ≠ (c : K)

lemma coeff_formula (n k : ℕ) :
    (∑ j ∈ range (n+1), C (Nat.stirlingSecond (n+1) (j+1) : ℤ) * X^j).coeff k = (Nat.stirlingSecond (n+1) (k+1) : ℤ) := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n+1 < k+1), Nat.cast_zero]

lemma data (n : ℕ) :
    let P := (∑ j ∈ range (n+1), C (Nat.stirlingSecond (n+1) (j+1) : ℤ) * X^j)
    P.Monic ∧ P.natDegree = n ∧ P.coeff 0 = 1 := by
  intro P
  have h : P.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [show P.coeff k = _ from coeff_formula n k,
      Nat.stirlingSecond_eq_zero_of_lt (by omega : n+1 < k+1), Nat.cast_zero]
  have hc : P.coeff n = 1 := by simp [P, Nat.stirlingSecond_self]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n h hc,
    natDegree_eq_of_le_of_coeff_ne_zero h (by simp [hc]),
    (coeff_formula n 0).trans (by simp [Nat.stirlingSecond_one_right])⟩

lemma recurrence (n : ℕ) :
    (∑ j ∈ range (n+1+1), C (Nat.stirlingSecond (n+1+1) (j+1) : ℤ) * X^j) =
    (1+X)*(∑ j ∈ range (n+1), C (Nat.stirlingSecond (n+1) (j+1) : ℤ) * X^j) + X*derivative (∑ j ∈ range (n+1), C (Nat.stirlingSecond (n+1) (j+1) : ℤ) * X^j) := by
  rw [add_mul, one_mul]
  ext k
  cases k with
  | zero => simp only [coeff_add, coeff_X_mul_zero, coeff_formula,
      zero_add, Nat.stirlingSecond_one_right, add_zero]
  | succ k =>
    rw [coeff_add, coeff_add, coeff_X_mul, coeff_X_mul, coeff_derivative,
      coeff_formula, coeff_formula, coeff_formula, Nat.stirlingSecond_succ_succ (n+1) (k+1)]
    push_cast
    ring

lemma sum_sign (s : Multiset ℂ) (h : ∀ r ∈ s, r.im = 0 ∧ r.re < 0) (z : ℂ) :
    let w := (s.map (fun r => z/(z-r))).sum
    0 ≤ z.im * w.im ∧ (0 ≤ z.re → 0 ≤ w.re) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    obtain ⟨hi,hr⟩ := h r (Multiset.mem_cons_self _ _)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have hn := Complex.normSq_nonneg (z-r)
    have ha : 0 ≤ z.im * (z/(z-r)).im := by
      rw [Complex.div_im, Complex.sub_re, Complex.sub_im, hi, sub_zero, ← sub_div, ← mul_div_assoc]
      apply div_nonneg _ hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z.im) hr.le]
    have hb (hz : 0 ≤ z.re) : 0 ≤ (z/(z-r)).re := by
      rw [Complex.div_re, Complex.sub_re, Complex.sub_im, hi, sub_zero]
      exact add_nonneg (div_nonneg (mul_nonneg hz (by linarith)) hn)
        (div_nonneg (mul_self_nonneg _) hn)
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, Complex.add_im, mul_add]
    exact ⟨add_nonneg ha hs.1, fun hz => add_nonneg (hb hz) (hs.2 hz)⟩

lemma step {P : ℂ[X]} (hp : P ≠ 0)
    (h : ∀ r ∈ P.roots, r.im = 0 ∧ r.re < 0)
    (z : ℂ) (hz : ((1+X)*P + X*derivative P).eval z = 0) :
    z.im = 0 ∧ z.re < 0 := by
  by_cases he : P.eval z = 0
  · exact h z ((mem_roots hp).mpr he)
  let w := (P.roots.map (fun r => z/(z-r))).sum
  have hw : 1 + z + w = 0 := by
    unfold w
    simp_rw [show ∀ r : ℂ, z/(z-r) = z*(1/(z-r)) from fun r => by rw [← mul_div_assoc, mul_one]]
    rw [Multiset.sum_map_mul_left, ← (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero he]
    rw [eval_add, eval_mul, eval_mul, eval_add, eval_one, eval_X] at hz
    field_simp
    rwa [mul_zero]
  have hsign : 0 ≤ z.im * w.im ∧ (0 ≤ z.re → 0 ≤ w.re) := sum_sign _ h z
  have him := congrArg Complex.im hw
  have hre := congrArg Complex.re hw
  simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add] at him
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  constructor
  · nlinarith [hsign.1]
  · by_contra! hx
    linarith [hsign.2 hx]

theorem negative_roots : H1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [recurrence, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
      map_X, Polynomial.map_mul, map_X, ← derivative_map]
    intro z hz
    apply step ((data n).1.map (Int.castRingHom ℂ)).ne_zero ih
    exact (isRoot_of_mem_roots hz)

lemma positive_list (s : Multiset ℂ) (h : ∀ z ∈ s, z.im = 0 ∧ z.re < 0) :
    ∃ t : Multiset ℝ, (∀ x ∈ t, 0 < x) ∧ s = t.map (fun x : ℝ => -(x : ℂ)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @cons z s ih =>
    obtain ⟨hi,hr⟩ := h z (Multiset.mem_cons_self _ _)
    obtain ⟨t,ht,rfl⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    refine ⟨-z.re ::ₘ t, ?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | h'
      · exact neg_pos.mpr hr
      · exact ht a h'
    · rw [Multiset.map_cons]
      congr 1
      apply Complex.ext <;> simp [hi]

lemma estimates (s : Multiset ℝ) (h : ∀ x ∈ s, 0 < x) :
    0 < s.prod ∧ Real.log s.prod ≤ s.sum - s.card ∧
      0 < (s.map (fun x => 1+x)).prod ∧
      (2^(s.card) : ℝ)^2 * s.prod ≤ (s.map (fun x => 1+x)).prod^2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    obtain ⟨hp,hl,hq,he⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.prod_cons, Multiset.sum_cons, Multiset.map_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, pow_succ _ s.card, Real.log_mul ha.ne' hp.ne']
    refine ⟨mul_pos ha hp, by linarith [Real.log_le_sub_one_of_pos ha],
      mul_pos (by linarith) hq, ?_⟩
    calc
      _ = (4*a) * ((2^s.card : ℝ)^2 * s.prod) := by ring
      _ ≤ (1+a)^2 * (s.map (fun x => 1+x)).prod^2 := by
        exact mul_le_mul (by nlinarith [sq_nonneg (a-1)]) he (by positivity) (sq_nonneg _)
      _ = _ := by rw [mul_pow]

lemma difference (s : Multiset ℝ) (h : ∀ x ∈ s, 0 < x) :
    (s.map (fun x => -1+x)).prod^2 ≤ (s.map (fun x => 1+x)).prod^2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_pow]
    exact mul_le_mul (by nlinarith) (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
      (sq_nonneg _) (sq_nonneg _)

lemma square_gap (s : Multiset ℝ) (h : ∀ x ∈ s, 0 < x) (hs : 1 ≤ s.card) :
    (2^s.card : ℝ)^2 * s.prod ≤
      (s.map (fun x => 1+x)).prod^2 - (s.map (fun x => -1+x)).prod^2 := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | @cons a s _ =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hh : ∀ x ∈ s, 0 < x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have he := (estimates s hh).2.2.2
    simp only [Multiset.card_cons, pow_succ _ s.card, Multiset.prod_cons, Multiset.map_cons]
    linarith only [mul_le_mul_of_nonneg_left he ha.le,
      mul_le_mul_of_nonneg_left (difference s hh) (sq_nonneg (-1+a))]

lemma value_gap (s : Multiset ℝ) (h : ∀ x ∈ s, 0 < x) (hs : 2 ≤ s.card) (hp : s.prod = 1) :
    (2:ℝ)^s.card + |(s.map (fun x => -1+x)).prod| ≤ (s.map (fun x => 1+x)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | @cons a s _ =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hh : ∀ x ∈ s, 0 < x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons] at hs
    rw [Multiset.prod_cons] at hp
    let b := (s.map (fun x => 1+x)).prod
    let c := (s.map (fun x => -1+x)).prod
    have hb : 0 < b := (estimates s hh).2.2.1
    have hd : c^2 ≤ b^2 := difference s hh
    have hsq : (2^s.card : ℝ)^2 * s.prod ≤ b^2-c^2 := square_gap s hh (by omega)
    have aux (v : ℝ) (hv : v^2 = c^2) : (2:ℝ)^(s.card+1) + (-1+a)*v ≤ (1+a)*b := by
      have hnon : 0 ≤ (1+a)*b - (-1+a)*v := by
        have he : ((-1+a)*v)^2 ≤ ((1+a)*b)^2 := by
          rw [mul_pow, mul_pow, hv]
          exact mul_le_mul (by nlinarith) hd (sq_nonneg _) (sq_nonneg _)
        nlinarith [show 0 < (1+a)*b by positivity]
      have hle : ((2:ℝ)^(s.card+1))^2 ≤ ((1+a)*b - (-1+a)*v)^2 := by
        calc
          _ = 4*a*((2^s.card : ℝ)^2*s.prod) := by
            rw [pow_succ]
            linear_combination -4 * (2^s.card : ℝ)^2 * hp
          _ ≤ 4*a*(b^2-c^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4*a*(b^2-v^2) := by rw [hv]
          _ ≤ _ := by nlinarith only [sq_nonneg ((1+a)*v - (-1+a)*b)]
      nlinarith only [hnon, hle]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    change (2:ℝ)^(s.card+1) + |(-1+a)*c| ≤ (1+a)*b
    rw [← le_sub_iff_add_le', abs_le]
    constructor
    · linarith only [aux (-c) (by ring)]
    · linarith only [aux c rfl]

lemma identities {K : Type} [Field K] [IsAlgClosed K] {g : ℤ[X]}
    (hg : g.Monic) (hc : g.coeff 0 = 1) :
    let s := (g.map (Int.castRingHom K)).roots
    s.card = g.natDegree ∧ s.sum = -(g.nextCoeff : K) ∧
      (s.map (fun z => -z)).prod = 1 ∧ (s.map (fun z => 1-z)).prod = ((g.eval 1 : ℤ) : K) ∧
      (s.map (fun z => -1-z)).prod = ((g.eval (-1) : ℤ) : K) := by
  let f := Int.castRingHom K
  have hm := hg.map f
  have h := IsAlgClosed.splits (g.map f)
  refine ⟨h.natDegree_eq_card_roots.symm.trans (hg.natDegree_map f), ?_, ?_, ?_, ?_⟩
  · have e := h.nextCoeff_eq_neg_sum_roots_of_monic hm
    rw [nextCoeff_map_of_leadingCoeff_ne_zero f (by rw [hg.leadingCoeff, map_one]; exact one_ne_zero)] at e
    simpa [f] using (congrArg Neg.neg e).symm
  · have e := h.eval_eq_prod_roots_of_monic hm 0
    rw [← coeff_zero_eq_eval_zero, coeff_map, hc, map_one] at e
    simpa only [zero_sub] using e.symm
  · have e := h.eval_eq_prod_roots_of_monic hm 1
    rw [eval_one_map] at e
    exact e.symm
  · have e := h.eval_eq_prod_roots_of_monic hm (f (-1))
    rw [eval_map_apply] at e
    simpa [f] using e.symm

lemma bounds {P g : ℤ[X]} (hp : P.Monic) (hg : g.Monic)
    (hc : g.coeff 0 = 1) (hd : g ∣ P) (hdeg : 2 ≤ g.natDegree)
    (h : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, z.im = 0 ∧ z.re < 0) :
    (g.natDegree : ℤ) ≤ g.nextCoeff ∧ (2:ℤ)^g.natDegree + |g.eval (-1)| ≤ g.eval 1 := by
  have hs := roots.le_of_dvd (hp.map (Int.castRingHom ℂ)).ne_zero
    (Polynomial.map_dvd (Int.castRingHom ℂ) hd)
  obtain ⟨t,ht,ht'⟩ := positive_list _ (fun z hz => h z (Multiset.mem_of_le hs hz))
  have hi := identities (K := ℂ) hg hc
  dsimp only at hi
  rw [ht'] at hi
  obtain ⟨he,hsum,hprod,hval,hneg⟩ := hi
  rw [Multiset.card_map] at he
  have ht1 : t.prod = 1 := by
    apply Complex.ofReal_injective
    rw [Multiset.map_map] at hprod
    change Complex.ofRealHom t.prod = _
    rw [map_multiset_prod]
    simpa [Function.comp_def] using hprod
  have hts : t.sum = (g.nextCoeff : ℝ) := by
    apply Complex.ofReal_injective
    rw [Multiset.sum_map_neg] at hsum
    change Complex.ofRealHom t.sum = _
    rw [map_multiset_sum]
    simpa using hsum
  have htv : (t.map (fun x => 1+x)).prod = ((g.eval 1 : ℤ) : ℝ) := by
    apply Complex.ofReal_injective
    rw [Multiset.map_map] at hval
    change Complex.ofRealHom _ = _
    rw [map_multiset_prod, Multiset.map_map]
    simpa [Function.comp_def] using hval
  have htn : (t.map (fun x => -1+x)).prod = ((g.eval (-1) : ℤ) : ℝ) := by
    apply Complex.ofReal_injective
    rw [Multiset.map_map] at hneg
    change Complex.ofRealHom _ = _
    rw [map_multiset_prod, Multiset.map_map]
    simpa [Function.comp_def] using hneg
  have hh := estimates t ht
  rw [ht1, Real.log_one, hts, he, htv, mul_one] at hh
  have h₁ : (g.natDegree : ℝ) ≤ g.nextCoeff := by linarith [hh.2.1]
  have h₂ := value_gap t ht (he.symm ▸ hdeg) ht1
  rw [he, htv, htn] at h₂
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

lemma stable {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) (hp : p.Prime) [CharP K p]
    (g : ℤ[X]) :
    (g.map (Int.castRingHom K)).roots.map (fun z => z^p) = (g.map (Int.castRingHom K)).roots := by
  have : Fact p.Prime := ⟨hp⟩
  let F := frobenius K p
  have he := (IsAlgClosed.splits (g.map (Int.castRingHom K))).roots_map F
  rw [Polynomial.map_map, RingHom.ext_int (F.comp (Int.castRingHom K)) (Int.castRingHom K)] at he
  exact he.symm

theorem main : H1 → H2 → OMA.R_mo_515444_R1.H2 := by
  intro h1 h2 n g hn hg hd hhalf hc he hdvd
  let P := (∑ j ∈ range (n+1), C (Nat.stirlingSecond (n+1) (j+1) : ℤ) * X^j)
  have hm : P.Monic := (data n).1
  obtain ⟨q,hq⟩ := hdvd
  change P = g*q at hq
  have hqm := hg.of_mul_monic_left (hq ▸ hm : (g*q).Monic)
  have hqc : q.coeff 0 = 1 := by
    have h : P.coeff 0 = 1 := (data n).2.2
    rwa [hq, mul_coeff_zero, hc, one_mul] at h
  have hdeg : n-g.natDegree = q.natDegree := by
    have h : P.natDegree = n := (data n).2.1
    rw [hq,hg.natDegree_mul hqm] at h
    omega
  obtain ⟨ht,hb⟩ := bounds hm hg hc ⟨q,hq⟩ hd (h1 n)
  obtain ⟨ht',hb'⟩ := bounds hm hqm hqc ⟨g,hq.trans (mul_comm g q)⟩ (by omega) (h1 n)
  have htmax : g.nextCoeff + ((n-g.natDegree : ℕ) : ℤ) ≤ P.nextCoeff := by
    rw [hdeg,hq,hg.nextCoeff_mul hqm]
    exact add_le_add_right ht' _
  obtain ⟨p,hp,K,hK,hchar,hcl,hcut⟩ :=
    h2 n g.natDegree hn hd hhalf he g.nextCoeff (g.eval 1) (g.eval (-1)) ht htmax hb
      ⟨q.eval 1, q.eval (-1), by rwa [hdeg], by rw [← eval_mul, ← hq], by rw [← eval_mul, ← hq]⟩
  have hs := roots.le_of_dvd (hm.map (Int.castRingHom K)).ne_zero
    (Polynomial.map_dvd (Int.castRingHom K) (show g ∣ P from ⟨q,hq⟩))
  obtain ⟨hcard,hsum,hprod,hval,hneg⟩ := identities (K := K) hg hc
  exact hcut _ hs hcard (stable p hp g) hsum hprod hval hneg

theorem from_sieve : H2 → OMA.R_mo_515444_R1.H2 := main negative_roots

end OMA.R_mo_515444_R1_H2_R2
