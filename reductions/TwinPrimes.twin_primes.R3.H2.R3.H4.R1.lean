import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3

/-!
# Positive prime sums for shifts with two or three factors

Inserting a new prime factor acts by a backward difference on the
quadratic cutoff. Two such differences lie between zero and twice
the product of their step sizes. At the midpoint their value is
exactly the product. Thus on three factors one can discard the
translated difference and keep just the two smallest logarithms.

The constants 0.78 and 0.46 give a combined bound of 1.24, strictly
below the required 1.24167. The two estimates below have no roughness parameter or signed divisor
weights. They concern all ordered factorizations in the indicated
window and remain open.
-/

namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical

private noncomputable def F (t : ℝ) := (max t 0)^2

private noncomputable def Q (m : ℕ) (t : ℝ) :=
  ∑ d ∈ m.divisors, (μ d : ℝ) * F (t - Real.log d)

private lemma split_prime {a m : ℕ} (ha : a.Prime) (hc : a.Coprime m) (t : ℝ) :
    Q (a*m) t = Q m t - Q m (t - Real.log a) := by
  unfold Q
  rw [hc.divisors_mul, sum_map]
  change (∑ z ∈ (a.divisors ×ˢ m.divisors).attach,
    (μ (z.val.1 * z.val.2) : ℝ) * F (t - Real.log (↑(z.val.1 * z.val.2) : ℝ))) = _
  rw [sum_attach (a.divisors ×ˢ m.divisors)
    (fun z => (μ (z.1 * z.2) : ℝ) * F (t - Real.log (↑(z.1 * z.2) : ℝ)))]
  rw [sum_product, ha.divisors, sum_pair ha.ne_one.symm, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have had := Nat.Coprime.coprime_dvd_right (Nat.mem_divisors.mp hd).1 hc
  have hd0 := Nat.pos_of_mem_divisors hd
  have ha0 := ha.pos
  rw [one_mul, isMultiplicative_moebius.map_mul_of_coprime had, moebius_apply_prime ha,
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ← sub_sub]
  push_cast
  ring

private lemma two {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (t : ℝ) :
    Q (a*b) t = F t - F (t - Real.log b) -
      (F (t - Real.log a) - F (t - Real.log a - Real.log b)) := by
  rw [split_prime ha ((Nat.coprime_primes ha hb).mpr hab)]
  simp [Q, hb.divisors, sum_pair hb.ne_one.symm, moebius_apply_prime hb, sub_eq_add_neg]

private lemma bounds {A B t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    F t - F (t-B) - (F (t-A) - F (t-A-B)) ∈ Set.Icc (0 : ℝ) (2*A*B) := by
  unfold F
  rw [Set.mem_Icc]
  rcases le_total t 0 with h|h
  · rw [max_eq_right h, max_eq_right (show t-B ≤ 0 by linarith),
      max_eq_right (show t-A ≤ 0 by linarith), max_eq_right (show t-A-B ≤ 0 by linarith)]
    constructor <;> nlinarith
  rw [max_eq_left h]
  by_cases hx : t ≤ A
  · rw [max_eq_right (show t-A ≤ 0 by linarith), max_eq_right (show t-A-B ≤ 0 by linarith)]
    rcases le_total t B with hy|hy
    · rw [max_eq_right (show t-B ≤ 0 by linarith)]
      constructor <;> nlinarith [mul_le_mul hx hy h ha]
    · rw [max_eq_left (show 0 ≤ t-B by linarith)]
      constructor <;> nlinarith
  rw [max_eq_left (show 0 ≤ t-A by linarith)]
  by_cases hy : t ≤ B
  · rw [max_eq_right (show t-B ≤ 0 by linarith), max_eq_right (show t-A-B ≤ 0 by linarith)]
    constructor <;> nlinarith
  rw [max_eq_left (show 0 ≤ t-B by linarith)]
  rcases le_total (t-A-B) 0 with hz|hz
  · rw [max_eq_right hz]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ t-A by linarith) (show 0 ≤ t-B by linarith)]
    · nlinarith [sq_nonneg (t-A-B)]
  · rw [max_eq_left hz]
    constructor <;> nlinarith

private lemma center {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    Q (a*b) (Real.log (↑(a*b) : ℝ)/2) = Real.log a * Real.log b := by
  have ha0 := ha.pos
  have hb0 := hb.pos
  have h := Real.log_le_log (by positivity : (0:ℝ) < a) (Nat.cast_le.mpr hab.le)
  have h0 := Real.log_natCast_nonneg a
  rw [two ha hb hab.ne, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  unfold F
  rw [max_eq_left (by linarith : 0 ≤ (Real.log a + Real.log b)/2),
    max_eq_right (by linarith : (Real.log a + Real.log b)/2 - Real.log b ≤ 0),
    max_eq_left (by linarith : 0 ≤ (Real.log a + Real.log b)/2 - Real.log a),
    max_eq_right (by linarith : (Real.log a + Real.log b)/2 - Real.log a - Real.log b ≤ 0)]
  ring

private lemma three {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c) (t : ℝ) :
    Q (a*b*c) t ≤ 2 * Real.log a * Real.log b := by
  have cp := ((Nat.coprime_primes hc ha).mpr (hab.trans hbc).ne').mul_right
    ((Nat.coprime_primes hc hb).mpr hbc.ne')
  rw [mul_comm (a*b), split_prime hc cp, two ha hb hab.ne, two ha hb hab.ne]
  exact sub_le_self _ (bounds (Real.log_natCast_nonneg a) (Real.log_natCast_nonneg b)).1 |>.trans
    (bounds (Real.log_natCast_nonneg a) (Real.log_natCast_nonneg b)).2

/-- Ordered prime pairs whose product is two more than a prime in the window. -/
private def pairs (x : ℕ) : Finset (ℕ × ℕ) :=
  let I := Icc 2 (2*x+2)
  (I ×ˢ I).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧
      z.1*z.2-2 ∈ Ioc x (2*x) ∧ (z.1*z.2-2).Prime

/-- Ordered prime triples with the same condition on the product. -/
private def triples (x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let I := Icc 2 (2*x+2)
  (I ×ˢ I ×ˢ I).filter fun z =>
    z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧ z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧
      z.1*z.2.1*z.2.2-2 ∈ Ioc x (2*x) ∧ (z.1*z.2.1*z.2.2-2).Prime

private lemma compare {α : Type} [DecidableEq α] (s : Finset ℕ) (v : Finset α)
    (f : ℕ → ℝ) (w : α → ℝ) (project : α → ℕ) (hw : ∀ z, 0 ≤ w z)
    (lift : ∀ p ∈ s, ∃ z ∈ v, project z = p ∧ f p ≤ w z) :
    ∑ p ∈ s, f p ≤ ∑ z ∈ v, w z := by
  choose g hg using fun p : s => lift p.val p.property
  have hi : Function.Injective g := by
    intro p q he
    exact Subtype.ext ((hg p).2.1.symm.trans ((congrArg project he).trans (hg q).2.1))
  rw [← sum_attach]
  refine le_trans (b := ∑ z ∈ s.attach.image g, w z) ?_ ?_
  · rw [sum_image hi.injOn]
    exact sum_le_sum fun p _ => (hg p).2.2
  · apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hw z)
    intro z hz
    obtain ⟨p, _, rfl⟩ := mem_image.mp hz
    exact (hg p).1

private lemma factor_info {p x a : ℕ} (hp : p ∈ Ioc x (2*x))
    (ha : a ∈ (p+2).primeFactorsList) : a.Prime ∧ a ∈ Icc 2 (2*x+2) := by
  have h := Nat.prime_of_mem_primeFactorsList ha
  have := Nat.le_of_mem_primeFactorsList ha
  have := (mem_Ioc.mp hp).2
  exact ⟨h, mem_Icc.mpr ⟨h.two_le, by omega⟩⟩

private noncomputable def term (p : ℕ) :=
  Real.log p * Q (p+2) (Real.log (↑(p+2) : ℝ)/2)

private lemma pair_bound {x : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ∈ Ioc x (2*x) ∧ p.Prime ∧ Squarefree (p+2) ∧
      (p+2).primeFactorsList.length = 2) :
    ∑ p ∈ s, term p ≤
      ∑ z ∈ pairs x, Real.log (↑(z.1*z.2-2) : ℝ) * (Real.log z.1 * Real.log z.2) := by
  apply compare _ _ _ _ (fun z => z.1*z.2-2)
  · exact fun z => mul_nonneg (Real.log_natCast_nonneg _)
      (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
  intro p hp
  obtain ⟨hi,hp',hsq,hl⟩ := hs p hp
  obtain ⟨a,b,h⟩ := List.length_eq_two.mp hl
  obtain ⟨ha,ia⟩ := factor_info (a := a) hi (by simp [h])
  obtain ⟨hb,ib⟩ := factor_info (a := b) hi (by simp [h])
  have hn := (Nat.squarefree_iff_nodup_primeFactorsList (by omega : p+2 ≠ 0)).mp hsq
  have ho := (Nat.primeFactorsList_sorted (p+2)).pairwise
  have he := Nat.prod_primeFactorsList (by omega : p+2 ≠ 0)
  simp [h] at hn ho he
  have hab : a < b := by omega
  have eq : a*b-2 = p := by omega
  refine ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ia,ib⟩, ha,hb,hab,?_,?_⟩, eq, ?_⟩
  · exact eq.symm ▸ hi
  · exact eq.symm ▸ hp'
  · change term p ≤ Real.log (↑(a*b-2) : ℝ) * _
    rw [eq, term, ← he, center ha hb hab]

private lemma triple_bound {x : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ∈ Ioc x (2*x) ∧ p.Prime ∧ Squarefree (p+2) ∧
      (p+2).primeFactorsList.length = 3) :
    ∑ p ∈ s, term p ≤
      ∑ z ∈ triples x, Real.log (↑(z.1*z.2.1*z.2.2-2) : ℝ) *
        (2 * Real.log z.1 * Real.log z.2.1) := by
  apply compare _ _ _ _ (fun z => z.1*z.2.1*z.2.2-2)
  · exact fun z => mul_nonneg (Real.log_natCast_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
        (Real.log_natCast_nonneg _))
  intro p hp
  obtain ⟨hi,hp',hsq,hl⟩ := hs p hp
  obtain ⟨a,b,c,h⟩ := List.length_eq_three.mp hl
  obtain ⟨ha,ia⟩ := factor_info (a := a) hi (by simp [h])
  obtain ⟨hb,ib⟩ := factor_info (a := b) hi (by simp [h])
  obtain ⟨hc,ic⟩ := factor_info (a := c) hi (by simp [h])
  have hn := (Nat.squarefree_iff_nodup_primeFactorsList (by omega : p+2 ≠ 0)).mp hsq
  have ho := (Nat.primeFactorsList_sorted (p+2)).pairwise
  have he := Nat.prod_primeFactorsList (by omega : p+2 ≠ 0)
  simp [h, ← mul_assoc] at hn ho he
  have hab : a < b := by omega
  have hbc : b < c := by omega
  have eq : a*b*c-2 = p := by omega
  refine ⟨(a,b,c), mem_filter.mpr ⟨mem_product.mpr ⟨ia,mem_product.mpr ⟨ib,ic⟩⟩,
    ha,hb,hc,hab,hbc,?_,?_⟩, eq, ?_⟩
  · exact eq.symm ▸ hi
  · exact eq.symm ▸ hp'
  · change term p ≤ Real.log (↑(a*b*c-2) : ℝ) * _
    rw [eq, term, ← he]
    exact mul_le_mul_of_nonneg_left (three ha hb hc hab hbc _) (Real.log_natCast_nonneg _)

/-- Upper estimate for the bilinear prime sum. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let pairs :=
      let I := Icc 2 (2*x+2)
      (I ×ˢ I).filter fun z =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧
          z.1*z.2-2 ∈ Ioc x (2*x) ∧ (z.1*z.2-2).Prime
    (∑ z ∈ pairs, Real.log (↑(z.1*z.2-2) : ℝ) * (Real.log z.1 * Real.log z.2)) ≤
      0.78 * (x * Real.log x)

/-- Upper estimate for the trilinear prime sum, with the largest factor unweighted. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let triples :=
      let I := Icc 2 (2*x+2)
      (I ×ˢ I ×ˢ I).filter fun z =>
        z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧ z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧
          z.1*z.2.1*z.2.2-2 ∈ Ioc x (2*x) ∧ (z.1*z.2.1*z.2.2-2).Prime
    (∑ z ∈ triples, Real.log (↑(z.1*z.2.1*z.2.2-2) : ℝ) *
      (2 * Real.log z.1 * Real.log z.2.1)) ≤ 0.46 * (x * Real.log x)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R3_H2_R3.H4 := by
  intro h1 h2
  refine ⟨1.24, by norm_num, fun b hb => ⟨b, ⟨hb, le_rfl⟩, ?_⟩⟩
  unfold H1 at h1
  unfold H2 at h2
  filter_upwards [h1,h2] with x hpair htriple
  let P := (Ioc x (2*x)).filter Nat.Prime
  let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
    ∀ q : ℕ, q ∈ (p+2).primeFactors → b^2 * Real.log x < Real.log q
  let V := B.filter fun p => (p+2).primeFactorsList.length ∈ Set.Icc 2 3
  have hv (p : ℕ) (hp : p ∈ V) : p ∈ Ioc x (2*x) ∧ p.Prime ∧ Squarefree (p+2) ∧
      (p+2).primeFactorsList.length ∈ Set.Icc 2 3 := by
    simp only [V, B, P, mem_filter] at hp
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.2⟩
  change (∑ p ∈ V, term p) ≤ 1.24 * (x * Real.log x)
  rw [← sum_filter_add_sum_filter_not V (fun p => (p+2).primeFactorsList.length = 2)]
  refine le_trans (add_le_add ((pair_bound _ ?_).trans hpair)
    ((triple_bound _ ?_).trans htriple)) (by apply le_of_eq; ring)
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hi,hh,hs,_⟩ := hv p hm
    exact ⟨hi,hh,hs,he⟩
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hi,hh,hs,hl,hu⟩ := hv p hm
    exact ⟨hi,hh,hs,by omega⟩

end OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R1
