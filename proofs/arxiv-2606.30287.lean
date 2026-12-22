import OMAStatements.S_arxiv_2606_30287

/-!
# Weighted Bernoulli sums at their mean

Milojević and Sudakov, Conjecture 1 in arXiv:2606.30287.
Credit for this proof: Ico-NLE.

We first prove the strict inequality event on the strip 1/4 ≤ p < 1/3 by
strong induction on the number of summands. Two ingredients are a discrete
integration by parts (secant) and a comparison with the reflected sum for
translated squares of positive parts (reflect_sq).

After separating the largest weight and the two largest weights, the remaining
case uses the three largest weights a ≥ b ≥ c normalized to p*(a+b+c)=1.
For the centered remaining sum we split at the variance (17*r-20)/9,
where r=(1-p)/p. In the lower range we truncate the upper tail and invoke
the induction hypothesis with a single added bit. In the upper range a
piecewise quadratic minorant gives the bound directly.

The endpoint p=1/3 follows by three colors. The final section transfers
the result on the upper strip to every smaller positive bias.
-/

/-!
Finite comparisons for weighted centered Bernoulli sums.
-/

namespace WeightedBernoulli
namespace Centered

open Finset OMA.S_arxiv_2606_30287

noncomputable def mass {m : ℕ} (p : ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i, if x i then p else 1-p

noncomputable def Z {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ i, w i * ((if x i then (1:ℝ) else 0)-p)

noncomputable def avg {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ x, mass p x * f (Z p w x)

lemma avg_add {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (f g : ℝ → ℝ) :
    avg p w (fun z => f z + g z) = avg p w f + avg p w g := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_sub {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (f g : ℝ → ℝ) :
    avg p w (fun z => f z - g z) = avg p w f - avg p w g := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma avg_smul {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    avg p w (fun z => c * f z) = c * avg p w f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

lemma avg_le {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (w : Fin m → ℝ)
    {f g : ℝ → ℝ} (h : ∀ z, f z ≤ g z) : avg p w f ≤ avg p w g := by
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun i _ =>
    by split <;> first | exact hp | exact sub_nonneg.mpr h1)

@[simp] lemma avg_nil (p : ℝ) (w : Fin 0 → ℝ) (f : ℝ → ℝ) :
    avg p w f = f 0 := by simp [avg, Z, mass]

lemma avg_split {m : ℕ} (p : ℝ) (w : Fin (m+1) → ℝ) (f : ℝ → ℝ) :
    avg p w f = (1-p)*avg p (fun i => w i.succ) (fun z => f (z-p*w 0)) +
      p*avg p (fun i => w i.succ) (fun z => f (z+(1-p)*w 0)) := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fintype.sum_bool, Z, mass, Fin.sum_univ_succ, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true,
    sub_eq_add_neg]
  rw [add_comm]
  congr 1 <;> apply sum_congr rfl <;> intro x h <;> simp only [add_zero, neg_mul, mul_comm (w 0), add_comm]

lemma avg_const {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (c : ℝ) :
    avg p w (fun _ => c) = c := by
  induction m with
  | zero => simp
  | succ m ih => rw [avg_split,ih]; ring

noncomputable def variance {m : ℕ} (p : ℝ) (w : Fin m → ℝ) : ℝ :=
  p*(1-p)*∑ i, (w i)^2

/-- A secant bound for a test function implies an expectation bound. -/
theorem secant {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f g : ℝ → ℝ)
    (H : ∀ (i : Fin m) (x : ℝ),
      g (x+w i) - g x ≤ w i*((1-p)*f x + p*f (x+w i))) (a : ℝ) :
    avg p w (fun z => z * g (a+z)) ≤ variance p w * avg p w (fun z => f (a+z)) := by
  induction m generalizing a with
  | zero => simp [variance]
  | succ m ih =>
    let W := fun i : Fin m => w i.succ
    have Hq : 0 ≤ 1-p := sub_nonneg.mpr h1
    have ht := ih W (fun i => hw i.succ) (fun i => H i.succ)
    let L := fun z => a + (z-p*w 0)
    let R := fun z => a + (z+(1-p)*w 0)
    have lh := ht (a-p*w 0)
    have rh := ht (a+(1-p)*w 0)
    simp_rw [show ∀ z, a-p*w 0+z = L z by intro; dsimp [L]; ring] at lh
    simp_rw [show ∀ z, a+(1-p)*w 0+z = R z by intro; dsimp [R]; ring] at rh
    have e : avg p W (fun z => g (R z) - g (L z)) ≤
        avg p W (fun z => w 0*((1-p)*f (L z) + p*f (R z))) := by
      apply avg_le hp h1
      intro z
      rw [show R z = L z + w 0 by dsimp [R,L]; ring]
      exact H 0 _
    rw [avg_sub,avg_smul,avg_add,avg_smul,avg_smul] at e
    have vs : variance p w = variance p W + p*(1-p)*(w 0)^2 := by
      simp only [variance,Fin.sum_univ_succ,W]; ring
    rw [avg_split,avg_split,vs]
    change (1-p)*avg p W (fun z => (z-p*w 0)*g (L z)) +
      p*avg p W (fun z => (z+(1-p)*w 0)*g (R z)) ≤
      _ * ((1-p)*avg p W (fun z => f (L z)) + p*avg p W (fun z => f (R z)))
    simp only [sub_mul,add_mul,avg_sub,avg_add,avg_smul]
    have lc := mul_le_mul_of_nonneg_left lh Hq
    have rc := mul_le_mul_of_nonneg_left rh hp
    have ec := mul_le_mul_of_nonneg_left e
      (mul_nonneg (mul_nonneg hp Hq) (hw 0))
    linarith only [lc,rc,ec]

end Centered
end WeightedBernoulli

namespace WeightedBernoulli.Centered

noncomputable def posSq (u : ℝ) : ℝ := max u 0 ^ 2

lemma posSq_flip (x : ℝ) : posSq (-x) = x^2 - posSq x := by
  rcases le_total 0 x with h|h
  · rw [posSq,posSq,max_eq_right (by linarith : -x ≤ 0),max_eq_left h]; ring
  · rw [posSq,posSq,max_eq_left (by linarith : 0 ≤ -x),max_eq_right h]; ring

private lemma one_side {p c : ℝ} (hp : 0 ≤ p) (hhalf : p ≤ 1/2) (hc : 0 ≤ c)
    (x : ℝ) (hx : x ≤ 0) :
    (1-p)*posSq (x+p*c) + p*posSq (x-(1-p)*c) ≤
    (1-p)*posSq (x-p*c) + p*posSq (x+(1-p)*c) := by
  have pq : p*c ≤ (1-p)*c := mul_le_mul_of_nonneg_right (by linarith) hc
  have pc := mul_nonneg hp hc
  simp only [posSq, max_eq_right (show x-(1-p)*c ≤ 0 by linarith),
    max_eq_right (show x-p*c ≤ 0 by linarith)]
  rcases le_total (x+p*c) 0 with h|h
  · rw [max_eq_right h]
    nlinarith only [mul_nonneg hp (sq_nonneg (max (x+(1-p)*c) 0))]
  · rw [max_eq_left h, max_eq_left (show 0 ≤ x+(1-p)*c by linarith)]
    have b : 0 ≤ p*(1-p)*c^2 - x^2 := by
      nlinarith only [mul_nonneg h (show 0 ≤ p*c-x by linarith),
        mul_le_mul_of_nonneg_left pq pc]
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*p by linarith) b]

lemma bernoulli_compare {p c : ℝ} (hp : 0 ≤ p) (hhalf : p ≤ 1/2) (hc : 0 ≤ c)
    (x : ℝ) :
    (1-p)*posSq (x+p*c) + p*posSq (x-(1-p)*c) ≤
    (1-p)*posSq (x-p*c) + p*posSq (x+(1-p)*c) := by
  rcases le_total x 0 with h|h
  · exact one_side hp hhalf hc x h
  have H := one_side hp hhalf hc (-x) (by linarith)
  rw [show -x+p*c = -(x-p*c) by ring, show -x-(1-p)*c = -(x+(1-p)*c) by ring,
      show -x-p*c = -(x+p*c) by ring, show -x+(1-p)*c = -(x-(1-p)*c) by ring,
      posSq_flip,posSq_flip,posSq_flip,posSq_flip] at H
  linarith only [H]

/-- Every translate of the positive part squared has greater expectation under
the original sum than under its reflection. -/
theorem reflect_sq {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hhalf : p ≤ 1/2)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) :
    avg p w (fun z => posSq (a-z)) ≤ avg p w (fun z => posSq (a+z)) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    let W := fun i : Fin m => w i.succ
    have H := ih W (fun i => hw i.succ)
    have hq : 0 ≤ 1-p := by linarith
    have b := add_le_add (mul_le_mul_of_nonneg_left (H (a+p*w 0)) hq)
      (mul_le_mul_of_nonneg_left (H (a-(1-p)*w 0)) hp)
    have e : avg p W (fun z => (1-p)*posSq ((a+z)+p*w 0) + p*posSq ((a+z)-(1-p)*w 0)) ≤
        avg p W (fun z => (1-p)*posSq ((a+z)-p*w 0) + p*posSq ((a+z)+(1-p)*w 0)) :=
      avg_le hp (by linarith) W fun z => bernoulli_compare hp hhalf (hw 0) (a+z)
    rw [avg_add,avg_smul,avg_smul,avg_add,avg_smul,avg_smul] at e
    rw [avg_split,avg_split]
    simp only [show ∀ z, a-(z-p*w 0) = a+p*w 0-z by intro; ring,
      show ∀ z, a-(z+(1-p)*w 0) = a-(1-p)*w 0-z by intro; ring,
      show ∀ z, a+(z-p*w 0) = (a+z)-p*w 0 by intro; ring,
      show ∀ z, a+(z+(1-p)*w 0) = (a+z)+(1-p)*w 0 by intro; ring]
    simp only [show ∀ z, a+p*w 0+z = (a+z)+p*w 0 by intro; ring,
      show ∀ z, a-(1-p)*w 0+z = (a+z)-(1-p)*w 0 by intro; ring] at b
    exact b.trans e

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

noncomputable def score (p a z : ℝ) : ℝ :=
  (1-p)*(if p*a < z then 1 else 0) - p*(if z ≤ -((1-p)*a) then 1 else 0)

noncomputable def test (p a z : ℝ) : ℝ :=
  (1-p)*(p*max (z-p*a) 0 + (1-p)*max (z-(1-p)*a) 0) +
    p*max (-z-2*p*(1-p)*a) 0

lemma pos_lip {x c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    max (x+c-a) 0 - max (x-a) 0 ≤ c := by
  have h := le_max_left (x-a) 0
  have k := le_max_right (x-a) 0
  exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

lemma upper_slope {p a c : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c)
    (hc' : c ≤ (1-2*p)*a) (x : ℝ) :
    (p*max (x+c-p*a) 0 + (1-p)*max (x+c-(1-p)*a) 0) -
    (p*max (x-p*a) 0 + (1-p)*max (x-(1-p)*a) 0) ≤
    c*((1-p)*(if p*a < x then 1 else 0) + p*(if p*a < x+c then 1 else 0)) := by
  have hq := sub_nonneg.mpr h1
  have L := mul_le_mul_of_nonneg_left (pos_lip (x := x) hc (p*a)) hp
  have R := mul_le_mul_of_nonneg_left (pos_lip (x := x) hc ((1-p)*a)) hq
  by_cases h : p*a < x
  · rw [if_pos h, if_pos (show p*a < x+c by linarith)]
    linarith only [L,R]
  rw [if_neg h, max_eq_right (show x+c-(1-p)*a ≤ 0 by linarith),
    max_eq_right (show x-(1-p)*a ≤ 0 by linarith)]
  split
  · linarith only [L]
  · rw [max_eq_right (show x+c-p*a ≤ 0 by linarith),max_eq_right (show x-p*a ≤ 0 by linarith)]
    simp

lemma lower_slope {p a c : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c)
    (hc' : c ≤ (1-2*p)*a) (x : ℝ) :
    c*((1-p)*(if x ≤ -((1-p)*a) then 1 else 0) +
         p*(if x+c ≤ -((1-p)*a) then 1 else 0)) ≤
    max (-x-2*p*(1-p)*a) 0 - max (-(x+c)-2*p*(1-p)*a) 0 := by
  have hq := sub_nonneg.mpr h1
  have b := mul_le_mul_of_nonneg_left hc' hq
  have c0 := mul_nonneg hq hc
  by_cases h : x ≤ -((1-p)*a)
  · rw [if_pos h,max_eq_left (show 0 ≤ -x-2*p*(1-p)*a by linarith)]
    by_cases h' : x+c ≤ -((1-p)*a)
    · rw [if_pos h',max_eq_left (show 0 ≤ -(x+c)-2*p*(1-p)*a by linarith)]
      exact le_of_eq (by ring)
    rw [if_neg h']
    apply le_sub_iff_add_le.mpr
    rw [add_max]
    apply max_le <;> nlinarith only [h,b,mul_nonneg hp hc]
  rw [if_neg h, if_neg (show ¬ x+c ≤ -((1-p)*a) by linarith)]
  simp only [mul_zero,add_zero,sub_nonneg]
  exact max_le_max (by linarith) le_rfl

theorem test_secant {p a c : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c)
    (hc' : c ≤ (1-2*p)*a) (x : ℝ) :
    test p a (x+c) - test p a x ≤ c*((1-p)*score p a x + p*score p a (x+c)) := by
  have L := mul_le_mul_of_nonneg_left (upper_slope hp h1 hc hc' x) (sub_nonneg.mpr h1)
  have R := mul_le_mul_of_nonneg_left (lower_slope hp h1 hc hc' x) hp
  unfold test score
  linarith only [L,R]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

theorem test_minorant {p a : ℝ} (hp : 0 ≤ p) (h3 : p ≤ 1/3)
    (ha : 0 ≤ a) (z : ℝ) :
    (1-p)^2*p*(posSq (-(p*a)+z) - posSq (-(p*a)-z)) ≤
      (1-2*p)*(z*test p a z) := by
  have hq : 0 ≤ 1-p := by linarith
  have hD : 0 ≤ 1-2*p := by linarith
  have hpa := mul_nonneg hp ha
  have ha1 := mul_nonneg hD ha
  have N : 0 ≤ 2*p*(1-p)*a := by positivity
  have hB : p*a ≤ 2*p*(1-p)*a := by
    linarith only [mul_nonneg hD hpa]
  simp only [posSq,test]
  rcases le_total 0 z with h|h
  · rw [max_eq_right (show -z-2*p*(1-p)*a ≤ 0 by linarith),
      max_eq_right (show -(p*a)-z ≤ 0 by linarith)]
    rcases le_total z (p*a) with hl|hl
    · rw [max_eq_right (show z-p*a ≤ 0 by linarith),
        max_eq_right (show z-(1-p)*a ≤ 0 by linarith),
        max_eq_right (show -(p*a)+z ≤ 0 by linarith)]
      simp
    rw [max_eq_left (show 0 ≤ z-p*a by linarith),max_eq_left (show 0 ≤ -(p*a)+z by linarith)]
    rcases le_total z ((1-p)*a) with h2|h2
    · rw [max_eq_right (show z-(1-p)*a ≤ 0 by linarith)]
      have good := mul_nonneg (mul_nonneg (sq_nonneg p) hq)
        (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h2))
      linarith only [good]
    rw [max_eq_left (sub_nonneg.mpr h2)]
    have g : 0 ≤ a*p^3 + (p^2+(1-3*p))*z := by
      have : 0 ≤ 1-3*p := by linarith
      positivity
    linarith only [mul_nonneg (mul_nonneg hq (sub_nonneg.mpr h2)) g]
  rw [max_eq_right (show -(p*a)+z ≤ 0 by linarith),
    max_eq_right (show z-p*a ≤ 0 by linarith),
    max_eq_right (show z-(1-p)*a ≤ 0 by linarith)]
  rcases le_total (-z) (2*p*(1-p)*a) with h2|h2
  · rw [max_eq_right (show -z-2*p*(1-p)*a ≤ 0 by linarith)]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (1-p)) hp) (sq_nonneg (max (-(p*a)-z) 0))]
  rw [max_eq_left (show 0 ≤ -z-2*p*(1-p)*a by linarith),
    max_eq_left (show 0 ≤ -(p*a)-z by linarith)]
  linarith only [mul_nonneg (pow_nonneg hp 3) (sq_nonneg (-z-(1-p)*a))]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

open Finset OMA.S_arxiv_2606_30287

lemma variance_pos {m : ℕ} [Nonempty (Fin m)] {p : ℝ} (hp : 0 < p) (h1 : p < 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) : 0 < variance p w :=
  mul_pos (mul_pos hp (sub_pos.mpr h1))
    (sum_pos (fun i _ => sq_pos_of_pos (hw i)) univ_nonempty)

/-- Comparison of the two opposite tails with no restriction on the total
number of weights or their combined variance. -/
theorem dominant_ratio {m : ℕ} {p a : ℝ} (hp : 0 < p) (h3 : p ≤ 1/3) (ha : 0 < a)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ (1-2*p)*a) :
    0 ≤ avg p w (score p a) := by
  have pq : 0 < 1-p := by linarith
  rcases m with _|m
  · have u := mul_pos hp ha
    have v := mul_pos pq ha
    simp [score,show ¬ p*a < 0 by linarith,show ¬ 0 ≤ -((1-p)*a) by linarith]
  have hw0 := fun i => (hw i).le
  have s := secant hp.le (by linarith) w hw0 (score p a) (test p a)
    (fun i => test_secant hp.le (by linarith) (hw0 i) (hcap i)) 0
  simp only [zero_add] at s
  have b := avg_le hp.le (by linarith) w (test_minorant hp.le h3 ha.le)
  rw [avg_smul,avg_sub,avg_smul] at b
  have r := reflect_sq hp.le (by linarith) w hw0 (-(p*a))
  have g : 0 ≤ avg p w (fun z => z * test p a z) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 1-2*p by linarith)
    exact le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr r)) b
  exact nonneg_of_mul_nonneg_right (g.trans s) (variance_pos hp (by linarith) w hw)

/-- The strict event for the whole sum, conditioning on the first bit. -/
lemma split_score {m : ℕ} (p a : ℝ) (w : Fin m → ℝ) :
    avg p (Fin.cons a w) (fun z => if 0 < z then 1 else 0) = p + avg p w (score p a) := by
  rw [avg_split]
  unfold score
  simp only [Fin.cons_zero, Fin.cons_succ, avg_sub, avg_smul]
  have h : (fun z : ℝ => if 0 < z+(1-p)*a then (1:ℝ) else 0) =
      fun z => 1 - (if z ≤ -((1-p)*a) then 1 else 0) := by
    ext z
    split_ifs <;> norm_num <;> linarith
  rw [h,avg_sub,avg_const]
  simp only [sub_pos]
  ring

lemma original_eq {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (hs : ∑ i, w i = 1) :
    probAboveMean m w p = avg p w (fun z => if 0 ≤ z then 1 else 0) := by
  unfold probAboveMean avg
  apply sum_congr rfl
  intro x _
  simp [Z,mass,mul_sub,sum_sub_distrib,← sum_mul,hs]

lemma second_moment {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) : avg p w (fun z => z^2) = variance p w := by
  have K (s : ℝ) := secant hp h1 w hw (fun _ => s) (fun z => s*z)
    (fun i x => le_of_eq (by ring)) 0
  have a := K 1
  have b := K (-1)
  simp only [zero_add, one_mul, avg_const, mul_one, ← sq] at a
  simp only [zero_add, neg_one_mul, mul_neg, ← sq, avg_const] at b
  rw [show (fun z : ℝ => -(z^2)) = (fun z => (-1:ℝ)*z^2) by ext; ring, avg_smul] at b
  linarith only [a,b]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

/-- The odds parameter is the ratio of failure to success probabilities. -/
structure Band (p r : ℝ) : Prop where
  lower : 1/4 ≤ p
  upper : p < 1/3
  odds : r*p = 1-p

variable {p r a b c : ℝ}

lemma Band.p0 (h : Band p r) : 0 < p := by linarith [h.lower]
lemma Band.p1 (h : Band p r) : p < 1 := by linarith [h.upper]
lemma Band.q0 (h : Band p r) : 0 < 1-p := sub_pos.mpr h.p1
lemma Band.r2 (h : Band p r) : 2 < r := by
  apply lt_of_mul_lt_mul_right _ h.p0.le
  linarith [h.odds,h.upper]
lemma Band.r3 (h : Band p r) : r ≤ 3 := by
  apply le_of_mul_le_mul_right _ h.p0
  linarith [h.odds,h.lower]
lemma Band.r0 (h : Band p r) : 0 < r := by linarith [h.r2]
lemma Band.recip (h : Band p r) : p = 1/(1+r) := by
  rw [eq_div_iff (by linarith [h.r2] : 1+r ≠ 0)]
  linarith [h.odds]

/-- Three leading weights after division by their combined mean. -/
structure Head (p r a b c : ℝ) : Prop where
  band : Band p r
  c0 : 0 < c
  bc : c ≤ b
  ab : b ≤ a
  half : b ≤ 2*c
  sep : (1-2*p)*a ≤ b
  total : a+b+c = 1+r

namespace Head

lemma b0 (h : Head p r a b c) : 0 < b := h.c0.trans_le h.bc
lemma a0 (h : Head p r a b c) : 0 < a := h.b0.trans_le h.ab
lemma mean (h : Head p r a b c) : p*(a+b+c) = 1 := by
  rw [h.total]; linarith only [h.band.odds]
lemma a_le (h : Head p r a b c) : a ≤ 3*b := by
  linarith only [h.sep, mul_le_mul_of_nonneg_right h.band.upper.le h.a0.le]
lemma a1 (h : Head p r a b c) : 1 < a := by
  linarith only [h.band.r2,h.ab,h.bc,h.total]
lemma bc1 (h : Head p r a b c) : 1 ≤ b+c := by
  linarith only [h.total,h.a_le,h.half,h.band.r2]
lemma b_min (h : Head p r a b c) : 1+r ≤ 5*b := by
  linarith only [h.total,h.a_le,h.bc]
lemma b_low (h : Head p r a b c) : 3/5 ≤ b := by linarith only [h.b_min,h.band.r2]
lemma b_high (h : Head p r a b c) : 5*b ≤ 2*(1+r) := by
  linarith only [h.total,h.ab,h.half]
lemma c_min (h : Head p r a b c) : 1+r ≤ 9*c := by
  linarith only [h.total,h.a_le,h.half]
lemma c_low (h : Head p r a b c) : 1/3 ≤ c := by linarith only [h.c_min,h.band.r2]
lemma c_high (h : Head p r a b c) : 3*c ≤ 1+r := by
  linarith only [h.total,h.ab,h.bc]
lemma shift_upper (h : Head p r a b c) : (1-p)*c ≤ r/3 := by
  linarith only [mul_le_mul_of_nonneg_left h.c_high h.band.q0.le,h.band.odds]
lemma shift_lower (h : Head p r a b c) : r/9 ≤ (1-p)*c := by
  linarith only [mul_le_mul_of_nonneg_left h.c_min h.band.q0.le,h.band.odds]
lemma shift_gap (h : Head p r a b c) : r-(1-p)*c ≤ 21/8 := by
  rcases le_total r (5/2) with hr|hr
  · linarith only [hr, mul_pos h.band.q0 h.c0]
  have hp : p ≤ 2/7 := by
    linarith only [mul_le_mul_of_nonneg_right hr h.band.p0.le,h.band.odds]
  have hx : 1+r ≤ 8*c := by
    linarith only [h.total,h.sep,h.half,mul_le_mul_of_nonneg_right hp h.a0.le,h.c0]
  linarith only [mul_le_mul_of_nonneg_left hx h.band.q0.le,h.band.odds,h.band.r3]

end Head

noncomputable def cutoff (r : ℝ) : ℝ := (17*r-20)/9

noncomputable def capValue (p : ℝ) : ℝ := 1+(1-p)^2/p

lemma cap_gap (h : Band p r) : 1+r/3 < capValue p := by
  unfold capValue
  apply lt_of_mul_lt_mul_right _ h.p0.le
  rw [add_mul,add_mul,div_mul_cancel₀ _ h.p0.ne']
  nlinarith only [h.odds,h.q0,h.upper,mul_pos h.q0 (show 0 < 1-p-1/3 by linarith [h.upper])]

lemma cutoff_le (h : Band p r) : cutoff r ≤ capValue p * (capValue p-1-r/3) := by
  have he : capValue p = 1+r^2/(1+r) := by
    unfold capValue
    rw [h.recip]
    have hr : 0 < 1+r := by linarith [h.r2]
    field_simp
    ring
  have hr := h.r0
  rw [he]
  apply le_of_sub_nonneg
  have he' : (1+r^2/(1+r))*(1+r^2/(1+r)-1-r/3) - cutoff r =
      (r-2)^2*(6*r^2+10*r+5)/(9*(r+1)^2) := by
    unfold cutoff
    rw [add_comm r 1]
    field_simp
    ring
  rw [he']
  positivity

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

/- Elementary quadratic bounds for the seven possible ranges of the tail.
All the one-variable sign checks below use the nonnegative parameters
r-2 and 3-r. -/

variable {p r : ℝ}

private lemma quad_all {a b d : ℝ} (ha : 0 < a) (hc : 0 ≤ 4*a*d-b^2) (y : ℝ) :
    0 ≤ a*y^2+b*y+d := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by positivity)
  linarith only [hc,sq_nonneg (2*a*y+b)]

private lemma quad_to {a b d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ -b-2*t*a)
    (hc : 0 ≤ a*t^2+b*t+d) {y : ℝ} (hy : y ≤ t) : 0 ≤ a*y^2+b*y+d := by
  linarith only [hc, mul_nonneg hb (sub_nonneg.mpr hy),mul_nonneg ha (sq_nonneg (t-y))]

private lemma quad_segment {a b d : ℝ} (ha : 0 ≤ -a) (hb : 0 ≤ a*(1/2)^2+b*(1/2)+d)
    (hc : 0 ≤ a+b+d) {y : ℝ} (hy : 1/2 ≤ y) (hu : y ≤ 1) : 0 ≤ a*y^2+b*y+d := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hb,
    mul_nonneg (sub_nonneg.mpr hy) hc,
    mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy))]

set_option maxHeartbeats 800000 in
lemma numeric_right (h : Band p r) (y : ℝ) :
    0 ≤ (10*(1-p)-16/3)*y^2-(10*r/3+1/12)*y+35*(1-p)/2-13/3+cutoff r := by
  have P := h.r0
  have X : 0 ≤ r-2 := by linarith [h.r2]
  have Zr : 0 ≤ 3-r := by linarith [h.r3]
  have aa : 0 < 14/3 - 10*p := by
    have e : 14/3 - 10*p = (12+14*(r-2))/(3*(1+r)) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have det : 0 ≤ (56/3 - 40*p)*(-35*p/2 + 17*r/9 + 197/18) - (-10*r/3 - 1/12)^2 := by
    have e : (56/3 - 40*p)*(-35*p/2 + 17*r/9 + 197/18) - (-10*r/3 - 1/12)^2 = (7173+23051*(r-2)+39859*(3-r)*(r-2)^1+37808*(3-r)*(r-2)^2+4800*(3-r)*(r-2)^3)/(432*(1+r)^2) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have B := quad_all (a := 14/3 - 10*p) (b := -10*r/3 - 1/12) (d := -35*p/2 + 17*r/9 + 197/18) aa (by linarith only [det]) y
  unfold cutoff
  linarith only [B]

set_option maxHeartbeats 800000 in
lemma numeric_three (h : Band p r) {y : ℝ} (hy : y ≤ 1) :
    0 ≤ 10*y*((1-p)*y-r/3+(1-p)^3*(1-y+r/3))+35/2*((1-p)-(1-p)^3)-35*y/4-y^2+cutoff r := by
  have P := h.r0
  have X : 0 ≤ r-2 := by linarith [h.r2]
  have Zr : 0 ≤ 3-r := by linarith [h.r3]
  have aa : 0 ≤ 10*p^3 - 30*p^2 + 20*p - 1 := by
    have e : 10*p^3 - 30*p^2 + 20*p - 1 = (73+63*(r-2)+10*(r-2)^2+1*(3-r)*(r-2)^2)/((1+r)^3) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have bb : 0 ≤ 10*p^3*r/3 - 10*p^3 - 10*p^2*r + 30*p^2 + 10*p*r - 10*p + 3/4 := by
    have e : 10*p^3*r/3 - 10*p^3 - 10*p^2*r + 30*p^2 + 10*p*r - 10*p + 3/4 = (1643+1843*(r-2)+801*(r-2)^2+129*(r-2)^3)/(12*(1+r)^3) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have cc : 0 ≤ -10*p^3*r/3 + 35*p^3/2 + 10*p^2*r - 105*p^2/2 - 10*p*r + 25*p + 17*r/9 - 71/36 := by
    have e : -10*p^3*r/3 + 35*p^3/2 + 10*p^2*r - 105*p^2/2 - 10*p*r + 25*p + 17*r/9 - 71/36 = (255+1221*(r-2)+801*(r-2)^2+317*(r-2)^3+68*(r-2)^4)/(36*(1+r)^3) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have B := quad_to (a := 10*p^3 - 30*p^2 + 20*p - 1) (b := -10*p^3*r/3 - 10*p^3 + 10*p^2*r + 30*p^2 - 10*p*r - 30*p + 5/4) (d := 35*p^3/2 - 105*p^2/2 + 35*p + 17*r/9 - 20/9) (t := 1) aa
    (by linarith only [bb]) (by linarith only [cc]) hy
  unfold cutoff
  linarith only [B]

set_option maxHeartbeats 800000 in
lemma numeric_two (h : Band p r) (y : ℝ) :
    0 ≤ 10*(1-p)*y*(2*y-1)+35*p*(1-p)/2-35*y/4-y^2+cutoff r := by
  have P := h.r0
  have X : 0 ≤ r-2 := by linarith [h.r2]
  have aa : 0 < 19 - 20*p := by
    have e : 19 - 20*p = (37+19*(r-2))/(r + 1) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have det : 0 ≤ (76 - 80*p)*(-35*p^2/2 + 35*p/2 + 17*r/9 - 20/9) - (10*p - 75/4)^2 := by
    have e : (76 - 80*p)*(-35*p^2/2 + 35*p/2 + 17*r/9 - 20/9) - (10*p - 75/4)^2 = (120213+413157*(r-2)+352775*(r-2)^2+130687*(r-2)^3+20672*(r-2)^4)/(144*(1+r)^3) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have B := quad_all (a := 19 - 20*p) (b := 10*p - 75/4) (d := -35*p^2/2 + 35*p/2 + 17*r/9 - 20/9) aa (by linarith only [det]) y
  unfold cutoff
  linarith only [B]

set_option maxHeartbeats 800000 in
lemma numeric_one (h : Band p r) {y : ℝ} (hy : y ≤ 2/5) :
    0 ≤ (30*p*(1-p)-1)*y^2+35*p^2*(1-p)/2-35*y/4+cutoff r := by
  have P := h.r0
  have X : 0 ≤ r-2 := by linarith [h.r2]
  have Zr : 0 ≤ 3-r := by linarith [h.r3]
  have aa : 0 ≤ -30*p^2 + 30*p - 1 := by
    have e : -30*p^2 + 30*p - 1 = (51+23*(r-2)+1*(3-r)*(r-2)^1)/((1+r)^2) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have bb : 0 ≤ 24*p^2 - 24*p + 191/20 := by
    have e : 24*p^2 - 24*p + 191/20 = (759+666*(r-2)+191*(r-2)^2)/(20*(1+r)^2) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have cc : 0 ≤ -35*p^3/2 + 127*p^2/10 + 24*p/5 + 17*r/9 - 2647/450 := by
    have e : -35*p^3/2 + 127*p^2/10 + 24*p/5 + 17*r/9 - 2647/450 = (3141+16056*(r-2)+16587*(r-2)^2+6703*(r-2)^3+850*(r-2)^4)/(450*(1+r)^3) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have B := quad_to (a := -30*p^2 + 30*p - 1) (b := -35/4) (d := -35*p^3/2 + 35*p^2/2 + 17*r/9 - 20/9) (t := 2/5) aa
    (by linarith only [bb]) (by linarith only [cc]) hy
  unfold cutoff
  linarith only [B]

set_option maxHeartbeats 800000 in
lemma numeric_near (h : Band p r) {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) :
    0 ≤ cutoff r-35*p*(1-p)*(1-2*p)/2+(35/4-10*(1-p))*y-y^2 := by
  have P := h.r0
  have X : 0 ≤ r-2 := by linarith [h.r2]
  have Zr : 0 ≤ 3-r := by linarith [h.r3]
  have cc : 0 ≤ -35*p^3 + 105*p^2/2 - 35*p/2 + 17*r/9 - 20/9 := by
    have e : -35*p^3 + 105*p^2/2 - 35*p/2 + 17*r/9 - 20/9 = (126+729*(r-2)+855*(r-2)^2+334*(r-2)^3+34*(r-2)^4)/(18*(1+r)^3) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have bb : 0 ≤ 10*p - 9/4 := by
    have e : 10*p - 9/4 = (4+9*(3-r))/(4*(1+r)) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have B := add_nonneg cc (mul_nonneg (show 0 ≤ 35/4-10*(1-p)-y by linarith only [bb,hu]) hy)
  unfold cutoff
  linarith only [B]

set_option maxHeartbeats 800000 in
lemma numeric_middle (h : Band p r) {y : ℝ} (hy : 1/2 ≤ y) (hu : y ≤ 1) :
    0 ≤ cutoff r-35*p/2+35*y/4-(10*p+1)*y^2+p^2*(35/2-10*y*(8*r/9-y)) := by
  have P := h.r0
  have X : 0 ≤ r-2 := by linarith [h.r2]
  have aa : 0 ≤ -10*p^2 + 10*p + 1 := by
    have e : -10*p^2 + 10*p + 1 = (29+16*(r-2)+1*(r-2)^2)/((1+r)^2) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have bb : 0 ≤ -40*p^2*r/9 + 20*p^2 - 20*p + 17*r/9 + 137/72 := by
    have e : -40*p^2*r/9 + 20*p^2 - 20*p + 17*r/9 + 137/72 = (161+1918*(r-2)+1225*(r-2)^2+136*(r-2)^3)/(72*(1+r)^2) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have cc : 0 ≤ -80*p^2*r/9 + 55*p^2/2 - 55*p/2 + 17*r/9 + 199/36 := by
    have e : -80*p^2*r/9 + 55*p^2/2 - 55*p/2 + 17*r/9 + 199/36 = (395+1312*(r-2)+743*(r-2)^2+68*(r-2)^3)/(36*(1+r)^2) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have B := quad_segment (a := 10*p^2 - 10*p - 1) (b := -80*p^2*r/9 + 35/4) (d := 35*p^2/2 - 35*p/2 + 17*r/9 - 20/9)
    (by linarith only [aa]) (by linarith only [bb]) (by linarith only [cc]) hy hu
  unfold cutoff
  linarith only [B]

set_option maxHeartbeats 800000 in
lemma numeric_left (h : Band p r) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (10/3-10*p)*y^2+y/12+13/3-35*p/2+cutoff r := by
  have P := h.r0
  have X : 0 ≤ r-2 := by linarith [h.r2]
  have aa : 0 ≤ 10/3 - 10*p := by
    have e : 10/3 - 10*p = (10*(r-2))/(3*(1+r)) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have cc : 0 ≤ -35*p/2 + 17*r/9 + 19/9 := by
    have e : -35*p/2 + 17*r/9 + 19/9 = (3+208*(r-2)+34*(r-2)^2)/(18*(1+r)) := by
      rw [h.recip]
      field_simp
      ring
    rw [e]
    positivity
  have B := add_nonneg (mul_nonneg aa (sq_nonneg y)) (add_nonneg hy cc)
  unfold cutoff
  linarith only [B,hy,cc, mul_nonneg aa (sq_nonneg y)]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

variable {p r a b c : ℝ}

/-- Average over the three leading bits, applied to the uncentered head mass. -/
noncomputable def mix (p a b c : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1-p)^3*f 0 + p*(1-p)^2*(f a+f b+f c) +
    p^2*(1-p)*(f (a+b)+f (a+c)+f (b+c)) + p^3*f (a+b+c)

lemma mix_const (p a b c u : ℝ) : mix p a b c (fun _ => u) = u := by unfold mix; ring

lemma mix_add (p a b c : ℝ) (f g : ℝ → ℝ) :
    mix p a b c (fun x => f x + g x) = mix p a b c f + mix p a b c g := by
  unfold mix; ring

lemma mix_sub (p a b c : ℝ) (f g : ℝ → ℝ) :
    mix p a b c (fun x => f x - g x) = mix p a b c f - mix p a b c g := by
  unfold mix; ring

lemma mix_smul (p a b c t : ℝ) (f : ℝ → ℝ) :
    mix p a b c (fun x => t * f x) = t * mix p a b c f := by unfold mix; ring

lemma mix_mean (h : Head p r a b c) : mix p a b c (fun x => x) = 1 := by
  unfold mix
  linarith only [h.mean]

lemma mix_le (h : Head p r a b c) {f g : ℝ → ℝ}
    (H : ∀ x, 0 ≤ x → x ≤ 1+r → f x ≤ g x) :
    mix p a b c f ≤ mix p a b c g := by
  have P := h.band.p0
  have Q := h.band.q0
  have U := h.total
  have A := h.a0
  have B := h.b0
  have C := h.c0
  unfold mix
  gcongr <;> apply H <;> linarith

noncomputable def passes (y x : ℝ) : ℝ := if 1 < y+x then 1 else 0

noncomputable def lead (p a b c y : ℝ) : ℝ := mix p a b c (passes y) - p

noncomputable def hinge (p c y x : ℝ) : ℝ := max (y+x-1-(1-p)*c) 0

noncomputable def primitive (p a b c y : ℝ) : ℝ := mix p a b c (hinge p c y) - p*y

lemma passes_hi {y x : ℝ} (h : 1 < y+x) : passes y x = 1 := if_pos h
lemma passes_lo {y x : ℝ} (h : y+x ≤ 1) : passes y x = 0 := if_neg (not_lt.mpr h)
lemma passes_pos (y x : ℝ) : 0 ≤ passes y x := by unfold passes; split <;> norm_num

lemma hinge_ge (p c y x : ℝ) : y+x-1-(1-p)*c ≤ hinge p c y x := le_max_left _ _
lemma hinge_pos (p c y x : ℝ) : 0 ≤ hinge p c y x := le_max_right _ _

lemma mix_empty (h : Head p r a b c) {y : ℝ} (hy : 1 < y) : lead p a b c y = 1-p := by
  have A := h.a0
  have B := h.b0
  have C := h.c0
  unfold lead mix
  rw [passes_hi (show 1 < y+0 by linarith),passes_hi (show 1 < y+a by linarith),
    passes_hi (show 1 < y+b by linarith),passes_hi (show 1 < y+c by linarith),
    passes_hi (show 1 < y+(a+b) by linarith),passes_hi (show 1 < y+(a+c) by linarith),
    passes_hi (show 1 < y+(b+c) by linarith),passes_hi (show 1 < y+(a+b+c) by linarith)]
  ring

lemma lead_pos (h : Head p r a b c) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    lead p a b c y = p*(1-p)*(p+(1-p)*(passes y b+passes y c)) := by
  have A := h.a1
  have B := h.b0
  have C := h.c0
  have H := h.bc1
  unfold lead mix
  rw [passes_lo (show y+0 ≤ 1 by linarith),passes_hi (show 1 < y+a by linarith),
    passes_hi (show 1 < y+(a+b) by linarith),passes_hi (show 1 < y+(a+c) by linarith),
    passes_hi (show 1 < y+(b+c) by linarith),passes_hi (show 1 < y+(a+b+c) by linarith)]
  ring

lemma win_first (h : Head p r a b c) {y : ℝ} (hy : 1 < y+a) : 0 ≤ lead p a b c y := by
  have P := h.band.p0
  have Q := h.band.q0
  have B := h.b0
  have C := h.c0
  unfold lead mix
  rw [passes_hi hy, passes_hi (show 1 < y+(a+b) by linarith),
    passes_hi (show 1 < y+(a+c) by linarith), passes_hi (show 1 < y+(a+b+c) by linarith)]
  have l := mul_nonneg (pow_nonneg Q.le 3) (passes_pos y 0)
  have m := mul_nonneg (mul_nonneg P.le (sq_nonneg (1-p))) (add_nonneg (passes_pos y b) (passes_pos y c))
  have n := mul_nonneg (mul_nonneg (sq_nonneg p) Q.le) (passes_pos y (b+c))
  linarith only [l,m,n]

lemma all_pairs (h : Head p r a b c) {y : ℝ} (hy : 1 < y+(b+c)) :
    -(p*(1-p)*(1-2*p)) ≤ lead p a b c y := by
  have P := h.band.p0
  have Q := h.band.q0
  have A := h.a0
  have ab := h.ab
  have bc := h.bc
  unfold lead mix
  rw [passes_hi hy, passes_hi (show 1 < y+(a+b) by linarith),
    passes_hi (show 1 < y+(a+c) by linarith), passes_hi (show 1 < y+(a+b+c) by linarith)]
  have l := mul_nonneg (pow_nonneg Q.le 3) (passes_pos y 0)
  have m := mul_nonneg (mul_nonneg P.le (sq_nonneg (1-p)))
    (add_nonneg (add_nonneg (passes_pos y a) (passes_pos y b)) (passes_pos y c))
  linarith only [l,m]

lemma first_pair (h : Head p r a b c) {y : ℝ} (hy : 1 < y+(a+b)) :
    p^2 ≤ mix p a b c (passes y) := by
  have P := h.band.p0
  have Q := h.band.q0
  have C := h.c0
  unfold mix
  rw [passes_hi hy,passes_hi (show 1 < y+(a+b+c) by linarith)]
  have l := mul_nonneg (pow_nonneg Q.le 3) (passes_pos y 0)
  have m := mul_nonneg (mul_nonneg P.le (sq_nonneg (1-p)))
    (add_nonneg (add_nonneg (passes_pos y a) (passes_pos y b)) (passes_pos y c))
  have n := mul_nonneg (mul_nonneg (sq_nonneg p) Q.le)
    (add_nonneg (passes_pos y (a+c)) (passes_pos y (b+c)))
  linarith only [l,m,n]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

variable {p r a b c : ℝ}

lemma right_hinge {d t u : ℝ} (h : Band p r) (hd : 0 ≤ d)
    (ht : t+(1-p)*d ≤ u) (x : ℝ) :
    max (x+d-u) 0 - max (x-u) 0 ≤
      d*((1-p)*(if t < x then 1 else 0)+p*(if t < x+d then 1 else 0)) := by
  by_cases k : t < x
  · rw [if_pos k, if_pos (show t < x+d by linarith)]
    linarith only [pos_lip (x := x) hd u]
  rw [if_neg k]
  split
  · rw [mul_zero,zero_add,mul_one]
    apply sub_le_iff_le_add.mpr
    apply max_le <;> linarith only [k,ht,le_max_right (x-u) 0,mul_nonneg hd h.p0.le]
  · have s := mul_nonneg h.q0.le hd
    rw [max_eq_right (show x+d-u ≤ 0 by linarith),max_eq_right (show x-u ≤ 0 by linarith)]
    simp

lemma left_hinge {d t u : ℝ} (h : Band p r) (hd : 0 ≤ d)
    (ht : u+(1-p)*d ≤ t) (x : ℝ) :
    d*((1-p)*(if x ≤ -t then 1 else 0)+p*(if x+d ≤ -t then 1 else 0)) ≤
      max (-x-u) 0 - max (-(x+d)-u) 0 := by
  have s := mul_nonneg h.q0.le hd
  by_cases k : x ≤ -t
  · rw [if_pos k, max_eq_left (show 0 ≤ -x-u by linarith)]
    split
    · rw [max_eq_left (show 0 ≤ -(x+d)-u by linarith)]
      exact le_of_eq (by ring)
    rw [le_sub_iff_add_le, add_max]
    apply max_le <;> linarith only [ht,k,mul_nonneg h.p0.le hd]
  rw [if_neg k, if_neg (show ¬ x+d ≤ -t by linarith)]
  simp only [mul_zero,add_zero,sub_nonneg]
  exact max_le_max (by linarith) le_rfl

lemma primitive_slope (h : Head p r a b c) {d : ℝ} (hd : 0 ≤ d) (hc : d ≤ c) (x : ℝ) :
    primitive p a b c (x+d) - primitive p a b c x ≤
      d*((1-p)*lead p a b c x + p*lead p a b c (x+d)) := by
  have K : mix p a b c (fun t => hinge p c (x+d) t - hinge p c x t) ≤
      mix p a b c (fun t => d*((1-p)*passes x t + p*passes (x+d) t)) := by
    apply mix_le h
    intro t _ _
    have E := right_hinge (t := 1-t) (u := 1-t+(1-p)*c) h.band hd
      (add_le_add_right (mul_le_mul_of_nonneg_left hc h.band.q0.le) _) x
    unfold hinge passes
    rw [show x+d+t-1-(1-p)*c = x+d-(1-t+(1-p)*c) by ring,
      show x+t-1-(1-p)*c = x-(1-t+(1-p)*c) by ring]
    simpa only [sub_lt_iff_lt_add] using E
  rw [mix_sub,mix_smul,mix_add,mix_smul,mix_smul] at K
  unfold primitive lead
  linarith only [K]

lemma primitive_jensen (h : Head p r a b c) (y : ℝ) :
    (1-p)*y-(1-p)*c ≤ primitive p a b c y := by
  have M : mix p a b c (fun x => y+x-1-(1-p)*c) ≤ mix p a b c (hinge p c y) :=
    mix_le h (fun x _ _ => hinge_ge p c y x)
  rw [mix_sub,mix_sub,mix_add,mix_const,mix_mean h,mix_const,mix_const] at M
  unfold primitive
  linarith only [M]

lemma primitive_nonempty (h : Head p r a b c) (y : ℝ) :
    (1-p)*y-r/3+(1-p)^3*(1-y+r/3) ≤ primitive p a b c y := by
  have P := h.band.p0
  have Q := h.band.q0
  have K : (1-p)*y-(1-p)*c+(1-p)^3*(1-y+(1-p)*c) ≤ primitive p a b c y := by
    have e : mix p a b c (fun x => y+x-1-(1-p)*c) = y-(1-p)*c := by
      rw [mix_sub,mix_sub,mix_add,mix_const,mix_mean h,mix_const,mix_const]
      ring
    have u := mul_le_mul_of_nonneg_left (hinge_ge p c y (a+b+c)) (pow_nonneg P.le 3)
    have v := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (hinge_ge p c y a) (hinge_ge p c y b)) (hinge_ge p c y c))
        (mul_nonneg P.le (sq_nonneg (1-p)))
    have w := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (hinge_ge p c y (a+b)) (hinge_ge p c y (a+c))) (hinge_ge p c y (b+c)))
        (mul_nonneg (sq_nonneg p) Q.le)
    have z := mul_nonneg (pow_nonneg Q.le 3) (hinge_pos p c y 0)
    unfold primitive
    unfold mix at e ⊢
    linarith only [u,v,w,z,e]
  have z : 0 ≤ 1-(1-p)^3 := sub_nonneg.mpr (pow_le_one₀ Q.le (by linarith))
  linarith only [K,mul_nonneg z (sub_nonneg.mpr h.shift_upper)]

lemma primitive_first (h : Head p r a b c) (y : ℝ) :
    p*(1-p)*(a-c) ≤ primitive p a b c y := by
  have P := h.band.p0
  have Q := h.band.q0
  have u := mul_le_mul_of_nonneg_left (hinge_ge p c y (a+b+c)) (pow_nonneg P.le 3)
  have v := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hinge_ge p c y a) (hinge_pos p c y b)) (hinge_pos p c y c))
      (mul_nonneg P.le (sq_nonneg (1-p)))
  have w := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hinge_ge p c y (a+b)) (hinge_ge p c y (a+c))) (hinge_pos p c y (b+c)))
      (mul_nonneg (sq_nonneg p) Q.le)
  have z := mul_nonneg (pow_nonneg Q.le 3) (hinge_pos p c y 0)
  unfold primitive mix
  linarith only [u,v,w,z,congrArg (fun x => p*x) h.mean]

lemma primitive_near (h : Head p r a b c) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    primitive p a b c (-z) ≤ 1-p := by
  have B : mix p a b c (hinge p c (-z)) ≤ mix p a b c (fun x => (1-p*(1+z))*x) := by
    apply mix_le h
    intro x hx hu'
    have N : 0 ≤ 1-p*(1+z) := by nlinarith only [h.band.upper,hu,h.band.p0,hz]
    apply max_le
    · have a1 := mul_le_mul_of_nonneg_left hu' (mul_nonneg h.band.p0.le (show 0 ≤ 1+z by linarith))
      linarith only [a1,h.band.odds,congrArg (fun t => z*t) h.band.odds,mul_pos h.band.q0 h.c0]
    · exact mul_nonneg N hx
  rw [mix_smul,mix_mean h] at B
  unfold primitive
  linarith only [B]

lemma primitive_mid (h : Head p r a b c) {z : ℝ} (hu : z ≤ 1) :
    mix p a b c (hinge p c (-z)) ≤ (8*r/9-z)*mix p a b c (passes (-z)) := by
  rw [← mix_smul]
  apply mix_le h
  intro x _ hx
  unfold passes hinge
  split
  · rw [mul_one]
    apply max_le <;> linarith only [hu,hx,h.shift_lower,h.band.r2]
  · rw [mul_zero]
    apply max_le <;> linarith [mul_pos h.band.q0 h.c0]

lemma primitive_far (h : Head p r a b c) {z : ℝ} (hz : 0 ≤ z) :
    10*z*mix p a b c (hinge p c (-z)) ≤ 35/2*mix p a b c (passes (-z)) := by
  rw [← mix_smul,← mix_smul]
  apply mix_le h
  intro x _ hx
  unfold passes hinge
  split
  · rw [mul_one]
    rcases le_total (-z+x-1-(1-p)*c) 0 with k|k
    · rw [max_eq_right k]; norm_num
    rw [max_eq_left k]
    have B : -z+x-1-(1-p)*c ≤ 21/8-z := by linarith only [hx,h.shift_gap]
    linarith only [mul_le_mul_of_nonneg_left B hz,sq_nonneg (z-21/16)]
  · rw [mul_zero,max_eq_right (show -z+x-1-(1-p)*c ≤ 0 by linarith [mul_pos h.band.q0 h.c0])]
    simp

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

variable {p r a b c : ℝ}

/-- The large variance certificate for the score after three bits. -/
noncomputable def surplus (p r a b c y : ℝ) :=
  10*(y*primitive p a b c y) + 35/2*lead p a b c y -
    13/3*(posSq (-1+y)-posSq (-1-y)) - 35/4*y - y^2 + cutoff r

lemma high_right (h : Head p r a b c) {y : ℝ} (hy : 1 < y) : 0 ≤ surplus p r a b c y := by
  unfold surplus posSq
  rw [mix_empty h hy, max_eq_left (show 0 ≤ -1+y by linarith),
    max_eq_right (show -1-y ≤ 0 by linarith)]
  have K : (1-p)*y - r/3 ≤ primitive p a b c y := by
    linarith only [primitive_jensen h y,h.shift_upper]
  linarith only [numeric_right h.band y, mul_le_mul_of_nonneg_left K (show 0 ≤ y by linarith)]

lemma high_pos (h : Head p r a b c) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    0 ≤ surplus p r a b c y := by
  unfold surplus posSq
  rw [lead_pos h hy hu, max_eq_right (show -1+y ≤ 0 by linarith),
    max_eq_right (show -1-y ≤ 0 by linarith)]
  rcases lt_or_ge 1 (y+c) with hx|hx
  · rw [passes_hi hx,passes_hi (show 1 < y+b by linarith [h.bc])]
    linarith only [numeric_three h.band hu, mul_le_mul_of_nonneg_left (primitive_nonempty h y) hy.le]
  rw [passes_lo hx]
  rcases lt_or_ge 1 (y+b) with hb|hb
  · rw [passes_hi hb]
    have K : (1-p)*(2*y-1) ≤ primitive p a b c y := by
      linarith only [primitive_jensen h y,
        mul_le_mul_of_nonneg_left hx h.band.q0.le]
    linarith only [numeric_two h.band y,mul_le_mul_of_nonneg_left K hy.le]
  rw [passes_lo hb]
  have H : 3*y ≤ a-c := by linarith only [hb,h.total,h.band.r2,h.bc]
  have K : 3*p*(1-p)*y ≤ primitive p a b c y := by
    linarith only [primitive_first h y,
      mul_le_mul_of_nonneg_left H (mul_nonneg h.band.p0.le h.band.q0.le)]
  linarith only [numeric_one h.band (show y ≤ 2/5 by linarith [h.b_low]),
    mul_le_mul_of_nonneg_left K hy.le]

lemma high_near (h : Head p r a b c) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1/2) :
    0 ≤ surplus p r a b c (-z) := by
  unfold surplus posSq
  rw [max_eq_right (show -1+-z ≤ 0 by linarith),max_eq_right (show -1- -z ≤ 0 by linarith)]
  have H : -(p*(1-p)*(1-2*p)) ≤ lead p a b c (-z) := by
    rcases lt_or_ge 1 (-z+a) with ha|ha
    · exact le_trans (neg_nonpos.mpr (mul_nonneg (mul_nonneg h.band.p0.le h.band.q0.le)
        (by linarith [h.band.upper]))) (win_first h ha)
    exact all_pairs h (by linarith only [hu,ha,h.band.r2,h.total])
  linarith only [numeric_near h.band hz (show z ≤ 1 by linarith), H,
    mul_le_mul_of_nonneg_left (primitive_near h hz hu.le) hz]

lemma high_middle (h : Head p r a b c) {z : ℝ} (hz : 1/2 ≤ z) (hu : z < 1) :
    0 ≤ surplus p r a b c (-z) := by
  unfold surplus posSq
  rw [max_eq_right (show -1+-z ≤ 0 by linarith),max_eq_right (show -1- -z ≤ 0 by linarith)]
  have M := first_pair h (y := -z) (by linarith only [hu,h.total,h.c_high,h.band.r2])
  have z0 : 0 ≤ z := by linarith
  have K : 0 ≤ 35/2-10*z*(8*r/9-z) := by
    linarith only [mul_le_mul_of_nonneg_left h.band.r3 z0,
      mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 5/3-z by linarith)]
  unfold primitive lead
  linarith only [numeric_middle h.band hz hu.le,mul_le_mul_of_nonneg_left M K,
    mul_le_mul_of_nonneg_left (primitive_mid h hu.le) z0]

lemma high_left (h : Head p r a b c) {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ surplus p r a b c (-z) := by
  have z0 : 0 ≤ z := by linarith
  unfold surplus posSq primitive lead
  rw [max_eq_right (show -1+-z ≤ 0 by linarith),max_eq_left (show 0 ≤ -1- -z by linarith)]
  linarith only [numeric_left h.band z0,primitive_far h z0]

lemma high_pointwise (h : Head p r a b c) (y : ℝ) : 0 ≤ surplus p r a b c y := by
  rcases lt_or_ge 1 y with h1|h1
  · exact high_right h h1
  rcases lt_or_ge 0 y with h0|h0
  · exact high_pos h h0 h1
  rw [← neg_neg y]
  rcases lt_or_ge (-y) (1/2) with hn|hn
  · exact high_near h (by linarith) hn
  rcases lt_or_ge (-y) 1 with hm|hm
  · exact high_middle h hn hm
  exact high_left h hm

lemma avg_zero {m : ℕ} (h : Band p r) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    avg p w (fun z => z) = 0 := by
  have K (a : ℝ) := secant h.p0.le h.p1.le w hw (fun _ => 0) (fun _ => a) (by simp) 0
  have L := K 1
  have R := K (-1)
  simp only [avg_const, mul_zero, mul_one] at L
  simp only [avg_const,mul_zero,show ∀ z : ℝ, z*(-1) = (-1)*z by intro; ring] at R
  rw [avg_smul p w (-1) (fun z => z)] at R
  linarith only [L,R]

theorem high_variance {m : ℕ} (h : Head p r a b c) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, w i ≤ c) (hv : cutoff r ≤ variance p w) : 0 ≤ avg p w (lead p a b c) := by
  have P := h.band.p0
  have Q := h.band.q0
  have H := secant P.le h.band.p1.le w hw (lead p a b c) (primitive p a b c)
    (fun i => primitive_slope h (hw i) (hc i)) 0
  simp only [zero_add] at H
  have B : avg p w (fun _ => 0) ≤ avg p w (surplus p r a b c) :=
    avg_le P.le h.band.p1.le w (high_pointwise h)
  unfold surplus at B
  rw [avg_const,avg_add,avg_sub,avg_sub,avg_sub,avg_add,avg_smul,avg_smul,avg_smul,
    avg_sub,avg_smul,avg_zero h.band w hw,second_moment P.le h.band.p1.le w hw,avg_const] at B
  have R := reflect_sq P.le (by linarith [h.band.upper]) w hw (-1)
  have vn : 0 ≤ variance p w := by unfold variance; positivity
  apply nonneg_of_mul_nonneg_right _ (show 0 < 10*variance p w + 35/2 by positivity)
  linarith only [H,B,R,hv]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

noncomputable def slope (p b : ℝ) : ℝ :=
  if 1-p ≤ b then 1 else p/(1-b)

noncomputable def rebate (p r c : ℝ) : ℝ := min p (c/r)

variable {p r a b c : ℝ}

lemma rebate_pos (h : Head p r a b c) : 0 ≤ rebate p r c :=
  le_min h.band.p0.le (div_nonneg h.c0.le h.band.r0.le)

lemma rebate_p (h : Band p r) (c : ℝ) : r * rebate p r c ≤ 1-p := by
  rw [← h.odds]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) h.r0.le

lemma rebate_c (h : Band p r) (c : ℝ) : r * rebate p r c ≤ c := by
  rw [mul_comm,← le_div_iff₀ h.r0]
  exact min_le_right _ _

lemma slope_value (h : Head p r a b c) :
    5/6 ≤ slope p b ∧ slope p b ≤ 1 ∧ slope p b * (1-b) ≤ p := by
  unfold slope
  split
  · exact ⟨by norm_num,le_rfl,by linarith⟩
  next hb =>
    have H : 0 < 1-b := by linarith [h.band.p0]
    refine ⟨(le_div_iff₀ H).mpr ?_, (div_le_iff₀ H).mpr (by linarith),
      (div_mul_cancel₀ _ H.ne').le⟩
    apply le_of_mul_le_mul_right _ (show 0 < r+1 by linarith [h.band.r2])
    have e := mul_le_mul_of_nonneg_right h.b_min (show 0 ≤ r+1 by linarith [h.band.r2])
    have f := mul_nonneg (show 0 ≤ r-1 by linarith [h.band.r2])
      (show 0 ≤ r-2 by linarith [h.band.r2])
    linarith only [e,f,h.band.odds]

lemma slope_nonneg (h : Head p r a b c) : 0 ≤ slope p b :=
  le_trans (by norm_num) (slope_value h).1

lemma slope_short (h : Head p r a b c) (hb : b < 1-p) :
    1-p ≤ slope p b * (a-1) ∧ 7/6 ≤ slope p b * (r-b) := by
  have H : 0 < 1-b := by linarith [h.band.p0]
  have e := mul_nonneg (sub_nonneg.mpr h.band.r2.le) h.b0.le
  unfold slope
  rw [if_neg (not_le.mpr hb),div_mul_eq_mul_div,div_mul_eq_mul_div]
  constructor
  · apply (le_div_iff₀ H).mpr
    have d : r*(1-b) ≤ a-1 := by linarith only [e,h.total,h.bc]
    have f : p*r*(1-b) = (1-p)*(1-b) := by rw [mul_comm p,h.band.odds]
    linarith only [f,mul_le_mul_of_nonneg_left d h.band.p0.le]
  · apply (le_div_iff₀ H).mpr
    have q : 1/15 ≤ (1-p)*b-p := by
      linarith only [h.band.upper,mul_le_mul_of_nonneg_left h.b_low h.band.q0.le]
    linarith only [q,h.b_low,h.band.odds]

lemma slope_zero_loss (h : Head p r a b c) :
    1-2*p ≤ slope p b * (a-1) + rebate p r c := by
  rcases lt_or_ge b (1-p) with hb|hb
  · linarith only [(slope_short h hb).1,rebate_pos h,h.band.p0]
  rw [slope,if_pos hb,one_mul,rebate,← min_add_add_left,le_min_iff]
  constructor
  · have K : (r-2)/(r+1) = 1-3*p := by
      apply (div_eq_iff (by linarith [h.band.r2] : r+1 ≠ 0)).mpr
      linarith only [h.band.odds]
    have J : (r-2)/(r+1) ≤ (r-2)/3 :=
      div_le_div_of_nonneg_left (by linarith [h.band.r2]) (by norm_num) (by linarith [h.band.r2])
    linarith only [h.total,h.ab,h.bc,K,J]
  · by_cases k : c ≤ 1
    · have C : (2-r)*c ≥ (2-r)*1 := mul_le_mul_of_nonpos_left k (by linarith [h.band.r2])
      have L : 1/2 ≤ a-1+c/r := by
        rw [← sub_le_iff_le_add',le_div_iff₀ h.band.r0]
        have R := mul_nonneg (show 0 ≤ r-1 by linarith [h.band.r2])
          (show 0 ≤ r-2 by linarith [h.band.r2])
        linarith only [C,R,mul_le_mul_of_nonneg_right
          (show r-1-c ≤ 2*(a-1) by linarith only [h.ab,h.total]) h.band.r0.le]
      linarith only [L,h.band.lower]
    · have H : p ≤ c/r := (le_div_iff₀ h.band.r0).mpr (by linarith [h.band.odds,h.band.p0])
      have K := mul_nonneg (show 0 ≤ r-2 by linarith [h.band.r2])
        (show 0 ≤ 1-3*p by linarith [h.band.upper])
      linarith only [H,h.band.odds,h.total,h.ab,h.bc,K]

lemma slope_one_loss (h : Head p r a b c) {z : ℝ} (ha : a-1 ≤ z) (hu : r-a ≤ z) :
    1-p ≤ slope p b * z + rebate p r c := by
  rcases lt_or_ge b (1-p) with hb|hb
  · exact le_add_of_le_of_nonneg (le_trans (slope_short h hb).1
      (mul_le_mul_of_nonneg_left ha (slope_nonneg h))) (rebate_pos h)
  rw [slope,if_pos hb,one_mul,rebate,← min_add_add_left,le_min_iff]
  have zmin : (r-1)/2 ≤ z := by linarith only [ha,hu]
  constructor
  · have G : 1-2*p = p*(r-1) := by linarith only [h.band.odds]
    linarith only [zmin,G,mul_nonneg (show 0 ≤ 1/2-p by linarith [h.band.upper])
      (show 0 ≤ r-1 by linarith [h.band.r2])]
  · have G : 1-p ≤ (r-1)/2+1/(3*r) := by
      rw [← sub_le_iff_le_add',le_div_iff₀ (by have := h.band.r0; positivity)]
      apply le_of_mul_le_mul_right _ (show 0 < r+1 by linarith [h.band.r2])
      have Z : 0 ≤ (r-2)*(3*r^2-1) :=
        mul_nonneg (by linarith [h.band.r2]) (by nlinarith [h.band.r2])
      linarith only [Z,congrArg (fun t => r*t) h.band.odds]
    have H : 1/(3*r) ≤ c/r := by
      rw [show 1/(3*r) = (1/3)/r by have := h.band.r0; field_simp]
      exact div_le_div_of_nonneg_right h.c_low h.band.r0.le
    linarith only [G,zmin,H]

lemma slope_two_loss (h : Head p r a b c) :
    1 ≤ slope p b * (r-b) + rebate p r c := by
  rcases lt_or_ge b (1-p) with hb|hb
  · linarith only [(slope_short h hb).2,rebate_pos h]
  rw [slope,if_pos hb,one_mul,rebate,← min_add_add_left,le_min_iff]
  have G : b/6 ≤ c/r := (le_div_iff₀ h.band.r0).mpr (by
    linarith only [h.half,mul_le_mul_of_nonneg_left h.band.r3 h.b0.le])
  constructor <;> linarith only [G,h.b_high,h.band.r2,h.band.lower]

lemma slope_three_loss (h : Head p r a b c) :
    1+p ≤ slope p b * (r-c) + rebate p r c := by
  rw [rebate,← min_add_add_left,le_min_iff]
  rcases lt_or_ge b (1-p) with hb|hb
  · have J := (slope_short h hb).2
    have B := (slope_value h).1
    have e := mul_le_mul_of_nonneg_left h.bc (slope_nonneg h)
    have L : b/3 ≤ c/r + slope p b*(b-c) := by
      have c3 : c/3 ≤ c/r := div_le_div_of_nonneg_left h.c0.le h.band.r0 h.band.r3
      linarith only [c3,h.bc,mul_le_mul_of_nonneg_right B (sub_nonneg.mpr h.bc)]
    constructor <;> linarith only [e,J,L,h.b_low,h.band.upper]
  rw [slope,if_pos hb,one_mul]
  have c3 : c/3 ≤ c/r := div_le_div_of_nonneg_left h.c0.le h.band.r0 h.band.r3
  constructor <;> linarith only [h.c_high,h.band.r2,h.band.upper,c3]

lemma slope_all_loss (h : Head p r a b c) : 1 ≤ (1-p) * (slope p b * r) := by
  have A : 5/3 ≤ slope p b * r := by
    linarith only [mul_le_mul_of_nonneg_right (slope_value h).1 h.band.r0.le,h.band.r2]
  linarith only [mul_le_mul_of_nonneg_left A h.band.q0.le,h.band.upper]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

variable {p r a b c : ℝ}

noncomputable def clipped (p y : ℝ) : ℝ := if 1 < y then capValue p else y

lemma clip_pointwise (h : Head p r a b c) (y : ℝ) :
    (2*capValue p-1-(1-p)*c)*(y-clipped p y) + cutoff r*(if 1 < y then 1 else 0)
      ≤ y * max (y-(1+(1-p)*c)) 0 := by
  have P := cap_gap h.band
  have hp : 0 < capValue p := by linarith only [P,h.band.r0]
  have hc := h.shift_upper
  unfold clipped
  split
  next hy =>
    have L := mul_le_mul_of_nonneg_left (le_max_left (y-(1+(1-p)*c)) 0)
      (show 0 ≤ y by linarith)
    linarith only [cutoff_le h.band,mul_le_mul_of_nonneg_left hc hp.le,
      sq_nonneg (y-capValue p),L]
  next hy =>
    rw [max_eq_right (show y-(1+(1-p)*c) ≤ 0 by linarith [mul_pos h.band.q0 h.c0])]
    simp

lemma clip_mean {m : ℕ} (h : Head p r a b c) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, w i ≤ c) (hv : variance p w ≤ cutoff r) :
    0 ≤ avg p w (clipped p) := by
  have P := h.band.p0
  have Q := h.band.q0
  have S := secant P.le h.band.p1.le w hw
    (fun z => if 1 < z then (1:ℝ) else 0) (fun z => max (z-(1+(1-p)*c)) 0)
    (fun i => right_hinge h.band (hw i) (add_le_add_right
      (mul_le_mul_of_nonneg_left (hc i) Q.le) _)) 0
  simp only [zero_add] at S
  have T := avg_le P.le h.band.p1.le w (clip_pointwise h)
  rw [avg_add,avg_smul,avg_sub,avg_zero h.band w hw,avg_smul] at T
  have M : avg p w (fun _ => 0) ≤ avg p w (fun z => if 1 < z then 1 else 0) := by
    apply avg_le P.le h.band.p1.le w
    intro x; split <;> norm_num
  rw [avg_const] at M
  have hp : 0 < 2*capValue p-1-(1-p)*c := by
    linarith only [h.shift_upper,h.band.r0,cap_gap h.band]
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [S,T,mul_le_mul_of_nonneg_right hv M]

/-- Comparison obtained by adding a bit of weight x/q to a smaller family. -/
noncomputable def balance (r x y : ℝ) : ℝ :=
  r*(if x/r < y then 1 else 0) - (if y ≤ -x then 1 else 0)

noncomputable def strictWin (z : ℝ) : ℝ := if 0 < z then 1 else 0

def comparison {m : ℕ} (p r : ℝ) (w : Fin m → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → 0 ≤ avg p w (balance r x)

lemma compare_tail {m : ℕ} (h : Band p r) (w : Fin m → ℝ)
    (ih : ∀ t : ℝ, 0 < t → p ≤ avg p (Fin.cons t w) strictWin) :
    comparison p r w := by
  intro x hx
  have Q := h.q0
  have H := ih (x/(1-p)) (div_pos hx Q)
  unfold strictWin at H
  rw [split_score] at H
  have e : score p (x/(1-p)) = fun y => p * balance r x y := by
    have r0 := h.r0
    have u : p*(x/(1-p)) = x/r := by
      field_simp
      linarith only [h.odds]
    ext y
    unfold score balance
    rw [u,mul_div_cancel₀ _ Q.ne',mul_sub,← mul_assoc p r,mul_comm p r,h.odds]
  rw [e,avg_smul] at H
  exact nonneg_of_mul_nonneg_right (by linarith only [H]) h.p0

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

variable {p r a b c : ℝ}

/-- The score after the three leading bits, on the positive half-line. -/
lemma low_pos (h : Head p r a b c) {y : ℝ} (hy : 0 < y) :
    p*(1-p)*(slope p b * clipped p y + rebate p r c * balance r (a-1) y)
      ≤ lead p a b c y := by
  have P := h.band.p0
  have Q := h.band.q0
  have L := slope_nonneg h
  have U := (slope_value h).2.1
  have B : balance r (a-1) y ≤ r := by
    unfold balance
    split_ifs <;> linarith [h.band.r0]
  have K : rebate p r c * balance r (a-1) y ≤ r * rebate p r c := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right B (rebate_pos h)
  rcases lt_or_ge 1 y with h1|h1
  · rw [mix_empty h h1,clipped,if_pos h1]
    have T : 0 < capValue p := by linarith [cap_gap h.band,h.band.r0]
    have up : slope p b * capValue p + rebate p r c * balance r (a-1) y ≤ capValue p + (1-p) :=
      add_le_add (by simpa using mul_le_mul_of_nonneg_right U T.le) (K.trans (rebate_p h.band c))
    apply le_trans (mul_le_mul_of_nonneg_left up (mul_nonneg P.le Q.le))
    unfold capValue
    exact le_of_eq (by field_simp; ring)
  rw [clipped,if_neg (not_lt.mpr h1),lead_pos h hy h1]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg P.le Q.le)
  have yl := mul_le_mul_of_nonneg_right U hy.le
  rcases le_or_gt (y+b) 1 with hb|hb
  · rw [passes_lo hb,passes_lo (show y+c ≤ 1 by linarith [h.bc])]
    have hc : y ≤ (a-1)/r := by
      apply (le_div_iff₀ h.band.r0).mpr
      linarith only [mul_le_mul_of_nonneg_right hb h.band.r0.le,h.total,h.bc,
        mul_nonneg (sub_nonneg.mpr h.band.r2.le) h.b0.le]
    rw [balance,if_neg (not_lt.mpr hc),if_neg (show ¬ y ≤ -(a-1) by linarith [h.a1])]
    linarith only [(slope_value h).2.2,mul_le_mul_of_nonneg_left
      (show y ≤ 1-b by linarith only [hb]) L]
  rw [passes_hi hb]
  rcases le_or_gt (y+c) 1 with hc|hc
  · rw [passes_lo hc]
    linarith only [K,rebate_c h.band c,yl,hc]
  rw [passes_hi hc]
  linarith only [K,rebate_p h.band c,yl,h1]

lemma lead_neg (h : Head p r a b c) {z : ℝ} (ha : a-1 ≤ z) (hu : z < r) :
    lead p a b c (-z) =
      p*(1-p)*(-(1-2*p)-p*((if r-a ≤ z then 1 else 0)+
        (if r-b ≤ z then 1 else 0)+(if r-c ≤ z then 1 else 0))) := by
  have ab := h.ab
  have bc := h.bc
  have A := h.a1
  have t := h.total
  have E (u v : ℝ) (e : u+v = 1+r) :
      passes (-z) v = 1-(if r-u ≤ z then 1 else 0) := by
    unfold passes
    split_ifs <;> linarith
  unfold lead mix
  rw [passes_lo (show -z+0 ≤ 1 by linarith),passes_lo (show -z+a ≤ 1 by linarith),
    passes_lo (show -z+b ≤ 1 by linarith),passes_lo (show -z+c ≤ 1 by linarith),
    passes_hi (show 1 < -z+(a+b+c) by linarith),
    E c (a+b) (by linarith), E b (a+c) (by linarith), E a (b+c) (by linarith)]
  ring

lemma low_loss (h : Head p r a b c) {z : ℝ} (ha : a-1 ≤ z) (hu : z < r) :
    p*(1-p)*(slope p b * (-z) - rebate p r c) ≤ lead p a b c (-z) := by
  rw [lead_neg h ha hu]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.band.p0.le h.band.q0.le)
  rcases lt_or_ge z (r-a) with hx|hx
  · rw [if_neg (not_le.mpr hx),if_neg (show ¬ r-b ≤ z by linarith [h.ab]),
      if_neg (show ¬ r-c ≤ z by linarith [h.ab,h.bc])]
    linarith only [slope_zero_loss h,mul_le_mul_of_nonneg_left ha (slope_nonneg h)]
  rw [if_pos hx]
  rcases lt_or_ge z (r-b) with hb|hb
  · rw [if_neg (not_le.mpr hb),if_neg (show ¬ r-c ≤ z by linarith [h.bc])]
    linarith only [slope_one_loss h ha hx]
  rw [if_pos hb]
  split
  next hc =>
    linarith only [slope_three_loss h,mul_le_mul_of_nonneg_left hc (slope_nonneg h)]
  · linarith only [slope_two_loss h,mul_le_mul_of_nonneg_left hb (slope_nonneg h)]

lemma low_neg (h : Head p r a b c) {z : ℝ} (hz : 0 ≤ z) :
    p*(1-p)*(slope p b * clipped p (-z) + rebate p r c * balance r (a-1) (-z))
      ≤ lead p a b c (-z) := by
  have P := h.band.p0
  have Q := h.band.q0
  have L := slope_nonneg h
  have ua : 0 ≤ (a-1)/r := div_nonneg (sub_nonneg.mpr h.a1.le) h.band.r0.le
  rw [clipped,if_neg (show ¬ 1 < -z by linarith),
    balance,if_neg (show ¬ (a-1)/r < -z by linarith)]
  rcases lt_or_ge z (a-1) with ha|ha
  · rw [if_neg (show ¬ -z ≤ -(a-1) by linarith),mul_zero,sub_zero,mul_zero,add_zero]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.le Q.le)
      (mul_nonpos_of_nonneg_of_nonpos L (by linarith))) (win_first h (by linarith))
  rw [if_pos (show -z ≤ -(a-1) by linarith),mul_zero,zero_sub,mul_neg_one,← sub_eq_add_neg]
  rcases lt_or_ge z r with hu|hu
  · exact low_loss h ha hu
  have k : 0 ≤ mix p a b c (passes (-z)) := by
    rw [← mix_const p a b c 0]
    apply mix_le h
    intro x _ _
    exact passes_pos _ _
  have J : 1 ≤ (1-p)*(slope p b*z+rebate p r c) := by
    exact le_trans (slope_all_loss h) (mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hu L) (rebate_pos h)) Q.le)
  unfold lead
  linarith only [k,mul_le_mul_of_nonneg_left J P.le]

theorem low_variance {m : ℕ} (h : Head p r a b c) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, w i ≤ c) (hv : variance p w ≤ cutoff r) (ih : comparison p r w) :
    0 ≤ avg p w (lead p a b c) := by
  have M : avg p w (fun y => p*(1-p)*(slope p b * clipped p y +
      rebate p r c * balance r (a-1) y)) ≤ avg p w (lead p a b c) := by
    apply avg_le h.band.p0.le h.band.p1.le
    intro y
    rcases lt_or_ge 0 y with hy|hy
    · exact low_pos h hy
    rw [← neg_neg y]
    exact low_neg h (by linarith)
  rw [avg_smul,avg_add,avg_smul,avg_smul] at M
  exact le_trans (mul_nonneg (mul_nonneg h.band.p0.le h.band.q0.le)
    (add_nonneg (mul_nonneg (slope_nonneg h) (clip_mean h w hw hc hv))
      (mul_nonneg (rebate_pos h) (ih (a-1) (sub_pos.mpr h.a1))))) M

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

variable {p r a b c : ℝ}

/-- The difference between the two middle tails in a two-bit expansion. -/
noncomputable def middle (s v y : ℝ) : ℝ :=
  (if s < y then 1 else 0) - (if y ≤ -v then 1 else 0)

noncomputable def pairTest (u d y : ℝ) :=
  max (y-u) 0 + max (-y-d) 0

lemma pair_pointwise {u d : ℝ} (hu : 0 ≤ u) (hd : 2*u ≤ d) (y : ℝ) :
    posSq (-u+y) - posSq (-u-y) ≤ y * pairTest u d y := by
  unfold posSq pairTest
  rcases le_total 0 y with hy|hy
  · rw [max_eq_right (show -y-d ≤ 0 by linarith),max_eq_right (show -u-y ≤ 0 by linarith)]
    rcases le_total y u with k|k
    · rw [max_eq_right (show -u+y ≤ 0 by linarith),max_eq_right (show y-u ≤ 0 by linarith)]
      simp
    rw [max_eq_left (show 0 ≤ -u+y by linarith),max_eq_left (sub_nonneg.mpr k)]
    linarith only [mul_nonneg hu (sub_nonneg.mpr k)]
  rw [max_eq_right (show -u+y ≤ 0 by linarith),max_eq_right (show y-u ≤ 0 by linarith)]
  rcases le_total (-y) d with k|k
  · rw [max_eq_right (show -y-d ≤ 0 by linarith)]
    linarith only [sq_nonneg (max (-u-y) 0)]
  rw [max_eq_left (show 0 ≤ -u-y by linarith),max_eq_left (sub_nonneg.mpr k)]
  linarith only [sq_nonneg u, mul_le_mul_of_nonpos_left hd hy]

lemma two_tails {m : ℕ} [Nonempty (Fin m)] (h : Band p r)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hc : ∀ i, w i ≤ c)
    {s v : ℝ} (hv : (1-p)*c ≤ v) (hg : 2*s+3*(1-p)*c ≤ v) :
    0 ≤ avg p w (middle s v) := by
  let u := max (s+(1-p)*c) 0
  let d := v-(1-p)*c
  have hu : 0 ≤ u := le_max_right _ _
  have hd : 2*u ≤ d := by
    dsimp [u,d]
    rcases le_total (s+(1-p)*c) 0 with k|k
    · rw [max_eq_right k]; linarith
    rw [max_eq_left k]; linarith
  have h0 := fun i => (hw i).le
  have K : ∀ i x, pairTest u d (x+w i) - pairTest u d x ≤
      w i*((1-p)*middle s v x+p*middle s v (x+w i)) := by
    intro i x
    have H := mul_le_mul_of_nonneg_left (hc i) h.q0.le
    have up := right_hinge (t := s) (u := u) h (h0 i)
      (le_trans (add_le_add_right H _) (le_max_left _ _)) x
    have lo := left_hinge (t := v) (u := d) h (h0 i) (by dsimp [d]; linarith only [H]) x
    unfold middle pairTest
    linarith only [up,lo]
  have S := secant h.p0.le h.p1.le w h0 _ _ K 0
  simp only [zero_add] at S
  have R := reflect_sq h.p0.le (by linarith [h.upper]) w h0 (-u)
  have B := avg_le h.p0.le h.p1.le w (pair_pointwise hu hd)
  rw [avg_sub] at B
  exact nonneg_of_mul_nonneg_right ((le_trans (sub_nonneg.mpr R) B).trans S)
    (variance_pos h.p0 h.p1 w hw)

lemma pair_middle {m : ℕ} [Nonempty (Fin m)] (h : Band p r) (ha : b ≤ a) (hb : 0 < b)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hc : ∀ i, 2*w i ≤ b) :
    0 ≤ avg p w (middle (p*(a+b)-b) (a-p*(a+b))) := by
  apply two_tails (c := b/2) h w hw (fun i => by linarith only [hc i])
  · linarith only [mul_le_mul_of_nonneg_left ha h.q0.le,
      mul_le_mul_of_nonneg_right h.upper.le hb.le]
  · have R : 0 ≤ 1-3*p := by linarith [h.upper]
    linarith only [mul_nonneg R (show 0 ≤ a+b-b/2 by linarith)]

lemma avg_cons {m : ℕ} (p a : ℝ) (w : Fin m → ℝ) (f : ℝ → ℝ) :
    avg p (Fin.cons a w) f =
      avg p w (fun z => (1-p)*f (z-p*a) + p*f (z+(1-p)*a)) := by
  rw [avg_split,avg_add,avg_smul,avg_smul]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma pair_expand {m : ℕ} (p a b : ℝ) (w : Fin m → ℝ) :
    avg p (Fin.cons a (Fin.cons b w)) strictWin =
    p + ((1-p)^2*avg p w (fun y => if p*(a+b) < y then 1 else 0) -
        p^2*avg p w (fun y => if y ≤ -((1-p)*(a+b)) then 1 else 0)) +
      p*(1-p)*avg p w (middle (p*(a+b)-b) (a-p*(a+b))) := by
  have K (s y : ℝ) :
      strictWin (y-s) = (if s < y then 1 else 0) := by simp [strictWin]
  have L (s y : ℝ) :
      strictWin (y+s) = 1-(if y ≤ -s then 1 else 0) := by
    unfold strictWin
    split_ifs <;> linarith
  rw [avg_cons,avg_cons]
  have E (y : ℝ) :
      (1-p)*((1-p)*strictWin (y-p*b-p*a)+p*strictWin (y-p*b+(1-p)*a)) +
        p*((1-p)*strictWin (y+(1-p)*b-p*a)+p*strictWin (y+(1-p)*b+(1-p)*a)) =
        p + ((1-p)^2*(if p*(a+b) < y then 1 else 0) -
          p^2*(if y ≤ -((1-p)*(a+b)) then 1 else 0)) +
        p*(1-p)*middle (p*(a+b)-b) (a-p*(a+b)) y := by
    unfold middle
    rw [show y-p*b-p*a = y-p*(a+b) by ring, K,
      show y-p*b+(1-p)*a = y+(a-p*(a+b)) by ring, L,
      show y+(1-p)*b-p*a = y-(p*(a+b)-b) by ring, K (p*(a+b)-b),
      show y+(1-p)*b+(1-p)*a = y+(1-p)*(a+b) by ring, L ((1-p)*(a+b))]
    ring
  simp_rw [E]
  rw [avg_add,avg_add,avg_const,avg_sub,avg_smul,avg_smul,avg_smul]

theorem separated_pair {m : ℕ} [Nonempty (Fin m)] (h : Band p r) (ha : b ≤ a) (hb : 0 < b)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hc : ∀ i, 2*w i ≤ b)
    (ih : ∀ t : ℝ, 0 < t → p ≤ avg p (Fin.cons t w) strictWin) :
    p ≤ avg p (Fin.cons a (Fin.cons b w)) strictWin := by
  have I := ih (a+b) (by linarith)
  unfold strictWin at I
  rw [split_score] at I
  unfold score at I
  rw [avg_sub,avg_smul,avg_smul] at I
  have J := pair_middle h ha hb w hw hc
  have N : avg p w (fun _ => 0) ≤ avg p w (fun y => if p*(a+b) < y then 1 else 0) := by
    apply avg_le h.p0.le h.p1.le w
    intro y; split <;> norm_num
  rw [avg_const] at N
  rw [pair_expand]
  linarith only [mul_le_mul_of_nonneg_left I h.p0.le,
    mul_nonneg (mul_nonneg h.p0.le h.q0.le) J,
    mul_nonneg (mul_nonneg h.q0.le (show 0 ≤ 1-2*p by linarith [h.upper])) N]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

variable {p r a b c : ℝ}

lemma triple_expand {m : ℕ} (h : Head p r a b c) (w : Fin m → ℝ) :
    avg p (Fin.cons a (Fin.cons b (Fin.cons c w))) strictWin =
      p + avg p w (lead p a b c) := by
  rw [avg_cons,avg_cons,avg_cons]
  have E (z : ℝ) :
      (1-p)*((1-p)*((1-p)*strictWin (z-p*c-p*b-p*a)+p*strictWin (z-p*c-p*b+(1-p)*a))+
        p*((1-p)*strictWin (z-p*c+(1-p)*b-p*a)+p*strictWin (z-p*c+(1-p)*b+(1-p)*a)))+
      p*((1-p)*((1-p)*strictWin (z+(1-p)*c-p*b-p*a)+p*strictWin (z+(1-p)*c-p*b+(1-p)*a))+
        p*((1-p)*strictWin (z+(1-p)*c+(1-p)*b-p*a)+p*strictWin (z+(1-p)*c+(1-p)*b+(1-p)*a))) =
      p + lead p a b c z := by
    have H (u v : ℝ) (e : u = z+v-1) : strictWin u = passes z v := by
      simp [e, strictWin, passes]
    unfold lead mix
    rw [H _ 0 (by linarith only [h.mean]),H _ a (by linarith only [h.mean]),
      H _ b (by linarith only [h.mean]),H _ (a+b) (by linarith only [h.mean]),
      H _ c (by linarith only [h.mean]),H _ (a+c) (by linarith only [h.mean]),
      H _ (b+c) (by linarith only [h.mean]),H _ (a+b+c) (by linarith only [h.mean])]
    ring
  simp_rw [E]
  rw [avg_add,avg_const]

lemma scale_strict {m : ℕ} {t : ℝ} (ht : 0 < t) (p : ℝ) (w : Fin m → ℝ) :
    avg p (fun i => w i/t) strictWin = avg p w strictWin := by
  have K (x : Fin m → Bool) : Z p (fun i => w i/t) x = Z p w x/t := by
    simp only [Z,Finset.sum_div,div_mul_eq_mul_div]
  unfold avg
  apply Finset.sum_congr rfl
  intro x _
  simp only [strictWin,K,div_pos_iff_of_pos_right ht]

lemma divide_cons {m : ℕ} (a : ℝ) (w : Fin m → ℝ) (t : ℝ) :
    (fun i => (Fin.cons a w : Fin (m+1) → ℝ) i/t) = (Fin.cons (a/t) (fun i => w i/t) : Fin (m+1) → ℝ) := by
  ext i
  cases i using Fin.cases <;> simp

lemma comparable_three {m : ℕ} (h : Band p r) (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c)
    (hs : (1-2*p)*a ≤ b) (h2 : b ≤ 2*c)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ c)
    (ih : ∀ u : Fin (m+1) → ℝ, (∀ i, 0 < u i) → p ≤ avg p u strictWin) :
    p ≤ avg p (Fin.cons a (Fin.cons b (Fin.cons c w))) strictWin := by
  let t := p*(a+b+c)
  have ht : 0 < t := mul_pos h.p0 (by linarith)
  have e : Head p r (a/t) (b/t) (c/t) := by
    refine ⟨h,div_pos hc ht,div_le_div_of_nonneg_right hb ht.le,div_le_div_of_nonneg_right ha ht.le,?_,?_,?_⟩
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h2 ht.le
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hs ht.le
    · rw [← add_div,← add_div,div_eq_iff ht.ne']
      have E : (1+r)*p = 1 := by linarith only [h.odds]
      dsimp [t]
      rw [← mul_assoc,E,one_mul]
  let W := fun i => w i/t
  have hw' : ∀ i, 0 ≤ W i := fun i => (div_pos (hw i) ht).le
  have hc' : ∀ i, W i ≤ c/t := fun i => div_le_div_of_nonneg_right (hcap i) ht.le
  have K : comparison p r W := by
    apply compare_tail h
    intro x hx
    apply ih
    intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using hx
    · simp only [Fin.cons_succ,W]
      exact div_pos (hw _) ht
  rw [← scale_strict ht,divide_cons,divide_cons,divide_cons,triple_expand e]
  apply le_add_of_nonneg_right
  rcases le_total (variance p W) (cutoff r) with hv|hv
  · exact low_variance e W hw' hc' hv K
  exact high_variance e W hw' hc' hv

lemma take_max {m : ℕ} (p : ℝ) (w : Fin (m+1) → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (a : ℝ) (v : Fin m → ℝ), 0 < a ∧ (∀ i, 0 < v i) ∧ (∀ i, v i ≤ a) ∧
      (∀ s : ℝ, (∀ i, w i ≤ s) → a ≤ s) ∧
      (∀ f : ℝ → ℝ, avg p w f = avg p (Fin.cons a v) f) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨w i,fun j => w (i.succAbove j),hw i,fun j => hw _,fun j => hi _ (Finset.mem_univ _),
    fun _ e => e i,?_⟩
  intro f
  unfold avg Z mass
  conv_lhs => rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i)]
  conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.insertNthEquiv_apply, Fin.consEquiv_apply]
  conv_lhs => rw [Fin.prod_univ_succAbove _ i,Fin.sum_univ_succAbove _ i]
  conv_rhs => rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Fin.cons_zero,Fin.cons_succ]

lemma prepend_avg {m : ℕ} {w v : Fin m → ℝ} (a : ℝ) (H : ∀ f, avg p w f = avg p v f) (f : ℝ → ℝ) :
    avg p (Fin.cons a w) f = avg p (Fin.cons a v) f := by rw [avg_cons,avg_cons,H]

end WeightedBernoulli.Centered

namespace WeightedBernoulli.Centered

variable {p r : ℝ}

lemma singleton_strict (h : Band p r) (w : Fin 1 → ℝ) (hw : ∀ i, 0 < w i) :
    p ≤ avg p w strictWin := by
  rw [avg_split,avg_nil,avg_nil]
  unfold strictWin
  have P := mul_pos h.p0 (hw 0)
  have Q := mul_pos h.q0 (hw 0)
  rw [if_neg (by linarith),if_pos (by linarith)]
  exact le_of_eq (by ring)

lemma double_strict (h : Band p r) (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) :
    p ≤ avg p w strictWin := by
  obtain ⟨a,v,ha,hv,cap,_,e⟩ := take_max p w hw
  rw [e,avg_cons,avg_split,avg_nil,avg_nil]
  have K : 0 < -p*v 0+(1-p)*a := by
    linarith only [mul_le_mul_of_nonneg_left (cap 0) h.p0.le,
      mul_pos (show 0 < 1-2*p by linarith [h.upper]) ha]
  have L := mul_pos h.q0 (hv 0)
  have R := mul_pos h.q0 ha
  have P := h.p0
  have Q := h.q0
  simp only [zero_add,zero_sub,strictWin]
  rw [if_pos (show 0 < -(p*v 0)+(1-p)*a by linarith only [K]),
      if_pos (show 0 < (1-p)*v 0+(1-p)*a by linarith)]
  split_ifs <;> nlinarith only [sq_nonneg (1-p),mul_nonneg P.le Q.le]

/-- The strict version of the conjecture throughout the upper strip. -/
theorem strict_strip (h : Band p r) (m : ℕ) (w : Fin m → ℝ)
    (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) : p ≤ avg p w strictWin := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 => exact singleton_strict h w hw
    | 2 => exact double_strict h w hw
    | n+3 =>
      obtain ⟨a,u,ha,hu,ua,_,e⟩ := take_max p w hw
      obtain ⟨b,v,hb,hv,vb,ub,f⟩ := take_max p u hu
      have ba := ub a ua
      rw [e]
      rw [prepend_avg a f]
      by_cases dom : b ≤ (1-2*p)*a
      · have W : ∀ i, 0 < (Fin.cons b v : Fin (n+2) → ℝ) i := by
          intro i
          cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
          · exact hb
          exact hv _
        have cap : ∀ i, (Fin.cons b v : Fin (n+2) → ℝ) i ≤ (1-2*p)*a := by
          intro i
          cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
          · exact dom
          exact (vb _).trans dom
        unfold strictWin
        rw [split_score]
        exact le_add_of_nonneg_right (dominant_ratio h.p0 h.upper.le ha _ W cap)
      obtain ⟨c,x,hc,hx,xc,vc,g⟩ := take_max p v hv
      have cb := vc b vb
      rw [prepend_avg a (prepend_avg b g)]
      by_cases sep : 2*c ≤ b
      · apply separated_pair h ba hb
        · intro i
          cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
          · exact hc
          exact hx _
        · intro i
          cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
          · exact sep
          exact le_trans (mul_le_mul_of_nonneg_left (xc _) (by norm_num)) sep
        · intro t ht
          apply ih (n+2) (by omega) _ (by omega)
          intro i
          cases i using Fin.cases
          · simpa only [Fin.cons_zero] using ht
          next i =>
            simp only [Fin.cons_succ]
            cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
            · exact hc
            exact hx _
      exact comparable_three h ba cb hc (le_of_not_ge dom) (le_of_not_ge sep) x hx xc
        (fun v hv => ih (n+1) (by omega) v (by omega) hv)

end WeightedBernoulli.Centered

/-!
The color law, reciprocal endpoint and transfer to the lower strip
are adapted from reduction R2 of this problem by Ico-NLE.
-/
namespace WeightedBernoulli.Transfer
open Finset OMA.S_arxiv_2606_30287

lemma product_pushforward {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq B] (f : A → B) (d : A → ℝ) (g : (I → B) → ℝ) :
    ∑ y : I → B, (∏ i, ∑ a, if f a = y i then d a else 0) * g y =
      ∑ x : I → A, (∏ i, d (x i)) * g (f ∘ x) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f ∘ x)]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, f (x i) ≠ y i := by
      by_contra! h
      exact hy (funext (fun i => (h i).symm))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
  · simp

lemma colouring_law {A : Type*} [Fintype A] (f : A → Bool) (d : A → ℝ)
    (p : ℝ) (hf : ∀ b : Bool, (∑ a, if f a = b then d a else 0) = if b then p else 1-p)
    (m : ℕ) (w : Fin m → ℝ) :
    probAboveMean m w p =
      ∑ x : Fin m → A, (∏ i, d (x i)) *
        (if p ≤ ∑ i, w i * (if f (x i) then 1 else 0) then 1 else 0) := by
  classical
  unfold probAboveMean
  simpa only [hf, Function.comp_apply] using
    product_pushforward (I := Fin m) f d
      (fun y => if p ≤ ∑ i, w i * (if y i then 1 else 0) then 1 else 0)

theorem test_family {A T : Type*} [Fintype A] [Fintype T] [Nonempty T]
    (d : A → ℝ) (hd : ∀ a, 0 ≤ d a) (hd₁ : ∑ a, d a = 1)
    (test : T → A → Bool) (p : ℝ)
    (hbal : ∀ t (b : Bool), (∑ a, if test t a = b then d a else 0) = if b then p else 1-p)
    (m : ℕ) (w : Fin m → ℝ)
    (hgood : ∀ x : Fin m → A, (Fintype.card T : ℝ) * p ≤
      ∑ t, (if p ≤ ∑ i, w i * (if test t (x i) then 1 else 0) then (1 : ℝ) else 0)) :
    p ≤ probAboveMean m w p := by
  classical
  have total : (∑ x : Fin m → A, ∏ i, d (x i)) = 1 := by
    rw [← Fintype.prod_sum, hd₁]
    simp
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hgood x) (Finset.prod_nonneg (s := Finset.univ) (fun i _ => hd (x i)))
  simp_rw [Finset.mul_sum] at h
  rw [← Finset.sum_mul, total, one_mul, Finset.sum_comm] at h
  simp_rw [← colouring_law _ _ _ (hbal _) m w] at h
  simpa using (le_of_mul_le_mul_left (by simpa using h) (Nat.cast_pos.mpr (Fintype.card_pos (α := T)) : (0 : ℝ) < Fintype.card T))

lemma balanced_of_true {A : Type*} [Fintype A] (d : A → ℝ) (f : A → Bool)
    (p : ℝ) (hs : ∑ a, d a = 1) (ht : (∑ a, if f a = true then d a else 0) = p) :
    ∀ b : Bool, (∑ a, if f a = b then d a else 0) = if b then p else 1-p := by
  intro b
  cases b with
  | true => exact ht
  | false =>
    have h : (∑ a, if f a = false then d a else 0) + p = 1 := by
      rw [← ht, ← Finset.sum_add_distrib, ← hs]
      apply Finset.sum_congr rfl
      intro a _
      cases f a <;> simp
    simpa using eq_sub_of_add_eq h

theorem erase_zero {m : ℕ} (i : Fin (m+1)) (w : Fin (m+1) → ℝ) (hi : w i = 0)
    (p : ℝ) : probAboveMean (m+1) w p = probAboveMean m (fun j => w (i.succAbove j)) p := by
  classical
  unfold probAboveMean
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i), Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply]
  conv_lhs =>
    enter [2,b,2,x]
    rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hi, zero_mul, zero_add,
      mul_assoc]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← Finset.mul_sum]
  ring

theorem allow_zero (p : ℝ)
    (h : ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      p ≤ probAboveMean m w p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    p ≤ probAboveMean m w p := by
  induction m with
  | zero => simp at hsum
  | succ m ih =>
    by_cases pos : ∀ i, 0 < w i
    · exact h _ w (by omega) pos hsum
    · push Not at pos
      obtain ⟨i, hi⟩ := pos
      have hzero := le_antisymm hi (hw i)
      rw [erase_zero i w hzero]
      apply ih _ (fun j => hw (i.succAbove j))
      simpa only [Fin.sum_univ_succAbove w i, hzero, zero_add] using hsum

theorem reciprocal (n : ℕ) (hn : 0 < n) (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    1 / (n : ℝ) ≤ probAboveMean m w (1 / n) := by
  classical
  let bucket {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (a : A) : ℝ := ∑ i, if x i = a then w i else 0

  have bucket_sum {A : Type} [DecidableEq A] {m : ℕ} (x : Fin m → A)
      (w : Fin m → ℝ) (s : Finset A) :
      ∑ a ∈ s, bucket x w a = ∑ i, w i * (if x i ∈ s then 1 else 0) := by
    unfold bucket
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, mul_ite]
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (∑ _ : Fin n, 1 / (n : ℝ)) = 1 := by simp [hn.ne']
  apply test_family (fun _ : Fin n => 1 / (n : ℝ)) (fun _ => by positivity) hd
    (fun t a : Fin n => decide (a = t))
  · intro t
    apply balanced_of_true _ _ _ hd
    simp
  · intro x
    have hs : ∑ t, bucket x w t = 1 := by simpa [hw] using bucket_sum x w univ
    obtain ⟨t, ht⟩ : ∃ t, 1 / (n : ℝ) ≤ bucket x w t := by
      by_contra! contra
      have hlt := Finset.sum_lt_sum_of_nonempty (s := univ) Finset.univ_nonempty (fun a _ => contra a)
      linarith
    simp [bucket, mul_ite, hn.ne'] at ht ⊢
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

theorem of_upper_strip :
    (∀ p : ℝ, 1/4 < p → p ≤ 1/3 →
        ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
          p ≤ probAboveMean m w p) →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1/3 →
        ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
          p ≤ probAboveMean m w p := by
  classical
  let coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r

  let outcomeMass {m : ℕ} (r : ℝ) (x : Fin m → Bool) : ℝ := ∏ i, coin r (x i)

  let selected {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∑ i, w i * (if x i then 1 else 0)

  let remaining {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) (i : Fin m) : ℝ :=
    if x i then 0 else w i

  have disjoint_sample (p r : ℝ) (he : (1-r)*p = r) (m : ℕ) (w : Fin m → ℝ) :
      probAboveMean m w r =
        ∑ x : Fin m → Bool, outcomeMass r x * ∑ y : Fin m → Bool, outcomeMass p y *
          (if r ≤ selected (remaining w x) y then 1 else 0) := by
    classical
    let d (a : Bool × Bool) := coin r a.1 * coin p a.2
    let f (a : Bool × Bool) := !a.1 && a.2
    have hd : ∑ a, d a = 1 := by
      simp [Fintype.sum_prod_type, d, coin]
      ring
    rw [colouring_law f d r (balanced_of_true d f r hd (by
      simpa [Fintype.sum_prod_type, f, d, coin] using he)) m w]
    let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change (∏ i, coin r (x i) * coin p (y i)) *
      (if r ≤ ∑ i, w i * (if (!x i && y i) then 1 else 0) then 1 else 0) = _
    rw [Finset.prod_mul_distrib, mul_assoc]
    have h : (∑ i, w i * (if (!x i && y i) then 1 else 0)) = selected (remaining w x) y := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : x i <;> simp [remaining, h]
    rw [h]

  have lift_remainder {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∑ i, w i = 1)
      (good : ∀ x : Fin m → Bool, let v := remaining w x
        let s := ∑ i, v i
        0 < s → p ≤ probAboveMean m (fun i => v i / s) p) :
      p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
    classical
    let r := p / (1+p)
    have hd : 0 < 1+p := by linarith
    have hr : 0 < r := div_pos hp hd
    have hr₁ : r < 1 := (div_lt_one hd).mpr (by linarith)
    have he : (1-r)*p = r := by dsimp [r]; field_simp; ring
    let P := probAboveMean m w r
    let second (x : Fin m → Bool) := ∑ y : Fin m → Bool, outcomeMass p y *
      (if r ≤ selected (remaining w x) y then (1 : ℝ) else 0)
    have nonneg {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (x : Fin m → Bool) : 0 ≤ outcomeMass a x :=
      Finset.prod_nonneg (fun i _ => by unfold coin; split <;> linarith)
    have bound (x : Fin m → Bool) : (if r ≤ selected w x then 0 else p) ≤ second x := by
      split_ifs with hx
      · apply Finset.sum_nonneg
        intro y _
        exact mul_nonneg (nonneg hp.le hp₁ y) (by split <;> norm_num)
      · let v := remaining w x
        let s := ∑ i, v i
        have hs : s + selected w x = 1 := by
          dsimp only [s, selected]
          refine Eq.trans ?_ hw
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          cases h : x i <;> simp [v, remaining, h]
        have hs₀ : 0 < s := by linarith
        apply (good x hs₀).trans
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (nonneg hp.le hp₁ y)
        have hy : selected (fun i => v i / s) y = selected v y / s := by
          unfold selected
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          ring
        change (if p ≤ selected (fun i => v i / s) y then (1 : ℝ) else 0) ≤
          (if r ≤ selected v y then 1 else 0)
        rw [hy]
        by_cases h : p ≤ selected v y / s
        · have h₁ := (le_div_iff₀ hs₀).mp h
          have h₂ := mul_le_mul_of_nonneg_left (show 1-r ≤ s by linarith) hp.le
          have : r ≤ selected v y := by linarith
          simp [h, this]
        · simp only [if_neg h]
          split <;> norm_num
    have mass_one : (∑ x : Fin m → Bool, outcomeMass r x) = 1 := by
      unfold outcomeMass
      rw [← Fintype.prod_sum (fun (_ : Fin m) b => coin r b)]
      simp [coin]
    have split_mass : ∑ x : Fin m → Bool, outcomeMass r x *
        (if r ≤ selected w x then 0 else p) = p * (1-P) := by
      rw [← mass_one]
      dsimp only [P, probAboveMean]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      change outcomeMass r x * (if r ≤ selected w x then 0 else p) =
        p * (outcomeMass r x - outcomeMass r x * if r ≤ selected w x then 1 else 0)
      split <;> ring
    have h : p * (1-P) ≤ P := by
      rw [← split_mass]
      change _ ≤ probAboveMean m w r
      rw [disjoint_sample p r he]
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bound x) (nonneg hr.le hr₁.le x))
    apply (div_le_iff₀ hd).mpr
    change p ≤ P * (1+p)
    linarith

  have lift_nonnegative {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
      (good : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        p ≤ probAboveMean m w p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
      p / (1+p) ≤ probAboveMean m w (p / (1+p)) := by
    apply lift_remainder hp hp₁ m w hsum
    intro x
    dsimp only
    intro hs
    apply good
    · intro i
      apply div_nonneg _ hs.le
      unfold remaining
      split <;> simp [hw i]
    · rw [← Finset.sum_div, div_self hs.ne']
  intro strip p hp hp₃ m w hm hw hsum
  rcases eq_or_lt_of_le hp with he | hp
  · subst p
    unfold probAboveMean
    apply Finset.sum_nonneg
    intro v _
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => by split <;> norm_num))
      (by split <;> norm_num)
  have hrec : 3 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith)
  let n := ⌊1/p-3⌋₊
  let a := 1/p-(n : ℝ)
  have ha : 3 ≤ a := by
    have h : (n : ℝ) ≤ 1/p-3 := Nat.floor_le (by linarith)
    dsimp [a]; linarith
  have ha' : a < 4 := by
    have h : 1/p-3 < (n : ℝ)+1 := Nat.lt_floor_add_one _
    dsimp [a]; linarith
  have ha₀ : 0 < a := by linarith
  have iter (j : ℕ) : ∀ (m : ℕ) (u : Fin m → ℝ), (∀ i, 0 ≤ u i) → ∑ i, u i = 1 →
      1/(a+j) ≤ probAboveMean m u (1/(a+j)) := by
    induction j with
    | zero =>
      simpa only [Nat.cast_zero, add_zero] using
        allow_zero (1/a) (strip (1/a) ((div_lt_div_iff₀ (by norm_num : (0:ℝ)<4) ha₀).mpr (by linarith))
          ((one_div_le_one_div_of_le (by norm_num) ha)))
    | succ j ih =>
      intro m u hu hs
      have hd : 0 < a+j := by positivity
      have h₁ : 1/(a+(j:ℝ)) ≤ 1 := (div_le_one hd).mpr (by linarith [Nat.cast_nonneg j (α := ℝ)])
      have hh := lift_nonnegative (one_div_pos.mpr hd) h₁ ih m u hu hs
      have eq : (1/(a+(j:ℝ)))/(1+1/(a+j)) = 1/(a+(j+1)) := by
        field_simp
        ring
      simpa only [Nat.cast_succ, eq] using hh
  have he : 1/(a+(n:ℝ)) = p := by simp [a]
  simpa only [he] using iter n m w (fun i => (hw i).le) hsum

end WeightedBernoulli.Transfer

open WeightedBernoulli.Centered WeightedBernoulli.Transfer

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_30287.main := by
  apply of_upper_strip
  intro p hp h3 m w hm hw hs
  rcases eq_or_lt_of_le h3 with he|hu
  · rw [he]
    simpa using reciprocal 3 (by decide) m w hs
  have P : 0 < p := by linarith
  have H : Band p ((1-p)/p) := ⟨hp.le,hu,div_mul_cancel₀ _ P.ne'⟩
  rw [original_eq p w hs]
  apply le_trans (strict_strip H m w hm hw)
  apply avg_le P.le H.p1.le
  intro z
  unfold strictWin
  split_ifs <;> norm_num
  linarith
