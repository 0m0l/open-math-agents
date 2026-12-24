import OMAStatements.S_odd_exponential_energy_transition
import Mathlib

open OMA.S_odd_exponential_energy_transition
open Real Finset

namespace OddEnergy
noncomputable section

def g (p x : ℝ) := 1 - exp (-(x ^ p))
def C := 1 - exp (-1)
def mid (p : ℝ) := 2 * exp (-((2 : ℝ) ^ (-p)))

lemma Cpos : 0 < C := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

lemma g0 {p : ℝ} (hp : 0 < p) : g p 0 = 0 := by
  simp [g, zero_rpow hp.ne']

lemma g1 (p : ℝ) : g p 1 = C := by simp [g, C]

lemma mid_mono : StrictMono mid := by
  intro a b h
  unfold mid
  exact mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (neg_lt_neg (rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg h))))
    (by norm_num)

lemma crossing_exists : ∃ p ∈ Set.Ioo (1 : ℝ) 2, Crossing p := by
  have ha : mid 1 < 1 + exp (-1) := by
    have h : exp (-(2 : ℝ)⁻¹) < 1 := exp_lt_one_iff.mpr (by norm_num)
    have he : exp (-1) = exp (-(2 : ℝ)⁻¹) ^ 2 := by
      rw [sq, ← exp_add]
      norm_num
    unfold mid
    rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_one, he]
    nlinarith [sq_pos_of_pos (sub_pos.mpr h)]
  have hb : 1 + exp (-1) < mid 2 := by
    have h : exp (-1) < 1 / 2 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [exp_one_gt_d9])
    unfold mid
    rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_two]
    linarith [add_one_le_exp (-((2 : ℝ)^2)⁻¹)]
  have hc : Continuous mid := by unfold mid; fun_prop (disch := norm_num)
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hc.continuousOn (show 1 + exp (-1) ∈ Set.Icc (mid 1) (mid 2) from ⟨ha.le, hb.le⟩)
  exact ⟨p, ⟨mid_mono.lt_iff_lt.mp (by rwa [he]), mid_mono.lt_iff_lt.mp (by rwa [he])⟩, he⟩

lemma half_pow (p s : ℝ) (hs : 0 ≤ s) :
    (s / 2) ^ p = (2 : ℝ) ^ (-p) * s ^ p := by
  rw [Real.div_rpow hs (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma half_bound {p s : ℝ} (hp : 0 < p) (hc : Crossing p) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    g p (s / 2) + g p (s / 2) ≤ g p s := by
  have h := (Real.concaveOn_rpow (rpow_nonneg hs p)
    (rpow_le_one hs hs' hp.le)).2 (show (1 : ℝ) ∈ Set.Ici 0 by simp)
      (show exp (-1) ∈ Set.Ici (0 : ℝ) from (exp_pos _).le)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at h
  unfold Crossing at hc
  rw [show (1:ℝ)/2 * 1 + 1/2 * exp (-1) = exp (-(2 ^ (-p))) by linarith,
    ← Real.exp_mul, ← Real.exp_mul, neg_one_mul, neg_mul, ← half_pow p s hs] at h
  unfold g
  linarith

/- The logarithm of the derivative of g, up to an additive constant. -/

def D (p x : ℝ) := (p - 1) * log x - x ^ p
def D₁ (p x : ℝ) := (p - 1) / x - p * x ^ (p - 1)
def D₂ (p x : ℝ) := -(p - 1) / x ^ 2 - p * (p - 1) * x ^ (p - 1 - 1)

lemma dD (p : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (D p) (D₁ p x) x := by
  convert! (((Real.hasDerivAt_log hx.ne').const_mul (p - 1)).sub
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne'))) using 1

lemma dD₁ (p : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (D₁ p) (D₂ p x) x := by
  convert! (((hasDerivAt_const x (p - 1)).div (hasDerivAt_id' x) hx.ne').sub
    ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p)) using 1
  unfold D₂
  ring

lemma D₂_mono {p x y : ℝ} (hp : 1 < p) (hp' : p < 2) (hx : 0 < x) (h : x ≤ y) :
    D₂ p x ≤ D₂ p y := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  unfold D₂
  rw [neg_div, neg_div]
  exact sub_le_sub (neg_le_neg (div_le_div_of_nonneg_left hp1.le (by positivity)
    (pow_le_pow_left₀ hx.le h 2))) (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hx h (by linarith)) (by positivity))

lemma log_concave {p s a : ℝ} (hp : 1 < p) (hp' : p < 2) (ha : 0 < a) :
    ConcaveOn ℝ (Set.Icc a (s / 2)) (fun t => D p t - D p (s-t)) := by
  have h₁ (x : ℝ) (hx : x ∈ Set.Icc a (s / 2)) :
      HasDerivAt (fun t => D p t - D p (s-t)) (D₁ p x + D₁ p (s-x)) x := by
    have h := (dD p (ha.trans_le hx.1)).sub
      ((dD p (show 0 < s-x by linarith [hx.1, hx.2])).comp x ((hasDerivAt_id' x).const_sub s))
    simpa [Function.comp_def] using! h
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun t => D₁ p t + D₁ p (s-t)) (f'' := fun t => D₂ p t - D₂ p (s-t))
    (fun x hx => (h₁ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h₁ x (interior_subset hx)).hasDerivWithinAt) ?_ ?_
  · intro x hx
    have hx' := interior_subset hx
    have h := (dD₁ p (ha.trans_le hx'.1)).add
      ((dD₁ p (show 0 < s-x by linarith [hx'.1, hx'.2])).comp x ((hasDerivAt_id' x).const_sub s))
    apply HasDerivAt.hasDerivWithinAt
    simpa [Function.comp_def, sub_eq_add_neg] using! h
  · intro x hx
    have hx' := interior_subset hx
    exact sub_nonpos.mpr (D₂_mono hp hp' (ha.trans_le hx'.1) (by linarith [hx'.2]))

lemma dg (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (g p) (p * exp (D p x)) x := by
  convert! ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).neg.exp.const_sub 1) using 1
  simp only [Pi.neg_apply]
  unfold D
  rw [exp_sub, mul_comm (p-1), Real.exp_mul, exp_log hx, exp_neg]
  ring

/- An interior value exceeding both boundary values would force a positive
   derivative followed by a negative derivative, contradicting concavity. -/

lemma split_bound {p s : ℝ} (hp : 1 < p) (hp' : p < 2) (hc : Crossing p)
    (hs : s ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ s / 2) :
    g p t + g p (s-t) ≤ g p s := by
  have hp0 : 0 < p := by linarith
  let F (u : ℝ) := g p u + g p (s-u)
  let d (u : ℝ) := p * (exp (D p u) - exp (D p (s-u)))
  have F0 : F 0 = g p s := by simp [F, g0 hp0]
  have Fh : F (s / 2) ≤ g p s := by
    unfold F
    rw [show s - s / 2 = s / 2 by ring]
    exact half_bound hp0 hc (by linarith) hs
  have fc : Continuous F := by unfold F g; fun_prop (disch := positivity)
  have fd (x : ℝ) (hx : 0 < x) (hx' : x < s / 2) : HasDerivAt F (d x) x := by
    convert! (dg p hx).add
      ((dg p (show 0 < s-x by linarith)).comp x ((hasDerivAt_id' x).const_sub s)) using 1
    unfold d
    ring
  change F t ≤ g p s
  by_contra! h
  have ht0 : 0 < t := ht.lt_of_ne (by rintro rfl; exact h.ne F0.symm)
  have hts : t < s / 2 := ht'.lt_of_ne (by rintro rfl; exact h.not_ge Fh)
  obtain ⟨a, ha, ea⟩ := exists_hasDerivAt_eq_slope F d ht0 fc.continuousOn
    (fun x hx => fd x hx.1 (hx.2.trans hts))
  obtain ⟨b, hb, eb⟩ := exists_hasDerivAt_eq_slope F d hts fc.continuousOn
    (fun x hx => fd x (ht0.trans hx.1) hx.2)
  have da : 0 < d a := ea.symm ▸ div_pos (sub_pos.mpr (F0.trans_lt h)) (sub_pos.mpr ht0)
  have db : d b < 0 := eb.symm ▸ div_neg_of_neg_of_pos (sub_neg.mpr (Fh.trans_lt h))
    (sub_pos.mpr hts)
  have la := exp_lt_exp.mp (sub_pos.mp (pos_of_mul_pos_right da hp0.le))
  have lb := exp_lt_exp.mp (sub_neg.mp (neg_of_mul_neg_right db hp0.le))
  have hab := ha.2.trans hb.1
  have hL := (log_concave (s := s) hp hp' ha.1).min_le_of_mem_Icc
    (Set.left_mem_Icc.mpr (hab.trans hb.2).le)
    (Set.right_mem_Icc.mpr (hab.trans hb.2).le) (show b ∈ Set.Icc a (s/2) from ⟨hab.le,hb.2.le⟩)
  rw [show s - s / 2 = s / 2 by ring, sub_self, min_eq_right (sub_nonneg.mpr la.le)] at hL
  exact lb.not_ge (sub_nonneg.mp hL)

lemma superadd {p : ℝ} (hp : 1 < p) (hp' : p < 2) (hc : Crossing p)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hy' : y ≤ 1) :
    g p (y-x) ≤ g p y - g p x := by
  rcases le_total x (y/2) with h | h
  · linarith [split_bound hp hp' hc hy' hx h]
  · have H := split_bound hp hp' hc hy' (sub_nonneg.mpr hy) (show y-x ≤ y/2 by linarith)
    rw [sub_sub_cancel] at H
    linarith

variable {k : ℕ}

/- Symmetric sums of pairwise gains. -/

def total (w : Fin k → Fin k → ℝ) (S : Finset (Fin k)) :=
  ∑ i ∈ S, ∑ j ∈ S, w i j

def W (q : ℝ) (x : Configuration k) (i j : Fin k) :=
  g q |(x i : ℝ) - x j|

lemma symW (q : ℝ) (x : Configuration k) (i j : Fin k) : W q x i j = W q x j i := by
  unfold W
  rw [abs_sub_comm]

lemma diagW {q : ℝ} (hq : 0 < q) (x : Configuration k) (i : Fin k) : W q x i i = 0 := by
  simp [W, g0 hq]

lemma energy_total {q : ℝ} (hq : 0 < q) (x : Configuration k) :
    total (W q x) univ = 2 * ((∑ i : Fin k, ∑ _j ∈ Ioi i, (1 : ℝ)) - energy q x) := by
  let f (i j : Fin k) := if i < j then W q x i j else 0
  have hf (i j : Fin k) : W q x i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.not_gt]
    · subst j
      simp [f, diagW hq]
    · simp [f, h, h.not_gt, symW q x j i]
  have hs (i : Fin k) : ∑ j, f i j = ∑ j ∈ Ioi i, W q x i j := by
    unfold f
    rw [← sum_filter]
    congr 1
    ext
    simp
  unfold total
  simp_rw [hf, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i), ← two_mul]
  simp_rw [hs]
  simp [W, g, energy, sum_sub_distrib]

lemma min_iff {q : ℝ} (hq : 0 < q) (x : Configuration k) :
    IsMinimizer q x ↔ ∀ y : Configuration k, total (W q y) univ ≤ total (W q x) univ := by
  unfold IsMinimizer
  apply forall_congr'
  intro y
  rw [energy_total hq, energy_total hq]
  constructor <;> intro h <;> linarith

lemma total_erase {w : Fin k → Fin k → ℝ} (hs : ∀ i j, w i j = w j i)
    (hd : ∀ i, w i i = 0) {S : Finset (Fin k)} {a : Fin k} (ha : a ∈ S) :
    total w S = total w (S.erase a) + 2 * ∑ j ∈ S.erase a, w a j := by
  unfold total
  rw [← sum_erase_add _ _ ha]
  have h (i : Fin k) : ∑ j ∈ S, w i j = (∑ j ∈ S.erase a, w i j) + w a i := by
    rw [hs a i, sum_erase_add _ _ ha]
  simp_rw [h]
  rw [sum_add_distrib, hd]
  ring

/- Remove a minimum and a maximum at each induction step. Every remaining
   point has the same sum of distances to these two extreme points. -/

lemma dist_bound {G : ℝ} (hG : 0 < G) (f : Fin k → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc 0 G) (m : ℕ) (S : Finset (Fin k))
    (hS : S.card = 2*m+1) :
    total (fun i j => |f i - f j|) S ≤ 2 * m * ((m : ℝ)+1) * G := by
  induction m generalizing S with
  | zero =>
    obtain ⟨i, rfl⟩ := card_eq_one.mp (by simpa using hS : S.card = 1)
    simp [total]
  | succ m ih =>
    have hn : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, ha, hmin⟩ := exists_min_image S f hn
    obtain ⟨b, hb, hmax⟩ := exists_max_image S f hn
    by_cases hab : a = b
    · subst b
      have he (i) (hi : i ∈ S) : f i = f a := le_antisymm (hmax i hi) (hmin i hi)
      have hz : total (fun i j => |f i - f j|) S = 0 := by
        apply sum_eq_zero
        intro i hi
        apply sum_eq_zero
        intro j hj
        simp [he i hi, he j hj]
      rw [hz]
      positivity
    let T := (S.erase a).erase b
    have hb' : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm hab, hb⟩
    have hT : T.card = 2*m+1 := by
      unfold T
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega
    have he : (∑ j ∈ T, |f a - f j|) + (∑ j ∈ T, |f b - f j|) =
        (2 * (m : ℝ)+1) * (f b - f a) := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _j ∈ T, (f b - f a) := by
          apply sum_congr rfl
          intro j hj
          have hj' := mem_of_mem_erase (mem_of_mem_erase hj)
          rw [abs_of_nonpos (sub_nonpos.mpr (hmin j hj')),
            abs_of_nonneg (sub_nonneg.mpr (hmax j hj'))]
          ring
        _ = _ := by simp [hT, mul_sub]
    have hd (i : Fin k) : |f i - f i| = 0 := by simp
    have hsym (i j : Fin k) : |f i - f j| = |f j - f i| := abs_sub_comm _ _
    rw [total_erase hsym hd ha, total_erase hsym hd hb',
      ← sum_erase_add (S.erase a) (fun j => |f a - f j|) hb',
      abs_of_nonpos (sub_nonpos.mpr (hmin b hb))]
    push_cast
    have hu : f b - f a ≤ G := by linarith [(hf b).2, (hf a).1]
    linarith [ih T hT, mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*((m:ℝ)+1) by positivity)]

lemma W_antitone {p q : ℝ} (hp : 0 < p) (h : p ≤ q) (x : Configuration k) (i j : Fin k) :
    W q x i j ≤ W p x i j := by
  have hd : |(x i : ℝ) - x j| ≤ 1 := abs_le.mpr
    ⟨by linarith [(x i).2.1, (x j).2.2], by linarith [(x i).2.2, (x j).2.1]⟩
  rcases (abs_nonneg ((x i : ℝ) - x j)).eq_or_lt with he | he
  · simp [W, ← he, g0 hp, g0 (hp.trans_le h)]
  exact sub_le_sub_left (exp_le_exp.mpr
    (neg_le_neg (rpow_le_rpow_of_exponent_ge he hd h))) 1

lemma upper {p : ℝ} (hp : 1 < p) (hp' : p < 2) (hc : Crossing p)
    {m : ℕ} (hk : k = 2*m+1) (x : Configuration k) :
    total (W p x) univ ≤ 2 * m * ((m : ℝ)+1) * C := by
  let f (i : Fin k) := g p (x i)
  have hf (i : Fin k) : f i ∈ Set.Icc 0 C := by
    have hu := rpow_le_one (x i).2.1 (x i).2.2 (show 0 ≤ p by linarith)
    exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (rpow_nonneg (x i).2.1 p))), sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hu)) 1⟩
  have h (i j : Fin k) (hij : (x j : ℝ) ≤ x i) : W p x i j ≤ |f i - f j| := by
    unfold W
    rw [abs_of_nonneg (sub_nonneg.mpr hij)]
    exact (superadd hp hp' hc (x j).2.1 hij (x i).2.2).trans (le_abs_self _)
  refine le_trans ?_ (dist_bound Cpos f hf m univ (by simp [hk]))
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases le_total (x j : ℝ) (x i) with hij | hij
  · exact h i j hij
  · change W p x i j ≤ |f i - f j|
    rw [symW, abs_sub_comm]
    exact h j i hij

lemma upper_q {p q : ℝ} (hp : 1 < p) (hp' : p < 2) (hc : Crossing p)
    {m : ℕ} (hk : k = 2*m+1) (h : p ≤ q) (x : Configuration k) :
    total (W q x) univ ≤ 2 * m * ((m : ℝ)+1) * C := by
  refine le_trans ?_ (upper hp hp' hc hk x)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => W_antitone (by linarith) h x i j

lemma strict_case {p q : ℝ} (hp : 1 < p) (hp' : p < 2) (hc : Crossing p)
    {m : ℕ} (hk : k = 2*m+1) (hm : 0 < m) (h : p < q) (x : Configuration k)
    (hx : 2 * m * ((m : ℝ)+1) * C ≤ total (W q x) univ) : EndpointsOnly x := by
  have hp0 : 0 < p := by linarith
  have hle := W_antitone hp0 h.le x
  intro i
  by_contra! hi
  have h0 := lt_of_le_of_ne (x i).2.1 (Ne.symm hi.1)
  have h1 := lt_of_le_of_ne (x i).2.2 hi.2
  have he (j : Fin k) : (x i : ℝ) = x j := by
    by_contra hne
    have hd : |(x i : ℝ) - x j| < 1 := abs_lt.mpr
      ⟨by linarith [(x j).2.2], by linarith [(x j).2.1]⟩
    have hlt : W q x i j < W p x i j := sub_lt_sub_left
      (exp_lt_exp.mpr (neg_lt_neg (rpow_lt_rpow_of_exponent_gt
        (abs_pos.mpr (sub_ne_zero.mpr hne)) hd h))) 1
    apply hx.not_gt
    refine lt_of_lt_of_le ?_ (upper hp hp' hc hk x)
    exact sum_lt_sum (fun a _ => sum_le_sum fun b _ => hle a b)
      ⟨i, mem_univ _, sum_lt_sum (fun b _ => hle i b) ⟨j, mem_univ _, hlt⟩⟩
  have hz : total (W q x) univ = 0 := by
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    simp [W, ← he a, ← he b, g0 (hp0.trans h)]
  rw [hz] at hx
  have := Cpos
  exact (show 0 < 2 * m * ((m : ℝ)+1) * C by positivity).not_ge hx

/- Exact gains for endpoint configurations and a single movable point. -/

lemma row {q : ℝ} {x : Configuration k} {A B : Finset (Fin k)} (hd : Disjoint A B)
    (hA : ∀ i ∈ A, (x i : ℝ) = 0) (hB : ∀ i ∈ B, (x i : ℝ) = 1) (i : Fin k) :
    ∑ j ∈ A ∪ B, W q x i j =
      A.card * g q (x i) + B.card * g q (1 - (x i : ℝ)) := by
  rw [sum_union hd]
  congr 1
  · calc
      _ = ∑ _j ∈ A, g q (x i) := by
        apply sum_congr rfl
        intro j hj
        simp [W, hA j hj, abs_of_nonneg (x i).2.1]
      _ = _ := by simp
  · calc
      _ = ∑ _j ∈ B, g q (1 - (x i : ℝ)) := by
        apply sum_congr rfl
        intro j hj
        rw [W, hB j hj, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (x i).2.2)]
      _ = _ := by simp

lemma endpoints {q : ℝ} (hq : 0 < q) {x : Configuration k}
    {A B : Finset (Fin k)} (hd : Disjoint A B)
    (hA : ∀ i ∈ A, (x i : ℝ) = 0) (hB : ∀ i ∈ B, (x i : ℝ) = 1) :
    total (W q x) (A ∪ B) = 2 * A.card * B.card * C := by
  unfold total
  simp_rw [row hd hA hB]
  rw [sum_union hd]
  have ha : (∑ i ∈ A, (A.card * g q (x i) + B.card * g q (1 - (x i : ℝ)))) =
      ∑ _i ∈ A, B.card * C := by
    apply sum_congr rfl
    intro i hi
    simp [hA i hi, g0 hq, g1]
  have hb : (∑ i ∈ B, (A.card * g q (x i) + B.card * g q (1 - (x i : ℝ)))) =
      ∑ _i ∈ B, A.card * C := by
    apply sum_congr rfl
    intro i hi
    simp [hB i hi, g0 hq, g1]
  rw [ha, hb]
  simp only [sum_const, nsmul_eq_mul]
  ring

lemma balanced {q : ℝ} (hq : 0 < q) {m : ℕ} (hk : k = 2*m+1)
    {x : Configuration k} (hx : IsBalancedEndpoint x) :
    total (W q x) univ = 2 * m * ((m : ℝ)+1) * C := by
  let A := univ.filter fun i => (x i : ℝ) = 0
  let B := univ.filter fun i => (x i : ℝ) = 1
  have ha (i) (hi : i ∈ A) := (mem_filter.mp hi).2
  have hb (i) (hi : i ∈ B) := (mem_filter.mp hi).2
  have hd : Disjoint A B := disjoint_left.mpr fun i hi hj => zero_ne_one ((ha i hi).symm.trans (hb i hj))
  have hu : A ∪ B = univ := by
    ext i
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact hx.1 i
  have hs : A.card + B.card = 2*m+1 := by
    rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin, hk]
  have h : A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := hx.2
  rw [← hu, endpoints hq hd ha hb]
  rcases (show (A.card = m ∧ B.card = m+1) ∨ (A.card = m+1 ∧ B.card = m) by omega)
    with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> push_cast <;> ring

lemma trial {q : ℝ} (hq : 0 < q) {m : ℕ} (hk : k = 2*m+1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : Configuration k, total (W q x) univ =
      2 * m * (m : ℝ) * C + 2 * m * (g q t + g q (1-t)) := by
  let a : Fin k := ⟨0, by omega⟩
  let S := univ.erase a
  have hs : S.card = 2*m := by
    simp [S, card_erase_of_mem, hk]
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (s := S) (n := m) (by omega)
  let B := S \ A
  have hB : B.card = m := by rw [show B = S \ A from rfl, card_sdiff_of_subset hA]; omega
  have hd : Disjoint A B := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hu : A ∪ B = univ.erase a := union_sdiff_of_subset hA
  let x : Configuration k := fun i =>
    if i = a then ⟨t, ht⟩ else if i ∈ A then ⟨0, by simp⟩ else ⟨1, by simp⟩
  have ha (i) (hi : i ∈ A) : (x i : ℝ) = 0 := by
    simp [x, (mem_erase.mp (hA hi)).1, hi]
  have hb (i) (hi : i ∈ B) : (x i : ℝ) = 1 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    simp [x, (mem_erase.mp h₁).1, h₂]
  refine ⟨x, ?_⟩
  rw [total_erase (symW q x) (diagW hq x) (mem_univ a), ← hu, endpoints hq hd ha hb,
    row hd ha hb, hcard, hB, show (x a : ℝ) = t by simp [x]]
  ring

lemma below {p q : ℝ} (hc : Crossing p) (h : q < p) :
    C < g q (1/2) + g q (1-1/2) := by
  have he := mid_mono h
  unfold mid at he
  unfold Crossing at hc
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num]
  unfold C g
  rw [half_pow q 1 (by norm_num), one_rpow, mul_one]
  linarith

end
end OddEnergy

open OddEnergy

theorem OMA.solution : type_of% @OMA.S_odd_exponential_energy_transition.main := by
  obtain ⟨p, ⟨hp, hp'⟩, hc⟩ := crossing_exists
  refine ⟨p, by linarith, hc, fun r hr => mid_mono.injective (hr.trans hc.symm), ?_⟩
  rintro k hk ⟨m, hm⟩ q hq
  have hm0 : 0 < m := by omega
  constructor
  · intro x hx
    have he := balanced hq hm hx
    rw [min_iff hq, he]
    constructor
    · intro h
      by_contra! hlt
      obtain ⟨y, hy⟩ := trial hq hm (1/2) (by constructor <;> norm_num)
      have h' := h y
      rw [hy] at h'
      linarith [mul_lt_mul_of_pos_left (below hc hlt) (show (0 : ℝ) < 2 * m by positivity)]
    · exact upper_q hp hp' hc hm
  · intro h x hx
    apply strict_case hp hp' hc hm hm0 h x
    obtain ⟨y, hy⟩ := trial hq hm 0 (by simp)
    rw [g0 hq, sub_zero, g1] at hy
    have h' := (min_iff hq x).mp hx y
    rw [hy] at h'
    linarith
