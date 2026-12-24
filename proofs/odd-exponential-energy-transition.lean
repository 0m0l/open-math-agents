import OMAStatements.S_odd_exponential_energy_transition
import Mathlib

noncomputable section
open OMA.S_odd_exponential_energy_transition Real Finset

def g (p x : ℝ) := 1 - exp (-(x ^ p))
def C := 1 - exp (-1)
def mid (p : ℝ) := 2 * exp (-((2 : ℝ) ^ (-p)))

lemma g0 {p : ℝ} (hp : 0 < p) : g p 0 = 0 := by
  simp [g, zero_rpow hp.ne']

lemma g1 (p : ℝ) : g p 1 = C := by simp [g, C]

lemma mid_mono : StrictMono mid := fun a b h => by simp [mid, h]

lemma crossing_exists : 1 + exp (-1) ∈ mid '' Set.Icc 1 2 := by
  have : exp (-1) = exp (-2⁻¹) ^ 2 := by rw [← exp_nat_mul]; norm_num
  refine intermediate_value_Icc one_le_two (by unfold mid; fun_prop (disch := norm_num))
    ⟨?_, ?_⟩ <;> unfold mid
  · rw [rpow_neg_one]
    nlinarith [sq_nonneg (exp (-2⁻¹) - 1)]
  · rw [rpow_neg zero_le_two, rpow_two]
    linarith [add_one_le_exp (-((2 : ℝ) ^ 2)⁻¹), exp_neg_one_lt_half]

lemma half_pow (p s : ℝ) (hs : 0 ≤ s) :
    (s / 2) ^ p = (2 : ℝ) ^ (-p) * s ^ p := by
  rw [div_rpow hs zero_le_two, rpow_neg zero_le_two]
  ring

lemma half_bound {p s : ℝ} (hp : 0 < p) (hc : Crossing p) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    g p (s / 2) + g p (s - s / 2) ≤ g p s := by
  have h := (concaveOn_rpow (rpow_nonneg hs p) (rpow_le_one hs hs' hp.le)).2
    (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (exp_pos (-1)).le) one_half_pos.le
    one_half_pos.le (add_halves 1)
  simp only [smul_eq_mul, one_rpow] at h
  unfold Crossing at hc
  rw [show (1:ℝ)/2 * 1 + 1/2 * exp (-1) = exp (-(2 ^ (-p))) by linarith,
    ← exp_mul, ← exp_mul, neg_one_mul, neg_mul, ← half_pow p s hs] at h
  rw [sub_half]
  unfold g
  linarith

/- The logarithm of the derivative of g, up to an additive constant. -/

def D (p x : ℝ) := (p - 1) * log x - x ^ p
def D₁ (p x : ℝ) := (p - 1) * x⁻¹ - p * x ^ (p - 1)
def D₂ (p x : ℝ) := (p - 1) * -(x ^ 2)⁻¹ - p * ((p - 1) * x ^ (p - 1 - 1))

lemma dD (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (D p) (D₁ p x) x ∧ HasDerivAt (D₁ p) (D₂ p x) x :=
  ⟨((hasDerivAt_log hx.ne').const_mul (p - 1)).sub
      (hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')),
    ((hasDerivAt_inv hx.ne').const_mul (p - 1)).sub
      ((hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p)⟩

lemma D₂_mono {p x y : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (hx : 0 < x) (h : x ≤ y) :
    D₂ p x ≤ D₂ p y := by
  unfold D₂
  nlinarith [mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le h 2))
      (by linarith : (0:ℝ) ≤ p - 1),
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx h (by linarith : p - 1 - 1 ≤ 0))
      (by nlinarith : 0 ≤ p * (p - 1))]

lemma log_concave {p s a : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (ha : 0 < a) :
    ConcaveOn ℝ (Set.Icc a (s / 2)) (fun t => D p t - D p (s - t)) := by
  have h (x : ℝ) (hx : x ∈ Set.Icc a (s / 2)) :=
    have u := dD p (ha.trans_le hx.1)
    have v := dD p (show 0 < s - x by linarith [hx.1, hx.2])
    And.intro (u.1.sub (v.1.comp_const_sub s x)) (u.2.sub (v.2.comp_const_sub s x).neg)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).1.hasDerivWithinAt)
    (fun x hx => (h x (interior_subset hx)).2.hasDerivWithinAt) fun x hx => ?_
  have hx' := interior_subset hx
  linarith [D₂_mono hp hp' (ha.trans_le hx'.1) (show x ≤ s - x by linarith [hx'.2])]

lemma dg (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (g p) (p * exp (D p x)) x := by
  convert! ((hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).neg.exp.const_sub 1) using 1
  simp only [Pi.neg_apply]
  unfold D
  rw [exp_sub, mul_comm (p-1), exp_mul, exp_log hx, exp_neg]
  ring

/- An interior value exceeding both boundary values would force a positive
   derivative followed by a negative derivative, contradicting concavity. -/

lemma split_bound {p s : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (hc : Crossing p)
    (hs : s ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ s / 2) :
    g p t + g p (s - t) ≤ g p s := by
  have hp0 : 0 < p := by linarith
  let F (u : ℝ) := g p u + g p (s - u)
  let d (u : ℝ) := p * (exp (D p u) - exp (D p (s - u)))
  have F0 : F 0 = g p s := by simp [F, g0 hp0]
  have Fh : F (s / 2) ≤ g p s := half_bound hp0 hc (by linarith) hs
  have fc : Continuous F := by unfold F g; fun_prop (disch := positivity)
  have fd (x : ℝ) (hx : 0 < x) (hx' : x < s / 2) : HasDerivAt F (d x) x := by
    convert! (dg p hx).add ((dg p (show 0 < s - x by linarith)).comp_const_sub s x) using 1
    unfold d
    ring
  change F t ≤ g p s
  by_contra! h
  have ht0 : 0 < t := ht.lt_of_ne (by rintro rfl; exact h.ne F0.symm)
  have hts : t < s / 2 := ht'.lt_of_ne (by rintro rfl; exact h.not_ge Fh)
  obtain ⟨a, ha, ea⟩ := exists_hasDerivAt_eq_slope F d ht0 fc.continuousOn
    fun x hx => fd x hx.1 (hx.2.trans hts)
  obtain ⟨b, hb, eb⟩ := exists_hasDerivAt_eq_slope F d hts fc.continuousOn
    fun x hx => fd x (ht0.trans hx.1) hx.2
  have da : 0 < d a := ea.symm ▸ div_pos (by linarith) (by linarith)
  have db : d b < 0 := eb.symm ▸ div_neg_of_neg_of_pos (by linarith) (by linarith)
  have la := exp_lt_exp.mp (sub_pos.mp (pos_of_mul_pos_right da hp0.le))
  have lb := exp_lt_exp.mp (sub_neg.mp (neg_of_mul_neg_right db hp0.le))
  have hab := ha.2.trans hb.1
  have hL := (log_concave (s := s) hp hp' ha.1).min_le_of_mem_Icc
    (Set.left_mem_Icc.mpr (hab.trans hb.2).le) (Set.right_mem_Icc.mpr (hab.trans hb.2).le)
    ⟨hab.le, hb.2.le⟩
  rw [sub_half] at hL
  rcases min_le_iff.1 hL with H | H <;> linarith

lemma superadd {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (hc : Crossing p)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hy' : y ≤ 1) :
    g p (y - x) ≤ g p y - g p x := by
  rcases le_total x (y / 2) with h | h
  · linarith [split_bound hp hp' hc hy' hx h]
  · have H := split_bound hp hp' hc hy' (sub_nonneg.mpr hy) (show y - x ≤ y / 2 by linarith)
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

lemma min_iff {q : ℝ} (hq : 0 < q) (x : Configuration k) :
    IsMinimizer q x ↔ ∀ y : Configuration k, total (W q y) univ ≤ total (W q x) univ := by
  have e (x : Configuration k) :
      total (W q x) univ = 2 * ((∑ i : Fin k, ∑ _j ∈ Ioi i, (1 : ℝ)) - energy q x) := by
    let f (i j : Fin k) := if i < j then W q x i j else 0
    have hf (i j : Fin k) : W q x i j = f i j + f j i := by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [f, h, h.not_gt]
      · simp [f, diagW hq]
      · simp [f, h, h.not_gt, symW q x j i]
    unfold total
    simp_rw [hf, sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i), ← two_mul]
    simp [f, W, g, energy, sum_sub_distrib, ← sum_filter, filter_lt_eq_Ioi]
  exact forall_congr' fun y => by rw [e, e]; constructor <;> intro <;> linarith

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

lemma dist_bound (f : Fin k → ℝ) (hf : ∀ i, f i ∈ Set.Icc 0 C) (m : ℕ) (S : Finset (Fin k))
    (hS : S.card = 2 * m + 1) :
    total (fun i j => |f i - f j|) S ≤ 2 * m * ((m : ℝ) + 1) * C := by
  induction m generalizing S with
  | zero =>
    obtain ⟨i, rfl⟩ := card_eq_one.mp hS
    simp [total]
  | succ m ih =>
    obtain ⟨a, ha, hmin⟩ := exists_min_image S f (card_pos.mp (by omega))
    obtain ⟨b, hb, hmax⟩ := exists_max_image (S.erase a) f
      (card_pos.mp (by rw [card_erase_of_mem ha]; omega))
    let T := (S.erase a).erase b
    have hT : T.card = 2 * m + 1 := by
      unfold T
      rw [card_erase_of_mem hb, card_erase_of_mem ha]
      omega
    have he : ∑ j ∈ T, |f a - f j| + ∑ j ∈ T, |f b - f j| = (2 * (m : ℝ) + 1) * (f b - f a) := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _j ∈ T, (f b - f a) := sum_congr rfl fun j hj => by
          rw [abs_of_nonpos (sub_nonpos.mpr (hmin j (mem_of_mem_erase (mem_of_mem_erase hj)))),
            abs_of_nonneg (sub_nonneg.mpr (hmax j (mem_of_mem_erase hj)))]
          ring
        _ = _ := by simp [hT, mul_sub]
    have hsym (i j : Fin k) : |f i - f j| = |f j - f i| := abs_sub_comm _ _
    rw [total_erase hsym (by simp) ha, total_erase hsym (by simp) hb,
      ← sum_erase_add (S.erase a) (fun j => |f a - f j|) hb,
      abs_of_nonpos (sub_nonpos.mpr (hmin b (mem_of_mem_erase hb)))]
    push_cast
    have hu : f b - f a ≤ C := by linarith [(hf b).2, (hf a).1]
    linarith [ih T hT, mul_le_mul_of_nonneg_left hu (show 0 ≤ 4 * ((m : ℝ) + 1) by positivity)]

lemma W_antitone {p q : ℝ} (hp : 0 < p) (h : p ≤ q) (x : Configuration k) (i j : Fin k) :
    W q x i j ≤ W p x i j :=
  sub_le_sub_left (exp_le_exp.2 (neg_le_neg (rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
    (abs_le.2 ⟨by linarith [(x i).2.1, (x j).2.2], by linarith [(x i).2.2, (x j).2.1]⟩)
    hp.le h))) 1

lemma upper {p q : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (hc : Crossing p) (hpq : p ≤ q)
    {m : ℕ} (hk : k = 2 * m + 1) (x : Configuration k) :
    total (W q x) univ ≤ 2 * m * ((m : ℝ) + 1) * C := by
  have h (i j : Fin k) (hij : (x j : ℝ) ≤ x i) : W q x i j ≤ |g p (x i) - g p (x j)| := by
    refine (W_antitone (by linarith) hpq x i j).trans ?_
    rw [W, abs_of_nonneg (sub_nonneg.2 hij)]
    exact (superadd hp hp' hc (x j).2.1 hij (x i).2.2).trans (le_abs_self _)
  exact (sum_le_sum fun i _ => sum_le_sum fun j _ => (le_total (x j : ℝ) (x i)).elim (h i j)
    fun hij => by rw [symW, abs_sub_comm]; exact h j i hij).trans
    (dist_bound (fun i => g p (x i)) (fun i => ⟨by simp [g, rpow_nonneg (x i).2.1],
      sub_le_sub_left (exp_le_exp.2 (neg_le_neg (rpow_le_one (x i).2.1 (x i).2.2 (by linarith)))) 1⟩) m univ
      (by simp [hk]))

lemma strict_case {p q : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (hc : Crossing p)
    {m : ℕ} (hk : k = 2 * m + 1) (hm : 0 < m) (h : p < q) (x : Configuration k)
    (hx : 2 * m * ((m : ℝ) + 1) * C ≤ total (W q x) univ) : EndpointsOnly x := by
  have hp0 : 0 < p := by linarith
  intro i
  by_contra! hi
  have h0 := lt_of_le_of_ne (x i).2.1 (Ne.symm hi.1)
  have h1 := lt_of_le_of_ne (x i).2.2 hi.2
  have he (j : Fin k) : (x i : ℝ) = x j := by
    by_contra hne
    exact hx.not_gt ((sum_lt_sum (fun a _ => sum_le_sum fun b _ => W_antitone hp0 h.le x a b)
      ⟨i, mem_univ _, sum_lt_sum (fun b _ => W_antitone hp0 h.le x i b) ⟨j, mem_univ _,
        sub_lt_sub_left (exp_lt_exp.2 (neg_lt_neg (rpow_lt_rpow_of_exponent_gt
          (abs_pos.2 (sub_ne_zero.2 hne))
          (abs_lt.2 ⟨by linarith [(x j).2.2], by linarith [(x j).2.1]⟩) h))) 1⟩⟩).trans_le
      (upper hp hp' hc le_rfl hk x))
  have : 0 < C := by simp [C]
  linarith [show 0 < 2 * m * ((m : ℝ) + 1) * C by positivity, show total (W q x) univ = 0 from
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => by simp [W, ← he a, ← he b, g0 (hp0.trans h)]]

/- Exact gains for endpoint configurations and a single movable point. -/

lemma row {q : ℝ} {x : Configuration k} {A B : Finset (Fin k)} (hd : Disjoint A B)
    (hA : ∀ i ∈ A, (x i : ℝ) = 0) (hB : ∀ i ∈ B, (x i : ℝ) = 1) (i : Fin k) :
    ∑ j ∈ A ∪ B, W q x i j = A.card * g q (x i) + B.card * g q (1 - (x i : ℝ)) := by
  simp +contextual [sum_union hd, W, hA, hB, abs_of_nonneg (x i).2.1,
    abs_of_nonpos (sub_nonpos.2 (x i).2.2)]

lemma endpoints {q : ℝ} (hq : 0 < q) {x : Configuration k}
    {A B : Finset (Fin k)} (hd : Disjoint A B)
    (hA : ∀ i ∈ A, (x i : ℝ) = 0) (hB : ∀ i ∈ B, (x i : ℝ) = 1) :
    total (W q x) (A ∪ B) = 2 * A.card * B.card * C := by
  simp +contextual [total, W, sum_union hd, hA, hB, g0 hq, g1]
  ring

lemma balanced {q : ℝ} (hq : 0 < q) {m : ℕ} (hk : k = 2 * m + 1)
    {x : Configuration k} (hx : IsBalancedEndpoint x) :
    total (W q x) univ = 2 * m * ((m : ℝ) + 1) * C := by
  let A := univ.filter fun i => (x i : ℝ) = 0
  let B := univ.filter fun i => (x i : ℝ) = 1
  have hd : Disjoint A B := disjoint_filter.2 fun _ _ h => by simp [h]
  have hu : A ∪ B = univ := by ext i; simpa [A, B] using hx.1 i
  have hs : A.card + B.card = 2 * m + 1 := by rw [← card_union_of_disjoint hd, hu]; simp [hk]
  have h : A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := hx.2
  rw [← hu, endpoints hq hd (fun i hi => (mem_filter.1 hi).2) fun i hi => (mem_filter.1 hi).2]
  rcases (show (A.card = m ∧ B.card = m + 1) ∨ (A.card = m + 1 ∧ B.card = m) by omega)
    with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> push_cast <;> ring

lemma trial {q : ℝ} (hq : 0 < q) {m : ℕ} (hk : k = 2 * m + 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : Configuration k, total (W q x) univ =
      2 * m * (m : ℝ) * C + 2 * m * (g q t + g q (1 - t)) := by
  let a : Fin k := ⟨0, by omega⟩
  let S := univ.erase a
  have hs : S.card = 2 * m := by simp [S, card_erase_of_mem, hk]
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (s := S) (n := m) (by omega)
  let B := S \ A
  have hB : B.card = m := by rw [show B = S \ A from rfl, card_sdiff_of_subset hA]; omega
  have hd : Disjoint A B := disjoint_sdiff
  have hu : A ∪ B = univ.erase a := union_sdiff_of_subset hA
  let x : Configuration k := fun i =>
    if i = a then ⟨t, ht⟩ else if i ∈ A then ⟨0, by simp⟩ else ⟨1, by simp⟩
  have ha (i) (hi : i ∈ A) : (x i : ℝ) = 0 := by
    simp [x, (mem_erase.mp (hA hi)).1, hi]
  have hb (i) (hi : i ∈ B) : (x i : ℝ) = 1 := by
    simp [B, S] at hi
    simp [x, hi]
  refine ⟨x, ?_⟩
  rw [total_erase (symW q x) (diagW hq x) (mem_univ a), ← hu, endpoints hq hd ha hb,
    row hd ha hb, hcard, hB, show (x a : ℝ) = t by simp [x]]
  ring

lemma below {p q : ℝ} (hc : Crossing p) (h : q < p) :
    C < g q (1 / 2) + g q (1 - 1 / 2) := by
  have he := mid_mono h
  unfold mid at he
  unfold Crossing at hc
  rw [sub_half]
  unfold C g
  rw [half_pow q 1 zero_le_one, one_rpow, mul_one]
  linarith

theorem OMA.solution : type_of% @OMA.S_odd_exponential_energy_transition.main := by
  obtain ⟨p, ⟨hp, hp'⟩, hc⟩ := crossing_exists
  refine ⟨p, by linarith, hc, fun r hr => mid_mono.injective (hr.trans hc.symm), ?_⟩
  rintro k hk ⟨m, hm⟩ q hq
  have hm0 : 0 < m := by omega
  refine ⟨fun x hx => ?_, fun h x hx => strict_case hp hp' hc hm hm0 h x ?_⟩
  · rw [min_iff hq, balanced hq hm hx]
    refine ⟨fun h => ?_, fun h y => upper hp hp' hc h hm y⟩
    by_contra! hlt
    obtain ⟨y, hy⟩ := trial hq hm (1 / 2) (by constructor <;> norm_num)
    linarith [h y, mul_lt_mul_of_pos_left (below hc hlt) (show (0 : ℝ) < 2 * m by positivity)]
  · obtain ⟨y, hy⟩ := trial hq hm 0 (by simp)
    rw [g0 hq, sub_zero, g1] at hy
    linarith [(min_iff hq x).1 hx y]

end
