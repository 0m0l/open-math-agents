import OMAStatements.S_caro_graswald_sharp_mean_sums

-- Original formal proof of this problem in PR 347343
-- Credit: @Hiphex
-- Independent shorter proof below
-- Credit: @yxchen-leo
-- Sharp Caro–Graswald mean sums. Independent ordered selections, loops allowed.
-- The candidate and the weaker bound d appear in the-omega-institute/trureturing#22748.
-- We use degree bounds for the arithmetic term and a separate two-square
-- estimate for the geometric term. Credit to @cenyejinxi for the statement.

open Finset OMA.S_caro_graswald_sharp_mean_sums

noncomputable section
namespace SharpMeans

variable {d : ℕ}

/- Incidences of an arbitrary set of ordered pairs. -/

def hit (q : Fin d × Fin d) (i : Fin d) : ℕ :=
  (if q.1 = i then 1 else 0) + (if q.2 = i then 1 else 0)

def deg (S : Finset (Fin d × Fin d)) (i : Fin d) : ℕ :=
  ∑ q ∈ S, hit q i

lemma count_one (S : Finset (Fin d × Fin d)) (a : Fin d × Fin d) :
    (∑ q ∈ S, if q = a then 1 else 0 : ℕ) ≤ 1 := by
  rw [sum_ite_eq']
  split <;> simp

lemma deg_one (S : Finset (Fin d × Fin d)) (i : Fin d) :
    deg S i ≤ S.card + 1 := by
  have e : ∀ q : Fin d × Fin d, hit q i ≤ 1 + if q = (i,i) then 1 else 0 := by
    rintro ⟨a,b⟩
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [hit, ha, hb]
  have w := sum_le_sum (s := S) (fun q _ => e q)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at w
  exact w.trans (Nat.add_le_add_left (count_one S _) _)

lemma deg_pair (S : Finset (Fin d × Fin d)) {i j : Fin d} (h : i ≠ j) :
    deg S i + deg S j ≤ S.card + 4 ∧ 2 * deg S i + deg S j ≤ 2 * S.card + 4 := by
  have e (q : Fin d × Fin d) :
      hit q i + hit q j ≤ 1 + (if q = (i,i) then 1 else 0) +
        (if q = (i,j) then 1 else 0) + (if q = (j,i) then 1 else 0) +
        (if q = (j,j) then 1 else 0) ∧
      2 * hit q i + hit q j ≤ 2 + 2 * (if q = (i,i) then 1 else 0) +
        (if q = (i,j) then 1 else 0) + (if q = (j,i) then 1 else 0) := by
    obtain ⟨a,b⟩ := q
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp [hit, h]
      by_cases hb' : b = j <;> simp [hit, h, h.symm, hb, hb']
    by_cases ha' : a = j
    · subst a
      by_cases hb : b = i
      · subst b
        simp [hit, h, h.symm]
      by_cases hb' : b = j <;> simp [hit, h.symm, hb, hb']
    by_cases hb : b = i
    · subst b
      simp [hit, ha, ha', h]
    by_cases hb' : b = j <;> simp [hit, ha, ha', hb, hb', h.symm]
  have a := sum_le_sum (s := S) (fun q _ => (e q).1)
  have b := sum_le_sum (s := S) (fun q _ => (e q).2)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at a b
  unfold deg
  have := count_one S (i,i)
  have := count_one S (i,j)
  have := count_one S (j,i)
  have := count_one S (j,j)
  omega

lemma arithmetic_identity (p : Fin d → ℝ) (S : Finset (Fin d × Fin d)) :
    2 * (∑ q ∈ S, arithMeanMatrix p q.1 q.2) = ∑ i, (deg S i : ℝ) * p i := by
  simp only [deg, Nat.cast_sum, sum_mul]
  rw [mul_sum, sum_comm (s := univ)]
  refine sum_congr rfl ?_
  intro q _
  simp [hit, add_mul, ite_mul, Finset.sum_add_distrib, arithMeanMatrix]
  ring

lemma weight_cap {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d))
    (N : Fin d → ℝ) (j : Fin d) (b : ℝ) (h : ∀ i, i ≠ j → N i ≤ b) :
    (∑ i, N i * p i) ≤ N j * p j + b * (1 - p j) := by
  rw [← sum_erase_add _ _ (mem_univ j), add_comm, ← hp.2,
    ← sum_erase_eq_sub (mem_univ j), mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (h i (mem_erase.mp hi).1) (hp.1 i))

lemma arithmetic_bound {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d))
    (c : Fin d) (hmax : ∀ i, p i ≤ p c) (S : Finset (Fin d × Fin d)) :
    let A := ∑ q ∈ S, arithMeanMatrix p q.1 q.2
    let h : ℝ := S.card
    A ≤ 1 + (h - 1) * p c / 2 ∨ A ≤ (h + 4) / 4 ∨ A ≤ 2 + (h - 4) * p c / 2 := by
  intro A h
  obtain ⟨j, _, hj⟩ := exists_max_image univ (deg S) ⟨c, mem_univ _⟩
  let N (i : Fin d) : ℝ := deg S i
  have hA : 2 * A = ∑ i, N i * p i := arithmetic_identity p S
  have hP := hmax j
  by_cases hs : deg S j = S.card + 1
  · left
    have he : N j = h + 1 := by simp [N, h, hs]
    have he' : 1 ≤ h := by
      by_contra! ht
      have hz : S.card = 0 := by
        have : S.card < 1 := by unfold h at ht; exact_mod_cast ht
        omega
      simp [card_eq_zero.mp hz, deg] at hs
    have k := weight_cap hp N j 2 (by
      intro i hi
      have : deg S i ≤ 2 := by have := (deg_pair S (Ne.symm hi)).2; omega
      unfold N
      exact_mod_cast this)
    rw [he] at k
    linarith only [k, hA, mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hP)]
  right
  have hz : N j ≤ h := by
    have : deg S j ≤ S.card := by have := deg_one S j; omega
    unfold N h
    exact_mod_cast this
  by_cases hb : 2 * N j ≤ h + 4
  · left
    have a : (∑ i, N i * p i) ≤ ∑ i, N j * p i := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hp.1 i)
      unfold N
      exact_mod_cast hj i hi
    rw [← mul_sum, hp.2, mul_one] at a
    linarith
  have k := weight_cap hp N j (h + 4 - N j) (by
    intro i hi
    rw [le_sub_iff_add_le]
    unfold N h
    exact_mod_cast (deg_pair S hi).1)
  by_cases hl : p j ≤ 1/2
  · left
    linarith only [k, hA, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hb)) (sub_nonneg.mpr hl)]
  right
  have w : 0 ≤ h - 4 := by linarith
  linarith only [k, hA, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (le_of_not_ge hl)),
    mul_nonneg w (sub_nonneg.mpr hP)]

/- Two squares control all contributions at one index outside the center. -/

lemma coordinate_bound {x y β t s r : ℝ} (hb : 0 < β) (ht : β * t = x ^ 2 / 2)
    (hs : 0 ≤ s) (hs' : s ≤ 2) (hr : 0 ≤ r) (hc : s + r ≤ β) :
    s * (x * y - t) + r * (y ^ 2 - t) ≤ β * y ^ 2 := by
  rcases le_total (y ^ 2) t with hy | hy
  · have e : x * y - t ≤ β * y ^ 2 / 2 := by
      apply le_of_mul_le_mul_left _ hb
      linarith only [ht, sq_nonneg (x - β*y)]
    have hw := mul_le_mul_of_nonneg_left e hs
    have hz := mul_le_mul_of_nonneg_right hs' (show 0 ≤ β * y ^ 2 / 2 by positivity)
    linarith only [hw, hz, mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hy)]
  have e : x * y - y ^ 2 ≤ x ^ 2 / 4 := by linarith only [sq_nonneg (x - 2*y)]
  linarith only [ht, mul_le_mul_of_nonneg_left e hs,
    mul_le_mul_of_nonneg_right hs' (show 0 ≤ x ^ 2 / 4 by positivity),
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hy)]

def spoke (c : Fin d) (q : Fin d × Fin d) (i : Fin d) : ℕ :=
  (if q = (c,i) then 1 else 0) + (if q = (i,c) then 1 else 0)

lemma spoke_bounds (U : Finset (Fin d × Fin d)) (c i : Fin d) :
    (∑ q ∈ U, spoke c q i) ≤ 2 ∧ (∑ q ∈ U, spoke c q i) ≤ deg U i := by
  constructor
  · unfold spoke
    rw [sum_add_distrib]
    exact Nat.add_le_add (count_one U _) (count_one U _)
  refine sum_le_sum ?_
  rintro ⟨a,b⟩ _
  unfold spoke hit
  rw [add_comm]
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

def charge (p : Fin d → ℝ) (c : Fin d) (t : ℝ) (q : Fin d × Fin d) (i : Fin d) : ℝ :=
  (hit q i : ℝ) * ((p i - t) / 2) +
  (spoke c q i : ℝ) * ((Real.sqrt (p c) * Real.sqrt (p i) - t) - (p i - t) / 2)

lemma charge_index {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d)) (c i : Fin d)
    {β t : ℝ} (hb : 0 < β) (ht : β * t = p c / 2)
    (U : Finset (Fin d × Fin d)) (hu : (U.card : ℝ) + 3 ≤ 2 * β) :
    (∑ q ∈ U, charge p c t q i) ≤ β * p i := by
  obtain ⟨ha, hk⟩ := spoke_bounds U c i
  let b : ℕ := ∑ q ∈ U, spoke c q i
  have a : (b : ℝ) ≤ 2 := by exact_mod_cast (show b ≤ 2 from ha)
  have h : (b : ℝ) ≤ deg U i := by exact_mod_cast (show b ≤ deg U i from hk)
  have e : (deg U i : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast deg_one U i
  have z := coordinate_bound (x := Real.sqrt (p c)) (y := Real.sqrt (p i))
    (t := t) (s := b) (r := ((deg U i : ℝ) - b) / 2) hb
    (by rw [Real.sq_sqrt (hp.1 c), ht]) (by positivity) a (by linarith) (by linarith)
  rw [Real.sq_sqrt (hp.1 i)] at z
  simp only [charge, sum_add_distrib, ← sum_mul, ← Nat.cast_sum]
  change (deg U i : ℝ) * _ + (b : ℝ) * _ ≤ _
  linarith only [z]

lemma charge_pair {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d)) (c : Fin d)
    (t : ℝ) (q : Fin d × Fin d) (hq : q ≠ (c,c)) :
    geomMeanMatrix p q.1 q.2 ≤ t + ∑ i ∈ univ.erase c, charge p c t q i := by
  obtain ⟨a,b⟩ := q
  by_cases ha : a = c
  · subst a
    have hb : b ≠ c := by simpa using hq
    simp [charge, hit, spoke, geomMeanMatrix, Real.sqrt_mul (hp.1 c), add_mul, ite_mul,
      Finset.sum_add_distrib, hb]
  by_cases hb : b = c
  · subst b
    simp [charge, hit, spoke, geomMeanMatrix, Real.sqrt_mul (hp.1 a), add_mul, ite_mul,
      Finset.sum_add_distrib, ha]
    linarith
  simp [charge, hit, spoke, geomMeanMatrix, Real.sqrt_mul (hp.1 a), add_mul, ite_mul,
    Finset.sum_add_distrib, ha, hb]
  linarith only [sq_nonneg (Real.sqrt (p a) - Real.sqrt (p b)),
      Real.sq_sqrt (hp.1 a), Real.sq_sqrt (hp.1 b)]

lemma off_center {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d)) (c : Fin d)
    {β t : ℝ} (hb : 0 < β) (ht : β * t = p c / 2)
    (U : Finset (Fin d × Fin d)) (hu : (U.card : ℝ) + 3 ≤ 2 * β)
    (hc : (c,c) ∉ U) :
    (∑ q ∈ U, geomMeanMatrix p q.1 q.2) ≤ U.card * t + β * (1 - p c) := by
  have e := sum_le_sum (s := U) (fun q hq =>
    charge_pair hp c t q (show q ≠ (c,c) from fun h => hc (h ▸ hq)))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm (s := U)] at e
  refine e.trans (add_le_add le_rfl ?_)
  rw [← hp.2, ← sum_erase_eq_sub (mem_univ c), mul_sum]
  exact sum_le_sum fun i _ => charge_index hp c i hb ht U hu

lemma with_center {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d)) (c : Fin d)
    (hmax : ∀ i, p i ≤ p c) (T : Finset (Fin d × Fin d)) (hn : 0 < T.card) :
    ∃ U : Finset (Fin d × Fin d), U.card + 1 = T.card ∧ (c,c) ∉ U ∧
      (∑ q ∈ T, geomMeanMatrix p q.1 q.2) ≤
        p c + ∑ q ∈ U, geomMeanMatrix p q.1 q.2 := by
  have hq : ∃ q ∈ T, (c,c) ∉ T.erase q := by
    by_cases hc : (c,c) ∈ T
    · exact ⟨(c,c), hc, notMem_erase _ _⟩
    obtain ⟨q,hq⟩ := card_pos.mp hn
    exact ⟨q, hq, fun h => hc (mem_erase.mp h).2⟩
  obtain ⟨q,hq,hc⟩ := hq
  refine ⟨T.erase q, card_erase_add_one hq, hc, ?_⟩
  rw [← add_sum_erase _ _ hq]
  refine add_le_add ?_ le_rfl
  change Real.sqrt (p q.1 * p q.2) ≤ p c
  exact (Real.sqrt_le_sqrt (mul_le_mul (hmax q.1) (hmax q.2)
    (hp.1 q.2) (hp.1 c))).trans_eq (Real.sqrt_mul_self (hp.1 c))

/- Cauchy–Schwarz on any selection and the loss after removing the central loop. -/

lemma geom_sq {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d))
    (S : Finset (Fin d × Fin d)) :
    (∑ q ∈ S, geomMeanMatrix p q.1 q.2) ^ 2 ≤
      (S.card : ℝ) * ∑ q ∈ S, p q.1 * p q.2 := by
  have z := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun q => Real.sqrt (p q.1 * p q.2))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (mul_nonneg (hp.1 _) (hp.1 _))] at z
  exact z

lemma mass_sq {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d))
    (S : Finset (Fin d × Fin d)) :
    ∑ q ∈ S, p q.1 * p q.2 ≤ 1 := by
  have z := sum_le_sum_of_subset_of_nonneg (f := fun q : Fin d × Fin d => p q.1 * p q.2)
    (subset_univ S) (fun q _ _ => mul_nonneg (hp.1 _) (hp.1 _))
  rw [← univ_product_univ, sum_product] at z
  simp only [← mul_sum, hp.2, mul_one] at z
  exact z

lemma geom_all {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d))
    (S : Finset (Fin d × Fin d)) :
    (∑ q ∈ S, geomMeanMatrix p q.1 q.2) ^ 2 ≤ S.card :=
  (geom_sq hp S).trans ((mul_le_mul_of_nonneg_left (mass_sq hp S)
    (Nat.cast_nonneg S.card)).trans_eq (mul_one _))

lemma mass_without {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d))
    (c : Fin d) (U : Finset (Fin d × Fin d)) (hc : (c,c) ∉ U) :
    ∑ q ∈ U, p q.1 * p q.2 ≤ 1 - p c ^ 2 := by
  have z := mass_sq hp (insert (c,c) U)
  rw [sum_insert hc] at z
  simp only at z
  linarith only [z]

/- Scalar consequences of the bounds. All cardinalities in this part are real. -/

def sharp (D : ℝ) : ℝ := (D + Real.sqrt (D ^ 2 - 8)) / 2

lemma sharp_eq {D : ℝ} (h : 5 ≤ D) : sharp D ^ 2 - D * sharp D + 2 = 0 := by
  have e := Real.sq_sqrt (show 0 ≤ D ^ 2 - 8 by nlinarith)
  unfold sharp
  linarith only [e]

lemma sharp_range {D : ℝ} (h : 5 ≤ D) : D - 1/2 ≤ sharp D ∧ sharp D ≤ D := by
  have e := Real.sq_sqrt (show 0 ≤ D ^ 2 - 8 by nlinarith)
  have a := Real.sqrt_nonneg (D ^ 2 - 8)
  have b : D - 1 ≤ Real.sqrt (D ^ 2 - 8) := by
    nlinarith [sq_nonneg (D - 1 - Real.sqrt (D ^ 2 - 8))]
  have c : Real.sqrt (D ^ 2 - 8) ≤ D := by
    nlinarith [sq_nonneg (D - Real.sqrt (D ^ 2 - 8))]
  unfold sharp
  constructor <;> linarith

lemma sharp_five : 91/20 < sharp 5 := by
  have e := Real.sq_sqrt (show (0 : ℝ) ≤ 5 ^ 2 - 8 by norm_num)
  have a := Real.sqrt_nonneg ((5 : ℝ) ^ 2 - 8)
  have h : 41/10 < Real.sqrt ((5 : ℝ)^2-8) := by
    by_contra! ht
    have w := mul_self_le_mul_self a ht
    rw [← sq, e] at w
    norm_num at w
  unfold sharp
  linarith only [h]

lemma scalar_large {D A P : ℝ} (hd : 5 ≤ D) (hP : 2/3 ≤ P)
    (hA : A ≤ 1 + (2*D-5-1)*P/2 ∨ A ≤ (2*D-5+4)/4 ∨ A ≤ 2+(2*D-5-4)*P/2) :
    A ≤ 1 + (D-3)*P := by
  have w := mul_nonneg (show 0 ≤ D-3 by linarith) (show 0 ≤ P-2/3 by linarith)
  rcases hA with z | z | z <;> linarith

lemma scalar_small {D A P : ℝ} (hd : 5 ≤ D) (hP : P ≤ 2/3)
    (hA : A ≤ 1 + (2*D-5-1)*P/2 ∨ A ≤ (2*D-5+4)/4 ∨ A ≤ 2+(2*D-5-4)*P/2) :
    A ≤ 2*D/3 - 1 := by
  have w := mul_nonneg (show 0 ≤ D-3 by linarith) (show 0 ≤ 2/3-P by linarith)
  have v := mul_nonneg (show 0 ≤ 2*D-9 by linarith) (show 0 ≤ 2/3-P by linarith)
  rcases hA with z | z | z <;> linarith

lemma six_bound {D G : ℝ} (hd : 6 ≤ D) (hG : G ^ 2 ≤ 2*D-5) :
    G ≤ sharp D - 2*D/3 + 1 := by
  have e := sharp_eq (show 5 ≤ D by linarith)
  obtain ⟨a,b⟩ := sharp_range (show 5 ≤ D by linarith)
  have w : 2 * D - 5 ≤ (sharp D - 2*D/3 + 1) ^ 2 := by
    have z := mul_nonneg (show 0 ≤ D-6 by linarith) (show 0 ≤ 4*D-6-3*sharp D by linarith)
    linarith only [e, z]
  exact le_of_sq_le_sq (hG.trans w) (by linarith)

lemma scalar_center {D P t : ℝ} (hd : 5 ≤ D) (ht : (sharp D - 1) * t = P / 2) :
    1 + (D-3)*P + (P + ((2*D-6)*t + (sharp D-1)*(1-P))) = sharp D := by
  have h := sharp_eq hd
  have w : (sharp D - D + 1) * (sharp D - 1) = D - 3 := by linarith
  have e : (2*D-6)*t = (sharp D - D + 1)*P := by
    calc
      (2*D-6)*t = 2 * (D-3)*t := by ring
      _ = 2 * ((sharp D - D + 1) * (sharp D - 1)) * t := by rw [w]
      _ = 2 * (sharp D - D + 1) * ((sharp D - 1) * t) := by ring
      _ = _ := by rw [ht]; ring
  rw [e]
  ring

lemma five_bound {A G P E : ℝ} (hP : P ≤ 2/3)
    (hA : A ≤ 1 + (2*5-5-1)*P/2 ∨ A ≤ (2*5-5+4)/4 ∨ A ≤ 2+(2*5-5-4)*P/2)
    (hG : G ^ 2 ≤ 2*5-5) (hE : E ^ 2 ≤ 4*(1-P^2)) (h : G ≤ P + E) :
    A + G ≤ sharp 5 := by
  have hn := sharp_five
  rcases le_total P (3/5) with hp | hp
  · have hA' : A ≤ 23/10 := by rcases hA with z | z | z <;> linarith
    have hG' : G ≤ 9/4 := by
      apply le_of_sq_le_sq _ (by norm_num)
      exact hG.trans (by norm_num)
    linarith
  have hA' := scalar_small (D := 5) (by norm_num) hP hA
  have hw : E ≤ 11/5-P := by
    apply le_of_sq_le_sq _ (by linarith)
    refine hE.trans ?_
    have z := mul_nonneg (show 0 ≤ 5*P-3 by linarith) (show 0 ≤ 25*P-7 by linarith)
    linarith only [z]
  linarith

lemma selected_bound {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d))
    (hd : 5 ≤ d) (S T : Finset (Fin d × Fin d))
    (hS : S.card = 2*d-5) (hT : T.card = 2*d-5) :
    (∑ q ∈ S, arithMeanMatrix p q.1 q.2) + (∑ q ∈ T, geomMeanMatrix p q.1 q.2)
      ≤ sharp d := by
  have hn : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨c, _, hmax⟩ := exists_max_image univ p hn
  have hm : ∀ i, p i ≤ p c := fun i => hmax i (mem_univ i)
  have hD : 5 ≤ (d : ℝ) := by exact_mod_cast hd
  have hSr : (S.card : ℝ) = 2*d-5 := by rw [hS, Nat.cast_sub (by omega)]; push_cast; rfl
  have hTr : (T.card : ℝ) = 2*d-5 := by rw [hT, Nat.cast_sub (by omega)]; push_cast; rfl
  have hA := arithmetic_bound hp c hm S
  dsimp only at hA
  rw [hSr] at hA
  obtain ⟨U,hU,hc,h⟩ := with_center hp c hm T (by omega)
  have hUr : (U.card : ℝ) = 2*d-6 := by
    rw [← hU, Nat.cast_add, Nat.cast_one] at hTr
    linarith
  rcases le_total (2/3) (p c) with hP | hP
  · have r := (sharp_range hD).1
    have hb : 0 < sharp d - 1 := by linarith
    let t : ℝ := (p c / 2) / (sharp d - 1)
    have ht : (sharp d - 1) * t = p c / 2 := mul_div_cancel₀ _ hb.ne'
    have hG := off_center hp c hb ht U (by linarith) hc
    rw [hUr] at hG
    exact (add_le_add (scalar_large hD hP hA) (h.trans (add_le_add le_rfl hG))).trans_eq
      (scalar_center hD ht)
  have hG := geom_all hp T
  rw [hTr] at hG
  by_cases hd6 : 6 ≤ d
  · have a := scalar_small hD hP hA
    have b := six_bound (by exact_mod_cast hd6 : (6 : ℝ) ≤ d) hG
    linarith only [a,b]
  have e : (d : ℝ) = 5 := by exact_mod_cast (show d = 5 by omega)
  rw [e] at hA hG hUr ⊢
  have hE := geom_sq hp U
  rw [hUr, show (2*5-6 : ℝ) = 4 by norm_num] at hE
  exact five_bound hP hA hG (hE.trans (mul_le_mul_of_nonneg_left
    (mass_without hp c U hc) (by norm_num))) h

/- Attainment at a weighted star and passage to the two independent maxima. -/

def star (c : Fin d) (L : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  insert (c,c) (({c} ×ˢ L) ∪ (L ×ˢ {c}))

lemma star_disjoint {c : Fin d} {L : Finset (Fin d)} (h : c ∉ L) :
    Disjoint ({c} ×ˢ L) (L ×ˢ {c}) := by
  rw [disjoint_left]
  intro q ha hb
  have he := mem_singleton.mp (mem_product.mp ha).1
  exact h (he ▸ (mem_product.mp hb).1)

lemma star_card {c : Fin d} {L : Finset (Fin d)} (h : c ∉ L) :
    (star c L).card = 2 * L.card + 1 := by
  rw [star, card_insert_of_notMem (by simp [h]), card_union_of_disjoint (star_disjoint h)]
  simp [two_mul]

lemma star_sum {c : Fin d} {L : Finset (Fin d)} (h : c ∉ L)
    (f : Fin d × Fin d → ℝ) (b : ℝ)
    (ef : ∀ i ∈ L, f (c,i) + f (i,c) = b) :
    (∑ q ∈ star c L, f q) = f (c,c) + L.card * b := by
  rw [star, sum_insert (by simp [h]), sum_union (star_disjoint h),
    sum_product, sum_product, sum_singleton]
  simp only [sum_singleton, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
  exact congrArg _ (sum_congr rfl ef)

lemma top_attained (M : Matrix (Fin d) (Fin d) ℝ)
    {h : ℕ} {U : Finset (Fin d × Fin d)} (hU : U.card = h) :
    ∃ S : Finset (Fin d × Fin d), S.card = h ∧ topSum h M = (∑ q ∈ S, M q.1 q.2) ∧
      (∑ q ∈ U, M q.1 q.2) ≤ topSum h M := by
  let F (S : Finset (Fin d × Fin d)) := ∑ q ∈ S, M q.1 q.2
  have hu : U ∈ univ.powersetCard h := mem_powersetCard.mpr ⟨subset_univ _, hU⟩
  obtain ⟨S, hs, hf⟩ := exists_max_image _ F ⟨U, hu⟩
  have e := (mem_powersetCard.mp hs).2
  have w : IsGreatest {x : ℝ | ∃ V : Finset (Fin d × Fin d), V.card = h ∧ x = F V}
      (F S) := by
    refine ⟨⟨S, e, rfl⟩, ?_⟩
    rintro _ ⟨V,hV,rfl⟩
    exact hf V (mem_powersetCard.mpr ⟨subset_univ _, hV⟩)
  have a : topSum h M = F S := w.csSup_eq
  exact ⟨S, e, a, (hf U hu).trans_eq a.symm⟩

lemma upper {p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d)) (hd : 5 ≤ d)
    {U : Finset (Fin d × Fin d)} (hU : U.card = 2*d-5) :
    topSum (2*d-5) (arithMeanMatrix p) + topSum (2*d-5) (geomMeanMatrix p) ≤ sharp d := by
  obtain ⟨S,hS,e,_⟩ := top_attained (arithMeanMatrix p) hU
  obtain ⟨T,hT,f,_⟩ := top_attained (geomMeanMatrix p) hU
  rw [e,f]
  exact selected_bound hp hd S T hS hT

lemma star_value {p : Fin d → ℝ} {c : Fin d} {L : Finset (Fin d)} (hc : c ∉ L)
    {b W : ℝ} (hb : 0 ≤ b) (hw : 0 < W) (hp : p c = b^2/W) (hq : ∀ i ∈ L, p i = 1/W) :
    (∑ q ∈ star c L, arithMeanMatrix p q.1 q.2) +
      (∑ q ∈ star c L, geomMeanMatrix p q.1 q.2) =
    ((L.card + 2 : ℝ)*b^2 + 2*L.card*b + L.card) / W := by
  have e := star_sum hc (fun q => arithMeanMatrix p q.1 q.2) (b^2/W+1/W) (by
    intro i hi
    simp [arithMeanMatrix, hp, hq i hi]
    ring)
  have f := star_sum hc (fun q => geomMeanMatrix p q.1 q.2) (2*b/W) (by
    intro i hi
    have z : Real.sqrt (b^2/W * (1/W)) = b/W := by
      rw [show b^2/W * (1/W) = (b/W)^2 by ring, Real.sqrt_sq (by positivity)]
    simp only [geomMeanMatrix, Matrix.of_apply, hp, hq i hi]
    rw [mul_comm (1/W), z]
    ring)
  rw [e, f]
  simp only [arithMeanMatrix, geomMeanMatrix, Matrix.of_apply, hp,
    Real.sqrt_mul_self (show 0 ≤ b^2/W by positivity)]
  ring

lemma value_eq {D : ℝ} (hd : 5 ≤ D) :
    let b := sharp D - 1
    ((D-3+2)*b^2 + 2*(D-3)*b + (D-3)) / (b^2 + (D-3)) = sharp D := by
  intro b
  have hm : 0 < D-3 := by linarith
  rw [div_eq_iff (show b^2 + (D-3) ≠ 0 by positivity)]
  have e := sharp_eq hd
  unfold b
  linarith only [e, congrArg (fun z : ℝ => z * sharp D) e]

lemma lower (hd : 5 ≤ d) (c : Fin d) (L : Finset (Fin d))
    (hc : c ∉ L) (hL : L.card = d-3) :
    ∃ p ∈ stdSimplex ℝ (Fin d), sharp d =
      topSum (2*d-5) (arithMeanMatrix p) + topSum (2*d-5) (geomMeanMatrix p) := by
  have hD : 5 ≤ (d : ℝ) := by exact_mod_cast hd
  have hM : (L.card : ℝ) = (d : ℝ)-3 := by rw [hL, Nat.cast_sub (by omega)]; norm_num
  have hm : 0 < (L.card : ℝ) := by linarith
  let b := sharp d - 1
  have hb : 0 ≤ b := by unfold b; linarith [(sharp_range hD).1]
  let W : ℝ := b ^ 2 + L.card
  have hw : 0 < W := by unfold W; positivity
  let p (i : Fin d) : ℝ :=
    (if i = c then b^2/W else 0) + (if i ∈ L then 1/W else 0)
  have he : p c = b^2/W := by simp [p, hc]
  have hf : ∀ i ∈ L, p i = 1/W := by
    intro i hi
    have hh : i ≠ c := fun h => hc (h ▸ hi)
    simp [p, hi, hh]
  have hp : p ∈ stdSimplex ℝ (Fin d) := by
    constructor
    · intro i
      unfold p
      split_ifs <;> positivity
    simp only [p, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul]
    field_simp
    unfold W
    ring
  have hU : (star c L).card = 2*d-5 := by rw [star_card hc]; omega
  refine ⟨p, hp, le_antisymm ?_ (upper hp hd hU)⟩
  obtain ⟨_,_,_,a⟩ := top_attained (arithMeanMatrix p) hU
  obtain ⟨_,_,_,g⟩ := top_attained (geomMeanMatrix p) hU
  apply le_trans _ (add_le_add a g)
  rw [star_value hc hb hw he hf]
  unfold W
  rw [hM]
  exact le_of_eq (value_eq hD).symm

theorem exact_maximum :
    ∀ d : ℕ, 5 ≤ d →
      IsGreatest
        {x : ℝ | ∃ p ∈ stdSimplex ℝ (Fin d),
          x = topSum (2 * d - 5) (arithMeanMatrix p) + topSum (2 * d - 5) (geomMeanMatrix p)}
        (((d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 - 8)) / 2) := by
  intro d hd
  let c : Fin d := ⟨0, by omega⟩
  have hn : d-3 ≤ (univ.erase c).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨L,hl,hL⟩ := exists_subset_card_eq hn
  have hc : c ∉ L := fun h => (notMem_erase _ _) (hl h)
  refine ⟨lower hd c L hc hL, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact upper (U := star c L) hp hd (by rw [star_card hc]; omega)

end SharpMeans
end

theorem OMA.solution : type_of% @OMA.S_caro_graswald_sharp_mean_sums.main := by
  exact SharpMeans.exact_maximum
