import OMAStatements.S_mo_432225
import Mathlib

open OMA.S_mo_432225 Polynomial
namespace OMA.Malkoun

lemma pos {u v : ℂ} (h : (u,v) ≠ (0,0)) :
    0 < Complex.normSq u + Complex.normSq v := by
  by_cases hu : u = 0
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
      (Complex.normSq_pos.mpr fun hv => h (Prod.ext hu hv))
  exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hu) (Complex.normSq_nonneg _)

lemma squares (u v : ℂ) :
    (hopfMap u v 0)^2 + (hopfMap u v 1)^2 + (hopfMap u v 2)^2 =
    (Complex.normSq u + Complex.normSq v)^2 := by
  change (2 * (u * star v).re)^2 + (2 * (u * star v).im)^2 +
    (Complex.normSq u - Complex.normSq v)^2 = _
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma hopf_ne {u v : ℂ} (h : (u,v) ≠ (0,0)) : hopfMap u v ≠ 0 := by
  intro e
  have he := squares u v
  rw [e] at he
  simp only [Pi.zero_apply] at he
  nlinarith [pos h]

lemma anti (u v : ℂ) : hopfMap (-star v) (star u) = -hopfMap u v := by
  funext i
  fin_cases i <;> simp [hopfMap, Complex.normSq_apply] <;> ring

lemma anti_ne {u v : ℂ} (h : (u,v) ≠ (0,0)) : (-star v, star u) ≠ (0,0) := by
  simpa [Prod.mk.injEq, and_comm] using h

lemma north (w : Fin 3 → ℝ) (hw : w ≠ 0) (hz : 0 ≤ w 2) :
    ∃ u v : ℂ, (u,v) ≠ (0,0) ∧ hopfMap u v = w := by
  have hp : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    by_contra! h
    apply hw
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  let r := Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
  have hr : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt hp.le
  have hp' : 0 < (r + w 2) / 2 := half_pos (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hp) hz)
  let a := Real.sqrt ((r + w 2) / 2)
  have ha : a ^ 2 = (r + w 2) / 2 := Real.sq_sqrt hp'.le
  have hn : a ≠ 0 := (Real.sqrt_pos.mpr hp').ne'
  refine ⟨⟨a,0⟩, ⟨w 0 / (2*a), -(w 1 / (2*a))⟩, ?_, ?_⟩
  · exact fun e => hn (congrArg (fun p : ℂ × ℂ => p.1.re) e)
  funext i
  fin_cases i
  · change 2 * (a * (w 0 / (2*a)) - 0 * - -(w 1 / (2*a))) = w 0
    field_simp
    ring
  · change 2 * (a * - -(w 1 / (2*a)) + 0 * (w 0 / (2*a))) = w 1
    field_simp
    ring
  · change a*a + 0*0 - (w 0 / (2*a) * (w 0 / (2*a)) +
      -(w 1 / (2*a)) * -(w 1 / (2*a))) = w 2
    field_simp
    linear_combination hr + (4*a^2 + 2*r - 2*w 2) * ha

lemma lift_exists (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    ∃ u v : ℂ, (u,v) ≠ (0,0) ∧ hopfMap u v = w := by
  rcases le_total 0 (w 2) with h | h
  · exact north w hw h
  obtain ⟨u,v,hv,e⟩ := north (-w) (neg_ne_zero.mpr hw) (neg_nonneg.mpr h)
  exact ⟨_, _, anti_ne hv, by rw [anti, e, neg_neg]⟩

lemma unique_factor {u v a b : ℂ} (h : (u,v) ≠ (0,0)) (k : (a,b) ≠ (0,0))
    (e : hopfMap u v = hopfMap a b) : PolyProjEq (hopfFactor u v) (hopfFactor a b) := by
  have hs := squares u v
  rw [e, squares] at hs
  have hd : Complex.normSq u - Complex.normSq v = Complex.normSq a - Complex.normSq b :=
    congrFun e 2
  have hn : Complex.normSq v = Complex.normSq b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h' | h' <;> linarith [pos h, pos k]
  have hc : u * star v = a * star b := by
    have hr : 2 * (u * star v).re = 2 * (a * star b).re := congrFun e 0
    have hi : 2 * (u * star v).im = 2 * (a * star b).im := congrFun e 1
    exact Complex.ext (by linarith) (by linarith)
  by_cases hv : v = 0
  · have hb : b = 0 := Complex.normSq_eq_zero.mp (by rw [← hn, hv, Complex.normSq_zero])
    have hu : u ≠ 0 := fun h' => h (Prod.ext h' hv)
    have ha : a ≠ 0 := fun h' => k (Prod.ext h' hb)
    refine ⟨a/u, div_ne_zero ha hu, ?_⟩
    simp only [hopfFactor, hv, hb, map_zero, sub_zero, ← mul_assoc, ← map_mul,
      div_mul_cancel₀ _ hu]
  have hb : b ≠ 0 := by
    intro he
    exact hv (Complex.normSq_eq_zero.mp (by rw [hn, he, Complex.normSq_zero]))
  have he : v * star v = b * star b := by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, hn]
  have hcross : b * u = a * v := by
    apply mul_right_cancel₀ (show star v ≠ 0 by simpa)
    linear_combination b * hc - a * he
  have hdiv : b / v * u = a := by rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hv]
  refine ⟨b/v, div_ne_zero hb hv, ?_⟩
  rw [hopfFactor, hopfFactor, mul_sub, ← mul_assoc, ← map_mul, hdiv, ← map_mul,
    div_mul_cancel₀ _ hv]

lemma coeff0 (u v : ℂ) : (hopfFactor u v).coeff 0 = -v := by simp [hopfFactor]
lemma coeff1 (u v : ℂ) : (hopfFactor u v).coeff 1 = u := by simp [hopfFactor]

lemma indep {u v : ℂ} (h : (u,v) ≠ (0,0)) (c d : ℂ)
    (e : C c * hopfFactor u v + C d * hopfFactor (-star v) (star u) = 0) :
    c = 0 ∧ d = 0 := by
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) e
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) e
  simp only [coeff_add, coeff_C_mul, coeff0, coeff1, coeff_zero] at h1 h0
  have hn : u * star u + v * star v ≠ 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
      ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (pos h).ne'
  constructor
  · apply mul_right_cancel₀ hn
    linear_combination star u * h1 - star v * h0
  · apply mul_right_cancel₀ hn
    linear_combination -v * h1 - u * h0

def spin (g : SU2) (p : ℂ × ℂ) : ℂ × ℂ :=
  (g.a * p.1 + g.b * p.2, -star g.b * p.1 + star g.a * p.2)

lemma spin_ne (g : SU2) {p : ℂ × ℂ} (h : p ≠ (0,0)) : spin g p ≠ (0,0) := by
  have he : g.a * star g.a + g.b * star g.b = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add,
      g.det_one, Complex.ofReal_one]
  intro hz
  have h1 := congrArg Prod.fst hz
  have h2 := congrArg Prod.snd hz
  simp only [spin] at h1 h2
  apply h
  apply Prod.ext
  · change p.1 = 0
    linear_combination star g.a * h1 - g.b * h2 - p.1 * he
  · change p.2 = 0
    linear_combination star g.b * h1 + g.a * h2 - p.2 * he

set_option maxHeartbeats 800000 in
lemma spin_map (g : SU2) (p : ℂ × ℂ) :
    hopfMap (spin g p).1 (spin g p).2 = su2Ad g (hopfMap p.1 p.2) := by
  funext i
  fin_cases i <;>
    simp [spin, su2Ad, hopfMap, Complex.normSq_apply, sq] <;> ring

lemma adj_ne (g : SU2) {w : Fin 3 → ℝ} (h : w ≠ 0) : su2Ad g w ≠ 0 := by
  obtain ⟨u,v,hv,rfl⟩ := lift_exists w h
  rw [← spin_map g (u,v)]
  exact hopf_ne (spin_ne g hv)

lemma adj_linear (g : SU2) (a : ℝ) (u v : Fin 3 → ℝ) :
    su2Ad g (fun j => a * u j + v j) = fun j => a * su2Ad g u j + su2Ad g v j := by
  funext i
  fin_cases i <;> simp [su2Ad, sq] <;> ring

variable {r : ℕ}
lemma eval_spin (g : SU2) (α : Fin r → ℝ) (x : CartanTriple r) :
    evalRoot α (su2ActTriple g x) = su2Ad g (evalRoot α x) := by
  unfold evalRoot dot su2ActTriple
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty =>
    funext j
    fin_cases j <;> simp [su2Ad]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [adj_linear g (α a) (fun j => x j a) (fun j => ∑ i ∈ s, α i * x j i), ← ih]

lemma act_sum {ι : Type*} (g : SU2) (d : ℕ) (s : Finset ι) (f : ι → ℂ[X]) :
    su2PolyAct g d (∑ i ∈ s, f i) = ∑ i ∈ s, su2PolyAct g d (f i) := by
  simp only [su2PolyAct, finsetSum_coeff, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma act_term (g : SU2) (c : ℂ) {k d : ℕ} (h : k ≤ d) :
    su2PolyAct g d (C c * X^k) =
      C c * (C g.a * X + C (star g.b)) ^ k * (C (-g.b) * X + C (star g.a)) ^ (d-k) := by
  unfold su2PolyAct
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
  · simp
  intro j _ hj
  simp [hj]

lemma act_mul (g : SU2) {P Q : ℂ[X]} {d e : ℕ} (hp : P.natDegree ≤ d)
    (hq : Q.natDegree ≤ e) :
    su2PolyAct g (d+e) (P*Q) = su2PolyAct g d P * su2PolyAct g e Q := by
  conv_lhs =>
    rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),
      Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)]
    simp only [Finset.sum_mul, Finset.mul_sum, act_sum]
  conv_rhs =>
    simp only [su2PolyAct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [mul_mul_mul_comm (C _) (X^i), ← map_mul, ← pow_add,
    act_term g _ (show i + j ≤ d + e by omega),
    show d + e - (i + j) = d - i + (e - j) by omega, map_mul, pow_add, pow_add]
  ring

lemma act_factor (g : SU2) (p : ℂ × ℂ) :
    su2PolyAct g 1 (hopfFactor p.1 p.2) = hopfFactor (spin g p).1 (spin g p).2 := by
  simp only [su2PolyAct, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff0, coeff1]
  simp [hopfFactor, spin]
  ring

lemma factor_deg (u v : ℂ) : (hopfFactor u v).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  exact natDegree_mul_le.trans (by simp)

lemma factor_ne {u v : ℂ} (h : (u,v) ≠ (0,0)) : hopfFactor u v ≠ 0 := by
  intro he
  apply h
  apply Prod.ext
  · simpa [coeff1] using congrArg (fun p : ℂ[X] => p.coeff 1) he
  · simpa [coeff0] using congrArg (fun p : ℂ[X] => p.coeff 0) he

lemma pow_deg (u v : ℂ) (n : ℕ) : (hopfFactor u v ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n (factor_deg u v))

lemma act_pow (g : SU2) (p : ℂ × ℂ) (n : ℕ) :
    su2PolyAct g n (hopfFactor p.1 p.2 ^ n) =
    hopfFactor (spin g p).1 (spin g p).2 ^ n := by
  induction n with
  | zero => simp [su2PolyAct]
  | succ n ih =>
    rw [pow_succ, pow_succ, act_mul g (pow_deg _ _ _) (factor_deg _ _), ih, act_factor]

lemma prod_deg (s : Finset (Fin r → ℝ)) (L : (Fin r → ℝ) → ℂ × ℂ) (f : (Fin r → ℝ) → ℕ) :
    (∏ a ∈ s, hopfFactor (L a).1 (L a).2 ^ f a).natDegree ≤ ∑ a ∈ s, f a :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => pow_deg _ _ _)

lemma act_prod (g : SU2) (s : Finset (Fin r → ℝ)) (L : (Fin r → ℝ) → ℂ × ℂ)
    (f : (Fin r → ℝ) → ℕ) :
    su2PolyAct g (∑ a ∈ s, f a) (∏ a ∈ s, hopfFactor (L a).1 (L a).2 ^ f a) =
      ∏ a ∈ s, hopfFactor (spin g (L a)).1 (spin g (L a)).2 ^ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [su2PolyAct]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      act_mul g (pow_deg _ _ _) (prod_deg s L f), act_pow, ih]

lemma table_eq {R : RootSys r} {x : CartanTriple r} {L K : (Fin r → ℝ) → ℂ × ℂ}
    (hl : IsHopfLiftTable R x L) (hk : IsHopfLiftTable R x K) (v : Fin r → ℝ) :
    PolyProjEq (malkounPoly R L v) (malkounPoly R K v) := by
  classical
  have he : ∀ a ∈ R.roots, ∃ c : ℂ, c ≠ 0 ∧
      hopfFactor (K a).1 (K a).2 = C c * hopfFactor (L a).1 (L a).2 :=
    fun a ha => unique_factor (hl a ha).1 (hk a ha).1 ((hl a ha).2.trans (hk a ha).2.symm)
  choose! c hc h using he
  refine ⟨∏ a ∈ R.roots, c a ^ posWeightExp a v,
    Finset.prod_ne_zero_iff.mpr (fun a ha => pow_ne_zero _ (hc a ha)), ?_⟩
  rw [map_prod, malkounPoly, malkounPoly, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a ha => by rw [h a ha, mul_pow, map_pow]

lemma dot_sym (u v : Fin r → ℝ) : dot u v = dot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_refl (a u v : Fin r → ℝ) :
    dot (rootRefl a u) v = dot u v - 2 * dot a u / dot a a * dot a v := by
  simp only [rootRefl, dot, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

lemma refl_inv (a u : Fin r → ℝ) (ha : a ≠ 0) : rootRefl a (rootRefl a u) = u := by
  have hn : dot a a ≠ 0 := by
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => a i * a i) (fun i _ => mul_self_nonneg _)).mp he
    exact ha (funext fun i => mul_self_eq_zero.mp (hz i (Finset.mem_univ _)))
  have hd : dot a (rootRefl a u) = -dot a u := by
    rw [dot_sym, dot_refl, dot_sym u a, div_mul_cancel₀ _ hn]
    ring
  funext i
  rw [rootRefl, hd, rootRefl]
  ring

lemma refl_dot (a u v : Fin r → ℝ) (ha : a ≠ 0) :
    dot (rootRefl a u) (rootRefl a v) = dot u v := by
  have adj (x y : Fin r → ℝ) : dot (rootRefl a x) y = dot x (rootRefl a y) := by
    rw [dot_refl, dot_sym x (rootRefl a y), dot_refl, dot_sym y x]
    ring
  rw [adj, refl_inv a v ha]

variable {R : RootSys r}

lemma append_act (w t : WeylWord R) (u : Fin r → ℝ) :
    weylAct (w ++ t) u = weylAct w (weylAct t u) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append, weylAct, ih]

lemma inv_act (w : WeylWord R) (u : Fin r → ℝ) :
    weylAct (weylInv w) (weylAct w u) = u := by
  unfold weylInv
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, append_act]
    simp only [weylAct, refl_inv _ _ (R.nonzero a.1 a.2), ih]

lemma act_inv (w : WeylWord R) (u : Fin r → ℝ) :
    weylAct w (weylAct (weylInv w) u) = u := by
  simpa [weylInv] using inv_act (weylInv w) u

lemma act_dot (w : WeylWord R) (u v : Fin r → ℝ) :
    dot (weylAct w u) (weylAct w v) = dot u v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [weylAct, weylAct, refl_dot _ _ _ (R.nonzero a.1 a.2), ih]

lemma act_mem (w : WeylWord R) (a : Fin r → ℝ) (ha : a ∈ R.roots) :
    weylAct w a ∈ R.roots := by
  induction w with
  | nil => exact ha
  | cons b w ih => exact R.refl_mem b.1 b.2 _ ih

lemma eval_act (w : WeylWord R) (x : CartanTriple r) (a : Fin r → ℝ) :
    evalRoot a (weylActTriple w x) = evalRoot (weylAct (weylInv w) a) x := by
  funext j
  unfold evalRoot weylActTriple
  rw [← act_dot (weylInv w) a (weylAct w (x j)), inv_act]

lemma deg_act (w : WeylWord R) (u : Fin r → ℝ) :
    malkounDeg R (weylAct w u) = malkounDeg R u := by
  symm
  unfold malkounDeg
  refine Finset.sum_nbij' (weylAct w) (weylAct (weylInv w)) (act_mem w)
    (act_mem _) (fun a _ => inv_act w a) (fun a _ => act_inv w a) ?_
  intro a _
  simp only [posWeightExp, act_dot]

lemma poly_act (w : WeylWord R) (L : (Fin r → ℝ) → ℂ × ℂ) (u : Fin r → ℝ) :
    malkounPoly R (L ∘ weylAct w) (weylAct (weylInv w) u) = malkounPoly R L u := by
  unfold malkounPoly
  refine Finset.prod_nbij' (weylAct w) (weylAct (weylInv w)) (act_mem w)
    (act_mem _) (fun a _ => inv_act w a) (fun a _ => act_inv w a) ?_
  intro a _
  simp only [Function.comp_apply, posWeightExp, act_dot]
  rw [← act_dot w a (weylAct (weylInv w) u), act_inv]

variable {n : ℕ} {i j : Fin n}

lemma memA {a : Fin n → ℝ} :
    a ∈ rootsA n ↔ ∃ i j : Fin n, i ≠ j ∧ rootA n i j = a := by
  simp [rootsA, Finset.mem_offDiag]

lemma root_dot (i j : Fin n) (v : Fin n → ℝ) : dot (rootA n i j) v = v i - v j := by
  simp [dot, rootA, stdBasis, sub_mul, Finset.sum_sub_distrib]

lemma pairing (h : i ≠ j) (v : Fin n → ℝ) :
    2 * dot (rootA n i j) v / dot (rootA n i j) (rootA n i j) = v i - v j := by
  rw [root_dot, root_dot]
  norm_num [rootA, stdBasis, h, h.symm]

lemma swap_refl (h : i ≠ j) (v : Fin n → ℝ) :
    rootRefl (rootA n i j) v = fun k => v (Equiv.swap i j k) := by
  funext k
  rw [rootRefl, pairing h]
  by_cases hi : k = i
  · subst k
    simp [rootA, stdBasis, h]
  by_cases hj : k = j
  · subst k
    simp [rootA, stdBasis, h.symm]
  simp [rootA, stdBasis, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

noncomputable def systemA (n : ℕ) : RootSys n where
  roots := rootsA n
  nonzero := by
    intro a ha
    obtain ⟨i,j,h,rfl⟩ := memA.mp ha
    intro e
    simpa [rootA, stdBasis, h] using congrFun e i
  refl_mem := by
    intro a ha b hb
    obtain ⟨i,j,h,rfl⟩ := memA.mp ha
    obtain ⟨p,q,hpq,rfl⟩ := memA.mp hb
    refine memA.mpr ⟨Equiv.swap i j p, Equiv.swap i j q,
      (Equiv.swap i j).injective.ne hpq, ?_⟩
    rw [swap_refl h]
    funext k
    simp only [rootA, stdBasis, Equiv.swap_apply_eq_iff]
  pair_int := by
    intro a ha b hb
    obtain ⟨i,j,h,rfl⟩ := memA.mp ha
    obtain ⟨p,q,_,rfl⟩ := memA.mp hb
    rw [pairing h]
    let f := fun k : Fin n => (if k = p then (1 : ℤ) else 0) - (if k = q then 1 else 0)
    exact ⟨f i - f j, by simp [f, rootA, stdBasis, apply_ite Int.cast]⟩

lemma integralA (k : Fin n) : IsIntegralWeight (systemA n) (stdBasis n k) := by
  intro a ha
  obtain ⟨i,j,h,rfl⟩ := memA.mp ha
  rw [pairing h]
  refine ⟨(if i = k then (1 : ℤ) else 0) - (if j = k then 1 else 0), ?_⟩
  simp [stdBasis, apply_ite Int.cast]

lemma orbitA (i j : Fin n) : ∃ w : WeylWord (systemA n),
    weylAct w (stdBasis n i) = stdBasis n j := by
  by_cases h : i = j
  · subst j
    exact ⟨[], rfl⟩
  refine ⟨[⟨rootA n i j, memA.mpr ⟨i,j,h,rfl⟩⟩], ?_⟩
  rw [weylAct, weylAct, swap_refl h]
  funext k
  simp only [stdBasis, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

lemma expA (h : i ≠ j) (k : Fin n) :
    posWeightExp (rootA n i j) (stdBasis n k) = if i = k then 1 else 0 := by
  rw [posWeightExp, pairing h]
  by_cases hi : i = k
  · subst k
    simp [stdBasis, h.symm]
  by_cases hj : j = k <;> norm_num [stdBasis, hi, hj]

lemma injA (k : Fin n) : Function.Injective (rootA n k) := by
  intro i j e
  by_contra h
  have he := congrFun e i
  simp [rootA, stdBasis, h] at he

lemma supportA (k : Fin n) :
    (systemA n).roots.filter (fun a => posWeightExp a (stdBasis n k) ≠ 0) =
      (Finset.univ.erase k).image (rootA n k) := by
  classical
  ext a
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨ha,hp⟩
    obtain ⟨i,j,h,rfl⟩ := memA.mp ha
    by_cases hi : i = k
    · subst k
      exact ⟨j, by simp [h.symm], rfl⟩
    simp [expA h, hi] at hp
  · rintro ⟨j,hj,rfl⟩
    have h := (Finset.mem_erase.mp hj).1.symm
    exact ⟨memA.mpr ⟨k,j,h,rfl⟩, by simp [expA h]⟩

lemma degA (k : Fin n) : malkounDeg (systemA n) (stdBasis n k) = n - 1 := by
  classical
  unfold malkounDeg
  rw [← Finset.sum_filter_ne_zero, supportA, Finset.sum_image (injA k).injOn]
  calc
    _ = ∑ _j ∈ Finset.univ.erase k, (1 : ℕ) := by
      exact Finset.sum_congr rfl fun j hj => by
        simp [expA (Finset.mem_erase.mp hj).1.symm]
    _ = n - 1 := by simp

lemma polyA (L : (Fin n → ℝ) → ℂ × ℂ) (k : Fin n) :
    malkounPoly (systemA n) L (stdBasis n k) =
    ∏ j ∈ Finset.univ.erase k, hopfFactor (L (rootA n k j)).1 (L (rootA n k j)).2 := by
  classical
  unfold malkounPoly
  rw [← Finset.prod_filter_of_ne (p := fun a => posWeightExp a (stdBasis n k) ≠ 0)
    (by intro a _ ha e; simp [e] at ha), supportA, Finset.prod_image (injA k).injOn]
  exact Finset.prod_congr rfl fun j hj => by simp [expA (Finset.mem_erase.mp hj).1.symm]

lemma indepA (x : CartanTriple 2) (L : (Fin 2 → ℝ) → ℂ × ℂ)
    (hl : IsHopfLiftTable (systemA 2) x L) (c d : ℂ)
    (e : C c * malkounPoly (systemA 2) L (stdBasis 2 0) +
      C d * malkounPoly (systemA 2) L (stdBasis 2 1) = 0) : c = 0 ∧ d = 0 := by
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [polyA, polyA, h0, h1, Finset.prod_singleton, Finset.prod_singleton] at e
  have ha := hl (rootA 2 0 1) (memA.mpr ⟨0,1,by decide,rfl⟩)
  have hb := hl (rootA 2 1 0) (memA.mpr ⟨1,0,by decide,rfl⟩)
  have he : -evalRoot (rootA 2 0 1) x = evalRoot (rootA 2 1 0) x := by
    funext j
    simp [evalRoot, root_dot]
  obtain ⟨t,ht,et⟩ := unique_factor (anti_ne ha.1) hb.1 (by rw [anti, ha.2, hb.2, he])
  rw [et, ← mul_assoc, ← map_mul] at e
  obtain ⟨hc,hd⟩ := indep ha.1 c (d*t) e
  exact ⟨hc, (mul_eq_zero.mp hd).resolve_right ht⟩

end OMA.Malkoun

open OMA.Malkoun

theorem OMA.solution : type_of% @OMA.S_mo_432225.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    refine ⟨lift_exists w hw, ?_, ?_⟩
    · intro u v a b h k e f
      exact unique_factor h k (e.trans f.symm)
    · intro u v h e
      exact ⟨by rw [anti, e], indep h⟩
  · intro r R lam _ x hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · classical
      have exists_pair : ∀ a ∈ R.roots, ∃ p : ℂ × ℂ,
          p ≠ (0,0) ∧ hopfMap p.1 p.2 = evalRoot a x := by
        intro a ha
        obtain ⟨u,v,h,e⟩ := lift_exists _ (hx a ha)
        exact ⟨(u,v),h,e⟩
      choose! L h using exists_pair
      exact ⟨L,h⟩
    · intro L K h k w
      exact table_eq h k _
    · intro L h w
      refine ⟨deg_act w lam, Finset.prod_ne_zero_iff.mpr
        (fun a ha => pow_ne_zero _ (factor_ne (h a ha).1)), ?_⟩
      rw [← deg_act w lam]
      exact prod_deg R.roots L (fun a => posWeightExp a (weylAct w lam))
    · intro w
      constructor
      · intro a ha
        rw [eval_act]
        exact hx _ (act_mem _ a ha)
      intro L K h k t
      rw [append_act, ← poly_act w K (weylAct t lam)]
      apply table_eq h
      intro a ha
      have hk := k _ (act_mem w a ha)
      rw [eval_act, inv_act] at hk
      exact hk
    · intro g
      constructor
      · intro a ha
        rw [eval_spin]
        exact adj_ne g (hx a ha)
      intro L K h k t
      rw [← deg_act t lam]
      have he : su2PolyAct g (malkounDeg R (weylAct t lam)) (malkounPoly R L (weylAct t lam)) =
          malkounPoly R (spin g ∘ L) (weylAct t lam) :=
        act_prod g R.roots L (fun a => posWeightExp a (weylAct t lam))
      rw [he]
      refine table_eq ?_ k _
      intro a ha
      refine ⟨spin_ne g (h a ha).1, ?_⟩
      rw [Function.comp_apply, spin_map, (h a ha).2, eval_spin]
  · intro n hn
    refine ⟨systemA n, rfl, integralA _, orbitA _, degA, fun _ L _ _ => polyA L, ?_⟩
    intro he
    subst n
    exact fun x L _ hl => indepA x L hl
