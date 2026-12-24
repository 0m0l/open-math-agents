import OMAReductions.R_mo_419965_R1

open OMA.S_mo_419965 Filter Topology
namespace PositiveMass
noncomputable section
variable {t : ℝ}

def a (t : ℝ) (k : ℕ) := (-1 : ℝ)^k * t^(k.choose 2) / qPochhammer t k

lemma az (t : ℝ) : a t 0 = 1 := by simp [a, qPochhammer]

lemma recA (ht : 0 < t) (hu : t < 1) (k : ℕ) :
    a t (k+1) * (1 - t^(k+1)) = -(a t k * t^k) := by
  have hn := (sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.succ_ne_zero k))).ne'
  unfold a qPochhammer
  rw [Finset.prod_Icc_succ_top (by omega), Nat.choose_succ_succ, Nat.choose_one_right,
    pow_add, pow_succ (-1 : ℝ), ← div_div, div_mul_cancel₀ _ hn]
  ring

lemma sa (ht : 0 < t) (hu : t < 1) : Summable (a t) := by
  apply summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hu).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with k hk
  have hp := sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.succ_ne_zero k))
  have he := congrArg norm (recA ht hu k)
  simp only [norm_mul, norm_neg, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (pow_nonneg ht.le k)] at he
  apply le_of_mul_le_mul_right _ hp
  rw [he, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left (show t^k*t ≤ t^k by
    nlinarith [pow_nonneg ht.le k]) (norm_nonneg (a t k)),
    mul_le_mul_of_nonneg_left hk.le (norm_nonneg (a t k))]

lemma qp (ht : 0 < t) (hu : t < 1) (n : ℕ) : 0 < qPochhammer t n := by
  apply Finset.prod_pos
  intro i hi
  exact sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1))

lemma qs (t : ℝ) (n : ℕ) :
    qPochhammer t (n+1) = qPochhammer t n * (1-t^(n+1)) :=
  Finset.prod_Icc_succ_top (by omega) _

def c (t : ℝ) (n k : ℕ) := a t k / qPochhammer t (n-k)
def r (t : ℝ) (k : ℕ) := 1 - 1/t^k
def H (t : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range (n+1), c t n k * Real.exp (r t k * x)

lemma base (ht : 0 < t) (hu : t < 1) (n : ℕ) : H t (n+1) 0 = 0 := by
  simp only [H, mul_zero, Real.exp_zero, mul_one]
  refine (mul_eq_zero.mp (show (∑ k ∈ Finset.range (n+1+1), c t (n+1) k) *
    (1-t^(n+1)) = 0 from ?_)).resolve_right (sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.succ_ne_zero n))).ne'
  let u := fun k => c t (n+1) k * (1-t^k)
  let v := fun k => c t (n+1) k * t^k * (1-t^(n+1-k))
  have eq (k : ℕ) (hk : k ∈ Finset.range (n+1+1)) :
      c t (n+1) k * (1-t^(n+1)) = u k + v k := by
    have e : t^k * t^(n+1-k) = t^(n+1) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    unfold u v
    linear_combination c t (n+1) k * e
  rw [Finset.sum_mul, Finset.sum_congr rfl eq, Finset.sum_add_distrib,
    Finset.sum_range_succ' u, Finset.sum_range_succ v]
  have hz : u 0 = 0 := by simp [u]
  have hv : v (n+1) = 0 := by simp [v]
  rw [hz,hv,add_zero,add_zero,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k hk
  have e : n+1-k = n-k+1 := by have := Finset.mem_range.mp hk; omega
  unfold u v c
  rw [Nat.succ_sub_succ_eq_sub,e,qs,div_mul_eq_mul_div,recA ht hu]
  have hn := (sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.succ_ne_zero (n-k)))).ne'
  rw [← div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hn]
  ring

lemma derivH (ht : 0 < t) (hu : t < 1) (n : ℕ) (x : ℝ) :
    HasDerivAt (H t (n+1)) (Real.exp (r t 1 * x) / t * H t n (x/t)) x := by
  have h (k : ℕ) : HasDerivAt (fun y => c t (n+1) k * Real.exp (r t k * y))
      (c t (n+1) k * (Real.exp (r t k * x) * r t k)) x := by
    simpa using (((hasDerivAt_id' x).const_mul (r t k)).exp.const_mul (c t (n+1) k))
  have hd := HasDerivAt.fun_sum (u := Finset.range (n+1+1)) (fun k _ => h k)
  convert! hd using 1
  unfold H
  conv_rhs => rw [Finset.sum_range_succ']
  rw [Finset.mul_sum]
  simp only [show r t 0 = 0 by simp [r], mul_zero, add_zero, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  have re : r t (k+1) * x = r t 1 * x + r t k * (x/t) := by
    unfold r
    rw [pow_one, pow_succ]
    field_simp
    ring
  have co : a t (k+1) * r t (k+1) = a t k / t := by
    unfold r
    apply (mul_right_cancel₀ (pow_ne_zero (k+1) ht.ne'))
    rw [mul_assoc, sub_mul, one_mul, one_div_mul_cancel (pow_ne_zero _ ht.ne'), pow_succ,
      mul_comm (t^k) t, ← mul_assoc (a t k / t), div_mul_cancel₀ _ ht.ne']
    have h := recA ht hu k
    rw [pow_succ] at h
    linarith
  rw [re,Real.exp_add]
  unfold c
  rw [Nat.succ_sub_succ_eq_sub]
  linear_combination -(Real.exp (r t 1 * x) * Real.exp (r t k * (x/t)) / qPochhammer t (n-k)) * co

lemma mono (ht : 0 < t) (hu : t < 1) (n : ℕ) :
    MonotoneOn (H t n) (Set.Ici 0) ∧ ∀ x, 0 ≤ x → 0 ≤ H t n x := by
  induction n with
  | zero =>
    have h : H t 0 = fun _ => 1 := by
      funext x
      simp [H,c,r,az,qPochhammer]
    rw [h]
    exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one⟩
  | succ n ih =>
    have hm : MonotoneOn (H t (n+1)) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun x _ => (derivH ht hu n x).continuousAt.continuousWithinAt)
        (fun x _ => (derivH ht hu n x).hasDerivWithinAt)
      intro x hx
      exact mul_nonneg (by positivity) (ih.2 _ (div_nonneg (interior_subset hx) ht.le))
    refine ⟨hm, fun x hx => ?_⟩
    exact (base ht hu n).symm.le.trans (hm (show (0:ℝ) ≤ 0 from le_rfl) hx hx)

lemma rn (ht : 0 < t) (hu : t < 1) {k : ℕ} (hk : k ≠ 0) : r t k < 0 :=
  sub_neg.mpr ((lt_div_iff₀ (by positivity : 0 < t^k)).2 (by
    simpa using pow_lt_one₀ ht.le hu hk))

lemma lower (ht : 0 < t) (hu : t < 1) (n : ℕ) {x y : ℝ} (hy : 0 < y) (h : y < x) :
    Real.exp (r t 1 * x) / t * H t n (y/t) * (x-y) ≤ H t (n+1) x := by
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (H t (n+1))
    (fun z => Real.exp (r t 1 * z) / t * H t n (z/t)) h
    (fun z _ => (derivH ht hu n z).continuousAt.continuousWithinAt)
    (fun z _ => derivH ht hu n z)
  have he := (eq_div_iff (sub_pos.mpr h).ne').mp hz'
  calc
    _ ≤ Real.exp (r t 1 * z) / t * H t n (z/t) * (x-y) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.le)
      apply mul_le_mul _ _ ((mono ht hu n).2 _ (by positivity)) (by positivity)
      · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hz.2.le (rn ht hu one_ne_zero).le)) ht.le
      · exact (mono ht hu n).1 (show 0 ≤ y/t by positivity)
          (show 0 ≤ z/t from div_nonneg (hy.trans hz.1).le ht.le)
          (div_le_div_of_nonneg_right hz.1.le ht.le)
    _ ≤ _ := he.le.trans (sub_le_self _ ((mono ht hu _).2 _ hy.le))

lemma qlim (ht : 0 < t) (hu : t < 1) :
    Tendsto (qPochhammer t) atTop (𝓝 (qPochhammerInf t)) ∧ 0 < qPochhammerInf t ∧
    ∀ n, qPochhammerInf t ≤ qPochhammer t n := by
  have hs : Summable (fun k : ℕ => ‖-(t^(k+1))‖) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one ht.le hu)).neg.norm
  have hm : Multipliable (fun k : ℕ => 1 - t^(k+1)) := by
    simpa only [sub_eq_add_neg] using (multipliable_one_add_of_summable
      (f := fun k : ℕ => -(t^(k+1))) hs)
  have l : Tendsto (qPochhammer t) atTop (𝓝 (qPochhammerInf t)) := by
    refine hm.hasProd.tendsto_prod_nat.congr' (Eventually.of_forall fun n => ?_)
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih => rw [Finset.prod_range_succ, qs, ih]
  have hn : qPochhammerInf t ≠ 0 := by
    unfold qPochhammerInf
    simp only [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable _ hs
    intro k
    rw [← sub_eq_add_neg]
    exact (sub_pos.mpr (pow_lt_one₀ ht.le hu (Nat.succ_ne_zero k))).ne'
  have ha : Antitone (qPochhammer t) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [qs]
    exact mul_le_of_le_one_right (qp ht hu _).le (sub_le_self _ (by positivity))
  exact ⟨l, lt_of_le_of_ne (ge_of_tendsto l (Eventually.of_forall fun n => (qp ht hu n).le))
    hn.symm, fun n => le_of_tendsto l ((eventually_ge_atTop n).mono fun _ h => ha h)⟩

def G (t x : ℝ) := ∑' k, a t k / qPochhammerInf t * Real.exp (r t k * x)

lemma be (ht : 0 < t) (hu : t < 1) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Real.exp (r t k * x)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  by_cases hk : k = 0
  · simp [hk,r]
  exact mul_nonpos_of_nonpos_of_nonneg (rn ht hu hk).le hx

lemma limH (ht : 0 < t) (hu : t < 1) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => H t n x) atTop (𝓝 (G t x)) := by
  obtain ⟨hl,hp,hm⟩ := qlim ht hu
  let F := fun (n k : ℕ) => if k ≤ n then c t n k * Real.exp (r t k * x) else 0
  have eq (n : ℕ) : H t n x = ∑' k, F n k := by
    rw [tsum_eq_sum (s := Finset.range (n+1))]
    · apply Finset.sum_congr rfl
      intro k hk
      exact (if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).symm
    · intro k hk
      exact if_neg (by simpa using hk)
  simp_rw [eq]
  unfold G
  refine tendsto_tsum_of_dominated_convergence ((sa ht hu).norm.div_const (qPochhammerInf t))
    (fun k => ?_) (Eventually.of_forall fun n k => ?_)
  · refine ((tendsto_const_nhds.div (hl.comp (tendsto_sub_atTop_nat k)) hp.ne').mul
      tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [F,hn,c,Function.comp_def]
  · unfold F
    split
    · rw [norm_mul, c, norm_div, Real.norm_of_nonneg (qp ht hu _).le]
      exact (mul_le_of_le_one_right (div_nonneg (norm_nonneg _) (qp ht hu (n-k)).le) (be ht hu k hx)).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) hp (hm _))
    · rw [norm_zero]
      positivity

lemma limG (ht : 0 < t) (hu : t < 1) :
    Tendsto (G t) atTop (𝓝 (1 / qPochhammerInf t)) := by
  let g : ℕ → ℝ := fun k => if k = 0 then 1 / qPochhammerInf t else 0
  have e : (∑' k, g k) = 1 / qPochhammerInf t := by simp [g]
  rw [← e]
  unfold G
  refine tendsto_tsum_of_dominated_convergence ((sa ht hu).div_const (qPochhammerInf t)).norm
    (fun k => ?_) ?_
  · by_cases hk : k = 0
    · simp [hk,g,r,az]
    · have h := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (rn ht hu hk))
      simpa [g,hk,Function.comp_def] using h.const_mul (a t k / qPochhammerInf t)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx k
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (be ht hu k hx)

lemma pos (ht : 0 < t) (hu : t < 1) {x : ℝ} (hx : 0 < x) : 0 < G t x := by
  let z := (t+1)/2
  have hz : t < z := by unfold z; linarith
  have hz' : z < 1 := by unfold z; linarith
  have step (u : ℝ) (hu' : 0 < u) (hp : 0 < G t (u * (z/t))) : 0 < G t u := by
    let y := u*z
    have hy : 0 < y := mul_pos hu' (ht.trans hz)
    have h : y < u := mul_lt_of_lt_one_right hu' hz'
    have g : 0 < G t (y/t) := by simpa [y,mul_div_assoc] using hp
    have hl := (limH ht hu (div_pos hy ht).le).const_mul (Real.exp (r t 1 * u) / t)
    have hr := (limH ht hu hu'.le).comp (tendsto_add_atTop_nat 1)
    exact lt_of_lt_of_le (mul_pos (mul_pos (by positivity) g) (sub_pos.mpr h))
      (le_of_tendsto_of_tendsto (hl.mul_const (u-y)) hr
        (Eventually.of_forall fun n => lower ht hu n hy h))
  have hz1 : 1 < z/t := (one_lt_div ht).2 hz
  have hl := (limG ht hu).comp ((tendsto_pow_atTop_atTop_of_one_lt hz1).const_mul_atTop hx)
  obtain ⟨n,hn⟩ := (hl.eventually (lt_mem_nhds (one_div_pos.mpr (qlim ht hu).2.1))).exists
  change 0 < G t (x * (z/t)^n) at hn
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ,← mul_assoc] at hn
    exact ih (step _ (mul_pos hx (pow_pos (zero_lt_one.trans hz1) _)) hn)
end
end PositiveMass

open PositiveMass
theorem OMA.solution : OMA.R_mo_419965_R1.H2 := by
  intro t d ht hu _
  have hx : 0 < t^d := by positivity
  have eq (k : ℕ) : term t d k = a t k * Real.exp (-(t^d / t^k)) := by
    unfold term a
    rw [zpow_sub₀ ht.ne',zpow_natCast]
  constructor
  · apply (sa ht hu).norm.of_norm_bounded
    intro k
    rw [eq,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))
  · have e : f t d = G t (t^d) * Real.exp (-(t^d)) := by
      unfold f G
      rw [← tsum_mul_left,← tsum_mul_right]
      apply tsum_congr
      intro k
      rw [eq,mul_assoc (a t k / _),← Real.exp_add,show r t k * t^d + -(t^d) =
        -(t^d / t^k) by unfold r; ring]
      ring
    rw [e]
    exact mul_pos (pos ht hu hx) (Real.exp_pos _)
