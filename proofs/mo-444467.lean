import OMAStatements.S_mo_444467
import Mathlib

open MeasureTheory Set Real Filter Topology

namespace OMA.S444467

lemma integrable_abs_of_Ioi {f : ℝ → ℝ} (hf : IntegrableOn (fun x => f |x|) (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have h1 : IntegrableOn (fun x => f |x|) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi' (by simp)).2 hf
  have h2 : IntegrableOn (fun x => (fun y => f |y|) (-x)) (Iic 0) := by
    have h1' : IntegrableOn (fun y => f |y|) (Ici (-0 : ℝ)) volume := by rwa [neg_zero]
    exact IntegrableOn.comp_neg_Iic (G := ℝ) (μ := volume) (f := fun y => f |y|) (c := 0) h1'
  have h3 : IntegrableOn (fun x => f |x|) (Iic 0) := by
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Iic
    simp only [abs_neg]
  have := h3.union hf
  rw [Iic_union_Ioi, integrableOn_univ] at this
  exact this

lemma integrable_rpow_abs_exp {s b m : ℝ} (hs : -1 < s) (hb : 0 < b) (hm : 0 < m) :
    Integrable (fun x : ℝ => |x| ^ s * exp (-b * |x| ^ m)) := by
  apply integrable_abs_of_Ioi (f := fun y => y ^ s * exp (-b * y ^ m))
  have := integrableOn_rpow_mul_exp_neg_mul_rpow hs hm hb
  refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp [abs_of_pos (mem_Ioi.1 hx)]

lemma integrable_exp_abs {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    Integrable (fun x : ℝ => exp (-b * |x| ^ m)) := by
  have := integrable_rpow_abs_exp (s := 0) (by norm_num) hb hm
  simpa using this

lemma integrable_sq_exp_abs {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    Integrable (fun x : ℝ => x ^ 2 * exp (-b * |x| ^ m)) := by
  have := integrable_rpow_abs_exp (s := 2) (by norm_num) hb hm
  refine this.congr (ae_of_all _ (fun x => ?_))
  simp only
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast, sq_abs]

/-- dominated bound integrability -/
lemma integrable_dom {b m C : ℝ} (hb : 0 < b) (hm : 0 < m) :
    Integrable (fun x : ℝ => C * (1 + x ^ 2) * exp (-b * |x| ^ m)) := by
  have := ((integrable_exp_abs hb hm).add (integrable_sq_exp_abs hb hm)).const_mul C
  refine this.congr (ae_of_all _ (fun x => ?_))
  simp only [Pi.add_apply]; ring

lemma cont_absrpow {q : ℝ} (hq : 0 < q) : Continuous (fun x : ℝ => |x| ^ q) :=
  continuous_abs.rpow_const (fun _ => Or.inr hq.le)

lemma integrable_of_bound {q ε M C : ℝ} (hq : 0 < q) (hε : 0 < ε) {G K : ℝ → ℝ}
    (hG : Continuous G) (hb : ∀ x, |G x| ≤ M * exp (-ε * |x| ^ q))
    (hK : Continuous K) (hKb : ∀ x, |K x| ≤ C * (1 + x ^ 2)) :
    Integrable (fun x => G x * K x) := by
  refine Integrable.mono' (integrable_dom (C := M * C) hε hq)
    (hG.mul hK).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have hM : 0 ≤ M * exp (-ε * |x| ^ q) := le_trans (abs_nonneg _) (hb x)
  calc |G x| * |K x| ≤ (M * exp (-ε * |x| ^ q)) * (C * (1 + x ^ 2)) :=
        mul_le_mul (hb x) (hKb x) (abs_nonneg _) hM
    _ = M * C * (1 + x ^ 2) * exp (-ε * |x| ^ q) := by ring

/-- the class of good functions -/
def Good (q : ℝ) (K : ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ (∃ M ε, 0 < ε ∧ ∀ s, 0 ≤ s → |g s| ≤ M * exp (-ε * s)) ∧
  ∀ μ, 0 ≤ μ → 0 ≤ ∫ x, exp (-μ * |x| ^ q) * g (|x| ^ q) * K x

lemma Good.integrable {q C : ℝ} (hq : 0 < q) {K g : ℝ → ℝ} (hK : Continuous K)
    (hKb : ∀ x, |K x| ≤ C * (1 + x ^ 2)) (hg : Good q K g) {μ : ℝ} (hμ : 0 ≤ μ) :
    Integrable (fun x => exp (-μ * |x| ^ q) * g (|x| ^ q) * K x) := by
  obtain ⟨hc, ⟨M, ε, hε, hb⟩, _⟩ := hg
  refine integrable_of_bound (M := M) hq hε ?_ (fun x => ?_) hK hKb
  · exact (continuous_const.mul (cont_absrpow hq)).rexp.mul (hc.comp (cont_absrpow hq))
  · have hs : 0 ≤ |x| ^ q := rpow_nonneg (abs_nonneg x) q
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-μ * |x| ^ q) * |g (|x| ^ q)| ≤ 1 * (M * exp (-ε * |x| ^ q)) := by
          apply mul_le_mul _ (hb _ hs) (abs_nonneg _) zero_le_one
          rw [exp_le_one_iff]; nlinarith
      _ = M * exp (-ε * |x| ^ q) := one_mul _

lemma good_exp {q : ℝ} {K : ℝ → ℝ}
    (hyp : ∀ l : ℝ, 0 < l → 0 ≤ ∫ x, exp (-l * |x| ^ q) * K x) {ε : ℝ} (hε : 0 < ε) :
    Good q K (fun s => exp (-ε * s)) := by
  refine ⟨(continuous_const.mul continuous_id).rexp, ⟨1, ε, hε, fun s _ => ?_⟩, fun μ hμ => ?_⟩
  · rw [abs_of_pos (exp_pos _), one_mul]
  · have := hyp (μ + ε) (by linarith)
    convert this using 2
    funext x
    rw [← exp_add]; ring_nf

lemma good_smul {q : ℝ} {K g : ℝ → ℝ} (hg : Good q K g) {A : ℝ} (hA : 0 ≤ A) :
    Good q K (fun s => A * g s) := by
  obtain ⟨hc, ⟨M, ε, hε, hb⟩, hi⟩ := hg
  refine ⟨continuous_const.mul hc, ⟨A * M, ε, hε, fun s hs => ?_⟩, fun μ hμ => ?_⟩
  · rw [abs_mul, abs_of_nonneg hA, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb s hs) hA
  · have : (fun x => exp (-μ * |x| ^ q) * (A * g (|x| ^ q)) * K x) =
        fun x => A * (exp (-μ * |x| ^ q) * g (|x| ^ q) * K x) := by
      funext x; ring
    rw [this, integral_const_mul]
    exact mul_nonneg hA (hi μ hμ)

lemma hasSum_exp_real (y : ℝ) : HasSum (fun n => y^n / (n.factorial : ℝ)) (Real.exp y) := by
  have := NormedSpace.expSeries_div_hasSum_exp y
  simpa [Real.exp_eq_exp_ℝ] using this

lemma good_mul_exp {q C : ℝ} (hq : 0 < q) {K g : ℝ → ℝ} (hK : Continuous K)
    (hKb : ∀ x, |K x| ≤ C * (1 + x ^ 2)) (hg : Good q K g) {w l : ℝ} (hw : 0 ≤ w)
    (hl : 0 < l) :
    Good q K (fun s => g s * exp (w * exp (-l * s))) := by
  have hg' := hg
  obtain ⟨hc, ⟨M, ε, hε, hb⟩, hi⟩ := hg
  refine ⟨hc.mul (continuous_const.mul (continuous_const.mul continuous_id).rexp).rexp,
    ⟨M * exp w, ε, hε, fun s hs => ?_⟩, fun μ hμ => ?_⟩
  · rw [abs_mul, abs_of_pos (exp_pos _)]
    have h1 : exp (w * exp (-l * s)) ≤ exp w := by
      rw [exp_le_exp]
      have : exp (-l * s) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
      nlinarith
    calc |g s| * exp (w * exp (-l * s)) ≤ (M * exp (-ε * s)) * exp w :=
          mul_le_mul (hb s hs) h1 (exp_pos _).le (le_trans (abs_nonneg _) (hb s hs))
      _ = M * exp w * exp (-ε * s) := by ring
  · -- partial sums
    set F : ℕ → ℝ → ℝ := fun N x => ∑ k ∈ Finset.range N,
      (w ^ k / (k.factorial : ℝ)) * (exp (-(μ + k * l) * |x| ^ q) * g (|x| ^ q) * K x)
      with hF
    have hFi : ∀ N, 0 ≤ ∫ x, F N x := by
      intro N
      rw [hF, integral_finsetSum]
      · apply Finset.sum_nonneg
        intro k _
        rw [integral_const_mul]
        exact mul_nonneg (div_nonneg (pow_nonneg hw _) (by positivity))
          (hi _ (by positivity))
      · intro k _
        exact (hg'.integrable hq hK hKb (by positivity)).const_mul _
    have hFeq : ∀ N x, F N x = exp (-μ * |x| ^ q) * g (|x| ^ q) * K x *
        ∑ k ∈ Finset.range N, (w * exp (-l * |x| ^ q)) ^ k / (k.factorial : ℝ) := by
      intro N x
      rw [hF, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have : exp (-(μ + k * l) * |x| ^ q) = exp (-μ * |x| ^ q) * exp (-l * |x| ^ q) ^ k := by
        rw [← exp_nat_mul, ← exp_add]; ring_nf
      rw [this, mul_pow]; ring
    have hT : Tendsto (fun N => ∫ x, F N x) atTop (𝓝 (∫ x, exp (-μ * |x| ^ q) *
        (g (|x| ^ q) * exp (w * exp (-l * |x| ^ q))) * K x)) := by
      apply tendsto_integral_of_dominated_convergence
        (fun x => (M * exp w) * C * (1 + x ^ 2) * exp (-ε * |x| ^ q))
      · intro N
        have : Continuous (F N) := by
          rw [hF]
          refine continuous_finsetSum _ (fun k _ => continuous_const.mul ?_)
          exact (((continuous_const.mul (cont_absrpow hq)).rexp).mul
            (hc.comp (cont_absrpow hq))).mul hK
        exact this.aestronglyMeasurable
      · exact integrable_dom hε hq
      · intro N
        refine ae_of_all _ (fun x => ?_)
        have hs : 0 ≤ |x| ^ q := rpow_nonneg (abs_nonneg x) q
        have hy : 0 ≤ w * exp (-l * |x| ^ q) := mul_nonneg hw (exp_pos _).le
        have hsum0 : 0 ≤ ∑ k ∈ Finset.range N, (w * exp (-l * |x| ^ q)) ^ k / (k.factorial : ℝ) :=
          Finset.sum_nonneg (fun k _ => div_nonneg (pow_nonneg hy _) (by positivity))
        have hsum1 := Real.sum_le_exp_of_nonneg hy N
        have h1 : exp (w * exp (-l * |x| ^ q)) ≤ exp w := by
          rw [exp_le_exp]
          have : exp (-l * |x| ^ q) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
          nlinarith
        have he : exp (-μ * |x| ^ q) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
        rw [hFeq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _),
          abs_of_nonneg hsum0]
        have hgb := hb _ hs
        have hM0 : 0 ≤ M * exp (-ε * |x| ^ q) := le_trans (abs_nonneg _) hgb
        calc exp (-μ * |x| ^ q) * |g (|x| ^ q)| * |K x| *
              ∑ k ∈ Finset.range N, (w * exp (-l * |x| ^ q)) ^ k / (k.factorial : ℝ)
            ≤ 1 * (M * exp (-ε * |x| ^ q)) * (C * (1 + x ^ 2)) * exp w := by
              have hC0 : 0 ≤ C := by
                have := hKb 0; simp at this; linarith [abs_nonneg (K 0)]
              apply mul_le_mul _ (hsum1.trans h1) hsum0
                (mul_nonneg (mul_nonneg zero_le_one hM0) (by positivity))
              apply mul_le_mul _ (hKb x) (abs_nonneg _) (mul_nonneg zero_le_one hM0)
              exact mul_le_mul he hgb (abs_nonneg _) zero_le_one
          _ = (M * exp w) * C * (1 + x ^ 2) * exp (-ε * |x| ^ q) := by ring
      · refine ae_of_all _ (fun x => ?_)
        simp_rw [hFeq]
        rw [show exp (-μ * |x| ^ q) * (g (|x| ^ q) * exp (w * exp (-l * |x| ^ q))) * K x =
            exp (-μ * |x| ^ q) * g (|x| ^ q) * K x * exp (w * exp (-l * |x| ^ q)) by ring]
        exact ((hasSum_exp_real _).tendsto_sum_nat).const_mul _
    exact ge_of_tendsto' hT hFi

lemma good_mul_prod {q C : ℝ} (hq : 0 < q) {K g : ℝ → ℝ} (hK : Continuous K)
    (hKb : ∀ x, |K x| ≤ C * (1 + x ^ 2)) (hg : Good q K g) (s : Finset ℕ) {w l : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 < l i) :
    Good q K (fun t => g t * ∏ i ∈ s, exp (w i * exp (-l i * t))) := by
  induction s using Finset.induction_on with
  | empty => simpa using hg
  | insert i s his ih =>
    have := good_mul_exp hq hK hKb ih (hw i) (hl i)
    have e : (fun t => g t * ∏ j ∈ insert i s, exp (w j * exp (-l j * t))) =
        (fun t => (g t * ∏ j ∈ s, exp (w j * exp (-l j * t))) * exp (w i * exp (-l i * t))) := by
      funext t; rw [Finset.prod_insert his]; ring
    rw [e]; exact this

/-! ### The Lévy-measure function -/

noncomputable def phi (a s l : ℝ) : ℝ := (1 - exp (-l * s)) * l ^ (-a - 1)

lemma phi_nonneg {a s l : ℝ} (hs : 0 ≤ s) (hl : 0 < l) : 0 ≤ phi a s l := by
  unfold phi
  apply mul_nonneg _ (rpow_nonneg hl.le _)
  have : exp (-l * s) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
  linarith

lemma phi_anti {a s x y : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hx : 0 < x) (hxy : x ≤ y) :
    phi a s y ≤ phi a s x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  unfold phi
  -- key: x (1 - e^{-ys}) ≤ y (1 - e^{-xs})
  have key : x * (1 - exp (-y * s)) ≤ y * (1 - exp (-x * s)) := by
    have hθ1 : (0:ℝ) ≤ x / y := div_nonneg hx.le hy.le
    have hθ2 : (0:ℝ) ≤ 1 - x / y := by rw [sub_nonneg, div_le_one hy]; exact hxy
    have hc := convexOn_exp.2 (Set.mem_univ (-y * s)) (Set.mem_univ 0) hθ1 hθ2 (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
    have e1 : x / y * (-y * s) = -x * s := by field_simp
    rw [e1] at hc
    have : y * exp (-x * s) ≤ x * exp (-y * s) + (y - x) := by
      have := mul_le_mul_of_nonneg_left hc hy.le
      have e2 : y * (x / y * exp (-y * s) + (1 - x / y)) = x * exp (-y * s) + (y - x) := by
        field_simp
      linarith
    nlinarith
  have hr1 : y ^ (-a - 1) = y ^ (-a) / y := by
    rw [rpow_sub hy, rpow_one]
  have hr2 : x ^ (-a - 1) = x ^ (-a) / x := by
    rw [rpow_sub hx, rpow_one]
  have hxa : y ^ (-a) ≤ x ^ (-a) :=
    Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith) hx hy hxy
  rw [hr1, hr2]
  have h1 : 0 ≤ 1 - exp (-y * s) := by
    have : exp (-y * s) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
    linarith
  have h2 : (1 - exp (-y * s)) / y ≤ (1 - exp (-x * s)) / x := by
    rw [div_le_div_iff₀ hy hx]; linarith
  calc (1 - exp (-y * s)) * (y ^ (-a) / y) = ((1 - exp (-y * s)) / y) * y ^ (-a) := by ring
    _ ≤ ((1 - exp (-x * s)) / x) * x ^ (-a) :=
        mul_le_mul h2 hxa (rpow_nonneg hy.le _) (le_trans (div_nonneg h1 hy.le) h2)
    _ = (1 - exp (-x * s)) * (x ^ (-a) / x) := by ring

lemma phi_le_small {a s l : ℝ} (_hs : 0 ≤ s) (hl : 0 < l) : phi a s l ≤ s * l ^ (-a) := by
  unfold phi
  have h1 : 1 - exp (-l * s) ≤ l * s := by linarith [add_one_le_exp (-l * s)]
  have hr : l ^ (-a - 1) = l ^ (-a) / l := by rw [rpow_sub hl, rpow_one]
  rw [hr]
  calc (1 - exp (-l * s)) * (l ^ (-a) / l) ≤ (l * s) * (l ^ (-a) / l) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg (rpow_nonneg hl.le _) hl.le)
    _ = s * l ^ (-a) := by field_simp

lemma phi_le_large {a s l : ℝ} (_hs : 0 ≤ s) (hl : 0 < l) : phi a s l ≤ l ^ (-a - 1) := by
  unfold phi
  have : 0 ≤ exp (-l * s) := (exp_pos _).le
  nlinarith [rpow_nonneg hl.le (-a - 1)]

lemma phi_contOn {a s : ℝ} : ContinuousOn (phi a s) (Ioi 0) := by
  unfold phi
  apply ContinuousOn.mul
  · exact (continuous_const.sub ((continuous_neg.mul continuous_const).rexp)).continuousOn
  · exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))

lemma phi_integrableOn_Ioc {a s : ℝ} (ha1 : a < 1) (hs : 0 ≤ s) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (phi a s) (Ioc 0 L) := by
  have hi : IntegrableOn (fun l : ℝ => s * l ^ (-a)) (Ioc 0 L) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L) (r := -a)
      (by linarith)).const_mul s
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).1 this
  refine hi.mono' ((phi_contOn.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (fun l hl => ?_)))
  rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg hs hl.1)]
  exact phi_le_small hs hl.1

lemma phi_integrableOn_Ioi' {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (phi a s) (Ioi L) := by
  have hi : IntegrableOn (fun l : ℝ => l ^ (-a - 1)) (Ioi L) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hL
  refine hi.mono' ((phi_contOn.mono (Ioi_subset_Ioi hL.le)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (fun l hl => ?_)))
  have hl0 : 0 < l := lt_trans hL hl
  rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg hs hl0)]
  exact phi_le_large hs hl0

lemma phi_integrableOn_Ioi {a s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hs : 0 ≤ s) :
    IntegrableOn (phi a s) (Ioi 0) := by
  have := (phi_integrableOn_Ioc ha1 hs zero_le_one).union (phi_integrableOn_Ioi' ha hs one_pos)
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this

noncomputable def Psi (a s : ℝ) : ℝ := ∫ l in Ioi 0, phi a s l

lemma Psi_hom {a s : ℝ} (hs : 0 < s) : Psi a s = s ^ a * Psi a 1 := by
  unfold Psi
  have h := integral_comp_mul_left_Ioi (phi a 1) 0 hs
  rw [mul_zero] at h
  have e : ∀ l ∈ Ioi (0:ℝ), phi a 1 (s * l) = s ^ (-a - 1) * phi a s l := by
    intro l hl
    unfold phi
    rw [mul_rpow hs.le (le_of_lt hl)]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, smul_eq_mul] at h
  have hs1 : s ^ (-a - 1) = (s ^ a * s)⁻¹ := by
    rw [← rpow_add_one hs.ne', ← rpow_neg hs.le]; ring_nf
  rw [hs1] at h
  have hsa : 0 < s ^ a := rpow_pos_of_pos hs a
  field_simp at h
  rw [← h]

lemma Psi_zero {a : ℝ} : Psi a 0 = 0 := by
  unfold Psi phi; simp

noncomputable def Rsum (a h : ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range M, h * phi a s ((i + 1) * h)

lemma phi_intervalIntegrable {a s : ℝ} (ha1 : a < 1) (hs : 0 ≤ s) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) : IntervalIntegrable (phi a s) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  exact (phi_integrableOn_Ioc ha1 hs (hu.trans huv)).mono_set (Ioc_subset_Ioc_left hu)

lemma Rsum_le_Psi {a s h : ℝ} (ha : 0 < a) (ha1 : a < 1) (hs : 0 ≤ s) (hh : 0 < h) (M : ℕ) :
    Rsum a h M s ≤ Psi a s := by
  have each : ∀ i : ℕ, h * phi a s ((i + 1) * h) ≤
      ∫ l in ((i:ℕ):ℝ) * h..(((i + 1 : ℕ)) : ℝ) * h, phi a s l := by
    intro i
    have hle : (i:ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hc : ∫ l in ((i:ℕ):ℝ) * h..(((i + 1 : ℕ)) : ℝ) * h, phi a s ((i + 1) * h) =
        h * phi a s ((i + 1) * h) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [← hc]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const
      (phi_intervalIntegrable ha1 hs (by positivity) hle)
    intro l hl
    have hl0 : 0 < l := lt_of_le_of_lt (by positivity) hl.1
    apply phi_anti ha hs hl0
    have := hl.2; push_cast at this; linarith
  have hsum : Rsum a h M s ≤ ∫ l in ((0:ℕ):ℝ) * h..((M:ℕ):ℝ) * h, phi a s l := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ) * h)]
    · exact Finset.sum_le_sum (fun i _ => each i)
    · intro k _
      exact phi_intervalIntegrable ha1 hs (by positivity) (by push_cast; nlinarith)
  have hsplit := intervalIntegral.integral_interval_add_Ioi'
    (phi_intervalIntegrable ha1 hs (a := a) (s := s) (le_refl 0) (show (0:ℝ) ≤ (M:ℝ) * h by positivity))
    ((phi_integrableOn_Ioi ha ha1 hs).mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ (M:ℝ) * h by positivity)))
  have hnn : 0 ≤ ∫ l in Ioi ((M:ℝ) * h), phi a s l :=
    setIntegral_nonneg measurableSet_Ioi (fun l hl => phi_nonneg hs
      (lt_of_le_of_lt (by positivity) hl))
  unfold Psi
  simp only [Nat.cast_zero, zero_mul] at hsum
  linarith

lemma Psi_le_Rsum {a s h : ℝ} (ha : 0 < a) (ha1 : a < 1) (hs : 0 ≤ s) (hh : 0 < h) (M : ℕ) :
    Psi a s ≤ Rsum a h M s + s * h ^ (1 - a) / (1 - a) + (((M:ℝ) + 1) * h) ^ (-a) / a := by
  set L := ((M:ℝ) + 1) * h with hL
  have hL0 : 0 < L := by positivity
  have hhL : h ≤ L := by rw [hL]; nlinarith [(M.cast_nonneg : (0:ℝ) ≤ M)]
  -- split
  have hsplit := intervalIntegral.integral_interval_add_Ioi'
    (phi_intervalIntegrable ha1 hs (a := a) (s := s) (le_refl 0) hL0.le)
    ((phi_integrableOn_Ioi ha ha1 hs).mono_set (Ioi_subset_Ioi hL0.le))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (phi_intervalIntegrable ha1 hs (a := a) (s := s) (le_refl 0) hh.le)
    (phi_intervalIntegrable ha1 hs (a := a) (s := s) hh.le hhL)
  -- piece 1
  have h1 : ∫ l in (0:ℝ)..h, phi a s l ≤ s * h ^ (1 - a) / (1 - a) := by
    have hr : ∫ l in (0:ℝ)..h, s * l ^ (-a) = s * h ^ (1 - a) / (1 - a) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      rw [show -a + 1 = 1 - a by ring, zero_rpow (by linarith)]
      ring
    rw [← hr]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hh.le
      (phi_intervalIntegrable ha1 hs (le_refl 0) hh.le)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul s)
    intro l hl
    exact phi_le_small hs hl.1
  -- piece 2
  have h2 : ∫ l in h..L, phi a s l ≤ Rsum a h M s := by
    have e : ∫ l in h..L, phi a s l =
        ∑ k ∈ Finset.range M, ∫ l in ((k:ℝ) + 1) * h..(((k + 1 : ℕ) : ℝ) + 1) * h, phi a s l := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ => ((k:ℝ) + 1) * h)]
      · simp [hL]
      · intro k _
        exact phi_intervalIntegrable ha1 hs (by positivity) (by push_cast; nlinarith)
    rw [e]
    apply Finset.sum_le_sum
    intro i _
    have hle : ((i:ℝ) + 1) * h ≤ (((i + 1 : ℕ) : ℝ) + 1) * h := by push_cast; nlinarith
    have hc : ∫ l in ((i:ℝ) + 1) * h..(((i + 1 : ℕ) : ℝ) + 1) * h, phi a s ((i + 1) * h) =
        h * phi a s ((i + 1) * h) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [← hc]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hle
      (phi_intervalIntegrable ha1 hs (by positivity) hle) intervalIntegrable_const
    intro l hl
    exact phi_anti ha hs (by positivity) hl.1.le
  -- piece 3
  have h3 : ∫ l in Ioi L, phi a s l ≤ L ^ (-a) / a := by
    have hr : ∫ l in Ioi L, l ^ (-a - 1) = L ^ (-a) / a := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hL0]
      rw [show -a - 1 + 1 = -a by ring]
      field_simp
    rw [← hr]
    apply setIntegral_mono_on ((phi_integrableOn_Ioi ha ha1 hs).mono_set
      (Ioi_subset_Ioi hL0.le)) (integrableOn_Ioi_rpow_of_lt (by linarith) hL0) measurableSet_Ioi
    intro l hl
    exact phi_le_large hs (lt_trans hL0 hl)
  unfold Psi
  linarith

lemma Psi_one_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : 0 < Psi a 1 := by
  have h := Rsum_le_Psi ha ha1 zero_le_one one_pos 1
  have : Rsum a 1 1 1 = 1 - exp (-1) := by
    simp [Rsum, phi]
  rw [this] at h
  have : exp (-1) < 1 := by rw [exp_lt_one_iff]; norm_num
  linarith

lemma Psi_eq {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) : Psi a s = s ^ a * Psi a 1 := by
  rcases hs.lt_or_eq with hs | hs
  · exact Psi_hom hs
  · subst hs; rw [Psi_zero, zero_rpow ha.ne', zero_mul]

lemma approx_eq (a ε κ h : ℝ) (M : ℕ) (s : ℝ) :
    exp (-ε * s - κ * Rsum a h M s) =
      exp (-κ * ∑ i ∈ Finset.range M, h * ((i + 1) * h) ^ (-a - 1)) *
        (exp (-ε * s) * ∏ i ∈ Finset.range M,
          exp ((κ * (h * ((i + 1) * h) ^ (-a - 1))) * exp (-((i + 1) * h) * s))) := by
  rw [← Real.exp_sum, ← exp_add, ← exp_add]
  congr 1
  unfold Rsum phi
  simp only [Finset.mul_sum]
  rw [add_left_comm, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cm_dual {q a c C : ℝ} (hq : 0 < q) (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 < c)
    {K : ℝ → ℝ} (hK : Continuous K) (hKb : ∀ x, |K x| ≤ C * (1 + x ^ 2))
    (hyp : ∀ l : ℝ, 0 < l → 0 ≤ ∫ x, exp (-l * |x| ^ q) * K x) :
    0 ≤ ∫ x, exp (-c * |x| ^ (q * a)) * K x := by
  rcases ha1.lt_or_eq with ha1 | ha1
  swap
  · subst ha1; rw [mul_one]; exact hyp c hc
  have hP := Psi_one_pos ha ha1
  set κ := c / Psi a 1 with hκ
  have hκ0 : 0 < κ := div_pos hc hP
  have hcs : ∀ s, 0 ≤ s → κ * Psi a s = c * s ^ a := by
    intro s hs; rw [Psi_eq ha hs, hκ]; field_simp
  set hn : ℕ → ℝ := fun n => ((n:ℝ) + 1)⁻¹ with hhn
  set Mn : ℕ → ℕ := fun n => (n + 1) ^ 2 with hMn
  set εn : ℕ → ℝ := fun n => κ * hn n ^ (1 - a) / (1 - a) with hεn
  have hn0 : ∀ n, 0 < hn n := fun n => by simp only [hhn]; positivity
  have hεn0 : ∀ n, 0 < εn n := fun n => by
    simp only [hεn]; have := hn0 n
    apply div_pos (mul_pos hκ0 (rpow_pos_of_pos this _)) (by linarith)
  set g : ℕ → ℝ → ℝ := fun n s => exp (-εn n * s - κ * Rsum a (hn n) (Mn n) s) with hg
  have hgood : ∀ n, Good q K (g n) := by
    intro n
    have e : g n = fun s => exp (-κ * ∑ i ∈ Finset.range (Mn n),
        hn n * ((i + 1) * hn n) ^ (-a - 1)) *
        (exp (-εn n * s) * ∏ i ∈ Finset.range (Mn n),
          exp ((κ * (hn n * ((i + 1) * hn n) ^ (-a - 1))) * exp (-((i + 1) * hn n) * s))) := by
      funext s; exact approx_eq a (εn n) κ (hn n) (Mn n) s
    rw [e]
    apply good_smul _ (exp_pos _).le
    exact good_mul_prod (w := fun i : ℕ => κ * (hn n * ((i + 1) * hn n) ^ (-a - 1)))
      (l := fun i : ℕ => (i + 1) * hn n) hq hK hKb (good_exp hyp (hεn0 n)) _
      (fun i => mul_nonneg hκ0.le (mul_nonneg (hn0 n).le (rpow_nonneg (by
        have := hn0 n; positivity) _))) (fun i => by have := hn0 n; positivity)
  have hI : ∀ n, 0 ≤ ∫ x, g n (|x| ^ q) * K x := by
    intro n
    have := (hgood n).2.2 0 le_rfl
    simpa using this
  -- convergence facts
  have hlim_h : Tendsto (fun n => hn n ^ (1 - a)) atTop (𝓝 0) := by
    have h0 : Tendsto hn atTop (𝓝 0) := by
      simp only [hhn]
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [one_div] using this
    have := h0.rpow_const (p := 1 - a) (Or.inr (by linarith))
    rwa [zero_rpow (by linarith)] at this
  set Ln : ℕ → ℝ := fun n => (((Mn n : ℕ) : ℝ) + 1) * hn n with hLn
  have hLn_ge : ∀ n : ℕ, (n:ℝ) + 1 ≤ Ln n := by
    intro n
    simp only [hLn, hMn, hhn]
    push_cast
    rw [le_mul_inv_iff₀ (by positivity)]
    nlinarith
  have hlim_L : Tendsto (fun n => Ln n ^ (-a)) atTop (𝓝 0) := by
    have hL : Tendsto Ln atTop atTop := by
      apply tendsto_atTop_mono hLn_ge
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop ha).comp hL
  have hpt : ∀ s, 0 ≤ s → Tendsto (fun n => g n s) atTop (𝓝 (exp (-c * s ^ a))) := by
    intro s hs
    apply Tendsto.rexp
    have hR : Tendsto (fun n => Rsum a (hn n) (Mn n) s) atTop (𝓝 (Psi a s)) := by
      have hup : Tendsto (fun n => Psi a s - (s * hn n ^ (1 - a) / (1 - a) + Ln n ^ (-a) / a))
          atTop (𝓝 (Psi a s)) := by
        have := ((hlim_h.const_mul s).div_const (1 - a)).add (hlim_L.div_const a)
        simpa using (tendsto_const_nhds (x := Psi a s)).sub this
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hup tendsto_const_nhds
      · intro n
        have := Psi_le_Rsum ha ha1 hs (hn0 n) (Mn n)
        simp only [hLn]
        linarith
      · intro n
        exact Rsum_le_Psi ha ha1 hs (hn0 n) (Mn n)
    have hε : Tendsto (fun n => εn n) atTop (𝓝 0) := by
      have := (hlim_h.const_mul κ).div_const (1 - a)
      simpa [hεn, mul_div_assoc] using this
    have := ((hε.mul_const s).neg).sub (hR.const_mul κ)
    have e : -c * s ^ a = -(0 * s) - κ * Psi a s := by rw [hcs s hs]; ring
    rw [e]
    exact this.congr (fun n => by ring)
  have hbd : ∀ n s, 0 ≤ s → g n s ≤ exp (κ / a) * exp (-c * s ^ a) := by
    intro n s hs
    rw [← exp_add, exp_le_exp]
    have h1 := Psi_le_Rsum ha ha1 hs (hn0 n) (Mn n)
    have hL1 : Ln n ^ (-a) ≤ 1 := by
      apply rpow_le_one_of_one_le_of_nonpos _ (by linarith)
      have := hLn_ge n; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have h2 : Ln n ^ (-a) / a ≤ 1 / a := div_le_div_of_nonneg_right hL1 ha.le
    have h3 := hcs s hs
    simp only [hεn]
    have h4 : κ * Psi a s ≤ κ * (Rsum a (hn n) (Mn n) s + s * hn n ^ (1 - a) / (1 - a) +
        Ln n ^ (-a) / a) := mul_le_mul_of_nonneg_left h1 hκ0.le
    have h5 : κ * (Ln n ^ (-a) / a) ≤ κ * (1 / a) := mul_le_mul_of_nonneg_left h2 hκ0.le
    have e : κ * hn n ^ (1 - a) / (1 - a) * s = κ * (s * hn n ^ (1 - a) / (1 - a)) := by ring
    have e2 : κ / a = κ * (1 / a) := by ring
    nlinarith
  -- dominated convergence
  have hT : Tendsto (fun n => ∫ x, g n (|x| ^ q) * K x) atTop
      (𝓝 (∫ x, exp (-c * |x| ^ (q * a)) * K x)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => exp (κ / a) * C * (1 + x ^ 2) * exp (-c * |x| ^ (q * a)))
    · intro n
      exact (((hgood n).1.comp (cont_absrpow hq)).mul hK).aestronglyMeasurable
    · exact integrable_dom hc (mul_pos hq ha)
    · intro n
      refine ae_of_all _ (fun x => ?_)
      have hs : 0 ≤ |x| ^ q := rpow_nonneg (abs_nonneg x) q
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have hb := hbd n _ hs
      rw [← rpow_mul (abs_nonneg x)] at hb
      calc g n (|x| ^ q) * |K x| ≤ (exp (κ / a) * exp (-c * |x| ^ (q * a))) * (C * (1 + x ^ 2)) :=
            mul_le_mul hb (hKb x) (abs_nonneg _) (by positivity)
        _ = exp (κ / a) * C * (1 + x ^ 2) * exp (-c * |x| ^ (q * a)) := by ring
    · refine ae_of_all _ (fun x => ?_)
      have hs : 0 ≤ |x| ^ q := rpow_nonneg (abs_nonneg x) q
      have := (hpt _ hs).mul_const (K x)
      rwa [← rpow_mul (abs_nonneg x)] at this
  exact ge_of_tendsto' hT hI

/-! ### The densities -/

noncomputable def cst (r : ℝ) : ℝ :=
  r / 2 * (Real.sqrt (Real.Gamma (3 / r)) / Real.Gamma (1 / r) ^ (3 / 2 : ℝ))

noncomputable def kk (r : ℝ) : ℝ := 1 / (Real.Gamma (1 / r) / Real.Gamma (3 / r)) ^ (r / 2)

lemma density_eq (r x : ℝ) : OMA.S_mo_444467.density r x = cst r * exp (-kk r * |x| ^ r) := by
  unfold OMA.S_mo_444467.density cst kk
  simp only
  congr 2
  ring

lemma cst_pos {r : ℝ} (hr : 0 < r) : 0 < cst r := by
  unfold cst
  have hA := Real.Gamma_pos_of_pos (one_div_pos.2 hr)
  have hB := Real.Gamma_pos_of_pos (show 0 < 3 / r by positivity)
  have := rpow_pos_of_pos hA (3 / 2 : ℝ)
  have := Real.sqrt_pos.2 hB
  positivity

lemma kk_pos {r : ℝ} (hr : 0 < r) : 0 < kk r := by
  unfold kk
  have hA := Real.Gamma_pos_of_pos (one_div_pos.2 hr)
  have hB := Real.Gamma_pos_of_pos (show 0 < 3 / r by positivity)
  have := rpow_pos_of_pos (div_pos hA hB) (r / 2)
  positivity

lemma kk_rpow {r : ℝ} (hr : 0 < r) (e : ℝ) :
    kk r ^ (-e / r) = (Real.Gamma (1 / r) / Real.Gamma (3 / r)) ^ (e / 2) := by
  unfold kk
  have hA := Real.Gamma_pos_of_pos (one_div_pos.2 hr)
  have hB := Real.Gamma_pos_of_pos (show 0 < 3 / r by positivity)
  have hAB := div_pos hA hB
  rw [one_div, inv_rpow (rpow_nonneg hAB.le _), ← rpow_neg (rpow_nonneg hAB.le _),
    ← rpow_mul hAB.le]
  congr 1
  field_simp

lemma density_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (fun x => OMA.S_mo_444467.density r x) := by
  simp_rw [density_eq]
  exact continuous_const.mul ((continuous_const.mul (cont_absrpow hr)).rexp)

lemma density_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => OMA.S_mo_444467.density r x) := by
  simp_rw [density_eq]
  exact (integrable_exp_abs (kk_pos hr) hr).const_mul _

lemma density_sq_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => x ^ 2 * OMA.S_mo_444467.density r x) := by
  simp_rw [density_eq]
  refine ((integrable_sq_exp_abs (kk_pos hr) hr).const_mul (cst r)).congr
    (ae_of_all _ (fun x => ?_))
  simp only; ring

lemma density_mass {r : ℝ} (hr : 0 < r) : ∫ x, OMA.S_mo_444467.density r x = 1 := by
  simp_rw [density_eq]
  rw [integral_const_mul]
  have := integral_comp_abs (f := fun y => exp (-kk r * y ^ r))
  rw [this, integral_exp_neg_mul_rpow hr (kk_pos hr)]
  rw [show (-1 / r) = -(1:ℝ) / r by ring, kk_rpow hr, Real.Gamma_add_one (by positivity)]
  have hA := Real.Gamma_pos_of_pos (one_div_pos.2 hr)
  have hB := Real.Gamma_pos_of_pos (show 0 < 3 / r by positivity)
  unfold cst
  rw [div_rpow hA.le hB.le, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    rpow_add_one hA.ne']
  have h1 := rpow_pos_of_pos hA (1 / 2 : ℝ)
  have h2 := rpow_pos_of_pos hB (1 / 2 : ℝ)
  field_simp

lemma density_second {r : ℝ} (hr : 0 < r) : ∫ x, x ^ 2 * OMA.S_mo_444467.density r x = 1 := by
  simp_rw [density_eq]
  have e : ∀ x : ℝ, x ^ 2 * (cst r * exp (-kk r * |x| ^ r)) =
      cst r * (|x| ^ (2:ℝ) * exp (-kk r * |x| ^ r)) := by
    intro x
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast, sq_abs]; ring
  simp_rw [e]
  rw [integral_const_mul]
  have := integral_comp_abs (f := fun y => y ^ (2:ℝ) * exp (-kk r * y ^ r))
  rw [this, integral_rpow_mul_exp_neg_mul_rpow hr (by norm_num) (kk_pos hr)]
  rw [show (-((2:ℝ) + 1) / r) = -(3:ℝ) / r by ring, kk_rpow hr, show (2:ℝ) + 1 = 3 by norm_num]
  have hA := Real.Gamma_pos_of_pos (one_div_pos.2 hr)
  have hB := Real.Gamma_pos_of_pos (show 0 < 3 / r by positivity)
  unfold cst
  rw [div_rpow hA.le hB.le, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    rpow_add_one hA.ne', rpow_add_one hB.ne']
  have h1 := rpow_pos_of_pos hA (1 / 2 : ℝ)
  have h2 := rpow_pos_of_pos hB (1 / 2 : ℝ)
  field_simp

lemma transform_eq {r : ℝ} (hr : 0 < r) (ω : ℝ) :
    OMA.S_mo_444467.transform r ω =
      ∫ x, OMA.S_mo_444467.density r x * cos (2 * π * ω * x) := by
  unfold OMA.S_mo_444467.transform
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint : Integrable (fun v : ℝ => Complex.exp (↑(-2 * π * v * ω) * Complex.I) •
      ((OMA.S_mo_444467.density r v : ℝ) : ℂ)) := by
    refine ((density_integrable hr).ofReal (𝕜 := ℂ)).norm.mono' ?_ (ae_of_all _ (fun v => ?_))
    · exact (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id |>.mul
        continuous_const)).mul continuous_const).cexp.smul
        (Complex.continuous_ofReal.comp (density_continuous hr))).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_rfl
  have := integral_re hint
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  congr 1
  funext v
  rw [smul_eq_mul, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  congr 1
  rw [← cos_neg]; ring_nf

lemma int_lin3 {f g1 g2 g3 : ℝ → ℝ} (h1 : Integrable (fun x => f x * g1 x))
    (h2 : Integrable (fun x => f x * g2 x)) (h3 : Integrable (fun x => f x * g3 x)) (a b : ℝ) :
    ∫ x, f x * (a * g1 x + b * g2 x - g3 x) =
      (a * ∫ x, f x * g1 x) + (b * ∫ x, f x * g2 x) - ∫ x, f x * g3 x := by
  have e : (fun x => f x * (a * g1 x + b * g2 x - g3 x)) =
      fun x => (a * (f x * g1 x) + b * (f x * g2 x)) - f x * g3 x := by funext x; ring
  rw [e, integral_sub, integral_add, integral_const_mul, integral_const_mul]
  · exact h1.const_mul a
  · exact h2.const_mul b
  · exact (h1.const_mul a).add (h2.const_mul b)
  · exact h3

lemma density_mul_integrable {r C : ℝ} (hr : 0 < r) {K : ℝ → ℝ} (hK : Continuous K)
    (hKb : ∀ x, |K x| ≤ C * (1 + x ^ 2)) :
    Integrable (fun x => OMA.S_mo_444467.density r x * K x) := by
  refine integrable_of_bound (M := cst r) hr (kk_pos hr) (density_continuous hr) (fun x => ?_) hK hKb
  rw [density_eq, abs_of_pos (mul_pos (cst_pos hr) (exp_pos _))]

lemma density_mul_integral {r : ℝ} (K : ℝ → ℝ) :
    ∫ x, OMA.S_mo_444467.density r x * K x = cst r * ∫ x, exp (-kk r * |x| ^ r) * K x := by
  simp_rw [density_eq, mul_assoc]
  rw [integral_const_mul]

lemma cos_bound (t x : ℝ) : |cos (t * x)| ≤ 1 * (1 + x ^ 2) := by
  have := abs_cos_le_one (t * x); nlinarith [sq_nonneg x]

lemma gauss_cos {l : ℝ} (hl : 0 < l) (t : ℝ) :
    ∫ x, exp (-l * |x| ^ (2:ℝ)) * cos (t * x) = Real.sqrt (π / l) * exp (-t ^ 2 / (4 * l)) := by
  have h := fourierIntegral_gaussian (b := (l:ℂ)) (by simpa using hl) (t:ℂ)
  have hint : Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x) *
      Complex.exp (-(l:ℂ) * (x:ℂ) ^ 2)) := by
    refine (integrable_exp_neg_mul_sq hl).mono' ?_ (ae_of_all _ (fun x => ?_))
    · exact ((continuous_const.mul Complex.continuous_ofReal).cexp.mul
        (continuous_const.mul (Complex.continuous_ofReal.pow 2)).cexp).aestronglyMeasurable
    · rw [norm_mul, show Complex.I * t * x = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show -(l:ℂ) * (x:ℂ) ^ 2 = ((-l * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
  have hre := congrArg Complex.re h
  rw [← RCLike.re_to_complex, ← integral_re hint] at hre
  have e1 : ∀ x : ℝ, RCLike.re (Complex.exp (Complex.I * t * x) * Complex.exp (-(l:ℂ) * (x:ℂ) ^ 2))
      = exp (-l * |x| ^ (2:ℝ)) * cos (t * x) := by
    intro x
    rw [RCLike.re_to_complex, show Complex.I * t * x = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(l:ℂ) * (x:ℂ) ^ 2 = ((-l * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast, sq_abs]
    ring
  simp_rw [e1] at hre
  rw [hre]
  have e2 : ((π:ℂ) / (l:ℂ)) ^ (1 / 2 : ℂ) = (((π / l) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (div_pos pi_pos hl).le]; push_cast; ring_nf
  have e3 : Complex.exp (-(t:ℂ) ^ 2 / (4 * (l:ℂ))) = ((exp (-t ^ 2 / (4 * l)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [e2, e3, ← Complex.ofReal_mul, Complex.ofReal_re, Real.sqrt_eq_rpow]

noncomputable def Hf (r u : ℝ) : ℝ := ∫ x, OMA.S_mo_444467.density r x * cos (Real.sqrt u * x)

lemma cos_cont (t : ℝ) : Continuous (fun x : ℝ => cos (t * x)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

lemma H_convex {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) : ConvexOn ℝ (Ici 0) (Hf r) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro u hu v hv θ1 θ2 h1 h2 h12
  simp only [smul_eq_mul]
  set w := θ1 * u + θ2 * v with hw
  have hu' : 0 ≤ u := hu
  have hv' : 0 ≤ v := hv
  have hw0 : 0 ≤ w := by positivity
  set K : ℝ → ℝ := fun x => θ1 * cos (Real.sqrt u * x) + θ2 * cos (Real.sqrt v * x) -
    cos (Real.sqrt w * x) with hK
  have hKc : Continuous K :=
    ((continuous_const.mul (cos_cont _)).add (continuous_const.mul (cos_cont _))).sub (cos_cont _)
  have hKb : ∀ x, |K x| ≤ 3 * (1 + x ^ 2) := by
    intro x
    simp only [hK]
    have a1 := cos_le_one (Real.sqrt u * x); have a2 := neg_one_le_cos (Real.sqrt u * x)
    have b1 := cos_le_one (Real.sqrt v * x); have b2 := neg_one_le_cos (Real.sqrt v * x)
    have c1 := cos_le_one (Real.sqrt w * x); have c2 := neg_one_le_cos (Real.sqrt w * x)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have hyp : ∀ l : ℝ, 0 < l → 0 ≤ ∫ x, exp (-l * |x| ^ (2:ℝ)) * K x := by
    intro l hl
    have hi : ∀ t : ℝ, Integrable (fun x => exp (-l * |x| ^ (2:ℝ)) * cos (t * x)) := by
      intro t
      refine integrable_of_bound (M := 1) (C := 1) two_pos hl
        (continuous_const.mul (cont_absrpow two_pos)).rexp (fun x => ?_) (cos_cont t)
        (cos_bound t)
      rw [abs_of_pos (exp_pos _), one_mul]
    simp only [hK]
    rw [int_lin3 (hi _) (hi _) (hi _), gauss_cos hl, gauss_cos hl, gauss_cos hl,
      sq_sqrt hu', sq_sqrt hv', sq_sqrt hw0]
    have hc := convexOn_exp.2 (Set.mem_univ (-u / (4 * l))) (Set.mem_univ (-v / (4 * l))) h1 h2 h12
    simp only [smul_eq_mul] at hc
    have e : θ1 * (-u / (4 * l)) + θ2 * (-v / (4 * l)) = -w / (4 * l) := by
      rw [hw]; ring
    rw [e] at hc
    have hs := Real.sqrt_nonneg (π / l)
    nlinarith [mul_le_mul_of_nonneg_left hc hs]
  have key := cm_dual (q := 2) (a := r / 2) (c := kk r) two_pos (by positivity) (by linarith)
    (kk_pos hr) hKc hKb hyp
  rw [show (2:ℝ) * (r / 2) = r by ring] at key
  have hlin := int_lin3 (f := fun x => OMA.S_mo_444467.density r x)
    (density_mul_integrable hr (cos_cont (Real.sqrt u)) (cos_bound _))
    (density_mul_integrable hr (cos_cont (Real.sqrt v)) (cos_bound _))
    (density_mul_integrable hr (cos_cont (Real.sqrt w)) (cos_bound _)) θ1 θ2
  have h3 := density_mul_integral (r := r) K
  simp only [hK] at h3
  unfold Hf
  have := mul_nonneg (cst_pos hr).le key
  rw [← h3, hlin] at this
  linarith

noncomputable def Tf (r t : ℝ) : ℝ := ∫ x, OMA.S_mo_444467.density r x * cos (t * x)

lemma Hf_sq (r t : ℝ) : Hf r (t ^ 2) = Tf r t := by
  unfold Hf Tf
  rw [Real.sqrt_sq_eq_abs]
  congr 1; funext x
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, neg_mul, cos_neg]

lemma int_linK {f g1 g2 g3 : ℝ → ℝ} (h1 : Integrable (fun x => f x * g1 x))
    (h2 : Integrable (fun x => f x * g2 x)) (h3 : Integrable (fun x => f x * g3 x)) (a b : ℝ) :
    ∫ x, f x * (g1 x - a * g2 x - b * g3 x) =
      (∫ x, f x * g1 x) - (a * ∫ x, f x * g2 x) - b * ∫ x, f x * g3 x := by
  have e : (fun x => f x * (g1 x - a * g2 x - b * g3 x)) =
      fun x => (f x * g1 x - a * (f x * g2 x)) - b * (f x * g3 x) := by funext x; ring
  rw [e, integral_sub, integral_sub, integral_const_mul, integral_const_mul]
  · exact h1
  · exact h2.const_mul a
  · exact h1.sub (h2.const_mul a)
  · exact h3.const_mul b

lemma supp_line {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) {v0 : ℝ} (hv0 : 0 < v0) :
    ∃ γ : ℝ, ∀ v, 0 ≤ v → Hf r v0 + γ * (v - v0) ≤ Hf r v := by
  have hconv := H_convex hr hr2
  have hint : v0 ∈ interior (Ici (0:ℝ)) := by rw [interior_Ici]; exact hv0
  refine ⟨derivWithin (Hf r) (Iio v0) v0, fun v hv => ?_⟩
  rcases lt_trichotomy v v0 with h | h | h
  · have := hconv.slope_le_leftDeriv_of_mem_interior (show v ∈ Ici (0:ℝ) from hv) hint h
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith
  · subst h; simp
  · have h1 := hconv.leftDeriv_le_rightDeriv_of_mem_interior hint
    have h2 := hconv.rightDeriv_le_slope_of_mem_interior hint (show v ∈ Ici (0:ℝ) from hv) h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h2
    nlinarith

theorem main_ineq {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq2 : q ≤ 2) (t : ℝ) :
    Tf q t ≤ Tf p t := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    unfold Tf
    simp only [zero_mul, cos_zero, mul_one]
    rw [density_mass hq, density_mass hp]
  have hv0 : 0 < t ^ 2 := by positivity
  obtain ⟨γ, hγ⟩ := supp_line hq hq2 hv0
  set α := Hf q (t ^ 2) - γ * t ^ 2 with hα
  set β := γ * t ^ 2 with hβ
  set K : ℝ → ℝ := fun x => cos (t * x) - α * 1 - β * x ^ 2 with hK
  have hKc : Continuous K := ((cos_cont t).sub continuous_const).sub
    (continuous_const.mul (continuous_id.pow 2))
  have hKb : ∀ x, |K x| ≤ (1 + |α| + |β|) * (1 + x ^ 2) := by
    intro x
    simp only [hK]
    have e1 : |cos (t * x) - α * 1 - β * x ^ 2| ≤ |cos (t * x)| + |α| + |β| * x ^ 2 := by
      have := abs_sub (cos (t * x) - α * 1) (β * x ^ 2)
      have := abs_sub (cos (t * x)) (α * 1)
      rw [abs_mul β, abs_of_nonneg (sq_nonneg x)] at *
      rw [mul_one] at *
      linarith
    have := abs_cos_le_one (t * x)
    have := abs_nonneg α; have := abs_nonneg β
    nlinarith [sq_nonneg x]
  have hcos1 : ∀ s : ℝ, Integrable (fun x => OMA.S_mo_444467.density q x * cos (s * x)) :=
    fun s => density_mul_integrable hq (cos_cont s) (cos_bound s)
  have hone : Integrable (fun x => OMA.S_mo_444467.density q x * (fun _ => (1:ℝ)) x) := by
    simpa using density_integrable hq
  have hsq : ∀ r, 0 < r → Integrable (fun x => OMA.S_mo_444467.density r x * (fun y => y ^ 2) x) :=
    fun r hr => (density_sq_integrable hr).congr (ae_of_all _ (fun x => by simp only; ring))
  have hyp : ∀ l : ℝ, 0 < l → 0 ≤ ∫ x, exp (-l * |x| ^ q) * K x := by
    intro l hl
    have hk := kk_pos hq
    set σ := (kk q / l) ^ (1 / q) with hσ
    have hσ0 : 0 < σ := rpow_pos_of_pos (div_pos hk hl) _
    have hσq : σ ^ q = kk q / l := by
      rw [hσ, ← rpow_mul (div_pos hk hl).le, one_div_mul_cancel hq.ne', rpow_one]
    set G : ℝ → ℝ := fun y => exp (-kk q * |y| ^ q) * K (σ * y) with hG
    have e1 : (fun x => exp (-l * |x| ^ q) * K x) = fun x => G (σ⁻¹ * x) := by
      funext x
      simp only [hG]
      rw [← mul_assoc, mul_inv_cancel₀ hσ0.ne', one_mul, abs_mul, abs_inv, abs_of_pos hσ0,
        mul_rpow (inv_nonneg.2 hσ0.le) (abs_nonneg x), inv_rpow hσ0.le, hσq]
      congr 2
      field_simp
    rw [e1, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hσ0, smul_eq_mul]
    apply mul_nonneg hσ0.le
    -- ∫ G = (1 / cst q) * ∫ density * K(σ ·)
    have e2 := density_mul_integral (r := q) (fun y => K (σ * y))
    have hc := cst_pos hq
    have e3 : ∫ y, G y = (∫ x, OMA.S_mo_444467.density q x * K (σ * x)) / cst q := by
      rw [e2, mul_div_cancel_left₀ _ hc.ne']
    rw [e3]
    apply div_nonneg _ hc.le
    have e4 : (fun x => OMA.S_mo_444467.density q x * K (σ * x)) =
        fun x => OMA.S_mo_444467.density q x * (cos ((t * σ) * x) - α * (fun _ => (1:ℝ)) x -
          (β * σ ^ 2) * (fun y => y ^ 2) x) := by
      funext x; simp only [hK]; ring_nf
    rw [e4, int_linK (hcos1 _) hone (hsq q hq)]
    have m1 : ∫ x, OMA.S_mo_444467.density q x * (fun _ => (1:ℝ)) x = 1 := by
      simpa using density_mass hq
    have m2 : ∫ x, OMA.S_mo_444467.density q x * (fun y => y ^ 2) x = 1 := by
      rw [← density_second hq]; congr 1; funext x; simp only; ring
    rw [m1, m2]
    have := hγ ((t * σ) ^ 2) (sq_nonneg _)
    rw [Hf_sq q (t * σ)] at this
    unfold Tf at this
    rw [hα, hβ]
    nlinarith
  have key := cm_dual (q := q) (a := p / q) (c := kk p) hq (div_pos hp hq)
    ((div_le_one hq).2 hpq) (kk_pos hp) hKc hKb hyp
  rw [mul_div_cancel₀ p hq.ne'] at key
  have e5 := density_mul_integral (r := p) K
  have := mul_nonneg (cst_pos hp).le key
  rw [← e5] at this
  have hone' : Integrable (fun x => OMA.S_mo_444467.density p x * (fun _ => (1:ℝ)) x) := by
    simpa using density_integrable hp
  have e6 : (fun x => OMA.S_mo_444467.density p x * K x) =
      fun x => OMA.S_mo_444467.density p x * (cos (t * x) - α * (fun _ => (1:ℝ)) x -
        β * (fun y => y ^ 2) x) := by
    funext x; simp only [hK]
  rw [e6, int_linK (density_mul_integrable hp (cos_cont t) (cos_bound t)) hone' (hsq p hp)] at this
  have m1 : ∫ x, OMA.S_mo_444467.density p x * (fun _ => (1:ℝ)) x = 1 := by
    simpa using density_mass hp
  have m2 : ∫ x, OMA.S_mo_444467.density p x * (fun y => y ^ 2) x = 1 := by
    rw [← density_second hp]; congr 1; funext x; simp only; ring
  rw [m1, m2] at this
  have h0 := Hf_sq q t
  unfold Tf at h0 ⊢
  rw [hα, hβ] at this
  linarith

end OMA.S444467

theorem OMA.solution : type_of% @OMA.S_mo_444467.main := by
  intro p q hp hpq hq2 ω
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rw [OMA.S444467.transform_eq hq, OMA.S444467.transform_eq hp]
  have := OMA.S444467.main_ineq hp hpq hq2 (2 * Real.pi * ω)
  unfold OMA.S444467.Tf at this
  exact this
