import OMAStatements.S_mo_300651

open Set Filter Real MeasureTheory intervalIntegral Topology
namespace OMA.M300651

structure IsPositiveSolution (f u : ℝ → ℝ) (B : ℝ) : Prop where
  initial : u 0 = B
  positive : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x
  atZero : HasDerivWithinAt u (-f B) (Icc 0 1) 0
  atPos : ∀ x ∈ Ioc (0:ℝ) 1,
    HasDerivWithinAt u (-(1 / x) * ∫ s in (0 : ℝ)..x, f (u s)) (Icc 0 1) x

lemma value_le {a b : ℝ} {v v' : ℝ → ℝ} {C : ℝ}
    (hv : ∀ x ∈ Icc a b, HasDerivWithinAt v (v' x) (Icc a b) x)
    (hs : ∀ x ∈ Icc a b, v' x ≤ C) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    v y ≤ v x + C * (y-x) := by
  have hm : AntitoneOn (fun t => v t - C*t) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    · exact (fun t ht => (hv t ht).continuousWithinAt.sub (continuousWithinAt_const.mul continuousWithinAt_id))
    · intro t ht
      have hD := (hv t (interior_subset ht)).sub (((hasDerivAt_id t).const_mul C).hasDerivWithinAt)
      rw [mul_one] at hD
      exact hD.mono interior_subset
    · exact fun t ht => sub_nonpos.mpr (hs t (interior_subset ht))
  have := hm hx hy hxy
  dsimp at this
  linarith

lemma value_ge {a b : ℝ} {v v' : ℝ → ℝ} {C : ℝ}
    (hv : ∀ x ∈ Icc a b, HasDerivWithinAt v (v' x) (Icc a b) x)
    (hs : ∀ x ∈ Icc a b, C ≤ v' x) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    v x + C * (y-x) ≤ v y := by
  have h := value_le (v := fun t => -v t) (v' := fun t => -v' t) (C := -C)
    (fun t ht => (hv t ht).neg) (fun t ht => neg_le_neg (hs t ht)) hx hy hxy
  linarith

lemma lipClip {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (hm : Monotone g)
    (hn : ∀ x, 0 ≤ g x) {A : ℝ} (hA : 4 ≤ A) :
    ∃ K : NNReal, LipschitzWith K (fun x => g (min A (max 4 x))) := by
  let r : ℝ := A + 2
  have hc : ConvexOn ℝ (Metric.ball (0 : ℝ) r) g :=
    hg.subset (subset_univ _) (convex_ball _ _)
  have hLip := hc.lipschitzOnWith_of_abs_le (M := g r) (ε := 1) zero_lt_one (by
    intro x hx
    rw [abs_of_nonneg (hn x)]
    apply hm
    rw [Real.dist_eq, sub_zero, abs_lt] at hx
    exact hx.2.le)
  refine ⟨(2 * g r / 1).toNNReal, ?_⟩
  have hclip : LipschitzWith 1 (fun x : ℝ => min A (max 4 x)) := by
    simpa using (LipschitzWith.const A).min ((LipschitzWith.const (4 : ℝ)).max LipschitzWith.id)
  have hmem : ∀ x, min A (max 4 x) ∈ Metric.ball (0 : ℝ) (r-1) := by
    intro x
    have hl : 4 ≤ min A (max 4 x) := le_min hA (le_max_left ..)
    have hu := min_le_left A (max 4 x)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    dsimp [r]
    linarith
  intro x y
  exact (hLip (hmem x) (hmem y)).trans (by gcongr; simpa using hclip x y)

lemma ode {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    {F A p₀ a : ℝ} (hF : 0 ≤ F) (hp : 0 ≤ p₀) (ha : 0 < a) (ha1 : a ≤ 1)
    (hgb : ∀ y, 0 ≤ g y ∧ g y ≤ F) :
    ∃ w p : ℝ → ℝ, w a = A ∧ p a = p₀ ∧
      (∀ x ∈ Icc a 1, HasDerivWithinAt w (-(min (p₀+F) (max 0 (p x))) / x) (Icc a 1) x) ∧
      (∀ x ∈ Icc a 1, HasDerivWithinAt p (g (w x)) (Icc a 1) x) := by
  let P := p₀+F
  have hP : 0 ≤ P := add_nonneg hp hF
  let q : ℝ → ℝ := fun s => min P (max 0 s)
  have hq : ∀ s, 0 ≤ q s ∧ q s ≤ P := fun s =>
    ⟨le_min hP (le_max_left _ _), min_le_left _ _⟩
  have hqL : LipschitzWith 1 q := by
    simpa [q] using (LipschitzWith.const P).min ((LipschitzWith.const (0 : ℝ)).max LipschitzWith.id)
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun x z => (-(q z.2) / x, g z.1)
  let C : NNReal := (1/a).toNNReal
  have hC : (C : ℝ) = 1/a := Real.coe_toNNReal _ (by positivity)
  let L : NNReal := (P/a + F).toNNReal
  have hL : (L : ℝ) = P/a + F := Real.coe_toNNReal _ (by positivity)
  let s₀ : Icc a 1 := ⟨a, left_mem_Icc.mpr ha1⟩
  have hPL : IsPicardLindelof v s₀ (A,p₀) L 0 L (max C K) := by
    constructor
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le ha ht.1
      have hLip : LipschitzWith C (fun z : ℝ × ℝ => -(q z.2) / t) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [hC, Real.dist_eq, ← sub_div, abs_div, abs_of_pos htpos]
        have hh : |q x.2 - q y.2| ≤ dist x y := by
          rw [← Real.dist_eq]
          exact (by simpa using hqL.dist_le_mul x.2 y.2 : dist (q x.2) (q y.2) ≤ dist x.2 y.2).trans
            (by rw [Prod.dist_eq]; exact le_max_right _ _)
        rw [neg_sub_neg, abs_sub_comm]
        calc
          _ ≤ dist x y / t := div_le_div_of_nonneg_right hh htpos.le
          _ ≤ _ := by
            rw [div_eq_inv_mul (dist x y), one_div]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ ha ht.1) dist_nonneg
      have hf : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [Prod.dist_eq, NNReal.coe_one, one_mul]
        exact le_max_left _ _
      have hgf : LipschitzWith K (fun z : ℝ × ℝ => g z.1) := by simpa [Function.comp_def] using hg.comp hf
      exact (hLip.prodMk hgf).lipschitzOnWith
    · intro z hz
      exact (continuousOn_const.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')).prodMk continuousOn_const
    · intro t ht z hz
      have htpos : 0 < t := ha.trans_le ht.1
      rw [hL]
      change ‖(-(q z.2) / t, g z.1)‖ ≤ P/a+F
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (hq _).1, abs_of_pos htpos, abs_of_nonneg (hgb _).1]
      apply max_le
      · calc
          q z.2/t ≤ P/a := div_le_div₀ hP (hq z.2).2 ha ht.1
          _ ≤ _ := le_add_of_nonneg_right hF
      · exact le_trans (hgb _).2 (le_add_of_nonneg_left (div_nonneg hP ha.le))
    · change (L : ℝ) * max (1-a) (a-a) ≤ (L : ℝ) - ((0 : NNReal) : ℝ)
      simp only [NNReal.coe_zero, sub_self, sub_zero]
      simpa using mul_le_mul_of_nonneg_left (max_le (by linarith) (by norm_num) : max (1-a) 0 ≤ 1) L.coe_nonneg
  obtain ⟨z, hz, hzd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self (by simp) : (A,p₀) ∈ Metric.closedBall (A,p₀) ((0 : NNReal) : ℝ))
  exact ⟨fun x => (z x).1, fun x => (z x).2, congrArg Prod.fst hz, congrArg Prod.snd hz,
    fun x hx => (hzd x hx).fst, fun x hx => (hzd x hx).snd⟩

lemma parameters {F d : ℝ} (hF : 0 < F) (hd : 0 < d) (K : ℝ) :
    ∃ k b : ℝ, K ≤ k ∧ 0 < k ∧ 0 < b ∧ b < 1 ∧ F*b < 1/4 ∧
      let q := exp (-(k*d))
      let a := q * (1-q) / (k*F)
      let p := (1-q)/k
      0 < a ∧ a < b ∧ |p * (log b - log a) - d| < 1/4 ∧
        (p+F*b)*(-log b) < 1/4 := by
  have hmE : Tendsto (fun m : ℝ => exp (-m)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have hm1 : Tendsto (fun m : ℝ => F * exp (-m)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hmE
  have hm2 : Tendsto (fun m : ℝ => m * exp (-m)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hm3 : Tendsto (fun m : ℝ => F * (m * exp (-m))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hm2
  have hm : ∀ᶠ m : ℝ in atTop, 0 < m ∧ F * exp (-m) < 1/4 ∧ F * (m * exp (-m)) < 1/8 :=
    (eventually_gt_atTop 0).and ((hm1.eventually (gt_mem_nhds (by norm_num))).and
      (hm3.eventually (gt_mem_nhds (by norm_num))))
  obtain ⟨m, hm, hmb, hmm⟩ := hm.exists
  let b := exp (-m)
  have hb : 0 < b := exp_pos _
  have hb1 : b < 1 := exp_lt_one_iff.mpr (by linarith)
  have hlogb : log b = -m := log_exp _
  let q : ℝ → ℝ := fun k => exp (-(k*d))
  let a : ℝ → ℝ := fun k => q k * (1-q k) / (k*F)
  let p : ℝ → ℝ := fun k => (1-q k)/k
  have hq : Tendsto q atTop (𝓝 0) := hmE.comp (tendsto_id.atTop_mul_const hd)
  have hs : Tendsto (fun k : ℝ => 1-q k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hq
  have hi : Tendsto (fun k : ℝ => 1/k) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa [p, div_eq_mul_inv, one_div] using hs.mul hi
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a, div_eq_mul_inv, mul_inv, mul_assoc, one_div] using (hq.mul hs).mul ((tendsto_const_nhds (x := F⁻¹)).mul hi)
  have hl := (continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp hs
  have hT : Tendsto (fun k : ℝ => p k * (log b - log (a k))) atTop (𝓝 d) := by
    have hloglim : Tendsto (fun k : ℝ => log k / k) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 (one_ne_zero)
    have haux : Tendsto (fun k : ℝ => (log b - log (1-q k) + log F) * (1/k) + log k / k)
        atTop (𝓝 0) := by
      have hv : Tendsto (fun k : ℝ => log b - log (1-q k) + log F) atTop (𝓝 (log b - log 1 + log F)) :=
        (tendsto_const_nhds.sub hl).add tendsto_const_nhds
      simpa using (hv.mul hi).add hloglim
    have haux2 : Tendsto (fun k : ℝ => (1-q k) * (d + ((log b - log (1-q k) + log F) * (1/k) + log k / k)))
        atTop (𝓝 d) := by
      simpa using hs.mul (tendsto_const_nhds.add haux)
    apply haux2.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    have hqpos : 0 < q k := exp_pos _
    have hq1 : q k < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hk hd))
    have hlogq : log (q k) = -(k*d) := log_exp _
    dsimp only [a,p]
    rw [log_div (mul_ne_zero hqpos.ne' (sub_pos.mpr hq1).ne') (mul_ne_zero hk.ne' hF.ne'),
      log_mul hqpos.ne' (sub_pos.mpr hq1).ne', log_mul hk.ne' hF.ne', hlogq]
    field_simp [hk.ne'] <;> ring
  have hT' : ∀ᶠ k in atTop, |p k * (log b - log (a k)) - d| < 1/4 := by
    have hh : Tendsto (fun k => p k * (log b - log (a k)) - d) atTop (𝓝 0) := by
      simpa using hT.sub (tendsto_const_nhds (x := d))
    exact hh.abs.eventually (gt_mem_nhds (by norm_num))
  have hbT : Tendsto (fun k => (p k + F*b)*(-log b)) atTop (𝓝 ((F*b)*(-log b))) := by
    simpa using (hp.add (tendsto_const_nhds (x := F*b))).mul (tendsto_const_nhds (x := -log b))
  have hb' : (F*b)*(-log b) < 1/4 := by
    rw [hlogb, neg_neg, mul_right_comm F, mul_assoc]
    linarith [show F * (m * b) < 1/8 from hmm]
  have hall : ∀ᶠ k in atTop, K ≤ k ∧ 0 < k ∧ a k < b ∧
      |p k * (log b - log (a k)) - d| < 1/4 ∧ (p k + F*b)*(-log b) < 1/4 :=
    (eventually_ge_atTop K).and ((eventually_gt_atTop 0).and
      ((ha.eventually (gt_mem_nhds hb)).and (hT'.and (hbT.eventually (gt_mem_nhds hb')))))
  obtain ⟨k, bk, hk, hka, hkt, hkb⟩ := hall.exists
  have hq1 : q k < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hk hd))
  exact ⟨k, b, bk, hk, hb, hb1, hmb, div_pos (mul_pos (exp_pos _) (sub_pos.mpr hq1)) (mul_pos hk hF), hka, hkt, hkb⟩

lemma cap {A d k F : ℝ} (_hd : 0 < d) (hk : 0 < k) (hF : 0 < F) :
    let q := exp (-(k*d))
    let a := q*(1-q)/(k*F)
    let p₀ := (1-q)/k
    ∃ w p : ℝ → ℝ, w 0 = A+d ∧ p 0 = 0 ∧ w a = A ∧ p a = p₀ ∧
      (∀ x ∈ Icc 0 a, w x ∈ Icc A (A+d)) ∧
      (∀ x ∈ Icc 0 a, HasDerivAt p (F * exp (2*k*(w x-A))) x) ∧
      HasDerivAt w (-(F * exp (2*k*d))) 0 ∧
      (∀ x ∈ Ioc 0 a, HasDerivAt w (-p x / x) x) := by
  dsimp only
  let q := exp (-(k*d))
  have hq : 0 < q := exp_pos _
  let a := q*(1-q)/(k*F)
  let H := k*F/q^2
  have hH : 0 < H := by positivity
  let L : ℝ → ℝ := fun x => 1+H*x
  have hl : ∀ x : ℝ, 0 ≤ x → 0 < L x := by intro x hx; dsimp [L]; positivity
  have hlD : ∀ x, HasDerivAt L H x := by
    intro x
    have hh := ((hasDerivAt_id x).const_mul H).const_add 1
    rwa [mul_one] at hh
  have hLa : L a = q⁻¹ := by
    dsimp only [L,H,a]
    field_simp [hq.ne', hk.ne', hF.ne'] <;> ring
  have hlogLa : log (L a) = k*d := by
    rw [hLa, log_inv]
    change -log (exp (-(k*d))) = k*d
    simp
  let w : ℝ → ℝ := fun x => A+d - log (L x)/k
  let p : ℝ → ℝ := fun x => (H*x)/(k*L x)
  have hw0 : w 0 = A+d := by simp [w,L]
  have hp0 : p 0 = 0 := by simp [p]
  have hwa : w a = A := by
    dsimp only [w]
    rw [hlogLa]
    field_simp [hk.ne'] <;> ring
  have hpa : p a = (1-q)/k := by
    dsimp only [p]
    rw [hLa]
    dsimp only [H,a]
    field_simp [hq.ne', hk.ne', hF.ne'] <;> ring
  have hwm : AntitoneOn w (Ici 0) := by
    intro x hx y hy hxy
    have hxy' : L x ≤ L y := by dsimp [L]; gcongr
    dsimp only [w]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (log_le_log (hl x hx) hxy') hk.le) _
  have hww : ∀ x ∈ Icc 0 a, w x ∈ Icc A (A+d) := by
    intro x hx
    have ha : a ∈ Ici (0:ℝ) := le_trans hx.1 hx.2
    have h0 : (0:ℝ) ∈ Ici 0 := by simp
    exact ⟨hwa ▸ hwm hx.1 ha hx.2, hw0 ▸ hwm h0 hx.1 hx.1⟩
  have hwd : ∀ x, 0 ≤ x → HasDerivAt w (-(H/(k*L x))) x := by
    intro x hx
    have hh := (((hlD x).log (hl x hx).ne').div_const k).const_sub (A+d)
    have heq : -(H / L x / k) = -(H/(k*L x)) := by
      simp only [div_eq_mul_inv, mul_inv, mul_assoc]
      rw [mul_comm (L x)⁻¹ k⁻¹]
    rw [heq] at hh
    exact hh
  have hExp : ∀ x, 0 ≤ x → exp (2*k*(w x-A)) = (q^2*(L x)^2)⁻¹ := by
    intro x hx
    have hh : 2*k*(w x-A) = k*d+k*d + (-log (L x) + -log (L x)) := by
      dsimp only [w]
      field_simp [hk.ne'] <;> ring
    rw [hh, exp_add, exp_add (k*d), exp_add (-log (L x)), exp_neg, exp_log (hl x hx)]
    have hqi : exp (k*d) = q⁻¹ := by rw [show q = exp (-(k*d)) from rfl, exp_neg, inv_inv]
    rw [hqi]
    simp [pow_two] <;> ring
  refine ⟨w,p,hw0,hp0,hwa,hpa,hww,?_,?_,?_⟩
  · intro x hx
    have hh := (((hasDerivAt_id x).const_mul H).div ((hlD x).const_mul k)) (mul_ne_zero hk.ne' (hl x hx.1).ne')
    have heq : (H*1*(k*L x) - H*x*(k*H))/(k*L x)^2 = F * exp (2*k*(w x-A)) := by
      rw [hExp x hx.1]
      dsimp only [H,L]
      field_simp [hk.ne', hq.ne', (hl x hx.1).ne'] <;> ring
    change HasDerivAt p ((H*1*(k*L x) - H*x*(k*H))/(k*L x)^2) x at hh
    rwa [heq] at hh
  · have hh := hwd 0 le_rfl
    convert hh using 1
    rw [show exp (2*k*d) = exp (2*k*(w 0-A)) by rw [hw0]; congr 1; ring, hExp 0 le_rfl]
    dsimp only [H,L]
    field_simp [hq.ne', hk.ne'] <;> ring
  · intro x hx
    convert hwd x hx.1.le using 1
    dsimp only [p]
    field_simp [hx.1.ne', hk.ne', (hl x hx.1.le).ne'] <;> ring

lemma logSlope {a : ℝ} {w p : ℝ → ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ Icc a 1, HasDerivWithinAt w (-p x/x) (Icc a 1) x) (C : ℝ) :
    ∀ x ∈ Icc a 1, HasDerivWithinAt (fun x => w x + C * log x) ((C-p x)/x) (Icc a 1) x := by
  intro x hx
  have h := (hw x hx).add (((hasDerivAt_log (ha.trans_le hx.1).ne').const_mul C).hasDerivWithinAt)
  have hh : -p x/x+C*x⁻¹ = (C-p x)/x := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [hh] at h
  exact h

lemma tail {g w p : ℝ → ℝ} {A a b p₀ : ℝ} (hA : 4 ≤ A) (hF : 0 < g A)
    (hn : ∀ x, 0 ≤ g x) (hm : Monotone g) (hbase : ∀ x ≤ 4, g x = 1/4)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hp : 0 ≤ p₀)
    (hFb : g A*b < 1/4) (ht : |p₀*(log b-log a)-(A-2)| < 1/4)
    (ht2 : (p₀+g A*b)*(-log b) < 1/4) (hwa : w a = A) (hpa : p a = p₀)
    (hw : ∀ x ∈ Icc a 1, HasDerivWithinAt w (-(min (p₀+g A) (max 0 (p x)))/x) (Icc a 1) x)
    (hpd : ∀ x ∈ Icc a 1, HasDerivWithinAt p (g (min A (max 4 (w x)))) (Icc a 1) x) :
    (∀ x ∈ Icc a 1, 0 < w x ∧ w x ≤ A) ∧
    (∀ x ∈ Icc a 1, HasDerivWithinAt w (-p x/x) (Icc a 1) x) ∧
    (∀ x ∈ Icc a 1, HasDerivWithinAt p (g (w x)) (Icc a 1) x) := by
  have ha1 : a ≤ 1 := hab.le.trans hb.le
  have hma : a ∈ Icc a (1:ℝ) := left_mem_Icc.mpr ha1
  have hmb : b ∈ Icc a (1:ℝ) := ⟨hab.le,hb.le⟩
  have hm1 : (1:ℝ) ∈ Icc a 1 := right_mem_Icc.mpr ha1
  have hpB : ∀ x ∈ Icc a 1, p₀ ≤ p x ∧ p x ≤ p₀+g A*(x-a) := by
    intro x hx
    constructor
    · have hh := value_ge (C := 0) hpd (fun y _ => hn _) hma hx hx.1
      simpa [hpa] using hh
    · simp only [← hpa]
      exact value_le hpd (fun y _ => hm (min_le_left ..)) hma hx hx.1
  have hwd : ∀ x ∈ Icc a 1, HasDerivWithinAt w (-p x/x) (Icc a 1) x := by
    intro x hx
    have hl := hp.trans (hpB x hx).1
    have hu : p x ≤ p₀ + g A := (hpB x hx).2.trans (by nlinarith [mul_nonneg hF.le (show 0 ≤ 1-(x-a) by linarith [hx.2])])
    simpa [max_eq_right hl, min_eq_right hu] using hw x hx
  have hwm : AntitoneOn w (Icc a 1) := by
    intro x hx y hy hxy
    simpa using value_le (C := 0) hwd (fun t ht => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp.trans (hpB t ht).1)) (ha.le.trans ht.1)) hx hy hxy
  have hwA : ∀ x ∈ Icc a 1, w x ≤ A := fun x hx => hwa ▸ hwm hma hx hx.1
  have hpD : ∀ x ∈ Icc a 1, HasDerivWithinAt p (g (w x)) (Icc a 1) x := by
    intro x hx
    have hcl : g (min A (max 4 (w x))) = g (w x) := by
      rw [min_eq_right (max_le hA (hwA x hx))]
      rcases le_total (w x) 4 with hl | hl
      · rw [max_eq_left hl, hbase (w x) hl, hbase 4 le_rfl]
      · rw [max_eq_right hl]
    simpa only [hcl] using hpd x hx
  have hlog := logSlope ha hwd p₀
  have hbu := value_le (C := 0) hlog (fun t ht => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hpB t ht).1) (ha.le.trans ht.1)) hma hmb hab.le
  have hbl := value_ge (C := -g A) hlog (by
    intro t ht
    rw [le_div_iff₀ (ha.trans_le ht.1)]
    have hh := (hpB t ht).2
    linarith [mul_nonneg hF.le ha.le]) hma hmb hab.le
  rw [abs_lt] at ht
  have hbu' : w b ≤ 4 := by linarith [ht.1]
  have hbl' : 3/2 < w b := by linarith [ht.2, mul_nonneg hF.le ha.le]
  have hsub : Icc b (1:ℝ) ⊆ Icc a 1 := Icc_subset_Icc_left hab.le
  have hpB2 : ∀ x ∈ Icc b 1, p x ≤ p₀+g A*b+(1/4)*(x-b) := by
    intro x hx
    have hh := value_le (C := 1/4) (a := b) (v' := fun t => g (w t))
      (fun t ht => (hpD t (hsub ht)).mono hsub) (by
        intro t ht
        rw [hbase _ ((hwm hmb (hsub ht) ht.1).trans hbu')])
      (left_mem_Icc.mpr hb.le) hx hx.1
    linarith [(hpB b hmb).2, mul_nonneg hF.le ha.le]
  have hlow := value_ge (a := b) (C := -(1/4))
    (fun t ht => (logSlope ha hwd (p₀+g A*b) t (hsub ht)).mono hsub) (by
      intro t ht
      rw [le_div_iff₀ (lt_of_lt_of_le (ha.trans hab) ht.1)]
      linarith [hpB2 t ht, show 0 ≤ b from (ha.trans hab).le]) (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le
  have hw1 : 0 < w 1 := by
    simp only [log_one, mul_zero, add_zero] at hlow
    linarith [show 0 ≤ b from (ha.trans hab).le]
  exact ⟨fun x hx => ⟨hw1.trans_le (hwm hx hm1 hx.2), hwA x hx⟩, hwd, hpD⟩

lemma glue {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {v₁ v₂ v' : ℝ → ℝ}
    (he : v₁ a = v₂ a)
    (h₁ : ∀ x ∈ Icc 0 a, HasDerivWithinAt v₁ (v' x) (Icc 0 a) x)
    (h₂ : ∀ x ∈ Icc a 1, HasDerivWithinAt v₂ (v' x) (Icc a 1) x) :
    ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => if t ≤ a then v₁ t else v₂ t) (v' x) (Icc 0 1) x := by
  intro x hx
  have e₁ : ∀ t ∈ Icc (0:ℝ) a, (if t ≤ a then v₁ t else v₂ t) = v₁ t := fun t ht => if_pos ht.2
  have e₂ : ∀ t ∈ Icc a (1:ℝ), (if t ≤ a then v₁ t else v₂ t) = v₂ t := by
    intro t ht
    by_cases h : t ≤ a
    · obtain rfl : t = a := le_antisymm h ht.1
      simpa using he
    · exact if_neg h
  rcases lt_trichotomy x a with hx' | hxa | hx'
  · have hm : x ∈ Icc (0:ℝ) a := ⟨hx.1,hx'.le⟩
    apply ((h₁ x hm).congr_of_mem e₁ hm).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx')] with y hy hy'
    exact ⟨hy.1, hy'.le⟩
  · subst x
    have hL : a ∈ Icc (0:ℝ) a := ⟨ha,le_rfl⟩
    have hR : a ∈ Icc a (1:ℝ) := ⟨le_rfl,ha1⟩
    apply (((h₁ a hL).congr_of_mem e₁ hL).union ((h₂ a hR).congr_of_mem e₂ hR)).mono
    intro y hy
    exact (le_total y a).elim (fun hh => Or.inl ⟨hy.1,hh⟩) (fun hh => Or.inr ⟨hh,hy.2⟩)
  · have hm : x ∈ Icc a (1:ℝ) := ⟨hx'.le,hx.2⟩
    apply ((h₂ x hm).congr_of_mem e₂ hm).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx')] with y hy hy'
    exact ⟨hy'.le,hy.2⟩

lemma fromMomentum {f u p : ℝ → ℝ} {B : ℝ} (hf : Continuous f)
    (hu0 : u 0 = B) (hp0 : p 0 = 0)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x)
    (hud : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (if x = 0 then -f B else -p x/x) (Icc 0 1) x)
    (hpd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt p (f (u x)) (Icc 0 1) x) :
    IsPositiveSolution f u B := by
  refine ⟨hu0, hu, ?_, ?_⟩
  · simpa using hud 0 (by norm_num)
  · intro x hx
    have hi : Icc (0:ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
    have hcont : ContinuousOn (fun y => f (u y)) (Icc 0 1) := hf.comp_continuousOn (fun y hy => (hud y hy).continuousWithinAt)
    have hpcont : ContinuousOn p (Icc 0 1) := fun y hy => (hpd y hy).continuousWithinAt
    have hInt : ∫ s in (0:ℝ)..x, f (u s) = p x := by
      calc
        _ = p x - p 0 := by
          apply integral_eq_sub_of_hasDerivAt_of_le hx.1.le (hpcont.mono hi)
          · intro y hy
            have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
            exact (hpd y ⟨hy'.1.le,hy'.2.le⟩).hasDerivAt (Icc_mem_nhds hy'.1 hy'.2)
          · apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hx.1.le]
            exact hcont.mono hi
        _ = p x := by simp [hp0]
    rw [hInt, ← neg_div, div_mul_eq_mul_div, neg_one_mul]
    simpa [hx.1.ne'] using hud x ⟨hx.1.le,hx.2⟩

lemma enlarge {g : ℝ → ℝ} {A K k : ℝ} (hm : Monotone g) (hc : ConvexOn ℝ univ g)
    (hn : ∀ x, 0 ≤ g x) (hg : ∀ x y : ℝ, x ≤ y → g y ≤ g x * exp (2*K*(y-x)))
    (hkK : K ≤ k) (hk : 0 ≤ k) :
    let h := fun t => max (g t) (g A * exp (2*k*(t-A)))
    Monotone h ∧ ConvexOn ℝ univ h ∧ (∀ t, t ≤ A → h t = g t) ∧
      (∀ t, A ≤ t → h t = g A * exp (2*k*(t-A))) ∧
      (∀ x y : ℝ, x ≤ y → h y ≤ h x * exp (2*k*(y-x))) := by
  let e := fun t => g A * exp (2*k*(t-A))
  have he : ∀ x y : ℝ, e y = e x * exp (2*k*(y-x)) := by
    intro x y
    dsimp only [e]
    rw [mul_assoc (g A), ← exp_add]
    congr 2
    ring
  have hmul : ∀ x y : ℝ, x ≤ y → g y ≤ g x * exp (2*k*(y-x)) := by
    intro x y hxy
    apply (hg x y hxy).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hkK) (sub_nonneg.mpr hxy)])) (hn x)
  have heM : Monotone e := by
    intro x y hxy
    dsimp only [e]
    gcongr
    exact hn A
  have heC : ConvexOn ℝ univ e := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ α β hα hβ hab
    have h := strictConvexOn_exp.convexOn.2 (mem_univ (2*k*(x-A))) (mem_univ (2*k*(y-A))) hα hβ hab
    simp only [smul_eq_mul] at h ⊢
    dsimp only [e]
    have heq : 2*k*(α*x+β*y-A) = α*(2*k*(x-A))+β*(2*k*(y-A)) := by linear_combination (2*k*A)*hab
    rw [heq]
    calc
      _ ≤ g A * (α*exp (2*k*(x-A)) + β*exp (2*k*(y-A))) := mul_le_mul_of_nonneg_left h (hn A)
      _ = _ := by ring
  change Monotone (fun t => max (g t) (e t)) ∧ ConvexOn ℝ univ (fun t => max (g t) (e t)) ∧ _
  refine ⟨fun _ _ hxy => max_le_max (hm hxy) (heM hxy), hc.sup heC, ?_, ?_, ?_⟩
  · intro t ht
    apply max_eq_left
    have hh := hmul t A ht
    calc
      e t ≤ (g t * exp (2*k*(A-t))) * exp (2*k*(t-A)) := mul_le_mul_of_nonneg_right hh (exp_nonneg _)
      _ = g t := by rw [mul_assoc, ← exp_add, show 2*k*(A-t)+2*k*(t-A)=0 by ring, exp_zero, mul_one]
  · intro t ht
    exact max_eq_right (hmul A t ht)
  · intro x y hxy
    apply max_le
    · exact (hmul x y hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_nonneg _))
    · change e y ≤ max (g x) (e x) * _
      rw [he x y]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_nonneg _)

lemma transfer {f g u : ℝ → ℝ} {A : ℝ} (h : IsPositiveSolution g u A)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, u x ≤ A) (hfg : ∀ t ≤ A, f t = g t) :
    IsPositiveSolution f u A := by
  rcases h with ⟨h0, hp, hd0, hd⟩
  refine ⟨h0, hp, ?_, ?_⟩
  · rw [hfg A le_rfl]
    exact hd0
  · intro x hx
    have he : ∫ s in (0:ℝ)..x, f (u s) = ∫ s in (0:ℝ)..x, g (u s) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx.1.le] at ht
      exact hfg (u t) (hu t ⟨ht.1, ht.2.trans hx.2⟩)
    rw [he]
    exact hd x hx

structure Stage (A : ℝ) where
  g : ℝ → ℝ
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  mono : Monotone g
  convex : ConvexOn ℝ univ g
  base : ∀ x ≤ 4, g x = 1/4
  growth : ∀ x y, x ≤ y → g y ≤ g x * exp (2*rate*(y-x))
  existsSol : ∃ u, IsPositiveSolution g u A ∧ ∀ x ∈ Icc (0:ℝ) 1, u x ≤ A

lemma stage_pos {A : ℝ} (s : Stage A) (x : ℝ) : 0 < s.g x := by
  rcases le_total x 4 with h | h
  · rw [s.base x h]; norm_num
  · have hh := s.mono h
    rw [s.base 4 le_rfl] at hh
    linarith

lemma start : Nonempty (Stage 4) := by
  refine ⟨⟨fun _ => 1/4, 0, le_rfl, monotone_const, convexOn_const _ convex_univ,
    fun _ _ => rfl, ?_, ?_⟩⟩
  · simp
  · let w : ℝ → ℝ := fun x => 4-(1/4)*x
    let p : ℝ → ℝ := fun x => (1/4)*x
    have hwd (x : ℝ) : HasDerivAt w (-(1/4)) x := by
      have h := ((hasDerivAt_id x).const_mul (1/4:ℝ)).const_sub 4
      rwa [mul_one] at h
    have hpd (x : ℝ) : HasDerivAt p (1/4) x := by
      have h := (hasDerivAt_id x).const_mul (1/4:ℝ)
      rwa [mul_one] at h
    refine ⟨w, fromMomentum (p := p) continuous_const (by simp [w]) (by simp [p]) ?_ ?_ (fun x _ => (hpd x).hasDerivWithinAt), ?_⟩
    · intro x hx
      dsimp [w]
      linarith [hx.2]
    · intro x hx
      have he : (if x=0 then -(1/4:ℝ) else -p x/x) = -(1/4) := by
        split_ifs with h
        · rfl
        · dsimp [p]
          field_simp [h]
      rw [he]
      exact (hwd x).hasDerivWithinAt
    · intro x hx
      dsimp [w]
      linarith [hx.1]

lemma step (A : ℝ) (hA : 4 ≤ A) (s : Stage A) : ∃ t : Stage (2*A-2),
    (∀ x ≤ A, t.g x = s.g x) ∧ (∀ x, s.g x ≤ t.g x) ∧
    (∀ x, (1/4 : ℝ) * exp (2*t.rate*(x-A)) ≤ t.g x) ∧ 1 ≤ t.rate := by
  let d := A-2
  have hd : 0 < d := by dsimp [d]; linarith
  have hF : 0 < s.g A := stage_pos s _
  have hn : ∀ x, 0 ≤ s.g x := fun x => (stage_pos s x).le
  obtain ⟨k,b,hkK,hk,hb0,hb,hFb,hpar⟩ := parameters hF hd (max s.rate 1)
  let q := exp (-(k*d))
  let a := q*(1-q)/(k*s.g A)
  let p₀ := (1-q)/k
  change 0 < a ∧ a < b ∧ |p₀*(log b-log a)-d| < 1/4 ∧ (p₀+s.g A*b)*(-log b) < 1/4 at hpar
  obtain ⟨ha,hab,ht,ht2⟩ := hpar
  have ha1 : a ≤ 1 := (hab.trans hb).le
  have hp₀ : 0 ≤ p₀ := div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [mul_pos hk hd]))) hk.le
  let f := fun x => max (s.g x) (s.g A * exp (2*k*(x-A)))
  obtain ⟨hm,hc,hleft,hright,hgrowth⟩ := enlarge (A := A) s.mono s.convex hn s.growth ((le_max_left _ _).trans hkK) hk.le
  change (∀ t ≤ A, f t = s.g t) at hleft
  change (∀ t, A ≤ t → f t = s.g A * exp (2*k*(t-A))) at hright
  have hfCont : Continuous f := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hc)
  have hbase : ∀ x ≤ 4, f x = 1/4 := fun x hx => (hleft x (hx.trans hA)).trans (s.base x hx)
  have hdom : ∀ x, s.g x ≤ f x := fun x => le_max_left _ _
  have hdom' : ∀ x, (1/4:ℝ) * exp (2*k*(x-A)) ≤ f x := by
    intro x
    have hh := s.mono hA
    rw [s.base 4 le_rfl] at hh
    exact (mul_le_mul_of_nonneg_right hh (exp_nonneg _)).trans (le_max_right _ _)
  refine ⟨⟨f,k,hk.le,hm,hc,hbase,hgrowth,?_⟩, hleft,hdom,hdom',(le_max_right _ _).trans hkK⟩
  have heB : A+d = 2*A-2 := by dsimp [d]; ring
  rw [← heB]
  obtain ⟨K,hK⟩ := lipClip s.convex s.mono hn hA
  obtain ⟨w₂,p₂,hw₂,hp₂,hwd₂,hpd₂⟩ := ode hK (A := A) hF.le hp₀ ha ha1
    (fun y => ⟨hn _, s.mono (min_le_left ..)⟩)
  obtain ⟨hRange₂,hd₂,hP₂⟩ := tail hA hF hn s.mono s.base ha hab hb hp₀ hFb ht ht2 hw₂ hp₂ hwd₂ hpd₂
  obtain ⟨w₁,p₁,hw₁,hp₁,hwa,hpa,hRange₁,hP₁,hd₀,hd₁⟩ := cap (A := A) hd hk hF
  change w₁ a = A at hwa
  change p₁ a = p₀ at hpa
  let w : ℝ → ℝ := fun x => if x ≤ a then w₁ x else w₂ x
  let p : ℝ → ℝ := fun x => if x ≤ a then p₁ x else p₂ x
  have hwL : ∀ x ≤ a, w x = w₁ x := fun x hx => if_pos hx
  have hpL : ∀ x ≤ a, p x = p₁ x := fun x hx => if_pos hx
  have hwR : ∀ x ≥ a, w x = w₂ x := by
    intro x hx
    rcases hx.eq_or_lt with he | hx
    · subst x
      rw [hwL a le_rfl, hwa, hw₂]
    · exact if_neg hx.not_ge
  have hpR : ∀ x ≥ a, p x = p₂ x := by
    intro x hx
    rcases hx.eq_or_lt with he | hx
    · subst x
      rw [hpL a le_rfl, hpa, hp₂]
    · exact if_neg hx.not_ge
  have hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < w x ∧ w x ≤ A+d := by
    intro x hx
    rcases le_total x a with hl | hl
    · rw [hwL x hl]
      exact ⟨lt_of_lt_of_le (by linarith) (hRange₁ x ⟨hx.1,hl⟩).1, (hRange₁ x ⟨hx.1,hl⟩).2⟩
    · rw [hwR x hl]
      exact ⟨(hRange₂ x ⟨hl,hx.2⟩).1, (hRange₂ x ⟨hl,hx.2⟩).2.trans (by linarith)⟩
  have hFd : f (A+d) = s.g A * exp (2*k*d) := by
    rw [hright _ (by linarith), add_sub_cancel_left]
  refine ⟨w, fromMomentum (p := p) hfCont (by rw [hwL 0 ha.le,hw₁])
    (by rw [hpL 0 ha.le,hp₁]) (fun x hx => (hpos x hx).1) ?_ ?_, fun x hx => (hpos x hx).2⟩
  · apply glue ha.le ha1 (hwa.trans hw₂.symm)
    · intro x hx
      rw [hpL x hx.2]
      by_cases he : x = 0
      · subst x
        rw [if_pos (rfl : (0:ℝ)=0), hFd]
        exact hd₀.hasDerivWithinAt
      · rw [if_neg he]
        exact (hd₁ x ⟨lt_of_le_of_ne hx.1 (Ne.symm he),hx.2⟩).hasDerivWithinAt
    · intro x hx
      rw [hpR x hx.1, if_neg (ha.trans_le hx.1).ne']
      exact hd₂ x hx
  · apply glue ha.le ha1 (hpa.trans hp₂.symm)
    · intro x hx
      rw [hwL x hx.2, hright _ (hRange₁ x hx).1]
      exact (hP₁ x hx).hasDerivWithinAt
    · intro x hx
      rw [hwR x hx.1, hleft _ (hRange₂ x hx).2]
      exact hP₂ x hx

lemma global :
    ∃ f : ℝ → ℝ, (∀ t, 0 ≤ f t) ∧ Monotone f ∧ ConvexOn ℝ univ f ∧
      Tendsto (fun t => f t / t) atTop atTop ∧
      ∀ B : ℝ, ∃ A > B, 0 < A ∧ ∃ u, IsPositiveSolution f u A := by
  classical
  obtain ⟨s0⟩ := start
  let A : ℕ → ℝ := fun n => 2 + 2 * 2^n
  have hA0 : A 0 = 4 := by norm_num [A]
  have hA' : ∀ n, A (n+1) = 2*A n-2 := by intro n; simp [A, pow_succ]; ring
  have hAl : ∀ n : ℕ, 4+(n:ℝ) ≤ A n := by
    intro n
    induction n with
    | zero => simpa using hA0.ge
    | succ n ih => rw [hA', Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hA4 : ∀ n, 4 ≤ A n := fun n => le_trans (le_add_of_nonneg_right (Nat.cast_nonneg n)) (hAl n)
  have hAm : Monotone A := monotone_nat_of_le_succ (fun n => by rw [hA']; linarith [hA4 n])
  have hh : ∀ n (s : Stage (A n)), ∃ t : Stage (A (n+1)),
      (∀ x ≤ A n, t.g x = s.g x) ∧ (∀ x, s.g x ≤ t.g x) ∧
      (∀ x, (1/4:ℝ)*exp (2*t.rate*(x-A n)) ≤ t.g x) ∧ 1 ≤ t.rate := by
    intro n s
    rw [hA']
    exact step (A n) (hA4 n) s
  let s : (n : ℕ) → Stage (A n) := fun n => Nat.rec (motive := fun n => Stage (A n))
    (hA0.symm ▸ s0) (fun n s => Classical.choose (hh n s)) n
  have hs : ∀ n, (∀ x ≤ A n, (s (n+1)).g x = (s n).g x) ∧
    (∀ x, (s n).g x ≤ (s (n+1)).g x) ∧
    (∀ x, (1/4:ℝ)*exp (2*(s (n+1)).rate*(x-A n)) ≤ (s (n+1)).g x) ∧ 1 ≤ (s (n+1)).rate := by
    intro n
    exact Classical.choose_spec (hh n (s n))
  have hstable : ∀ {n m : ℕ}, n ≤ m → ∀ x ≤ A n, (s m).g x = (s n).g x := by
    intro n m hnm
    induction hnm with
    | refl => exact fun x _ => rfl
    | @step m hnm ih =>
      intro x hx
      exact ((hs m).1 x (hx.trans (hAm hnm))).trans (ih x hx)
  have hlarge : ∀ x : ℝ, ∃ n : ℕ, x < A n := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn.trans_le (by linarith [hAl n])⟩
  let f : ℝ → ℝ := fun x => (s (Classical.choose (hlarge x))).g x
  have hf : ∀ n x, x ≤ A n → f x = (s n).g x := by
    intro n x hx
    let m := Classical.choose (hlarge x)
    have hm : x ≤ A m := (Classical.choose_spec (hlarge x)).le
    rcases le_total m n with hn | hn
    · exact (hstable hn x hm).symm
    · exact hstable hn x hx
  have hdom : ∀ n x, (s n).g x ≤ f x := by
    intro n x
    obtain ⟨m, hm⟩ := hlarge x
    rw [hf (max n m) x (hm.le.trans (hAm (le_max_right _ _)))]
    exact (monotone_nat_of_le_succ (fun n => (hs n).2.1 x)) (le_max_left _ _)
  refine ⟨f, fun x => (stage_pos (s 0) x).le.trans (hdom 0 x), ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨n, hn⟩ := hlarge y
    rw [hf n x (hxy.trans hn.le), hf n y hn.le]
    exact (s n).mono hxy
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ α β hα hβ hαβ
    obtain ⟨n, hn⟩ := hlarge (max x (max y (α • x + β • y)))
    rw [hf n x ((le_max_left _ _).trans hn.le),
      hf n y (((le_max_left _ _).trans (le_max_right _ _)).trans hn.le),
      hf n (α • x + β • y) (((le_max_right _ _).trans (le_max_right _ _)).trans hn.le)]
    exact (s n).convex.2 (mem_univ x) (mem_univ y) hα hβ hαβ
  · have ht : Tendsto (fun x : ℝ => ((1/4:ℝ) * exp (2*(x-4))) / x) atTop atTop := by
      have hb := tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (2 : ℝ) (by norm_num)
      have ht := hb.const_mul_atTop (show 0 < (1/4:ℝ) * exp (-8) by positivity)
      convert ht using 1
      ext x
      rw [rpow_one, show (2:ℝ)*(x-4)=2*x + -8 by ring, exp_add]
      ring
    apply tendsto_atTop_mono' _ _ ht
    filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ (by linarith)
    have ht := (hs 0).2.2.1 x
    rw [hA0] at ht
    apply le_trans _ (ht.trans (hdom 1 x))
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hs 0).2.2.2) (sub_nonneg.mpr hx)]
  · intro B
    obtain ⟨n, hn⟩ := hlarge B
    obtain ⟨u, hu, huB⟩ := (s n).existsSol
    exact ⟨A n, hn, by linarith [hA4 n], u, transfer hu huB (hf n)⟩

lemma derivAdapt {f u : ℝ → ℝ} {B : ℝ} (h : IsPositiveSolution f u B) :
    DifferentiableOn ℝ u (Icc 0 1) ∧ derivWithin u (Icc 0 1) 0 = -f (u 0) ∧
      ∀ x ∈ Ioc (0:ℝ) 1, derivWithin u (Icc 0 1) x = -(1 / x) * ∫ s in (0:ℝ)..x, f (u s) := by
  have hU : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  refine ⟨?_, ?_, fun x hx => (h.atPos x hx).derivWithin (hU x ⟨hx.1.le,hx.2⟩)⟩
  · intro x hx
    by_cases he : x = 0
    · subst x
      exact h.atZero.differentiableWithinAt
    · exact (h.atPos x ⟨lt_of_le_of_ne hx.1 (Ne.symm he),hx.2⟩).differentiableWithinAt
  · rw [h.initial]
    exact h.atZero.derivWithin (hU 0 h0)

end OMA.M300651

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300651.main) := by
  intro h
  obtain ⟨f, hn, hm, hc, ht, hu⟩ := OMA.M300651.global
  obtain ⟨B, hB⟩ := h f hn hm hc ht
  obtain ⟨A, hAB, hA, u, hs⟩ := hu B
  obtain ⟨hd, hz, hx⟩ := OMA.M300651.derivAdapt hs
  exact hAB.not_ge (hs.initial ▸ hB u hs.positive hd hz hx)