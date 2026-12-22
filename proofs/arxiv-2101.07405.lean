import OMAStatements.S_arxiv_2101_07405

open OMA.S_arxiv_2101_07405 MeasureTheory Filter Topology

namespace OMA.P_arxiv_2101_07405

private lemma cont_val (f : Perturbation) (t : ℝ) : Continuous (f.val t) :=
  f.c.comp (continuous_const.prodMk continuous_id)

private lemma cont_dx (f : Perturbation) (t : ℝ) : Continuous (f.dx t) :=
  f.cx.comp (continuous_const.prodMk continuous_id)

private lemma cont_dxx (f : Perturbation) (t : ℝ) : Continuous (f.dxx t) :=
  f.cxx.comp (continuous_const.prodMk continuous_id)

private lemma cont_dt (f : Perturbation) (t : ℝ) : Continuous (f.dt t) :=
  f.ct.comp (continuous_const.prodMk continuous_id)

private lemma energy_hasDerivAt {D : ℝ} (p : Profile D) (f z : Perturbation) (t₀ : ℝ) :
    HasDerivAt (energy p f z)
      (∫ x in (0 : ℝ)..1,
        (p.W x * f.val t₀ x * f.dt t₀ x + p.V x * z.val t₀ x * z.dt t₀ x)) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t x => (p.W x * f.val t x ^ 2 + p.V x * z.val t x ^ 2) / 2
  let F' : ℝ → ℝ → ℝ := fun t x =>
    p.W x * f.val t x * f.dt t x + p.V x * z.val t x * z.dt t x
  have hF_cont : ∀ t, Continuous (F t) := fun t =>
    (((p.wCont.mul ((cont_val f t).pow 2)).add
      (p.vCont.mul ((cont_val z t).pow 2))).div_const 2)
  have hF'_cont : ∀ t, Continuous (F' t) := fun t =>
    ((p.wCont.mul (cont_val f t)).mul (cont_dt f t)).add
      ((p.vCont.mul (cont_val z t)).mul (cont_dt z t))
  have hF'_uncurry : Continuous (fun q : ℝ × ℝ => ‖F' q.1 q.2‖) := by
    have h1 : Continuous (fun q : ℝ × ℝ => p.W q.2 * f.val q.1 q.2 * f.dt q.1 q.2) :=
      ((p.wCont.comp continuous_snd).mul f.c).mul f.ct
    have h2 : Continuous (fun q : ℝ × ℝ => p.V q.2 * z.val q.1 q.2 * z.dt q.1 q.2) :=
      ((p.vCont.comp continuous_snd).mul z.c).mul z.ct
    exact (h1.add h2).norm
  have hcomp : IsCompact ((Set.Icc (t₀ - 1) (t₀ + 1)) ×ˢ I) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hcomp.image hF'_uncurry).bddAbove
  have h_res := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := t₀)
    (s := Set.Ioo (t₀ - 1) (t₀ + 1)) (F := F) (F' := F') (bound := fun _ => C)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    ((hF_cont t₀).intervalIntegrable 0 1)
    ((hF'_cont t₀).aestronglyMeasurable)
    (Eventually.of_forall fun x hx t ht => by
      have hxI : x ∈ I := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        exact ⟨le_of_lt hx.1, hx.2⟩
      exact hC ⟨(t, x), ⟨⟨le_of_lt ht.1, le_of_lt ht.2⟩, hxI⟩, rfl⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x hx t _ => by
      have hxI : x ∈ I := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        exact ⟨le_of_lt hx.1, hx.2⟩
      have hf : HasDerivAt (fun s => f.val s x ^ 2) (2 * f.val t x ^ 1 * f.dt t x) t :=
        (f.timeD t x hxI).pow 2
      have hz : HasDerivAt (fun s => z.val s x ^ 2) (2 * z.val t x ^ 1 * z.dt t x) t :=
        (z.timeD t x hxI).pow 2
      have hsum := ((hf.const_mul (p.W x)).add (hz.const_mul (p.V x))).div_const 2
      have hF'_eq : F' t x =
          (p.W x * (2 * f.val t x ^ 1 * f.dt t x) +
            p.V x * (2 * z.val t x ^ 1 * z.dt t x)) / 2 := by
        dsimp only [F']; ring
      rw [hF'_eq]
      exact hsum)
  exact h_res.2

private lemma poincare_zero (g g' : ℝ → ℝ) (hg : Continuous g) (hg' : Continuous g')
    (hg0 : g 0 = 0) (hderiv : ∀ x ∈ I, HasDerivAt g (g' x) x) :
    ∫ x in (0 : ℝ)..1, g x ^ 2 ≤ ∫ x in (0 : ℝ)..1, g' x ^ 2 := by
  have hpt : ∀ x ∈ I, g x ^ 2 ≤ ∫ y in (0 : ℝ)..1, g' y ^ 2 := by
    intro x hx
    have hftc : ∫ y in (0 : ℝ)..x, g' y = g x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
        (f := g) (f' := g')
        (fun y hy => hderiv y (by
          rw [Set.uIcc_of_le hx.1] at hy
          exact ⟨hy.1, le_trans hy.2 hx.2⟩))
        (hg'.intervalIntegrable 0 x)
      linarith [h, hg0]
    set c := g x
    have hnonneg : 0 ≤ ∫ y in (0 : ℝ)..x, (g' y - c) ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 (fun y _ => sq_nonneg _)
    have hexpand : ∫ y in (0 : ℝ)..x, (g' y - c) ^ 2 =
        (∫ y in (0 : ℝ)..x, g' y ^ 2) - 2 * c * (∫ y in (0 : ℝ)..x, g' y) +
        (∫ y in (0 : ℝ)..x, c ^ 2) := by
      have h1 : (fun y => (g' y - c) ^ 2) =
          fun y => (g' y ^ 2 - 2 * c * g' y) + c ^ 2 := by
        ext y; ring
      have hi1 : IntervalIntegrable (fun y => g' y ^ 2) volume 0 x :=
        (hg'.pow 2).intervalIntegrable 0 x
      have hi2 : IntervalIntegrable (fun y => 2 * c * g' y) volume 0 x :=
        (continuous_const.mul hg').intervalIntegrable 0 x
      have hi3 : IntervalIntegrable (fun _ => c ^ 2) volume 0 x :=
        intervalIntegrable_const
      rw [h1, intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul]
    rw [hexpand, hftc, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hcx : c ^ 2 ≤ ∫ y in (0 : ℝ)..x, g' y ^ 2 := by
      have h2x : (1 : ℝ) ≤ 2 - x := by linarith [hx.2]
      nlinarith [sq_nonneg c]
    have htail : 0 ≤ ∫ y in x..1, g' y ^ 2 :=
      intervalIntegral.integral_nonneg hx.2 (fun y _ => sq_nonneg _)
    have hsplit : (∫ y in (0 : ℝ)..x, g' y ^ 2) + (∫ y in x..1, g' y ^ 2) =
        ∫ y in (0 : ℝ)..1, g' y ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hg'.pow 2).intervalIntegrable 0 x) ((hg'.pow 2).intervalIntegrable x 1)
    linarith
  calc ∫ x in (0 : ℝ)..1, g x ^ 2
      ≤ ∫ _x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..1, g' y ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((hg.pow 2).intervalIntegrable 0 1) intervalIntegrable_const hpt
    _ = ∫ y in (0 : ℝ)..1, g' y ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

private lemma pointwise_bound {D s m K : ℝ} (p : Profile D) (f z : Perturbation)
    (hm : 0 < m)
    (hweights : ∀ x ∈ I, m ≤ p.W x ∧ m ≤ D * p.V x ∧
      m ≤ p.U x * p.V x / 2 ∧ p.W x ≤ K ∧ p.V x ≤ K)
    (hsmall : ∀ x ∈ I,
      |s * p.W x * f.val t x * p.V x| ≤ m / 4 ∧
      |s * p.W x * f.val t x * p.Vx x| ≤ m / 4 ∧ |s * p.V x * f.dx t x| ≤ m / 4)
    {x : ℝ} (hx : x ∈ I) :
    -p.W x * f.dx t x ^ 2 - D * p.V x * z.dx t x ^ 2 -
      p.U x * p.V x / 2 * z.val t x ^ 2 -
      s * p.W x * f.val t x * p.V x * f.dx t x * z.dx t x -
      s * p.W x * f.val t x * p.Vx x * f.dx t x * z.val t x -
      s * p.V x * f.dx t x * z.val t x ^ 2 ≤
    -(m / 2) * f.dx t x ^ 2 - (m / 2) * z.val t x ^ 2 := by
  obtain ⟨hW, hDV, hUV, _, _⟩ := hweights x hx
  obtain ⟨hs1, hs2, hs3⟩ := hsmall x hx
  have h1 : -(s * p.W x * f.val t x * p.V x * f.dx t x * z.dx t x) ≤
      m / 8 * f.dx t x ^ 2 + m / 8 * z.dx t x ^ 2 := by
    have ha : -(s * p.W x * f.val t x * p.V x * f.dx t x * z.dx t x) ≤
        |s * p.W x * f.val t x * p.V x| * (|f.dx t x| * |z.dx t x|) := by
      calc -(s * p.W x * f.val t x * p.V x * f.dx t x * z.dx t x)
          = -((s * p.W x * f.val t x * p.V x) * (f.dx t x * z.dx t x)) := by ring
        _ ≤ |(s * p.W x * f.val t x * p.V x) * (f.dx t x * z.dx t x)| := neg_le_abs _
        _ = |s * p.W x * f.val t x * p.V x| * (|f.dx t x| * |z.dx t x|) := by
            rw [abs_mul (s * p.W x * f.val t x * p.V x), abs_mul (f.dx t x)]
    have hb : |f.dx t x| * |z.dx t x| ≤ (f.dx t x ^ 2 + z.dx t x ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f.dx t x| - |z.dx t x|), sq_abs (f.dx t x), sq_abs (z.dx t x)]
    have hc : 0 ≤ |f.dx t x| * |z.dx t x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have h2 : -(s * p.W x * f.val t x * p.Vx x * f.dx t x * z.val t x) ≤
      m / 8 * f.dx t x ^ 2 + m / 8 * z.val t x ^ 2 := by
    have ha : -(s * p.W x * f.val t x * p.Vx x * f.dx t x * z.val t x) ≤
        |s * p.W x * f.val t x * p.Vx x| * (|f.dx t x| * |z.val t x|) := by
      calc -(s * p.W x * f.val t x * p.Vx x * f.dx t x * z.val t x)
          = -((s * p.W x * f.val t x * p.Vx x) * (f.dx t x * z.val t x)) := by ring
        _ ≤ |(s * p.W x * f.val t x * p.Vx x) * (f.dx t x * z.val t x)| := neg_le_abs _
        _ = |s * p.W x * f.val t x * p.Vx x| * (|f.dx t x| * |z.val t x|) := by
            rw [abs_mul (s * p.W x * f.val t x * p.Vx x), abs_mul (f.dx t x)]
    have hb : |f.dx t x| * |z.val t x| ≤ (f.dx t x ^ 2 + z.val t x ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f.dx t x| - |z.val t x|), sq_abs (f.dx t x), sq_abs (z.val t x)]
    have hc : 0 ≤ |f.dx t x| * |z.val t x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have h3 : -(s * p.V x * f.dx t x * z.val t x ^ 2) ≤ m / 4 * z.val t x ^ 2 := by
    have ha : -(s * p.V x * f.dx t x) ≤ |s * p.V x * f.dx t x| := neg_le_abs _
    nlinarith [sq_nonneg (z.val t x)]
  nlinarith [sq_nonneg (f.dx t x), sq_nonneg (z.dx t x), sq_nonneg (z.val t x)]

private lemma energy_deriv_le {D s m K : ℝ} (p : Profile D) (f z : Perturbation) (t : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hK : 0 < K)
    (hweights : ∀ x ∈ I, m ≤ p.W x ∧ m ≤ D * p.V x ∧
      m ≤ p.U x * p.V x / 2 ∧ p.W x ≤ K ∧ p.V x ≤ K)
    (hboundary : f.val t 0 = 0 ∧ f.val t 1 = 0 ∧ z.val t 0 = 0 ∧ z.val t 1 = 0)
    (heq : ∀ x ∈ I,
      f.dt t x = f.dxx t x - p.Vx x * f.dx t x -
        (p.U x + s * f.dx t x) * (p.Vx x * z.val t x + p.V x * z.dx t x) ∧
      p.V x * z.dt t x = D * p.V x * z.dxx t x + 2 * D * p.Vx x * z.dx t x -
        p.V x * f.dx t x * (1 + s * z.val t x))
    (hsmall : ∀ x ∈ I,
      |s * p.W x * f.val t x * p.V x| ≤ m / 4 ∧
      |s * p.W x * f.val t x * p.Vx x| ≤ m / 4 ∧ |s * p.V x * f.dx t x| ≤ m / 4) :
    ∫ x in (0 : ℝ)..1,
      (p.W x * f.val t x * f.dt t x + p.V x * z.val t x * z.dt t x) ≤
    -(m / K) * energy p f z t := by
  let B : ℝ → ℝ := fun x =>
    p.W x * f.val t x * f.dx t x - f.val t x * p.V x * z.val t x +
      D * p.V x * z.val t x * z.dx t x + D / 2 * p.Vx x * z.val t x ^ 2
  let B' : ℝ → ℝ := fun x =>
    ((-p.Vx x * p.W x * f.val t x + p.W x * f.dx t x) * f.dx t x +
      p.W x * f.val t x * f.dxx t x) -
    ((f.dx t x * p.V x + f.val t x * p.Vx x) * z.val t x +
      f.val t x * p.V x * z.dx t x) +
    ((D * p.Vx x * z.val t x + D * p.V x * z.dx t x) * z.dx t x +
      D * p.V x * z.val t x * z.dxx t x) +
    (D / 2 * (p.U x * p.V x / D) * z.val t x ^ 2 +
      D / 2 * p.Vx x * (2 * z.val t x ^ 1 * z.dx t x))
  have hB_deriv : ∀ x ∈ I, HasDerivAt B (B' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => p.W x * f.val t x * f.dx t x)
        ((-p.Vx x * p.W x * f.val t x + p.W x * f.dx t x) * f.dx t x +
          p.W x * f.val t x * f.dxx t x) x :=
      ((p.weightD x hx).mul (f.spaceD t x hx)).mul (f.spaceDD t x hx)
    have h2 : HasDerivAt (fun x => f.val t x * p.V x * z.val t x)
        ((f.dx t x * p.V x + f.val t x * p.Vx x) * z.val t x +
          f.val t x * p.V x * z.dx t x) x :=
      ((f.spaceD t x hx).mul (p.signalD x hx)).mul (z.spaceD t x hx)
    have h3 : HasDerivAt (fun x => D * p.V x * z.val t x * z.dx t x)
        ((D * p.Vx x * z.val t x + D * p.V x * z.dx t x) * z.dx t x +
          D * p.V x * z.val t x * z.dxx t x) x :=
      (((p.signalD x hx).const_mul D).mul (z.spaceD t x hx)).mul (z.spaceDD t x hx)
    have h4 : HasDerivAt (fun x => D / 2 * p.Vx x * z.val t x ^ 2)
        (D / 2 * (p.U x * p.V x / D) * z.val t x ^ 2 +
          D / 2 * p.Vx x * (2 * z.val t x ^ 1 * z.dx t x)) x :=
      ((p.signalDD x hx).const_mul (D / 2)).mul ((z.spaceD t x hx).pow 2)
    exact ((h1.sub h2).add h3).add h4
  have hB'_cont : Continuous B' := by
    have hc1 : Continuous (fun x =>
        (-p.Vx x * p.W x * f.val t x + p.W x * f.dx t x) * f.dx t x +
          p.W x * f.val t x * f.dxx t x) :=
      ((((p.vxCont.neg.mul p.wCont).mul (cont_val f t)).add
        (p.wCont.mul (cont_dx f t))).mul (cont_dx f t)).add
        ((p.wCont.mul (cont_val f t)).mul (cont_dxx f t))
    have hc2 : Continuous (fun x =>
        (f.dx t x * p.V x + f.val t x * p.Vx x) * z.val t x +
          f.val t x * p.V x * z.dx t x) :=
      ((((cont_dx f t).mul p.vCont).add ((cont_val f t).mul p.vxCont)).mul (cont_val z t)).add
        (((cont_val f t).mul p.vCont).mul (cont_dx z t))
    have hc3 : Continuous (fun x =>
        (D * p.Vx x * z.val t x + D * p.V x * z.dx t x) * z.dx t x +
          D * p.V x * z.val t x * z.dxx t x) :=
      (((((continuous_const.mul p.vxCont).mul (cont_val z t)).add
        ((continuous_const.mul p.vCont).mul (cont_dx z t))).mul (cont_dx z t)).add
        (((continuous_const.mul p.vCont).mul (cont_val z t)).mul (cont_dxx z t)))
    have hc4 : Continuous (fun x =>
        D / 2 * (p.U x * p.V x / D) * z.val t x ^ 2 +
          D / 2 * p.Vx x * (2 * z.val t x ^ 1 * z.dx t x)) :=
      ((continuous_const.mul ((p.uCont.mul p.vCont).div_const D)).mul ((cont_val z t).pow 2)).add
        ((continuous_const.mul p.vxCont).mul
          ((continuous_const.mul ((cont_val z t).pow 1)).mul (cont_dx z t)))
    exact ((hc1.sub hc2).add hc3).add hc4
  have hB_int : ∫ x in (0 : ℝ)..1, B' x = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := B) (f' := B')
      (fun x hx => hB_deriv x (by rw [Set.uIcc_of_le (by norm_num)] at hx; exact hx))
      (hB'_cont.intervalIntegrable 0 1)
    rw [h]
    simp [B, hboundary.1, hboundary.2.1, hboundary.2.2.1, hboundary.2.2.2]
  let E'int : ℝ → ℝ := fun x =>
    p.W x * f.val t x * f.dt t x + p.V x * z.val t x * z.dt t x
  let Dint : ℝ → ℝ := fun x =>
    -p.W x * f.dx t x ^ 2 - D * p.V x * z.dx t x ^ 2 -
      p.U x * p.V x / 2 * z.val t x ^ 2 -
      s * p.W x * f.val t x * p.V x * f.dx t x * z.dx t x -
      s * p.W x * f.val t x * p.Vx x * f.dx t x * z.val t x -
      s * p.V x * f.dx t x * z.val t x ^ 2
  have hE'_eq : ∀ x ∈ I, E'int x - B' x = Dint x := by
    intro x hx
    obtain ⟨hf_eq, hz_eq⟩ := heq x hx
    have hWU : p.W x * p.U x = 1 := p.inverse x hx
    have hDne : D ≠ 0 := hD.ne'
    dsimp only [E'int, B', Dint]
    have hVzt : p.V x * z.val t x * z.dt t x = z.val t x * (p.V x * z.dt t x) := by ring
    rw [hVzt, hf_eq, hz_eq]
    have hDiv : D / 2 * (p.U x * p.V x / D) = p.U x * p.V x / 2 := by
      field_simp [hDne]
    rw [hDiv]
    linear_combination -(f.val t x * (p.Vx x * z.val t x + p.V x * z.dx t x)) * hWU
  have hE'_cont : Continuous E'int :=
    ((p.wCont.mul (cont_val f t)).mul (cont_dt f t)).add
      ((p.vCont.mul (cont_val z t)).mul (cont_dt z t))
  have hD_cont : Continuous Dint := by
    have hc1 : Continuous (fun x => -p.W x * f.dx t x ^ 2) :=
      p.wCont.neg.mul ((cont_dx f t).pow 2)
    have hc2 : Continuous (fun x => D * p.V x * z.dx t x ^ 2) :=
      (continuous_const.mul p.vCont).mul ((cont_dx z t).pow 2)
    have hc3 : Continuous (fun x => p.U x * p.V x / 2 * z.val t x ^ 2) :=
      ((p.uCont.mul p.vCont).div_const 2).mul ((cont_val z t).pow 2)
    have hc4 : Continuous (fun x => s * p.W x * f.val t x * p.V x * f.dx t x * z.dx t x) :=
      (((((continuous_const.mul p.wCont).mul (cont_val f t)).mul p.vCont).mul
        (cont_dx f t)).mul (cont_dx z t))
    have hc5 : Continuous (fun x => s * p.W x * f.val t x * p.Vx x * f.dx t x * z.val t x) :=
      (((((continuous_const.mul p.wCont).mul (cont_val f t)).mul p.vxCont).mul
        (cont_dx f t)).mul (cont_val z t))
    have hc6 : Continuous (fun x => s * p.V x * f.dx t x * z.val t x ^ 2) :=
      (((continuous_const.mul p.vCont).mul (cont_dx f t)).mul ((cont_val z t).pow 2))
    exact ((((hc1.sub hc2).sub hc3).sub hc4).sub hc5).sub hc6
  have hstep1 : ∫ x in (0 : ℝ)..1, E'int x = ∫ x in (0 : ℝ)..1, Dint x := by
    have hsub : ∫ x in (0 : ℝ)..1, (E'int x - B' x) =
        (∫ x in (0 : ℝ)..1, E'int x) - ∫ x in (0 : ℝ)..1, B' x :=
      intervalIntegral.integral_sub
        (hE'_cont.intervalIntegrable 0 1) (hB'_cont.intervalIntegrable 0 1)
    have hcongr : ∫ x in (0 : ℝ)..1, (E'int x - B' x) = ∫ x in (0 : ℝ)..1, Dint x :=
      intervalIntegral.integral_congr fun x hx =>
        hE'_eq x (by rw [Set.uIcc_of_le (by norm_num)] at hx; exact hx)
    linarith
  have hstep2 : ∫ x in (0 : ℝ)..1, Dint x ≤
      ∫ x in (0 : ℝ)..1, (-(m / 2) * f.dx t x ^ 2 - (m / 2) * z.val t x ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (hD_cont.intervalIntegrable 0 1)
      (((continuous_const.mul ((cont_dx f t).pow 2)).sub
        (continuous_const.mul ((cont_val z t).pow 2))).intervalIntegrable 0 1)
      (fun x hx => pointwise_bound p f z hm hweights hsmall hx)
  have hpoinc : ∫ x in (0 : ℝ)..1, f.val t x ^ 2 ≤ ∫ x in (0 : ℝ)..1, f.dx t x ^ 2 :=
    poincare_zero (f.val t) (f.dx t) (cont_val f t) (cont_dx f t) hboundary.1
      (fun x hx => f.spaceD t x hx)
  have hstep3 : ∫ x in (0 : ℝ)..1, (-(m / 2) * f.dx t x ^ 2 - (m / 2) * z.val t x ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (-(m / 2) * f.val t x ^ 2 - (m / 2) * z.val t x ^ 2) := by
    have hi_fdx : IntervalIntegrable (fun x => -(m / 2) * f.dx t x ^ 2) volume 0 1 :=
      (continuous_const.mul ((cont_dx f t).pow 2)).intervalIntegrable 0 1
    have hi_fv : IntervalIntegrable (fun x => -(m / 2) * f.val t x ^ 2) volume 0 1 :=
      (continuous_const.mul ((cont_val f t).pow 2)).intervalIntegrable 0 1
    have hi_zv : IntervalIntegrable (fun x => (m / 2) * z.val t x ^ 2) volume 0 1 :=
      (continuous_const.mul ((cont_val z t).pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi_fdx hi_zv,
        intervalIntegral.integral_sub hi_fv hi_zv]
    simp only [intervalIntegral.integral_const_mul]
    nlinarith
  have hstep4 : ∫ x in (0 : ℝ)..1, (-(m / 2) * f.val t x ^ 2 - (m / 2) * z.val t x ^ 2) ≤
      -(m / K) * energy p f z t := by
    unfold energy
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact ((continuous_const.mul ((cont_val f t).pow 2)).sub
        (continuous_const.mul ((cont_val z t).pow 2))).intervalIntegrable 0 1
    · exact (continuous_const.mul
        (((p.wCont.mul ((cont_val f t).pow 2)).add
          (p.vCont.mul ((cont_val z t).pow 2))).div_const 2)).intervalIntegrable 0 1
    · intro x hx
      obtain ⟨_, _, _, hWK, hVK⟩ := hweights x hx
      have hmK : 0 < m / K := div_pos hm hK
      have h1 : (m / K) * (p.W x * f.val t x ^ 2) ≤ m * f.val t x ^ 2 := by
        have : m / K * p.W x ≤ m := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hK]
          nlinarith
        nlinarith [sq_nonneg (f.val t x)]
      have h2 : (m / K) * (p.V x * z.val t x ^ 2) ≤ m * z.val t x ^ 2 := by
        have : m / K * p.V x ≤ m := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hK]
          nlinarith
        nlinarith [sq_nonneg (z.val t x)]
      linarith
  linarith

end OMA.P_arxiv_2101_07405

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_07405.main := by
  intro D T s m K p f z hD hm hK hweights hboundary heq hsmall t ht
  let G : ℝ → ℝ := fun τ => Real.exp ((m / K) * τ) * energy p f z τ
  let E' : ℝ → ℝ := fun τ =>
    ∫ x in (0 : ℝ)..1,
      (p.W x * f.val τ x * f.dt τ x + p.V x * z.val τ x * z.dt τ x)
  let G' : ℝ → ℝ := fun τ =>
    Real.exp ((m / K) * τ) * (E' τ + (m / K) * energy p f z τ)
  have hG_deriv : ∀ τ, HasDerivAt G (G' τ) τ := by
    intro τ
    have hexp : HasDerivAt (fun τ => Real.exp ((m / K) * τ))
        (Real.exp ((m / K) * τ) * (m / K)) τ := by
      have h := ((hasDerivAt_id τ).const_mul (m / K)).exp
      simpa [mul_comm] using h
    have hmul := hexp.mul (OMA.P_arxiv_2101_07405.energy_hasDerivAt p f z τ)
    have hG'_eq : G' τ =
        Real.exp ((m / K) * τ) * (m / K) * energy p f z τ +
          Real.exp ((m / K) * τ) *
            ∫ x in (0 : ℝ)..1,
              (p.W x * f.val τ x * f.dt τ x + p.V x * z.val τ x * z.dt τ x) := by
      dsimp only [G', E']; ring
    rw [hG'_eq]
    exact hmul
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun τ => (hG_deriv τ).continuousAt
  have hanti : AntitoneOn G (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont.continuousOn
      (fun τ _ => (hG_deriv τ).hasDerivWithinAt)
      (fun τ hτ => by
        have hτ' : τ ∈ Set.Icc 0 T := interior_subset hτ
        have hle := OMA.P_arxiv_2101_07405.energy_deriv_le p f z τ hD hm hK
          hweights (hboundary τ hτ') (heq τ hτ') (hsmall τ hτ')
        have hexp_pos : 0 ≤ Real.exp ((m / K) * τ) := (Real.exp_pos _).le
        dsimp only [G', E']
        nlinarith)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hGt : G t ≤ G 0 := hanti h0 ht ht.1
  dsimp only [G] at hGt
  simp only [mul_zero, Real.exp_zero, one_mul] at hGt
  have hexp_pos : 0 ≤ Real.exp (-(m / K) * t) := (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hGt hexp_pos
  have hcancel : Real.exp (-(m / K) * t) * (Real.exp ((m / K) * t) * energy p f z t) =
      energy p f z t := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -(m / K) * t + (m / K) * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  linarith
