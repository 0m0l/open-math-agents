import OMAStatements.S_mo_186740
/- References:
Iosif Pinelis, Optimum Bounds for the Distributions of Martingales in Banach Spaces, Theorem 3.5 (1994), https://doi.org/10.1214/aop/1176988477
TOM, Best possible concentration inequality in high dimensions (2014), https://mathoverflow.net/questions/186740
-/

open MeasureTheory ProbabilityTheory Real Finset
namespace OMA.Mo186740Proof

-- The power series has nonnegative coefficients as a function of the squared argument.
lemma coshChord {t z u v a b : ℝ}
    (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hle : z ≤ a * u + b * v) :
    cosh (t * √z) ≤ a * cosh (t * √u) + b * cosh (t * √v) := by
  have hs (w : ℝ) (hw : 0 ≤ w) :
      HasSum (fun k : ℕ => ((t ^ 2) ^ k / ((2 * k).factorial : ℝ)) * w ^ k)
        (cosh (t * √w)) := by
    convert Real.hasSum_cosh (t * √w) using 1
    ext k
    rw [pow_mul, mul_pow, Real.sq_sqrt hw, mul_pow]
    ring
  rw [← (hs z hz).tsum_eq, ← ((hs u hu).mul_left a |>.add ((hs v hv).mul_left b)).tsum_eq]
  apply Summable.tsum_le_tsum _ (hs z hz).summable
    (((hs u hu).mul_left a).add ((hs v hv).mul_left b)).summable
  intro k
  have hpow := (convexOn_pow (𝕜 := ℝ) k).2
    (show u ∈ Set.Ici (0 : ℝ) from hu) (show v ∈ Set.Ici (0 : ℝ) from hv) ha hb hab
  change (a * u + b * v) ^ k ≤ a * u ^ k + b * v ^ k at hpow
  calc
    _ ≤ (t ^ 2) ^ k / ((2 * k).factorial : ℝ) * (a * u ^ k + b * v ^ k) :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hz hle k).trans hpow) (by positivity)
    _ = _ := by ring

lemma coshStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (p q : E) (hq : ‖q‖ ≤ 1) :
    cosh (t * ‖p + q‖) ≤ cosh (t * ‖p‖) * cosh t +
      (sinh (t * ‖p‖) * sinh t / ‖p‖) * inner ℝ p q := by
  by_cases hp : ‖p‖ = 0
  · have hp' : p = 0 := norm_eq_zero.mp hp
    simp [hp', Real.cosh_le_cosh, abs_mul, abs_of_nonneg (norm_nonneg q)]
    calc
      |t| * ‖q‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hq (abs_nonneg t)
      _ = _ := mul_one _
  let r := ‖p‖
  let c := inner ℝ p q / r
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp)
  have hcr : c * r = inner ℝ p q := div_mul_cancel₀ _ hr.ne'
  have hc : |c| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    have h := mul_le_mul_of_nonneg_left hq (norm_nonneg p)
    exact (abs_real_inner_le_norm p q).trans (by simpa [r] using h)
  -- Compare with the two collinear unit increments using their squared norms.
  let a := (1 + c) / 2
  let b := (1 - c) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp hc).1]
  have hb : 0 ≤ b := by dsimp [b]; linarith [(abs_le.mp hc).2]
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hle : ‖p + q‖ ^ 2 ≤ a * (r + 1)^2 + b * (r - 1)^2 := by
    rw [norm_add_sq_real]
    change r ^ 2 + 2 * inner ℝ p q + ‖q‖ ^ 2 ≤ _
    have hq2 := pow_le_pow_left₀ (norm_nonneg q) hq 2
    rw [← hcr]
    dsimp [a, b]
    nlinarith
  have hch := coshChord (t := t) (sq_nonneg ‖p + q‖) (sq_nonneg (r + 1))
    (sq_nonneg (r - 1)) ha hb hab hle
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ r + 1),
    Real.sqrt_sq_eq_abs] at hch
  have habs (s : ℝ) : cosh (t * |s|) = cosh (t * s) := by
    rcases abs_choice s with h | h
    · rw [h]
    · rw [h, mul_neg, Real.cosh_neg]
  simp only [habs, mul_add, mul_sub, mul_one, Real.cosh_add, Real.cosh_sub] at hch
  convert hch using 1
  change _ + (sinh (t * r) * sinh t / r) * inner ℝ p q = _
  dsimp [a, b, c]
  ring

lemma factorialBound (k : ℕ) : 2 ^ k * k.factorial ≤ (2 * k).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    calc
      _ = (2 * (k + 1)) * (2 ^ k * k.factorial) := by ring
      _ ≤ (2 * (k + 1)) * (2 * k).factorial := Nat.mul_le_mul_left _ ih
      _ ≤ _ := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        apply Nat.mul_le_mul_left
        simpa only [one_mul] using Nat.mul_le_mul_right ((2 * k).factorial)
          (show 1 ≤ 2 * k + 1 by omega)

lemma coshGaussian (t : ℝ) : cosh t ≤ exp (t ^ 2 / 2) := by
  rw [Real.cosh_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine Summable.tsum_le_tsum ?_ (Real.hasSum_cosh t).summable ?_
  · intro k
    rw [pow_mul, div_pow, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast factorialBound k
  · exact Real.summable_pow_div_factorial _

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma coshBounded (t : ℝ) {Y : Ω → E}
    (hY : Measurable Y) {R : ℝ} (hR : ∀ ω, ‖Y ω‖ ≤ R) :
    Integrable (fun ω => cosh (t * ‖Y ω‖)) P := by
  apply Integrable.of_bound (hY.norm.const_mul t).cosh.aestronglyMeasurable (cosh (|t| * R))
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh, abs_mul,
    abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (hR ω) (abs_nonneg t)).trans (le_abs_self _)

lemma integralStep [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    (t : ℝ) {Y Z : Ω → E} (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun Y Z P) {R : ℝ} (hR : ∀ ω, ‖Y ω‖ ≤ R)
    (hz : ∀ ω, ‖Z ω‖ ≤ 1) (hzero : ∫ ω, Z ω ∂P = 0) :
    (∫ ω, cosh (t * ‖Y ω + Z ω‖) ∂P) ≤
      (∫ ω, cosh (t * ‖Y ω‖) ∂P) * cosh t := by
  let F : E × E → ℝ := fun p => cosh (t * ‖p.1 + p.2‖)
  have hF : Continuous F := Real.continuous_cosh.comp
    (continuous_const.mul (continuous_fst.add continuous_snd).norm)
  let g : Ω × Ω → E × E := fun p => (Y p.1, Z p.2)
  have hg : Measurable g :=
    (hY.comp measurable_fst).prodMk (hZ.comp measurable_snd)
  have hprod : Measure.map g (P.prod P) = (Measure.map Y P).prod (Measure.map Z P) :=
    (Measure.map_prod_map P P hY hZ).symm
  have hint : Integrable (F ∘ g) (P.prod P) := by
    apply coshBounded t ((hY.comp measurable_fst).add (hZ.comp measurable_snd))
    intro p
    exact (norm_add_le _ _).trans (add_le_add (hR p.1) (hz p.2))
  have hsplit : (∫ ω, cosh (t * ‖Y ω + Z ω‖) ∂P) =
      ∫ a, ∫ b, cosh (t * ‖Y a + Z b‖) ∂P ∂P := by
    calc
      _ = ∫ p, F p ∂Measure.map (fun ω => (Y ω, Z ω)) P :=
        (integral_map (hY.prodMk hZ).aemeasurable hF.measurable.aestronglyMeasurable).symm
      _ = ∫ p, F p ∂Measure.map g (P.prod P) := by
        rw [hprod, IndepFun.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable hind]
      _ = ∫ p, (F ∘ g) p ∂P.prod P :=
        integral_map hg.aemeasurable hF.measurable.aestronglyMeasurable
      _ = _ := integral_prod _ hint
  have hZi : Integrable Z P :=
    Integrable.of_bound hZ.aestronglyMeasurable 1 (Filter.Eventually.of_forall hz)
  have hrow (p : E) : (∫ ω, cosh (t * ‖p + Z ω‖) ∂P) ≤ cosh (t * ‖p‖) * cosh t := by
    let A := cosh (t * ‖p‖) * cosh t
    let B := sinh (t * ‖p‖) * sinh t / ‖p‖
    have hi : Integrable (fun ω => inner ℝ p (Z ω)) P := by
      apply Integrable.of_bound
        (((continuous_const.inner continuous_id).measurable.comp hZ).aestronglyMeasurable) ‖p‖
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm p (Z ω)).trans
        (by have h := mul_le_mul_of_nonneg_left (hz ω) (norm_nonneg p); simpa using h)
    have hzero' : (∫ ω, inner ℝ p (Z ω) ∂P) = 0 := by
      rw [integral_inner hZi, hzero, inner_zero_right]
    have hleft : Integrable (fun ω => cosh (t * ‖p + Z ω‖)) P :=
      coshBounded t (measurable_const.add hZ) fun ω =>
        (norm_add_le _ _).trans (add_le_add_right (hz ω) ‖p‖)
    have hright : Integrable (fun ω => A + B * inner ℝ p (Z ω)) P :=
      (integrable_const A).add (hi.const_mul B)
    calc
      _ ≤ ∫ ω, A + B * inner ℝ p (Z ω) ∂P :=
        integral_mono hleft hright (fun ω => coshStep t p (Z ω) (hz ω))
      _ = A := by
        rw [integral_add (integrable_const A) (hi.const_mul B), integral_const_mul B, hzero']
        simp
  rw [hsplit, ← integral_mul_const]
  exact integral_mono (hint.integral_prod_left) ((coshBounded t hY hR).mul_const _) (fun a => hrow (Y a))

lemma tailBound
    {Y : Ω → E} (hY : Measurable Y) {R : ℝ} (hR : ∀ ω, ‖Y ω‖ ≤ R)
    (N : ℝ) (hN : 0 < N) (x : ℝ) (hx : 0 ≤ x)
    (hmom : ∀ t : ℝ, (∫ ω, cosh (t * ‖Y ω‖) ∂P) ≤ exp (t ^ 2 * N / 2)) :
    (P {ω | x < ‖Y ω‖}).toReal ≤ 2 * exp (-x ^ 2 / (2 * N)) := by
  let t := x / N
  have ht : 0 ≤ t := div_nonneg hx hN.le
  have hi := coshBounded (P := P) t hY hR
  have hs : {ω | x < ‖Y ω‖} ⊆ {ω | exp (t * x) / 2 ≤ cosh (t * ‖Y ω‖)} := by
    intro ω hω
    change x < ‖Y ω‖ at hω
    change exp (t * x) / 2 ≤ cosh (t * ‖Y ω‖)
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht)
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(t * ‖Y ω‖))]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => (Real.cosh_pos (t * ‖Y ω‖)).le))
    hi (exp (t * x) / 2)
  have hmul := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hs)
    (by positivity : 0 ≤ exp (t * x) / 2)).trans (hmarkov.trans (hmom t))
  change (exp (t * x) / 2) * (P {ω | x < ‖Y ω‖}).toReal ≤ _ at hmul
  calc
    _ ≤ 2 * exp (t ^ 2 * N / 2) / exp (t * x) := by
      apply (le_div_iff₀ (Real.exp_pos _)).2
      nlinarith only [hmul]
    _ = 2 * exp (-x ^ 2 / (2 * N)) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 1
      congr 1
      dsimp [t]
      field_simp
      ring

end OMA.Mo186740Proof

open OMA.Mo186740Proof

theorem OMA.solution : type_of% @OMA.S_mo_186740.main := by
  classical
  intro d n hn Ω _ P _ X hX hind hnorm hzero x hx
  let Y (s : Finset (Fin n)) (ω : Ω) := ∑ i ∈ s, X i ω
  have hY (s : Finset (Fin n)) : Measurable (Y s) :=
    Finset.measurable_sum _ fun i _ => hX i
  have hbound (s : Finset (Fin n)) (ω : Ω) : ‖Y s ω‖ ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ s, ‖X i ω‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i _ => hnorm i ω
      _ = _ := by simp
  have hmoment (t : ℝ) (s : Finset (Fin n)) :
      (∫ ω, cosh (t * ‖Y s ω‖) ∂P) ≤ exp (t ^ 2 / 2) ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp [Y]
    | @insert i s hi ih =>
      have hind' : IndepFun (Y s) (X i) P := by
        simpa only [Y, ← Finset.sum_apply] using hind.indepFun_finsetSum_of_notMem hX hi
      have hadd (ω : Ω) : Y (insert i s) ω = Y s ω + X i ω := by
        simp [Y, sum_insert hi, add_comm]
      simp only [hadd, card_insert_of_notMem hi, pow_succ]
      exact (integralStep t (hY s) (hX i) hind' (hbound s) (hnorm i) (hzero i)).trans
        (mul_le_mul ih (coshGaussian t) (Real.cosh_pos _).le (by positivity))
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply tailBound (hY univ) (hbound univ) (n : ℝ) hN x hx
  intro t
  have hm := hmoment t univ
  rw [card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at hm
  convert hm using 2
  ring
