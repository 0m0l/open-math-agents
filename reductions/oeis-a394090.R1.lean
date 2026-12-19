import OMAStatements.S_oeis_a394090

-- Credit: @para1lel
-- Dyadic interval certificates for the quarter-circle least-squares problem.
namespace OMA.R_oeis_a394090_R1

open OMA.S_oeis_a394090 Real Polynomial

noncomputable section

private def node (k i : ℕ) : ℝ := i / (2 : ℝ)^k

/-- Dyadic sine samples, constructed by square roots alone. -/
private def radical : ℕ → ℕ → ℝ
  | 0, i => i
  | k+1, i => √((1 - (if i ≤ 2^k then radical k (2^k-i) else -radical k (i-2^k))) / 2)

private lemma node_bounds (k i : ℕ) (hi : i ≤ 2^k) : 0 ≤ node k i ∧ node k i ≤ 1 := by
  unfold node
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast hi

private lemma radical_eq (k i : ℕ) (hi : i ≤ 2^k) :
    radical k i = sin (π/2 * node k i) := by
  induction k generalizing i with
  | zero =>
    norm_num at hi
    interval_cases i <;> simp [node,radical]
  | succ k ih =>
    let z := π/2 * node (k+1) i
    have hz : 0 ≤ sin z := by
      have hp := Real.pi_pos
      obtain ⟨h₁,h₂⟩ := node_bounds _ _ hi
      apply sin_nonneg_of_nonneg_of_le_pi
      · unfold z; positivity
      unfold z; nlinarith
    have hd : (if i ≤ 2^k then radical k (2^k-i) else -radical k (i-2^k)) = cos (2*z) := by
      rw [← sin_pi_div_two_sub]
      split_ifs with h
      · rw [ih _ (Nat.sub_le _ _)]
        congr 1
        unfold z node
        rw [Nat.cast_sub h]
        push_cast
        rw [pow_succ]
        field_simp
      · rw [ih _ (by rw [pow_succ] at hi; omega), ← sin_neg]
        congr 1
        unfold z node
        rw [Nat.cast_sub (by omega)]
        push_cast
        rw [pow_succ]
        field_simp
        ring
    rw [radical, hd]
    have hv : (1 - cos (2*z)) / 2 = sin z ^ 2 := by
      rw [cos_two_mul']
      linarith [sin_sq_add_cos_sq z]
    rw [hv, Real.sqrt_sq hz]

private def curve (c x : ℝ) : ℝ := sin (π/2 * x) ^ (1/c)
private def arc (x : ℝ) : ℝ := √(2*x-x^2)
private def sample (c : ℝ) (k i : ℕ) : ℝ := radical k i ^ (1/c)

private lemma sample_eq (c : ℝ) (k i : ℕ) (hi : i ≤ 2^k) :
    sample c k i = curve c (node k i) := by
  rw [sample,radical_eq k i hi,curve]

private lemma curve_mono {c d x y : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : curve c x ≤ curve d y := by
  have hd := hc.trans_le hcd
  have hp := Real.pi_pos
  have ha : π/2*x ≤ π/2*y := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hb : π/2*y ≤ π/2 := by nlinarith
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ π/2*x) (by linarith)
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) hb ha
  have hpow : 1/d ≤ 1/c := one_div_le_one_div_of_le hc hcd
  exact (Real.rpow_le_rpow_of_exponent_ge_of_imp hn (Real.sin_le_one _) hpow
    (fun _ he => False.elim ((by positivity : 0 < 1/c).ne' he))).trans
    (Real.rpow_le_rpow hn hs (by positivity))

private lemma arc_mono {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1) : arc x ≤ arc y := by
  apply Real.sqrt_le_sqrt
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-x-y by linarith)]

private def loss (c x : ℝ) := (curve c x - arc x)^2

private def total (k : ℕ) (w : ℕ → ℝ) := (∑ i ∈ Finset.range (2^k), w i) / (2:ℝ)^k

private lemma step_integral (k i : ℕ) (b : ℝ) :
    (∫ _ in node k i..node k (i+1), b) = b / (2:ℝ)^k := by
  rw [intervalIntegral.integral_const, smul_eq_mul, node, node]
  push_cast
  ring

private lemma squeeze (k : ℕ) (u v : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ i < 2^k, ∀ x : ℝ, node k i ≤ x → x ≤ node k (i+1) →
      u i ≤ loss c x ∧ loss c x ≤ v i) :
    total k u ≤ I c ∧ I c ≤ total k v := by
  have hcont : Continuous (loss c) := by
    have hpow : Continuous (curve c) :=
      (show Continuous (fun x : ℝ => sin (π/2*x)) by fun_prop).rpow_const
        (fun _ => Or.inr (by positivity))
    exact (hpow.sub (show Continuous arc by unfold arc; fun_prop)).pow 2
  have hint (i : ℕ) (_ : i < 2^k) : IntervalIntegrable (loss c) MeasureTheory.volume
      (node k i) (node k (i+1)) := hcont.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hzero : node k 0 = 0 := by simp [node]
  have hend : node k (2^k) = 1 := by simp [node]
  rw [hzero,hend] at hsum
  change total k u ≤ (∫ x in (0:ℝ)..1, loss c x) ∧
    (∫ x in (0:ℝ)..1, loss c x) ≤ total k v
  have hn (i : ℕ) : node k i ≤ node k (i+1) := by
    unfold node; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [← hsum, total, total, Finset.sum_div, Finset.sum_div]
  constructor
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [← step_integral]
    exact intervalIntegral.integral_mono_on (hn i) intervalIntegrable_const
      (hint i (Finset.mem_range.mp hi)) fun x hx => (h i (Finset.mem_range.mp hi) x hx.1 hx.2).1
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← step_integral]
  exact intervalIntegral.integral_mono_on (hn i) (hint i (Finset.mem_range.mp hi))
    intervalIntegrable_const fun x hx => (h i (Finset.mem_range.mp hi) x hx.1 hx.2).2

/-- Each cell gives a signed discrepancy interval. Its endpoints increase
with the parameter. Truncate its distances from zero before squaring. -/
private def above (c : ℝ) (k i : ℕ) := max 0 (sample c k i - arc (node k (i+1)))
private def below (c : ℝ) (k i : ℕ) := max 0 (arc (node k i) - sample c k (i+1))

private def upper (c : ℝ) (k i : ℕ) :=
  max (sample c k (i+1) - arc (node k i)) (arc (node k (i+1)) - sample c k i)

private def U (k : ℕ) (c : ℝ) := total k (fun i => (upper c k i)^2)
private def L (k : ℕ) (a b : ℝ) := total k (fun i => (max (above a k i) (below b k i))^2)

private lemma bounds (k : ℕ) {a b c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) :
    L k a b ≤ I c ∧ I c ≤ U k c := by
  have hc := ha.trans_le hac
  refine squeeze k _ _ c hc ?_
  intro i hi x hx hy
  have h₀ := (node_bounds k i hi.le).1
  have h₁ := (node_bounds k (i+1) hi).2
  have hx₀ := h₀.trans hx
  have hx₁ := hy.trans h₁
  have h₁a := arc_mono hx hx₁
  have h₂a := arc_mono hy h₁
  have h₁c := curve_mono hc le_rfl h₀ hx hx₁
  have h₂c := curve_mono hc le_rfl hx₀ hy h₁
  have h₃c := curve_mono ha hac h₀ hx hx₁
  have h₄c := curve_mono hc hcb hx₀ hy h₁
  unfold loss upper above below
  simp only [sample_eq _ k i hi.le, sample_eq _ k (i+1) hi]
  constructor
  · rw [sq_le_sq,abs_of_nonneg (le_max_of_le_left (le_max_left _ _))]
    exact max_le (max_le (abs_nonneg _) ((sub_le_sub h₃c h₂a).trans (le_abs_self _)))
      (max_le (abs_nonneg _) ((sub_le_sub h₁a h₄c).trans
        (by rw [← neg_sub]; exact neg_le_abs _)))
  rw [sq_le_sq]
  refine le_trans (abs_le.mpr ⟨?_,?_⟩) (le_abs_self _)
  · rw [neg_le, neg_sub]
    exact le_max_of_le_right (sub_le_sub h₂a h₁c)
  exact le_max_of_le_left (sub_le_sub h₂c h₁a)

private def leftTest := total 8 (fun i => (below 2 8 i)^2)
private def rightTest := total 8 (fun i => (above 3 8 i)^2)

private lemma tails {c : ℝ} (hc : 0 < c) :
    (c ≤ 2 → leftTest ≤ I c) ∧ (3 ≤ c → rightTest ≤ I c) := by
  constructor
  · intro hc₂
    refine le_trans ?_ (bounds 8 hc le_rfl hc₂).1
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (le_max_left _ _) (le_max_right _ _) _
  intro h₃c
  refine le_trans ?_ (bounds 8 (by norm_num : (0:ℝ) < 3) h₃c le_rfl).1
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (le_max_left _ _) (le_max_left _ _) _

private def lo (P : ℚ[X]) (a b : ℝ) :=
  ∑ j ∈ Finset.range (P.natDegree+1),
    min ((P.coeff j : ℝ)*a^j) ((P.coeff j : ℝ)*b^j)
private def hi (P : ℚ[X]) (a b : ℝ) :=
  ∑ j ∈ Finset.range (P.natDegree+1),
    max ((P.coeff j : ℝ)*a^j) ((P.coeff j : ℝ)*b^j)

private lemma zero_box {P : ℚ[X]} {a b c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hcb : c ≤ b) (hp : aeval c P = 0) : lo P a b ≤ 0 ∧ 0 ≤ hi P a b := by
  have h (j : ℕ) :
      min ((P.coeff j : ℝ)*a^j) ((P.coeff j : ℝ)*b^j) ≤ (P.coeff j : ℝ)*c^j ∧
      (P.coeff j : ℝ)*c^j ≤ max ((P.coeff j : ℝ)*a^j) ((P.coeff j : ℝ)*b^j) := by
    have h₁ := pow_le_pow_left₀ ha hac j
    have h₂ := pow_le_pow_left₀ (ha.trans hac) hcb j
    rcases le_total 0 (P.coeff j : ℝ) with h | h
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h₁ h),
        le_max_of_le_right (mul_le_mul_of_nonneg_left h₂ h)⟩
    exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h₂ h),
      le_max_of_le_left (mul_le_mul_of_nonpos_left h₁ h)⟩
  rw [← hp,aeval_eq_sum_range]
  simp only [Rat.smul_def]
  exact ⟨Finset.sum_le_sum (fun j _ => (h j).1),Finset.sum_le_sum (fun j _ => (h j).2)⟩

private lemma locate {c : ℝ} (hc : 2 < c) (hc' : c < 3) (k : ℕ) :
    ∃ i < 2^k, 2 + node k i ≤ c ∧ c ≤ 2 + node k (i+1) := by
  let t := (c-2) * (2:ℝ)^k
  have hd : 0 < (2:ℝ)^k := by positivity
  have ht : 0 ≤ t := mul_nonneg (by linarith) hd.le
  refine ⟨⌊t⌋₊, (Nat.floor_lt ht).mpr ?_,?_,?_⟩
  · push_cast
    unfold t
    nlinarith
  · rw [add_comm,← le_sub_iff_add_le, node,div_le_iff₀ hd]
    exact Nat.floor_le ht
  rw [add_comm,← sub_le_iff_le_add, node,le_div_iff₀ hd]
  push_cast
  exact (Nat.lt_floor_add_one t).le

/-- A single 256-panel test, independent of the polynomial. Compare
with the rational parameter 9/4 on both unbounded parameter ranges. -/
def H1 : Prop := U 8 (9/4) < min leftTest rightTest

/-- For each nonzero rational polynomial give a finite certificate at
some dyadic resolution. Discard parameter cells on which the polynomial
has a definite sign by the termwise test. All surviving cells must lose
to one rational competitor. Only algebraic numbers enter these tests:
the trigonometric samples are nested radicals, and the powers have
rational exponents, even at the endpoints of the parameter cells. -/
def H2 : Prop := ∀ P : ℚ[X], P ≠ 0 → ∃ k : ℕ, ∃ d : ℚ, 0 < d ∧ ∀ i < 2^k,
  let a := 2 + node k i
  let b := 2 + node k (i+1)
  lo P a b ≤ 0 → 0 ≤ hi P a b → U k d < L k a b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394090.main := by
  intro ht hpoly c hc hmin
  have hcost := (hmin (9/4) (by norm_num)).trans
    (bounds 8 (by norm_num : (0:ℝ) < 9/4) le_rfl le_rfl).2
  have hlt := lt_of_le_of_lt hcost ht
  have ha : 2 < c := lt_of_not_ge fun h =>
    (not_le_of_gt (lt_of_lt_of_le hlt (min_le_left _ _))) ((tails hc).1 h)
  have hb : c < 3 := lt_of_not_ge fun h =>
    (not_le_of_gt (lt_of_lt_of_le hlt (min_le_right _ _))) ((tails hc).2 h)
  rintro ⟨P,hP,hPc⟩
  obtain ⟨k,d,hd,hcert⟩ := hpoly P hP
  obtain ⟨i,hi,h₁,h₂⟩ := locate ha hb k
  have hpos : 0 < 2 + node k i := by have := (node_bounds k i hi.le).1; linarith
  obtain ⟨hlo,hhi⟩ := zero_box hpos.le h₁ h₂ hPc
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  exact (not_le_of_gt (hcert i hi hlo hhi))
    ((bounds k hpos h₁ h₂).1.trans ((hmin d hd').trans (bounds k hd' le_rfl le_rfl).2))

end
end OMA.R_oeis_a394090_R1
