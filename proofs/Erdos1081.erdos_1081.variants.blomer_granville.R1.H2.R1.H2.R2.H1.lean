import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R2
import Mathlib

-- Proof of step Erdos1081.erdos_1081.variants.blomer_granville.R1.H2.R1.H2.R2.H1
-- Credit: @ordinarybob

/-
Proves `OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R2.H1`:
1. Explicit Mertens upper bound `∑_{p ≤ X} 1/p ≤ log(log X) + 90` for `X ≥ exp(20)`.
2. Squarefree-part reduction, real primitive Dirichlet characters `χ_{-d}` for all squarefree
   `2 ≤ d ≤ Y`, Landau-Page zero-free region (at most one exceptional `d₀`), and explicit
   character prime-sum upper and lower bounds (including the Siegel-free `L(1, χ) ≥ π / (q √q)`
   bound for the exceptional `d₀`).
-/



/- Explicit zero-free regions modulo 8 and explicit Prime Number Theorem lower bound
`π(X; 8, 5) ≥ 0.85 X / (4 log X)` for `X ≥ exp(10^9)`. -/

namespace ZFRMod8

open Complex Real Filter Finset Topology MeasureTheory Metric Set
open scoped BigOperators ArithmeticFunction

noncomputable section

/- ### 1. Dirichlet characters modulo 4 and 8 -/

def χm4 : DirichletCharacter ℂ 4 where
  toFun a := (ZMod.χ₄ a : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]
  map_nonunit' a ha := by simp [ZMod.χ₄.map_nonunit ha]


lemma χm4_ne_one : χm4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hu : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [MulChar.one_apply hu] at h3
  change (ZMod.χ₄ (3 : ZMod 4) : ℂ) = 1 at h3
  rw [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide] at h3
  norm_num at h3


lemma χm4_nat_apply (n : ℕ) :
    χm4 (n : ZMod 4) = match n % 4 with | 1 => 1 | 3 => -1 | _ => 0 := by
  change (ZMod.χ₄ (n : ZMod 4) : ℂ) = _
  have h2 : n % 2 = (n % 4) % 2 := by omega
  rw [ZMod.χ₄_nat_eq_if_mod_four, h2]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> norm_num


lemma χm4_sq : χm4 ^ 2 = 1 := by
  ext a
  rw [sq, MulChar.mul_apply, MulChar.one_apply a.isUnit]
  change ((ZMod.χ₄ (a : ZMod 4) : ℤ) : ℂ) * ((ZMod.χ₄ (a : ZMod 4) : ℤ) : ℂ) = 1
  have hu : Nat.Coprime (a : ZMod 4).val 4 :=
    (ZMod.isUnit_iff_coprime (a : ZMod 4).val 4).mp (by simp)
  have hint : ∀ b : ZMod 4, Nat.Coprime b.val 4 → ZMod.χ₄ b * ZMod.χ₄ b = 1 := by
    intro b hb; fin_cases b <;> first | decide | (exfalso; revert hb; decide)
  rw [← Int.cast_mul, hint _ hu, Int.cast_one]


/- ### 2. Partial sum bounds for `χm4`, `χ8`, `χm8` -/

def charPartialSum {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, χ ((k + 1 : ℕ) : ZMod N)

lemma charPartialSum_χm4_re (n : ℕ) :
    charPartialSum χm4 n = match n % 4 with | 1 => 1 | 2 => 1 | _ => 0 := by
  induction n with
  | zero => simp [charPartialSum]
  | succ n ih =>
    rw [charPartialSum, Finset.sum_range_succ, ← charPartialSum, ih, χm4_nat_apply]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    rw [h1]
    interval_cases (n % 4) <;> norm_num


lemma norm_charPartialSum_χm4_le (n : ℕ) : ‖charPartialSum χm4 n‖ ≤ 2 := by
  rw [charPartialSum_χm4_re]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> norm_num


/- ### 3. Elementary `cpow` difference and `n^(-3/2)` sum bounds -/

lemma norm_ofReal_cpow_eq_rpow {u : ℝ} (hu : 0 < u) (z : ℂ) :
    ‖(u : ℂ) ^ z‖ = u ^ z.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]

lemma norm_cpow_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * (b - a) * a ^ (-s.re - 1) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) (u : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hu_pos]))).hasDerivAt
    simpa [Function.comp_def] using h1.comp_ofReal
  have hcont : ContinuousOn (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul
      ((Complex.continuousAt_ofReal_cpow_const u (-s - 1) (Or.inr (by linarith [hu_pos]))))
  have hint : IntervalIntegrable (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsub : (a : ℂ) ^ (-s) - (b : ℂ) ^ (-s) = -(∫ u in a..b, (-s) * (u : ℂ) ^ (-s - 1)) := by
    rw [hftc]; ring
  rw [hsub, norm_neg]
  have hbd : ∀ u ∈ Set.uIoc a b, ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hab] at hu
    have hu_pos : 0 < u := lt_trans ha hu.1
    rw [norm_mul, norm_neg, norm_ofReal_cpow_eq_rpow hu_pos]
    simp only [sub_re, neg_re, one_re]
    have hpow : u ^ (-s.re - 1) ≤ a ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith [hs])
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg s)
  calc ‖∫ u in a..b, (-s) * (u : ℂ) ^ (-s - 1)‖
      ≤ (‖s‖ * a ^ (-s.re - 1)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = ‖s‖ * (b - a) * a ^ (-s.re - 1) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

lemma summable_nat_add_one_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h := Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)
  exact h.comp_injective Nat.succ_injective

lemma tsum_rpow_neg_three_halves_le :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_nat_add_one_rpow (by norm_num)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < k + 1 := by linarith
    have hs1 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hs2 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr hk1_pos
    have hlt : Real.sqrt k < Real.sqrt (k + 1) := Real.sqrt_lt_sqrt hk_pos.le (by linarith)
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((k + 1 : ℝ) * Real.sqrt (k + 1)) := by
      push_cast
      rw [Real.rpow_neg hk1_pos.le, one_div]
      congr 1
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk1_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    have hdiff : 1 / Real.sqrt k - 1 / Real.sqrt (k + 1) =
        1 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) := by
      have hsq : Real.sqrt (k + 1) ^ 2 - Real.sqrt k ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]; ring
      have hsum_pos : 0 < Real.sqrt (k + 1) + Real.sqrt k := by positivity
      field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
      nlinarith only [hsq]
    rw [hdiff]
    rw [show 2 * (1 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k))) =
        2 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : Real.sqrt k * Real.sqrt (k + 1) ≤ (k + 1 : ℝ) := by
      have : Real.sqrt k * Real.sqrt (k + 1) ≤ Real.sqrt (k + 1) * Real.sqrt (k + 1) := by gcongr
      rwa [Real.mul_self_sqrt hk1_pos.le] at this
    nlinarith only [hmul, hlt, hs1, hs2, hk1_pos]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    intro N
    induction N with
    | zero => simp
    | succ N _ =>
      have hsplit : ∑ n ∈ Finset.range (N + 2), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          1 + ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]
        simp
      rw [hsplit]
      have htele : ∑ k ∈ Finset.Ico 1 (N + 2), 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
          2 * (1 / Real.sqrt 1 - 1 / Real.sqrt (N + 2)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hsum_tele : ∀ M : ℕ, 1 ≤ M →
            ∑ k ∈ Finset.Ico 1 M, (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
              1 / Real.sqrt 1 - 1 / Real.sqrt M := by
          intro M hM
          induction M with
          | zero => omega
          | succ M ih =>
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : 0 < M + 1)) with rfl | hM1
            · simp
            · rw [Finset.sum_Ico_succ_top hM1, ih hM1]; push_cast; ring
        simpa using hsum_tele (N + 2) (by omega)
      have hle : ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 * (1 / Real.sqrt 1 - 1 / Real.sqrt (N + 2)) := by
        rw [← htele]
        refine Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
      have hnn : 0 ≤ 1 / Real.sqrt (N + 2) := by positivity
      simp only [Real.sqrt_one, div_one] at hle
      linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)) (Eventually.of_forall hpart)

/- ### 4. Abel continuation and bounds for `DirichletCharacter.LFunction χ` -/

def LAbel {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' n : ℕ, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))

lemma norm_LAbel_term_le {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  rw [norm_mul]
  have h1 := hB (n + 1)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have h2 := norm_cpow_sub_le hpos hle hs
  have hdiff : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hdiff, mul_one] at h2
  have hc1 : ((((n + 1 : ℕ) : ℝ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by simp
  have hc2 : ((((n + 2 : ℕ) : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by simp
  rw [hc1, hc2] at h2
  calc ‖charPartialSum χ (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
      ≤ B * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by gcongr
    _ = B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma LAbel_summable {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h := norm_LAbel_term_le χ hB hB0 hs n
    rwa [show -s.re - 1 = -(s.re + 1) by ring] at h

lemma LAbel_differentiableOn {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) :
    DifferentiableOn ℂ (LAbel χ) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  set r := s0.re / 2 with hr_def
  have hr_pos : 0 < r := by simp only [Set.mem_ofPred_eq] at hs0; linarith
  have hsub : ball s0 r ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [mem_ball_iff_norm] at hs
    have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
    have h1 : s0.re - s.re ≤ |s.re - s0.re| := by linarith [neg_le_abs (s.re - s0.re)]
    simp only [Set.mem_ofPred_eq]; linarith
  have hdiff_on_ball : DifferentiableOn ℂ (LAbel χ) (ball s0 r) := by
    have hM : Summable (fun n : ℕ => (B * (‖s0‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1))) :=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n => ?_) isOpen_ball (fun n s hs => ?_)
    · refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).differentiableOn
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).differentiableOn
    · have hs_re : r < s.re := by
        rw [mem_ball_iff_norm] at hs
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
        linarith [neg_le_abs (s.re - s0.re)]
      have hs_norm : ‖s‖ ≤ ‖s0‖ + r := by
        rw [mem_ball_iff_norm] at hs
        calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
          _ ≤ r + ‖s0‖ := by linarith
          _ = ‖s0‖ + r := by ring
      have hterm := norm_LAbel_term_le χ hB hB0 (lt_trans hr_pos hs_re) n
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      calc ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
          ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hterm
        _ ≤ B * (‖s0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by gcongr
  exact (hdiff_on_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

lemma LAbel_eq_LFunction_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 1 < s.re) :
    LAbel χ s = DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsumL : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ (n : ZMod N)) s n) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsumA := LAbel_summable χ hB hB0 (by linarith)
  have hpart : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
        (∑ k ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ (n : ZMod N)) s k) -
          charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp [charPartialSum, LSeries.term]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hterm : LSeries.term (fun n : ℕ => χ (n : ZMod N)) s (M + 1) =
          χ ((M + 1 : ℕ) : ZMod N) * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
        simp [LSeries.term, div_eq_mul_inv, Complex.cpow_neg]
      have hps : charPartialSum χ (M + 1) = charPartialSum χ M + χ ((M + 1 : ℕ) : ZMod N) := by
        simp [charPartialSum, Finset.sum_range_succ]
      rw [hterm, hps]
      ring
  have htail : Tendsto (fun M : ℕ => charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun M : ℕ => B * ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h0.const_mul B
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hpow
    rw [norm_mul, show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by simp,
        norm_ofReal_cpow_eq_rpow (Nat.cast_pos.mpr (Nat.succ_pos M))]
    simp only [neg_re]
    gcongr
    exact hB M
  have ht1 := hsumA.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun M : ℕ =>
      (∑ k ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ (n : ZMod N)) s k) -
        charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries (fun n : ℕ => χ (n : ZMod N)) s - 0)) :=
    (hsumL.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub htail
  rw [sub_zero] at ht2
  exact tendsto_nhds_unique ht1 (by simpa only [hpart] using ht2)

lemma LAbel_eq_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    LAbel χ s = DirichletCharacter.LFunction χ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have han1 : AnalyticOnNhd ℂ (LAbel χ) {z : ℂ | 0 < z.re} :=
    (LAbel_differentiableOn χ hB hB0).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  have hev : LAbel χ =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunction χ := by
    have hnbd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnbd] with z hz
    exact LAbel_eq_LFunction_of_one_lt_re χ hB hB0 hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconv.isPreconnected
    (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs

lemma norm_LFunction_le_of_half_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {B : ℝ} (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * B * ‖s‖ := by
  rw [← LAbel_eq_LFunction χ hχ hB hB0 (by linarith)]
  unfold LAbel
  have hsum := LAbel_summable χ hB hB0 (by linarith)
  have hsum_bd : Summable (fun n : ℕ => (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  calc ‖∑' n : ℕ, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine hsum.norm.tsum_le_tsum (fun n => ?_) hsum_bd
        have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
        calc ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
            ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := norm_LAbel_term_le χ hB hB0 (by linarith) n
          _ ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hB0 (norm_nonneg s))
    _ = (B * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
    _ ≤ (B * ‖s‖) * 3 := by gcongr; exact tsum_rpow_neg_three_halves_le
    _ = 3 * B * ‖s‖ := by ring

/- ### 5. Explicit lower bounds at `s = 1` and on `ball 1 (1 / 60)` -/

private lemma re_natCast_inv (k : ℕ) : (((k : ℂ)⁻¹).re) = (k : ℝ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]

lemma LFunction_one_re_ge_χm4 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χm4 1).re := by
  rw [← LAbel_eq_LFunction χm4 χm4_ne_one norm_charPartialSum_χm4_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  unfold LAbel
  have hsum := LAbel_summable χm4 norm_charPartialSum_χm4_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.re_tsum hsum]
  have hre_term : ∀ n : ℕ,
      (charPartialSum χm4 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).re =
        (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    have him : (charPartialSum χm4 (n + 1)).im = 0 := by
      rw [charPartialSum_χm4_re]
      have hlt : (n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 4) <;> simp
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.mul_re, him, zero_mul, sub_zero,
        sub_re, re_natCast_inv, re_natCast_inv, one_div, one_div]
  simp_rw [hre_term]
  have hnn : ∀ n : ℕ, 0 ≤ (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    apply mul_nonneg
    · rw [charPartialSum_χm4_re]
      have hlt : (n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 4) <;> norm_num
    · have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      linarith [one_div_le_one_div_of_le h1 h2]
  have hsumR : Summable (fun n : ℕ =>
      (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) :=
    (Complex.reCLM.summable hsum).congr hre_term
  have hge := hsumR.sum_le_tsum (Finset.range 2) (fun n _ => hnn n)
  have hval : ∑ n ∈ Finset.range 2,
      (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) = 2 / 3 := by
    simp [Finset.sum_range_succ, charPartialSum_χm4_re]; norm_num
  linarith


lemma norm_LFunction_near_one_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ 2) (h1 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re)
    {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 120) :
    (1 / 10 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hderiv_bd : ∀ z ∈ closedBall (1 : ℂ) (1 / 4),
      ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 48 := by
    intro z hz
    have hbd_sph : ∀ w ∈ sphere z (1 / 4), ‖DirichletCharacter.LFunction χ w‖ ≤ 12 := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      rw [mem_closedBall_iff_norm] at hz
      have hw_dist : ‖w - 1‖ ≤ 1 / 2 := by
        calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
          _ ≤ 1 / 4 + 1 / 4 := by linarith
          _ = 1 / 2 := by norm_num
      have hw_re : 1 / 2 ≤ w.re := by
        have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        simp only [sub_re, one_re] at hre
        linarith [neg_le_abs (w.re - 1)]
      have hw_norm : ‖w‖ ≤ 3 / 2 := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 2 + 1 := by simp; linarith
          _ = 3 / 2 := by norm_num
      have hl := norm_LFunction_le_of_half_le_re χ hχ hB (by norm_num) hw_re
      nlinarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      hdiff.diffContOnCl hbd_sph
    linarith
  have hs_mem : s ∈ closedBall (1 : ℂ) (1 / 4) := by
    rw [mem_closedBall_iff_norm]; linarith [hs]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hdiff.differentiableAt) hderiv_bd (convex_closedBall (1 : ℂ) (1 / 4))
    (mem_closedBall_self (by norm_num)) hs_mem
  have h1_norm : (3 / 5 : ℝ) ≤ ‖DirichletCharacter.LFunction χ 1‖ :=
    h1.trans (Complex.re_le_norm _)
  have hsub := norm_sub_norm_le (DirichletCharacter.LFunction χ 1) (DirichletCharacter.LFunction χ s)
  rw [norm_sub_rev] at hsub
  linarith [hs, hmvt, h1_norm, hsub]

/- ### 6. Elementary continuation and bounds for `Z(s) = (s - 1) * ζ(s)` -/

def ZTerm (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 2 : ℕ) : ℂ) ^ (-s) + ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)

def ZFn (s : ℂ) : ℂ := s + ∑' n : ℕ, ZTerm n s

lemma norm_ZTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [ZTerm]
  · have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hab : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hint_cpow : ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s) =
        (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) := by
      have hderiv : ∀ u ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        have hd1 : HasDerivAt (fun z : ℂ => z ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (1 - s - 1)) (u : ℂ) :=
          (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hu_pos]))).hasDerivAt
        have hd2 := (hd1.comp_ofReal).div_const (1 - s)
        simpa [mul_div_cancel_left₀ _ h1s_ne, show (1 : ℂ) - s - 1 = -s by ring] using hd2
      have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
          (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [hu_pos]))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [hftc, ← sub_div]
      simp
    have hZ_eq : ZTerm n s = (s - 1) *
        ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)) := by
      have hconst : ∫ _u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), ((n + 2 : ℕ) : ℂ) ^ (-s) =
          ((n + 2 : ℕ) : ℂ) ^ (-s) := by
        rw [intervalIntegral.integral_const]
        have : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, one_smul]
      have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
          (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [hu_pos]))).continuousWithinAt
      rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable,
          hconst, hint_cpow, mul_sub]
      unfold ZTerm
      have hneg : s - 1 = -(1 - s) := by ring
      rw [hneg]
      field_simp [h1s_ne]
      ring
    rw [hZ_eq, norm_mul]
    have hbd : ∀ u ∈ Set.uIoc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        ‖((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
      intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have hu_pos : 0 < u := lt_trans ha hu.1
      rw [norm_sub_rev]
      have hcp := norm_cpow_sub_le hu_pos hu.2 hs
      have hdiff : ((n + 2 : ℕ) : ℝ) - u ≤ 1 := by push_cast at hu ⊢; linarith [hu.1]
      have hpow : u ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have hc2 : ((((n + 2 : ℕ) : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by simp
      rw [hc2] at hcp
      calc ‖(u : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
          ≤ ‖s‖ * (((n + 2 : ℕ) : ℝ) - u) * u ^ (-s.re - 1) := hcp
        _ ≤ ‖s‖ * 1 * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by gcongr
        _ = ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := by push_cast; norm_num
    rw [hlen, mul_one] at hint_bd
    calc ‖s - 1‖ * ‖∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
            (((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
        ≤ ‖s - 1‖ * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by gcongr
      _ = ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma ZTerm_summable {s : ℂ} (hs : 0 < s.re) : Summable (fun n : ℕ => ZTerm n s) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h := norm_ZTerm_le n hs
    rwa [show -s.re - 1 = -(s.re + 1) by ring] at h

lemma ZFn_one : ZFn 1 = 1 := by
  simp [ZFn, ZTerm]

lemma ZFn_differentiableOn : DifferentiableOn ℂ ZFn {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  set r := s0.re / 2 with hr_def
  have hr_pos : 0 < r := by simp only [Set.mem_ofPred_eq] at hs0; dsimp only [r]; linarith
  have hdiff_ball : DifferentiableOn ℂ (fun s => ∑' n : ℕ, ZTerm n s) (ball s0 r) := by
    have hM : Summable (fun n : ℕ =>
        ((‖s0 - 1‖ + r) * (‖s0‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1))) :=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n => ?_) isOpen_ball (fun n s hs => ?_)
    · unfold ZTerm
      have h1 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have h2 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have h3 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      exact ((((differentiable_id.sub (differentiable_const 1)).mul h1).add h2).sub h3).differentiableOn
    · rw [mem_ball_iff_norm] at hs
      have hs_re : r < s.re := by
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa [sub_re] using Complex.abs_re_le_norm (s - s0)
        dsimp only [r] at hs ⊢
        linarith [neg_le_abs (s.re - s0.re), hs]
      have hs_norm : ‖s‖ ≤ ‖s0‖ + r := by
        calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
          _ ≤ r + ‖s0‖ := by linarith
          _ = ‖s0‖ + r := by ring
      have hs1_norm : ‖s - 1‖ ≤ ‖s0 - 1‖ + r := by
        calc ‖s - 1‖ = ‖(s - s0) + (s0 - 1)‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0 - 1‖ := norm_add_le _ _
          _ ≤ r + ‖s0 - 1‖ := by linarith
          _ = ‖s0 - 1‖ + r := by ring
      have hterm := norm_ZTerm_le n (lt_trans hr_pos hs_re)
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      calc ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hterm
        _ ≤ (‖s0 - 1‖ + r) * (‖s0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by gcongr
  have h1 : DifferentiableAt ℂ (fun s => ∑' n : ℕ, ZTerm n s) s0 :=
    hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  exact (differentiableAt_id.add h1).differentiableWithinAt

lemma ZFn_eq_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ZFn s = (s - 1) * riemannZeta s := by
  have hgt : ∀ z : ℂ, 1 < z.re → ZFn z = (z - 1) * riemannZeta z := by
    intro z hz
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    have hsumZ : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ z) := by
      have h := (LSeriesSummable_one_iff (s := z)).mpr hz
      have h1 := h.comp_injective Nat.succ_injective
      refine h1.congr fun n => ?_
      simp [LSeries.term]
    have hpart : ∀ M : ℕ,
        z + ∑ n ∈ Finset.range M, ZTerm n z =
          (z - 1) * (∑ n ∈ Finset.range (M + 1), 1 / ((n + 1 : ℕ) : ℂ) ^ z) +
            ((M + 1 : ℕ) : ℂ) ^ (1 - z) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        rw [Finset.sum_range_succ (n := M + 1), mul_add]
        simp only [ZTerm, one_div, Complex.cpow_neg]
        ring
    have htail : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(z.re - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      refine h0.congr fun M => ?_
      rw [show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by simp,
          norm_ofReal_cpow_eq_rpow (Nat.cast_pos.mpr (Nat.succ_pos M))]
      simp only [sub_re, one_re, neg_sub]
    have ht1 : Tendsto (fun M : ℕ => z + ∑ n ∈ Finset.range M, ZTerm n z) atTop (𝓝 (ZFn z)) :=
      ((ZTerm_summable (by linarith)).hasSum.tendsto_sum_nat).const_add z
    have ht2 : Tendsto (fun M : ℕ =>
        (z - 1) * (∑ n ∈ Finset.range (M + 1), 1 / ((n + 1 : ℕ) : ℂ) ^ z) +
          ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop
        (𝓝 ((z - 1) * (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ z) + 0)) :=
      ((hsumZ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (z - 1)).add htail
    rw [add_zero] at ht2
    simp only [← hpart] at ht2
    simp only [Nat.cast_add, Nat.cast_one] at ht2
    exact tendsto_nhds_unique ht1 ht2
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hconn : IsPreconnected U := by
    have hseg : ∀ (x y : ℂ) (f : ℝ → ℂ), Continuous f → f 0 = x → f 1 = y →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ U) → JoinedIn U x y := by
      intro x y f hf h0 h1 hmem
      exact ⟨⟨⟨fun t : unitInterval => f t, hf.comp continuous_subtype_val⟩, h0, h1⟩,
        fun t => hmem t t.2⟩
    have hpath : ∀ z ∈ U, JoinedIn U z 2 := by
      intro z hz
      by_cases him : z.im = 0
      · have h1 : JoinedIn U z (z + I) := by
          refine hseg z (z + I) (fun t : ℝ => z + (t : ℂ) * I) (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, mul_re, ofReal_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero]
            exact hz.1
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
              add_zero, one_im, him] at him'
            have ht0 : t = 0 := by linarith
            rw [ht0, ofReal_zero, zero_mul, add_zero] at heq
            exact hz.2 heq
        have h2 : JoinedIn U (z + I) (2 + I) := by
          refine hseg (z + I) (2 + I) (fun t : ℝ => (1 - t : ℝ) • (z + I) + t • (2 + I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
              zero_mul, sub_zero, I_re, add_zero, re_ofNat]
            have hzre : 0 < z.re := hz.1
            have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, I_im, im_ofNat, one_im, him] at him'
            linarith
        have h3 : JoinedIn U (2 + I) 2 := by
          refine hseg (2 + I) 2 (fun t : ℝ => (2 : ℂ) + ((1 - t : ℝ) : ℂ) * I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_, ?_⟩
          · simp
          · intro heq
            have hre := congrArg Complex.re heq
            simp at hre
        exact (h1.trans h2).trans h3
      · have h1 : JoinedIn U z (2 + (z.im : ℂ) * I) := by
          refine hseg z (2 + (z.im : ℂ) * I)
            (fun t : ℝ => (1 - t : ℝ) • z + t • (2 + (z.im : ℂ) * I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
              zero_mul, sub_zero, I_re, mul_zero, I_im, mul_one, add_zero, re_ofNat]
            have hzre : 0 < z.re := hz.1
            have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, I_re, I_im, mul_one, mul_zero, im_ofNat, zero_add, one_im] at him'
            have : z.im = 0 := by linarith
            exact him this
        have h2 : JoinedIn U (2 + (z.im : ℂ) * I) 2 := by
          refine hseg (2 + (z.im : ℂ) * I) 2
            (fun t : ℝ => (2 : ℂ) + (((1 - t) * z.im : ℝ) : ℂ) * I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_, ?_⟩
          · simp
          · intro heq
            have hre := congrArg Complex.re heq
            simp at hre
        exact h1.trans h2
    have hpc : IsPathConnected U := ⟨2, ⟨by simp, by norm_num⟩, fun z hz => (hpath z hz).symm⟩
    exact hpc.isConnected.isPreconnected
  have han1 : AnalyticOnNhd ℂ ZFn U :=
    (ZFn_differentiableOn.mono Set.sdiff_subset).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => (z - 1) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
  have hev : ZFn =ᶠ[𝓝 (2 : ℂ)] (fun z => (z - 1) * riemannZeta z) := by
    have hnbd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnbd] with z hz
    exact hgt z hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn ⟨by simp, by norm_num⟩ hev ⟨hs, hs1⟩

lemma norm_ZFn_sub_one_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖ZFn s - 1‖ ≤ ‖s - 1‖ * (1 + 3 * ‖s‖) := by
  have heq : ZFn s - 1 = (s - 1) + ∑' n : ℕ, ZTerm n s := by unfold ZFn; ring
  rw [heq]
  have hsum := ZTerm_summable (by linarith : 0 < s.re)
  have hsum_bd : Summable (fun n : ℕ => (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  have hts : ‖∑' n : ℕ, ZTerm n s‖ ≤ 3 * ‖s - 1‖ * ‖s‖ := by
    calc ‖∑' n : ℕ, ZTerm n s‖ ≤ ∑' n : ℕ, ‖ZTerm n s‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' n : ℕ, (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine hsum.norm.tsum_le_tsum (fun n => ?_) hsum_bd
          have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
          calc ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
                norm_ZTerm_le n (by linarith)
            _ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖s - 1‖ * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ (‖s - 1‖ * ‖s‖) * 3 := by gcongr; exact tsum_rpow_neg_three_halves_le
      _ = 3 * ‖s - 1‖ * ‖s‖ := by ring
  calc ‖(s - 1) + ∑' n : ℕ, ZTerm n s‖ ≤ ‖s - 1‖ + ‖∑' n : ℕ, ZTerm n s‖ := norm_add_le _ _
    _ ≤ ‖s - 1‖ + 3 * ‖s - 1‖ * ‖s‖ := by linarith
    _ = ‖s - 1‖ * (1 + 3 * ‖s‖) := by ring

lemma norm_ZFn_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖ZFn s‖ ≤ 4 * (‖s‖ + 1) ^ 2 := by
  have h1 := norm_ZFn_sub_one_le hs
  have h2 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  have h3 : ‖ZFn s‖ ≤ 1 + ‖ZFn s - 1‖ := by
    calc ‖ZFn s‖ = ‖(1 : ℂ) + (ZFn s - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖ZFn s - 1‖ := norm_add_le _ _
      _ = 1 + ‖ZFn s - 1‖ := by simp
  nlinarith [norm_nonneg s, norm_nonneg (s - 1)]

lemma norm_ZFn_near_one_ge {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 10) :
    (1 / 2 : ℝ) ≤ ‖ZFn s‖ := by
  have hre : 1 / 2 ≤ s.re := by
    have h1 : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    simp only [sub_re, one_re] at h1
    linarith [neg_le_abs (s.re - 1)]
  have hsn : ‖s‖ ≤ 11 / 10 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 10 + 1 := by simp; linarith
      _ = 11 / 10 := by norm_num
  have hsub := norm_ZFn_sub_one_le hre
  have hlt : ‖ZFn s - 1‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (s - 1), norm_nonneg s]
  have htri := norm_sub_norm_le (1 : ℂ) (ZFn s)
  rw [norm_one, norm_sub_rev] at htri
  linarith


lemma tsum_rpow_neg_le_one_add_inv {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    summable_nat_add_one_rpow hσ
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
    have hderiv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (1 - σ) / (1 - σ)) (u ^ (-σ)) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - σ)) ((1 - σ) * u ^ (1 - σ - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      have h2 := h1.div_const (1 - σ)
      have hne : (1 : ℝ) - σ ≠ 0 := by linarith
      simpa [mul_div_cancel_left₀ _ hne, show 1 - σ - 1 = -σ by ring] using h2
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
      exact (Real.continuousAt_rpow_const u (-σ) (Or.inl hu_pos.ne')).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hlow : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-σ) := by
      have hconst : ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-σ) =
          ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [this, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable ?_
      intro u hu
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hu.1) hu.2 (by linarith)
    rw [hftc] at hlow
    have heq : (((k + 1 : ℕ) : ℝ) ^ (1 - σ) / (1 - σ) - (k : ℝ) ^ (1 - σ) / (1 - σ)) =
        ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
      have hne1 : (1 : ℝ) - σ ≠ 0 := by linarith
      have hne2 : σ - 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, Nat.cast_one, Real.one_rpow,
        le_add_iff_nonneg_right]
      exact div_nonneg zero_le_one (by linarith)
    | succ N _ =>
      have hsplit : ∑ n ∈ Finset.range (N + 2), ((n + 1 : ℕ) : ℝ) ^ (-σ) =
          1 + ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]; simp
      rw [hsplit]
      have htele : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Ico 1 M, ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) =
            (1 : ℝ) ^ (1 - σ) - (M : ℝ) ^ (1 - σ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : 0 < M + 1)) with rfl | hM1
          · simp
          · rw [Finset.sum_Ico_succ_top hM1, ih hM1]; ring
      have hle : ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
          ((1 : ℝ) ^ (1 - σ) - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        calc ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ ∑ k ∈ Finset.Ico 1 (N + 2), ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) :=
              Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
          _ = (∑ k ∈ Finset.Ico 1 (N + 2), ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ))) / (σ - 1) := by
              rw [Finset.sum_div]
          _ = ((1 : ℝ) ^ (1 - σ) - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
              rw [htele (N + 2) (by omega)]
      have hnn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by positivity) _
      rw [Real.one_rpow] at hle
      have hdiv : (1 - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

lemma norm_LFunction_inv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let g : ℕ → ℂ := fun n => χ (n : ZMod N) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)
  have hg_bd : ∀ n : ℕ, ‖g n‖ ≤ 1 := fun n => by
    simp only [g, norm_mul]
    have h1 : ‖(χ (n : ZMod N) : ℂ)‖ ≤ 1 := by simpa using χ.norm_le_one (n : ZMod N)
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    calc ‖(χ (n : ZMod N) : ℂ)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
        ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsum1 : LSeriesSummable (fun n : ℕ => χ (n : ZMod N)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsum2 : LSeriesSummable g s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hg_bd n) hs
  have hmul : DirichletCharacter.LFunction χ s * LSeries g s = 1 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have hconv := DirichletCharacter.convolution_mul_moebius χ
    have hfun : ((fun n : ℕ => χ (n : ZMod N)) * (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))) = g :=
      rfl
    rw [← LSeries_convolution' hsum1 hsum2, ← hfun]
    have h1 := congrFun (congrArg LSeries hconv) s
    rw [LSeries_delta] at h1
    exact h1
  have hnorm_mu : ‖LSeries g s‖ ≤ 2 / (s.re - 1) := by
    have hsum_r := summable_nat_add_one_rpow hs
    have hts : ‖LSeries g s‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
      unfold LSeries
      rw [hsum2.tsum_eq_zero_add]
      simp only [LSeries.term_zero, zero_add]
      calc ‖∑' n : ℕ, LSeries.term g s (n + 1)‖
          ≤ ∑' n : ℕ, ‖LSeries.term g s (n + 1)‖ :=
            norm_tsum_le_tsum_norm (hsum2.comp_injective Nat.succ_injective).norm
        _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
            refine (hsum2.comp_injective Nat.succ_injective).norm.tsum_le_tsum (fun n => ?_) hsum_r
            simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div]
            have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
            have hden : ‖((n + 1 : ℕ) : ℂ) ^ s‖ = ((n + 1 : ℕ) : ℝ) ^ s.re := by
              rw [show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by simp,
                  norm_ofReal_cpow_eq_rpow hpos]
            rw [hden, Real.rpow_neg hpos.le, ← one_div]
            exact div_le_div_of_nonneg_right (hg_bd (n + 1)) (Real.rpow_nonneg hpos.le _)
    have hle := tsum_rpow_neg_le_one_add_inv hs
    have h12 : 1 + 1 / (s.re - 1) ≤ 2 / (s.re - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hpos : 0 < s.re - 1 := by linarith
      have : 1 ≤ (s.re - 1)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith)
      linarith
    linarith
  have h1 : (1 : ℝ) = ‖DirichletCharacter.LFunction χ s‖ * ‖LSeries g s‖ := by
    have := congrArg norm hmul
    simpa [norm_mul] using this.symm
  have hpos : 0 < s.re - 1 := by linarith
  have hmul_le : (1 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ * (2 / (s.re - 1)) :=
    h1.le.trans (mul_le_mul_of_nonneg_left hnorm_mu (norm_nonneg _))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [show ‖DirichletCharacter.LFunction χ s‖ * (2 / (s.re - 1)) * (s.re - 1) =
                 2 * ‖DirichletCharacter.LFunction χ s‖ by field_simp [hpos.ne'],
             mul_le_mul_of_nonneg_right hmul_le hpos.le]

lemma norm_riemannZeta_ge {s : ℂ} (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖riemannZeta s‖ := by
  have h1 := norm_LFunction_inv_le (1 : DirichletCharacter ℂ 1) hs hs2
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

lemma neg_logDeriv_zeta_real_le {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 20) :
    (-(deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ))).re ≤ 1 / η + 20 := by
  set s : ℂ := ((1 + η : ℝ) : ℂ) with hs_def
  have hs_re : 1 < s.re := by simp [hs_def]; linarith
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [hs_def] at this; linarith
  have hZ_diff : DifferentiableOn ℂ ZFn {z : ℂ | 0 < z.re} := ZFn_differentiableOn
  have hZ_deriv_bd : ‖deriv ZFn s‖ ≤ 10 := by
    have hsub : closedBall s (1 / 20) ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hre : |(z - s).re| ≤ ‖z - s‖ := Complex.abs_re_le_norm _
      rw [hs_def] at hz
      simp only [sub_re, hs_def, ofReal_re, Set.mem_ofPred_eq] at hre ⊢
      linarith [neg_le_abs (z.re - (1 + η))]
    have hdc : DiffContOnCl ℂ (fun z => ZFn z - 1) (ball s (1 / 20)) := by
      have hcl : closure (ball s (1 / 20)) ⊆ {z : ℂ | 0 < z.re} :=
        closure_ball_subset_closedBall.trans hsub
      exact ((hZ_diff.mono hcl).sub (differentiableOn_const 1)).diffContOnCl
    have hsph : ∀ w ∈ sphere s (1 / 20), ‖ZFn w - 1‖ ≤ 1 / 2 := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hw1 : ‖w - 1‖ ≤ 1 / 10 := by
        have hs1_n : ‖s - 1‖ = η := by
          rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        calc ‖w - 1‖ = ‖(w - s) + (s - 1)‖ := by ring_nf
          _ ≤ ‖w - s‖ + ‖s - 1‖ := norm_add_le _ _
          _ ≤ 1 / 20 + η := by linarith
          _ ≤ 1 / 10 := by linarith
      have hw_re : 1 / 2 ≤ w.re := by
        have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        simp only [sub_re, one_re] at hre
        linarith [neg_le_abs (w.re - 1)]
      have hwn : ‖w‖ ≤ 11 / 10 := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 10 + 1 := by simp; linarith
          _ = 11 / 10 := by norm_num
      have hbd := norm_ZFn_sub_one_le hw_re
      nlinarith [norm_nonneg (w - 1), norm_nonneg w]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 20) hdc hsph
    have hdeq : deriv (fun z => ZFn z - 1) s = deriv ZFn s := by
      have h1 : HasDerivAt ZFn (deriv ZFn s) s :=
        (hZ_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (0 : ℝ) < s.re by linarith))).hasDerivAt
      exact (h1.sub_const 1).deriv
    rw [hdeq] at hc
    linarith
  have hZ_lo : (1 / 2 : ℝ) ≤ ‖ZFn s‖ := by
    apply norm_ZFn_near_one_ge
    rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    linarith
  -- Relate deriv ZFn / ZFn = 1 / (s - 1) + deriv riemannZeta / riemannZeta
  have hrel : deriv ZFn s / ZFn s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
    have hEv : ZFn =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
      have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < s.re by linarith, hs1⟩] with z hz
      exact ZFn_eq_mul_riemannZeta hz.1 hz.2
    have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    have hdZ : deriv ZFn s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
    have hZ_eq : ZFn s = (s - 1) * riemannZeta s := ZFn_eq_mul_riemannZeta (by linarith) hs1
    have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hdZ, hZ_eq]
    field_simp [hs1_ne, hzeta_ne]
  have hld_eq : -(deriv riemannZeta s / riemannZeta s) = 1 / (s - 1) - deriv ZFn s / ZFn s := by
    linear_combination hrel
  have hre1 : (1 / (s - 1)).re = 1 / η := by
    rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : -(deriv ZFn s / ZFn s).re ≤ 20 := by
    have h1 : -(deriv ZFn s / ZFn s).re ≤ ‖deriv ZFn s / ZFn s‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [norm_div] at h1
    have h2 : ‖deriv ZFn s‖ / ‖ZFn s‖ ≤ 10 / (1 / 2) :=
      div_le_div₀ (by norm_num) hZ_deriv_bd (by norm_num) hZ_lo
    linarith
  rw [hld_eq, sub_re, hre1]
  linarith


end

end ZFRMod8

namespace E1081H2PartA

open Complex Real Filter Finset Topology Metric Set
open scoped BigOperators Classical

/- ### 1. Squarefree part of a positive natural number -/

def sqfreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => Odd (padicValNat p n)), p

lemma sqfreePart_pos (n : ℕ) : 0 < sqfreePart n := by
  unfold sqfreePart
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma squarefree_prod_of_prime {S : Finset ℕ} (hpr : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hp : p.Prime := hpr p (Finset.mem_insert_self p S)
    have hS : Squarefree (∏ q ∈ S, q) := ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun h => hpS (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hS⟩

lemma sqfreePart_squarefree (n : ℕ) : Squarefree (sqfreePart n) :=
  squarefree_prod_of_prime fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma exists_sq_mul_sqfreePart {n : ℕ} (hn : 0 < n) :
    ∃ s : ℕ, 0 < s ∧ n = sqfreePart n * s ^ 2 := by
  let S_odd := n.primeFactors.filter (fun p => Odd (padicValNat p n))
  let s : ℕ := ∏ p ∈ n.primeFactors, p ^ (padicValNat p n / 2)
  refine ⟨s, Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _, ?_⟩
  have hs2 : s ^ 2 = ∏ p ∈ n.primeFactors, p ^ (2 * (padicValNat p n / 2)) := by
    dsimp only [s]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hodd : sqfreePart n = ∏ p ∈ n.primeFactors, p ^ (padicValNat p n % 2) := by
    unfold sqfreePart
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases h : Odd (padicValNat p n)
    · rw [if_pos h, Nat.odd_iff.mp h, pow_one]
    · rw [if_neg h, show padicValNat p n % 2 = 0 by rw [Nat.odd_iff] at h; omega, pow_zero]
  rw [hodd, hs2, ← Finset.prod_mul_distrib]
  have hprod : ∏ p ∈ n.primeFactors, p ^ (padicValNat p n % 2) * p ^ (2 * (padicValNat p n / 2)) =
      ∏ p ∈ n.primeFactors, p ^ (padicValNat p n) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]
    congr 1
    omega
  rw [hprod]
  have hfac := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hfac.symm
    _ = ∏ p ∈ n.primeFactors, p ^ padicValNat p n :=
        Finset.prod_congr rfl fun p hp => by rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]

lemma sqfreePart_dvd {n : ℕ} (hn : 0 < n) : sqfreePart n ∣ n := by
  obtain ⟨s, _, hs⟩ := exists_sq_mul_sqfreePart hn
  exact ⟨s ^ 2, hs⟩

lemma two_le_sqfreePart_of_not_isSquare {n : ℕ} (hn : 0 < n) (hns : ¬ IsSquare n) :
    2 ≤ sqfreePart n := by
  have hpos := sqfreePart_pos n
  by_contra hlt
  have h1 : sqfreePart n = 1 := by omega
  obtain ⟨s, _, hs⟩ := exists_sq_mul_sqfreePart hn
  rw [h1, one_mul, sq] at hs
  exact hns ⟨s, hs⟩

lemma jacobiSym_neg_eq_sqfreePart {D p : ℕ} (hD : 0 < D) (hp : p.Prime) (hpD : ¬ p ∣ D) :
    jacobiSym (-(D : ℤ)) p = jacobiSym (-(sqfreePart D : ℤ)) p := by
  obtain ⟨s, _, hDs⟩ := exists_sq_mul_sqfreePart hD
  have hps : ¬ p ∣ s := fun h => hpD (hDs ▸ dvd_mul_of_dvd_right (dvd_pow h (by norm_num)) _)
  have hcop : Nat.Coprime s p := (hp.coprime_iff_not_dvd.mpr hps).symm
  have hcast : -(D : ℤ) = -(sqfreePart D : ℤ) * (s : ℤ) ^ 2 := by
    have : (D : ℤ) = (sqfreePart D : ℤ) * (s : ℤ) ^ 2 := by exact_mod_cast hDs
    linarith
  rw [hcast, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.sq_one]
  · ring
  · rw [Int.gcd, Int.natAbs_natCast]; exact hcop

/- ### 2. Explicit primitive real odd quadratic character `chiNegD` -/

def condD (d : ℕ) : ℕ := if d % 4 = 3 then d else 4 * d

lemma condD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < condD d := by
  unfold condD; split_ifs <;> omega

lemma three_le_condD {d : ℕ} (hd : 2 ≤ d) : 3 ≤ condD d := by
  unfold condD; split_ifs <;> omega

lemma condD_le (d : ℕ) : condD d ≤ 4 * d := by
  unfold condD; split_ifs <;> omega

lemma dvd_condD (d : ℕ) : d ∣ condD d := by
  unfold condD; split_ifs
  · exact dvd_refl d
  · exact ⟨4, by ring⟩

lemma odd_half_of_squarefree_even {d : ℕ} (hd : Squarefree d) (heven : d % 2 = 0) :
    Odd (d / 2) ∧ d = 2 * (d / 2) := by
  have hd2 : d = 2 * (d / 2) := by omega
  refine ⟨?_, hd2⟩
  rw [Nat.odd_iff]
  by_contra h
  have h4 : 2 * 2 ∣ d := ⟨d / 4, by omega⟩
  have hu : IsUnit (2 : ℕ) := hd 2 h4
  rw [Nat.isUnit_iff] at hu; omega

def chiNegDInt (d : ℕ) (n : ℕ) : ℤ :=
  if d % 4 = 3 then jacobiSym (n : ℤ) d
  else if d % 4 = 1 then ZMod.χ₄ (n : ZMod 4) * jacobiSym (n : ℤ) d
  else if (d / 2) % 4 = 1 then ZMod.χ₄ (n : ZMod 4) * ZMod.χ₈ (n : ZMod 8) * jacobiSym (n : ℤ) (d / 2)
  else ZMod.χ₈ (n : ZMod 8) * jacobiSym (n : ℤ) (d / 2)

lemma chiNegDInt_one (d : ℕ) : chiNegDInt d 1 = 1 := by
  unfold chiNegDInt
  split_ifs <;> simp [jacobiSym.one_left]

lemma chiNegDInt_mul (d a b : ℕ) :
    chiNegDInt d (a * b) = chiNegDInt d a * chiNegDInt d b := by
  unfold chiNegDInt
  split_ifs
  · simp [Nat.cast_mul, jacobiSym.mul_left]
  · simp only [Nat.cast_mul, map_mul, jacobiSym.mul_left]; ring
  · simp only [Nat.cast_mul, map_mul, jacobiSym.mul_left]; ring
  · simp only [Nat.cast_mul, map_mul, jacobiSym.mul_left]; ring

lemma chiNegDInt_mod {d : ℕ} (_hd : Squarefree d) (n : ℕ) :
    chiNegDInt d (n % condD d) = chiNegDInt d n := by
  unfold chiNegDInt condD
  split_ifs with h3 h1 h2
  · rw [jacobiSym.mod_left (n : ℤ) d, ← Int.natCast_emod]
  · have h4d : (n % (4 * d)) % 4 = n % 4 := Nat.mod_mul_right_mod n 4 d
    have hdm : (n % (4 * d)) % d = n % d := Nat.mod_mul_left_mod n 4 d
    rw [ZMod.χ₄_nat_mod_four (n % (4 * d)), ZMod.χ₄_nat_mod_four n, h4d,
        jacobiSym.mod_left ((n % (4 * d) : ℕ) : ℤ) d, jacobiSym.mod_left (n : ℤ) d,
        ← Int.natCast_emod, ← Int.natCast_emod, hdm]
  · have hev : d % 2 = 0 := by omega
    have h4d_eq : 4 * d = 8 * (d / 2) := by omega
    have h4m : (n % (4 * d)) % 4 = n % 4 := Nat.mod_mul_right_mod n 4 d
    have h8m : (n % (4 * d)) % 8 = n % 8 := by rw [h4d_eq]; exact Nat.mod_mul_right_mod n 8 (d / 2)
    have hdm : (n % (4 * d)) % (d / 2) = n % (d / 2) := by rw [h4d_eq]; exact Nat.mod_mul_left_mod n 8 (d / 2)
    rw [ZMod.χ₄_nat_mod_four (n % (4 * d)), ZMod.χ₄_nat_mod_four n, h4m,
        ZMod.χ₈_nat_mod_eight (n % (4 * d)), ZMod.χ₈_nat_mod_eight n, h8m,
        jacobiSym.mod_left ((n % (4 * d) : ℕ) : ℤ) (d / 2), jacobiSym.mod_left (n : ℤ) (d / 2),
        ← Int.natCast_emod, ← Int.natCast_emod, hdm]
  · have hev : d % 2 = 0 := by omega
    have h4d_eq : 4 * d = 8 * (d / 2) := by omega
    have h8m : (n % (4 * d)) % 8 = n % 8 := by rw [h4d_eq]; exact Nat.mod_mul_right_mod n 8 (d / 2)
    have hdm : (n % (4 * d)) % (d / 2) = n % (d / 2) := by rw [h4d_eq]; exact Nat.mod_mul_left_mod n 8 (d / 2)
    rw [ZMod.χ₈_nat_mod_eight (n % (4 * d)), ZMod.χ₈_nat_mod_eight n, h8m,
        jacobiSym.mod_left ((n % (4 * d) : ℕ) : ℤ) (d / 2), jacobiSym.mod_left (n : ℤ) (d / 2),
        ← Int.natCast_emod, ← Int.natCast_emod, hdm]

private lemma zmod_chi4_eq_zero_of_not_coprime {n : ℕ} (h : ¬ Nat.Coprime n 4) :
    ZMod.χ₄ (n : ZMod 4) = 0 := by
  have hev : n % 4 = 0 ∨ n % 4 = 2 := by
    have : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    by_contra hc
    have hodd : n % 4 = 1 ∨ n % 4 = 3 := by omega
    apply h
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    rcases hodd with h1 | h1 <;> rw [h1] <;> decide
  rw [ZMod.χ₄_nat_mod_four]
  rcases hev with h0 | h0 <;> rw [h0] <;> decide

private lemma zmod_chi8_eq_zero_of_not_coprime {n : ℕ} (h : ¬ Nat.Coprime n 8) :
    ZMod.χ₈ (n : ZMod 8) = 0 := by
  have hev : n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6 := by
    have hlt : n % 8 < 8 := Nat.mod_lt n (by norm_num)
    by_contra hc
    have hodd : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    apply h
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    rcases hodd with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide
  rw [ZMod.χ₈_nat_mod_eight]
  rcases hev with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

lemma chiNegDInt_eq_zero_of_not_coprime {d n : ℕ} (hd : Squarefree d)
    (h : ¬ Nat.Coprime n (condD d)) : chiNegDInt d n = 0 := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have : NeZero d := ⟨hd0⟩
  unfold chiNegDInt
  split_ifs with h3 h1 h2
  · have hq : condD d = d := if_pos h3
    rw [hq] at h
    exact jacobiSym.eq_zero_iff_not_coprime.mpr (by simpa [Int.gcd, Int.natAbs_natCast] using h)
  · have hq : condD d = 4 * d := if_neg h3
    rw [hq] at h
    by_cases hc4 : Nat.Coprime n 4
    · have hcd : ¬ Nat.Coprime n d := fun hcd => h (hc4.mul_right hcd)
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr (by simpa [Int.gcd, Int.natAbs_natCast] using hcd), mul_zero]
    · rw [zmod_chi4_eq_zero_of_not_coprime hc4, zero_mul]
  · have hq : condD d = 8 * (d / 2) := by unfold condD; rw [if_neg h3]; omega
    rw [hq] at h
    have hd2_ne : d / 2 ≠ 0 := by omega
    have : NeZero (d / 2) := ⟨hd2_ne⟩
    by_cases hc8 : Nat.Coprime n 8
    · have hcd : ¬ Nat.Coprime n (d / 2) := fun hcd => h (hc8.mul_right hcd)
      have hgcd : ((n : ℤ).gcd (d / 2)) ≠ 1 := by
        rw [Int.gcd, Int.natAbs_natCast]; exact hcd
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr hgcd, mul_zero]
    · rw [zmod_chi8_eq_zero_of_not_coprime hc8, mul_zero, zero_mul]
  · have hq : condD d = 8 * (d / 2) := by unfold condD; rw [if_neg h3]; omega
    rw [hq] at h
    have hd2_ne : d / 2 ≠ 0 := by omega
    have : NeZero (d / 2) := ⟨hd2_ne⟩
    by_cases hc8 : Nat.Coprime n 8
    · have hcd : ¬ Nat.Coprime n (d / 2) := fun hcd => h (hc8.mul_right hcd)
      have hgcd : ((n : ℤ).gcd (d / 2)) ≠ 1 := by
        rw [Int.gcd, Int.natAbs_natCast]; exact hcd
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr hgcd, mul_zero]
    · rw [zmod_chi8_eq_zero_of_not_coprime hc8, zero_mul]

lemma chiNegDInt_values (d n : ℕ) :
    chiNegDInt d n = 0 ∨ chiNegDInt d n = 1 ∨ chiNegDInt d n = -1 := by
  have hχ4 : ∀ k : ℕ, ZMod.χ₄ (k : ZMod 4) = 0 ∨ ZMod.χ₄ (k : ZMod 4) = 1 ∨ ZMod.χ₄ (k : ZMod 4) = -1 := by
    intro k; rw [ZMod.χ₄_nat_mod_four]; have : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases (k % 4) <;> decide
  have hχ8 : ∀ k : ℕ, ZMod.χ₈ (k : ZMod 8) = 0 ∨ ZMod.χ₈ (k : ZMod 8) = 1 ∨ ZMod.χ₈ (k : ZMod 8) = -1 := by
    intro k; rw [ZMod.χ₈_nat_mod_eight]; have : k % 8 < 8 := Nat.mod_lt k (by norm_num)
    interval_cases (k % 8) <;> decide
  have hJ : ∀ m : ℕ, jacobiSym (n : ℤ) m = 0 ∨ jacobiSym (n : ℤ) m = 1 ∨ jacobiSym (n : ℤ) m = -1 := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    have : NeZero m := ⟨hm⟩
    by_cases h0 : jacobiSym (n : ℤ) m = 0
    · exact Or.inl h0
    · have hcop : ((n : ℤ).gcd m) = 1 := by
        by_contra hc; exact h0 (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
      exact Or.inr (jacobiSym.eq_one_or_neg_one hcop)
  unfold chiNegDInt
  split_ifs
  · exact hJ d
  · rcases hχ4 n with h1 | h1 | h1 <;> rcases hJ d with h2 | h2 | h2 <;> simp [h1, h2]
  · rcases hχ4 n with h1 | h1 | h1 <;> rcases hχ8 n with h2 | h2 | h2 <;>
      rcases hJ (d / 2) with h3 | h3 | h3 <;> simp [h1, h2, h3]
  · rcases hχ8 n with h2 | h2 | h2 <;> rcases hJ (d / 2) with h3 | h3 | h3 <;> simp [h2, h3]

def chiNegD (d : ℕ) (hd : Squarefree d) (hd2 : 2 ≤ d) : DirichletCharacter ℂ (condD d) where
  toFun a := (chiNegDInt d a.val : ℂ)
  map_one' := by
    have : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
    have h1 : (1 : ZMod (condD d)).val = 1 := ZMod.val_one_eq_one_mod (condD d) ▸ Nat.mod_eq_of_lt (by have := three_le_condD hd2; omega)
    rw [h1, chiNegDInt_one]; simp
  map_mul' a b := by
    have : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
    rw [ZMod.val_mul, chiNegDInt_mod hd, chiNegDInt_mul, Int.cast_mul]
  map_nonunit' a ha := by
    have : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
    have hnc : ¬ Nat.Coprime a.val (condD d) := by
      intro hcop
      have hu : IsUnit (a.val : ZMod (condD d)) := (ZMod.isUnit_iff_coprime a.val (condD d)).mpr hcop
      rw [ZMod.natCast_zmod_val] at hu
      exact ha hu
    rw [chiNegDInt_eq_zero_of_not_coprime hd hnc]; simp

lemma chiNegD_natCast {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) (n : ℕ) :
    chiNegD d hd hd2 (n : ZMod (condD d)) = (chiNegDInt d n : ℂ) := by
  have : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
  change (chiNegDInt d (n : ZMod (condD d)).val : ℂ) = _
  rw [ZMod.val_natCast, chiNegDInt_mod hd]

lemma chiNegD_real {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) (n : ℕ) :
    (chiNegD d hd hd2 (n : ZMod (condD d))).im = 0 ∧
    ((chiNegD d hd hd2 (n : ZMod (condD d))).re = 0 ∨
     (chiNegD d hd hd2 (n : ZMod (condD d))).re = 1 ∨
     (chiNegD d hd hd2 (n : ZMod (condD d))).re = -1) := by
  rw [chiNegD_natCast]
  refine ⟨by simp, ?_⟩
  rcases chiNegDInt_values d n with h | h | h <;> simp [h]

lemma chiNegD_neg_one {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) :
    chiNegD d hd hd2 (-1 : ZMod (condD d)) = -1 := by
  have : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
  have hq3 := three_le_condD hd2
  have hval : (-1 : ZMod (condD d)) = ((condD d - 1 : ℕ) : ZMod (condD d)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hval, chiNegD_natCast]
  suffices h : chiNegDInt d (condD d - 1) = -1 by rw [h]; simp
  unfold chiNegDInt condD
  split_ifs with h3 h1 h2
  · have hmod : ((d - 1 : ℕ) : ℤ) ≡ -1 [ZMOD d] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩; omega
    rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one ⟨d / 2, by omega⟩, ZMod.χ₄_nat_mod_four d, h3]; decide
  · have h4 : (4 * d - 1) % 4 = 3 := by omega
    have hmod : ((4 * d - 1 : ℕ) : ℤ) ≡ -1 [ZMOD d] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-4, ?_⟩; omega
    rw [ZMod.χ₄_nat_mod_four (4 * d - 1), h4, jacobiSym.mod_left' hmod,
        jacobiSym.at_neg_one ⟨d / 2, by omega⟩, ZMod.χ₄_nat_mod_four d, h1]; decide
  · obtain ⟨hodd, hd_eq⟩ := odd_half_of_squarefree_even hd (by omega)
    have h4 : (4 * d - 1) % 4 = 3 := by omega
    have h8 : (4 * d - 1) % 8 = 7 := by omega
    have hmod : ((4 * d - 1 : ℕ) : ℤ) ≡ -1 [ZMOD (d / 2)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-8, ?_⟩; omega
    rw [ZMod.χ₄_nat_mod_four (4 * d - 1), h4, ZMod.χ₈_nat_mod_eight (4 * d - 1), h8,
        jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_mod_four (d / 2), h2]; decide
  · obtain ⟨hodd, hd_eq⟩ := odd_half_of_squarefree_even hd (by omega)
    have h8 : (4 * d - 1) % 8 = 7 := by omega
    have hmod : ((4 * d - 1 : ℕ) : ℤ) ≡ -1 [ZMOD (d / 2)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-8, ?_⟩; omega
    have h3' : (d / 2) % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
    rw [ZMod.χ₈_nat_mod_eight (4 * d - 1), h8, jacobiSym.mod_left' hmod,
        jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_mod_four (d / 2), h3']; decide

lemma chiNegD_ne_one {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) :
    chiNegD d hd hd2 ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : DirichletCharacter ℂ (condD d) => f (-1 : ZMod (condD d))) h
  rw [chiNegD_neg_one hd hd2, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

lemma chiNegDInt_eq_jacobiSym_neg {d p : ℕ} (hd : Squarefree d) (hp : Odd p) :
    chiNegDInt d p = jacobiSym (-(d : ℤ)) p := by
  have hneg : jacobiSym (-(d : ℤ)) p = ZMod.χ₄ (p : ZMod 4) * jacobiSym (d : ℤ) p := by
    rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hp]
  have hχ4_sq : ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ (p : ZMod 4) = 1 := by
    rw [ZMod.χ₄_nat_mod_four]
    obtain ⟨m, rfl⟩ := hp
    have : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  have hpow_odd : ∀ a : ℕ, Odd a → (-1 : ℤ) ^ (a / 2 * (p / 2)) =
      if a % 4 = 3 then ZMod.χ₄ (p : ZMod 4) else 1 := by
    intro a ha
    obtain ⟨m, rfl⟩ := hp
    have hpdiv : (2 * m + 1) / 2 = m := by omega
    rw [hpdiv]
    split_ifs with ha3
    · have ha_odd : Odd (a / 2) := ⟨a / 4, by omega⟩
      rw [pow_mul, ha_odd.neg_one_pow, ZMod.χ₄_nat_mod_four]
      by_cases hm : m % 2 = 0
      · have hmod : (2 * m + 1) % 4 = 1 := by omega
        rw [hmod, (Nat.even_iff.mpr hm).neg_one_pow]; decide
      · have hmod : (2 * m + 1) % 4 = 3 := by omega
        rw [hmod, (Nat.odd_iff.mpr (by omega)).neg_one_pow]; decide
    · have ha_even : Even (a / 2) := by obtain ⟨k, hk⟩ := ha; exact ⟨k / 2, by omega⟩
      rw [pow_mul, ha_even.neg_one_pow, one_pow]
  rw [hneg]
  unfold chiNegDInt
  split_ifs with h3 h1 h2
  · have hdodd : Odd d := ⟨d / 2, by omega⟩
    rw [jacobiSym.quadratic_reciprocity hdodd hp, hpow_odd d hdodd, if_pos h3, ← mul_assoc, hχ4_sq, one_mul]
  · have hdodd : Odd d := ⟨d / 2, by omega⟩
    rw [jacobiSym.quadratic_reciprocity hdodd hp, hpow_odd d hdodd, if_neg (by omega), one_mul]
  · obtain ⟨hodd, hd_eq⟩ := odd_half_of_squarefree_even hd (by omega)
    have hcast : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) := by exact_mod_cast hd_eq
    rw [hcast, jacobiSym.mul_left, jacobiSym.at_two hp,
        jacobiSym.quadratic_reciprocity hodd hp, hpow_odd (d / 2) hodd, if_neg (by omega), one_mul]
    ring
  · obtain ⟨hodd, hd_eq⟩ := odd_half_of_squarefree_even hd (by omega)
    have h3' : (d / 2) % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
    have hcast : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) := by exact_mod_cast hd_eq
    rw [hcast, jacobiSym.mul_left, jacobiSym.at_two hp,
        jacobiSym.quadratic_reciprocity hodd hp, hpow_odd (d / 2) hodd, if_pos h3']
    calc ZMod.χ₈ (p : ZMod 8) * jacobiSym (p : ℤ) (d / 2)
        = (ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ (p : ZMod 4)) * (ZMod.χ₈ (p : ZMod 8) * jacobiSym (p : ℤ) (d / 2)) := by
          rw [hχ4_sq, one_mul]
      _ = ZMod.χ₄ (p : ZMod 4) * (ZMod.χ₈ (p : ZMod 8) * (ZMod.χ₄ (p : ZMod 4) * jacobiSym (p : ℤ) (d / 2))) := by ring

private lemma exists_jacobiSym_neg_one_prime {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∃ a : ℕ, Nat.Coprime a r ∧ jacobiSym (a : ℤ) r = -1 := by
  have : Fact r.Prime := ⟨hr⟩
  have h1ne : (1 : (ZMod r)ˣ) ≠ (-1 : (ZMod r)ˣ) := by
    intro h
    have hval : (1 : ZMod r) = (-1 : ZMod r) := congrArg Units.val h
    have h2 : (2 : ZMod r) = 0 := by linear_combination hval
    have hrdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2)
    have := hr.two_le; have := Nat.le_of_dvd (by norm_num) hrdvd; omega
  have hnot_inj : ¬ Function.Injective (fun u : (ZMod r)ˣ => u ^ 2) := by
    intro hinj
    exact h1ne (hinj (by simp))
  have hnot_surj : ¬ Function.Surjective (fun u : (ZMod r)ˣ => u ^ 2) := by
    intro hsurj
    exact hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨u, hu⟩ := hnot_surj
  have hx0 : (u : ZMod r) ≠ 0 := u.ne_zero
  have hcop : Nat.Coprime (u : ZMod r).val r := by
    have : IsUnit ((u : ZMod r).val : ZMod r) := by rw [ZMod.natCast_zmod_val]; exact u.isUnit
    exact (ZMod.isUnit_iff_coprime _ r).mp this
  refine ⟨(u : ZMod r).val, hcop, ?_⟩
  have hgcd : (((u : ZMod r).val : ℤ).gcd r) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hcop
  rcases jacobiSym.eq_one_or_neg_one hgcd with h1 | h1
  · exfalso
    obtain ⟨y, hy⟩ := ZMod.isSquare_of_jacobiSym_eq_one h1
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hy
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hy
      exact hx0 hy
    apply hu (Units.mk0 y hy0)
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, sq]
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hy.symm
  · exact h1

lemma chiNegD_primitive {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d)
    {q' : ℕ} (hq' : q' ∣ condD d) (hlt : q' < condD d) :
    ∃ u : ℕ, Nat.Coprime u (condD d) ∧ u % q' = 1 % q' ∧
      chiNegD d hd hd2 (u : ZMod (condD d)) = -1 := by
  have hqpos := condD_pos hd2
  have hq'_pos : 0 < q' := Nat.pos_of_dvd_of_pos hq' hqpos
  obtain ⟨k, hk⟩ := hq'
  have hk2 : 2 ≤ k := by nlinarith
  set r := k.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrk : r ∣ k := Nat.minFac_dvd k
  have hrq : r ∣ condD d := dvd_trans hrk ⟨q', by linarith⟩
  have hq'_dvd : q' ∣ condD d / r := by
    obtain ⟨m, hm⟩ := hrk
    refine ⟨m, ?_⟩
    rw [hk, hm, show q' * (r * m) = r * (q' * m) by ring, Nat.mul_div_cancel_left _ hr.pos]
  by_cases hr2 : r = 2
  · -- r = 2 divides condD d, so d % 4 ≠ 3 and condD d = 4 * d
    have hnot3 : d % 4 ≠ 3 := by
      intro h3
      have hcond : condD d = d := if_pos h3
      rw [hcond, hr2] at hrq
      omega
    have hcond : condD d = 4 * d := if_neg hnot3
    by_cases h1 : d % 4 = 1
    · -- condD d = 4 * d, d odd, q' ∣ 2 * d
      have hcop4d : Nat.Coprime 4 d := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (Nat.coprime_two_left.mpr (by exact ⟨d / 2, by omega⟩)).pow_left 2
      let c := Nat.chineseRemainder hcop4d 3 1
      refine ⟨c.1, ?_, ?_, ?_⟩
      · rw [hcond]
        refine Nat.Coprime.mul_right ?_ ?_
        · have : c.1 % 4 = 3 := c.2.1
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, this]; decide
        · have : c.1 % d = 1 % d := c.2.2
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, this, Nat.mod_eq_of_lt (by omega : 1 < d)]; simp
      · have hq'_2d : q' ∣ 2 * d := by
          have : condD d / r = 2 * d := by rw [hcond, hr2]; omega
          rwa [this] at hq'_dvd
        have hmod2d : c.1 ≡ 1 [MOD 2 * d] := by
          have hcop2d : Nat.Coprime 2 d := Nat.coprime_two_left.mpr ⟨d / 2, by omega⟩
          refine (Nat.modEq_and_modEq_iff_modEq_mul hcop2d).mp ⟨?_, c.2.2⟩
          have : c.1 % 4 = 3 := c.2.1
          rw [Nat.ModEq]; omega
        exact hmod2d.of_dvd hq'_2d
      · rw [chiNegD_natCast]
        suffices h : chiNegDInt d c.1 = -1 by rw [h]; simp
        unfold chiNegDInt
        rw [if_neg hnot3, if_pos h1, ZMod.χ₄_nat_mod_four, show c.1 % 4 = 3 from c.2.1,
            jacobiSym.mod_left (c.1 : ℤ) d, ← Int.natCast_emod,
            show c.1 % d = 1 % d from c.2.2, Nat.mod_eq_of_lt (by omega : 1 < d),
            Nat.cast_one, jacobiSym.one_left]
        decide
    · -- d is even: d = 2 * d', d' odd, condD d = 8 * d', q' ∣ 4 * d'
      obtain ⟨hodd, hd_eq⟩ := odd_half_of_squarefree_even hd (by omega)
      have hcond8 : condD d = 8 * (d / 2) := by omega
      have hcop8d : Nat.Coprime 8 (d / 2) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
        exact (Nat.coprime_two_left.mpr hodd).pow_left 3
      let c := Nat.chineseRemainder hcop8d 5 1
      refine ⟨c.1, ?_, ?_, ?_⟩
      · rw [hcond8]
        refine Nat.Coprime.mul_right ?_ ?_
        · have : c.1 % 8 = 5 := c.2.1
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, this]; decide
        · have : c.1 % (d / 2) = 1 % (d / 2) := c.2.2
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, this]
          by_cases hd1 : d / 2 = 1
          · rw [hd1]; simp
          · rw [Nat.mod_eq_of_lt (by obtain ⟨m, hm⟩ := hodd; omega)]; simp
      · have hq'_4d : q' ∣ 4 * (d / 2) := by
          have : condD d / r = 4 * (d / 2) := by rw [hcond8, hr2]; omega
          rwa [this] at hq'_dvd
        have hmod4d : c.1 ≡ 1 [MOD 4 * (d / 2)] := by
          have hcop4d : Nat.Coprime 4 (d / 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
            exact (Nat.coprime_two_left.mpr hodd).pow_left 2
          refine (Nat.modEq_and_modEq_iff_modEq_mul hcop4d).mp ⟨?_, c.2.2⟩
          have : c.1 % 8 = 5 := c.2.1
          rw [Nat.ModEq]; omega
        exact hmod4d.of_dvd hq'_4d
      · rw [chiNegD_natCast]
        suffices h : chiNegDInt d c.1 = -1 by rw [h]; simp
        unfold chiNegDInt
        have hc8 : c.1 % 8 = 5 := c.2.1
        have hc4 : c.1 % 4 = 1 := by omega
        have hJ1 : jacobiSym (c.1 : ℤ) (d / 2) = 1 := by
          rw [jacobiSym.mod_left (c.1 : ℤ) (d / 2), ← Int.natCast_emod,
              show c.1 % (d / 2) = 1 % (d / 2) from c.2.2]
          by_cases hd1 : d / 2 = 1
          · rw [hd1]; simp
          · rw [Nat.mod_eq_of_lt (by obtain ⟨m, hm⟩ := hodd; omega), Nat.cast_one, jacobiSym.one_left]
        rw [if_neg hnot3, if_neg h1]
        split_ifs
        · rw [ZMod.χ₄_nat_mod_four, hc4, ZMod.χ₈_nat_mod_eight, hc8, hJ1]; decide
        · rw [ZMod.χ₈_nat_mod_eight, hc8, hJ1]; decide
  · -- r is an odd prime dividing condD d, so r ∣ d
    have hrd : r ∣ d := by
      unfold condD at hrq; split_ifs at hrq
      · exact hrq
      · exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2 |>.pow_right 2).dvd_of_dvd_mul_left hrq
    have hr_ndvd : ¬ r ∣ condD d / r := by
      intro h
      have hr2d : r * r ∣ condD d := by
        obtain ⟨m, hm⟩ := h
        refine ⟨m, ?_⟩
        have hmul := Nat.mul_div_cancel' hrq
        rw [hm] at hmul; linarith
      have hr2_d : r * r ∣ d := by
        unfold condD at hr2d; split_ifs at hr2d
        · exact hr2d
        · exact (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right 2 |>.mul_left
            (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right 2)).dvd_of_dvd_mul_left hr2d
      have hu := hd r hr2_d
      rw [Nat.isUnit_iff] at hu; have := hr.two_le; omega
    have hcop_r : Nat.Coprime r (condD d / r) := hr.coprime_iff_not_dvd.mpr hr_ndvd
    obtain ⟨a, ha_cop, ha_J⟩ := exists_jacobiSym_neg_one_prime hr hr2
    obtain ⟨cval, hc1, hc2⟩ := Nat.chineseRemainder hcop_r a 1
    have hmul_eq : r * (condD d / r) = condD d := Nat.mul_div_cancel' hrq
    refine ⟨cval, ?_, ?_, ?_⟩
    · suffices hcop_mul : Nat.Coprime cval (r * (condD d / r)) by rwa [hmul_eq] at hcop_mul
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show cval % r = a % r from hc1, ← Nat.gcd_rec, Nat.gcd_comm]
        exact ha_cop
      · have hgt : 1 ≤ condD d / r := Nat.div_pos (Nat.le_of_dvd hqpos hrq) hr.pos
        by_cases h1 : condD d / r = 1
        · rw [h1]; simp
        · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show cval % (condD d / r) = 1 % (condD d / r) from hc2,
              Nat.mod_eq_of_lt (by omega)]; simp
    · exact hc2.of_dvd hq'_dvd
    · rw [chiNegD_natCast]
      suffices h : chiNegDInt d cval = -1 by rw [h]; simp
      have hJa : jacobiSym (cval : ℤ) r = -1 := by
        rw [jacobiSym.mod_left (cval : ℤ) r, ← Int.natCast_emod,
            show cval % r = a % r from hc1, Int.natCast_emod, ← jacobiSym.mod_left (a : ℤ) r]
        exact ha_J
      have hJ_other : ∀ m : ℕ, m ∣ condD d / r → jacobiSym (cval : ℤ) m = 1 := by
        intro m hm
        by_cases hm0 : m = 0
        · exfalso; subst hm0; have := zero_dvd_iff.mp hm; have := Nat.div_pos (Nat.le_of_dvd hqpos hrq) hr.pos; omega
        by_cases hm1 : m = 1
        · subst hm1; simp
        have hcm1 : cval % m = 1 % m := hc2.of_dvd hm
        rw [jacobiSym.mod_left (cval : ℤ) m, ← Int.natCast_emod, hcm1, Nat.mod_eq_of_lt (by omega),
            Nat.cast_one, jacobiSym.one_left]
      unfold chiNegDInt
      split_ifs with h3 h1 h2
      · have hcond : condD d = d := if_pos h3
        have hd_split : d = r * (d / r) := (Nat.mul_div_cancel' hrd).symm
        rw [hd_split, jacobiSym.mul_right' (cval : ℤ) hr.ne_zero (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hr.pos; omega)]
        rw [hJa, hJ_other (d / r) (by rw [hcond]), mul_one]
      · have hcond : condD d = 4 * d := if_neg h3
        have h4dvd : 4 ∣ condD d / r := by
          rw [hcond, Nat.mul_div_assoc 4 hrd]; exact dvd_mul_right 4 _
        have hc4 : cval % 4 = 1 := hc2.of_dvd h4dvd
        have hd_split : d = r * (d / r) := (Nat.mul_div_cancel' hrd).symm
        have hdr_dvd : d / r ∣ condD d / r := by
          rw [hcond, Nat.mul_div_assoc 4 hrd]; exact dvd_mul_left _ 4
        rw [ZMod.χ₄_nat_mod_four cval, hc4, hd_split,
            jacobiSym.mul_right' (cval : ℤ) hr.ne_zero (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hr.pos; omega),
            hJa, hJ_other (d / r) hdr_dvd]; decide
      · obtain ⟨hodd, hd_eq⟩ := odd_half_of_squarefree_even hd (by omega)
        have hcond : condD d = 8 * (d / 2) := by unfold condD; rw [if_neg h3]; omega
        have hr_d2 : r ∣ d / 2 := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (hd_eq ▸ hrd)
        have h8dvd : 8 ∣ condD d / r := by
          rw [hcond, Nat.mul_div_assoc 8 hr_d2]; exact dvd_mul_right 8 _
        have hc8 : cval % 8 = 1 := hc2.of_dvd h8dvd
        have hc4 : cval % 4 = 1 := by omega
        have hd2_split : d / 2 = r * ((d / 2) / r) := (Nat.mul_div_cancel' hr_d2).symm
        have hd2r_dvd : (d / 2) / r ∣ condD d / r := by
          rw [hcond, Nat.mul_div_assoc 8 hr_d2]; exact dvd_mul_left _ 8
        rw [ZMod.χ₄_nat_mod_four cval, hc4, ZMod.χ₈_nat_mod_eight cval, hc8, hd2_split,
            jacobiSym.mul_right' (cval : ℤ) hr.ne_zero (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hr_d2) hr.pos; omega),
            hJa, hJ_other ((d / 2) / r) hd2r_dvd]; decide
      · obtain ⟨hodd, hd_eq⟩ := odd_half_of_squarefree_even hd (by omega)
        have hcond : condD d = 8 * (d / 2) := by unfold condD; rw [if_neg h3]; omega
        have hr_d2 : r ∣ d / 2 := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (hd_eq ▸ hrd)
        have h8dvd : 8 ∣ condD d / r := by
          rw [hcond, Nat.mul_div_assoc 8 hr_d2]; exact dvd_mul_right 8 _
        have hc8 : cval % 8 = 1 := hc2.of_dvd h8dvd
        have hd2_split : d / 2 = r * ((d / 2) / r) := (Nat.mul_div_cancel' hr_d2).symm
        have hd2r_dvd : (d / 2) / r ∣ condD d / r := by
          rw [hcond, Nat.mul_div_assoc 8 hr_d2]; exact dvd_mul_left _ 8
        rw [ZMod.χ₈_nat_mod_eight cval, hc8, hd2_split,
            jacobiSym.mul_right' (cval : ℤ) hr.ne_zero (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hr_d2) hr.pos; omega),
            hJa, hJ_other ((d / 2) / r) hd2r_dvd]; decide

lemma chiNegD_mul_ne_one {d₁ d₂ : ℕ} (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁2 : 2 ≤ d₁) (hd₂2 : 2 ≤ d₂) (hne : d₁ ≠ d₂) :
    ∃ u : ℕ, Nat.Coprime u (condD d₁ * condD d₂) ∧
      chiNegDInt d₁ u * chiNegDInt d₂ u = -1 := by
  -- Either some odd prime divides exactly one of d₁, d₂, or d₁ and d₂ have the same odd part and differ by factor 2.
  have hcase : (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ ((r ∣ d₁ ∧ ¬ r ∣ d₂) ∨ (r ∣ d₂ ∧ ¬ r ∣ d₁))) ∨
      ((d₁ % 2 = 0 ∧ d₂ % 2 = 1) ∨ (d₁ % 2 = 1 ∧ d₂ % 2 = 0)) := by
    by_contra hnone
    push Not at hnone
    have hsame_odd : ∀ r : ℕ, r.Prime → r ≠ 2 → (r ∣ d₁ ↔ r ∣ d₂) := by
      intro r hr hr2
      have := hnone.1 r hr hr2
      tauto
    have hsame_2 : d₁ % 2 = d₂ % 2 := by omega
    have hpf : d₁.primeFactors = d₂.primeFactors := by
      ext r; simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hr, hrd1, _⟩
        refine ⟨hr, ?_, by omega⟩
        by_cases hr2 : r = 2
        · subst hr2; omega
        · exact (hsame_odd r hr hr2).mp hrd1
      · rintro ⟨hr, hrd2, _⟩
        refine ⟨hr, ?_, by omega⟩
        by_cases hr2 : r = 2
        · subst hr2; omega
        · exact (hsame_odd r hr hr2).mpr hrd2
    have heq : d₁ = d₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree hd₁, ← Nat.prod_primeFactors_of_squarefree hd₂, hpf]
    exact hne heq
  have helper_odd : ∀ (a b : ℕ), Squarefree a → Squarefree b → 2 ≤ a → 2 ≤ b →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ a → ¬ r ∣ b →
      ∃ u : ℕ, Nat.Coprime u (condD a * condD b) ∧ chiNegDInt a u * chiNegDInt b u = -1 := by
    intro a b ha hb ha2 hb2 r hr hr2 hra hrb
    have hr_qa : r ∣ condD a := dvd_trans hra (dvd_condD a)
    have hr_ndvd_qb : ¬ r ∣ condD b := by
      intro h; unfold condD at h; split_ifs at h
      · exact hrb h
      · exact hrb (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right 2 |>.dvd_of_dvd_mul_left h)
    have hr_ndvd_qa' : ¬ r ∣ condD a / r := by
      intro h
      have hr2a : r * r ∣ condD a := by
        obtain ⟨m, hm⟩ := h; refine ⟨m, ?_⟩; have := Nat.mul_div_cancel' hr_qa; rw [hm] at this; linarith
      have hr2_a : r * r ∣ a := by
        unfold condD at hr2a; split_ifs at hr2a
        · exact hr2a
        · exact ((((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right 2).mul_left
            (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right 2)).dvd_of_dvd_mul_left hr2a
      have hu := ha r hr2_a; rw [Nat.isUnit_iff] at hu; have := hr.two_le; omega
    set M := (condD a / r) * condD b
    have hcop_rM : Nat.Coprime r M :=
      (hr.coprime_iff_not_dvd.mpr hr_ndvd_qa').mul_right (hr.coprime_iff_not_dvd.mpr hr_ndvd_qb)
    obtain ⟨x, hx_cop, hx_J⟩ := exists_jacobiSym_neg_one_prime hr hr2
    obtain ⟨cval, hc1, hc2⟩ := Nat.chineseRemainder hcop_rM x 1
    have hM_pos : 0 < M := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (condD_pos ha2) hr_qa) hr.pos) (condD_pos hb2)
    have hprod_eq : r * M = condD a * condD b := by
      dsimp only [M]; rw [← mul_assoc, Nat.mul_div_cancel' hr_qa]
    refine ⟨cval, ?_, ?_⟩
    · suffices hcop_mul : Nat.Coprime cval (r * M) by rwa [hprod_eq] at hcop_mul
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show cval % r = x % r from hc1, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hx_cop
      · by_cases hM1 : M = 1
        · rw [hM1]; simp
        · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show cval % M = 1 % M from hc2,
              Nat.mod_eq_of_lt (by omega)]; simp
    · -- chiNegDInt b cval = 1 since cval ≡ 1 [MOD condD b]
      have hcb : chiNegDInt b cval = 1 := by
        have h1 : cval % condD b = 1 % condD b := hc2.of_dvd (dvd_mul_left _ _)
        rw [← chiNegDInt_mod hb, h1, Nat.mod_eq_of_lt (by have := three_le_condD hb2; omega), chiNegDInt_one]
      -- chiNegDInt a cval = -1 since cval ≡ x (mod r) and cval ≡ 1 (mod condD a / r)
      have hca : chiNegDInt a cval = -1 := by
        have hJa : jacobiSym (cval : ℤ) r = -1 := by
          rw [jacobiSym.mod_left (cval : ℤ) r, ← Int.natCast_emod, show cval % r = x % r from hc1,
              Int.natCast_emod, ← jacobiSym.mod_left (x : ℤ) r]; exact hx_J
        have hqa'_mod : cval ≡ 1 [MOD condD a / r] := hc2.of_dvd (dvd_mul_right _ _)
        have hJ_other : ∀ m : ℕ, m ∣ condD a / r → jacobiSym (cval : ℤ) m = 1 := by
          intro m hm
          by_cases hm0 : m = 0
          · exfalso; subst hm0; have := zero_dvd_iff.mp hm; have := Nat.div_pos (Nat.le_of_dvd (condD_pos ha2) hr_qa) hr.pos; omega
          by_cases hm1 : m = 1
          · subst hm1; simp
          rw [jacobiSym.mod_left (cval : ℤ) m, ← Int.natCast_emod, hqa'_mod.of_dvd hm,
              Nat.mod_eq_of_lt (by omega), Nat.cast_one, jacobiSym.one_left]
        unfold chiNegDInt
        split_ifs with h3 h1 h2
        · have hcond : condD a = a := if_pos h3
          have ha_split : a = r * (a / r) := (Nat.mul_div_cancel' hra).symm
          rw [ha_split, jacobiSym.mul_right' (cval : ℤ) hr.ne_zero (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hra) hr.pos; omega),
              hJa, hJ_other (a / r) (by rw [hcond]), mul_one]
        · have hcond : condD a = 4 * a := if_neg h3
          have h4dvd : 4 ∣ condD a / r := by rw [hcond, Nat.mul_div_assoc 4 hra]; exact dvd_mul_right 4 _
          have hc4 : cval % 4 = 1 := hqa'_mod.of_dvd h4dvd
          have ha_split : a = r * (a / r) := (Nat.mul_div_cancel' hra).symm
          have har_dvd : a / r ∣ condD a / r := by rw [hcond, Nat.mul_div_assoc 4 hra]; exact dvd_mul_left _ 4
          rw [ZMod.χ₄_nat_mod_four cval, hc4, ha_split,
              jacobiSym.mul_right' (cval : ℤ) hr.ne_zero (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hra) hr.pos; omega),
              hJa, hJ_other (a / r) har_dvd]; decide
        · obtain ⟨hodd, ha_eq⟩ := odd_half_of_squarefree_even ha (by omega)
          have hcond : condD a = 8 * (a / 2) := by unfold condD; rw [if_neg h3]; omega
          have hr_a2 : r ∣ a / 2 := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (ha_eq ▸ hra)
          have h8dvd : 8 ∣ condD a / r := by rw [hcond, Nat.mul_div_assoc 8 hr_a2]; exact dvd_mul_right 8 _
          have hc8 : cval % 8 = 1 := hqa'_mod.of_dvd h8dvd
          have hc4 : cval % 4 = 1 := by omega
          have ha2_split : a / 2 = r * ((a / 2) / r) := (Nat.mul_div_cancel' hr_a2).symm
          have ha2r_dvd : (a / 2) / r ∣ condD a / r := by rw [hcond, Nat.mul_div_assoc 8 hr_a2]; exact dvd_mul_left _ 8
          rw [ZMod.χ₄_nat_mod_four cval, hc4, ZMod.χ₈_nat_mod_eight cval, hc8, ha2_split,
              jacobiSym.mul_right' (cval : ℤ) hr.ne_zero (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hr_a2) hr.pos; omega),
              hJa, hJ_other ((a / 2) / r) ha2r_dvd]; decide
        · obtain ⟨hodd, ha_eq⟩ := odd_half_of_squarefree_even ha (by omega)
          have hcond : condD a = 8 * (a / 2) := by unfold condD; rw [if_neg h3]; omega
          have hr_a2 : r ∣ a / 2 := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (ha_eq ▸ hra)
          have h8dvd : 8 ∣ condD a / r := by rw [hcond, Nat.mul_div_assoc 8 hr_a2]; exact dvd_mul_right 8 _
          have hc8 : cval % 8 = 1 := hqa'_mod.of_dvd h8dvd
          have ha2_split : a / 2 = r * ((a / 2) / r) := (Nat.mul_div_cancel' hr_a2).symm
          have ha2r_dvd : (a / 2) / r ∣ condD a / r := by rw [hcond, Nat.mul_div_assoc 8 hr_a2]; exact dvd_mul_left _ 8
          rw [ZMod.χ₈_nat_mod_eight cval, hc8, ha2_split,
              jacobiSym.mul_right' (cval : ℤ) hr.ne_zero (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hr_a2) hr.pos; omega),
              hJa, hJ_other ((a / 2) / r) ha2r_dvd]; decide
      rw [hca, hcb, mul_one]
  have helper_two : ∀ (a b : ℕ), Squarefree a → Squarefree b → 2 ≤ a → 2 ≤ b →
      a % 2 = 0 → b % 2 = 1 →
      ∃ u : ℕ, Nat.Coprime u (condD a * condD b) ∧ chiNegDInt a u * chiNegDInt b u = -1 := by
    intro a b ha hb ha2 hb2 ha_ev hb_odd
    obtain ⟨hodd_a, ha_eq⟩ := odd_half_of_squarefree_even ha ha_ev
    have hodd_b : Odd b := ⟨b / 2, by omega⟩
    set M := (a / 2) * b
    have hodd_M : Odd M := hodd_a.mul hodd_b
    have hcop8M : Nat.Coprime 8 M := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (Nat.coprime_two_left.mpr hodd_M).pow_left 3
    obtain ⟨cval, hc1, hc2⟩ := Nat.chineseRemainder hcop8M 5 1
    have hc8 : cval % 8 = 5 := hc1
    have hc4 : cval % 4 = 1 := by omega
    have hcop_c : Nat.Coprime cval (condD a * condD b) := by
      have hcop8 : Nat.Coprime cval 8 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hc8]; decide
      have hcopM : Nat.Coprime cval M := by
        by_cases hM1 : M = 1
        · rw [hM1]; simp
        · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show cval % M = 1 % M from hc2,
              Nat.mod_eq_of_lt (by obtain ⟨k, hk⟩ := hodd_M; omega)]; simp
      have hcop_qa : Nat.Coprime cval (condD a) := by
        have hqa_eq : condD a = 8 * (a / 2) := by unfold condD; rw [if_neg (by omega)]; omega
        have h1 : Nat.Coprime cval (8 * (a / 2)) := hcop8.mul_right (hcopM.coprime_dvd_right (dvd_mul_right _ _))
        rwa [← hqa_eq] at h1
      have hcop_qb : Nat.Coprime cval (condD b) := by
        unfold condD; split_ifs
        · exact hcopM.coprime_dvd_right (dvd_mul_left _ _)
        · exact (hcop8.coprime_dvd_right (by norm_num : 4 ∣ 8)).mul_right (hcopM.coprime_dvd_right (dvd_mul_left _ _))
      exact hcop_qa.mul_right hcop_qb
    have hJa2 : jacobiSym (cval : ℤ) (a / 2) = 1 := by
      by_cases ha1 : a / 2 = 1
      · rw [ha1]; simp
      · rw [jacobiSym.mod_left (cval : ℤ) (a / 2), ← Int.natCast_emod,
            hc2.of_dvd (dvd_mul_right _ _), Nat.mod_eq_of_lt (by obtain ⟨k, hk⟩ := hodd_a; omega),
            Nat.cast_one, jacobiSym.one_left]
    have hJb : jacobiSym (cval : ℤ) b = 1 := by
      rw [jacobiSym.mod_left (cval : ℤ) b, ← Int.natCast_emod,
          hc2.of_dvd (dvd_mul_left _ _), Nat.mod_eq_of_lt (by omega),
          Nat.cast_one, jacobiSym.one_left]
    have hca : chiNegDInt a cval = -1 := by
      unfold chiNegDInt
      rw [if_neg (by omega), if_neg (by omega)]
      split_ifs
      · rw [ZMod.χ₄_nat_mod_four cval, hc4, ZMod.χ₈_nat_mod_eight cval, hc8, hJa2]; decide
      · rw [ZMod.χ₈_nat_mod_eight cval, hc8, hJa2]; decide
    have hcb : chiNegDInt b cval = 1 := by
      unfold chiNegDInt
      split_ifs
      · exact hJb
      · rw [ZMod.χ₄_nat_mod_four cval, hc4, hJb]; decide
      · omega
      · omega
    exact ⟨cval, hcop_c, by rw [hca, hcb]; ring⟩
  rcases hcase with ⟨r, hr, hr2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact helper_odd d₁ d₂ hd₁ hd₂ hd₁2 hd₂2 r hr hr2 h1 h2
  · obtain ⟨u, hcop, hmul⟩ := helper_odd d₂ d₁ hd₂ hd₁ hd₂2 hd₁2 r hr hr2 h1 h2
    exact ⟨u, by rwa [mul_comm], by linarith⟩
  · exact helper_two d₁ d₂ hd₁ hd₂ hd₁2 hd₂2 h1 h2
  · obtain ⟨u, hcop, hmul⟩ := helper_two d₂ d₁ hd₂ hd₁ hd₂2 hd₁2 h2 h1
    exact ⟨u, by rwa [mul_comm], by linarith⟩

/- ### 3. Gauss sum, `|L(1, χ)| ≥ π / (q * √q)`, upper/Lipschitz bounds, and `Gfn = log L` -/

lemma norm_charPartialSum_le_mod {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    ‖ZFRMod8.charPartialSum χ n‖ ≤ (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  have hsum_zero : ∑ r ∈ Finset.range q, χ (r : ZMod q) = 0 := by
    have hbij : ∑ r ∈ Finset.range q, χ (r : ZMod q) = ∑ a : ZMod q, χ a := by
      refine Finset.sum_bij (fun r _ => (r : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro r₁ hr₁ r₂ hr₂ heq
        have h := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at h
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
    rw [hbij]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hblock : ∀ A : ℕ, ∑ i ∈ Finset.range q, χ (((A + i : ℕ) : ZMod q)) = 0 := by
    intro A
    rw [← hsum_zero]
    refine Finset.sum_bij (fun i _ => (A + i) % q) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hqpos)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : ((A + i₁ : ℕ) : ZMod q) = ((A + i₂ : ℕ) : ZMod q) := by
        simpa [ZMod.natCast_mod] using congrArg (fun m : ℕ => (m : ZMod q)) heq
      have h2 : (i₁ : ZMod q) = (i₂ : ZMod q) := by
        have : (A : ZMod q) + (i₁ : ZMod q) = (A : ZMod q) + (i₂ : ZMod q) := by simpa [Nat.cast_add] using h1
        exact add_left_cancel this
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi₁),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp hi₂)] at h3
    · intro b hb
      let i := (b + q - A % q) % q
      refine ⟨i, Finset.mem_range.mpr (Nat.mod_lt _ hqpos), ?_⟩
      have h1 : ((A + i : ℕ) : ZMod q) = (b : ZMod q) := by
        have hAlt : A % q < q := Nat.mod_lt A hqpos
        simp only [Nat.cast_add, i, ZMod.natCast_mod]
        have hsub : ((b + q - A % q : ℕ) : ZMod q) = (b : ZMod q) + (q : ZMod q) - ((A % q : ℕ) : ZMod q) := by
          rw [Nat.cast_sub (by omega : A % q ≤ b + q), Nat.cast_add]
        rw [hsub, ZMod.natCast_self, add_zero, ZMod.natCast_mod]; ring
      have h2 := congrArg ZMod.val h1
      rw [← ZMod.natCast_mod (A + i) q] at h2
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hqpos),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h2
    · intro i _; rw [ZMod.natCast_mod]
  have hmain : ∀ L A : ℕ, ‖∑ i ∈ Finset.range L, χ (((A + i : ℕ) : ZMod q))‖ ≤ (q : ℝ) := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro A
      by_cases hLq : L < q
      · calc ‖∑ i ∈ Finset.range L, χ (((A + i : ℕ) : ZMod q))‖
            ≤ ∑ i ∈ Finset.range L, ‖χ (((A + i : ℕ) : ZMod q))‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun i _ => χ.norm_le_one _
          _ = (L : ℝ) := by simp
          _ ≤ (q : ℝ) := by exact_mod_cast hLq.le
      · push Not at hLq
        have hsplit : ∑ i ∈ Finset.range L, χ (((A + i : ℕ) : ZMod q)) =
            (∑ i ∈ Finset.range q, χ (((A + i : ℕ) : ZMod q))) +
            (∑ i ∈ Finset.range (L - q), χ ((((A + q) + i : ℕ) : ZMod q))) := by
          conv_lhs => rw [show L = q + (L - q) by omega, Finset.sum_range_add]
          congr 1; refine Finset.sum_congr rfl fun i _ => by rw [show A + (q + i) = A + q + i by omega]
        rw [hsplit, hblock A, zero_add]
        exact ih (L - q) (by omega) (A + q)
  have heq : ZFRMod8.charPartialSum χ n = ∑ i ∈ Finset.range n, χ (((1 + i : ℕ) : ZMod q)) := by
    unfold ZFRMod8.charPartialSum
    refine Finset.sum_congr rfl fun i _ => by rw [add_comm 1 i]
  rw [heq]
  exact hmain n 1

private lemma exp_sum_range_eq_zero {q k : ℕ} (hq : 0 < q) (hk : ¬ q ∣ k) :
    ∑ a ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (q : ℂ)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))
  have hpow : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (q : ℂ)) = ζ ^ a := by
    intro a; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζq : ζ ^ q = 1 := by
    rw [← Complex.exp_nat_mul]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have heq : (q : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp [hq0]; push_cast; ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hkm : (k : ℂ) = (m : ℂ) * (q : ℂ) := by
      have h1 : (2 * Real.pi * Complex.I) * ((k : ℂ) / (q : ℂ)) = (2 * Real.pi * Complex.I) * (m : ℂ) := by
        linear_combination hm
      have h2 := mul_left_cancel₀ hpi h1
      rw [div_eq_iff hq0] at h2; exact h2
    have hkmZ : (k : ℤ) = m * (q : ℤ) := by exact_mod_cast hkm
    have hdv : (q : ℤ) ∣ (k : ℤ) := ⟨m, by linarith⟩
    exact hk (Int.natCast_dvd_natCast.mp hdv)
  have hgeom := geom_sum_mul ζ q
  rw [hζq, sub_self] at hgeom
  have hsum : ∑ a ∈ Finset.range q, ζ ^ a = 0 := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ1)
  simpa only [hpow] using hsum

private lemma gauss_sum_factor_and_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq3 : 3 ≤ q)
    (hreal : ∀ n : ℕ, (χ (n : ZMod q)).im = 0 ∧ ((χ (n : ZMod q)).re = 0 ∨ (χ (n : ZMod q)).re = 1 ∨ (χ (n : ZMod q)).re = -1))
    (hodd : χ (-1 : ZMod q) = -1)
    (hprim : ∀ q' : ℕ, q' ∣ q → q' < q →
      ∃ u : ℕ, Nat.Coprime u q ∧ u % q' = 1 % q' ∧ χ (u : ZMod q) = -1) :
    let Ssin : ℝ := ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * Real.sin (2 * Real.pi * (a : ℝ) / (q : ℝ))
    (∀ n : ℕ, ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * Real.sin (2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)) =
      (χ (n : ZMod q)).re * Ssin) ∧
    |Ssin| = Real.sqrt (q : ℝ) := by
  intro Ssin
  set G : ℂ := ∑ a ∈ Finset.range q, χ (a : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))
  have hqpos : 0 < q := by omega
  have hq0C : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hq0R : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hper_exp : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((m % q : ℕ) : ℂ) / (q : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) := by
    intro m
    have hm_nat : m = m % q + (m / q) * q := by
      have := Nat.mod_add_div m q; linarith
    have hm : (m : ℂ) = ((m % q : ℕ) : ℂ) + ((m / q : ℕ) : ℂ) * (q : ℂ) := by
      exact_mod_cast hm_nat
    conv_rhs => rw [hm]
    have harg : 2 * Real.pi * Complex.I * (((m % q : ℕ) : ℂ) + ((m / q : ℕ) : ℂ) * (q : ℂ)) / (q : ℂ) =
        2 * Real.pi * Complex.I * ((m % q : ℕ) : ℂ) / (q : ℂ) + (((m / q : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Int.cast_natCast]; field_simp [hq0C]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Step 1: Gauss sum factorization for all n
  have hG_mul : ∀ n : ℕ,
      ∑ a ∈ Finset.range q, χ (a : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ)) =
        χ (n : ZMod q) * G := by
    intro n
    by_cases hcop : Nat.Coprime n q
    · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
      have hχn_sq : χ (n : ZMod q) * χ (n : ZMod q) = 1 := by
        rw [← map_mul]
        rcases (hreal n).2 with h0 | h1 | h1
        · exfalso
          have hne0 : χ (n : ZMod q) ≠ 0 := (hu.map χ).ne_zero
          apply hne0; exact Complex.ext h0 (hreal n).1
        · have heq : χ (n : ZMod q) = 1 := Complex.ext h1 (hreal n).1
          rw [map_mul, heq, mul_one]
        · have heq : χ (n : ZMod q) = -1 := Complex.ext h1 (by simpa using (hreal n).1)
          rw [map_mul, heq]; norm_num
      set Sn : ℂ := ∑ a ∈ Finset.range q, χ (a : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ))
      have hmul_sum : χ (n : ZMod q) * Sn = G := by
        dsimp only [Sn]; rw [Finset.mul_sum]
        refine Finset.sum_bij (fun a _ => (n * a) % q) ?_ ?_ ?_ ?_
        · intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hqpos)
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : (n : ZMod q) * (a₁ : ZMod q) = (n : ZMod q) * (a₂ : ZMod q) := by
            have := congrArg (fun m : ℕ => (m : ZMod q)) heq
            simpa [ZMod.natCast_mod, Nat.cast_mul] using this
          have h2 := hu.mul_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁),
               ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)] at h3
        · intro b hb
          obtain ⟨u, hu_eq⟩ := hu
          let a := (u⁻¹ * (b : ZMod q)).val
          refine ⟨a, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
          have h1 : ((n * a : ℕ) : ZMod q) = (b : ZMod q) := by
            simp only [Nat.cast_mul, a, ZMod.natCast_zmod_val, ← hu_eq, ← mul_assoc, Units.mul_inv, one_mul]
          have h2 := congrArg ZMod.val h1
          rw [← ZMod.natCast_mod (n * a) q] at h2
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hqpos),
               ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h2
        · intro a _
          rw [← mul_assoc, ← map_mul, ← Nat.cast_mul, ZMod.natCast_mod, hper_exp (n * a)]
          congr 2; push_cast; ring
      change Sn = χ (n : ZMod q) * G
      calc Sn = (χ (n : ZMod q) * χ (n : ZMod q)) * Sn := by rw [hχn_sq, one_mul]
        _ = χ (n : ZMod q) * (χ (n : ZMod q) * Sn) := by ring
        _ = χ (n : ZMod q) * G := by rw [hmul_sum]
    · -- Not coprime: χ(n) = 0, and LHS = 0 by primitivity
      have hχn0 : χ (n : ZMod q) = 0 := by
        apply χ.map_nonunit
        intro hu; exact hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
      rw [hχn0, zero_mul]
      set g := Nat.gcd n q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n hqpos
      have hg_gt1 : 1 < g := by
        have hne1 : g ≠ 1 := hcop
        omega
      set q' := q / g
      have hq'_dvd : q' ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n q)
      have hq'_lt : q' < q := Nat.div_lt_self hqpos hg_gt1
      obtain ⟨u, hu_cop, hu_mod, hu_chi⟩ := hprim q' hq'_dvd hq'_lt
      have hu_unit : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr hu_cop
      -- Multiply LHS by χ(u) = -1 and permute a ↦ (u * a) % q; exp is unchanged since q ∣ n * (u - 1)
      have hdiv_nu : q ∣ n * u - n := by
        have hq'u : q' ∣ u - 1 := by
          have h1 : 1 ≤ u := by
            by_contra h0; have hu0 : u = 0 := by omega
            rw [hu0] at hu_cop; simp at hu_cop; omega
          by_cases hq'eq1 : q' = 1
          · rw [hq'eq1]; exact one_dvd _
          · have hmod1 : u % q' = 1 := by
              have hq'1' : 1 < q' := by
                have hq'pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_right n q)) hg_pos
                omega
              rwa [Nat.mod_eq_of_lt hq'1'] at hu_mod
            refine ⟨u / q', ?_⟩
            have := Nat.div_add_mod u q'; omega
        have hng : g ∣ n := Nat.gcd_dvd_left n q
        have hmul : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right n q)
        obtain ⟨m1, hm1⟩ := hng
        obtain ⟨m2, hm2⟩ := hq'u
        refine ⟨m1 * m2, ?_⟩
        have hsub : n * u - n = n * (u - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hsub, hm1, hm2, ← hmul]; ring
      have hexp_inv : ∀ a : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((u * a) % q : ℕ) : ℂ) / (q : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ)) := by
        intro a
        have h1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((u * a) % q : ℕ) : ℂ) / (q : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((n * (u * a) : ℕ) : ℂ) / (q : ℂ)) := by
          have hmod : ((n * ((u * a) % q) : ℕ) % q) = ((n * (u * a) : ℕ) % q) := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          calc Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((u * a) % q : ℕ) : ℂ) / (q : ℂ))
              = Complex.exp (2 * Real.pi * Complex.I * ((n * ((u * a) % q) : ℕ) : ℂ) / (q : ℂ)) := by
                congr 1; push_cast; ring
            _ = Complex.exp (2 * Real.pi * Complex.I * (((n * ((u * a) % q)) % q : ℕ) : ℂ) / (q : ℂ)) :=
                (hper_exp _).symm
            _ = Complex.exp (2 * Real.pi * Complex.I * (((n * (u * a)) % q : ℕ) : ℂ) / (q : ℂ)) := by
                rw [hmod]
            _ = Complex.exp (2 * Real.pi * Complex.I * ((n * (u * a) : ℕ) : ℂ) / (q : ℂ)) :=
                hper_exp _
        rw [h1]
        obtain ⟨t, ht⟩ := hdiv_nu
        have hu1 : 1 ≤ u := by
          by_contra h0; have hu0 : u = 0 := by omega
          rw [hu0] at hu_cop; simp at hu_cop; omega
        have hnu : n * u = n + q * t := by
          have : n ≤ n * u := Nat.le_mul_of_pos_right n (by omega)
          omega
        have harg : 2 * Real.pi * Complex.I * ((n * (u * a) : ℕ) : ℂ) / (q : ℂ) =
            2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ) + ((t * a : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
          have hnat : n * (u * a) = n * a + q * (t * a) := by
            calc n * (u * a) = (n * u) * a := by ring
              _ = (n + q * t) * a := by rw [hnu]
              _ = n * a + q * (t * a) := by ring
          rw [hnat]; push_cast; field_simp [hq0C]
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      set L := ∑ a ∈ Finset.range q, χ (a : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ))
      have hnegL : -L = L := by
        calc -L = χ (u : ZMod q) * L := by rw [hu_chi]; ring
          _ = ∑ a ∈ Finset.range q, χ (u : ZMod q) * (χ (a : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ))) :=
              Finset.mul_sum _ _ _
          _ = L := by
              refine Finset.sum_bij (fun a _ => (u * a) % q) ?_ ?_ ?_ ?_
              · intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hqpos)
              · intro a₁ ha₁ a₂ ha₂ heq
                have h1 : (u : ZMod q) * (a₁ : ZMod q) = (u : ZMod q) * (a₂ : ZMod q) := by
                  simpa [ZMod.natCast_mod, Nat.cast_mul] using congrArg (fun m : ℕ => (m : ZMod q)) heq
                have h2 := hu_unit.mul_left_cancel h1
                have h3 := congrArg ZMod.val h2
                rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁),
                     ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)] at h3
              · intro b hb
                obtain ⟨v, hv_eq⟩ := hu_unit
                let a := (v⁻¹ * (b : ZMod q)).val
                refine ⟨a, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
                have h1 : ((u * a : ℕ) : ZMod q) = (b : ZMod q) := by
                  simp only [Nat.cast_mul, a, ZMod.natCast_zmod_val, ← hv_eq, ← mul_assoc, Units.mul_inv, one_mul]
                have h2 := congrArg ZMod.val h1
                rw [← ZMod.natCast_mod (u * a) q] at h2
                rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hqpos),
                     ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h2
              · intro a _
                rw [← mul_assoc, ← map_mul, ← Nat.cast_mul, ZMod.natCast_mod, hexp_inv a]
      have h2L : (2 : ℂ) * L = 0 := by linear_combination -hnegL
      exact (mul_eq_zero.mp h2L).resolve_left (by norm_num)
  -- Step 2: G.re = 0 (since χ is odd) and G.im = Ssin
  have hG_re : G.re = 0 := by
    have h1 := hG_mul (q - 1)
    have hqm1 : ((q - 1 : ℕ) : ZMod q) = (-1 : ZMod q) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hqm1, hodd, neg_one_mul] at h1
    have hconj : starRingEnd ℂ G = -G := by
      rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, Complex.conj_eq_iff_im.mpr (hreal a).1]
      congr 1
      rw [← Complex.exp_conj]
      have heq_arg : starRingEnd ℂ (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) =
          2 * Real.pi * Complex.I * ((q - 1 : ℕ) : ℂ) * (a : ℂ) / (q : ℂ) - ((a : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [hq0C]; push_cast; ring
      rw [heq_arg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hre := congrArg Complex.re hconj
    simp only [Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hG_im : G.im = Ssin := by
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    have hrange : Finset.range q = insert 0 (Finset.Ioo 0 q) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    have h0mem : (0 : ℕ) ∉ Finset.Ioo 0 q := by simp
    dsimp only [G, Ssin]
    rw [hrange, Finset.sum_insert h0mem, Complex.add_im]
    have h0term : (χ ((0 : ℕ) : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) / (q : ℂ))).im = 0 := by
      have h0 : χ (0 : ZMod q) = 0 := χ.map_nonunit (by intro hu; exact absurd hu.ne_zero (by simp))
      simp [h0]
    rw [h0term, zero_add, Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_im, (hreal a).1, zero_mul, add_zero]
    congr 1
    set φ : ℝ := 2 * Real.pi * (a : ℝ) / (q : ℝ)
    have harg : 2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ) = (φ : ℂ) * Complex.I := by
      dsimp only [φ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  -- Step 3: Take .im of hG_mul to get Ssin factorization
  have hsin_mul : ∀ n : ℕ,
      ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * Real.sin (2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)) =
        (χ (n : ZMod q)).re * Ssin := by
    intro n
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    have him := congrArg Complex.im (hG_mul n)
    rw [Complex.mul_im, (hreal n).1, zero_mul, add_zero, hG_im] at him
    rw [← him]
    have hrange : Finset.range q = insert 0 (Finset.Ioo 0 q) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    have h0mem : (0 : ℕ) ∉ Finset.Ioo 0 q := by simp
    rw [hrange, Finset.sum_insert h0mem, Complex.add_im]
    have h0term : (χ ((0 : ℕ) : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((0 : ℕ) : ℂ) / (q : ℂ))).im = 0 := by
      have h0 : χ (0 : ZMod q) = 0 := χ.map_nonunit (by intro hu; exact absurd hu.ne_zero (by simp))
      simp [h0]
    rw [h0term, zero_add, Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_im, (hreal a).1, zero_mul, add_zero]
    congr 1
    set φ : ℝ := 2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)
    have harg : 2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ) = (φ : ℂ) * Complex.I := by
      dsimp only [φ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  -- Step 4: Parseval identity ∑_n ‖χ(n) * G‖^2 = q * ∑_a ‖χ(a)‖^2 gives ‖G‖^2 = q, hence |Ssin| = √q
  have hnormG : ‖G‖ ^ 2 = (q : ℝ) := by
    let F : ℕ → ℂ := fun n => ∑ a ∈ Finset.range q, χ (a : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ))
    have hF_sq : ∑ n ∈ Finset.range q, (‖F n‖ ^ 2 : ℂ) =
        (∑ n ∈ Finset.range q, (‖χ (n : ZMod q)‖ ^ 2 : ℂ)) * (‖G‖ ^ 2 : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show F n = χ (n : ZMod q) * G from hG_mul n, norm_mul, Complex.ofReal_mul, mul_pow]
    have hparseval : ∑ n ∈ Finset.range q, (‖F n‖ ^ 2 : ℂ) =
        (q : ℂ) * ∑ a ∈ Finset.range q, (‖χ (a : ZMod q)‖ ^ 2 : ℂ) := by
      have hexpand : ∀ n : ℕ, (‖F n‖ ^ 2 : ℂ) =
          ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q,
            (χ (a : ZMod q) * starRingEnd ℂ (χ (b : ZMod q))) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) - (b : ℂ)) / (q : ℂ)) := by
        intro n
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        dsimp only [F]
        rw [map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        have hconj_e : Complex.exp (starRingEnd ℂ (2 * Real.pi * Complex.I * (n : ℂ) * (b : ℂ) / (q : ℂ))) =
            Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (b : ℂ) / (q : ℂ))) := by
          congr 1
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
        rw [hconj_e]
        calc starRingEnd ℂ (χ (b : ZMod q)) * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (b : ℂ) / (q : ℂ))) *
              (χ (a : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ)))
            = (χ (a : ZMod q) * starRingEnd ℂ (χ (b : ZMod q))) *
              (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (q : ℂ)) *
               Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (b : ℂ) / (q : ℂ)))) := by ring
          _ = (χ (a : ZMod q) * starRingEnd ℂ (χ (b : ZMod q))) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) - (b : ℂ)) / (q : ℂ)) := by
              rw [← Complex.exp_add]; congr 2; ring
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ b ∈ Finset.range q,
          ∑ n ∈ Finset.range q, (χ (a : ZMod q) * starRingEnd ℂ (χ (b : ZMod q))) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) - (b : ℂ)) / (q : ℂ)) =
          if b = a then (q : ℂ) * (‖χ (a : ZMod q)‖ ^ 2 : ℂ) else 0 := by
        intro b hb
        rw [← Finset.mul_sum]
        split_ifs with hba
        · subst b
          have hexp0 : ∀ n ∈ Finset.range q,
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) - (a : ℂ)) / (q : ℂ)) = 1 := by
            intro n _; simp
          rw [Finset.sum_congr rfl hexp0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; ring
        · have hzero : ∑ n ∈ Finset.range q,
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) - (b : ℂ)) / (q : ℂ)) = 0 := by
            have ha_lt := Finset.mem_range.mp ha
            have hb_lt := Finset.mem_range.mp hb
            by_cases hle : b < a
            · have hndvd : ¬ q ∣ (a - b) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
              have hsub := exp_sum_range_eq_zero hqpos hndvd
              convert hsub using 2 with n
              congr 1; rw [Nat.cast_sub (by omega)]; ring
            · have hlt : a < b := by omega
              have hndvd : ¬ q ∣ (b - a) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
              have hsub := congrArg (starRingEnd ℂ) (exp_sum_range_eq_zero hqpos hndvd)
              rw [map_sum, map_zero] at hsub
              convert hsub using 2 with n
              rw [← Complex.exp_conj]
              congr 1
              simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
              rw [Nat.cast_sub (by omega)]; ring
          rw [hzero, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos ha]
    have hsum_pos : (0 : ℝ) < ∑ a ∈ Finset.range q, ‖χ (a : ZMod q)‖ ^ 2 := by
      have h1mem : 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
      have h1val : (fun a : ℕ => ‖χ (a : ZMod q)‖ ^ 2) 1 = 1 := by simp
      calc (0 : ℝ) < 1 := by norm_num
        _ = (fun a : ℕ => ‖χ (a : ZMod q)‖ ^ 2) 1 := h1val.symm
        _ ≤ ∑ a ∈ Finset.range q, ‖χ (a : ZMod q)‖ ^ 2 :=
            Finset.single_le_sum (f := fun a : ℕ => ‖χ (a : ZMod q)‖ ^ 2) (fun _ _ => sq_nonneg _) h1mem
    have hEqR : (∑ a ∈ Finset.range q, ‖χ (a : ZMod q)‖ ^ 2) * ‖G‖ ^ 2 =
        (q : ℝ) * (∑ a ∈ Finset.range q, ‖χ (a : ZMod q)‖ ^ 2) := by
      have hC := hF_sq.symm.trans hparseval
      have hre := congrArg Complex.re hC
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      exact hre
    exact mul_left_cancel₀ hsum_pos.ne' (by linarith)
  have hSsin : |Ssin| = Real.sqrt (q : ℝ) := by
    have hsq : Ssin ^ 2 = (q : ℝ) := by
      have hnsq : ‖G‖ ^ 2 = G.re ^ 2 + G.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hG_re, hG_im, zero_pow (by norm_num), zero_add] at hnsq
      linarith
    rw [← Real.sqrt_sq_eq_abs, hsq]
  exact ⟨hsin_mul, hSsin⟩

private lemma arg_one_sub_exp_I {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    Complex.arg (1 - Complex.exp (Complex.I * (θ : ℂ))) = θ / 2 - Real.pi / 2 := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hfac : 1 - Complex.exp (Complex.I * (θ : ℂ)) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.exp (((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [Real.cos_sub_pi_div_two]
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, zero_sub]
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
        Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [Real.sin_sub_pi_div_two]
      have := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      nlinarith
  rw [hfac, Complex.arg_real_mul _ (by positivity), Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I (θ := θ / 2 - Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma tendsto_abel_power_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hreal : ∀ n : ℕ, (χ (n : ZMod q)).im = 0) :
    Tendsto (fun r : ℝ => ∑' n : ℕ, r ^ n * (χ (n : ZMod q)).re / (n : ℝ))
      (𝓝[<] 1) (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
  have hB : ∀ n, ‖ZFRMod8.charPartialSum χ n‖ ≤ (q : ℝ) := norm_charPartialSum_le_mod χ hχ
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hL1 : DirichletCharacter.LFunction χ 1 = ZFRMod8.LAbel χ 1 :=
    (ZFRMod8.LAbel_eq_LFunction χ hχ hB hq0 (by simp : (0 : ℝ) < (1 : ℂ).re)).symm
  have hS_re : ∀ n : ℕ, (ZFRMod8.charPartialSum χ n).im = 0 := by
    intro n; unfold ZFRMod8.charPartialSum; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun k _ => hreal (k + 1)
  have hL1_re : (DirichletCharacter.LFunction χ 1).re =
      ∑' n : ℕ, (ZFRMod8.charPartialSum χ (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    rw [hL1]; unfold ZFRMod8.LAbel
    have hsum := ZFRMod8.LAbel_summable χ hB hq0 (s := 1) (by simp)
    rw [Complex.re_tsum hsum]
    refine tsum_congr fun n => ?_
    have h1 : (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) = ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.cpow_neg_one]; push_cast; rw [one_div]
    have h2 : (((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))) = ((1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.cpow_neg_one]; push_cast; rw [one_div]
    rw [h1, h2, ← Complex.ofReal_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hL1_re]
  -- Rewrite the power series by summation by parts for r ∈ (0, 1)
  have hsbp : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (∑' n : ℕ, r ^ n * (χ (n : ZMod q)).re / (n : ℝ)) =
        (∑' n : ℕ, (ZFRMod8.charPartialSum χ (n + 1)).re *
          (r ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))) +
        (∑' n : ℕ, (ZFRMod8.charPartialSum χ (n + 1)).re *
          ((1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    have hsumm_a : Summable (fun n : ℕ => r ^ n * (χ (n : ZMod q)).re / (n : ℝ)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => r ^ n) (summable_geometric_of_lt_one hr0.le hr1) fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hr0.le n),
            abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hn))]
        have hχ1 : |(χ (n : ZMod q)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        calc r ^ n * |(χ (n : ZMod q)).re| / (n : ℝ)
            ≤ r ^ n * 1 / 1 := div_le_div₀ (by positivity) (by nlinarith [pow_nonneg hr0.le n]) (by norm_num) hn1
          _ = r ^ n := by ring
    have hsumm_1 : Summable (fun n : ℕ => (ZFRMod8.charPartialSum χ (n + 1)).re *
        (r ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (q : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) ?_ fun n => ?_
      · have hsq_summ : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
          (ZFRMod8.summable_nat_add_one_rpow (σ := 2) (by norm_num)).congr fun n => by
            rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]
        have ht : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
          refine Summable.of_nonneg_of_le (fun n => by
            rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
            (fun n => by
              have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
              rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one, show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring]
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith))
            hsq_summ
        exact ht.mul_left (q : ℝ)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hSbd : |(ZFRMod8.charPartialSum χ (n + 1)).re| ≤ (q : ℝ) :=
          (Complex.abs_re_le_norm _).trans (hB (n + 1))
        have hrp : |r ^ (n + 1)| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg hr0.le _)]; exact pow_le_one₀ hr0.le hr1.le
        have hdiff_nn : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        rw [abs_of_nonneg hdiff_nn]
        calc |(ZFRMod8.charPartialSum χ (n + 1)).re| * (|r ^ (n + 1)| * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))
            ≤ (q : ℝ) * (1 * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) := by gcongr
          _ = (q : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by ring
    have hsumm_2 : Summable (fun n : ℕ => (ZFRMod8.charPartialSum χ (n + 1)).re *
        ((1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((q : ℝ) * (1 - r)) * r ^ n)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left _) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
          abs_of_pos (sub_pos.mpr hr1), abs_of_nonneg (pow_nonneg hr0.le _),
          abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))]
      have hSbd : |(ZFRMod8.charPartialSum χ (n + 1)).re| ≤ (q : ℝ) :=
        (Complex.abs_re_le_norm _).trans (hB (n + 1))
      have hr_le : r ^ (n + 1) ≤ r ^ n := by rw [pow_succ]; nlinarith [pow_nonneg hr0.le n]
      have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      calc |(ZFRMod8.charPartialSum χ (n + 1)).re| * ((1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))
          ≤ (q : ℝ) * ((1 - r) * r ^ n / 1) := by gcongr
        _ = ((q : ℝ) * (1 - r)) * r ^ n := by ring
    rw [← hsumm_1.tsum_add hsumm_2]
    -- Compare partial sums on range (N + 1) vs range N and take N → ∞
    have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range (N + 1), r ^ n * (χ (n : ZMod q)).re / (n : ℝ) =
        (∑ n ∈ Finset.range N, (ZFRMod8.charPartialSum χ (n + 1)).re *
          (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) - r ^ (n + 2) / ((n + 2 : ℕ) : ℝ))) +
        (ZFRMod8.charPartialSum χ N).re * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) := by
      intro N
      induction N with
      | zero => simp [ZFRMod8.charPartialSum]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hSdiff : (ZFRMod8.charPartialSum χ (k + 1)).re - (ZFRMod8.charPartialSum χ k).re =
            (χ ((k + 1 : ℕ) : ZMod q)).re := by
          unfold ZFRMod8.charPartialSum
          rw [Finset.sum_range_succ, Complex.add_re]; ring
        have hstep : (ZFRMod8.charPartialSum χ (k + 1)).re =
            (ZFRMod8.charPartialSum χ k).re + (χ ((k + 1 : ℕ) : ZMod q)).re := by linarith
        rw [hstep]; ring
    have hterm_eq : ∀ n : ℕ,
        (ZFRMod8.charPartialSum χ (n + 1)).re *
          (r ^ (n + 1) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) +
        (ZFRMod8.charPartialSum χ (n + 1)).re *
          ((1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ)) =
        (ZFRMod8.charPartialSum χ (n + 1)).re *
          (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) - r ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) := by
      intro n; rw [pow_succ r (n + 1)]; ring
    simp_rw [hterm_eq]
    have htL : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), r ^ n * (χ (n : ZMod q)).re / (n : ℝ))
        atTop (𝓝 (∑' n : ℕ, r ^ n * (χ (n : ZMod q)).re / (n : ℝ))) :=
      hsumm_a.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hrem : Tendsto (fun N : ℕ => (ZFRMod8.charPartialSum χ N).re * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hqr : Tendsto (fun N : ℕ => (q : ℝ) * r ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (q : ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
      refine squeeze_zero_norm (fun N => ?_) hqr
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hr0.le _),
          abs_of_pos (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
      have hSbd : |(ZFRMod8.charPartialSum χ N).re| ≤ (q : ℝ) := (Complex.abs_re_le_norm _).trans (hB N)
      have hr_le : r ^ (N + 1) ≤ r ^ N := by rw [pow_succ]; nlinarith [pow_nonneg hr0.le N]
      have hn1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos N)
      calc |(ZFRMod8.charPartialSum χ N).re| * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ))
          ≤ (q : ℝ) * (r ^ N / 1) := by gcongr
        _ = (q : ℝ) * r ^ N := by ring
    have htR := ((hsumm_1.add hsumm_2).congr hterm_eq).hasSum.tendsto_sum_nat.add hrem
    rw [add_zero] at htR
    exact tendsto_nhds_unique htL (htR.congr (fun N => (hpart N).symm))
  refine Tendsto.congr' (hsbp.mono fun r hr => hr.symm) ?_
  rw [← add_zero (∑' n : ℕ, (ZFRMod8.charPartialSum χ (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))]
  refine Tendsto.add ?_ ?_
  · -- First sum converges by DCT
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ => (q : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) ?_ ?_ ?_
    · have hsq_summ : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
        (ZFRMod8.summable_nat_add_one_rpow (σ := 2) (by norm_num)).congr fun n => by
          rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]
      refine (Summable.of_nonneg_of_le (fun n => by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
        (fun n => by
          have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
          rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one, show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith))
        hsq_summ).mul_left (q : ℝ)
    · intro n
      have hpow : Tendsto (fun r : ℝ => r ^ (n + 1)) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
        simpa using ((continuous_pow (n + 1)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds))
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩ n
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hSbd : |(ZFRMod8.charPartialSum χ (n + 1)).re| ≤ (q : ℝ) := (Complex.abs_re_le_norm _).trans (hB (n + 1))
      have hrp : |r ^ (n + 1)| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hr0.le _)]; exact pow_le_one₀ hr0.le hr1.le
      have hdiff_nn : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      rw [abs_of_nonneg hdiff_nn]
      calc |(ZFRMod8.charPartialSum χ (n + 1)).re| * (|r ^ (n + 1)| * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)))
          ≤ (q : ℝ) * (1 * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) := by gcongr
        _ = (q : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by ring
  · -- Second sum is bounded by q * (1 - r) * (-log (1 - r)) → 0 as r → 1⁻
    have hlog0 : Tendsto (fun r : ℝ => (q : ℝ) * ((1 - r) * (-Real.log (1 - r)))) (𝓝[<] 1) (𝓝 0) := by
      have hsqrt0 : Tendsto (fun r : ℝ => (q : ℝ) * (2 * Real.sqrt (1 - r))) (𝓝[<] 1) (𝓝 0) := by
        have hcont : Continuous (fun r : ℝ => (q : ℝ) * (2 * Real.sqrt (1 - r))) :=
          continuous_const.mul (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
        simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hsqrt0
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      have ht_pos : 0 < 1 - r := sub_pos.mpr hr1
      have ht_le1 : 1 - r ≤ 1 := by linarith
      have hneglog_nn : 0 ≤ -Real.log (1 - r) := neg_nonneg.mpr (Real.log_nonpos ht_pos.le ht_le1)
      have hlog_bd : -Real.log (1 - r) ≤ 2 / Real.sqrt (1 - r) := by
        have h1 : Real.log (1 / Real.sqrt (1 - r)) ≤ 1 / Real.sqrt (1 - r) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos one_pos (Real.sqrt_pos.mpr ht_pos))
        have h2 : Real.log (1 / Real.sqrt (1 - r)) = -Real.log (1 - r) / 2 := by
          rw [Real.log_div one_ne_zero (Real.sqrt_pos.mpr ht_pos).ne', Real.log_one, zero_sub,
              Real.log_sqrt ht_pos.le]
          ring
        have h2d : 2 / Real.sqrt (1 - r) = 2 * (1 / Real.sqrt (1 - r)) := by ring
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg q) (mul_nonneg ht_pos.le hneglog_nn))]
      have hmul : (1 - r) * (-Real.log (1 - r)) ≤ 2 * Real.sqrt (1 - r) := by
        calc (1 - r) * (-Real.log (1 - r))
            ≤ (1 - r) * (2 / Real.sqrt (1 - r)) := mul_le_mul_of_nonneg_left hlog_bd ht_pos.le
          _ = 2 * ((1 - r) / Real.sqrt (1 - r)) := by ring
          _ = 2 * Real.sqrt (1 - r) := by rw [Real.div_sqrt]
      exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg q)
    refine squeeze_zero_norm' ?_ hlog0
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    have hlog_sum : HasSum (fun n : ℕ => r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hr0]; exact hr1)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hdom_summ : Summable (fun n : ℕ => ((q : ℝ) * (1 - r)) * (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) :=
      hlog_sum.summable.mul_left _
    have hterm_dom : ∀ n : ℕ, ‖(ZFRMod8.charPartialSum χ (n + 1)).re * ((1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))‖ ≤
        ((q : ℝ) * (1 - r)) * (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
          abs_of_pos (sub_pos.mpr hr1), abs_of_nonneg (pow_nonneg hr0.le _),
          abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))]
      have hSbd : |(ZFRMod8.charPartialSum χ (n + 1)).re| ≤ (q : ℝ) := (Complex.abs_re_le_norm _).trans (hB (n + 1))
      have hdiv_le : (1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ) ≤ (1 - r) * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0.le _))
          (by positivity) (by push_cast; linarith)
      calc |(ZFRMod8.charPartialSum χ (n + 1)).re| * ((1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))
          ≤ (q : ℝ) * ((1 - r) * r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul hSbd hdiv_le (by positivity) (Nat.cast_nonneg q)
        _ = ((q : ℝ) * (1 - r)) * (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by ring
    have htsum_le : ‖∑' n : ℕ, (ZFRMod8.charPartialSum χ (n + 1)).re * ((1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))‖ ≤
        ∑' n : ℕ, ((q : ℝ) * (1 - r)) * (r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
      have hnorm_summ : Summable (fun n : ℕ => ‖(ZFRMod8.charPartialSum χ (n + 1)).re * ((1 - r) * r ^ (n + 1) / ((n + 2 : ℕ) : ℝ))‖) :=
        hdom_summ.of_norm_bounded fun n => by simpa [norm_norm] using hterm_dom n
      exact (norm_tsum_le_tsum_norm hnorm_summ).trans (Summable.tsum_le_tsum hterm_dom hnorm_summ hdom_summ)
    rw [tsum_mul_left, hlog_sum.tsum_eq] at htsum_le
    linarith

lemma LFunction_one_re_abs_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq3 : 3 ≤ q) (hχ : χ ≠ 1)
    (hreal : ∀ n : ℕ, (χ (n : ZMod q)).im = 0 ∧ ((χ (n : ZMod q)).re = 0 ∨ (χ (n : ZMod q)).re = 1 ∨ (χ (n : ZMod q)).re = -1))
    (hodd : χ (-1 : ZMod q) = -1)
    (hprim : ∀ q' : ℕ, q' ∣ q → q' < q →
      ∃ u : ℕ, Nat.Coprime u q ∧ u % q' = 1 % q' ∧ χ (u : ZMod q) = -1) :
    Real.pi / ((q : ℝ) * Real.sqrt (q : ℝ)) ≤ |(DirichletCharacter.LFunction χ 1).re| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  obtain ⟨hsin_mul, hSsin_abs⟩ := gauss_sum_factor_and_norm χ hq3 hreal hodd hprim
  set Ssin : ℝ := ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * Real.sin (2 * Real.pi * (a : ℝ) / (q : ℝ))
  -- For r ∈ (0, 1), Ssin * ∑' n, r^n χ(n)/n = - ∑_{a ∈ Ioo 0 q} χ(a) * arg (1 - r exp(2πia/q))
  have hid_r : ∀ᶠ r : ℝ in 𝓝[<] 1,
      Ssin * (∑' n : ℕ, r ^ n * (χ (n : ZMod q)).re / (n : ℝ)) =
        - ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re *
            Complex.arg (1 - (r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    have hhs : ∀ a ∈ Finset.Ioo 0 q,
        HasSum (fun n : ℕ => (χ (a : ZMod q)).re * (r ^ n * Real.sin (2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)) / (n : ℝ)))
          (-((χ (a : ZMod q)).re * Complex.arg (1 - (r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (q : ℝ) : ℝ) : ℂ))))) := by
      intro a ha
      set θ : ℝ := 2 * Real.pi * (a : ℝ) / (q : ℝ)
      set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hz_norm : ‖z‖ < 1 := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
            show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr1
      have ht := Complex.hasSum_taylorSeries_neg_log hz_norm
      have him : HasSum (fun n : ℕ => (z ^ n / (n : ℂ)).im) ((-Complex.log (1 - z)).im) :=
        Complex.imCLM.hasSum ht
      rw [Complex.neg_im, Complex.log_im] at him
      have hterm : ∀ n : ℕ, (z ^ n / (n : ℂ)).im = r ^ n * Real.sin (2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)) / (n : ℝ) := by
        intro n
        by_cases hn : n = 0
        · subst hn; simp
        · dsimp only [z]
          rw [mul_pow, ← Complex.exp_nat_mul]
          have harg : (n : ℂ) * (Complex.I * (θ : ℂ)) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.exp_mul_I]
          have hdiv : ((r : ℂ) ^ n * (Complex.cos (((n : ℝ) * θ : ℝ) : ℂ) + Complex.sin (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I)) / (n : ℂ) =
              (((r ^ n * Real.cos ((n : ℝ) * θ) / (n : ℝ) : ℝ) : ℂ)) +
              (((r ^ n * Real.sin ((n : ℝ) * θ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
            rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow,
                show (n : ℂ) = ((n : ℝ) : ℂ) by simp]
            push_cast; ring
          rw [hdiv]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            mul_one, zero_mul, add_zero, zero_add]
          congr 2; dsimp only [θ]; ring
      simp_rw [hterm] at him
      simpa only [mul_neg] using him.mul_left (χ (a : ZMod q)).re
    have hsum_hs := hasSum_sum hhs
    rw [Finset.sum_neg_distrib] at hsum_hs
    have hfn_eq : (fun n : ℕ => ∑ a ∈ Finset.Ioo 0 q,
        (χ (a : ZMod q)).re * (r ^ n * Real.sin (2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)) / (n : ℝ))) =
        (fun n : ℕ => Ssin * (r ^ n * (χ (n : ZMod q)).re / (n : ℝ))) := by
      ext n
      calc ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * (r ^ n * Real.sin (2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)) / (n : ℝ))
          = (r ^ n / (n : ℝ)) * ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * Real.sin (2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = (r ^ n / (n : ℝ)) * ((χ (n : ZMod q)).re * Ssin) := by rw [hsin_mul n]
        _ = Ssin * (r ^ n * (χ (n : ZMod q)).re / (n : ℝ)) := by ring
    rw [hfn_eq] at hsum_hs
    rw [← tsum_mul_left, hsum_hs.tsum_eq]
  -- Take r → 1⁻ on both sides
  have htL : Tendsto (fun r : ℝ => Ssin * ∑' n : ℕ, r ^ n * (χ (n : ZMod q)).re / (n : ℝ))
      (𝓝[<] 1) (𝓝 (Ssin * (DirichletCharacter.LFunction χ 1).re)) :=
    tendsto_const_nhds.mul (tendsto_abel_power_series χ hχ (fun n => (hreal n).1))
  have htR : Tendsto (fun r : ℝ => - ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re *
        Complex.arg (1 - (r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (q : ℝ) : ℝ) : ℂ))))
      (𝓝[<] 1) (𝓝 (- ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * (Real.pi * (a : ℝ) / (q : ℝ) - Real.pi / 2))) := by
    refine Tendsto.neg (tendsto_finsetSum _ fun a ha => ?_)
    have ha0 : 0 < a := (Finset.mem_Ioo.mp ha).1
    have haq : a < q := (Finset.mem_Ioo.mp ha).2
    set θ : ℝ := 2 * Real.pi * (a : ℝ) / (q : ℝ)
    have hθ0 : 0 < θ := by positivity
    have hθ2pi : θ < 2 * Real.pi := by
      dsimp only [θ]; rw [div_lt_iff₀ hqpos]
      have : (a : ℝ) < (q : ℝ) := by exact_mod_cast haq
      nlinarith [Real.pi_pos]
    have hslit : (1 - (1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ Complex.slitPlane := by
      rw [one_mul, Complex.mem_slitPlane_iff]
      left
      simp only [Complex.sub_re, Complex.one_re]
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      have hcos_lt : Real.cos θ < 1 := by
        have hle := Real.cos_le_one θ
        by_contra hge
        have h1 : Real.cos θ = 1 := by linarith
        rw [Real.cos_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hk0 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
        have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have : (0 : ℤ) < k := by exact_mod_cast hk0
        have : k < (1 : ℤ) := by exact_mod_cast hk1
        omega
      linarith
    have hcont : ContinuousAt Complex.arg (1 - (1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
      Complex.continuousAt_arg hslit
    have hinner : Tendsto (fun r : ℝ => (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        (𝓝[<] 1) (𝓝 (1 - (1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
      have h1 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.sub (h1.mul tendsto_const_nhds)
    have hlim := (tendsto_const_nhds (x := (χ (a : ZMod q)).re)).mul (hcont.tendsto.comp hinner)
    rw [one_mul, arg_one_sub_exp_I hθ0 hθ2pi] at hlim
    have harg_eq : θ / 2 - Real.pi / 2 = Real.pi * (a : ℝ) / (q : ℝ) - Real.pi / 2 := by
      dsimp only [θ]; ring
    rw [harg_eq] at hlim
    exact hlim
  have hmain_eq : Ssin * (DirichletCharacter.LFunction χ 1).re =
      - ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * (Real.pi * (a : ℝ) / (q : ℝ) - Real.pi / 2) :=
    tendsto_nhds_unique htL (htR.congr' (hid_r.mono fun _ h => h.symm))
  -- Simplify RHS: ∑_{a ∈ Ioo 0 q} χ(a) = 0, so RHS = -(π/q) * ∑_{a ∈ Ioo 0 q} a * χ(a)
  have hsum_chi0 : ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re = 0 := by
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    have hsumC : ∑ r ∈ Finset.range q, χ (r : ZMod q) = 0 := by
      have hbij : ∑ r ∈ Finset.range q, χ (r : ZMod q) = ∑ a : ZMod q, χ a := by
        refine Finset.sum_bij (fun r _ => (r : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro r₁ hr₁ r₂ hr₂ heq
          have h := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
               ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at h
        · intro a _; exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
      rw [hbij]; exact MulChar.sum_eq_zero_of_ne_one hχ
    have hrange : Finset.range q = insert 0 (Finset.Ioo 0 q) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hrange, Finset.sum_insert (by simp)] at hsumC
    have h0 : χ ((0 : ℕ) : ZMod q) = 0 := χ.map_nonunit (by intro hu; exact absurd hu.ne_zero (by simp))
    rw [h0, zero_add] at hsumC
    have hre := congrArg Complex.re hsumC
    simpa [Complex.re_sum] using hre
  have hrhs_simp : - ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * (Real.pi * (a : ℝ) / (q : ℝ) - Real.pi / 2) =
      -(Real.pi / (q : ℝ)) * ∑ a ∈ Finset.Ioo 0 q, (a : ℝ) * (χ (a : ZMod q)).re := by
    have h1 : ∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re * (Real.pi * (a : ℝ) / (q : ℝ) - Real.pi / 2) =
        (Real.pi / (q : ℝ)) * (∑ a ∈ Finset.Ioo 0 q, (a : ℝ) * (χ (a : ZMod q)).re) -
        (Real.pi / 2) * (∑ a ∈ Finset.Ioo 0 q, (χ (a : ZMod q)).re) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, hsum_chi0, mul_zero, sub_zero]; ring
  rw [hrhs_simp] at hmain_eq
  -- Show (L(1, χ)).re ≠ 0 (since L(1, χ) ≠ 0 and L(1, χ).im = 0)
  have hL1_im : (DirichletCharacter.LFunction χ 1).im = 0 := by
    have hB : ∀ n, ‖ZFRMod8.charPartialSum χ n‖ ≤ (q : ℝ) := norm_charPartialSum_le_mod χ hχ
    rw [← ZFRMod8.LAbel_eq_LFunction χ hχ hB (Nat.cast_nonneg q) (by simp : (0 : ℝ) < (1 : ℂ).re)]
    unfold ZFRMod8.LAbel
    rw [Complex.im_tsum (ZFRMod8.LAbel_summable χ hB (Nat.cast_nonneg q) (s := 1) (by simp))]
    have hzero_term : ∀ n : ℕ,
        (ZFRMod8.charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).im = 0 := by
      intro n
      have hSim : (ZFRMod8.charPartialSum χ (n + 1)).im = 0 := by
        unfold ZFRMod8.charPartialSum; rw [Complex.im_sum]
        exact Finset.sum_eq_zero fun k _ => (hreal (k + 1)).1
      have h1 : (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) = ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [Complex.cpow_neg_one]; push_cast; rw [one_div]
      have h2 : (((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))) = ((1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [Complex.cpow_neg_one]; push_cast; rw [one_div]
      rw [h1, h2, ← Complex.ofReal_sub, Complex.mul_im, hSim, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
    rw [tsum_congr hzero_term, tsum_zero]
  have hL1_re_ne : (DirichletCharacter.LFunction χ 1).re ≠ 0 := by
    intro h0
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
      (Complex.ext h0 hL1_im)
  -- The sum ∑ a * χ(a).re is an integer (since χ(a).re ∈ {0, 1, -1}) and nonzero, hence |·| ≥ 1
  have hint : ∃ m : ℤ, (m : ℝ) = ∑ a ∈ Finset.Ioo 0 q, (a : ℝ) * (χ (a : ZMod q)).re := by
    let fZ : ℕ → ℤ := fun a =>
      if (χ (a : ZMod q)).re = 1 then 1 else if (χ (a : ZMod q)).re = -1 then -1 else 0
    refine ⟨∑ a ∈ Finset.Ioo 0 q, (a : ℤ) * fZ a, ?_⟩
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Int.cast_mul, Int.cast_natCast]
    congr 1
    dsimp only [fZ]
    rcases (hreal a).2 with h0 | h1 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [h1]; norm_num
  obtain ⟨m, hm⟩ := hint
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero] at hm
    rw [← hm, mul_zero] at hmain_eq
    rcases mul_eq_zero.mp hmain_eq with hS0 | hL0
    · rw [hS0, abs_zero] at hSsin_abs
      have : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
      linarith
    · exact hL1_re_ne hL0
  have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast this
  have habs_eq : |Ssin| * |(DirichletCharacter.LFunction χ 1).re| =
      (Real.pi / (q : ℝ)) * |(m : ℝ)| := by
    rw [← abs_mul, hmain_eq, ← hm, abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos hqpos)]
  rw [hSsin_abs] at habs_eq
  rw [div_le_iff₀ (mul_pos hqpos (Real.sqrt_pos.mpr hqpos))]
  have h1 : Real.pi / (q : ℝ) ≤ Real.sqrt (q : ℝ) * |(DirichletCharacter.LFunction χ 1).re| := by
    rw [habs_eq]; exact le_mul_of_one_le_right (div_pos Real.pi_pos hqpos).le hm_ge1
  have h2 := (div_le_iff₀ hqpos).mp h1
  linarith

lemma LFunction_real_re_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq2 : 2 ≤ q)
    (hχ : χ ≠ 1) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    ‖DirichletCharacter.LFunction χ (σ : ℂ)‖ ≤ Real.log (q : ℝ) + 3 := by
  have hB : ∀ n, ‖ZFRMod8.charPartialSum χ n‖ ≤ (q : ℝ) := norm_charPartialSum_le_mod χ hχ
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hEq : DirichletCharacter.LFunction χ (σ : ℂ) = ZFRMod8.LAbel χ (σ : ℂ) :=
    (ZFRMod8.LAbel_eq_LFunction χ hχ hB (Nat.cast_nonneg q) (by simp; linarith)).symm
  rw [hEq]; unfold ZFRMod8.LAbel
  have hsumm := ZFRMod8.LAbel_summable χ hB (Nat.cast_nonneg q) (s := (σ : ℂ)) (by simp; linarith)
  rw [← hsumm.sum_add_tsum_nat_add q]
  -- Finite part ∑_{n < q} by summation by parts = ∑_{k=1}^q χ(k)/k^σ (since charPartialSum χ q = 0!)
  have hSq0 : ZFRMod8.charPartialSum χ q = 0 := by
    unfold ZFRMod8.charPartialSum
    have hbij : ∑ k ∈ Finset.range q, χ (((k + 1 : ℕ) : ZMod q)) = ∑ a : ZMod q, χ a := by
      refine Finset.sum_bij (fun k _ => ((k + 1 : ℕ) : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 : (k₁ : ZMod q) = (k₂ : ZMod q) := add_right_cancel (b := (1 : ZMod q)) (by simpa [Nat.cast_add] using heq)
        have h2 := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₁),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₂)] at h2
      · intro a _
        let k := (a - 1).val
        refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        dsimp only [k]; simp
    rw [hbij]; exact MulChar.sum_eq_zero_of_ne_one hχ
  have hfin_eq : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ZFRMod8.charPartialSum χ (n + 1) *
        (((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(σ : ℂ))) =
      (∑ k ∈ Finset.range N, χ (((k + 1 : ℕ) : ZMod q)) * ((k + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))) -
      ZFRMod8.charPartialSum χ N * ((N + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) := by
    intro N
    induction N with
    | zero => simp [ZFRMod8.charPartialSum]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hS : ZFRMod8.charPartialSum χ (k + 1) =
          ZFRMod8.charPartialSum χ k + χ (((k + 1 : ℕ) : ZMod q)) := by
        unfold ZFRMod8.charPartialSum; rw [Finset.sum_range_succ]
      rw [hS]; ring
  have hfin_bd : ‖∑ n ∈ Finset.range q, ZFRMod8.charPartialSum χ (n + 1) *
      (((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ ≤ Real.log (q : ℝ) + 1 := by
    rw [hfin_eq q, hSq0, zero_mul, sub_zero]
    calc ‖∑ k ∈ Finset.range q, χ (((k + 1 : ℕ) : ZMod q)) * ((k + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))‖
        ≤ ∑ k ∈ Finset.range q, ‖χ (((k + 1 : ℕ) : ZMod q)) * ((k + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by simp,
              Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re, Complex.ofReal_re]
          have hχ1 : ‖χ (((k + 1 : ℕ) : ZMod q))‖ ≤ 1 := χ.norm_le_one _
          have hrp : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.succ_pos k)) (by linarith)
          rw [Real.rpow_neg_one, ← one_div] at hrp
          nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) (-σ)]
      _ ≤ Real.log (q : ℝ) + 1 := by
          -- Harmonic sum ∑_{k=0}^{q-1} 1/(k+1) ≤ 1 + log q
          have hstep : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
            intro k hk
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have h1 := Real.log_le_sub_one_of_pos (div_pos hkpos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))
            rw [Real.log_div hkpos.ne' (by positivity)] at h1
            have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
              field_simp [(by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]; push_cast; ring
            linarith
          have hq1 : 1 ≤ q := by omega
          have hsplit : ∑ k ∈ Finset.range q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
              1 + ∑ k ∈ Finset.Ico 1 q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            have : Finset.range q = insert 0 (Finset.Ico 1 q) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [this, Finset.sum_insert (by simp)]; norm_num
          rw [hsplit]
          have htele : ∑ k ∈ Finset.Ico 1 q, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log (q : ℝ) := by
            have hgen : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Ico 1 m, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log (m : ℝ) := by
              intro m hm; induction m, hm using Nat.le_induction with
              | base => simp
              | succ j hj ih => rw [Finset.sum_Ico_succ_top hj, ih]; ring
            exact hgen q hq1
          have hle := Finset.sum_le_sum (s := Finset.Ico 1 q) fun k hk => hstep k (Finset.mem_Ico.mp hk).1
          linarith
  -- Tail part n ≥ q: telescoping bound ≤ q / (q + 1)^σ ≤ 1
  have htail_bd : ‖∑' n : ℕ, ZFRMod8.charPartialSum χ (n + q + 1) *
      (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ ≤ 1 := by
    have htele_hs : HasSum (fun n : ℕ => ((n + q + 1 : ℕ) : ℝ) ^ (-σ) - ((n + q + 2 : ℕ) : ℝ) ^ (-σ))
        (((q + 1 : ℕ) : ℝ) ^ (-σ)) := by
      have hpart : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (((n + q + 1 : ℕ) : ℝ) ^ (-σ) - ((n + q + 2 : ℕ) : ℝ) ^ (-σ)) =
          ((q + 1 : ℕ) : ℝ) ^ (-σ) - ((N + q + 1 : ℕ) : ℝ) ^ (-σ) := by
        intro N; induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · simp_rw [hpart]
        have ht0 : Tendsto (fun N : ℕ => ((N + q + 1 : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun N : ℕ => ((N + q + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (q + 1))
          exact (tendsto_rpow_neg_atTop (by linarith : 0 < σ)).comp h1
        simpa using tendsto_const_nhds.sub ht0
      · intro n; rw [sub_nonneg]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    have hdom_summ : Summable (fun n : ℕ => (q : ℝ) * (((n + q + 1 : ℕ) : ℝ) ^ (-σ) - ((n + q + 2 : ℕ) : ℝ) ^ (-σ))) :=
      htele_hs.summable.mul_left _
    have hterm_le : ∀ n : ℕ, ‖ZFRMod8.charPartialSum χ (n + q + 1) *
        (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ ≤
        (q : ℝ) * (((n + q + 1 : ℕ) : ℝ) ^ (-σ) - ((n + q + 2 : ℕ) : ℝ) ^ (-σ)) := by
      intro n
      rw [norm_mul]
      have hc1 : ((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((n + q + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [show ((n + q + 1 : ℕ) : ℂ) = (((n + q + 1 : ℕ) : ℝ) : ℂ) by simp,
            ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
      have hc2 : ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((n + q + 2 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [show ((n + q + 2 : ℕ) : ℂ) = (((n + q + 2 : ℕ) : ℝ) : ℂ) by simp,
            ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
      rw [hc1, hc2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)))]
      exact mul_le_mul_of_nonneg_right (hB _) (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)))
    calc ‖∑' n : ℕ, ZFRMod8.charPartialSum χ (n + q + 1) *
            (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))‖
        ≤ ∑' n : ℕ, ‖ZFRMod8.charPartialSum χ (n + q + 1) *
            (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ :=
          norm_tsum_le_tsum_norm (hdom_summ.of_norm_bounded fun n => by simpa [norm_norm] using hterm_le n)
      _ ≤ ∑' n : ℕ, (q : ℝ) * (((n + q + 1 : ℕ) : ℝ) ^ (-σ) - ((n + q + 2 : ℕ) : ℝ) ^ (-σ)) :=
          Summable.tsum_le_tsum hterm_le (hdom_summ.of_norm_bounded fun n => by simpa [norm_norm] using hterm_le n) hdom_summ
      _ = (q : ℝ) * ((q + 1 : ℕ) : ℝ) ^ (-σ) := by rw [tsum_mul_left, htele_hs.tsum_eq]
      _ ≤ (q : ℝ) * ((q + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
          have hq1R : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q + 1)
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1R (by linarith)) hqpos.le
      _ ≤ 1 := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one (by positivity)]; push_cast; linarith
  have hshift_eq : (∑' n : ℕ, ZFRMod8.charPartialSum χ (n + q + 1) *
      (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))) =
      (∑' n : ℕ, ZFRMod8.charPartialSum χ ((n + q) + 1) *
      ((((n + q) + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - (((n + q) + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))) := rfl
  calc ‖(∑ n ∈ Finset.range q, _) + (∑' n : ℕ, _)‖
      ≤ ‖∑ n ∈ Finset.range q, _‖ + ‖∑' n : ℕ, _‖ := norm_add_le _ _
    _ ≤ (Real.log (q : ℝ) + 1) + 1 := by linarith [hfin_bd, htail_bd]
    _ ≤ Real.log (q : ℝ) + 3 := by linarith

lemma LFunction_real_lipschitz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq2 : 2 ≤ q)
    (hχ : χ ≠ 1) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    ‖DirichletCharacter.LFunction χ (σ : ℂ) - DirichletCharacter.LFunction χ 1‖ ≤
      (σ - 1) * (2 * (Real.log (q : ℝ)) ^ 2 + 40) := by
  have hB : ∀ n, ‖ZFRMod8.charPartialSum χ n‖ ≤ (q : ℝ) := norm_charPartialSum_le_mod χ hχ
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hEqσ : DirichletCharacter.LFunction χ (σ : ℂ) = ZFRMod8.LAbel χ (σ : ℂ) :=
    (ZFRMod8.LAbel_eq_LFunction χ hχ hB (Nat.cast_nonneg q) (by simp; linarith)).symm
  have hEq1 : DirichletCharacter.LFunction χ 1 = ZFRMod8.LAbel χ 1 :=
    (ZFRMod8.LAbel_eq_LFunction χ hχ hB (Nat.cast_nonneg q) (by simp)).symm
  rw [hEqσ, hEq1]; unfold ZFRMod8.LAbel
  have hsσ := ZFRMod8.LAbel_summable χ hB (Nat.cast_nonneg q) (s := (σ : ℂ)) (by simp; linarith)
  have hs1 := ZFRMod8.LAbel_summable χ hB (Nat.cast_nonneg q) (s := (1 : ℂ)) (by simp)
  rw [← hsσ.sum_add_tsum_nat_add q, ← hs1.sum_add_tsum_nat_add q]
  -- Bound finite difference (k = 1..q) and tail difference (n ≥ q)
  have hSq0 : ZFRMod8.charPartialSum χ q = 0 := by
    unfold ZFRMod8.charPartialSum
    have hbij : ∑ k ∈ Finset.range q, χ (((k + 1 : ℕ) : ZMod q)) = ∑ a : ZMod q, χ a := by
      refine Finset.sum_bij (fun k _ => ((k + 1 : ℕ) : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 : (k₁ : ZMod q) = (k₂ : ZMod q) := add_right_cancel (b := (1 : ZMod q)) (by simpa [Nat.cast_add] using heq)
        have h2 := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₁),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₂)] at h2
      · intro a _
        let k := (a - 1).val
        refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        dsimp only [k]; simp
    rw [hbij]; exact MulChar.sum_eq_zero_of_ne_one hχ
  have hfin_sbp : ∀ s : ℂ,
      ∑ n ∈ Finset.range q, ZFRMod8.charPartialSum χ (n + 1) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
      ∑ k ∈ Finset.range q, χ (((k + 1 : ℕ) : ZMod q)) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by
    intro s
    have hrec : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ZFRMod8.charPartialSum χ (n + 1) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
        (∑ k ∈ Finset.range N, χ (((k + 1 : ℕ) : ZMod q)) * ((k + 1 : ℕ) : ℂ) ^ (-s)) -
        ZFRMod8.charPartialSum χ N * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
      intro N; induction N with
      | zero => simp [ZFRMod8.charPartialSum]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hS : ZFRMod8.charPartialSum χ (k + 1) =
            ZFRMod8.charPartialSum χ k + χ (((k + 1 : ℕ) : ZMod q)) := by
          unfold ZFRMod8.charPartialSum; rw [Finset.sum_range_succ]
        rw [hS]; ring
    rw [hrec q, hSq0, zero_mul, sub_zero]
  have hfin_diff : ‖(∑ n ∈ Finset.range q, ZFRMod8.charPartialSum χ (n + 1) *
        (((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))) -
      (∑ n ∈ Finset.range q, ZFRMod8.charPartialSum χ (n + 1) *
        (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))))‖ ≤
      (σ - 1) * (Real.log (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
    rw [hfin_sbp (σ : ℂ), hfin_sbp 1, ← Finset.sum_sub_distrib]
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hharm : ∑ k ∈ Finset.range q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) + 1 := by
      have hstep : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        intro k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hkpos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))
        rw [Real.log_div hkpos.ne' (by positivity)] at h1
        have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          field_simp [(by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]; push_cast; ring
        linarith
      have hsplit : ∑ k ∈ Finset.range q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
          1 + ∑ k ∈ Finset.Ico 1 q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        have : Finset.range q = insert 0 (Finset.Ico 1 q) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [this, Finset.sum_insert (by simp)]; norm_num
      rw [hsplit]
      have htele : ∑ k ∈ Finset.Ico 1 q, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log (q : ℝ) := by
        have hgen : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Ico 1 m, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log (m : ℝ) := by
          intro m hm; induction m, hm using Nat.le_induction with
          | base => simp
          | succ j hj ih => rw [Finset.sum_Ico_succ_top hj, ih]; ring
        exact hgen q (by omega)
      linarith [Finset.sum_le_sum (s := Finset.Ico 1 q) fun k hk => hstep k (Finset.mem_Ico.mp hk).1]
    calc ‖∑ k ∈ Finset.range q, (χ (((k + 1 : ℕ) : ZMod q)) * ((k + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) -
            χ (((k + 1 : ℕ) : ZMod q)) * ((k + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)))‖
        ≤ ∑ k ∈ Finset.range q, ‖χ (((k + 1 : ℕ) : ZMod q)) * (((k + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring_nf))
      _ ≤ ∑ k ∈ Finset.range q, ((σ - 1) * Real.log (q : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul]
          have hχ1 : ‖χ (((k + 1 : ℕ) : ZMod q))‖ ≤ 1 := χ.norm_le_one _
          have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
          have hkq : ((k + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
          have hc : ((k + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) =
              ((((k + 1 : ℕ) : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) := by
            have h1 : ((k + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((k + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
              rw [show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by simp, ← Complex.ofReal_neg, Complex.ofReal_cpow hkpos.le]
            have h2 : ((k + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) = ((((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) := by
              rw [show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by simp, ← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_cpow hkpos.le]
            rw [h1, h2, ← Complex.ofReal_sub]
          rw [hc, Complex.norm_real, Real.norm_eq_abs]
          have hsub_le : |((k + 1 : ℕ) : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))| ≤
              (σ - 1) * Real.log (q : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := by
            have hle : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
            rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
            have hfac : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-σ) =
                (1 / ((k + 1 : ℕ) : ℝ)) * (1 - Real.exp (-(σ - 1) * Real.log ((k + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_neg_one, ← one_div, Real.rpow_def_of_pos hkpos]
              have h1 : Real.exp (Real.log ((k + 1 : ℕ) : ℝ) * -σ) =
                  (1 / ((k + 1 : ℕ) : ℝ)) * Real.exp (-(σ - 1) * Real.log ((k + 1 : ℕ) : ℝ)) := by
                have hinv : (1 / ((k + 1 : ℕ) : ℝ)) = Real.exp (-Real.log ((k + 1 : ℕ) : ℝ)) := by
                  rw [Real.exp_neg, Real.exp_log hkpos, one_div]
                rw [hinv, ← Real.exp_add]; congr 1; ring
              rw [h1]; ring
            rw [hfac]
            have hexp : 1 - Real.exp (-(σ - 1) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
                (σ - 1) * Real.log ((k + 1 : ℕ) : ℝ) := by
              linarith [Real.add_one_le_exp (-(σ - 1) * Real.log ((k + 1 : ℕ) : ℝ))]
            have hlog_le : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hkpos hkq
            have hmul : (σ - 1) * Real.log ((k + 1 : ℕ) : ℝ) ≤ (σ - 1) * Real.log (q : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le (by linarith)
            calc (1 / ((k + 1 : ℕ) : ℝ)) * (1 - Real.exp (-(σ - 1) * Real.log ((k + 1 : ℕ) : ℝ)))
                ≤ (1 / ((k + 1 : ℕ) : ℝ)) * ((σ - 1) * Real.log (q : ℝ)) := by gcongr; linarith
              _ = (σ - 1) * Real.log (q : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := by ring
          calc ‖χ (((k + 1 : ℕ) : ZMod q))‖ * |((k + 1 : ℕ) : ℝ) ^ (-σ) - ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))|
              ≤ 1 * ((σ - 1) * Real.log (q : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) := by gcongr
            _ = (σ - 1) * Real.log (q : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := by ring
      _ = ((σ - 1) * Real.log (q : ℝ)) * ∑ k ∈ Finset.range q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((σ - 1) * Real.log (q : ℝ)) * (Real.log (q : ℝ) + 1) := by gcongr
      _ = (σ - 1) * (Real.log (q : ℝ) * (Real.log (q : ℝ) + 1)) := by ring
  -- Bound tail difference n ≥ q via MVT on t ↦ t^(-σ) - t^(-1) and telescoping -(2 + log t) / t
  have htail_diff : ‖(∑' n : ℕ, ZFRMod8.charPartialSum χ (n + q + 1) *
        (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))) -
      (∑' n : ℕ, ZFRMod8.charPartialSum χ (n + q + 1) *
        (((n + q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))))‖ ≤
      (σ - 1) * (8 * Real.log (q : ℝ) + 16) := by
    have htsσ : Summable (fun n : ℕ => ZFRMod8.charPartialSum χ (n + q + 1) *
        (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))) :=
      hsσ.comp_injective (add_left_injective q)
    have hts1 : Summable (fun n : ℕ => ZFRMod8.charPartialSum χ (n + q + 1) *
        (((n + q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))) :=
      hs1.comp_injective (add_left_injective q)
    rw [← htsσ.tsum_sub hts1]
    -- MVT bound for each n: |((n+q+1)^(-σ) - (n+q+2)^(-σ)) - ((n+q+1)^(-1) - (n+q+2)^(-1))|
    -- ≤ (σ - 1) * 4 * ((2 + log (n+q+1))/(n+q+1) - (2 + log (n+q+2))/(n+q+2))
    have htele_step : ∀ m : ℕ, 1 ≤ m →
        (1 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m : ℝ) ^ 2) ≤
          4 * ((2 + Real.log (m : ℝ)) / (m : ℝ) - (2 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
        rw [← Real.log_div hm1pos.ne' hmpos.ne']
        have := Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
        have hsub : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hmpos.ne']; push_cast; ring
        linarith
      have hF : (2 + Real.log (m : ℝ)) / (m : ℝ) - (2 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) =
          (2 + Real.log (m : ℝ) - (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        field_simp [hmpos.ne', hm1pos.ne']; push_cast; ring
      rw [hF]
      have hnum : 1 + Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * (2 + Real.log (m : ℝ) - (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) := by
        have hm_mul : (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤ 1 := by
          calc (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))
              ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_step hmpos.le
            _ = 1 := by field_simp [hmpos.ne']
        have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) + 1 := by
          have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 hmpos.le
          linarith
        have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
        linarith
      have hden : ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) ^ 2 := by
        push_cast; nlinarith
      rw [div_le_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (mul_pos hmpos hm1pos)]
      have hnum_nn : 0 ≤ 2 + Real.log (m : ℝ) - (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
        have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
        linarith
      calc (1 + Real.log ((m + 1 : ℕ) : ℝ)) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
          ≤ (2 * (2 + Real.log (m : ℝ) - (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)))) * (2 * (m : ℝ) ^ 2) :=
            mul_le_mul hnum hden (mul_pos hmpos hm1pos).le (by linarith)
        _ = 4 * (2 + Real.log (m : ℝ) - (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) * (m : ℝ) ^ 2 := by ring
    have hmvt : ∀ m : ℕ, 1 ≤ m →
        |(((m : ℝ) ^ (-σ) - ((m + 1 : ℕ) : ℝ) ^ (-σ)) - ((m : ℝ) ^ (-(1 : ℝ)) - ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))))| ≤
          (σ - 1) * ((1 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m : ℝ) ^ 2)) := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      let h : ℝ → ℝ := fun t => t ^ (-σ) - t ^ (-(1 : ℝ))
      have hd : ∀ t ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          HasDerivAt h ((-σ) * t ^ (-σ - 1) - (-(1 : ℝ)) * t ^ (-(1 : ℝ) - 1)) t := by
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le hmpos ht.1
        exact (Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).sub (Real.hasDerivAt_rpow_const (Or.inl htpos.ne'))
      have hbd : ∀ t ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          ‖(-σ) * t ^ (-σ - 1) - (-(1 : ℝ)) * t ^ (-(1 : ℝ) - 1)‖ ≤
            (σ - 1) * ((1 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m : ℝ) ^ 2)) := by
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le hmpos ht.1
        have ht1 : 1 ≤ t := le_trans hm1 ht.1
        have hrew : (-σ) * t ^ (-σ - 1) - (-(1 : ℝ)) * t ^ (-(1 : ℝ) - 1) =
            (t ^ (-(2 : ℝ))) * (1 - t ^ (-(σ - 1))) - (σ - 1) * t ^ (-σ - 1) := by
          have h1 : t ^ (-σ - 1) = t ^ (-(2 : ℝ)) * t ^ (-(σ - 1)) := by
            rw [← Real.rpow_add htpos]; congr 1; ring
          have h2 : t ^ (-(1 : ℝ) - 1) = t ^ (-(2 : ℝ)) := by congr 1; ring
          rw [h2, h1]; ring
        rw [Real.norm_eq_abs, hrew]
        have hpow_le : t ^ (-(2 : ℝ)) ≤ 1 / (m : ℝ) ^ 2 := by
          rw [show (1 : ℝ) / (m : ℝ) ^ 2 = (m : ℝ) ^ (-(2 : ℝ)) by rw [Real.rpow_neg hmpos.le, Real.rpow_two, one_div]]
          exact Real.rpow_le_rpow_of_nonpos hmpos ht.1 (by norm_num)
        have hpow2_le : t ^ (-σ - 1) ≤ 1 / (m : ℝ) ^ 2 := by
          have hle : t ^ (-σ - 1) ≤ t ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
          exact hle.trans hpow_le
        have h1sub : 0 ≤ 1 - t ^ (-(σ - 1)) := by
          rw [sub_nonneg]; exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
        have h1sub_le : 1 - t ^ (-(σ - 1)) ≤ (σ - 1) * Real.log ((m + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_def_of_pos htpos]
          have h1 := Real.add_one_le_exp (Real.log t * -(σ - 1))
          have hlog_le : Real.log t ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_le_log htpos ht.2
          have hmul : (σ - 1) * Real.log t ≤ (σ - 1) * Real.log ((m + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le (by linarith)
          linarith
        calc |t ^ (-(2 : ℝ)) * (1 - t ^ (-(σ - 1))) - (σ - 1) * t ^ (-σ - 1)|
            ≤ |t ^ (-(2 : ℝ)) * (1 - t ^ (-(σ - 1)))| + |(σ - 1) * t ^ (-σ - 1)| := abs_sub _ _
          _ = t ^ (-(2 : ℝ)) * (1 - t ^ (-(σ - 1))) + (σ - 1) * t ^ (-σ - 1) := by
              rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _) h1sub),
                  abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg htpos.le _))]
          _ ≤ (1 / (m : ℝ) ^ 2) * ((σ - 1) * Real.log ((m + 1 : ℕ) : ℝ)) + (σ - 1) * (1 / (m : ℝ) ^ 2) := by
              gcongr
          _ = (σ - 1) * ((1 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m : ℝ) ^ 2)) := by ring
      have hconv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h)
        (f' := fun t => (-σ) * t ^ (-σ - 1) - (-(1 : ℝ)) * t ^ (-(1 : ℝ) - 1))
        (C := (σ - 1) * ((1 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m : ℝ) ^ 2)))
        (fun t ht => (hd t ht).hasDerivWithinAt) hbd (convex_Icc _ _)
        (Set.left_mem_Icc.mpr (by push_cast; linarith)) (Set.right_mem_Icc.mpr (by push_cast; linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring,
          abs_one, mul_one] at hconv
      have hrew_h : h ((m + 1 : ℕ) : ℝ) - h (m : ℝ) =
          -(((m : ℝ) ^ (-σ) - ((m + 1 : ℕ) : ℝ) ^ (-σ)) - ((m : ℝ) ^ (-(1 : ℝ)) - ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
        dsimp only [h]; ring
      rw [hrew_h, abs_neg] at hconv
      exact hconv
    -- Telescoping sum of (2 + log (n+q+1))/(n+q+1) - (2 + log (n+q+2))/(n+q+2)
    have htele_hs : HasSum (fun n : ℕ =>
        (2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
        (2 + Real.log ((n + q + 2 : ℕ) : ℝ)) / ((n + q + 2 : ℕ) : ℝ))
        ((2 + Real.log ((q + 1 : ℕ) : ℝ)) / ((q + 1 : ℕ) : ℝ)) := by
      have hpart : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, ((2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
            (2 + Real.log ((n + q + 2 : ℕ) : ℝ)) / ((n + q + 2 : ℕ) : ℝ)) =
          (2 + Real.log ((q + 1 : ℕ) : ℝ)) / ((q + 1 : ℕ) : ℝ) -
          (2 + Real.log ((N + q + 1 : ℕ) : ℝ)) / ((N + q + 1 : ℕ) : ℝ) := by
        intro N; induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · simp_rw [hpart]
        have ht0 : Tendsto (fun N : ℕ => (2 + Real.log ((N + q + 1 : ℕ) : ℝ)) / ((N + q + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have hnat : Tendsto (fun N : ℕ => ((N + q + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (q + 1))
          have h1 : Tendsto (fun t : ℝ => (2 : ℝ) / t) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h2 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have hsum := (h1.add h2).comp hnat
          rw [add_zero] at hsum
          exact hsum.congr fun N => by dsimp; ring
        simpa using tendsto_const_nhds.sub ht0
      · intro n
        have hstep := htele_step (n + q + 1) (by omega)
        have hnn : 0 ≤ (1 + Real.log ((n + q + 1 + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) ^ 2 := by
          have : 0 ≤ Real.log ((n + q + 1 + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + q + 2))
          positivity
        linarith
    set C0 : ℝ := 4 * (q : ℝ) * (σ - 1)
    have hdom_summ : Summable (fun n : ℕ =>
        C0 * ((2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
              (2 + Real.log ((n + q + 2 : ℕ) : ℝ)) / ((n + q + 2 : ℕ) : ℝ))) :=
      htele_hs.summable.mul_left C0
    have hterm_le : ∀ n : ℕ,
        ‖ZFRMod8.charPartialSum χ (n + q + 1) * (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ))) -
         ZFRMod8.charPartialSum χ (n + q + 1) * (((n + q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ ≤
        C0 * ((2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
              (2 + Real.log ((n + q + 2 : ℕ) : ℝ)) / ((n + q + 2 : ℕ) : ℝ)) := by
      intro n
      rw [← mul_sub, norm_mul]
      have hcast_diff :
          ((((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ))) -
           (((n + q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))) =
          ((((((n + q + 1 : ℕ) : ℝ) ^ (-σ) - ((n + q + 2 : ℕ) : ℝ) ^ (-σ)) -
             (((n + q + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) - ((n + q + 2 : ℕ) : ℝ) ^ (-(1 : ℝ)))) : ℝ) : ℂ) := by
        have h1 : ((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((n + q + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
          rw [show ((n + q + 1 : ℕ) : ℂ) = (((n + q + 1 : ℕ) : ℝ) : ℂ) by simp, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
        have h2 : ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((n + q + 2 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
          rw [show ((n + q + 2 : ℕ) : ℂ) = (((n + q + 2 : ℕ) : ℝ) : ℂ) by simp, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
        have h3 : ((n + q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) = ((((n + q + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) := by
          rw [show ((n + q + 1 : ℕ) : ℂ) = (((n + q + 1 : ℕ) : ℝ) : ℂ) by simp, ← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
        have h4 : ((n + q + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)) = ((((n + q + 2 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) := by
          rw [show ((n + q + 2 : ℕ) : ℂ) = (((n + q + 2 : ℕ) : ℝ) : ℂ) by simp, ← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
        rw [h1, h2, h3, h4]; push_cast; ring
      rw [hcast_diff, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hmvt (n + q + 1) (by omega)
      have h2 := htele_step (n + q + 1) (by omega)
      have h3 : |((((n + q + 1 : ℕ) : ℝ) ^ (-σ) - ((n + q + 2 : ℕ) : ℝ) ^ (-σ)) -
          (((n + q + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) - ((n + q + 2 : ℕ) : ℝ) ^ (-(1 : ℝ))))| ≤
          4 * (σ - 1) * ((2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
            (2 + Real.log ((n + q + 2 : ℕ) : ℝ)) / ((n + q + 2 : ℕ) : ℝ)) := by
        calc _ ≤ (σ - 1) * ((1 + Real.log ((n + q + 1 + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) ^ 2) := h1
          _ ≤ (σ - 1) * (4 * ((2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
              (2 + Real.log ((n + q + 1 + 1 : ℕ) : ℝ)) / ((n + q + 1 + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = 4 * (σ - 1) * ((2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
              (2 + Real.log ((n + q + 2 : ℕ) : ℝ)) / ((n + q + 2 : ℕ) : ℝ)) := by ring
      calc ‖ZFRMod8.charPartialSum χ (n + q + 1)‖ * _
          ≤ (q : ℝ) * (4 * (σ - 1) * ((2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
              (2 + Real.log ((n + q + 2 : ℕ) : ℝ)) / ((n + q + 2 : ℕ) : ℝ))) :=
            mul_le_mul (hB _) h3 (abs_nonneg _) hqpos.le
        _ = C0 * ((2 + Real.log ((n + q + 1 : ℕ) : ℝ)) / ((n + q + 1 : ℕ) : ℝ) -
              (2 + Real.log ((n + q + 2 : ℕ) : ℝ)) / ((n + q + 2 : ℕ) : ℝ)) := by dsimp only [C0]; ring
    calc ‖∑' n : ℕ, _‖
        ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm (hdom_summ.of_norm_bounded fun n => by simpa [norm_norm] using hterm_le n)
      _ ≤ ∑' n : ℕ, C0 * _ := Summable.tsum_le_tsum hterm_le (hdom_summ.of_norm_bounded fun n => by simpa [norm_norm] using hterm_le n) hdom_summ
      _ = C0 * ((2 + Real.log ((q + 1 : ℕ) : ℝ)) / ((q + 1 : ℕ) : ℝ)) := by rw [tsum_mul_left, htele_hs.tsum_eq]
      _ ≤ (σ - 1) * (8 * Real.log (q : ℝ) + 16) := by
          dsimp only [C0]
          have hqdiv : (q : ℝ) / ((q + 1 : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; push_cast; linarith
          have hlogq1 : Real.log ((q + 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) + 1 := by
            have : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by push_cast; linarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq2]
            calc Real.log ((q + 1 : ℕ) : ℝ) ≤ Real.log (2 * (q : ℝ)) := Real.log_le_log (by positivity) this
              _ = Real.log 2 + Real.log (q : ℝ) := Real.log_mul (by norm_num) hqpos.ne'
              _ ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ = Real.log (q : ℝ) + 1 := by ring
          have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
          have h1 : 4 * (q : ℝ) * (σ - 1) * ((2 + Real.log ((q + 1 : ℕ) : ℝ)) / ((q + 1 : ℕ) : ℝ)) =
              4 * (σ - 1) * (((q : ℝ) / ((q + 1 : ℕ) : ℝ)) * (2 + Real.log ((q + 1 : ℕ) : ℝ))) := by ring
          rw [h1]
          have h2_nn : 0 ≤ 2 + Real.log ((q + 1 : ℕ) : ℝ) := by
            have : (0 : ℝ) ≤ Real.log ((q + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q + 1))
            linarith
          have h2 : ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) * (2 + Real.log ((q + 1 : ℕ) : ℝ)) ≤ 1 * (3 + Real.log (q : ℝ)) :=
            mul_le_mul hqdiv (by linarith) h2_nn zero_le_one
          nlinarith
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  set Fσ : ℂ := ∑ n ∈ Finset.range q, ZFRMod8.charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))
  set Tσ : ℂ := ∑' n : ℕ, ZFRMod8.charPartialSum χ (n + q + 1) * (((n + q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(σ : ℂ)))
  set F1 : ℂ := ∑ n ∈ Finset.range q, ZFRMod8.charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))
  set T1 : ℂ := ∑' n : ℕ, ZFRMod8.charPartialSum χ (n + q + 1) * (((n + q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + q + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))
  change ‖(Fσ + Tσ) - (F1 + T1)‖ ≤ _
  have hcomb : (Fσ + Tσ) - (F1 + T1) = (Fσ - F1) + (Tσ - T1) := by ring
  rw [hcomb]
  calc ‖(Fσ - F1) + (Tσ - T1)‖
      ≤ ‖Fσ - F1‖ + ‖Tσ - T1‖ := norm_add_le _ _
    _ ≤ (σ - 1) * (Real.log (q : ℝ) * (Real.log (q : ℝ) + 1)) + (σ - 1) * (8 * Real.log (q : ℝ) + 16) := by
        linarith [hfin_diff, htail_diff]
    _ ≤ (σ - 1) * (2 * (Real.log (q : ℝ)) ^ 2 + 40) := by
        have hquad : 9 * Real.log (q : ℝ) ≤ (Real.log (q : ℝ)) ^ 2 + 24 := by
          nlinarith [sq_nonneg (Real.log (q : ℝ) - 9 / 2)]
        have hσ0 : 0 ≤ σ - 1 := by linarith
        nlinarith only [hquad, hσ0]

end E1081H2PartA

open scoped Classical ComplexConjugate

namespace E1081H2PartB

open Complex Real Filter Finset Topology Metric Set MeromorphicOn

private lemma hasDerivAt_inv_canonicalFactor_at {R : ℝ} (hR : 0 < R) {u w : ℂ}
    (hwu : w ≠ u) (hden0 : (R : ℂ) ^ 2 - conj u * w ≠ 0) :
    HasDerivAt (fun z => (Complex.canonicalFactor R u z)⁻¹)
      ((Complex.canonicalFactor R u w)⁻¹ *
        (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w))) w := by
  have heq : (fun z => (Complex.canonicalFactor R u z)⁻¹) =ᶠ[𝓝 w]
      (fun z => (R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj u * z)) := by
    filter_upwards with z
    rw [Complex.canonicalFactor_apply, inv_div]
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - u)) (R : ℂ) w := by
    have h1 : HasDerivAt (fun z : ℂ => z - u) 1 w := (hasDerivAt_id w).sub_const u
    simpa using h1.const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - conj u * z) (-conj u) w := by
    have h1 : HasDerivAt (fun z : ℂ => conj u * z) (conj u) w := by
      simpa using (hasDerivAt_id w).const_mul (conj u)
    exact h1.const_sub ((R : ℂ) ^ 2)
  have hdiv := hnum.div hden hden0
  have hwu' : w - u ≠ 0 := sub_ne_zero.mpr hwu
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hval : ((R : ℂ) * ((R : ℂ) ^ 2 - conj u * w) - (R : ℂ) * (w - u) * -conj u) /
      ((R : ℂ) ^ 2 - conj u * w) ^ 2 =
      (Complex.canonicalFactor R u w)⁻¹ *
        (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w)) := by
    rw [Complex.canonicalFactor_apply, inv_div]
    field_simp [hR0, hwu', hden0]
    ring
  rw [hval] at hdiv
  exact hdiv.congr_of_eventuallyEq heq

private lemma hasDerivAt_finset_prod_logDeriv {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (φ : ι → ℂ → ℂ) (d : ι → ℂ) (z : ℂ)
    (hφ : ∀ i ∈ s, HasDerivAt (φ i) (φ i z * d i) z) :
    HasDerivAt (fun w => ∏ i ∈ s, φ i w) ((∏ i ∈ s, φ i z) * ∑ i ∈ s, d i) z := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s has ih =>
    have ha := hφ a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi))
    have hmul := ha.mul hs
    have heq : (fun w => ∏ i ∈ insert a s, φ i w) = (fun w => φ a w * ∏ i ∈ s, φ i w) := by
      ext w; exact Finset.prod_insert has
    rw [heq, Finset.prod_insert has, Finset.sum_insert has]
    have hring : φ a z * d a * (∏ i ∈ s, φ i z) + φ a z * ((∏ i ∈ s, φ i z) * ∑ i ∈ s, d i) =
        φ a z * (∏ i ∈ s, φ i z) * (d a + ∑ i ∈ s, d i) := by ring
    rwa [hring] at hmul

lemma landau_blaschke_decomp {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hfc : f c ≠ 0)
    (hbd : ∀ z ∈ closedBall c R, ‖f z / f c‖ ≤ M) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ u ∈ S, u ∈ ball 0 R ∧ u ≠ 0 ∧ 1 ≤ m u ∧ f (c + u) = 0) ∧
      (∀ ρ ∈ ball c R, f ρ = 0 → ρ - c ∈ S) ∧
      (∑ u ∈ S, (m u : ℝ) * Real.log (R / ‖u‖) ≤ Real.log M) ∧
      (∀ w ∈ closedBall (0 : ℂ) (R / 4), w ∉ S →
        f (c + w) ≠ 0 ∧
        ‖deriv f (c + w) / f (c + w) -
          ∑ u ∈ S, (m u : ℂ) * (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w))‖ ≤
          12 * Real.log M / R) := by
  let h : ℂ → ℂ := fun w => f (c + w) / f c
  have hh_an : AnalyticOnNhd ℂ h (closedBall 0 R) := by
    intro w hw
    have hcw : c + w ∈ closedBall c R := by simpa [mem_closedBall_iff_norm] using hw
    exact ((hf (c + w) hcw).comp (analyticAt_const.add analyticAt_id)).div analyticAt_const hfc
  have hh0 : h 0 = 1 := by simp [h, div_self hfc]
  have hh_mer : MeromorphicOn h (closedBall 0 R) := hh_an.meromorphicOn
  have hh_ord_ne_top : ∀ u : closedBall (0 : ℂ) R, meromorphicOrderAt h u ≠ ⊤ := by
    intro ⟨u, hu⟩ htop
    have hconn : IsPreconnected (closedBall (0 : ℂ) R) := (convex_closedBall (0 : ℂ) R).isPreconnected
    have hev_ne : h =ᶠ[𝓝[≠] u] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hhu0 : h u = 0 := by
      have ht1 : Tendsto h (𝓝[≠] u) (𝓝 (h u)) := (hh_an u hu).continuousAt.continuousWithinAt.tendsto
      have ht2 : Tendsto (0 : ℂ → ℂ) (𝓝[≠] u) (𝓝 (0 : ℂ)) := tendsto_const_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' hev_ne.symm)
    have hev0 : h =ᶠ[𝓝 u] 0 := by
      have hev' : ∀ᶠ x in 𝓝[≠] u, h x = 0 := hev_ne
      rw [eventually_nhdsWithin_iff] at hev'
      filter_upwards [hev'] with x hx
      by_cases hxu : x = u
      · subst hxu; exact hhu0
      · exact hx hxu
    have hzero_on := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hu hev0
    have h0_eq : h 0 = 0 := hzero_on (mem_closedBall_self hR.le)
    rw [hh0] at h0_eq
    exact one_ne_zero h0_eq
  obtain ⟨g, D⟩ := hh_mer.exists_canonicalDecomp hh_ord_ne_top
  have hdiv_g_nn : 0 ≤ divisor g (closedBall 0 R) := by
    intro x
    rw [D.divisor_eq_divisor hR]
    exact (hh_an.mono sphere_subset_closedBall).divisor_nonneg x
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 R) :=
    D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd.mp hdiv_g_nn
  have hfin : (divisor h (ball 0 R)).support.Finite := hh_mer.divisor_ball_support_finite
  set S : Finset ℂ := hfin.toFinset with hS_def
  let m : ℂ → ℕ := fun u => (divisor h (ball 0 R) u).toNat
  have hS_mem : ∀ u ∈ S, u ∈ ball 0 R ∧ 0 < divisor h (ball 0 R) u := by
    intro u hu
    have hsupp : u ∈ (divisor h (ball 0 R)).support := hfin.mem_toFinset.mp hu
    have hne0 : divisor h (ball 0 R) u ≠ 0 := Function.mem_support.mp hsupp
    have hu_ball : u ∈ ball 0 R := by
      by_contra hnot
      exact hne0 ((divisor h (ball 0 R)).apply_eq_zero_of_notMem hnot)
    have hnn : 0 ≤ divisor h (ball 0 R) u :=
      (hh_an.mono ball_subset_closedBall).divisor_nonneg u
    exact ⟨hu_ball, lt_of_le_of_ne hnn (Ne.symm hne0)⟩
  have h0_not_mem_S : (0 : ℂ) ∉ S := by
    intro hmem
    have hpos := (hS_mem 0 hmem).2
    have hord0 : meromorphicOrderAt h 0 = 0 := by
      rw [(hh_an 0 (mem_closedBall_self hR.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff]
      simp [hh0]
    have hdiv0 : divisor h (ball 0 R) 0 = 0 := by
      rw [divisor_apply (hh_mer.mono_set ball_subset_closedBall) (mem_ball_self hR), hord0]
      simp
    omega
  let P : ℂ → ℂ := fun z => ∏ u ∈ S, (Complex.canonicalFactor R u z)⁻¹ ^ m u
  have hP_an : ∀ z ∈ closedBall 0 R, z ∉ S → AnalyticAt ℂ P z := by
    intro z hz hzS
    have hprod_an : ∀ (T : Finset ℂ), (∀ u ∈ T, u ∈ ball 0 R ∧ z ≠ u) →
        AnalyticAt ℂ (fun w => ∏ u ∈ T, (Complex.canonicalFactor R u w)⁻¹ ^ m u) z := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simpa using analyticAt_const
      | @insert a T haT ih =>
        intro hT
        have ha_info := hT a (Finset.mem_insert_self a T)
        have hcf_an : AnalyticAt ℂ (Complex.canonicalFactor R a) z :=
          Complex.analyticOnNhd_canonicalFactor R a z ha_info.2
        have hcf_ne : Complex.canonicalFactor R a z ≠ 0 :=
          Complex.canonicalFactor_ne_zero ha_info.1 hz ha_info.2
        have h1 : AnalyticAt ℂ (fun w => (Complex.canonicalFactor R a w)⁻¹ ^ m a) z :=
          (hcf_an.inv hcf_ne).pow _
        have h2 := ih (fun u hu => hT u (Finset.mem_insert_of_mem hu))
        have heq : (fun w => ∏ u ∈ insert a T, (Complex.canonicalFactor R u w)⁻¹ ^ m u) =
            (fun w => ((Complex.canonicalFactor R a w)⁻¹ ^ m a) *
              ∏ u ∈ T, (Complex.canonicalFactor R u w)⁻¹ ^ m u) := by
          ext w; exact Finset.prod_insert haT
        rw [heq]; exact h1.mul h2
    exact hprod_an S fun u hu => ⟨(hS_mem u hu).1, fun heq => hzS (heq ▸ hu)⟩
  have heq_pt : ∀ z ∈ closedBall 0 R, z ∉ S → h z = P z * g z := by
    intro z hz hzS
    have hEv : h =ᶠ[𝓝[≠] z] (fun w => P w * g w) := by
      have h1 : h =ᶠ[codiscreteWithin (closedBall 0 R)] (fun w => P w * g w) := by
        have hfp : (∏ᶠ u, (Complex.canonicalFactor R u) ^ (-divisor h (ball 0 R) u)) = P := by
          have hsub_fn : (Function.mulSupport fun u =>
              (Complex.canonicalFactor R u) ^ (-divisor h (ball 0 R) u)) ⊆ (S : Set ℂ) := by
            intro u hu
            by_contra huS
            have hzero : divisor h (ball 0 R) u = 0 := by
              by_contra hne
              exact huS (hfin.mem_toFinset.mpr (Function.mem_support.mpr hne))
            simp [Function.mem_mulSupport, hzero] at hu
          ext w
          rw [finprod_eq_prod_of_mulSupport_subset _ hsub_fn, Finset.prod_apply]
          refine Finset.prod_congr rfl fun u hu => ?_
          have hpos := (hS_mem u hu).2
          have hnat : ((m u : ℕ) : ℤ) = divisor h (ball 0 R) u := Int.toNat_of_nonneg hpos.le
          conv_lhs => rw [← hnat, zpow_neg, zpow_natCast]
          simp only [Pi.inv_apply, Pi.pow_apply, ← inv_pow]
        filter_upwards [D.eventuallyEq] with w hw
        rw [Pi.smul_apply', smul_eq_mul, hfp] at hw
        exact hw
      refine MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        (U := closedBall 0 R) (hh_mer z hz)
        ((hP_an z hz hzS).meromorphicAt.mul (hg_an z hz).meromorphicAt) hz ?_ h1
      rw [← closure_ball 0 hR.ne']
      exact isOpen_ball.perfect_closure.2
    have ht1 : Tendsto h (𝓝[≠] z) (𝓝 (h z)) :=
      (hh_an z hz).continuousAt.continuousWithinAt.tendsto
    have ht2 : Tendsto (fun w => P w * g w) (𝓝[≠] z) (𝓝 (P z * g z)) :=
      ((hP_an z hz hzS).continuousAt.mul (hg_an z hz).continuousAt).continuousWithinAt.tendsto
    exact tendsto_nhds_unique ht1 (ht2.congr' hEv.symm)
  have hg_sph : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ M := by
    intro z hz
    have hzS : z ∉ S := fun hm => by
      have h1 := mem_ball_zero_iff.mp (hS_mem z hm).1
      rw [mem_sphere_zero_iff_norm] at hz; linarith
    have heq := heq_pt z (sphere_subset_closedBall hz) hzS
    have hP_norm : ‖P z‖ = 1 := by
      simp only [P, norm_prod, norm_pow, norm_inv]
      refine Finset.prod_eq_one fun u hu => ?_
      rw [Complex.norm_canonicalFactor_eval_circle_eq_one (hS_mem u hu).1 hz]; simp
    have hhz : ‖h z‖ ≤ M := hbd (c + z) (by simpa [mem_closedBall_iff_norm] using sphere_subset_closedBall hz)
    rw [heq, norm_mul, hP_norm, one_mul] at hhz; exact hhz
  have hg_cl_le : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ M := by
    have hdc : DiffContOnCl ℂ g (ball 0 R) :=
      ((hg_an.differentiableOn).mono closure_ball_subset_closedBall).diffContOnCl
    have hfr : ∀ z ∈ frontier (ball (0 : ℂ) R), ‖g z‖ ≤ M := fun z hz =>
      hg_sph z (frontier_ball_subset_sphere hz)
    intro z hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfr
      (by rwa [closure_ball 0 hR.ne'])
  have hP0_norm : ‖P 0‖ = ∏ u ∈ S, (‖u‖ / R) ^ m u := by
    simp only [P, norm_prod, norm_pow, norm_inv]
    refine Finset.prod_congr rfl fun u hu => ?_
    congr 1
    rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, inv_div]
    field_simp [hR.ne']
  have hP0_mul_g0 : ‖P 0‖ * ‖g 0‖ = 1 := by
    have heq0 := heq_pt 0 (mem_closedBall_self hR.le) h0_not_mem_S
    rw [hh0] at heq0
    have := congrArg norm heq0
    simpa [norm_mul] using this.symm
  have hg0_ge : 1 ≤ ‖g 0‖ := by
    have hP0_le : ‖P 0‖ ≤ 1 := by
      rw [hP0_norm]
      refine Finset.prod_le_one (fun _ _ => by positivity) fun u hu => ?_
      have hu_lt : ‖u‖ < R := mem_ball_zero_iff.mp (hS_mem u hu).1
      exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr hu_lt.le)
    nlinarith [norm_nonneg (g 0), norm_nonneg (P 0)]
  -- Jensen inequality: ∑ m u * log(R / ‖u‖) ≤ log M
  have hjensen : ∑ u ∈ S, (m u : ℝ) * Real.log (R / ‖u‖) ≤ Real.log M := by
    have hprod_eq : ∏ u ∈ S, (R / ‖u‖) ^ m u = ‖g 0‖ := by
      have hpos_P : 0 < ‖P 0‖ := by
        by_contra hle; push Not at hle
        have h0 : ‖P 0‖ = 0 := le_antisymm hle (norm_nonneg _)
        rw [h0, zero_mul] at hP0_mul_g0; norm_num at hP0_mul_g0
      have hinv : (∏ u ∈ S, (R / ‖u‖) ^ m u) * ‖P 0‖ = 1 := by
        rw [hP0_norm, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun u hu => ?_
        have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h0 => h0_not_mem_S (h0 ▸ hu))
        rw [← mul_pow]
        have : (R / ‖u‖) * (‖u‖ / R) = 1 := by field_simp [hR.ne', hu0]
        rw [this, one_pow]
      nlinarith
    have hlog_eq : ∑ u ∈ S, (m u : ℝ) * Real.log (R / ‖u‖) = Real.log ‖g 0‖ := by
      rw [← hprod_eq, Real.log_prod]
      · refine Finset.sum_congr rfl fun u _ => by rw [Real.log_pow]
      · intro u hu
        have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr (fun h0 => h0_not_mem_S (h0 ▸ hu))
        exact (pow_pos (div_pos hR hu0) _).ne'
    rw [hlog_eq]
    exact Real.log_le_log (by linarith) (hg_cl_le 0 (mem_closedBall_self hR.le))
  -- Borel-Caratheodory on ball 0 R gives ‖deriv g w / g w‖ ≤ 12 log M / R on closedBall 0 (R/4)
  have hg_logDeriv_bd : ∀ w ∈ closedBall (0 : ℂ) (R / 4), ‖deriv g w / g w‖ ≤ 12 * Real.log M / R := by
    have hg0_ne : g 0 ≠ 0 := D.ne_zero 0 (mem_ball_self hR)
    have hratio : ∀ z ∈ ball (0 : ℂ) R, ‖g z / g 0‖ ≤ M := fun z hz => by
      rw [norm_div]
      calc ‖g z‖ / ‖g 0‖ ≤ ‖g z‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hg0_ge
        _ = ‖g z‖ := div_one _
        _ ≤ M := hg_cl_le z (ball_subset_closedBall hz)
    let G : ℂ → ℂ := fun w => g w / g 0
    have hG_diff : DifferentiableOn ℂ G (ball 0 R) :=
      ((hg_an.mono ball_subset_closedBall).differentiableOn).div_const (g 0)
    have hG_ne : ∀ w ∈ ball 0 R, G w ≠ 0 := fun w hw => div_ne_zero (D.ne_zero w hw) hg0_ne
    have hG0 : G 0 = 1 := div_self hg0_ne
    have hld_diff : DifferentiableOn ℂ (fun w => deriv G w / G w) (ball 0 R) := fun w hw =>
      (((hG_diff.analyticOnNhd isOpen_ball w hw).deriv.differentiableAt).div
        (hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)) (hG_ne w hw)).differentiableWithinAt
    obtain ⟨L0, hL0⟩ := hld_diff.isExactOn_ball
    let L : ℂ → ℂ := fun w => L0 w - L0 0
    have hL_deriv : ∀ w ∈ ball 0 R, HasDerivAt L (deriv G w / G w) w := fun w hw =>
      (hL0 w hw).sub_const (L0 0)
    have hL0_zero : L 0 = 0 := by simp [L]
    have hL_diff : DifferentiableOn ℂ L (ball 0 R) := fun w hw =>
      (hL_deriv w hw).differentiableAt.differentiableWithinAt
    have hprod_d : ∀ w ∈ ball 0 R, HasDerivAt (fun z => G z * Complex.exp (-L z)) 0 w := by
      intro w hw
      have hGd : HasDerivAt G (deriv G w) w :=
        (hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hmul : HasDerivAt (fun z => G z * Complex.exp (-L z))
          (deriv G w * Complex.exp (-L w) + G w * (Complex.exp (-L w) * -(deriv G w / G w))) w :=
        hGd.mul (((hL_deriv w hw).neg).cexp)
      have h0 : deriv G w * Complex.exp (-L w) + G w * (Complex.exp (-L w) * -(deriv G w / G w)) = 0 := by
        have := hG_ne w hw; field_simp [this]; ring
      rwa [h0] at hmul
    have hL_re : ∀ w ∈ ball 0 R, (L w).re ≤ Real.log M := by
      intro w hw
      have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
        (fun z hz => (hprod_d z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hprod_d z hz).deriv) hw (mem_ball_self hR)
      simp only [hG0, hL0_zero, neg_zero, Complex.exp_zero, mul_one] at hconst
      have hGeq : G w = Complex.exp (L w) := by
        calc G w = (G w * Complex.exp (-L w)) * Complex.exp (L w) := by
              rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
          _ = Complex.exp (L w) := by rw [hconst, one_mul]
      have hle : Real.exp (L w).re ≤ M := by rw [← Complex.norm_exp, ← hGeq]; exact hratio w hw
      exact (Real.le_log_iff_exp_le (by linarith)).mpr hle
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    have hw_ball : w ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
    have hsph : ∀ z ∈ sphere w (R / 2), ‖L z‖ ≤ 6 * Real.log M := by
      intro z hz
      rw [mem_sphere_iff_norm] at hz
      have hzn : ‖z‖ ≤ 3 * R / 4 := by
        calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
          _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ R / 2 + R / 4 := by linarith
          _ = 3 * R / 4 := by ring
      have hz_in : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
      have h1 := Complex.borelCaratheodory_zero (Real.log_pos hM) hL_diff
        (fun u hu => hL_re u hu) hR hz_in hL0_zero
      have hden_pos : 0 < R - ‖z‖ := by linarith
      have hnum_le : 2 * Real.log M * ‖z‖ ≤ 6 * Real.log M * (R - ‖z‖) := by
        have hlm := Real.log_pos hM
        nlinarith
      exact h1.trans ((div_le_iff₀ hden_pos).mpr hnum_le)
    have hL_dc : DiffContOnCl ℂ L (ball w (R / 2)) := by
      have hsub : closure (ball w (R / 2)) ⊆ ball (0 : ℂ) R := by
        intro z hz
        have hcl : z ∈ closedBall w (R / 2) := closure_ball_subset_closedBall hz
        rw [mem_closedBall_iff_norm] at hcl
        rw [mem_ball_zero_iff]
        calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
          _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ R / 2 + R / 4 := by linarith
          _ < R := by linarith
      exact (hL_diff.mono hsub).diffContOnCl
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by linarith : (0 : ℝ) < R / 2) hL_dc hsph
    have hd_eq : deriv L w = deriv g w / g w := by
      rw [(hL_deriv w hw_ball).deriv]
      have hgd : HasDerivAt g (deriv g w) w :=
        ((hg_an w (ball_subset_closedBall hw_ball)).differentiableAt).hasDerivAt
      have hGd : deriv G w = deriv g w / g 0 := (hgd.div_const (g 0)).deriv
      rw [hGd]; dsimp only [G]
      have hgw_ne : g w ≠ 0 := D.ne_zero w hw_ball
      field_simp [hg0_ne, hgw_ne]
    rw [hd_eq] at hcauchy
    have hrhs : 6 * Real.log M / (R / 2) = 12 * Real.log M / R := by field_simp [hR.ne']; ring
    linarith
  refine ⟨S, m, ?_, ?_, hjensen, ?_⟩
  · intro u hu
    have hu_ball := (hS_mem u hu).1
    have hu_pos := (hS_mem u hu).2
    have hu0 : u ≠ 0 := fun h0 => h0_not_mem_S (h0 ▸ hu)
    have hhu_zero : h u = 0 := by
      have hord_pos : 0 < meromorphicOrderAt h u := by
        rw [divisor_apply (hh_mer.mono_set ball_subset_closedBall) hu_ball] at hu_pos
        have hnt := hh_ord_ne_top ⟨u, ball_subset_closedBall hu_ball⟩
        lift meromorphicOrderAt h u to ℤ using hnt with k
        simp at hu_pos ⊢; exact hu_pos
      have ht0 : Tendsto h (𝓝[≠] u) (𝓝 0) := tendsto_zero_of_meromorphicOrderAt_pos hord_pos
      have ht1 : Tendsto h (𝓝[≠] u) (𝓝 (h u)) :=
        (hh_an u (ball_subset_closedBall hu_ball)).continuousAt.continuousWithinAt.tendsto
      exact tendsto_nhds_unique ht1 ht0
    have hf_zero : f (c + u) = 0 := (div_eq_zero_iff.mp hhu_zero).resolve_right hfc
    exact ⟨hu_ball, hu0, by dsimp only [m]; omega, hf_zero⟩
  · intro ρ hρ hfρ
    set u0 : ℂ := ρ - c with hu0_def
    have hu0_ball : u0 ∈ ball 0 R := by
      rw [mem_ball_zero_iff, hu0_def]; exact mem_ball_iff_norm.mp hρ
    have hhu0 : h u0 = 0 := by simp [h, hu0_def, hfρ]
    rw [hS_def, hfin.mem_toFinset, Function.mem_support,
        divisor_apply (hh_mer.mono_set ball_subset_closedBall) hu0_ball]
    have ht0 : Tendsto h (𝓝[≠] u0) (𝓝 0) := by
      rw [← hhu0]
      exact (hh_an u0 (ball_subset_closedBall hu0_ball)).continuousAt.continuousWithinAt.tendsto
    have hpos_ord : 0 < meromorphicOrderAt h u0 :=
      (tendsto_zero_iff_meromorphicOrderAt_pos (hh_mer u0 (ball_subset_closedBall hu0_ball))).mp ht0
    have hnt := hh_ord_ne_top ⟨u0, ball_subset_closedBall hu0_ball⟩
    lift meromorphicOrderAt h u0 to ℤ using hnt with k
    simp at hpos_ord ⊢; omega
  · intro w hw hwS
    have hw_n : ‖w‖ ≤ R / 4 := mem_closedBall_zero_iff.mp hw
    have hw_ball : w ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
    have hw_cl : w ∈ closedBall (0 : ℂ) R := ball_subset_closedBall hw_ball
    have hP_ne : P w ≠ 0 := by
      dsimp only [P]
      refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
      have hwu : w ≠ u := fun heq => hwS (heq ▸ hu)
      have hcf_ne : Complex.canonicalFactor R u w ≠ 0 :=
        Complex.canonicalFactor_ne_zero (hS_mem u hu).1 hw_cl hwu
      exact pow_ne_zero _ (inv_ne_zero hcf_ne)
    have hgw_ne : g w ≠ 0 := D.ne_zero w hw_ball
    have hhw_eq : h w = P w * g w := heq_pt w hw_cl hwS
    have hhw_ne : h w ≠ 0 := by rw [hhw_eq]; exact mul_ne_zero hP_ne hgw_ne
    have hfcw_ne : f (c + w) ≠ 0 := fun h0 => hhw_ne (by simp [h, h0])
    refine ⟨hfcw_ne, ?_⟩
    have hEv : h =ᶠ[𝓝 w] (fun z => P z * g z) := by
      have hopen : IsOpen (ball (0 : ℂ) R \ (S : Set ℂ)) :=
        isOpen_ball.sdiff S.finite_toSet.isClosed
      filter_upwards [hopen.mem_nhds ⟨hw_ball, hwS⟩] with z hz
      exact heq_pt z (ball_subset_closedBall hz.1) hz.2
    have hP_deriv : HasDerivAt P
        (P w * ∑ u ∈ S, (m u : ℂ) * (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w))) w := by
      refine hasDerivAt_finset_prod_logDeriv S
        (fun u z => (Complex.canonicalFactor R u z)⁻¹ ^ m u)
        (fun u => (m u : ℂ) * (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w))) w ?_
      intro u hu
      have hwu : w ≠ u := fun heq => hwS (heq ▸ hu)
      have hden0 : (R : ℂ) ^ 2 - conj u * w ≠ 0 := by
        intro h0
        have heq1 : (R : ℂ) ^ 2 = conj u * w := sub_eq_zero.mp h0
        have hn := congrArg norm heq1
        simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
          Complex.norm_conj] at hn
        have hu_lt : ‖u‖ < R := mem_ball_zero_iff.mp (hS_mem u hu).1
        nlinarith [norm_nonneg u, norm_nonneg w]
      have hd1 := hasDerivAt_inv_canonicalFactor_at hR hwu hden0
      have hpow := hd1.pow (m u)
      have hm_pos : 1 ≤ m u := by have := (hS_mem u hu).2; dsimp only [m]; omega
      have hring : (m u : ℂ) *
          (Complex.canonicalFactor R u w)⁻¹ ^ (m u - 1) *
          ((Complex.canonicalFactor R u w)⁻¹ *
            (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w))) =
          (Complex.canonicalFactor R u w)⁻¹ ^ m u *
            ((m u : ℂ) * (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w))) := by
        cases hm : m u with
        | zero => omega
        | succ k => simp [pow_succ]; ring
      rwa [hring] at hpow
    have hg_deriv : HasDerivAt g (deriv g w) w :=
      (hg_an w hw_cl).differentiableAt.hasDerivAt
    have hPg_deriv : HasDerivAt (fun z => P z * g z)
        ((P w * ∑ u ∈ S, (m u : ℂ) * (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w))) * g w +
          P w * deriv g w) w := hP_deriv.mul hg_deriv
    have hdh_eq : deriv h w = deriv f (c + w) / f c := by
      have hfd : HasDerivAt f (deriv f (c + w)) (c + w) :=
        (hf (c + w) (by simpa [mem_closedBall_iff_norm] using hw_cl)).differentiableAt.hasDerivAt
      have hadd : HasDerivAt (fun z : ℂ => c + z) 1 w := (hasDerivAt_id w).const_add c
      have hcomp : HasDerivAt (fun z : ℂ => f (c + z)) (deriv f (c + w)) w := by
        simpa [Function.comp_def, mul_one] using hfd.comp w hadd
      exact (hcomp.div_const (f c)).deriv
    have hld_eq : deriv f (c + w) / f (c + w) =
        deriv g w / g w +
          ∑ u ∈ S, (m u : ℂ) * (1 / (w - u) + conj u / ((R : ℂ) ^ 2 - conj u * w)) := by
      have h1 : deriv f (c + w) / f (c + w) = deriv h w / h w := by
        rw [hdh_eq]; dsimp only [h]; field_simp [hfc, hfcw_ne]
      rw [h1, hEv.deriv_eq, hPg_deriv.deriv, hhw_eq]
      field_simp [hP_ne, hgw_ne]
      ring
    rw [hld_eq, add_sub_cancel_right]
    exact hg_logDeriv_bd w hw


/- ### 4. Real-axis L-series log-derivatives and four-character positivity -/

private lemma neg_logDeriv_LFunction_eq_LSeries' {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) =
      LSeries ((fun n : ℕ => (χ (n : ZMod N) : ℂ)) * (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      ← neg_div, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

private lemma neg_logDeriv_zeta_eq_LSeries' {s : ℂ} (hs : 1 < s.re) :
    -(deriv riemannZeta s / riemannZeta s) = LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s := by
  rw [← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

private lemma summable_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  have hL : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ])
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) (σ : ℂ) n‖) :=
    hL.norm
  refine hnorm.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hden : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
          Complex.ofReal_re]
    rw [hden]

private lemma neg_logDeriv_zeta_real_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
  rw [neg_logDeriv_zeta_eq_LSeries' (by simp [hσ])]
  unfold LSeries
  have hsum : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ])
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.ofReal_cpow hpos.le]
    rw [hpow, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma re_blaschke_zero (R : ℝ) (u : ℂ) :
    (1 / (0 - u) + conj u / ((R : ℂ) ^ 2 - conj u * 0)).re =
      (-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2) := by
  rw [zero_sub, mul_zero, sub_zero]
  have h1 : (1 / -u).re = (-u.re) / ‖u‖ ^ 2 := by
    rw [one_div, inv_neg, neg_re, Complex.inv_re, Complex.normSq_eq_norm_sq, neg_div]
  have h2 : (conj u / (R : ℂ) ^ 2).re = u.re / R ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.conj_re]
  rw [add_re, h1, h2]; ring

private lemma abs_logDeriv_blaschke_tail_bounds
    {R y : ℝ} (hR : R = 1 / 4) (hlogy : (10 ^ 9 : ℝ) ≤ Real.log y)
    {η : ℝ} (hη_le : η ≤ 1 / 20)
    {w : ℂ} (hw_norm : ‖w‖ ≤ η)
    {S : Finset ℂ} {m : ℂ → ℕ}
    (hS_info : ∀ u ∈ S, u ∈ ball (0 : ℂ) R ∧ u ≠ 0)
    (hjensen : ∑ u ∈ S, (m u : ℝ) * Real.log (R / ‖u‖) ≤ 2 * Real.log y) :
    let Sin := S.filter (fun u => ‖u‖ ≤ (1 / 8 : ℝ))
    let Sout := S.filter (fun u => ¬ ‖u‖ ≤ (1 / 8 : ℝ))
    ‖∑ u ∈ Sout, (m u : ℂ) * (1 / (w - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))‖ ≤
      86 * Real.log y ∧
    ‖∑ u ∈ Sin, (m u : ℂ) * (conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))‖ ≤
      10 * Real.log y := by
  subst hR
  intro Sin Sout
  have hjensen_nn : ∀ u ∈ S, 0 ≤ (m u : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖) := by
    intro u hu
    have hu_lt : ‖u‖ < 1 / 4 := mem_ball_zero_iff.mp (hS_info u hu).1
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hS_info u hu).2
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hu_pos).mpr hu_lt.le))
  constructor
  · calc ‖∑ u ∈ Sout, (m u : ℂ) * (1 / (w - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))‖
        ≤ ∑ u ∈ Sout, ‖(m u : ℂ) * (1 / (w - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u ∈ Sout, (128 / 3 : ℝ) * ((m u : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huS : u ∈ S := (Finset.mem_filter.mp hu).1
          have hu_gt : (1 / 8 : ℝ) < ‖u‖ := lt_of_not_ge (Finset.mem_filter.mp hu).2
          have hu_lt : ‖u‖ < 1 / 4 := mem_ball_zero_iff.mp (hS_info u huS).1
          have hu_pos : 0 < ‖u‖ := by linarith only [hu_gt]
          have hwu_ge : (1 / 16 : ℝ) ≤ ‖w - u‖ := by
            have := norm_sub_norm_le u w
            rw [norm_sub_rev]; linarith only [this, hu_gt, hw_norm, hη_le]
          have hwu_ne : w - u ≠ 0 := norm_pos_iff.mp (by linarith only [hwu_ge])
          have hden_ge : (3 / 64 : ℝ) ≤ ‖((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w‖ := by
            have h1 := norm_sub_norm_le (((1 / 4 : ℝ) : ℂ) ^ 2) (conj u * w)
            have h2 : ‖((1 / 4 : ℝ) : ℂ) ^ 2‖ = (1 / 16 : ℝ) := by norm_num
            have h3 : ‖conj u * w‖ ≤ 1 / 64 := by
              rw [norm_mul, Complex.norm_conj]; nlinarith only [hu_lt, hw_norm, hη_le, norm_nonneg w, norm_nonneg u]
            linarith only [h1, h2, h3]
          have hden_ne : ((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w ≠ 0 := norm_pos_iff.mp (by linarith only [hden_ge])
          have hid : 1 / (w - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w) =
              ((((1 / 4 : ℝ) ^ 2 - ‖u‖ ^ 2 : ℝ) : ℂ)) /
                ((w - u) * (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w)) := by
            have hcu : conj u * u = ((‖u‖ : ℂ) ^ 2) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
            rw [div_add_div _ _ hwu_ne hden_ne]
            congr 1; push_cast; rw [← hcu]; ring
          rw [norm_mul, Complex.norm_natCast, hid, norm_div, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by nlinarith only [hu_lt, norm_nonneg u])]
          have hnum_le : (1 / 4 : ℝ) ^ 2 - ‖u‖ ^ 2 ≤ (1 / 8 : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖) := by
            have hlog1 : 1 - 4 * ‖u‖ ≤ Real.log ((1 / 4 : ℝ) / ‖u‖) := by
              have hinv : Real.log ((1 / 4 : ℝ) / ‖u‖) = -Real.log (4 * ‖u‖) := by
                rw [show (1 / 4 : ℝ) / ‖u‖ = (4 * ‖u‖)⁻¹ by ring, Real.log_inv]
              rw [hinv]
              linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * ‖u‖)]
            nlinarith only [hlog1, hu_lt, norm_nonneg u]
          have hquot : ((1 / 4 : ℝ) ^ 2 - ‖u‖ ^ 2) /
              (‖w - u‖ * ‖((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w‖) ≤
              (128 / 3 : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖) := by
            rw [div_le_iff₀ (by positivity)]
            have hprod_ge : (3 / 1024 : ℝ) ≤ ‖w - u‖ * ‖((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w‖ := by
              nlinarith only [hwu_ge, hden_ge]
            have hlog_nn : 0 ≤ Real.log ((1 / 4 : ℝ) / ‖u‖) :=
              Real.log_nonneg ((one_le_div hu_pos).mpr hu_lt.le)
            nlinarith only [hnum_le, hprod_ge, hlog_nn]
          have hm_nn : (0 : ℝ) ≤ (m u : ℝ) := Nat.cast_nonneg _
          nlinarith only [hquot, hm_nn]
      _ = (128 / 3 : ℝ) * ∑ u ∈ Sout, (m u : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖) := by
          rw [← Finset.mul_sum]
      _ ≤ (128 / 3 : ℝ) * ∑ u ∈ S, (m u : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (show Sout ⊆ S from Finset.filter_subset _ S)
              fun u hu _ => hjensen_nn u hu) (by norm_num)
      _ ≤ (128 / 3 : ℝ) * (2 * Real.log y) := mul_le_mul_of_nonneg_left hjensen (by norm_num)
      _ ≤ 86 * Real.log y := by linarith only [hlogy]
  · calc ‖∑ u ∈ Sin, (m u : ℂ) * (conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))‖
        ≤ ∑ u ∈ Sin, ‖(m u : ℂ) * (conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u ∈ Sin, (32 / 7 : ℝ) * ((m u : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huS : u ∈ S := (Finset.mem_filter.mp hu).1
          have hu_le : ‖u‖ ≤ 1 / 8 := (Finset.mem_filter.mp hu).2
          have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hS_info u huS).2
          have hden_ge : (7 / 128 : ℝ) ≤ ‖((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w‖ := by
            have h1 := norm_sub_norm_le (((1 / 4 : ℝ) : ℂ) ^ 2) (conj u * w)
            have h2 : ‖((1 / 4 : ℝ) : ℂ) ^ 2‖ = (1 / 16 : ℝ) := by norm_num
            have h3 : ‖conj u * w‖ ≤ 1 / 128 := by
              rw [norm_mul, Complex.norm_conj]; nlinarith only [hu_le, hw_norm, hη_le, norm_nonneg w, norm_nonneg u]
            linarith only [h1, h2, h3]
          have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((1 / 4 : ℝ) / ‖u‖) := by
            have h2le : (2 : ℝ) ≤ (1 / 4 : ℝ) / ‖u‖ := (le_div_iff₀ hu_pos).mpr (by linarith only [hu_le])
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
                  rw [← Real.exp_nat_mul]; norm_num
                have he1 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
                nlinarith only [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
              exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
            exact hlog2.trans (Real.log_le_log (by norm_num) h2le)
          rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_conj]
          have hq : ‖u‖ / ‖((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w‖ ≤ 16 / 7 := by
            rw [div_le_iff₀ (by linarith only [hden_ge])]; linarith only [hu_le, hden_ge]
          have hm_nn : (0 : ℝ) ≤ (m u : ℝ) := Nat.cast_nonneg _
          nlinarith only [hq, hlog_ge, hm_nn]
      _ = (32 / 7 : ℝ) * ∑ u ∈ Sin, (m u : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖) := by
          rw [← Finset.mul_sum]
      _ ≤ (32 / 7 : ℝ) * ∑ u ∈ S, (m u : ℝ) * Real.log ((1 / 4 : ℝ) / ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (show Sin ⊆ S from Finset.filter_subset _ S)
              fun u hu _ => hjensen_nn u hu) (by norm_num)
      _ ≤ (32 / 7 : ℝ) * (2 * Real.log y) := mul_le_mul_of_nonneg_left hjensen (by norm_num)
      _ ≤ 10 * Real.log y := by linarith only [hlogy]

/- ### 7. Euler-free G(σ) function, MVT integration, and prime sum comparison -/

private noncomputable def Gterm (f : ℕ → ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  if n ≤ 1 then 0 else f n * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ σ)

private noncomputable def Gfn (f : ℕ → ℝ) (σ : ℝ) : ℝ :=
  ∑' n : ℕ, Gterm f n σ

private lemma vonMangoldt_le_log (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with hpp
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos n))
        (Nat.cast_le.mpr (Nat.minFac_le (Nat.pos_of_ne_zero hn)))
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

private lemma summable_Gterm {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Gterm f n σ) := by
  refine Summable.of_norm_bounded ((summable_vonMangoldt_rpow hσ).mul_left 2) fun n => ?_
  unfold Gterm
  split_ifs with hn
  · simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ))]
  · push Not at hn
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp).trans (Real.log_le_log (by norm_num) h2le)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hpos_pow : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) σ
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_pos hlog_pos, abs_of_pos hpos_pow]
    rw [div_le_iff₀ (mul_pos hlog_pos hpos_pow)]
    have h1 : |f n| * ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n := by nlinarith [hf n, ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    have h3 : 2 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (Real.log (n : ℝ) * (n : ℝ) ^ σ) =
        2 * Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt n := by field_simp [hpos_pow.ne']
    rw [h3]; nlinarith only [h1, hlog_ge, ArithmeticFunction.vonMangoldt_nonneg (n := n)]

private lemma hasDerivAt_Gfn {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    HasDerivAt (Gfn f) (-(∑' n : ℕ, f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ)) σ := by
  set a : ℝ := (1 + σ) / 2 with ha_def
  have ha1 : 1 < a := by linarith only [hσ, ha_def]
  have haσ : a < σ := by linarith only [hσ, ha_def]
  have hsum_neg : -(∑' n : ℕ, f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) =
      ∑' n : ℕ, if n ≤ 1 then (0 : ℝ) else -(f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp
    · simp [hn]
  rw [hsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := Gterm f)
    (g' := fun n y => if n ≤ 1 then (0 : ℝ) else -(f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ y))
    (u := fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ a)
    (t := Ioi a) (y₀ := a + 1)
    (summable_vonMangoldt_rpow ha1) isOpen_Ioi isPreconnected_Ioi
    ?_ ?_ (by simp) (summable_Gterm hf (by linarith only [ha1])) haσ
  · intro n y _
    unfold Gterm
    split_ifs with hn
    · exact hasDerivAt_const y 0
    · push Not at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      have hpow : HasDerivAt (fun z : ℝ => (n : ℝ) ^ (-z))
          ((n : ℝ) ^ (-y) * Real.log (n : ℝ) * (-1)) y := by
        have h1 := ((hasDerivAt_id y).neg).const_rpow hn_pos
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1
      have hmul := hpow.const_mul (f n * ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ))
      have hval : (f n * ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * ((n : ℝ) ^ (-y) * Real.log (n : ℝ) * -1) =
          -(f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ y) := by
        rw [Real.rpow_neg hn_pos.le]; field_simp [hlog_ne]
      rw [hval] at hmul
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun z => by
        dsimp only; rw [Real.rpow_neg hn_pos.le]; ring)
  · intro n y hy
    have hay : a < y := hy
    split_ifs with hn
    · simp [div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)]
    · push Not at hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hpow_le : (n : ℝ) ^ a ≤ (n : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le hn1 hay.le
      have hpa_pos : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos (by linarith) a
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith) y)]
      calc |f n| * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ y
          ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ y :=
            div_le_div_of_nonneg_right (by nlinarith [hf n, ArithmeticFunction.vonMangoldt_nonneg (n := n)])
              (Real.rpow_pos_of_pos (by linarith) y).le
        _ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ a :=
            div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hpa_pos hpow_le

private lemma Gfn_one_at_two_le : Gfn (fun _ => 1) 2 ≤ 1 := by
  unfold Gfn
  have htele : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ range N, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
          1 - 1 / ((N + 1 : ℕ) : ℝ) := by
        intro N; induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.sub h0
    · intro k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
      linarith [one_div_le_one_div_of_le hk1 hle]
  have hmaj : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := htele.summable
    refine (summable_nat_add_iff 2).mp (hshift.congr fun k => ?_)
    have hnot : ¬ (k + 2 ≤ 1) := by omega
    simp [hnot]
  have hsum_maj : ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 := by
    rw [hmaj.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hmaj).tsum_eq_zero_add]
    simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add]
    have hcongr : (fun k : ℕ => (1 : ℝ) / ((k + 1 + 1 - 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ)) =
        (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
      funext k
      have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h1, h2]
    have hsimp : (fun b : ℕ => if b + 1 + 1 ≤ 1 then (0 : ℝ) else
        (1 : ℝ) / ((b + 1 + 1 - 1 : ℕ) : ℝ) - 1 / ((b + 1 + 1 : ℕ) : ℝ)) =
        (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
      funext k
      have hnot : ¬ (k + 1 + 1 ≤ 1) := by omega
      rw [if_neg hnot]; exact congrFun hcongr k
    rw [show (∑' b : ℕ, ((1 : ℝ) / ((b + 1 + 1 - 1 : ℕ) : ℝ) - 1 / ((b + 1 + 1 : ℕ) : ℝ))) =
        ∑' k : ℕ, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) by rw [hcongr],
        htele.tsum_eq]
  calc ∑' n : ℕ, Gterm (fun _ => 1) n 2
      ≤ ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        refine (summable_Gterm (f := fun _ => 1) (σ := 2) (fun _ => by norm_num) (by norm_num)).tsum_le_tsum (fun n => ?_) hmaj
        unfold Gterm
        split_ifs with hn
        · exact le_rfl
        · push Not at hn
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have h1 : (1 : ℝ) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ (2 : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
            rw [one_mul, Real.rpow_two, div_le_div_iff₀ (mul_pos hlog_pos (sq_pos_of_pos hn_pos)) (sq_pos_of_pos hn_pos)]
            nlinarith [vonMangoldt_le_log n, sq_pos_of_pos hn_pos]
          have h2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [hcast]
            have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
              field_simp [hn_pos.ne', (by linarith only [hn2R] : (n : ℝ) - 1 ≠ 0)]; ring
            rw [hdiff]
            exact one_div_le_one_div_of_le (by nlinarith only [hn2R]) (by nlinarith only [hn2R])
          exact h1.trans h2
    _ = 1 := hsum_maj

private lemma Gfn_zeta_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    Gfn (fun _ => 1) σ ≤ Real.log (1 / (σ - 1)) + 81 := by
  let F : ℝ → ℝ := fun t => Gfn (fun _ => 1) t + Real.log (t - 1) + 40 * t
  have hderiv : ∀ t ∈ Set.Ioo (1 : ℝ) 3, HasDerivAt F
      (-(∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t) + 1 / (t - 1) + 40) t := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have hG := hasDerivAt_Gfn (f := fun _ => 1) (fun _ => by norm_num) ht1
    simp only [one_mul] at hG
    have hlog : HasDerivAt (fun s : ℝ => Real.log (s - 1)) (1 / (t - 1)) t := by
      simpa [one_div] using ((hasDerivAt_id t).sub_const 1).log (sub_ne_zero.mpr ht1.ne')
    have hlin : HasDerivAt (fun s : ℝ => 40 * s) 40 t := by
      simpa using (hasDerivAt_id t).const_mul (40 : ℝ)
    exact (hG.add hlog).add hlin
  have hderiv_nn : ∀ t ∈ Set.Icc σ 2, 0 ≤ deriv F t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hσ1 ht.1
    have ht_in : t ∈ Set.Ioo (1 : ℝ) 3 := ⟨ht1, by linarith [ht.2]⟩
    rw [(hderiv t ht_in).deriv]
    have hbd : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t ≤ 1 / (t - 1) + 40 := by
      by_cases hsmall : t - 1 ≤ 1 / 20
      · have hz := ZFRMod8.neg_logDeriv_zeta_real_le (η := t - 1) (by linarith) hsmall
        have hteq : (1 + (t - 1) : ℝ) = t := by ring
        rw [hteq, neg_logDeriv_zeta_real_eq_tsum ht1] at hz
        linarith
      · push Not at hsmall
        have hmono : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + 1 / 20 : ℝ) := by
          refine (summable_vonMangoldt_rpow ht1).tsum_le_tsum (fun n => ?_)
            (summable_vonMangoldt_rpow (by norm_num))
          by_cases hn : n = 0
          · subst hn; simp
          · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
            exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
        have hz := ZFRMod8.neg_logDeriv_zeta_real_le (η := 1 / 20) (by norm_num) le_rfl
        rw [neg_logDeriv_zeta_real_eq_tsum (by norm_num)] at hz
        have hpos_inv : 0 < 1 / (t - 1) := by positivity
        linarith
    linarith
  have hcont : ContinuousOn F (Set.Icc σ 2) := fun t ht =>
    (hderiv t ⟨lt_of_lt_of_le hσ1 ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc σ 2)) := fun t ht => by
    rw [interior_Icc] at ht
    exact (hderiv t ⟨lt_of_lt_of_le hσ1 ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc σ 2) hcont hdiff fun t ht => by
    rw [interior_Icc] at ht
    exact hderiv_nn t ⟨ht.1.le, ht.2.le⟩
  have hle : F σ ≤ F 2 := hmono ⟨le_rfl, hσ2⟩ ⟨hσ2, le_rfl⟩ hσ2
  dsimp only [F] at hle
  have hlog1 : Real.log ((2 : ℝ) - 1) = 0 := by norm_num
  have hinv_log : Real.log (1 / (σ - 1)) = -Real.log (σ - 1) := by
    rw [one_div, Real.log_inv]
  linarith [Gfn_one_at_two_le]

private lemma prime_power_nonprime_sum_le :
    Summable (fun n : ℕ => if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) ∧
    ∑' n : ℕ, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) ≤ 1 := by
  -- Every non-prime n ≥ 2 with ArithmeticFunction.vonMangoldt n ≠ 0 is a prime power p^(k+2)
  have htele : ∀ p : ℕ, 2 ≤ p →
      HasSum (fun k : ℕ => (1 : ℝ) / ((p : ℝ) ^ (k + 2))) (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlt1 : |(1 / (p : ℝ))| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one hp_pos]; exact_mod_cast (by omega : 1 < p)
    have hgeom := hasSum_geometric_of_abs_lt_one hlt1
    have hmul := hgeom.mul_left ((1 : ℝ) / (p : ℝ) ^ 2)
    have hval : (1 : ℝ) / (p : ℝ) ^ 2 * (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      field_simp [hp_pos.ne', hp1]
    rw [hval] at hmul
    refine hmul.congr_fun fun k => ?_
    rw [one_div_pow, pow_add]; ring
  have hfin_le : ∀ s : Finset ℕ,
      ∑ n ∈ s, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) ≤ 1 := by
    intro s
    -- Every n ∈ s with ¬(n ≤ 1 ∨ n.Prime) and ArithmeticFunction.vonMangoldt n ≠ 0 is p^e with p prime, e ≥ 2
    set N := s.sup (fun x => x) + 2 with hN_def
    have hle_double :
        ∑ n ∈ s, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) ≤
        ∑ p ∈ (Finset.Icc 2 N), ∑ k ∈ Finset.range N, (1 : ℝ) / (p : ℝ) ^ (k + 2) := by
      let g : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac - 2)
      set s' := s.filter (fun n => ¬ (n ≤ 1 ∨ n.Prime) ∧ IsPrimePow n)
      have hseq : ∑ n ∈ s, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) =
          ∑ n ∈ s', ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h1 : n ≤ 1 ∨ n.Prime
        · simp [h1]
        · by_cases hpp : IsPrimePow n
          · simp [h1, hpp]
          · simp [h1, hpp, ArithmeticFunction.vonMangoldt_apply]
      rw [hseq, ← Finset.sum_product']
      have hminFac_pow : ∀ {p k : ℕ}, p.Prime → 0 < k → (p ^ k).minFac = p := by
        intro p k hp hk
        have hgt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm_pr : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp (hm_pr.dvd_of_dvd_pow (Nat.minFac_dvd _))
      have hinj : Set.InjOn g (s' : Set ℕ) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hpa : a.minFac.Prime := Nat.minFac_prime (by omega)
        have hpb : b.minFac.Prime := Nat.minFac_prime (by omega)
        have hfa : a = a.minFac ^ a.factorization a.minFac := by
          obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff a).mp ha'.2
          have hm : a.minFac = p := by rw [← hpk]; exact hminFac_pow hp hk
          rw [hm, ← hpk, hp.factorization_pow]; simp
        have hfb : b = b.minFac ^ b.factorization b.minFac := by
          obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff b).mp hb'.2
          have hm : b.minFac = p := by rw [← hpk]; exact hminFac_pow hp hk
          rw [hm, ← hpk, hp.factorization_pow]; simp
        have hge2a : 2 ≤ a.factorization a.minFac := by
          by_contra hlt; push Not at hlt
          have hne0 : a.factorization a.minFac ≠ 0 := by
            intro h0; rw [h0, pow_zero] at hfa; omega
          have h1 : a.factorization a.minFac = 1 := by omega
          rw [h1, pow_one] at hfa
          exact ha'.1 (Or.inr (hfa ▸ hpa))
        have hge2b : 2 ≤ b.factorization b.minFac := by
          by_contra hlt; push Not at hlt
          have hne0 : b.factorization b.minFac ≠ 0 := by
            intro h0; rw [h0, pow_zero] at hfb; omega
          have h1 : b.factorization b.minFac = 1 := by omega
          rw [h1, pow_one] at hfb
          exact hb'.1 (Or.inr (hfb ▸ hpb))
        have h1 : a.minFac = b.minFac := congrArg Prod.fst hab
        have h2 : a.factorization a.minFac - 2 = b.factorization b.minFac - 2 := congrArg Prod.snd hab
        have h2' : a.factorization a.minFac = b.factorization b.minFac := by omega
        rw [hfa, hfb, h2', h1]
      have hmaps : ∀ n ∈ s', g n ∈ (Finset.Icc 2 N) ×ˢ (Finset.range N) := by
        intro n hn
        have hn_s : n ∈ s := (Finset.mem_filter.mp hn).1
        have hn' := (Finset.mem_filter.mp hn).2
        have hn_le : n ≤ s.sup (fun x : ℕ => x) := Finset.le_sup (f := fun x : ℕ => x) hn_s
        have hpn : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hm_le : n.minFac ≤ n := Nat.minFac_le (by omega)
        have he_lt : n.factorization n.minFac < N := by
          obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hn'.2
          have hm : n.minFac = p := by rw [← hpk]; exact hminFac_pow hp hk
          rw [hm, ← hpk, hp.factorization_pow]; simp only [Finsupp.single_eq_same]
          have h2k : k < 2 ^ k := Nat.lt_two_pow_self
          have hpk_ge : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          omega
        dsimp only [g]
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpn.two_le, by omega⟩, Finset.mem_range.mpr (by omega)⟩
      calc ∑ n ∈ s', ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))
          ≤ ∑ n ∈ s', (1 : ℝ) / ((g n).1 : ℝ) ^ ((g n).2 + 2) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' := (Finset.mem_filter.mp hn).2
            obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hn'.2
            have hm : n.minFac = p := by rw [← hpk]; exact hminFac_pow hp hk
            have hfac : n.factorization n.minFac = k := by
              rw [hm, ← hpk, hp.factorization_pow]; simp
            have hk2 : 2 ≤ k := by
              by_contra hlt; push Not at hlt
              have hk1 : k = 1 := by omega
              rw [hk1, pow_one] at hpk; exact hn'.1 (Or.inr (hpk ▸ hp))
            have hg_eq : ((g n).1 : ℝ) ^ ((g n).2 + 2) = (n : ℝ) := by
              dsimp only [g]; rw [hfac, hm, show k - 2 + 2 = k by omega, ← Nat.cast_pow, hpk]
            rw [hg_eq]
            have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rw [div_le_div_iff₀ (mul_pos hlog_pos hn_pos) hn_pos]
            nlinarith [vonMangoldt_le_log n]
        _ = ∑ x ∈ s'.image g, (1 : ℝ) / (x.1 : ℝ) ^ (x.2 + 2) :=
            (Finset.sum_image (f := fun x : ℕ × ℕ => (1 : ℝ) / (x.1 : ℝ) ^ (x.2 + 2)) hinj).symm
        _ ≤ ∑ x ∈ (Finset.Icc 2 N) ×ˢ (Finset.range N), (1 : ℝ) / (x.1 : ℝ) ^ (x.2 + 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
    calc ∑ n ∈ s, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)))
        ≤ ∑ p ∈ Finset.Icc 2 N, ∑ k ∈ Finset.range N, (1 : ℝ) / (p : ℝ) ^ (k + 2) := hle_double
      _ ≤ ∑ p ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
          exact (htele p hp2).summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity) |>.trans_eq
            (htele p hp2).tsum_eq
      _ = ∑ p ∈ Finset.Icc 2 N, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
          have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
            have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
            linarith
          rw [hcast]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
      _ ≤ 1 := by
          have htele2 : ∀ M : ℕ, 1 ≤ M →
              ∑ p ∈ Finset.Icc 2 M, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) = 1 - 1 / (M : ℝ) := by
            intro M hM
            induction M with
            | zero => omega
            | succ m ih =>
              by_cases hm : m = 0
              · subst hm; simp
              · have hsub : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsub, Finset.sum_insert (by simp), ih (by omega)]
                simp only [Nat.add_sub_cancel]; ring
          rw [htele2 N (by omega)]
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
  have hnn : ∀ n : ℕ, 0 ≤ (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) := by
    intro n
    split_ifs with hn
    · exact le_rfl
    · push Not at hn
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg n))
  have hsum_pp : Summable (fun n : ℕ => if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) :=
    summable_of_sum_le hnn hfin_le
  exact ⟨hsum_pp, hsum_pp.tsum_le_of_sum_le hfin_le⟩

private lemma Gfn_approx_prime_sum {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    {z : ℕ} (hz : Real.exp 20 ≤ (z : ℝ)) :
    let ε : ℝ := 1 / Real.log (z : ℝ)
    |Gfn f (1 + ε) - ∑ q ∈ (Finset.Icc 1 z).filter Nat.Prime, f q / (q : ℝ)| ≤ 9 := by
  intro ε
  have hlogz : (20 : ℝ) ≤ Real.log (z : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hz; rwa [Real.log_exp] at this
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hlogz
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hz
  set Sfin : Finset ℕ := (Finset.Icc 1 z).filter Nat.Prime
  have hsum_G := summable_Gterm hf (by linarith : 1 < 1 + ε)
  have hsum_F : Summable (fun n : ℕ => if n ∈ Sfin then f n / (n : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := Sfin) fun n hn => by simp [hn]
  have hG_split :
      Gfn f (1 + ε) - ∑ q ∈ Sfin, f q / (q : ℝ) =
      ∑' n : ℕ, (Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0) := by
    have hF_eq : ∑' n : ℕ, (if n ∈ Sfin then f n / (n : ℝ) else 0) = ∑ q ∈ Sfin, f q / (q : ℝ) := by
      rw [tsum_eq_sum (s := Sfin) fun n hn => if_neg hn]
      exact Finset.sum_congr rfl fun n hn => if_pos hn
    rw [Gfn, hsum_G.tsum_sub hsum_F, hF_eq]
  rw [hG_split]
  have hsum_diff := hsum_G.sub hsum_F
  let p1 : ℕ → ℝ := fun n => if n ≤ 1 ∨ n.Prime then 0 else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))
  let p2 : ℕ → ℝ := fun n => if n ∈ Sfin then (3 / Real.log (z : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) else 0
  let p3 : ℕ → ℝ := fun n => if n.Prime ∧ z < n then (1 / Real.log (z : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) else 0
  obtain ⟨hp1_sum, hp1_le⟩ := prime_power_nonprime_sum_le
  have hp2_sum : Summable p2 := summable_of_ne_finset_zero (s := Sfin) fun n hn => by simp [p2, hn]
  have hvm_sum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) :=
    summable_vonMangoldt_rpow (by linarith)
  have hp3_sum : Summable p3 := by
    refine Summable.of_nonneg_of_le (fun n => by
      dsimp only [p3]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · exact le_rfl) (fun n => ?_) (hvm_sum.mul_left (1 / Real.log (z : ℝ)))
    dsimp only [p3]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hzeta_le : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε) ≤ Real.log (z : ℝ) + 20 := by
    rw [← neg_logDeriv_zeta_real_eq_tsum (by linarith)]
    have h1 := ZFRMod8.neg_logDeriv_zeta_real_le hε_pos hε_le
    have hinv : 1 / ε = Real.log (z : ℝ) := by dsimp only [ε]; field_simp [(by linarith : Real.log (z : ℝ) ≠ 0)]
    linarith
  have hp2_le : ∑' n : ℕ, p2 n ≤ 6 := by
    have hle1 : ∑' n : ℕ, p2 n ≤ ∑' n : ℕ, (3 / Real.log (z : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) := by
      refine hp2_sum.tsum_le_tsum (fun n => ?_) (hvm_sum.mul_left _)
      dsimp only [p2]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    rw [tsum_mul_left] at hle1
    have h2 : (3 / Real.log (z : ℝ)) * (Real.log (z : ℝ) + 20) ≤ 6 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    exact hle1.trans ((mul_le_mul_of_nonneg_left hzeta_le (by positivity)).trans h2)
  have hp3_le : ∑' n : ℕ, p3 n ≤ 2 := by
    have hle1 : ∑' n : ℕ, p3 n ≤ ∑' n : ℕ, (1 / Real.log (z : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) := by
      refine hp3_sum.tsum_le_tsum (fun n => ?_) (hvm_sum.mul_left _)
      dsimp only [p3]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    rw [tsum_mul_left] at hle1
    have h2 : (1 / Real.log (z : ℝ)) * (Real.log (z : ℝ) + 20) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    exact hle1.trans ((mul_le_mul_of_nonneg_left hzeta_le (by positivity)).trans h2)
  have hterm : ∀ n : ℕ,
      |Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0| ≤ p1 n + p2 n + p3 n := by
    intro n
    have hp1_nn : 0 ≤ p1 n := by
      dsimp only [p1]; split_ifs with hn
      · exact le_rfl
      · push Not at hn
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg n))
    have hp2_nn : 0 ≤ p2 n := by
      dsimp only [p2]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · exact le_rfl
    have hp3_nn : 0 ≤ p3 n := by
      dsimp only [p3]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · exact le_rfl
    by_cases hn1 : n ≤ 1
    · have hnot : n ∉ Sfin := by
        simp only [Sfin, Finset.mem_filter, Finset.mem_Icc]
        intro h; have := h.2.two_le; omega
      simp [Gterm, hn1, hnot]; linarith
    · push Not at hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
      by_cases hp : n.Prime
      · have hvm : ArithmeticFunction.vonMangoldt n = Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_apply_prime hp
        have hGval : Gterm f n (1 + ε) = f n / (n : ℝ) ^ (1 + ε) := by
          unfold Gterm
          rw [if_neg (by omega), hvm]
          field_simp [hlogn_pos.ne']
        by_cases hnz : n ≤ z
        · have hmem : n ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnz⟩, hp⟩
          rw [hGval, if_pos hmem]
          have hpow_split : (n : ℝ) ^ (1 + ε) = (n : ℝ) * (n : ℝ) ^ ε := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]
          have hq_eps_ge : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_ge1 hε_pos.le
          have hq_eps_le : (n : ℝ) ^ ε ≤ 3 := by
            have h1 : (n : ℝ) ^ ε ≤ (z : ℝ) ^ ε :=
              Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnz) hε_pos.le
            have hze : (z : ℝ) ^ ε = Real.exp 1 := by
              rw [Real.rpow_def_of_pos hz_pos]; congr 1
              dsimp only [ε]; field_simp [(by linarith : Real.log (z : ℝ) ≠ 0)]
            linarith [Real.exp_one_lt_d9]
          have hdiff_eq : f n / (n : ℝ) ^ (1 + ε) - f n / (n : ℝ) =
              -f n * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ)) := by
            rw [hpow_split, Real.rpow_neg hn_pos.le]; field_simp [hn_pos.ne', (by linarith : (n : ℝ) ^ ε ≠ 0)]; ring
          rw [hdiff_eq, abs_mul, abs_neg]
          have h1sub : 0 ≤ 1 - (n : ℝ) ^ (-ε) ∧ 1 - (n : ℝ) ^ (-ε) ≤ ε * Real.log (n : ℝ) := by
            rw [Real.rpow_def_of_pos hn_pos]
            constructor
            · have : Real.exp (Real.log (n : ℝ) * -ε) ≤ Real.exp 0 :=
                Real.exp_le_exp.mpr (by nlinarith)
              rw [Real.exp_zero] at this; linarith
            · have := Real.add_one_le_exp (Real.log (n : ℝ) * -ε)
              linarith
          rw [abs_div, abs_of_nonneg h1sub.1, abs_of_pos hn_pos]
          have hp2_val : p2 n = (3 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / ((n : ℝ) * (n : ℝ) ^ ε)) := by
            simp only [p2, hmem, ↓reduceIte, hvm, hpow_split]
          have hle_p2 : |f n| * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ)) ≤ p2 n := by
            rw [hp2_val]
            have hstep1 : |f n| * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ)) ≤ (ε * Real.log (n : ℝ)) / (n : ℝ) := by
              have hdiv_nn : 0 ≤ (1 - (n : ℝ) ^ (-ε)) / (n : ℝ) := div_nonneg h1sub.1 hn_pos.le
              calc |f n| * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ))
                  ≤ 1 * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ)) := mul_le_mul_of_nonneg_right (hf n) hdiv_nn
                _ = (1 - (n : ℝ) ^ (-ε)) / (n : ℝ) := one_mul _
                _ ≤ (ε * Real.log (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right h1sub.2 hn_pos.le
            have hstep2 : (ε * Real.log (n : ℝ)) / (n : ℝ) ≤
                (3 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / ((n : ℝ) * (n : ℝ) ^ ε)) := by
              dsimp only [ε]
              have hrew : (1 / Real.log (z : ℝ) * Real.log (n : ℝ)) / (n : ℝ) =
                  (Real.log (n : ℝ) / (Real.log (z : ℝ) * (n : ℝ))) := by ring
              have hrew2 : (3 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / ((n : ℝ) * (n : ℝ) ^ ε)) =
                  (Real.log (n : ℝ) / (Real.log (z : ℝ) * (n : ℝ))) * (3 / (n : ℝ) ^ ε) := by ring
              rw [hrew, hrew2]
              have h3ge : 1 ≤ 3 / (n : ℝ) ^ ε := (one_le_div (by linarith)).mpr hq_eps_le
              nlinarith [div_nonneg hlogn_pos.le (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (z : ℝ)) hn_pos.le)]
            exact hstep1.trans hstep2
          linarith
        · push Not at hnz
          have hnot : n ∉ Sfin := by
            simp only [Sfin, Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hGval, if_neg hnot, sub_zero]
          have hp3_val : p3 n = (1 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + ε)) := by
            simp only [p3, hp, hnz, and_self, ↓reduceIte, hvm]
          have hlog_ge : Real.log (z : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hz_pos (by exact_mod_cast hnz.le)
          have hpow_pos : 0 < (n : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hn_pos _
          rw [abs_div, abs_of_pos hpow_pos]
          have hle_p3 : |f n| / (n : ℝ) ^ (1 + ε) ≤ p3 n := by
            rw [hp3_val]
            have h1 : |f n| / (n : ℝ) ^ (1 + ε) ≤ 1 / (n : ℝ) ^ (1 + ε) :=
              div_le_div_of_nonneg_right (hf n) hpow_pos.le
            have h2 : 1 ≤ (1 / Real.log (z : ℝ)) * Real.log (n : ℝ) := by
              rw [one_div_mul_eq_div, one_le_div (by linarith)]; exact hlog_ge
            have hrew : (1 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + ε)) =
                ((1 / Real.log (z : ℝ)) * Real.log (n : ℝ)) * (1 / (n : ℝ) ^ (1 + ε)) := by ring
            rw [hrew]
            nlinarith [one_div_nonneg.mpr hpow_pos.le]
          linarith
      · have hnot : n ∉ Sfin := by
          simp only [Sfin, Finset.mem_filter]; intro h; exact hp h.2
        rw [if_neg hnot, sub_zero]
        unfold Gterm
        rw [if_neg (by omega)]
        have hp1_val : p1 n = ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)) := by
          have hcond : ¬ (n ≤ 1 ∨ n.Prime) := not_or.mpr ⟨by omega, hp⟩
          simp [p1, hcond]
        have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            abs_of_pos hlogn_pos, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
        have hle_p1 : |f n| * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ (1 + ε)) ≤ p1 n := by
          rw [hp1_val]
          calc |f n| * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ (1 + ε))
              ≤ ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ (1 + ε)) :=
                div_le_div_of_nonneg_right
                  (by nlinarith [hf n, ArithmeticFunction.vonMangoldt_nonneg (n := n)])
                  (mul_pos hlogn_pos (Real.rpow_pos_of_pos hn_pos _)).le
            _ ≤ ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)) :=
                div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
                  (mul_pos hlogn_pos hn_pos) (mul_le_mul_of_nonneg_left hpow_ge hlogn_pos.le)
        linarith
  have hsum_diff_abs : Summable (fun n : ℕ => |Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0|) := by
    simpa only [Real.norm_eq_abs] using hsum_diff.norm
  calc |∑' n : ℕ, (Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0)|
      ≤ ∑' n : ℕ, |Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff.norm
    _ ≤ ∑' n : ℕ, (p1 n + p2 n + p3 n) :=
        hsum_diff_abs.tsum_le_tsum hterm ((hp1_sum.add hp2_sum).add hp3_sum)
    _ = (∑' n : ℕ, p1 n) + (∑' n : ℕ, p2 n) + (∑' n : ℕ, p3 n) := by
        rw [(hp1_sum.add hp2_sum).tsum_add hp3_sum, hp1_sum.tsum_add hp2_sum]
    _ ≤ 1 + 6 + 2 := by linarith
    _ = 9 := by norm_num

theorem mertens_upper_exact {X : ℕ} (hX : Real.exp 20 ≤ (X : ℝ)) :
    ∑ q ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      Real.log (Real.log (X : ℝ)) + 90 := by
  have hlogX : (20 : ℝ) ≤ Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
  set ε : ℝ := 1 / Real.log (X : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hlogX
  have happrox := Gfn_approx_prime_sum (f := fun _ => 1) (fun _ => by norm_num) hX
  have hgz := Gfn_zeta_le (σ := 1 + ε) (by linarith) (by linarith)
  have hinv : 1 / ((1 + ε) - 1) = Real.log (X : ℝ) := by
    rw [add_sub_cancel_left]; dsimp only [ε]; rw [one_div_one_div]
  rw [hinv] at hgz
  have habs := abs_le.mp happrox
  linarith

/- ### General real quadratic characters, Landau-Page at-most-one exceptional zero, and `Gfn = log L` -/

open E1081H2PartA

private def chiNegDMul (d₁ d₂ : ℕ) (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁2 : 2 ≤ d₁) (hd₂2 : 2 ≤ d₂) : DirichletCharacter ℂ (condD d₁ * condD d₂) where
  toFun a := ((chiNegDInt d₁ a.val * chiNegDInt d₂ a.val : ℤ) : ℂ)
  map_one' := by
    have hq1 := three_le_condD hd₁2
    have hq2 := three_le_condD hd₂2
    have : NeZero (condD d₁ * condD d₂) := ⟨(Nat.mul_pos (condD_pos hd₁2) (condD_pos hd₂2)).ne'⟩
    have h1 : (1 : ZMod (condD d₁ * condD d₂)).val = 1 :=
      ZMod.val_one_eq_one_mod _ ▸ Nat.mod_eq_of_lt (by nlinarith)
    rw [h1, chiNegDInt_one, chiNegDInt_one]; simp
  map_mul' a b := by
    have : NeZero (condD d₁ * condD d₂) := ⟨(Nat.mul_pos (condD_pos hd₁2) (condD_pos hd₂2)).ne'⟩
    rw [ZMod.val_mul]
    have hm1 : chiNegDInt d₁ ((a.val * b.val) % (condD d₁ * condD d₂)) = chiNegDInt d₁ (a.val * b.val) := by
      rw [← chiNegDInt_mod hd₁ ((a.val * b.val) % (condD d₁ * condD d₂)), Nat.mod_mul_right_mod, chiNegDInt_mod hd₁]
    have hm2 : chiNegDInt d₂ ((a.val * b.val) % (condD d₁ * condD d₂)) = chiNegDInt d₂ (a.val * b.val) := by
      rw [← chiNegDInt_mod hd₂ ((a.val * b.val) % (condD d₁ * condD d₂)), Nat.mod_mul_left_mod, chiNegDInt_mod hd₂]
    rw [hm1, hm2, chiNegDInt_mul, chiNegDInt_mul]; push_cast; ring
  map_nonunit' a ha := by
    have : NeZero (condD d₁ * condD d₂) := ⟨(Nat.mul_pos (condD_pos hd₁2) (condD_pos hd₂2)).ne'⟩
    have hnc : ¬ Nat.Coprime a.val (condD d₁ * condD d₂) := by
      intro hcop
      have hu : IsUnit (a.val : ZMod (condD d₁ * condD d₂)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
      rw [ZMod.natCast_zmod_val] at hu; exact ha hu
    by_cases hc1 : Nat.Coprime a.val (condD d₁)
    · have hnc2 : ¬ Nat.Coprime a.val (condD d₂) := fun hc2 => hnc (hc1.mul_right hc2)
      rw [chiNegDInt_eq_zero_of_not_coprime hd₂ hnc2, mul_zero]; simp
    · rw [chiNegDInt_eq_zero_of_not_coprime hd₁ hc1, zero_mul]; simp

private lemma chiNegDMul_natCast {d₁ d₂ : ℕ} (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁2 : 2 ≤ d₁) (hd₂2 : 2 ≤ d₂) (n : ℕ) :
    chiNegDMul d₁ d₂ hd₁ hd₂ hd₁2 hd₂2 (n : ZMod (condD d₁ * condD d₂)) =
      ((chiNegDInt d₁ n * chiNegDInt d₂ n : ℤ) : ℂ) := by
  have : NeZero (condD d₁ * condD d₂) := ⟨(Nat.mul_pos (condD_pos hd₁2) (condD_pos hd₂2)).ne'⟩
  change ((chiNegDInt d₁ (n : ZMod (condD d₁ * condD d₂)).val *
           chiNegDInt d₂ (n : ZMod (condD d₁ * condD d₂)).val : ℤ) : ℂ) = _
  rw [ZMod.val_natCast]
  have hm1 : chiNegDInt d₁ (n % (condD d₁ * condD d₂)) = chiNegDInt d₁ n := by
    rw [← chiNegDInt_mod hd₁ (n % (condD d₁ * condD d₂)), Nat.mod_mul_right_mod, chiNegDInt_mod hd₁]
  have hm2 : chiNegDInt d₂ (n % (condD d₁ * condD d₂)) = chiNegDInt d₂ n := by
    rw [← chiNegDInt_mod hd₂ (n % (condD d₁ * condD d₂)), Nat.mod_mul_left_mod, chiNegDInt_mod hd₂]
  rw [hm1, hm2]

private lemma chiNegDMul_ne_one {d₁ d₂ : ℕ} (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁2 : 2 ≤ d₁) (hd₂2 : 2 ≤ d₂) (hne : d₁ ≠ d₂) :
    chiNegDMul d₁ d₂ hd₁ hd₂ hd₁2 hd₂2 ≠ 1 := by
  intro heq
  obtain ⟨u, hcop, hmul⟩ := chiNegD_mul_ne_one hd₁ hd₂ hd₁2 hd₂2 hne
  have : NeZero (condD d₁ * condD d₂) := ⟨(Nat.mul_pos (condD_pos hd₁2) (condD_pos hd₂2)).ne'⟩
  have hu : IsUnit (u : ZMod (condD d₁ * condD d₂)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have h1 := congrArg (fun f : DirichletCharacter ℂ (condD d₁ * condD d₂) => f (u : ZMod (condD d₁ * condD d₂))) heq
  rw [chiNegDMul_natCast, hmul, MulChar.one_apply hu] at h1
  norm_num at h1

private lemma neg_logDeriv_real_char_eq_tsum {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hreal : ∀ n : ℕ, (χ (n : ZMod Q)).im = 0) {σ : ℝ} (hσ : 1 < σ) :
    (-(deriv (DirichletCharacter.LFunction χ) (σ : ℂ) / DirichletCharacter.LFunction χ (σ : ℂ))).re =
      ∑' n : ℕ, (χ (n : ZMod Q)).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
  rw [neg_logDeriv_LFunction_eq_LSeries' χ (by simp [hσ])]
  unfold LSeries
  have hsum : LSeriesSummable
      ((fun n : ℕ => (χ (n : ZMod Q) : ℂ)) * (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) (σ : ℂ) := by
    refine Summable.of_norm_bounded (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul]
      have h1 : ‖χ (n : ZMod Q)‖ ≤ 1 := χ.norm_le_one _
      exact div_le_div_of_nonneg_right
        (by nlinarith [norm_nonneg ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)]) (norm_nonneg _)
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.ofReal_cpow hpos.le]
    have hχeq : χ (n : ZMod Q) = (((χ (n : ZMod Q)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simpa using hreal n)
    conv_lhs => rw [hpow, hχeq, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma summable_real_char_vonMangoldt_rpow {Q : ℕ} (χ : DirichletCharacter ℂ Q)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (χ (n : ZMod Q)).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  refine Summable.of_norm_bounded (summable_vonMangoldt_rpow hσ) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)]
  have h1 : |(χ (n : ZMod Q)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  exact div_le_div_of_nonneg_right
    (by nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

private lemma abs_logDeriv_real_char_le_zeta {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hreal : ∀ n : ℕ, (χ (n : ZMod Q)).im = 0) {σ : ℝ} (hσ : 1 < σ) :
    |(deriv (DirichletCharacter.LFunction χ) (σ : ℂ) / DirichletCharacter.LFunction χ (σ : ℂ)).re| ≤
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re := by
  rw [← abs_neg, ← Complex.neg_re, neg_logDeriv_real_char_eq_tsum χ hreal hσ, neg_logDeriv_zeta_real_eq_tsum hσ]
  have hs := summable_real_char_vonMangoldt_rpow χ hσ
  have hs_abs : Summable (fun n : ℕ => |(χ (n : ZMod Q)).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ|) := by
    simpa only [Real.norm_eq_abs] using hs.norm
  calc |∑' n : ℕ, (χ (n : ZMod Q)).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ|
      ≤ ∑' n : ℕ, |(χ (n : ZMod Q)).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
        refine hs_abs.tsum_le_tsum (fun n => ?_) (summable_vonMangoldt_rpow hσ)
        rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)]
        have h1 : |(χ (n : ZMod Q)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
        exact div_le_div_of_nonneg_right
          (by nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

private lemma four_char_logDeriv_le_d {d₁ d₂ : ℕ} (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁2 : 2 ≤ d₁) (hd₂2 : 2 ≤ d₂) {σ : ℝ} (hσ : 1 < σ) :
    haveI : NeZero (condD d₁) := ⟨(condD_pos hd₁2).ne'⟩
    haveI : NeZero (condD d₂) := ⟨(condD_pos hd₂2).ne'⟩
    haveI : NeZero (condD d₁ * condD d₂) := ⟨(Nat.mul_pos (condD_pos hd₁2) (condD_pos hd₂2)).ne'⟩
    (deriv (DirichletCharacter.LFunction (chiNegD d₁ hd₁ hd₁2)) (σ : ℂ) /
        DirichletCharacter.LFunction (chiNegD d₁ hd₁ hd₁2) (σ : ℂ)).re +
      (deriv (DirichletCharacter.LFunction (chiNegD d₂ hd₂ hd₂2)) (σ : ℂ) /
        DirichletCharacter.LFunction (chiNegD d₂ hd₂ hd₂2) (σ : ℂ)).re +
      (deriv (DirichletCharacter.LFunction (chiNegDMul d₁ d₂ hd₁ hd₂ hd₁2 hd₂2)) (σ : ℂ) /
        DirichletCharacter.LFunction (chiNegDMul d₁ d₂ hd₁ hd₂ hd₁2 hd₂2) (σ : ℂ)).re ≤
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re := by
  have : NeZero (condD d₁) := ⟨(condD_pos hd₁2).ne'⟩
  have : NeZero (condD d₂) := ⟨(condD_pos hd₂2).ne'⟩
  have : NeZero (condD d₁ * condD d₂) := ⟨(Nat.mul_pos (condD_pos hd₁2) (condD_pos hd₂2)).ne'⟩
  set χ₁ := chiNegD d₁ hd₁ hd₁2
  set χ₂ := chiNegD d₂ hd₂ hd₂2
  set χ₁₂ := chiNegDMul d₁ d₂ hd₁ hd₂ hd₁2 hd₂2
  have hsum0 := summable_vonMangoldt_rpow hσ
  have hsum1 := summable_real_char_vonMangoldt_rpow χ₁ hσ
  have hsum2 := summable_real_char_vonMangoldt_rpow χ₂ hσ
  have hsum12 := summable_real_char_vonMangoldt_rpow χ₁₂ hσ
  have hnn : 0 ≤ (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) +
      (∑' n : ℕ, (χ₁ (n : ZMod (condD d₁))).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) +
      (∑' n : ℕ, (χ₂ (n : ZMod (condD d₂))).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) +
      (∑' n : ℕ, (χ₁₂ (n : ZMod (condD d₁ * condD d₂))).re * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
    rw [← hsum0.tsum_add hsum1, ← (hsum0.add hsum1).tsum_add hsum2,
        ← ((hsum0.add hsum1).add hsum2).tsum_add hsum12]
    refine tsum_nonneg fun n => ?_
    have h1eq : (χ₁ (n : ZMod (condD d₁))).re = (chiNegDInt d₁ n : ℝ) := by
      dsimp only [χ₁]; rw [chiNegD_natCast]; simp
    have h2eq : (χ₂ (n : ZMod (condD d₂))).re = (chiNegDInt d₂ n : ℝ) := by
      dsimp only [χ₂]; rw [chiNegD_natCast]; simp
    have h12eq : (χ₁₂ (n : ZMod (condD d₁ * condD d₂))).re = (chiNegDInt d₁ n : ℝ) * (chiNegDInt d₂ n : ℝ) := by
      dsimp only [χ₁₂]; rw [chiNegDMul_natCast]; simp
    rw [h1eq, h2eq, h12eq]
    have hfac : ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ +
        (chiNegDInt d₁ n : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ +
        (chiNegDInt d₂ n : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ +
        ((chiNegDInt d₁ n : ℝ) * (chiNegDInt d₂ n : ℝ)) * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ =
        ((1 + (chiNegDInt d₁ n : ℝ)) * (1 + (chiNegDInt d₂ n : ℝ))) *
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by ring
    rw [hfac]
    have hj1 : -1 ≤ (chiNegDInt d₁ n : ℝ) := by
      rcases chiNegDInt_values d₁ n with h | h | h <;> rw [h] <;> norm_num
    have hj2 : -1 ≤ (chiNegDInt d₂ n : ℝ) := by
      rcases chiNegDInt_values d₂ n with h | h | h <;> rw [h] <;> norm_num
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ))
  have h0 := neg_logDeriv_zeta_real_eq_tsum hσ
  have h1 := neg_logDeriv_real_char_eq_tsum χ₁ (fun n => (chiNegD_real hd₁ hd₁2 n).1) hσ
  have h2 := neg_logDeriv_real_char_eq_tsum χ₂ (fun n => (chiNegD_real hd₂ hd₂2 n).1) hσ
  have h12 := neg_logDeriv_real_char_eq_tsum χ₁₂ (fun n => by dsimp only [χ₁₂]; rw [chiNegDMul_natCast]; simp) hσ
  simp only [Complex.neg_re] at h1 h2 h12
  linarith

private lemma log_mul_const_le_self_big {y C : ℝ} (hy : Real.exp (10 ^ 9 : ℝ) ≤ y)
    (hC : C ≤ 4000000) : C * Real.log y ≤ y := by
  have ht : (10 ^ 9 : ℝ) ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos _) hy; rwa [Real.log_exp] at this
  have hexp : Real.exp (Real.log y) = y := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hy)
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.log y) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  rw [hexp] at hsum
  nlinarith

private lemma real_char_LFunction_setup {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ_ne : χ ≠ 1)
    {δ M : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 20) (hQM : 12 * (Q : ℝ) / δ ≤ M) :
    let c : ℂ := ((1 + δ : ℝ) : ℂ)
    AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (closedBall c (1 / 4)) ∧
    DirichletCharacter.LFunction χ c ≠ 0 ∧
    (∀ z ∈ closedBall c (1 / 4),
      ‖DirichletCharacter.LFunction χ z / DirichletCharacter.LFunction χ c‖ ≤ M) := by
  dsimp only
  set c : ℂ := ((1 + δ : ℝ) : ℂ)
  have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (closedBall c (1 / 4)) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ_ne).analyticAt z
  have hLc_lo : δ / 2 ≤ ‖DirichletCharacter.LFunction χ c‖ := by
    have h := ZFRMod8.norm_LFunction_inv_le χ (s := c) (by simp [c]; linarith) (by simp [c]; linarith)
    simpa [c] using h
  have hLc_ne : DirichletCharacter.LFunction χ c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hLc_lo; linarith
  refine ⟨hL_an, hLc_ne, fun z hz => ?_⟩
  rw [mem_closedBall_iff_norm] at hz
  have hz_re : 1 / 2 ≤ z.re := by
    have hre : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    simp only [sub_re, c, ofReal_re] at hre
    linarith [neg_le_abs (z.re - (1 + δ))]
  have hz_norm : ‖z‖ ≤ 2 := by
    have hc_norm : ‖c‖ = 1 + δ := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + δ)]
    calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 1 / 4 + (1 + δ) := by linarith
      _ ≤ 2 := by linarith
  have hLz : ‖DirichletCharacter.LFunction χ z‖ ≤ 6 * (Q : ℝ) := by
    have h1 := ZFRMod8.norm_LFunction_le_of_half_le_re χ hχ_ne (B := (Q : ℝ))
      (norm_charPartialSum_le_mod χ hχ_ne) (Nat.cast_nonneg Q) hz_re
    nlinarith [Nat.cast_nonneg (α := ℝ) Q]
  rw [norm_div]
  calc ‖DirichletCharacter.LFunction χ z‖ / ‖DirichletCharacter.LFunction χ c‖
      ≤ (6 * (Q : ℝ)) / (δ / 2) := div_le_div₀ (by positivity) hLz (by positivity) hLc_lo
    _ = 12 * (Q : ℝ) / δ := by ring
    _ ≤ M := hQM

private lemma at_most_one_exceptional_d {y : ℝ} (hy : Real.exp (10 ^ 9 : ℝ) ≤ y)
    {d₁ d₂ : ℕ} (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂) (hd₁2 : 2 ≤ d₁) (hd₂2 : 2 ≤ d₂)
    (hne : d₁ ≠ d₂) (hd₁_hi : (d₁ : ℝ) ≤ y) (hd₂_hi : (d₂ : ℝ) ≤ y) :
    haveI : NeZero (condD d₁) := ⟨(condD_pos hd₁2).ne'⟩
    haveI : NeZero (condD d₂) := ⟨(condD_pos hd₂2).ne'⟩
    let η : ℝ := 1 / (5000 * Real.log y)
    ¬ ((∃ ρ₁ ∈ ball (1 : ℂ) (2 * η),
          DirichletCharacter.LFunction (chiNegD d₁ hd₁ hd₁2) ρ₁ = 0) ∧
       (∃ ρ₂ ∈ ball (1 : ℂ) (2 * η),
          DirichletCharacter.LFunction (chiNegD d₂ hd₂ hd₂2) ρ₂ = 0)) := by
  have : NeZero (condD d₁) := ⟨(condD_pos hd₁2).ne'⟩
  have : NeZero (condD d₂) := ⟨(condD_pos hd₂2).ne'⟩
  have : NeZero (condD d₁ * condD d₂) := ⟨(Nat.mul_pos (condD_pos hd₁2) (condD_pos hd₂2)).ne'⟩
  intro η
  rintro ⟨⟨ρ₁, hρ1_ball, hρ1_z⟩, ⟨ρ₂, hρ2_ball, hρ2_z⟩⟩
  have hlogy : (10 ^ 9 : ℝ) ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos _) hy; rwa [Real.log_exp] at this
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hy1 : 1 < y := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (10 ^ 9 : ℝ)]) hy
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / (5000 * 10 ^ 9) := by
    dsimp only [η]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  set δ : ℝ := 4 * η
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 20 := by linarith
  set c : ℂ := ((1 + δ : ℝ) : ℂ)
  have hR : (0 : ℝ) < 1 / 4 := by norm_num
  have hM1_gt : 1 < y ^ 2 := by nlinarith
  have hM12_gt : 1 < y ^ 3 := by nlinarith
  have hq1_le : (condD d₁ : ℝ) ≤ 4 * y := by
    have : (condD d₁ : ℝ) ≤ 4 * (d₁ : ℝ) := by exact_mod_cast condD_le d₁
    linarith
  have hq2_le : (condD d₂ : ℝ) ≤ 4 * y := by
    have : (condD d₂ : ℝ) ≤ 4 * (d₂ : ℝ) := by exact_mod_cast condD_le d₂
    linarith
  have hQM1 : 12 * (condD d₁ : ℝ) / δ ≤ y ^ 2 := by
    have hδ_eq : 12 / δ = 15000 * Real.log y := by
      dsimp only [δ, η]; field_simp [(by linarith : Real.log y ≠ 0)]; ring
    have h1 : 12 * (condD d₁ : ℝ) / δ ≤ 60000 * y * Real.log y := by
      calc 12 * (condD d₁ : ℝ) / δ = (12 / δ) * (condD d₁ : ℝ) := by ring
        _ = 15000 * Real.log y * (condD d₁ : ℝ) := by rw [hδ_eq]
        _ ≤ 15000 * Real.log y * (4 * y) := by nlinarith
        _ = 60000 * y * Real.log y := by ring
    have h2 : 60000 * Real.log y ≤ y := log_mul_const_le_self_big hy (by norm_num)
    nlinarith
  have hQM2 : 12 * (condD d₂ : ℝ) / δ ≤ y ^ 2 := by
    have hδ_eq : 12 / δ = 15000 * Real.log y := by
      dsimp only [δ, η]; field_simp [(by linarith : Real.log y ≠ 0)]; ring
    have h1 : 12 * (condD d₂ : ℝ) / δ ≤ 60000 * y * Real.log y := by
      calc 12 * (condD d₂ : ℝ) / δ = (12 / δ) * (condD d₂ : ℝ) := by ring
        _ = 15000 * Real.log y * (condD d₂ : ℝ) := by rw [hδ_eq]
        _ ≤ 15000 * Real.log y * (4 * y) := by nlinarith
        _ = 60000 * y * Real.log y := by ring
    have h2 : 60000 * Real.log y ≤ y := log_mul_const_le_self_big hy (by norm_num)
    nlinarith
  have hQM12 : 12 * ((condD d₁ * condD d₂ : ℕ) : ℝ) / δ ≤ y ^ 3 := by
    have hδ_eq : 12 / δ = 15000 * Real.log y := by
      dsimp only [δ, η]; field_simp [(by linarith : Real.log y ≠ 0)]; ring
    have hmul_le : ((condD d₁ * condD d₂ : ℕ) : ℝ) ≤ 16 * y ^ 2 := by
      rw [Nat.cast_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) (condD d₁), Nat.cast_nonneg (α := ℝ) (condD d₂)]
    have h1 : 12 * ((condD d₁ * condD d₂ : ℕ) : ℝ) / δ ≤ 240000 * y ^ 2 * Real.log y := by
      calc 12 * ((condD d₁ * condD d₂ : ℕ) : ℝ) / δ = (12 / δ) * ((condD d₁ * condD d₂ : ℕ) : ℝ) := by ring
        _ = 15000 * Real.log y * ((condD d₁ * condD d₂ : ℕ) : ℝ) := by rw [hδ_eq]
        _ ≤ 15000 * Real.log y * (16 * y ^ 2) := by nlinarith
        _ = 240000 * y ^ 2 * Real.log y := by ring
    have h2 : 240000 * Real.log y ≤ y := log_mul_const_le_self_big hy (by norm_num)
    nlinarith [sq_nonneg y]
  have hbl_lower : ∀ {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ_ne : χ ≠ 1)
      {M : ℝ} (hM : 1 < M) (hQM : 12 * (Q : ℝ) / δ ≤ M),
      (-(48 * Real.log M) ≤
        (deriv (DirichletCharacter.LFunction χ) c / DirichletCharacter.LFunction χ c).re) ∧
      (∀ ρ ∈ ball (1 : ℂ) (2 * η), DirichletCharacter.LFunction χ ρ = 0 →
        1 / (6 * η) - 96 * η - 48 * Real.log M ≤
          (deriv (DirichletCharacter.LFunction χ) c / DirichletCharacter.LFunction χ c).re) := by
    intro Q _ χ hχ_ne M hM hQM
    obtain ⟨han, hne0, hbd⟩ := real_char_LFunction_setup χ hχ_ne hδ_pos hδ_le hQM
    obtain ⟨S, m, hS_info, hS_mem, _, hS_ld⟩ := landau_blaschke_decomp hR hM han hne0 hbd
    have h0S : (0 : ℂ) ∉ S := fun h0 => (hS_info 0 h0).2.1 rfl
    have hld0 := (hS_ld 0 (mem_closedBall_self (by positivity)) h0S).2
    rw [add_zero] at hld0
    have hre_diff :
        |((deriv (DirichletCharacter.LFunction χ) c / DirichletCharacter.LFunction χ c).re) -
          ∑ u ∈ S, (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2))| ≤ 48 * Real.log M := by
      have hre_sum : (∑ u ∈ S, (m u : ℂ) * (1 / (0 - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * 0))).re =
          ∑ u ∈ S, (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, re_blaschke_zero (1 / 4 : ℝ) u]
      have h1 := (Complex.abs_re_le_norm _).trans hld0
      rw [sub_re, hre_sum] at h1; linarith only [h1]
    have hterm_nn : ∀ u ∈ S, 0 ≤ (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) := by
      intro u hu
      obtain ⟨hu_ball, hu0, _, hfz⟩ := hS_info u hu
      have hu_n : ‖u‖ < 1 / 4 := mem_ball_zero_iff.mp hu_ball
      have hre_le1 : (c + u).re ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hre_le2 : (c + u).re ≤ 2 := by
          have := Complex.abs_re_le_norm u; simp only [add_re, c, ofReal_re]; linarith [le_abs_self u.re]
        have hlo := ZFRMod8.norm_LFunction_inv_le χ hgt hre_le2
        rw [hfz, norm_zero] at hlo; linarith
      have hu_re_neg : 0 < -u.re := by simp only [add_re, c, ofReal_re] at hre_le1; linarith
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      have hinv : 0 ≤ 1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2 := by
        have hsq_le : ‖u‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg u]
        linarith [one_div_le_one_div_of_le hsq_pos hsq_le]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hu_re_neg.le hinv)
    constructor
    · linarith [neg_le_of_abs_le hre_diff, Finset.sum_nonneg hterm_nn]
    · intro ρ hρ_b hρ_z
      have hρ_n : ‖ρ - 1‖ < 2 * η := mem_ball_iff_norm.mp hρ_b
      have hρ_c : ρ ∈ ball c (1 / 4) := by
        rw [mem_ball_iff_norm]
        have hc1 : ‖(1 : ℂ) - c‖ = δ := by
          rw [show (1 : ℂ) - c = ((-δ : ℝ) : ℂ) by simp [c], Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
        calc ‖ρ - c‖ = ‖(ρ - 1) + (1 - c)‖ := by ring_nf
          _ ≤ ‖ρ - 1‖ + ‖(1 : ℂ) - c‖ := norm_add_le _ _
          _ < 2 * η + δ := by linarith only [hρ_n, hc1]
          _ < 1 / 4 := by linarith only [hη_le, hδ_le]
      have hu0_S : ρ - c ∈ S := hS_mem ρ hρ_c hρ_z
      have hρ_re_le : ρ.re ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hre2 : ρ.re ≤ 2 := by
          have := Complex.abs_re_le_norm (ρ - 1); simp only [sub_re, one_re] at this; linarith only [le_abs_self (ρ.re - 1), this, hρ_n, hη_le]
        have hlo := ZFRMod8.norm_LFunction_inv_le χ hgt hre2
        rw [hρ_z, norm_zero] at hlo; linarith only [hlo, hgt]
      set a : ℝ := 1 - ρ.re
      have ha_nn : 0 ≤ a := by linarith only [hρ_re_le]
      have ha_im : a ^ 2 + ρ.im ^ 2 < (2 * η) ^ 2 := by
        have hsq : ‖ρ - 1‖ ^ 2 = a ^ 2 + ρ.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [sub_re, one_re, sub_im, one_im, sub_zero, a]; ring
        rw [← hsq]; nlinarith only [hρ_n, norm_nonneg (ρ - 1)]
      have ha_le : a ≤ 2 * η := by nlinarith only [ha_im, sq_nonneg ρ.im, ha_nn, hη_pos]
      set u0 : ℂ := ρ - c
      have hu0_re : -u0.re = 4 * η + a := by simp [u0, c, δ, a]; ring
      have hu0_sq : ‖u0‖ ^ 2 < 20 * η ^ 2 + 8 * η * a := by
        have hsq : ‖u0‖ ^ 2 = (4 * η + a) ^ 2 + ρ.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [u0, sub_re, sub_im, c, ofReal_re, ofReal_im, sub_zero, δ, a]; ring
        nlinarith only [hsq, ha_im]
      have hu0_sq_pos : 0 < ‖u0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hS_info u0 hu0_S).2.1)
      have hfrac_ge : 1 / (6 * η) ≤ (-u0.re) / ‖u0‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hu0_sq_pos, hu0_re]; nlinarith only [hu0_sq, ha_le, hη_pos]
      have hsub_le : (-u0.re) / (1 / 4 : ℝ) ^ 2 ≤ 96 * η := by
        have hrew : (-u0.re) / (1 / 4 : ℝ) ^ 2 = 16 * (4 * η + a) := by rw [hu0_re]; ring
        linarith only [hrew, ha_le]
      have hterm_ge : 1 / (6 * η) - 96 * η ≤ (m u0 : ℝ) * ((-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) := by
        have hm1 : (1 : ℝ) ≤ (m u0 : ℝ) := by exact_mod_cast (hS_info u0 hu0_S).2.2.1
        have hval : (-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2) = (-u0.re) / ‖u0‖ ^ 2 - (-u0.re) / (1 / 4 : ℝ) ^ 2 := by ring
        have hval_nn : 0 ≤ (-u0.re) * (1 / ‖u0‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2) :=
          nonneg_of_mul_nonneg_right (hterm_nn u0 hu0_S) (by linarith only [hm1])
        nlinarith only [hm1, hval, hval_nn, hfrac_ge, hsub_le]
      linarith only [neg_le_of_abs_le hre_diff, Finset.single_le_sum hterm_nn hu0_S, hterm_ge]
  have hb1 := (hbl_lower (chiNegD d₁ hd₁ hd₁2) (chiNegD_ne_one hd₁ hd₁2) hM1_gt hQM1).2 ρ₁ hρ1_ball hρ1_z
  have hb2 := (hbl_lower (chiNegD d₂ hd₂ hd₂2) (chiNegD_ne_one hd₂ hd₂2) hM1_gt hQM2).2 ρ₂ hρ2_ball hρ2_z
  have hb12 := (hbl_lower (chiNegDMul d₁ d₂ hd₁ hd₂ hd₁2 hd₂2) (chiNegDMul_ne_one hd₁ hd₂ hd₁2 hd₂2 hne) hM12_gt hQM12).1
  have hlog2 : Real.log (y ^ 2) = 2 * Real.log y := by rw [Real.log_pow]; ring
  have hlog3 : Real.log (y ^ 3) = 3 * Real.log y := by rw [Real.log_pow]; ring
  rw [hlog2] at hb1 hb2; rw [hlog3] at hb12
  have h4 := four_char_logDeriv_le_d hd₁ hd₂ hd₁2 hd₂2 (σ := 1 + δ) (by linarith only [hδ_pos])
  have hz := ZFRMod8.neg_logDeriv_zeta_real_le hδ_pos hδ_le
  have hη_inv : 1 / (12 * η) = (5000 / 12 : ℝ) * Real.log y := by
    dsimp only [η]; field_simp [(by linarith only [hlogy] : Real.log y ≠ 0)]
  have hdiff : 1 / (6 * η) + 1 / (6 * η) - 1 / δ = 1 / (12 * η) := by
    dsimp only [δ]; field_simp [hη_pos.ne']; ring
  linarith only [hb1, hb2, hb12, h4, hz, hη_inv, hdiff, hlogy, hη_le]

private lemma abs_logDeriv_chiNegD_re_le {y : ℝ} (hy : Real.exp (10 ^ 9 : ℝ) ≤ y)
    {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) (hd_hi : (d : ℝ) ≤ y)
    (hnozero : haveI : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
      ∀ ρ ∈ ball (1 : ℂ) (2 / (5000 * Real.log y)),
        DirichletCharacter.LFunction (chiNegD d hd hd2) ρ ≠ 0)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 1 + 1 / (5000 * Real.log y)) :
    haveI : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
    |(deriv (DirichletCharacter.LFunction (chiNegD d hd hd2)) (σ : ℂ) /
        DirichletCharacter.LFunction (chiNegD d hd hd2) (σ : ℂ)).re| ≤
      16000 * Real.log y := by
  have : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
  set χ := chiNegD d hd hd2
  set η : ℝ := 1 / (5000 * Real.log y)
  have hlogy : (10 ^ 9 : ℝ) ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos _) hy; rwa [Real.log_exp] at this
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hy1 : 1 < y := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (10 ^ 9 : ℝ)]) hy
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set c : ℂ := ((1 + η : ℝ) : ℂ)
  have hR : (0 : ℝ) < 1 / 4 := by norm_num
  have hM_gt : 1 < y ^ 2 := by nlinarith
  have hQM : 12 * (condD d : ℝ) / η ≤ y ^ 2 := by
    have hq_le : (condD d : ℝ) ≤ 4 * y := by
      have : (condD d : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast condD_le d
      linarith
    have heq : 12 / η = 60000 * Real.log y := by
      dsimp only [η]; field_simp [(by linarith : Real.log y ≠ 0)]; ring
    have h1 : 12 * (condD d : ℝ) / η ≤ 240000 * y * Real.log y := by
      calc 12 * (condD d : ℝ) / η = (12 / η) * (condD d : ℝ) := by ring
        _ = 60000 * Real.log y * (condD d : ℝ) := by rw [heq]
        _ ≤ 60000 * Real.log y * (4 * y) := by nlinarith
        _ = 240000 * y * Real.log y := by ring
    have h2 : 240000 * Real.log y ≤ y := log_mul_const_le_self_big hy (by norm_num)
    nlinarith
  obtain ⟨han, hne0, hbd⟩ := real_char_LFunction_setup χ (chiNegD_ne_one hd hd2) hη_pos hη_le hQM
  obtain ⟨S, m, hS_info, _, hjensen, hS_ld⟩ := landau_blaschke_decomp hR hM_gt han hne0 hbd
  have hlogM : Real.log (y ^ 2) = 2 * Real.log y := by rw [Real.log_pow]; ring
  rw [hlogM] at hjensen
  set w : ℂ := ((σ - (1 + η) : ℝ) : ℂ)
  have hcw : c + w = (σ : ℂ) := by simp [c, w]
  have hw_norm : ‖w‖ ≤ η := by
    rw [show w = ((σ - (1 + η) : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hw_cb : w ∈ closedBall (0 : ℂ) ((1 / 4 : ℝ) / 4) := by rw [mem_closedBall_zero_iff]; linarith
  have hw_notS : w ∉ S := by
    intro hwS
    have hfz := (hS_info w hwS).2.2.2; rw [hcw] at hfz
    have hlo := ZFRMod8.norm_LFunction_inv_le χ (s := (σ : ℂ)) (by simp [hσ1]) (by simp; linarith)
    rw [hfz, norm_zero] at hlo; simp at hlo; linarith
  have hldw := (hS_ld w hw_cb hw_notS).2; rw [hcw, hlogM] at hldw
  have h0S : (0 : ℂ) ∉ S := fun h0 => (hS_info 0 h0).2.1 rfl
  have hld0 := (hS_ld 0 (mem_closedBall_self (by positivity)) h0S).2; rw [add_zero, hlogM] at hld0
  set Sin := S.filter (fun u => ‖u‖ ≤ (1 / 8 : ℝ))
  set Sout := S.filter (fun u => ¬ ‖u‖ ≤ (1 / 8 : ℝ))
  have hsplit : ∑ u ∈ S, (m u : ℂ) * (1 / (w - u) + conj u / ((1 / 4 : ℝ) ^ 2 - conj u * w)) =
      (∑ u ∈ Sin, (m u : ℂ) * (1 / (w - u) + conj u / ((1 / 4 : ℝ) ^ 2 - conj u * w))) +
      (∑ u ∈ Sout, (m u : ℂ) * (1 / (w - u) + conj u / ((1 / 4 : ℝ) ^ 2 - conj u * w))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun u => ‖u‖ ≤ (1 / 8 : ℝ)) _).symm
  have ⟨hSout_bd, hSin_conj⟩ := abs_logDeriv_blaschke_tail_bounds rfl hlogy hη_le hw_norm
    (fun u hu => ⟨(hS_info u hu).1, (hS_info u hu).2.1⟩) hjensen
  have hterm_nn_S : ∀ u ∈ S, 0 ≤ (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) := by
    intro u hu
    obtain ⟨hu_ball, hu0, _, hfz⟩ := hS_info u hu
    have hu_lt : ‖u‖ < 1 / 4 := mem_ball_zero_iff.mp hu_ball
    have hre_le1 : (c + u).re ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hre2 : (c + u).re ≤ 2 := by
        have := Complex.abs_re_le_norm u; simp only [add_re, c, ofReal_re]; linarith [le_abs_self u.re]
      have hlo := ZFRMod8.norm_LFunction_inv_le χ hgt hre2; rw [hfz, norm_zero] at hlo; linarith
    have hu_re_neg : 0 < -u.re := by simp only [add_re, c, ofReal_re] at hre_le1; linarith
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hinv : 0 ≤ 1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2 := by
      have hsq_le : ‖u‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg u]
      linarith [one_div_le_one_div_of_le hsq_pos hsq_le]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hu_re_neg.le hinv)
  have hSin_main_nn : 0 ≤ ∑ u ∈ Sin, (m u : ℝ) * (1 / (w - u)).re := by
    refine Finset.sum_nonneg fun u hu => ?_
    have huS : u ∈ S := (Finset.mem_filter.mp hu).1
    have hfz := (hS_info u huS).2.2.2
    have hre_le1 : (c + u).re ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hre2 : (c + u).re ≤ 2 := by
        have := Complex.abs_re_le_norm u
        have hu_lt : ‖u‖ < 1 / 4 := mem_ball_zero_iff.mp (hS_info u huS).1
        simp only [add_re, c, ofReal_re]; linarith [le_abs_self u.re]
      have hlo := ZFRMod8.norm_LFunction_inv_le χ hgt hre2; rw [hfz, norm_zero] at hlo; linarith
    have hre_pos : 0 < (w - u).re := by
      simp only [sub_re, w, ofReal_re]; simp only [add_re, c, ofReal_re] at hre_le1; linarith
    rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hre_pos.le (sq_nonneg _))
  have hSin_main_le : ∑ u ∈ Sin, (m u : ℝ) * (1 / (w - u)).re ≤
      3 * ∑ u ∈ S, (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) := by
    calc ∑ u ∈ Sin, (m u : ℝ) * (1 / (w - u)).re
        ≤ ∑ u ∈ Sin, 3 * ((m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huS : u ∈ S := (Finset.mem_filter.mp hu).1
          have hu_le : ‖u‖ ≤ 1 / 8 := (Finset.mem_filter.mp hu).2
          have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hS_info u huS).2.1
          set ρ : ℂ := c + u
          have hfz : DirichletCharacter.LFunction χ ρ = 0 := (hS_info u huS).2.2.2
          have hρ_re : ρ.re ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hre2 : ρ.re ≤ 2 := by
              have := Complex.abs_re_le_norm u; simp only [ρ, add_re, c, ofReal_re]; linarith [le_abs_self u.re]
            have hlo := ZFRMod8.norm_LFunction_inv_le χ hgt hre2; rw [hfz, norm_zero] at hlo; linarith
          have hρ_out : 2 * η ≤ ‖ρ - 1‖ := by
            by_contra hlt; push Not at hlt
            have hmem : ρ ∈ ball (1 : ℂ) (2 / (5000 * Real.log y)) := by
              rw [mem_ball_iff_norm]; have : 2 * η = 2 / (5000 * Real.log y) := by dsimp only [η]; ring
              linarith
            exact hnozero ρ hmem hfz
          have hwu_eq : w - u = (σ : ℂ) - ρ := by simp only [ρ, ← hcw]; ring
          have hwu_norm_ge : 2 * η ≤ ‖w - u‖ := by
            have hsq : ‖ρ - 1‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
              rw [hwu_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
              simp only [sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, zero_sub, sub_zero]; nlinarith
            nlinarith [norm_nonneg (w - u), norm_nonneg (ρ - 1)]
          have hu_le_wu : ‖u‖ ≤ (3 / 2 : ℝ) * ‖w - u‖ := by
            calc ‖u‖ = ‖w - (w - u)‖ := by ring_nf
              _ ≤ ‖w‖ + ‖w - u‖ := norm_sub_le _ _
              _ ≤ η + ‖w - u‖ := by linarith only [hw_norm]
              _ ≤ (3 / 2 : ℝ) * ‖w - u‖ := by linarith only [hwu_norm_ge]
          have hwu_re : (w - u).re = σ - ρ.re := by simp [hwu_eq]
          have hu_re : -u.re = 1 + η - ρ.re := by simp [ρ, c]
          have hre_94 : (1 / (w - u)).re ≤ (9 / 4 : ℝ) * ((-u.re) / ‖u‖ ^ 2) := by
            rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, hwu_re]
            have hwu_sq_pos : 0 < ‖w - u‖ ^ 2 := sq_pos_of_pos (by linarith only [hwu_norm_ge, hη_pos])
            have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
            rw [div_le_iff₀ hwu_sq_pos]
            have hnum_le : σ - ρ.re ≤ -u.re := by linarith only [hσ2, hu_re]
            have hsq_ge : (4 / 9 : ℝ) * ‖u‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by nlinarith only [hu_le_wu, norm_nonneg u, norm_nonneg (w - u)]
            have hinv_le : (9 / 4 : ℝ) * ((-u.re) / ‖u‖ ^ 2) * ‖w - u‖ ^ 2 ≥ -u.re := by
              have heq : (9 / 4 : ℝ) * ((-u.re) / ‖u‖ ^ 2) * ‖w - u‖ ^ 2 = (-u.re) * ((9 / 4 : ℝ) * ‖w - u‖ ^ 2 / ‖u‖ ^ 2) := by ring
              rw [heq]
              have hratio : 1 ≤ (9 / 4 : ℝ) * ‖w - u‖ ^ 2 / ‖u‖ ^ 2 := (one_le_div hu_sq_pos).mpr (by linarith only [hsq_ge])
              have hre_nn : 0 ≤ -u.re := by linarith only [hu_re, hρ_re, hη_pos]
              nlinarith only [hratio, hre_nn]
            linarith only [hnum_le, hinv_le]
          have hinv_43 : 1 / ‖u‖ ^ 2 ≤ (4 / 3 : ℝ) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2) := by
            have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
            have hle : 1 / (1 / 4 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (1 / ‖u‖ ^ 2) := by
              have h4u : (4 : ℝ) * ‖u‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith only [hu_le, norm_nonneg u]
              rw [one_div, mul_one_div, le_div_iff₀ hu_sq_pos]
              have h16 : (1 / (1 / 4 : ℝ) ^ 2) * ‖u‖ ^ 2 = 16 * ‖u‖ ^ 2 := by ring
              linarith only [h4u, h16]
            linarith only [hle]
          have hre_pos : 0 < -u.re := by linarith only [hu_re, hρ_re, hη_pos]
          have hm_nn : (0 : ℝ) ≤ (m u : ℝ) := Nat.cast_nonneg _
          have hcomb : (1 / (w - u)).re ≤ 3 * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) := by
            have h1 : (-u.re) / ‖u‖ ^ 2 = (-u.re) * (1 / ‖u‖ ^ 2) := by ring
            rw [h1] at hre_94; nlinarith only [hre_94, hinv_43, hre_pos]
          nlinarith only [hcomb, hm_nn]
      _ = 3 * ∑ u ∈ Sin, (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) := by rw [← Finset.mul_sum]
      _ ≤ 3 * ∑ u ∈ S, (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (show Sin ⊆ S from Finset.filter_subset _ S) fun u hu _ => hterm_nn_S u hu) (by norm_num)
  have hS_sum_le : ∑ u ∈ S, (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) ≤ 5100 * Real.log y := by
    have hre_sum : (∑ u ∈ S, (m u : ℂ) * (1 / (0 - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * 0))).re =
        ∑ u ∈ S, (m u : ℝ) * ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / (1 / 4 : ℝ) ^ 2)) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, re_blaschke_zero (1 / 4 : ℝ) u]
    have h1 := (Complex.abs_re_le_norm _).trans hld0
    rw [sub_re, hre_sum] at h1
    have hld_c : |(deriv (DirichletCharacter.LFunction χ) c / DirichletCharacter.LFunction χ c).re| ≤ 1 / η + 20 :=
      (abs_logDeriv_real_char_le_zeta χ (fun n => (chiNegD_real hd hd2 n).1) (σ := 1 + η) (by linarith)).trans
        (ZFRMod8.neg_logDeriv_zeta_real_le hη_pos hη_le)
    have hη_inv : 1 / η = 5000 * Real.log y := by dsimp only [η]; field_simp [(by linarith : Real.log y ≠ 0)]
    linarith [neg_le_of_abs_le h1, le_of_abs_le hld_c]
  have hSin_re_eq : (∑ u ∈ Sin, (m u : ℂ) * (1 / (w - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))).re =
      (∑ u ∈ Sin, (m u : ℝ) * (1 / (w - u)).re) +
      (∑ u ∈ Sin, (m u : ℂ) * (conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))).re := by
    have hadd : ∑ u ∈ Sin, (m u : ℂ) * (1 / (w - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w)) =
        (∑ u ∈ Sin, (m u : ℂ) * (1 / (w - u))) +
        (∑ u ∈ Sin, (m u : ℂ) * (conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => mul_add _ _ _
    rw [hadd, add_re, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ => by rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have hdiff_re : |(deriv (DirichletCharacter.LFunction χ) (σ : ℂ) / DirichletCharacter.LFunction χ (σ : ℂ)).re -
      (∑ u ∈ S, (m u : ℂ) * (1 / (w - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))).re| ≤ 96 * Real.log y := by
    have h := (Complex.abs_re_le_norm _).trans hldw; rw [sub_re] at h; linarith only [h]
  have hSout_re : |(∑ u ∈ Sout, (m u : ℂ) * (1 / (w - u) + conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))).re| ≤ 86 * Real.log y :=
    (Complex.abs_re_le_norm _).trans hSout_bd
  have hSin_c_re : |(∑ u ∈ Sin, (m u : ℂ) * (conj u / (((1 / 4 : ℝ) : ℂ) ^ 2 - conj u * w))).re| ≤ 10 * Real.log y :=
    (Complex.abs_re_le_norm _).trans hSin_conj
  rw [hsplit, add_re, hSin_re_eq] at hdiff_re
  rw [abs_le] at hdiff_re hSout_re hSin_c_re ⊢
  constructor <;> linarith only [hdiff_re, hSout_re, hSin_c_re, hSin_main_nn, hSin_main_le, hS_sum_le, hlogy]

/- ### Exact identity `L(σ, χ).re = exp (Gfn χ σ)` for `σ > 1` -/

private lemma LFunction_real_eq_exp_Gfn {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1)
    (hreal : ∀ n : ℕ, (χ (n : ZMod Q)).im = 0) {σ : ℝ} (hσ : 1 < σ) :
    (DirichletCharacter.LFunction χ (σ : ℂ)).re =
      Real.exp (Gfn (fun n => (χ (n : ZMod Q)).re) σ) := by
  let f : ℕ → ℝ := fun n => (χ (n : ZMod Q)).re
  have hf_bd : ∀ n : ℕ, |f n| ≤ 1 := fun n => (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have hL_im : ∀ t : ℝ, 1 < t → (DirichletCharacter.LFunction χ (t : ℂ)).im = 0 := by
    intro t ht
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simp [ht])]
    unfold LSeries
    have hs := DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s := (t : ℂ)) (by simp [ht])
    rw [Complex.im_tsum hs]
    have h0 : ∀ n : ℕ, (LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) n).im = 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte]
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hpow : (n : ℂ) ^ (t : ℂ) = (((n : ℝ) ^ t : ℝ) : ℂ) := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.ofReal_cpow hpos.le]
        have hχeq : χ (n : ZMod Q) = ((f n : ℝ) : ℂ) := Complex.ext (by simp [f]) (by simpa using hreal n)
        rw [hpow, hχeq, ← Complex.ofReal_div, Complex.ofReal_im]
    rw [tsum_congr h0, tsum_zero]
  have hd_im : ∀ t : ℝ, 1 < t → (deriv (DirichletCharacter.LFunction χ) (t : ℂ)).im = 0 := by
    intro t ht
    have hdiff : HasDerivAt (DirichletCharacter.LFunction χ) (deriv (DirichletCharacter.LFunction χ) (t : ℂ)) (t : ℂ) :=
      (DirichletCharacter.differentiable_LFunction hχ (t : ℂ)).hasDerivAt
    have hreal_d : HasDerivAt (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im)
        (deriv (DirichletCharacter.LFunction χ) (t : ℂ)).im t := by
      have hc : HasDerivAt (fun x : ℝ => DirichletCharacter.LFunction χ (x : ℂ))
          (deriv (DirichletCharacter.LFunction χ) (t : ℂ)) t := by
        simpa using hdiff.comp_ofReal
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
    have hzero_d : HasDerivAt (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im) 0 t := by
      have hev : (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).im) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds ht] with x hx; exact hL_im x hx
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    exact hreal_d.unique hzero_d
  let h : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re * Real.exp (-Gfn f t)
  have hh_deriv : ∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt h 0 t := by
    intro t ht
    have ht1 : 1 < t := ht
    have hL_d : HasDerivAt (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).re)
        (deriv (DirichletCharacter.LFunction χ) (t : ℂ)).re t := by
      have hc : HasDerivAt (fun x : ℝ => DirichletCharacter.LFunction χ (x : ℂ))
          (deriv (DirichletCharacter.LFunction χ) (t : ℂ)) t := by
        simpa using (DirichletCharacter.differentiable_LFunction hχ (t : ℂ)).hasDerivAt.comp_ofReal
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    have hG_d : HasDerivAt (fun x : ℝ => Real.exp (-Gfn f x))
        (Real.exp (-Gfn f t) * (∑' n : ℕ, f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t)) t := by
      have h1 := (hasDerivAt_Gfn hf_bd ht1).neg
      simpa [neg_neg] using h1.exp
    have hprod := hL_d.mul hG_d
    have hlogd := neg_logDeriv_real_char_eq_tsum χ hreal ht1
    have hLne : DirichletCharacter.LFunction χ (t : ℂ) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
    have hLre_ne : (DirichletCharacter.LFunction χ (t : ℂ)).re ≠ 0 := fun h0 =>
      hLne (Complex.ext h0 (hL_im t ht1))
    have hdiv_re : (-(deriv (DirichletCharacter.LFunction χ) (t : ℂ) / DirichletCharacter.LFunction χ (t : ℂ))).re =
        -((deriv (DirichletCharacter.LFunction χ) (t : ℂ)).re / (DirichletCharacter.LFunction χ (t : ℂ)).re) := by
      have h1 : DirichletCharacter.LFunction χ (t : ℂ) = (((DirichletCharacter.LFunction χ (t : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simpa using hL_im t ht1)
      have h2 : deriv (DirichletCharacter.LFunction χ) (t : ℂ) = (((deriv (DirichletCharacter.LFunction χ) (t : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simpa using hd_im t ht1)
      conv_lhs => rw [h1, h2, ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re]
    rw [hdiv_re] at hlogd
    have hzero : (deriv (DirichletCharacter.LFunction χ) (t : ℂ)).re * Real.exp (-Gfn f t) +
        (DirichletCharacter.LFunction χ (t : ℂ)).re * (Real.exp (-Gfn f t) *
          (∑' n : ℕ, f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t)) = 0 := by
      rw [← hlogd]; field_simp [hLre_ne]; ring
    rwa [hzero] at hprod
  -- h is constant on Ioi 1
  have hconst : ∀ t ∈ Set.Ioi (1 : ℝ), h t = h σ := by
    have hmono : MonotoneOn h (Set.Ioi (1 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi (1 : ℝ))
        (fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hh_deriv x (interior_subset hx)).deriv])
    have hanti : AntitoneOn h (Set.Ioi (1 : ℝ)) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi (1 : ℝ))
        (fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hh_deriv x (interior_subset hx)).deriv])
    intro t ht
    rcases le_total t σ with hle | hle
    · exact le_antisymm (hmono ht hσ hle) (hanti ht hσ hle)
    · exact le_antisymm (hanti hσ ht hle) (hmono hσ ht hle)
  have htele : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
        intro N; induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      simp_rw [hpart]
      have hdiv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    · intro k; rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have h2pow_tend : Tendsto (fun t : ℝ => (2 : ℝ) * (2 : ℝ) ^ (-(t - 2))) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => -(t - 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id)
    have h1 : Tendsto (fun t : ℝ => (2 : ℝ) ^ (-(t - 2))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos (by norm_num)) ht)).congr
        fun t => (Real.rpow_def_of_pos (by norm_num) _).symm
    simpa using tendsto_const_nhds.mul h1
  -- Show h(t) → 1 as t → +∞
  have hG_tend : Tendsto (fun t : ℝ => Gfn f t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2pow_tend
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have ht1 : 1 < t := by linarith
    have hs := summable_Gterm hf_bd ht1
    have h0 : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      rw [← summable_nat_add_iff 2]
      refine htele.summable.congr fun k => ?_
      have hnot : ¬ (k + 2 ≤ 1) := by omega
      rw [if_neg hnot, show k + 2 - 1 = k + 1 by omega]
    have hmaj : Summable (fun n : ℕ => (2 : ℝ) ^ (-(t - 2)) * (if n ≤ 1 then 0 else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) :=
      h0.mul_left _
    have htsum_1 : ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 := by
      rw [h0.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr h0).tsum_eq_zero_add]
      simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add]
      have hcongr : (fun b : ℕ => (1 : ℝ) / ((b + 1 + 1 - 1 : ℕ) : ℝ) - 1 / ((b + 1 + 1 : ℕ) : ℝ)) =
          (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
        funext k; rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega]
      rw [hcongr, htele.tsum_eq]
    have hterm : ∀ n : ℕ, |Gterm f n t| ≤ (2 : ℝ) ^ (-(t - 2)) * (if n ≤ 1 then 0 else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      intro n; unfold Gterm; split_ifs with hn
      · simp
      · push Not at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
        have hpow_split : (n : ℝ) ^ t = (n : ℝ) ^ (t - 2) * (n : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have h2pow : (2 : ℝ) ^ (t - 2) ≤ (n : ℝ) ^ (t - 2) := Real.rpow_le_rpow (by norm_num) hn2 (by linarith)
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            abs_of_pos hlog_pos, abs_of_pos (Real.rpow_pos_of_pos hn_pos t), hpow_split, Real.rpow_two]
        have h1 : |f n| * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * ((n : ℝ) ^ (t - 2) * (n : ℝ) ^ 2)) ≤
            (2 : ℝ) ^ (-(t - 2)) * (1 / (n : ℝ) ^ 2) := by
          rw [Real.rpow_neg (by norm_num), one_div, ← mul_inv, ← one_div]
          have hnum : |f n| * ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
            (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf_bd n)).trans (vonMangoldt_le_log n)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc |f n| * ArithmeticFunction.vonMangoldt n * ((2 : ℝ) ^ (t - 2) * (n : ℝ) ^ 2)
              ≤ Real.log (n : ℝ) * ((2 : ℝ) ^ (t - 2) * (n : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hnum (by positivity)
            _ ≤ Real.log (n : ℝ) * ((n : ℝ) ^ (t - 2) * (n : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2pow (sq_nonneg _)) hlog_pos.le
            _ = 1 * (Real.log (n : ℝ) * ((n : ℝ) ^ (t - 2) * (n : ℝ) ^ 2)) := (one_mul _).symm
        have h2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp [hn_pos.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]; ring
          rw [hdiff]; exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _))
    have hs_abs : Summable (fun n : ℕ => |Gterm f n t|) := by simpa only [Real.norm_eq_abs] using hs.norm
    calc ‖Gfn f t‖ = |∑' n : ℕ, Gterm f n t| := Real.norm_eq_abs _
      _ ≤ ∑' n : ℕ, |Gterm f n t| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' n : ℕ, (2 : ℝ) ^ (-(t - 2)) * (if n ≤ 1 then 0 else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          hs_abs.tsum_le_tsum hterm hmaj
      _ = (2 : ℝ) ^ (-(t - 2)) * 1 := by rw [tsum_mul_left, htsum_1]
      _ ≤ 2 * (2 : ℝ) ^ (-(t - 2)) := by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(t - 2))]
  have hL_tend : Tendsto (fun t : ℝ => (DirichletCharacter.LFunction χ (t : ℂ)).re) atTop (𝓝 1) := by
    have hsub : Tendsto (fun t : ℝ => (DirichletCharacter.LFunction χ (t : ℂ)).re - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2pow_tend
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
      rw [DirichletCharacter.LFunction_eq_LSeries χ (by simp; linarith)]
      unfold LSeries
      have hs := DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s := (t : ℂ)) (by simp; linarith)
      have hs_re : Summable (fun n : ℕ => (LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) n).re) :=
        (Complex.reCLM.hasSum hs.hasSum).summable
      rw [Complex.re_tsum hs, hs_re.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_re).tsum_eq_zero_add]
      have ht0 : (LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) 0).re = 0 := by simp [LSeries.term]
      have ht1 : (LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) 1).re = 1 := by simp [LSeries.term]
      rw [ht0, ht1, zero_add, add_sub_cancel_left]
      have htail_summ : Summable (fun b : ℕ => (LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) (b + 1 + 1)).re) :=
        (summable_nat_add_iff 2).mpr hs_re
      have hmaj := htele.summable.mul_left ((2 : ℝ) ^ (-(t - 2)))
      have hterm : ∀ b : ℕ, |(LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) (b + 1 + 1)).re| ≤
          (2 : ℝ) ^ (-(t - 2)) * ((1 : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 / ((b + 2 : ℕ) : ℝ)) := by
        intro b
        have hne : b + 1 + 1 ≠ 0 := by omega
        simp only [LSeries.term, hne, ↓reduceIte]
        have hn2 : (2 : ℝ) ≤ ((b + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b + 1 + 1)
        have hn_pos : (0 : ℝ) < ((b + 1 + 1 : ℕ) : ℝ) := by linarith
        have h1 : |(χ (((b + 1 + 1 : ℕ) : ZMod Q)) / ((b + 1 + 1 : ℕ) : ℂ) ^ (t : ℂ)).re| ≤
            1 / ((b + 1 + 1 : ℕ) : ℝ) ^ t := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_div, show ((b + 1 + 1 : ℕ) : ℂ) = (((b + 1 + 1 : ℕ) : ℝ) : ℂ) by simp,
              Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
          exact div_le_div_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg hn_pos.le t)
        have hpow_split : ((b + 1 + 1 : ℕ) : ℝ) ^ t = ((b + 1 + 1 : ℕ) : ℝ) ^ (t - 2) * ((b + 1 + 1 : ℕ) : ℝ) ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_add hn_pos]; congr 1; ring
        have h2pow : (2 : ℝ) ^ (t - 2) ≤ ((b + 1 + 1 : ℕ) : ℝ) ^ (t - 2) :=
          Real.rpow_le_rpow (by norm_num) hn2 (by linarith)
        have h2 : 1 / ((b + 1 + 1 : ℕ) : ℝ) ^ t ≤ (2 : ℝ) ^ (-(t - 2)) * (1 / ((b + 1 + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hpow_split, Real.rpow_neg (by norm_num), ← one_div, one_div_mul_one_div]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h2pow (sq_nonneg _))
        have h3 : (1 : ℝ) / ((b + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 / ((b + 2 : ℕ) : ℝ) := by
          have hb1 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
          have hb2 : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) := by positivity
          rw [div_sub_div _ _ hb1.ne' hb2.ne', one_mul, mul_one,
              show ((b + 2 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ) = 1 by push_cast; ring]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _)))
      have htail_abs : Summable (fun b : ℕ => |(LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) (b + 1 + 1)).re|) := by
        simpa only [Real.norm_eq_abs] using htail_summ.norm
      calc ‖∑' b : ℕ, (LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) (b + 1 + 1)).re‖
          = |∑' b : ℕ, (LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) (b + 1 + 1)).re| := Real.norm_eq_abs _
        _ ≤ ∑' b : ℕ, |(LSeries.term (fun k : ℕ => χ (k : ZMod Q)) (t : ℂ) (b + 1 + 1)).re| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_summ.norm
        _ ≤ ∑' b : ℕ, (2 : ℝ) ^ (-(t - 2)) * ((1 : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 / ((b + 2 : ℕ) : ℝ)) :=
            htail_abs.tsum_le_tsum hterm hmaj
        _ = (2 : ℝ) ^ (-(t - 2)) * 1 := by rw [tsum_mul_left, htele.tsum_eq]
        _ ≤ 2 * (2 : ℝ) ^ (-(t - 2)) := by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(t - 2))]
    simpa using hsub.add_const (1 : ℝ)
  have hh_tend : Tendsto h atTop (𝓝 1) := by
    have h1 := hL_tend.mul ((Real.continuous_exp.tendsto 0).comp (by simpa using hG_tend.neg))
    simpa [h] using h1
  have hh_const_tend : Tendsto h atTop (𝓝 (h σ)) :=
    tendsto_const_nhds.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun t ht => (hconst t ht).symm)
  have hhσ1 : h σ = 1 := tendsto_nhds_unique hh_const_tend hh_tend
  dsimp only [h] at hhσ1
  have hexp_pos : 0 < Real.exp (Gfn f σ) := Real.exp_pos _
  rw [Real.exp_neg] at hhσ1
  calc (DirichletCharacter.LFunction χ (σ : ℂ)).re
      = ((DirichletCharacter.LFunction χ (σ : ℂ)).re * (Real.exp (Gfn f σ))⁻¹) * Real.exp (Gfn f σ) := by
        field_simp [hexp_pos.ne']
    _ = 1 * Real.exp (Gfn f σ) := by rw [hhσ1]
    _ = Real.exp (Gfn f σ) := one_mul _

/- ### Master analytic export for `R1.H2.R1.H2`: prime-sum bounds for all squarefree `2 ≤ d ≤ Y` -/

theorem all_d_char_prime_sum_bounds {Y : ℝ} (hY : Real.exp (10 ^ 9 : ℝ) ≤ Y)
    {Z : ℕ} (hYZ : 5000 * Real.log Y ≤ Real.log (Z : ℝ))
    (hlip : (1 / Real.log (Z : ℝ)) * (2 * (Real.log (4 * Y)) ^ 2 + 40) ≤
      1 / ((4 * Y) * Real.sqrt (4 * Y))) :
    ∃ d₀ : ℕ,
      (∀ d : ℕ, Squarefree d → 2 ≤ d → (d : ℝ) ≤ Y →
        ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d q : ℝ) / (q : ℝ) ≤
          Real.log (Real.log (4 * Y) + 3) + 9) ∧
      (∀ d : ℕ, Squarefree d → 2 ≤ d → (d : ℝ) ≤ Y → d ≠ d₀ →
        -(2 * Real.log (Real.log Y) + 200) ≤
          ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d q : ℝ) / (q : ℝ)) ∧
      (Squarefree d₀ → 2 ≤ d₀ → (d₀ : ℝ) ≤ Y →
        -(3 / 2 : ℝ) * Real.log (4 * (d₀ : ℝ)) - 10 ≤
          ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d₀ q : ℝ) / (q : ℝ)) := by
  have hlogY : (10 ^ 9 : ℝ) ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos _) hY; rwa [Real.log_exp] at this
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hlogZ : (20 : ℝ) ≤ Real.log (Z : ℝ) := by linarith
  have hZ_ge : Real.exp 20 ≤ (Z : ℝ) := by
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by
      by_contra hle; push Not at hle
      have hZ0 : Z = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg Z)
      rw [hZ0, Nat.cast_zero, Real.log_zero] at hlogZ; linarith
    calc Real.exp 20 ≤ Real.exp (Real.log (Z : ℝ)) := Real.exp_le_exp.mpr hlogZ
      _ = (Z : ℝ) := Real.exp_log hZ_pos
  set η : ℝ := 1 / (5000 * Real.log Y)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set ε : ℝ := 1 / Real.log (Z : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le_η : ε ≤ η := one_div_le_one_div_of_le (by positivity) hYZ
  -- Define bad squarefree d ≤ Y having a zero in ball 1 (2 * η)
  let isBadD : ℕ → Prop := fun d =>
    ∃ hd : Squarefree d, ∃ hd2 : 2 ≤ d, (d : ℝ) ≤ Y ∧
      letI : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
      ∃ ρ ∈ ball (1 : ℂ) (2 * η), DirichletCharacter.LFunction (chiNegD d hd hd2) ρ = 0
  let d₀ : ℕ := if h : ∃ d, isBadD d then Classical.choose h else 0
  refine ⟨d₀, ?_, ?_, ?_⟩
  · -- Part 1: Upper bound for ALL squarefree 2 ≤ d ≤ Y via Gfn = log L(1+ε) and L(1+ε) ≤ log(4Y) + 3
    intro d hd hd2 hd_hi
    have : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
    set χ := chiNegD d hd hd2
    have hq2 : 2 ≤ condD d := by have := three_le_condD hd2; omega
    have hq_le : (condD d : ℝ) ≤ 4 * Y := by
      have : (condD d : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast condD_le d
      linarith
    have hχ_ne : χ ≠ 1 := chiNegD_ne_one hd hd2
    have hreal : ∀ n : ℕ, (χ (n : ZMod (condD d))).im = 0 := fun n => (chiNegD_real hd hd2 n).1
    let f : ℕ → ℝ := fun n => (χ (n : ZMod (condD d))).re
    have hf_eq : ∀ n : ℕ, f n = (chiNegDInt d n : ℝ) := fun n => by
      dsimp only [f, χ]; rw [chiNegD_natCast]; simp
    have hf_bd : ∀ n : ℕ, |f n| ≤ 1 := fun n => (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    have hL_eq := LFunction_real_eq_exp_Gfn χ hχ_ne hreal (σ := 1 + ε) (by linarith)
    have hL_up : (DirichletCharacter.LFunction χ ((1 + ε : ℝ) : ℂ)).re ≤ Real.log (4 * Y) + 3 := by
      have h1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (LFunction_real_re_upper χ hq2 hχ_ne (σ := 1 + ε) (by linarith)))
      have h2 : Real.log (condD d : ℝ) ≤ Real.log (4 * Y) :=
        Real.log_le_log (by exact_mod_cast condD_pos hd2) hq_le
      linarith
    have hG_up : Gfn f (1 + ε) ≤ Real.log (Real.log (4 * Y) + 3) := by
      have hpos : 0 < Real.exp (Gfn f (1 + ε)) := Real.exp_pos _
      calc Gfn f (1 + ε) = Real.log (Real.exp (Gfn f (1 + ε))) := (Real.log_exp _).symm
        _ = Real.log ((DirichletCharacter.LFunction χ ((1 + ε : ℝ) : ℂ)).re) := by rw [hL_eq]
        _ ≤ Real.log (Real.log (4 * Y) + 3) := Real.log_le_log (by linarith) hL_up
    have happrox := Gfn_approx_prime_sum hf_bd hZ_ge
    have hsum_eq : ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, f q / (q : ℝ) =
        ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d q : ℝ) / (q : ℝ) :=
      Finset.sum_congr rfl fun q _ => by rw [hf_eq q]
    rw [hsum_eq] at happrox
    linarith [(abs_le.mp happrox).1]
  · -- Part 2: Lower bound for ALL non-exceptional d ≠ d₀ via abs_logDeriv_chiNegD_re_le
    intro d hd hd2 hd_hi hd_ne
    have : NeZero (condD d) := ⟨(condD_pos hd2).ne'⟩
    set χ := chiNegD d hd hd2
    have hnozero : ∀ ρ ∈ ball (1 : ℂ) (2 / (5000 * Real.log Y)),
        DirichletCharacter.LFunction χ ρ ≠ 0 := by
      intro ρ hρ hz
      have hρ' : ρ ∈ ball (1 : ℂ) (2 * η) := by
        have : 2 * η = 2 / (5000 * Real.log Y) := by dsimp only [η]; ring
        rwa [this]
      have hbad : isBadD d := ⟨hd, hd2, hd_hi, ρ, hρ', hz⟩
      have hex : ∃ d', isBadD d' := ⟨d, hbad⟩
      have hd0_eq : d₀ = Classical.choose hex := dif_pos hex
      have hd0_bad : isBadD d₀ := hd0_eq ▸ Classical.choose_spec hex
      obtain ⟨hd0_sf, hd0_2, hd0_hi, ρ₀, hρ0_b, hρ0_z⟩ := hd0_bad
      exact at_most_one_exceptional_d hY hd hd0_sf hd2 hd0_2 hd_ne hd_hi hd0_hi
        ⟨⟨ρ, hρ', hz⟩, ⟨ρ₀, hρ0_b, hρ0_z⟩⟩
    let f : ℕ → ℝ := fun n => (χ (n : ZMod (condD d))).re
    have hf_eq : ∀ n : ℕ, f n = (chiNegDInt d n : ℝ) := fun n => by
      dsimp only [f, χ]; rw [chiNegD_natCast]; simp
    have hf_bd : ∀ n : ℕ, |f n| ≤ 1 := fun n => (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    have hreal : ∀ n : ℕ, (χ (n : ZMod (condD d))).im = 0 := fun n => (chiNegD_real hd hd2 n).1
    have hG_diff : |Gfn f (1 + ε) - Gfn f (1 + η)| ≤ 4 := by
      set K : ℝ := 16000 * Real.log Y
      have hderiv_G : ∀ t ∈ Set.Icc (1 + ε) (1 + η),
          HasDerivAt (Gfn f)
            ((deriv (DirichletCharacter.LFunction χ) (t : ℂ) / DirichletCharacter.LFunction χ (t : ℂ)).re) t := by
        intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        have hdG := hasDerivAt_Gfn hf_bd ht1
        have heq := neg_logDeriv_real_char_eq_tsum χ hreal ht1
        simp only [Complex.neg_re] at heq
        have hval : -(∑' n : ℕ, f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t) =
            (deriv (DirichletCharacter.LFunction χ) (t : ℂ) / DirichletCharacter.LFunction χ (t : ℂ)).re := by
          dsimp only [f]; linarith
        rwa [hval] at hdG
      have hbd_deriv : ∀ t ∈ Set.Icc (1 + ε) (1 + η), |deriv (Gfn f) t| ≤ K := by
        intro t ht
        rw [(hderiv_G t ht).deriv]
        exact abs_logDeriv_chiNegD_re_le hY hd hd2 hd_hi hnozero (by linarith [ht.1]) ht.2
      have hcont : ContinuousOn (Gfn f) (Set.Icc (1 + ε) (1 + η)) := fun t ht =>
        (hderiv_G t ht).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (Gfn f) (interior (Set.Icc (1 + ε) (1 + η))) := fun t ht => by
        rw [interior_Icc] at ht
        exact (hderiv_G t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      have hmono1 : MonotoneOn (fun t => Gfn f t + K * t) (Set.Icc (1 + ε) (1 + η)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (hcont.add (continuousOn_const.mul continuousOn_id))
          (hdiff.add (differentiableOn_const K |>.mul differentiableOn_id)) fun t ht => ?_
        rw [interior_Icc] at ht
        have hK_d : HasDerivAt (fun s : ℝ => K * s) K t := by simpa using (hasDerivAt_id t).const_mul K
        have hsum_d : HasDerivAt (fun s : ℝ => Gfn f s + K * s) (deriv (Gfn f) t + K) t := by
          rw [(hderiv_G t ⟨ht.1.le, ht.2.le⟩).deriv]; exact (hderiv_G t ⟨ht.1.le, ht.2.le⟩).add hK_d
        rw [hsum_d.deriv]
        have h1 := hbd_deriv t ⟨ht.1.le, ht.2.le⟩
        linarith [neg_le_of_abs_le h1]
      have hmono2 : MonotoneOn (fun t => K * t - Gfn f t) (Set.Icc (1 + ε) (1 + η)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          ((continuousOn_const.mul continuousOn_id).sub hcont)
          ((differentiableOn_const K |>.mul differentiableOn_id).sub hdiff) fun t ht => ?_
        rw [interior_Icc] at ht
        have hK_d : HasDerivAt (fun s : ℝ => K * s) K t := by simpa using (hasDerivAt_id t).const_mul K
        have hsub_d : HasDerivAt (fun s : ℝ => K * s - Gfn f s) (K - deriv (Gfn f) t) t := by
          rw [(hderiv_G t ⟨ht.1.le, ht.2.le⟩).deriv]; exact hK_d.sub (hderiv_G t ⟨ht.1.le, ht.2.le⟩)
        rw [hsub_d.deriv]
        have h1 := hbd_deriv t ⟨ht.1.le, ht.2.le⟩
        linarith [le_of_abs_le h1]
      have hm1 := hmono1 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 1 + ε ≤ 1 + η)
      have hm2 := hmono2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 1 + ε ≤ 1 + η)
      have hKη : K * (η - ε) ≤ 4 := by
        have h1 : K * η = 16 / 5 := by
          dsimp only [K, η]; field_simp [(by linarith : Real.log Y ≠ 0)]; ring
        have hK_nn : 0 ≤ K := by positivity
        nlinarith
      rw [abs_le]; constructor <;> linarith
    have hG_sig1 : |Gfn f (1 + η)| ≤ Real.log (Real.log Y) + 90 := by
      have htri : |Gfn f (1 + η)| ≤ Gfn (fun _ => 1) (1 + η) := by
        unfold Gfn
        have hs := summable_Gterm hf_bd (by linarith : 1 < 1 + η)
        have hs_abs : Summable (fun n : ℕ => |Gterm f n (1 + η)|) := by simpa only [Real.norm_eq_abs] using hs.norm
        calc |∑' n : ℕ, Gterm f n (1 + η)|
            ≤ ∑' n : ℕ, |Gterm f n (1 + η)| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
          _ ≤ ∑' n : ℕ, Gterm (fun _ => 1) n (1 + η) := by
              refine hs_abs.tsum_le_tsum (fun n => ?_) (summable_Gterm (fun _ => by norm_num) (by linarith))
              unfold Gterm; split_ifs with hn
              · simp
              · push Not at hn
                have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
                have hpow_pos : 0 < (n : ℝ) ^ (1 + η) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
                rw [abs_div, abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
                    abs_of_pos hlog_pos, abs_of_pos hpow_pos]
                exact div_le_div_of_nonneg_right
                  (by nlinarith [hf_bd n, ArithmeticFunction.vonMangoldt_nonneg (n := n)]) (mul_pos hlog_pos hpow_pos).le
      have hgz := Gfn_zeta_le (σ := 1 + η) (by linarith) (by linarith)
      have hinv : 1 / ((1 + η) - 1) = 5000 * Real.log Y := by
        rw [add_sub_cancel_left]; dsimp only [η]; rw [one_div_one_div]
      rw [hinv, Real.log_mul (by norm_num) (by linarith)] at hgz
      have hlog5000 : Real.log 5000 ≤ 9 := by
        have h5000 : (5000 : ℝ) ≤ Real.exp 9 := by
          have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow : (2.7 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) he1 9
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
        calc Real.log 5000 ≤ Real.log (Real.exp 9) := Real.log_le_log (by norm_num) h5000
          _ = 9 := Real.log_exp 9
      linarith
    have happrox := Gfn_approx_prime_sum hf_bd hZ_ge
    have hsum_eq : ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, f q / (q : ℝ) =
        ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d q : ℝ) / (q : ℝ) :=
      Finset.sum_congr rfl fun q _ => by rw [hf_eq q]
    rw [hsum_eq] at happrox
    have hloglog_nn : 0 ≤ Real.log (Real.log Y) := Real.log_nonneg (by linarith)
    rw [abs_le] at hG_diff hG_sig1 happrox
    linarith
  · -- Part 3: Lower bound for the exceptional d₀ via |L(1, χ₀)| ≥ π/(q₀ √q₀) and Lipschitz bound
    intro hd0_sf hd0_2 hd0_hi
    have : NeZero (condD d₀) := ⟨(condD_pos hd0_2).ne'⟩
    let q₀ : ℕ := condD d₀
    set χ := chiNegD d₀ hd0_sf hd0_2
    have hq3 : 3 ≤ q₀ := three_le_condD hd0_2
    have hq2 : 2 ≤ q₀ := by omega
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by positivity
    have hq_le4d : (q₀ : ℝ) ≤ 4 * (d₀ : ℝ) := by exact_mod_cast condD_le d₀
    have hq_le4Y : (q₀ : ℝ) ≤ 4 * Y := by linarith
    have hχ_ne : χ ≠ 1 := chiNegD_ne_one hd0_sf hd0_2
    have hreal : ∀ n : ℕ, (χ (n : ZMod q₀)).im = 0 := fun n => (chiNegD_real hd0_sf hd0_2 n).1
    let f : ℕ → ℝ := fun n => (χ (n : ZMod q₀)).re
    have hf_eq : ∀ n : ℕ, f n = (chiNegDInt d₀ n : ℝ) := fun n => by
      dsimp only [f, χ, q₀]; rw [chiNegD_natCast]; simp
    have hf_bd : ∀ n : ℕ, |f n| ≤ 1 := fun n => (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    -- L(1, χ).re ≥ 0 (limit of exp(Gfn) > 0 as t → 1⁺), so L(1, χ).re = |L(1, χ).re| ≥ π/(q₀ √q₀)
    have hL1_nn : 0 ≤ (DirichletCharacter.LFunction χ 1).re := by
      have hcont : ContinuousAt (fun t : ℝ => (DirichletCharacter.LFunction χ (t : ℂ)).re) 1 := by
        have hc : ContinuousAt (fun t : ℝ => DirichletCharacter.LFunction χ (t : ℂ)) 1 :=
          (DirichletCharacter.differentiable_LFunction hχ_ne ((1 : ℝ) : ℂ)).continuousAt.comp
            (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
        exact Complex.continuous_re.continuousAt.comp hc
      have htend : Tendsto (fun t : ℝ => (DirichletCharacter.LFunction χ (t : ℂ)).re) (𝓝[>] 1)
          (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => by
        rw [LFunction_real_eq_exp_Gfn χ hχ_ne hreal (Set.mem_Ioi.mp ht)]; exact (Real.exp_pos _).le)
    have hL1_lo : Real.pi / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) ≤ (DirichletCharacter.LFunction χ 1).re := by
      have habs := LFunction_one_re_abs_lower χ hq3 hχ_ne (chiNegD_real hd0_sf hd0_2)
        (chiNegD_neg_one hd0_sf hd0_2) (fun q' h1 h2 => chiNegD_primitive hd0_sf hd0_2 h1 h2)
      rwa [abs_of_nonneg hL1_nn] at habs
    have hdiff : |(DirichletCharacter.LFunction χ ((1 + ε : ℝ) : ℂ)).re - (DirichletCharacter.LFunction χ 1).re| ≤
        1 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) := by
      have h1 := (Complex.abs_re_le_norm _).trans (LFunction_real_lipschitz χ hq2 hχ_ne (σ := 1 + ε) (by linarith))
      rw [Complex.sub_re] at h1
      have h2 : (1 + ε - 1) * (2 * (Real.log (q₀ : ℝ)) ^ 2 + 40) ≤ ε * (2 * (Real.log (4 * Y)) ^ 2 + 40) := by
        rw [add_sub_cancel_left]
        have hlog_le : Real.log (q₀ : ℝ) ≤ Real.log (4 * Y) := Real.log_le_log hq_pos hq_le4Y
        have hlog_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₀))
        have hsq_le : (Real.log (q₀ : ℝ)) ^ 2 ≤ (Real.log (4 * Y)) ^ 2 := sq_le_sq' (by linarith) hlog_le
        exact mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
      have h3 : 1 / ((4 * Y) * Real.sqrt (4 * Y)) ≤ 1 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hq_pos (Real.sqrt_pos.mpr hq_pos))
          (mul_le_mul hq_le4Y (Real.sqrt_le_sqrt hq_le4Y) (Real.sqrt_nonneg _) (by linarith))
      exact h1.trans (h2.trans (hlip.trans h3))
    have hLeps_lo : 1 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) ≤ (DirichletCharacter.LFunction χ ((1 + ε : ℝ) : ℂ)).re := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h2 : 2 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) ≤ Real.pi / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h3 := (abs_le.mp hdiff).1
      have hsub_id : 2 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) - 1 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) =
          1 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) := by ring
      linarith
    have hL_eq := LFunction_real_eq_exp_Gfn χ hχ_ne hreal (σ := 1 + ε) (by linarith)
    have hG_lo : -(3 / 2 : ℝ) * Real.log (4 * (d₀ : ℝ)) ≤ Gfn f (1 + ε) := by
      have hlog_q : Real.log (1 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ))) = -(3 / 2 : ℝ) * Real.log (q₀ : ℝ) := by
        rw [one_div, Real.log_inv, Real.log_mul hq_pos.ne' (Real.sqrt_pos.mpr hq_pos).ne', Real.log_sqrt hq_pos.le]
        ring
      have hlog_le : Real.log (q₀ : ℝ) ≤ Real.log (4 * (d₀ : ℝ)) := Real.log_le_log hq_pos hq_le4d
      calc -(3 / 2 : ℝ) * Real.log (4 * (d₀ : ℝ))
          ≤ -(3 / 2 : ℝ) * Real.log (q₀ : ℝ) := by linarith
        _ = Real.log (1 / ((q₀ : ℝ) * Real.sqrt (q₀ : ℝ))) := hlog_q.symm
        _ ≤ Real.log ((DirichletCharacter.LFunction χ ((1 + ε : ℝ) : ℂ)).re) :=
            Real.log_le_log (by positivity) hLeps_lo
        _ = Gfn f (1 + ε) := by rw [hL_eq, Real.log_exp]
    have happrox := Gfn_approx_prime_sum hf_bd hZ_ge
    have hsum_eq : ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, f q / (q : ℝ) =
        ∑ q ∈ (Finset.Icc 1 Z).filter Nat.Prime, (chiNegDInt d₀ q : ℝ) / (q : ℝ) :=
      Finset.sum_congr rfl fun q _ => by rw [hf_eq q]
    rw [hsum_eq] at happrox
    linarith [(abs_le.mp happrox).2]

end E1081H2PartB

theorem OMA.solution : OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R2.H1 := by
  refine ⟨fun X hX => E1081H2PartB.mertens_upper_exact hX,
    E1081H2PartA.sqfreePart, E1081H2PartA.chiNegDInt,
    E1081H2PartA.sqfreePart_pos,
    E1081H2PartA.sqfreePart_squarefree,
    fun _ hn => E1081H2PartA.sqfreePart_dvd hn,
    fun _ hn hns => E1081H2PartA.two_le_sqfreePart_of_not_isSquare hn hns,
    fun _ _ hD hp hpD => E1081H2PartA.jacobiSym_neg_eq_sqfreePart hD hp hpD,
    E1081H2PartA.chiNegDInt_values,
    fun _ _ hd hp => E1081H2PartA.chiNegDInt_eq_jacobiSym_neg hd hp,
    fun _ hY _ hYZ hlip => E1081H2PartB.all_d_char_prime_sum_bounds hY hYZ hlip⟩
