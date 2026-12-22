import OMAStatements.S_mo_448408

open OMA.S_mo_448408
open Filter Topology Complex Real Set

namespace OMA.P_mo_448408

/-! ## Part 1: Complex continuants `PSeq`, `QSeq`, `WSeq` and their entire limits -/

/-- Partial numerators `a_k(s) = s^k / k!` of the continued fraction. -/
noncomputable def aSeq (s : ℂ) (k : ℕ) : ℂ :=
  s ^ k / (k.factorial : ℂ)

/-- Complex numerators `P_n(s)`. -/
noncomputable def PSeq (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | n + 2 => PSeq s (n + 1) + aSeq s (n + 2) * PSeq s n

/-- Complex denominators `Q_n(s)`. -/
noncomputable def QSeq (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1 + s
  | n + 2 => QSeq s (n + 1) + aSeq s (n + 2) * QSeq s n

/-- Difference sequence `W_n(s) = Q_n(s) - P_n(s)`. -/
noncomputable def WSeq (s : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => s
  | n + 2 => WSeq s (n + 1) + aSeq s (n + 2) * WSeq s n

lemma QSeq_eq_PSeq_add_WSeq (s : ℂ) : ∀ n : ℕ, QSeq s n = PSeq s n + WSeq s n
  | 0 => by simp [QSeq, PSeq, WSeq]
  | 1 => by simp [QSeq, PSeq, WSeq]
  | n + 2 => by
      simp only [QSeq, PSeq, WSeq, QSeq_eq_PSeq_add_WSeq s (n + 1), QSeq_eq_PSeq_add_WSeq s n]
      ring

lemma PSeq_ofReal (s : ℝ) : ∀ n : ℕ, PSeq (s : ℂ) n = (cfNum s n : ℂ)
  | 0 => by simp [PSeq, cfNum]
  | 1 => by simp [PSeq, cfNum]
  | n + 2 => by
      simp only [PSeq, cfNum, aSeq, PSeq_ofReal s (n + 1), PSeq_ofReal s n]
      push_cast
      rfl

lemma QSeq_ofReal (s : ℝ) : ∀ n : ℕ, QSeq (s : ℂ) n = (cfDen s n : ℂ)
  | 0 => by simp [QSeq, cfDen]
  | 1 => by simp [QSeq, cfDen]
  | n + 2 => by
      simp only [QSeq, cfDen, aSeq, QSeq_ofReal s (n + 1), QSeq_ofReal s n]
      push_cast
      rfl

lemma differentiable_aSeq (k : ℕ) : Differentiable ℂ (fun s => aSeq s k) :=
  (differentiable_id.pow k).div_const _

lemma differentiable_PSeq : ∀ n : ℕ, Differentiable ℂ (fun s => PSeq s n)
  | 0 => differentiable_const _
  | 1 => differentiable_const _
  | n + 2 => (differentiable_PSeq (n + 1)).add ((differentiable_aSeq (n + 2)).mul (differentiable_PSeq n))

lemma differentiable_WSeq : ∀ n : ℕ, Differentiable ℂ (fun s => WSeq s n)
  | 0 => differentiable_const _
  | 1 => differentiable_id
  | n + 2 => (differentiable_WSeq (n + 1)).add ((differentiable_aSeq (n + 2)).mul (differentiable_WSeq n))

lemma differentiable_QSeq (n : ℕ) : Differentiable ℂ (fun s => QSeq s n) := by
  have h : (fun s => QSeq s n) = (fun s => PSeq s n + WSeq s n) := funext fun s => QSeq_eq_PSeq_add_WSeq s n
  rw [h]
  exact (differentiable_PSeq n).add (differentiable_WSeq n)

/-- General Gronwall bound for solutions of `y (n+2) = y (n+1) + a (n+2) * y n`. -/
lemma rec_max_norm_le {y : ℕ → ℂ} {a : ℕ → ℂ}
    (hrec : ∀ n, y (n + 2) = y (n + 1) + a (n + 2) * y n) (n : ℕ) :
    max ‖y (n + 1)‖ ‖y n‖ ≤
      max ‖y 1‖ ‖y 0‖ * Real.exp (∑ k ∈ Finset.range n, ‖a (k + 2)‖) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ‖y (n + 2)‖ ≤ (1 + ‖a (n + 2)‖) * max ‖y (n + 1)‖ ‖y n‖ := by
      rw [hrec n]
      calc ‖y (n + 1) + a (n + 2) * y n‖
          ≤ ‖y (n + 1)‖ + ‖a (n + 2)‖ * ‖y n‖ := by
            simpa [norm_mul] using norm_add_le (y (n + 1)) (a (n + 2) * y n)
        _ ≤ max ‖y (n + 1)‖ ‖y n‖ + ‖a (n + 2)‖ * max ‖y (n + 1)‖ ‖y n‖ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = (1 + ‖a (n + 2)‖) * max ‖y (n + 1)‖ ‖y n‖ := by ring
    have hle : max ‖y (n + 2)‖ ‖y (n + 1)‖ ≤ (1 + ‖a (n + 2)‖) * max ‖y (n + 1)‖ ‖y n‖ := by
      refine max_le hstep ?_
      have h0 : 0 ≤ max ‖y (n + 1)‖ ‖y n‖ := le_trans (norm_nonneg _) (le_max_left _ _)
      have ha : 0 ≤ ‖a (n + 2)‖ := norm_nonneg _
      nlinarith [le_max_left ‖y (n + 1)‖ ‖y n‖]
    have hexp : 1 + ‖a (n + 2)‖ ≤ Real.exp ‖a (n + 2)‖ := by
      linarith [Real.add_one_le_exp ‖a (n + 2)‖]
    calc max ‖y (n + 2)‖ ‖y (n + 1)‖
        ≤ Real.exp ‖a (n + 2)‖ * max ‖y (n + 1)‖ ‖y n‖ := by
          refine le_trans hle ?_
          exact mul_le_mul_of_nonneg_right hexp (le_trans (norm_nonneg _) (le_max_left _ _))
      _ ≤ Real.exp ‖a (n + 2)‖ *
            (max ‖y 1‖ ‖y 0‖ * Real.exp (∑ k ∈ Finset.range n, ‖a (k + 2)‖)) := by
          exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = max ‖y 1‖ ‖y 0‖ * Real.exp (∑ k ∈ Finset.range (n + 1), ‖a (k + 2)‖) := by
          rw [Finset.sum_range_succ, Real.exp_add]
          ring

/-- Tail bound for a solution of `y (n+2) = y (n+1) + a (n+2) * y n` starting at index `m`. -/
lemma rec_tail_norm_le {y : ℕ → ℂ} {a : ℕ → ℂ}
    (hrec : ∀ n, y (n + 2) = y (n + 1) + a (n + 2) * y n)
    {S : ℝ} (hS : ∀ n, ∑ k ∈ Finset.range n, ‖a (k + 2)‖ ≤ S) (m k : ℕ) :
    ‖y (m + k + 1) - y (m + 1)‖ ≤
      max ‖y 1‖ ‖y 0‖ * Real.exp S * ∑ j ∈ Finset.range k, ‖a (m + j + 2)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiff : ‖y (m + k + 2) - y (m + k + 1)‖ ≤
        max ‖y 1‖ ‖y 0‖ * Real.exp S * ‖a (m + k + 2)‖ := by
      have heq : y (m + k + 2) - y (m + k + 1) = a (m + k + 2) * y (m + k) := by
        rw [hrec (m + k)]; ring
      rw [heq, norm_mul]
      have hy : ‖y (m + k)‖ ≤ max ‖y 1‖ ‖y 0‖ * Real.exp S := by
        calc ‖y (m + k)‖ ≤ max ‖y (m + k + 1)‖ ‖y (m + k)‖ := le_max_right _ _
          _ ≤ max ‖y 1‖ ‖y 0‖ * Real.exp (∑ j ∈ Finset.range (m + k), ‖a (j + 2)‖) :=
              rec_max_norm_le hrec (m + k)
          _ ≤ max ‖y 1‖ ‖y 0‖ * Real.exp S := by
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hS (m + k)))
                (le_trans (norm_nonneg _) (le_max_left _ _))
      calc ‖a (m + k + 2)‖ * ‖y (m + k)‖
          ≤ ‖a (m + k + 2)‖ * (max ‖y 1‖ ‖y 0‖ * Real.exp S) :=
            mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ = max ‖y 1‖ ‖y 0‖ * Real.exp S * ‖a (m + k + 2)‖ := by ring
    calc ‖y (m + (k + 1) + 1) - y (m + 1)‖
        = ‖(y (m + k + 2) - y (m + k + 1)) + (y (m + k + 1) - y (m + 1))‖ := by ring_nf
      _ ≤ ‖y (m + k + 2) - y (m + k + 1)‖ + ‖y (m + k + 1) - y (m + 1)‖ := norm_add_le _ _
      _ ≤ max ‖y 1‖ ‖y 0‖ * Real.exp S * ‖a (m + k + 2)‖ +
            max ‖y 1‖ ‖y 0‖ * Real.exp S * ∑ j ∈ Finset.range k, ‖a (m + j + 2)‖ :=
          add_le_add hdiff ih
      _ = max ‖y 1‖ ‖y 0‖ * Real.exp S * ∑ j ∈ Finset.range (k + 1), ‖a (m + j + 2)‖ := by
          rw [Finset.sum_range_succ]; ring

lemma norm_aSeq_le {s : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R) (k : ℕ) :
    ‖aSeq s k‖ ≤ R ^ k / (k.factorial : ℝ) := by
  have hR : 0 ≤ R := le_trans (norm_nonneg s) hs
  rw [aSeq, norm_div, norm_pow, Complex.norm_natCast]
  gcongr

lemma sum_pow_div_factorial_le_exp {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∑ k ∈ Finset.range n, R ^ k / (k.factorial : ℝ) ≤ Real.exp R := by
  simpa using Real.sum_le_exp_of_nonneg hR n

lemma sum_norm_aSeq_le_exp {s : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖aSeq s (k + 2)‖ ≤ Real.exp R := by
  have hR : 0 ≤ R := le_trans (norm_nonneg s) hs
  calc ∑ k ∈ Finset.range n, ‖aSeq s (k + 2)‖
      ≤ ∑ k ∈ Finset.range n, R ^ (k + 2) / ((k + 2).factorial : ℝ) :=
        Finset.sum_le_sum fun k _ => norm_aSeq_le hs (k + 2)
    _ = ∑ j ∈ (Finset.range n).image (fun k => k + 2), R ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
    _ ≤ ∑ j ∈ Finset.range (n + 2), R ^ j / (j.factorial : ℝ) := by
        have hsub : (Finset.range n).image (fun k => k + 2) ⊆ Finset.range (n + 2) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk ⊢; omega
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ Real.exp R := sum_pow_div_factorial_le_exp hR (n + 2)

/-- Limit function `P(s) = lim_{n → ∞} P_n(s)`. -/
noncomputable def PFun (s : ℂ) : ℂ := limUnder atTop (PSeq s)

/-- Limit function `W(s) = lim_{n → ∞} W_n(s)`. -/
noncomputable def WFun (s : ℂ) : ℂ := limUnder atTop (WSeq s)

/-- Limit function `Q(s) = P(s) + W(s) = lim_{n → ∞} Q_n(s)`. -/
noncomputable def QFun (s : ℂ) : ℂ := PFun s + WFun s

/-- Uniform Cauchy criterion for a family of solutions `Y s n` on `closedBall 0 R`. -/
lemma tendstoUniformlyOn_rec_family (Y : ℂ → ℕ → ℂ)
    (hrec : ∀ s n, Y s (n + 2) = Y s (n + 1) + aSeq s (n + 2) * Y s n)
    (R : ℝ) (hR : 0 ≤ R) (M : ℝ) (hM : 0 ≤ M)
    (hinit : ∀ s ∈ Metric.closedBall (0 : ℂ) R, max ‖Y s 1‖ ‖Y s 0‖ ≤ M) :
    TendstoUniformlyOn (fun n s => Y s n) (fun s => limUnder atTop (Y s)) atTop
      (Metric.closedBall (0 : ℂ) R) := by
  have hCauchy : UniformCauchySeqOn (fun n s => Y s n) atTop (Metric.closedBall (0 : ℂ) R) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set C : ℝ := (M + 1) * Real.exp (Real.exp R)
    have hCpos : 0 < C := by positivity
    have hsumm : Summable (fun k : ℕ => R ^ k / (k.factorial : ℝ)) := Real.summable_pow_div_factorial R
    have htend : Tendsto (fun N => ∑' k : ℕ, R ^ (N + k) / ((N + k).factorial : ℝ)) atTop (𝓝 0) := by
      have h1 := tendsto_sum_nat_add (fun k : ℕ => R ^ k / (k.factorial : ℝ))
      simpa only [add_comm] using h1
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N0, hN0⟩ := htend (ε / (2 * C)) (by positivity)
    refine ⟨N0 + 1, fun m hm n hn s hs => ?_⟩
    have hsR : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
    have hbound : ∀ a b, N0 + 1 ≤ a → a ≤ b → dist (Y s b) (Y s a) < ε := by
      intro a b ha hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le ha
      have htail := rec_tail_norm_le (hrec s) (fun j => sum_norm_aSeq_le_exp hsR j) (N0 + m') k
      have hsum_le : ∑ j ∈ Finset.range k, ‖aSeq s (N0 + m' + j + 2)‖ ≤
          ∑' j : ℕ, R ^ (N0 + j) / ((N0 + j).factorial : ℝ) := by
        calc ∑ j ∈ Finset.range k, ‖aSeq s (N0 + m' + j + 2)‖
            ≤ ∑ j ∈ Finset.range k, R ^ (N0 + m' + j + 2) / ((N0 + m' + j + 2).factorial : ℝ) :=
              Finset.sum_le_sum fun j _ => norm_aSeq_le hsR _
          _ ≤ ∑ j ∈ Finset.range (k + m' + 2), R ^ (N0 + j) / ((N0 + j).factorial : ℝ) := by
              have hsub : (Finset.range k).image (fun j => m' + j + 2) ⊆ Finset.range (k + m' + 2) := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                rw [Finset.mem_range] at hj ⊢; omega
              have heq : ∑ j ∈ Finset.range k, R ^ (N0 + m' + j + 2) / ((N0 + m' + j + 2).factorial : ℝ) =
                  ∑ j ∈ (Finset.range k).image (fun j => m' + j + 2), R ^ (N0 + j) / ((N0 + j).factorial : ℝ) := by
                rw [Finset.sum_image (fun x _ y _ h => by omega)]
                refine Finset.sum_congr rfl fun j _ => ?_
                have : N0 + (m' + j + 2) = N0 + m' + j + 2 := by omega
                rw [this]
              rw [heq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ ∑' j : ℕ, R ^ (N0 + j) / ((N0 + j).factorial : ℝ) := by
              have hsh : Summable (fun j : ℕ => R ^ (N0 + j) / ((N0 + j).factorial : ℝ)) := by
                simpa [add_comm] using (summable_nat_add_iff N0).mpr hsumm
              exact hsh.sum_le_tsum _ fun _ _ => by positivity
      have hsmall : ∑' j : ℕ, R ^ (N0 + j) / ((N0 + j).factorial : ℝ) < ε / (2 * C) := by
        have := hN0 N0 le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at this
        exact this
      have hi1 : N0 + 1 + m' + k = N0 + m' + k + 1 := by omega
      have hi2 : N0 + 1 + m' = N0 + m' + 1 := by omega
      rw [dist_eq_norm, hi1, hi2]
      calc ‖Y s (N0 + m' + k + 1) - Y s (N0 + m' + 1)‖
          ≤ max ‖Y s 1‖ ‖Y s 0‖ * Real.exp (Real.exp R) *
              ∑ j ∈ Finset.range k, ‖aSeq s (N0 + m' + j + 2)‖ := htail
        _ ≤ C * (ε / (2 * C)) := by
            have h1 : max ‖Y s 1‖ ‖Y s 0‖ * Real.exp (Real.exp R) ≤ C := by
              have := hinit s hs
              have hexp : 0 ≤ Real.exp (Real.exp R) := (Real.exp_pos _).le
              dsimp only [C]; nlinarith
            have h2 : ∑ j ∈ Finset.range k, ‖aSeq s (N0 + m' + j + 2)‖ ≤ ε / (2 * C) :=
              le_trans hsum_le hsmall.le
            exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => norm_nonneg _) hCpos.le
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]; exact hbound m n hm hmn
    · exact hbound n m hn hnm
  refine hCauchy.tendstoUniformlyOn_of_tendsto fun s hs => ?_
  have hc : CauchySeq (Y s) := hCauchy.cauchySeq hs
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  rwa [hL.limUnder_eq]

lemma tendstoUniformlyOn_PSeq (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun n s => PSeq s n) PFun atTop (Metric.closedBall (0 : ℂ) R) := by
  refine tendstoUniformlyOn_rec_family PSeq (fun _ _ => rfl) R hR 1 zero_le_one ?_
  intro s _; simp [PSeq]

lemma tendstoUniformlyOn_WSeq (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun n s => WSeq s n) WFun atTop (Metric.closedBall (0 : ℂ) R) := by
  refine tendstoUniformlyOn_rec_family WSeq (fun _ _ => rfl) R hR R hR ?_
  intro s hs
  have hsR : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
  simp [WSeq, hsR]

lemma tendsto_PSeq (s : ℂ) : Tendsto (PSeq s) atTop (𝓝 (PFun s)) :=
  (tendstoUniformlyOn_PSeq ‖s‖ (norm_nonneg s)).tendsto_at (by simp [Metric.mem_closedBall])

lemma tendsto_WSeq (s : ℂ) : Tendsto (WSeq s) atTop (𝓝 (WFun s)) :=
  (tendstoUniformlyOn_WSeq ‖s‖ (norm_nonneg s)).tendsto_at (by simp [Metric.mem_closedBall])

lemma tendsto_QSeq (s : ℂ) : Tendsto (QSeq s) atTop (𝓝 (QFun s)) := by
  have h : QSeq s = fun n => PSeq s n + WSeq s n := funext (QSeq_eq_PSeq_add_WSeq s)
  rw [h, QFun]
  exact (tendsto_PSeq s).add (tendsto_WSeq s)

lemma differentiable_PFun : Differentiable ℂ PFun := by
  intro z
  set R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  have hu : TendstoLocallyUniformlyOn (fun n s => PSeq s n) PFun atTop (Metric.ball 0 R) :=
    ((tendstoUniformlyOn_PSeq R hR).mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hdiff : DifferentiableOn ℂ PFun (Metric.ball 0 R) :=
    hu.differentiableOn (Eventually.of_forall fun n => (differentiable_PSeq n).differentiableOn) Metric.isOpen_ball
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, R]))

lemma differentiable_WFun : Differentiable ℂ WFun := by
  intro z
  set R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  have hu : TendstoLocallyUniformlyOn (fun n s => WSeq s n) WFun atTop (Metric.ball 0 R) :=
    ((tendstoUniformlyOn_WSeq R hR).mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hdiff : DifferentiableOn ℂ WFun (Metric.ball 0 R) :=
    hu.differentiableOn (Eventually.of_forall fun n => (differentiable_WSeq n).differentiableOn) Metric.isOpen_ball
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, R]))

lemma differentiable_QFun : Differentiable ℂ QFun :=
  differentiable_PFun.add differentiable_WFun

lemma PFun_ofReal_im (s : ℝ) : (PFun (s : ℂ)).im = 0 := by
  have h := (Complex.continuous_im.tendsto _).comp (tendsto_PSeq (s : ℂ))
  have h0 : (fun n => (PSeq (s : ℂ) n).im) = fun _ => (0 : ℝ) := by
    ext n; simp [PSeq_ofReal]
  rw [Function.comp_def, h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

lemma QFun_ofReal_im (s : ℝ) : (QFun (s : ℂ)).im = 0 := by
  have h := (Complex.continuous_im.tendsto _).comp (tendsto_QSeq (s : ℂ))
  have h0 : (fun n => (QSeq (s : ℂ) n).im) = fun _ => (0 : ℝ) := by
    ext n; simp [QSeq_ofReal]
  rw [Function.comp_def, h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

lemma WFun_ofReal_im (s : ℝ) : (WFun (s : ℂ)).im = 0 := by
  have h : (QFun (s : ℂ)).im = (PFun (s : ℂ)).im + (WFun (s : ℂ)).im := rfl
  rw [QFun_ofReal_im, PFun_ofReal_im] at h
  linarith

lemma tendsto_cfNum (s : ℝ) : Tendsto (cfNum s) atTop (𝓝 (PFun (s : ℂ)).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_PSeq (s : ℂ))
  simpa [Function.comp_def, PSeq_ofReal] using h

lemma tendsto_cfDen (s : ℝ) : Tendsto (cfDen s) atTop (𝓝 (QFun (s : ℂ)).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_QSeq (s : ℂ))
  simpa [Function.comp_def, QSeq_ofReal] using h

lemma cfDen_not_both_zero {s : ℝ} (hs : s ≠ 0) :
    ∀ n : ℕ, cfDen s n ≠ 0 ∨ cfDen s (n + 1) ≠ 0
  | 0 => Or.inl (by simp [cfDen])
  | n + 1 => by
    by_cases h1 : cfDen s (n + 1) = 0
    · right
      intro h2
      have hrec : cfDen s (n + 2) = cfDen s (n + 1) + (s ^ (n + 2) / ((n + 2).factorial : ℝ)) * cfDen s n := rfl
      rw [h1, h2, zero_add] at hrec
      have ha : s ^ (n + 2) / ((n + 2).factorial : ℝ) ≠ 0 := by positivity
      have h0 : cfDen s n = 0 := by
        rcases mul_eq_zero.mp hrec.symm with h | h
        · exact absurd h ha
        · exact h
      rcases cfDen_not_both_zero hs n with hn | hn1
      · exact hn h0
      · exact hn1 h1
    · exact Or.inl h1

lemma hasCFLimit_and_cfValue_of_QFun_ne_zero {s : ℝ} (hQ : (QFun (s : ℂ)).re ≠ 0) :
    HasCFLimit s ∧ cfValue s = (PFun (s : ℂ)).re / (QFun (s : ℂ)).re := by
  have ht : Tendsto (cfConvergent s) atTop (𝓝 ((PFun (s : ℂ)).re / (QFun (s : ℂ)).re)) :=
    (tendsto_cfNum s).div (tendsto_cfDen s) hQ
  exact ⟨⟨_, ht⟩, ht.limUnder_eq⟩

lemma not_hasCFLimit_of_QFun_eq_zero {s : ℝ} (hs : s ≠ 0)
    (hQ : (QFun (s : ℂ)).re = 0) (hP : (PFun (s : ℂ)).re ≠ 0) :
    ¬ HasCFLimit s := by
  rintro ⟨L, hL⟩
  have hmul : Tendsto (fun n => cfConvergent s n * cfDen s n) atTop (𝓝 (L * 0)) := by
    rw [← hQ]
    exact hL.mul (tendsto_cfDen s)
  rw [mul_zero] at hmul
  have hsub : ∀ N : ℕ, ∃ n ≥ N, cfDen s n ≠ 0 := fun N => by
    rcases cfDen_not_both_zero hs N with h | h
    · exact ⟨N, le_rfl, h⟩
    · exact ⟨N + 1, Nat.le_succ N, h⟩
  have hP0 : (PFun (s : ℂ)).re = 0 := by
    by_contra hne
    set ε := |(PFun (s : ℂ)).re| / 2
    have hε : 0 < ε := by positivity
    rw [Metric.tendsto_atTop] at hmul
    have hP_t := Metric.tendsto_atTop.mp (tendsto_cfNum s) ε hε
    obtain ⟨N1, hN1⟩ := hmul ε hε
    obtain ⟨N2, hN2⟩ := hP_t
    obtain ⟨n, hn, hden⟩ := hsub (max N1 N2)
    have h1 := hN1 n (le_trans (le_max_left _ _) hn)
    have h2 := hN2 n (le_trans (le_max_right _ _) hn)
    have heq : cfConvergent s n * cfDen s n = cfNum s n := by
      simp [cfConvergent, div_mul_cancel₀ _ hden]
    rw [heq, Real.dist_eq, sub_zero] at h1
    rw [Real.dist_eq] at h2
    have htri : |(PFun (s : ℂ)).re| ≤ |cfNum s n| + |cfNum s n - (PFun (s : ℂ)).re| := by
      have hsub_le := abs_sub_abs_le_abs_sub (PFun (s : ℂ)).re (cfNum s n)
      rw [abs_sub_comm] at hsub_le
      linarith
    dsimp only [ε] at h1 h2
    linarith
  exact hP hP0

/-! ## Part 2: Universal theta functions `thetaN`, `thetaD`, `gFun` and analytic bounds -/

/-- Numerator theta series `N(θ) = ∑_{j ∈ ℤ} (-1)^j exp(-(j + θ/2)^2)`. -/
noncomputable def thetaN (θ : ℂ) : ℂ :=
  ∑' j : ℤ, ((-1 : ℂ) ^ j) * Complex.exp (-((j : ℂ) + θ / 2) ^ 2)

/-- Denominator theta series `D(θ) = ∑_{j ∈ ℤ} exp(-(j + (θ - 1)/2)^2)`. -/
noncomputable def thetaD (θ : ℂ) : ℂ :=
  ∑' j : ℤ, Complex.exp (-((j : ℂ) + (θ - 1) / 2) ^ 2)

/-- Universal periodic function `g(θ) = -e^{3/4} N(θ) / D(θ)`. -/
noncomputable def gFun (θ : ℂ) : ℂ :=
  -Complex.exp (3 / 4 : ℂ) * (thetaN θ / thetaD θ)

lemma neg_one_zpow_neg (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg]
  have h : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have : n + n = 2 * n := by ring
    rw [this, zpow_mul]
    norm_num
  exact inv_eq_of_mul_eq_one_right h

lemma cexp_I_pi_int (n : ℤ) : Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
  have h1 : Complex.I * (Real.pi : ℂ) * (n : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma thetaD_poisson (θ : ℂ) :
    thetaD θ = (Real.sqrt Real.pi : ℂ) *
      ∑' n : ℤ, ((-1 : ℂ) ^ n) * Complex.exp (-((Real.pi : ℂ) ^ 2) * (n : ℂ) ^ 2 +
        Complex.I * (Real.pi : ℂ) * (n : ℂ) * θ) := by
  have hpi_pos : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hq := Complex.tsum_exp_neg_quadratic (a := (Real.pi : ℂ)) hpi_pos (Complex.I * (1 - θ) / 2)
  have hsqrt : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hsqrt] at hq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / (Real.pi : ℂ) *
      ((n : ℂ) + Complex.I * (Complex.I * (1 - θ) / 2)) ^ 2)) = thetaD θ := by
    unfold thetaD
    refine tsum_congr fun n => ?_
    congr 1
    rw [neg_div, div_self hpi_ne]
    have hI2 : Complex.I * (Complex.I * (1 - θ) / 2) = (θ - 1) / 2 := by
      calc Complex.I * (Complex.I * (1 - θ) / 2) = (Complex.I ^ 2) * (1 - θ) / 2 := by ring
        _ = (-1) * (1 - θ) / 2 := by rw [Complex.I_sq]
        _ = (θ - 1) / 2 := by ring
    rw [hI2]
    ring
  rw [hrhs] at hq
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hD : thetaD θ = (Real.sqrt Real.pi : ℂ) *
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (Real.pi : ℂ) * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * (Complex.I * (1 - θ) / 2) * (n : ℂ)) := by
    rw [hq, ← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul]
  rw [hD]
  congr 1
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [← neg_one_zpow_neg n, ← cexp_I_pi_int (-n), ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma thetaN_poisson (θ : ℂ) :
    thetaN θ = (Real.sqrt Real.pi : ℂ) *
      ∑' n : ℤ, Complex.exp (-((Real.pi : ℂ) ^ 2) * ((n : ℂ) - 1 / 2) ^ 2 +
        Complex.I * (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) * θ) := by
  have ha_pos : (0 : ℝ) < (1 / (Real.pi : ℂ)).re := by
    have : (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
    exact one_div_pos.mpr Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq := Complex.tsum_exp_neg_quadratic (a := (1 / (Real.pi : ℂ))) ha_pos
    (Complex.I / 2 - θ / (2 * (Real.pi : ℂ)))
  have hsqrt : (1 : ℂ) / ((1 / (Real.pi : ℂ)) ^ (1 / 2 : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
    have h1 : (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h1, h12, ← Complex.ofReal_cpow (one_div_nonneg.mpr Real.pi_pos.le)]
    have h2 : (1 / Real.pi) ^ (1 / 2 : ℝ) = (Real.sqrt Real.pi)⁻¹ := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow Real.pi_pos.le]
    rw [h2]
    push_cast
    rw [one_div, inv_inv]
  have hlhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (1 / (Real.pi : ℂ)) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * (Complex.I / 2 - θ / (2 * (Real.pi : ℂ))) * (n : ℂ))) =
      Complex.exp (θ ^ 2 / 4) * thetaN θ := by
    unfold thetaN
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← cexp_I_pi_int n, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hpi_ne]
    ring
  have hrhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / (1 / (Real.pi : ℂ)) *
      ((n : ℂ) + Complex.I * (Complex.I / 2 - θ / (2 * (Real.pi : ℂ)))) ^ 2)) =
      Complex.exp (θ ^ 2 / 4) *
        ∑' n : ℤ, Complex.exp (-((Real.pi : ℂ) ^ 2) * ((n : ℂ) - 1 / 2) ^ 2 +
          Complex.I * (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) * θ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Complex.exp_add]
    congr 1
    have hI2 : Complex.I * (Complex.I / 2 - θ / (2 * (Real.pi : ℂ))) =
        -1 / 2 - Complex.I * θ / (2 * (Real.pi : ℂ)) := by
      calc Complex.I * (Complex.I / 2 - θ / (2 * (Real.pi : ℂ)))
          = Complex.I ^ 2 / 2 - Complex.I * θ / (2 * (Real.pi : ℂ)) := by ring
        _ = -1 / 2 - Complex.I * θ / (2 * (Real.pi : ℂ)) := by rw [Complex.I_sq]
    rw [hI2]
    field_simp [hpi_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hlhs, hrhs] at hq
  have hexp_ne : Complex.exp (θ ^ 2 / 4) ≠ 0 := Complex.exp_ne_zero _
  have hq2 : Complex.exp (θ ^ 2 / 4) * thetaN θ =
      Complex.exp (θ ^ 2 / 4) * ((Real.sqrt Real.pi : ℂ) *
        ∑' n : ℤ, Complex.exp (-((Real.pi : ℂ) ^ 2) * ((n : ℂ) - 1 / 2) ^ 2 +
          Complex.I * (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) * θ)) := by
    calc Complex.exp (θ ^ 2 / 4) * thetaN θ
        = 1 / (1 / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) *
            (Complex.exp (θ ^ 2 / 4) *
              ∑' n : ℤ, Complex.exp (-((Real.pi : ℂ) ^ 2) * ((n : ℂ) - 1 / 2) ^ 2 +
                Complex.I * (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) * θ)) := hq
      _ = Complex.exp (θ ^ 2 / 4) * ((Real.sqrt Real.pi : ℂ) *
            ∑' n : ℤ, Complex.exp (-((Real.pi : ℂ) ^ 2) * ((n : ℂ) - 1 / 2) ^ 2 +
              Complex.I * (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) * θ)) := by
          rw [hsqrt]; ring
  exact mul_left_cancel₀ hexp_ne hq2

lemma thetaD_add_two (θ : ℂ) : thetaD (θ + 2) = thetaD θ := by
  unfold thetaD
  rw [← Equiv.tsum_eq (Equiv.addRight (-1 : ℤ))]
  refine tsum_congr fun j => ?_
  change Complex.exp (-(((j + (-1 : ℤ) : ℤ) : ℂ) + (θ + 2 - 1) / 2) ^ 2) =
      Complex.exp (-((j : ℂ) + (θ - 1) / 2) ^ 2)
  push_cast
  congr 2; ring

lemma thetaN_add_two (θ : ℂ) : thetaN (θ + 2) = -thetaN θ := by
  unfold thetaN
  rw [← tsum_neg, ← Equiv.tsum_eq (Equiv.addRight (-1 : ℤ))]
  refine tsum_congr fun j => ?_
  change ((-1 : ℂ) ^ (j + (-1 : ℤ))) * Complex.exp (-(((j + (-1 : ℤ) : ℤ) : ℂ) + (θ + 2) / 2) ^ 2) =
      -(((-1 : ℂ) ^ j) * Complex.exp (-((j : ℂ) + θ / 2) ^ 2))
  have hsign : (-1 : ℂ) ^ (j + (-1 : ℤ)) = -((-1 : ℂ) ^ j) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
  rw [hsign, neg_mul]
  push_cast
  congr 3; ring

lemma thetaD_neg (θ : ℂ) : thetaD (-θ) = thetaD θ := by
  unfold thetaD
  rw [← Equiv.tsum_eq ((Equiv.neg ℤ).trans (Equiv.addRight (1 : ℤ)))]
  refine tsum_congr fun j => ?_
  change Complex.exp (-(((-j + 1 : ℤ) : ℂ) + (-θ - 1) / 2) ^ 2) =
      Complex.exp (-((j : ℂ) + (θ - 1) / 2) ^ 2)
  push_cast
  congr 1; ring

lemma thetaN_neg (θ : ℂ) : thetaN (-θ) = thetaN θ := by
  unfold thetaN
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun j => ?_
  simp only [Equiv.neg_apply, Int.cast_neg, neg_one_zpow_neg]
  congr 2; ring

lemma gFun_add_two (θ : ℂ) : gFun (θ + 2) = -gFun θ := by
  simp only [gFun, thetaN_add_two, thetaD_add_two]
  ring

lemma gFun_add_four (θ : ℂ) : gFun (θ + 4) = gFun θ := by
  have : θ + 4 = (θ + 2) + 2 := by ring
  rw [this, gFun_add_two, gFun_add_two, neg_neg]

lemma gFun_neg (θ : ℂ) : gFun (-θ) = gFun θ := by
  simp [gFun, thetaN_neg, thetaD_neg]

lemma gFun_add_two_mul_int (θ : ℂ) (m : ℤ) : gFun (θ + 2 * (m : ℂ)) = (-1 : ℂ) ^ m * gFun θ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : θ + 2 * (((k : ℤ) + 1 : ℤ) : ℂ) = (θ + 2 * ((k : ℤ) : ℂ)) + 2 := by push_cast; ring
    rw [h1, gFun_add_two, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  | pred k ih =>
    have h1 : θ + 2 * ((-(k : ℤ) : ℤ) : ℂ) = (θ + 2 * ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 2 := by push_cast; ring
    have h2 := gFun_add_two (θ + 2 * ((-(k : ℤ) - 1 : ℤ) : ℂ))
    rw [← h1, ih] at h2
    have h3 : gFun (θ + 2 * ((-(k : ℤ) - 1 : ℤ) : ℂ)) = -((-1 : ℂ) ^ (-(k : ℤ)) * gFun θ) := by
      simpa using congrArg Neg.neg h2.symm
    rw [h3]
    have h4 : (-1 : ℂ) ^ (-(k : ℤ) - 1) = -((-1 : ℂ) ^ (-(k : ℤ))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    rw [h4]; ring

lemma thetaN_ofReal_im (t : ℝ) : (thetaN (t : ℂ)).im = 0 := by
  unfold thetaN
  have hterm : ∀ j : ℤ, (((-1 : ℂ) ^ j) * Complex.exp (-((j : ℂ) + (t : ℂ) / 2) ^ 2)) =
      ((((-1 : ℝ) ^ j) * Real.exp (-((j : ℝ) + t / 2) ^ 2) : ℝ) : ℂ) := fun j => by
    push_cast; rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_im]

lemma thetaD_ofReal_im (t : ℝ) : (thetaD (t : ℂ)).im = 0 := by
  unfold thetaD
  have hterm : ∀ j : ℤ, Complex.exp (-((j : ℂ) + ((t : ℂ) - 1) / 2) ^ 2) =
      ((Real.exp (-((j : ℝ) + (t - 1) / 2) ^ 2) : ℝ) : ℂ) := fun j => by
    push_cast; rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_im]

lemma gFun_ofReal_im (t : ℝ) : (gFun (t : ℂ)).im = 0 := by
  unfold gFun
  have hN : thetaN (t : ℂ) = ((thetaN (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [thetaN_ofReal_im])
  have hD : thetaD (t : ℂ) = ((thetaD (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [thetaD_ofReal_im])
  have hE : Complex.exp (3 / 4 : ℂ) = ((Real.exp (3 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; norm_num
  rw [hN, hD, hE]
  norm_cast

/-! ### Fourier-series remainders `deltaD`, `deltaN`, holomorphy, and derivative bounds -/

noncomputable def deltaD (θ : ℂ) : ℂ :=
  ∑' k : ℕ, 2 * ((-1 : ℂ) ^ (k + 1)) *
    Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
    Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)

noncomputable def deltaN (θ : ℂ) : ℂ :=
  ∑' k : ℕ, Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ))) *
    Complex.cos ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)

lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp, mul_I_re]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp, mul_I_re, neg_im, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div]; norm_num
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by linarith
    _ = Real.exp |w.im| := by ring

lemma rexp_neg_one_le_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact inv_anti₀ (by norm_num) h2

lemma rexp_neg_nat_le (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
  have h : Real.exp (-(m : ℝ)) = (Real.exp (-1 : ℝ)) ^ m := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le rexp_neg_one_le_half m

lemma deltaD_term_norm_le {B : ℝ} (_hB : 0 ≤ B) {θ : ℂ} (hθ : |θ.im| ≤ B) (k : ℕ) :
    ‖2 * ((-1 : ℂ) ^ (k + 1)) *
      Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
      Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖ ≤
    2 * Real.exp (-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * B) := by
  have hcos : ‖Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖ ≤
      Real.exp (Real.pi * ((k + 1 : ℕ) : ℝ) * B) := by
    refine le_trans (norm_cos_le_exp_abs_im _) (Real.exp_le_exp.mpr ?_)
    have him : ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ).im =
        Real.pi * ((k + 1 : ℕ) : ℝ) * θ.im := by
      have : (Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) = ((Real.pi * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this]
      simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hθ (by positivity)
  have hexp : ‖Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    have : -((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2 =
        ((-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_ofNat, hexp, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) (by norm_num)

lemma deltaN_term_norm_le {B : ℝ} (_hB : 0 ≤ B) {θ : ℂ} (hθ : |θ.im| ≤ B) (k : ℕ) :
    ‖Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ))) *
      Complex.cos ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)‖ ≤
    Real.exp (-Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
      (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * B) := by
  have hcos : ‖Complex.cos ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)‖ ≤
      Real.exp ((((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * B) := by
    refine le_trans (norm_cos_le_exp_abs_im _) (Real.exp_le_exp.mpr ?_)
    have him : ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ).im =
        (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * θ.im := by
      have : ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ)) =
          (((((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hθ (by positivity)
  have hexp : ‖Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ)))‖ =
      Real.exp (-Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ))) := by
    rw [Complex.norm_exp]
    congr 1
    have : -((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ)) =
        ((-Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [norm_mul, hexp, Real.exp_add]
  gcongr

lemma summable_exp_neg_quad (a b c : ℝ) (ha : 0 < a) :
    Summable (fun k : ℕ => Real.exp (-a * (k : ℝ) ^ 2 + b * (k : ℝ) + c)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((|b| + 2) / a + |c| + 1)
  refine (summable_nat_add_iff N).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
  have hcast : ((k + N : ℕ) : ℝ) = (k : ℝ) + (N : ℝ) := by push_cast; ring
  have h1 : (|b| + 2) / a + |c| + 1 < (N : ℝ) := hN
  have hN_ge_c : |c| ≤ (N : ℝ) := by
    have : 0 ≤ (|b| + 2) / a := by positivity
    linarith
  have haN : |b| + 2 < a * (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left h1 ha
    rw [mul_add, mul_add, mul_div_cancel₀ _ ha.ne'] at hmul
    nlinarith [abs_nonneg c]
  have hle : -a * ((k + N : ℕ) : ℝ) ^ 2 + b * ((k + N : ℕ) : ℝ) + c ≤ -(k : ℝ) := by
    rw [hcast]
    have hb : b * ((k : ℝ) + (N : ℝ)) ≤ |b| * ((k : ℝ) + (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)
    have hc : c ≤ |c| := le_abs_self c
    have hkn : (N : ℝ) ≤ (k : ℝ) + (N : ℝ) := by linarith
    have hkn_pos : 0 ≤ (k : ℝ) + (N : ℝ) := by positivity
    have h1' : (|b| + 2) * ((k : ℝ) + (N : ℝ)) ≤ a * ((k : ℝ) + (N : ℝ)) ^ 2 := by
      have : a * (N : ℝ) ≤ a * ((k : ℝ) + (N : ℝ)) := by nlinarith
      nlinarith
    nlinarith
  exact le_trans (Real.exp_le_exp.mpr hle) (rexp_neg_nat_le k)

lemma summable_exp_neg_pi_sq_quad (B : ℝ) :
    Summable (fun k : ℕ => Real.exp (-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * B)) := by
  have h := summable_exp_neg_quad (Real.pi ^ 2) (Real.pi * B - 2 * Real.pi ^ 2) (Real.pi * B - Real.pi ^ 2) (by positivity)
  refine h.congr fun k => ?_
  congr 1; push_cast; ring

lemma summable_exp_neg_pi_sq_N (B : ℝ) :
    Summable (fun k : ℕ => Real.exp (-Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
      (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * B)) := by
  have h := summable_exp_neg_quad (Real.pi ^ 2) (Real.pi * B - 3 * Real.pi ^ 2) (3 / 2 * Real.pi * B - 2 * Real.pi ^ 2) (by positivity)
  refine h.congr fun k => ?_
  congr 1; push_cast; ring

lemma thetaD_eq_sqrt_pi_mul_one_add_deltaD (θ : ℂ) :
    thetaD θ = (Real.sqrt Real.pi : ℂ) * (1 + deltaD θ) := by
  rw [thetaD_poisson]
  congr 1
  set f : ℤ → ℂ := fun n => ((-1 : ℂ) ^ n) *
      Complex.exp (-((Real.pi : ℂ) ^ 2) * (n : ℂ) ^ 2 + Complex.I * (Real.pi : ℂ) * (n : ℂ) * θ)
  have hf_summ : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_exp_neg_quad (Real.pi ^ 2) (Real.pi * |θ.im|) 0 (by positivity))
      dsimp only [f]
      rw [norm_mul, zpow_natCast, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-((Real.pi : ℂ) ^ 2) * ((k : ℕ) : ℂ) ^ 2 +
          Complex.I * (Real.pi : ℂ) * ((k : ℕ) : ℂ) * θ).re =
          -Real.pi ^ 2 * (k : ℝ) ^ 2 - Real.pi * (k : ℝ) * θ.im := by
        have h1 : -((Real.pi : ℂ) ^ 2) * ((k : ℕ) : ℂ) ^ 2 +
            Complex.I * (Real.pi : ℂ) * ((k : ℕ) : ℂ) * θ =
            ((-Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) +
            (((Real.pi * (k : ℝ) : ℝ) : ℂ) * (Complex.I * θ)) := by push_cast; ring
        rw [h1, add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_mul_re]
        ring
      rw [Int.cast_natCast, hre]
      have h1 : -θ.im ≤ |θ.im| := neg_le_abs θ.im
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul : Real.pi * (k : ℝ) * (-θ.im) ≤ Real.pi * (k : ℝ) * |θ.im| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_exp_neg_quad (Real.pi ^ 2) (Real.pi * |θ.im|) 0 (by positivity))
      dsimp only [f]
      rw [norm_mul, neg_one_zpow_neg, zpow_natCast, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-((Real.pi : ℂ) ^ 2) * (-(k : ℕ) : ℂ) ^ 2 +
          Complex.I * (Real.pi : ℂ) * (-(k : ℕ) : ℂ) * θ).re =
          -Real.pi ^ 2 * (k : ℝ) ^ 2 + Real.pi * (k : ℝ) * θ.im := by
        have h1 : -((Real.pi : ℂ) ^ 2) * (-(k : ℕ) : ℂ) ^ 2 +
            Complex.I * (Real.pi : ℂ) * (-(k : ℕ) : ℂ) * θ =
            ((-Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) +
            (((-Real.pi * (k : ℝ) : ℝ) : ℂ) * (Complex.I * θ)) := by push_cast; ring
        rw [h1, add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_mul_re]
        ring
      rw [Int.cast_neg, Int.cast_natCast, hre]
      have h1 : θ.im ≤ |θ.im| := le_abs_self θ.im
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul : Real.pi * (k : ℝ) * θ.im ≤ Real.pi * (k : ℝ) * |θ.im| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
  have hsplit : (∑' n : ℤ, f n) = f 0 + ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-(k + 1 : ℕ) : ℤ)) := by
    have h1 := tsum_of_nat_of_neg_add_one (hf_summ.comp_injective Int.ofNat_injective)
      (hf_summ.comp_injective fun a b h => by omega)
    have h0 : (∑' n : ℕ, f (n : ℤ)) = f 0 + ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) :=
      (hf_summ.comp_injective Int.ofNat_injective).tsum_eq_zero_add
    have hs1 : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr (hf_summ.comp_injective Int.ofNat_injective)
    have hs2 : Summable (fun k : ℕ => f (-(k + 1 : ℕ) : ℤ)) :=
      hf_summ.comp_injective fun a b h => by omega
    rw [h1, h0, add_assoc, hs1.tsum_add hs2]
    congr 2
  rw [hsplit]
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0, deltaD]
  congr 1
  refine tsum_congr fun k => ?_
  dsimp only [f]
  rw [neg_one_zpow_neg, zpow_natCast, Complex.cos]
  have hpos_e : Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2 +
      Complex.I * (Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ) =
      Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
      Complex.exp (((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hneg_e : Complex.exp (-((Real.pi : ℂ) ^ 2) * ((-(k + 1 : ℕ) : ℤ) : ℂ) ^ 2 +
      Complex.I * (Real.pi : ℂ) * ((-(k + 1 : ℕ) : ℤ) : ℂ) * θ) =
      Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
      Complex.exp (-(((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hneg_cos : Complex.exp (-((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ) * Complex.I) =
      Complex.exp (-(((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ) * Complex.I)) := by congr 1; ring
  rw [Int.cast_natCast, hpos_e, hneg_e, hneg_cos]
  ring

lemma thetaN_eq_factor_mul_cos_add_deltaN (θ : ℂ) :
    thetaN θ = 2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (-((Real.pi : ℂ) ^ 2) / 4) *
      (Complex.cos ((Real.pi : ℂ) / 2 * θ) + deltaN θ) := by
  rw [thetaN_poisson]
  set f : ℤ → ℂ := fun n => Complex.exp (-((Real.pi : ℂ) ^ 2) * ((n : ℂ) - 1 / 2) ^ 2 +
      Complex.I * (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) * θ)
  have hf_summ : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_exp_neg_quad (Real.pi ^ 2) (Real.pi ^ 2 + Real.pi * |θ.im|) (Real.pi * |θ.im|) (by positivity))
      dsimp only [f]
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-((Real.pi : ℂ) ^ 2) * (((k : ℕ) : ℂ) - 1 / 2) ^ 2 +
          Complex.I * (Real.pi : ℂ) * (((k : ℕ) : ℂ) - 1 / 2) * θ).re =
          -Real.pi ^ 2 * ((k : ℝ) - 1 / 2) ^ 2 - Real.pi * ((k : ℝ) - 1 / 2) * θ.im := by
        have h1 : -((Real.pi : ℂ) ^ 2) * (((k : ℕ) : ℂ) - 1 / 2) ^ 2 +
            Complex.I * (Real.pi : ℂ) * (((k : ℕ) : ℂ) - 1 / 2) * θ =
            ((-Real.pi ^ 2 * ((k : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) +
            (((Real.pi * ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * (Complex.I * θ)) := by push_cast; ring
        rw [h1, add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_mul_re]
        ring
      rw [Int.cast_natCast, hre]
      have h1 : -((k : ℝ) - 1 / 2) * θ.im ≤ ((k : ℝ) + 1) * |θ.im| := by
        calc -((k : ℝ) - 1 / 2) * θ.im = -(((k : ℝ) - 1 / 2) * θ.im) := by ring
          _ ≤ |((k : ℝ) - 1 / 2) * θ.im| := neg_le_abs _
          _ = |(k : ℝ) - 1 / 2| * |θ.im| := abs_mul _ _
          _ ≤ ((k : ℝ) + 1) * |θ.im| := by
              gcongr; rw [abs_le]; constructor <;> linarith
      nlinarith [Real.pi_pos]
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_exp_neg_quad (Real.pi ^ 2) (Real.pi * |θ.im|) (Real.pi * |θ.im|) (by positivity))
      dsimp only [f]
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-((Real.pi : ℂ) ^ 2) * ((-(k : ℕ) : ℂ) - 1 / 2) ^ 2 +
          Complex.I * (Real.pi : ℂ) * ((-(k : ℕ) : ℂ) - 1 / 2) * θ).re =
          -Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 + Real.pi * ((k : ℝ) + 1 / 2) * θ.im := by
        have h1 : -((Real.pi : ℂ) ^ 2) * ((-(k : ℕ) : ℂ) - 1 / 2) ^ 2 +
            Complex.I * (Real.pi : ℂ) * ((-(k : ℕ) : ℂ) - 1 / 2) * θ =
            ((-Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) +
            (((-Real.pi * ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * (Complex.I * θ)) := by push_cast; ring
        rw [h1, add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_mul_re]
        ring
      rw [Int.cast_neg, Int.cast_natCast, hre]
      have h1 : ((k : ℝ) + 1 / 2) * θ.im ≤ ((k : ℝ) + 1) * |θ.im| := by
        calc ((k : ℝ) + 1 / 2) * θ.im ≤ ((k : ℝ) + 1 / 2) * |θ.im| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          _ ≤ ((k : ℝ) + 1) * |θ.im| := by nlinarith [abs_nonneg θ.im]
      nlinarith [Real.pi_pos]
  have hsplit : (∑' n : ℤ, f n) = ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-(k : ℕ) : ℤ)) := by
    have h1 := tsum_of_nat_of_neg_add_one (hf_summ.comp_injective Int.ofNat_injective)
      (hf_summ.comp_injective fun a b h => by omega)
    have hpos_split : (∑' n : ℕ, f (n : ℤ)) = f 0 + ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) :=
      (hf_summ.comp_injective Int.ofNat_injective).tsum_eq_zero_add
    have hneg_split : (∑' k : ℕ, f (-(k : ℕ) : ℤ)) = f 0 + ∑' k : ℕ, f (-(k + 1 : ℕ) : ℤ) := by
      have hs : Summable (fun k : ℕ => f (-(k : ℕ) : ℤ)) :=
        hf_summ.comp_injective fun a b h => by omega
      simpa using hs.tsum_eq_zero_add
    have hneg_eq : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' k : ℕ, f (-(k + 1 : ℕ) : ℤ) :=
      tsum_congr fun n => by congr 1
    have hs1 : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr (hf_summ.comp_injective Int.ofNat_injective)
    have hs2 : Summable (fun k : ℕ => f (-(k : ℕ) : ℤ)) :=
      hf_summ.comp_injective fun a b h => by omega
    rw [h1, hpos_split, hneg_eq, hs1.tsum_add hs2, hneg_split]
    ring
  rw [hsplit]
  have hpair : ∀ k : ℕ, f ((k + 1 : ℕ) : ℤ) + f (-(k : ℕ) : ℤ) =
      2 * Complex.exp (-((Real.pi : ℂ) ^ 2) / 4) *
        (Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k : ℂ) ^ 2 + (k : ℂ))) *
          Complex.cos (((k : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)) := by
    intro k
    dsimp only [f]
    rw [Complex.cos]
    have h1 : Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) - 1 / 2) ^ 2 +
        Complex.I * (Real.pi : ℂ) * (((k + 1 : ℕ) : ℂ) - 1 / 2) * θ) =
        Complex.exp (-((Real.pi : ℂ) ^ 2) / 4) *
        Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k : ℂ) ^ 2 + (k : ℂ))) *
        Complex.exp ((((k : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-((Real.pi : ℂ) ^ 2) * ((-(k : ℕ) : ℤ) - 1 / 2 : ℂ) ^ 2 +
        Complex.I * (Real.pi : ℂ) * ((-(k : ℕ) : ℤ) - 1 / 2 : ℂ) * θ) =
        Complex.exp (-((Real.pi : ℂ) ^ 2) / 4) *
        Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k : ℂ) ^ 2 + (k : ℂ))) *
        Complex.exp (-((((k : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ) * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hneg_cos : Complex.exp (-(((k : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ) * Complex.I) =
        Complex.exp (-((((k : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ) * Complex.I)) := by congr 1; ring
    rw [Int.cast_natCast, h1, h2, hneg_cos]
    ring
  simp_rw [hpair]
  rw [tsum_mul_left]
  have hs_all : Summable (fun k : ℕ =>
      Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k : ℂ) ^ 2 + (k : ℂ))) *
        Complex.cos (((k : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => deltaN_term_norm_le (abs_nonneg θ.im) le_rfl k)
      (summable_exp_neg_pi_sq_N |θ.im|)
  rw [hs_all.tsum_eq_zero_add]
  simp only [Nat.cast_zero, sq, mul_zero, add_zero, zero_add, Complex.exp_zero, one_mul, deltaN]
  have hcos0 : Complex.cos (1 / 2 * (Real.pi : ℂ) * θ) = Complex.cos ((Real.pi : ℂ) / 2 * θ) := by
    congr 1; ring
  rw [hcos0]
  ring

lemma norm_deltaD_le_of_abs_im_le_one {θ : ℂ} (hθ : |θ.im| ≤ 1) :
    ‖deltaD θ‖ ≤ 1 / 20 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hterm : ∀ k : ℕ,
      ‖2 * ((-1 : ℂ) ^ (k + 1)) *
        Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
        Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖ ≤
      2 * (1 / 64 : ℝ) * (1 / 64 : ℝ) ^ k := by
    intro k
    refine le_trans (deltaD_term_norm_le zero_le_one hθ k) ?_
    have h6 : -Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * 1 ≤
        -(((6 * (k + 1) : ℕ) : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      have hpi2 : Real.pi * (Real.pi - 1) ≥ 6 := by nlinarith
      have h1 : Real.pi ^ 2 * ((k : ℝ) + 1) ≤ Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      push_cast
      nlinarith
    have hexp : Real.exp (-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * 1) ≤
        (1 / 2 : ℝ) ^ (6 * (k + 1)) :=
      le_trans (Real.exp_le_exp.mpr h6) (rexp_neg_nat_le (6 * (k + 1)))
    have hpow : (1 / 2 : ℝ) ^ (6 * (k + 1)) = (1 / 64 : ℝ) * (1 / 64 : ℝ) ^ k := by
      rw [pow_mul]
      have : ((1 / 2 : ℝ) ^ 6) = (1 / 64 : ℝ) := by norm_num
      rw [this, pow_succ']
    rw [hpow] at hexp
    linarith
  have hgeo : Summable (fun k : ℕ => 2 * (1 / 64 : ℝ) * (1 / 64 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  calc ‖deltaD θ‖
      ≤ ∑' k : ℕ, ‖2 * ((-1 : ℂ) ^ (k + 1)) *
          Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
          Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeo)
    _ ≤ ∑' k : ℕ, 2 * (1 / 64 : ℝ) * (1 / 64 : ℝ) ^ k :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeo).tsum_le_tsum hterm hgeo
    _ = 2 * (1 / 64 : ℝ) * (1 - 1 / 64 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ ≤ 1 / 20 := by norm_num

lemma norm_deltaD_le_of_abs_im_le_half {θ : ℂ} (hθ : |θ.im| ≤ 1 / 2) :
    ‖deltaD θ‖ ≤ 1 / 50 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hterm : ∀ k : ℕ,
      ‖2 * ((-1 : ℂ) ^ (k + 1)) *
        Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
        Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖ ≤
      2 * (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ k := by
    intro k
    refine le_trans (deltaD_term_norm_le (by norm_num) hθ k) ?_
    have h7 : -Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2) ≤
        -(((7 * (k + 1) : ℕ) : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      have hpi2 : Real.pi ^ 2 - Real.pi / 2 ≥ 7 := by nlinarith
      have h1 : Real.pi ^ 2 * ((k : ℝ) + 1) ≤ Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      push_cast
      nlinarith
    have hexp : Real.exp (-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2)) ≤
        (1 / 2 : ℝ) ^ (7 * (k + 1)) :=
      le_trans (Real.exp_le_exp.mpr h7) (rexp_neg_nat_le (7 * (k + 1)))
    have hpow : (1 / 2 : ℝ) ^ (7 * (k + 1)) = (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ k := by
      rw [pow_mul]
      have : ((1 / 2 : ℝ) ^ 7) = (1 / 128 : ℝ) := by norm_num
      rw [this, pow_succ']
    rw [hpow] at hexp
    linarith
  have hgeo : Summable (fun k : ℕ => 2 * (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  calc ‖deltaD θ‖
      ≤ ∑' k : ℕ, ‖2 * ((-1 : ℂ) ^ (k + 1)) *
          Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
          Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeo)
    _ ≤ ∑' k : ℕ, 2 * (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ k :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeo).tsum_le_tsum hterm hgeo
    _ = 2 * (1 / 128 : ℝ) * (1 - 1 / 128 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ ≤ 1 / 50 := by norm_num

lemma norm_deltaN_le_of_abs_im_le_half {θ : ℂ} (hθ : |θ.im| ≤ 1 / 2) :
    ‖deltaN θ‖ ≤ 1 / 100 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hterm : ∀ k : ℕ,
      ‖Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ))) *
        Complex.cos ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)‖ ≤
      (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ k := by
    intro k
    refine le_trans (deltaN_term_norm_le (by norm_num) hθ k) ?_
    have h7 : -Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
        (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * (1 / 2) ≤
        -(((7 * (k + 1) : ℕ) : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      have h1 : Real.pi ^ 2 * (2 * ((k : ℝ) + 1)) ≤ Real.pi ^ 2 * (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h2 : (((k : ℝ) + 1) + 1 / 2) * Real.pi * (1 / 2) ≤ 3 * ((k : ℝ) + 1) := by nlinarith
      have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith
      have h3 : 18 * ((k : ℝ) + 1) ≤ Real.pi ^ 2 * (2 * ((k : ℝ) + 1)) := by nlinarith
      push_cast
      linarith
    have hexp := le_trans (Real.exp_le_exp.mpr h7) (rexp_neg_nat_le (7 * (k + 1)))
    have hpow : (1 / 2 : ℝ) ^ (7 * (k + 1)) = (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ k := by
      rw [pow_mul]
      have : ((1 / 2 : ℝ) ^ 7) = (1 / 128 : ℝ) := by norm_num
      rw [this, pow_succ']
    rwa [hpow] at hexp
  have hgeo : Summable (fun k : ℕ => (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  calc ‖deltaN θ‖
      ≤ ∑' k : ℕ, ‖Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ))) *
          Complex.cos ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeo)
    _ ≤ ∑' k : ℕ, (1 / 128 : ℝ) * (1 / 128 : ℝ) ^ k :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeo).tsum_le_tsum hterm hgeo
    _ = (1 / 128 : ℝ) * (1 - 1 / 128 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ ≤ 1 / 100 := by norm_num

lemma norm_thetaD_ge_one {θ : ℂ} (hθ : |θ.im| ≤ 1) : 1 ≤ ‖thetaD θ‖ := by
  rw [thetaD_eq_sqrt_pi_mul_one_add_deltaD, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hd := norm_deltaD_le_of_abs_im_le_one hθ
  have h1 : (19 / 20 : ℝ) ≤ ‖(1 : ℂ) + deltaD θ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-deltaD θ)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  have hsqrt : (3 / 2 : ℝ) ≤ Real.sqrt Real.pi := by
    have hpi : (9 / 4 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc (3 / 2 : ℝ) = Real.sqrt (9 / 4) := by norm_num
      _ ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt hpi
  nlinarith

lemma thetaD_ne_zero_of_abs_im_le_one {θ : ℂ} (hθ : |θ.im| ≤ 1) : thetaD θ ≠ 0 := by
  intro h
  have h1 := norm_thetaD_ge_one hθ
  rw [h, norm_zero] at h1
  linarith

lemma differentiable_deltaD : Differentiable ℂ deltaD := by
  intro θ0
  set R : ℝ := |θ0.im| + 1
  have hR : 0 ≤ R := by positivity
  set U : Set ℂ := {w : ℂ | |w.im| < R}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hmem : θ0 ∈ U := by simp [U, R]
  have hdiff : DifferentiableOn ℂ deltaD U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_exp_neg_pi_sq_quad R).mul_left 2) (fun k => ?_) hU (fun k w hw => ?_)
    · exact ((differentiable_const _).mul
        (Complex.differentiable_cos.comp ((differentiable_const _).mul differentiable_id))).differentiableOn
    · exact deltaD_term_norm_le hR (le_of_lt hw) k
  exact hdiff.differentiableAt (hU.mem_nhds hmem)

lemma differentiable_deltaN : Differentiable ℂ deltaN := by
  intro θ0
  set R : ℝ := |θ0.im| + 1
  have hR : 0 ≤ R := by positivity
  set U : Set ℂ := {w : ℂ | |w.im| < R}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hmem : θ0 ∈ U := by simp [U, R]
  have hdiff : DifferentiableOn ℂ deltaN U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_exp_neg_pi_sq_N R) (fun k => ?_) hU (fun k w hw => ?_)
    · exact ((differentiable_const _).mul
        (Complex.differentiable_cos.comp ((differentiable_const _).mul differentiable_id))).differentiableOn
    · exact deltaN_term_norm_le hR (le_of_lt hw) k
  exact hdiff.differentiableAt (hU.mem_nhds hmem)

lemma differentiable_thetaD : Differentiable ℂ thetaD := by
  have h : thetaD = fun θ => (Real.sqrt Real.pi : ℂ) * (1 + deltaD θ) :=
    funext thetaD_eq_sqrt_pi_mul_one_add_deltaD
  rw [h]
  exact (differentiable_const _).mul ((differentiable_const _).add differentiable_deltaD)

lemma differentiable_thetaN : Differentiable ℂ thetaN := by
  have h : thetaN = fun θ =>
      2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (-((Real.pi : ℂ) ^ 2) / 4) *
        (Complex.cos ((Real.pi : ℂ) / 2 * θ) + deltaN θ) :=
    funext thetaN_eq_factor_mul_cos_add_deltaN
  rw [h]
  exact (differentiable_const _).mul
    ((Complex.differentiable_cos.comp ((differentiable_const _).mul differentiable_id)).add differentiable_deltaN)

lemma differentiableOn_gFun_strip : DifferentiableOn ℂ gFun {θ : ℂ | |θ.im| < 1} := by
  intro θ hθ
  have hne : thetaD θ ≠ 0 := thetaD_ne_zero_of_abs_im_le_one (le_of_lt hθ)
  exact ((differentiable_const _).differentiableAt.mul
    (differentiable_thetaN.differentiableAt.div differentiable_thetaD.differentiableAt hne)).differentiableWithinAt

lemma differentiableAt_gFun_of_abs_im_lt_one {θ : ℂ} (hθ : |θ.im| < 1) :
    DifferentiableAt ℂ gFun θ :=
  differentiableOn_gFun_strip.differentiableAt
    ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hθ)

/-- Helper: real 1st and 2nd derivatives of `t ↦ (F (t : ℂ)).re` for a complex-differentiable `F`
that is real-valued on `ℝ`. -/
lemma hasDerivAt_re_comp_ofReal {F : ℂ → ℂ} {t : ℝ} (hF : DifferentiableAt ℂ F (t : ℂ)) :
    HasDerivAt (fun x : ℝ => (F (x : ℂ)).re) (deriv F (t : ℂ)).re t := by
  have h1 : HasDerivAt (fun x : ℝ => F (x : ℂ)) (deriv F (t : ℂ)) t := by
    simpa using hF.hasDerivAt.comp_ofReal
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1)

lemma deriv_re_comp_ofReal {F : ℂ → ℂ} {t : ℝ} (hF : DifferentiableAt ℂ F (t : ℂ)) :
    deriv (fun x : ℝ => (F (x : ℂ)).re) t = (deriv F (t : ℂ)).re :=
  (hasDerivAt_re_comp_ofReal hF).deriv

lemma deriv_deriv_re_comp_ofReal {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {t : ℝ} (ht : (t : ℂ) ∈ U) :
    deriv (deriv (fun x : ℝ => (F (x : ℂ)).re)) t = (iteratedDeriv 2 F (t : ℂ)).re := by
  have hU_nhds : ∀ᶠ x : ℝ in 𝓝 t, (x : ℂ) ∈ U :=
    (Complex.continuous_ofReal.tendsto t).eventually (hU.mem_nhds ht)
  have heq : deriv (fun x : ℝ => (F (x : ℂ)).re) =ᶠ[𝓝 t] fun x : ℝ => (deriv F (x : ℂ)).re := by
    filter_upwards [hU_nhds] with x hx
    exact deriv_re_comp_ofReal (hF.differentiableAt (hU.mem_nhds hx))
  rw [heq.deriv_eq]
  have hd : DifferentiableAt ℂ (deriv F) (t : ℂ) :=
    (hF.deriv hU).differentiableAt (hU.mem_nhds ht)
  rw [deriv_re_comp_ofReal hd, iteratedDeriv_succ, iteratedDeriv_one]

/-- Real restriction `gR(t) = Re(gFun(t))`. -/
noncomputable def gR (t : ℝ) : ℝ := (gFun (t : ℂ)).re

/-- Leading positive constant `c_* = 2 * exp(3/4 - π^2/4)` of `gR`. -/
noncomputable def cStar : ℝ := 2 * Real.exp (3 / 4 - Real.pi ^ 2 / 4)

lemma cStar_pos : 0 < cStar := by unfold cStar; positivity

lemma gR_eq (t : ℝ) :
    gR t = -cStar * ((Real.cos (Real.pi / 2 * t) + (deltaN (t : ℂ)).re) / (1 + (deltaD (t : ℂ)).re)) := by
  have hD_im : (deltaD (t : ℂ)).im = 0 := by
    have h1 := thetaD_eq_sqrt_pi_mul_one_add_deltaD (t : ℂ)
    have him := congrArg Complex.im h1
    rw [thetaD_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      add_im, one_im, zero_add] at him
    have hsp : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    exact (mul_eq_zero.mp him.symm).resolve_left hsp
  have hN_im : (deltaN (t : ℂ)).im = 0 := by
    have h1 := thetaN_eq_factor_mul_cos_add_deltaN (t : ℂ)
    have hfac : 2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (-((Real.pi : ℂ) ^ 2) / 4) =
        ((2 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 / 4) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring
    have hcos : Complex.cos ((Real.pi : ℂ) / 2 * (t : ℂ)) = ((Real.cos (Real.pi / 2 * t) : ℝ) : ℂ) := by
      have harg : (Real.pi : ℂ) / 2 * (t : ℂ) = ((Real.pi / 2 * t : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.ofReal_cos]
    rw [hfac, hcos] at h1
    have him := congrArg Complex.im h1
    rw [thetaN_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      add_im, Complex.ofReal_im, zero_add] at him
    have hpos : 2 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 / 4) ≠ 0 := by positivity
    exact (mul_eq_zero.mp him.symm).resolve_left hpos
  have hD_eq : thetaD (t : ℂ) = (((Real.sqrt Real.pi) * (1 + (deltaD (t : ℂ)).re) : ℝ) : ℂ) := by
    rw [thetaD_eq_sqrt_pi_mul_one_add_deltaD]
    have hd : deltaD (t : ℂ) = ((deltaD (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hD_im])
    rw [hd]; push_cast; rfl
  have hN_eq : thetaN (t : ℂ) =
      (((2 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 / 4)) *
        (Real.cos (Real.pi / 2 * t) + (deltaN (t : ℂ)).re) : ℝ) : ℂ) := by
    rw [thetaN_eq_factor_mul_cos_add_deltaN]
    have hn : deltaN (t : ℂ) = ((deltaN (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hN_im])
    have hfac : 2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (-((Real.pi : ℂ) ^ 2) / 4) =
        ((2 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 / 4) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring
    have hcos : Complex.cos ((Real.pi : ℂ) / 2 * (t : ℂ)) = ((Real.cos (Real.pi / 2 * t) : ℝ) : ℂ) := by
      have harg : (Real.pi : ℂ) / 2 * (t : ℂ) = ((Real.pi / 2 * t : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.ofReal_cos]
    rw [hn, hfac, hcos]; push_cast; rfl
  unfold gR gFun cStar
  have hE : Complex.exp (3 / 4 : ℂ) = ((Real.exp (3 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; norm_num
  rw [hE, hN_eq, hD_eq]
  rw [← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsp : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hexp_mul : Real.exp (3 / 4 : ℝ) * Real.exp (-Real.pi ^ 2 / 4) = Real.exp (3 / 4 - Real.pi ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  calc -Real.exp (3 / 4) *
        (2 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 / 4) *
            (Real.cos (Real.pi / 2 * t) + (deltaN (t : ℂ)).re) /
          (Real.sqrt Real.pi * (1 + (deltaD (t : ℂ)).re)))
      = -(2 * (Real.exp (3 / 4) * Real.exp (-Real.pi ^ 2 / 4))) *
          ((Real.cos (Real.pi / 2 * t) + (deltaN (t : ℂ)).re) / (1 + (deltaD (t : ℂ)).re)) := by
        field_simp [hsp]
    _ = -(2 * Real.exp (3 / 4 - Real.pi ^ 2 / 4)) *
          ((Real.cos (Real.pi / 2 * t) + (deltaN (t : ℂ)).re) / (1 + (deltaD (t : ℂ)).re)) := by
        rw [hexp_mul]

lemma gR_add_two (t : ℝ) : gR (t + 2) = -gR t := by
  have h := congrArg Complex.re (gFun_add_two (t : ℂ))
  simpa [gR] using h

lemma gR_neg (t : ℝ) : gR (-t) = gR t := by
  have h := congrArg Complex.re (gFun_neg (t : ℂ))
  simpa [gR] using h

lemma deltaD_deriv_bounds (t : ℝ) :
    |(deltaD (t : ℂ)).re| ≤ 1 / 50 ∧
    |deriv (fun x : ℝ => (deltaD (x : ℂ)).re) t| ≤ 1 / 25 ∧
    |deriv (deriv (fun x : ℝ => (deltaD (x : ℂ)).re)) t| ≤ 4 / 25 := by
  have hball : ∀ z ∈ Metric.sphere (t : ℂ) (1 / 2 : ℝ), ‖deltaD z‖ ≤ 1 / 50 := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have him : |z.im| ≤ 1 / 2 := by
      have : |z.im| = |(z - (t : ℂ)).im| := by simp
      rw [this]
      exact le_trans (Complex.abs_im_le_norm _) (le_of_eq hz)
    exact norm_deltaD_le_of_abs_im_le_half him
  have hd0 : ‖deltaD (t : ℂ)‖ ≤ 1 / 50 :=
    norm_deltaD_le_of_abs_im_le_half (by simp)
  have hd1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
    differentiable_deltaD.diffContOnCl hball
  have hd2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num : (0 : ℝ) < 1 / 2)
    differentiable_deltaD.diffContOnCl hball
  refine ⟨le_trans (Complex.abs_re_le_norm _) hd0, ?_, ?_⟩
  · rw [deriv_re_comp_ofReal differentiable_deltaD.differentiableAt]
    exact le_trans (Complex.abs_re_le_norm _) (by norm_num at hd1 ⊢; linarith)
  · rw [deriv_deriv_re_comp_ofReal isOpen_univ differentiable_deltaD.differentiableOn (mem_univ _)]
    exact le_trans (Complex.abs_re_le_norm _) (by norm_num [Nat.factorial] at hd2 ⊢; linarith)

lemma deltaN_deriv_bounds (t : ℝ) :
    |(deltaN (t : ℂ)).re| ≤ 1 / 100 ∧
    |deriv (fun x : ℝ => (deltaN (x : ℂ)).re) t| ≤ 1 / 50 ∧
    |deriv (deriv (fun x : ℝ => (deltaN (x : ℂ)).re)) t| ≤ 2 / 25 := by
  have hball : ∀ z ∈ Metric.sphere (t : ℂ) (1 / 2 : ℝ), ‖deltaN z‖ ≤ 1 / 100 := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have him : |z.im| ≤ 1 / 2 := by
      have : |z.im| = |(z - (t : ℂ)).im| := by simp
      rw [this]
      exact le_trans (Complex.abs_im_le_norm _) (le_of_eq hz)
    exact norm_deltaN_le_of_abs_im_le_half him
  have hd0 : ‖deltaN (t : ℂ)‖ ≤ 1 / 100 :=
    norm_deltaN_le_of_abs_im_le_half (by simp)
  have hd1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
    differentiable_deltaN.diffContOnCl hball
  have hd2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num : (0 : ℝ) < 1 / 2)
    differentiable_deltaN.diffContOnCl hball
  refine ⟨le_trans (Complex.abs_re_le_norm _) hd0, ?_, ?_⟩
  · rw [deriv_re_comp_ofReal differentiable_deltaN.differentiableAt]
    exact le_trans (Complex.abs_re_le_norm _) (by norm_num at hd1 ⊢; linarith)
  · rw [deriv_deriv_re_comp_ofReal isOpen_univ differentiable_deltaN.differentiableOn (mem_univ _)]
    exact le_trans (Complex.abs_re_le_norm _) (by norm_num [Nat.factorial] at hd2 ⊢; linarith)

lemma gR_bounds_on_quarter1 {t : ℝ} (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2) :
    gR t ≤ -cStar / 2 ∧ cStar ≤ deriv (deriv gR) t := by
  set u : ℝ → ℝ := fun x => Real.cos (Real.pi / 2 * x) + (deltaN (x : ℂ)).re
  set v : ℝ → ℝ := fun x => 1 + (deltaD (x : ℂ)).re
  have hgR_eq : gR = fun x => -cStar * (u x / v x) := funext gR_eq
  have hcos_ge : (7 / 10 : ℝ) ≤ Real.cos (Real.pi / 2 * t) := by
    have hangle1 : -(Real.pi / 4) ≤ Real.pi / 2 * t := by nlinarith [Real.pi_pos]
    have hangle2 : Real.pi / 2 * t ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
    have hcos_pi4 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / 2 * t) := by
      rcases le_total 0 t with h0 | h0
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ hangle2
      · rw [← Real.cos_neg (Real.pi / 2 * t)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by linarith)
    rw [Real.cos_pi_div_four] at hcos_pi4
    have hsq2 : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
      have : (7 / 5 : ℝ) ^ 2 ≤ 2 := by norm_num
      have h1 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
        calc (7 / 5 : ℝ) = Real.sqrt ((7 / 5) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt this
      linarith
    linarith
  have hcos_le : Real.cos (Real.pi / 2 * t) ≤ 1 := Real.cos_le_one _
  have hsin_abs : |Real.sin (Real.pi / 2 * t)| ≤ 1 := Real.abs_sin_le_one _
  have hN := deltaN_deriv_bounds t
  have hD := deltaD_deriv_bounds t
  have hv_lo : (49 / 50 : ℝ) ≤ v t := by
    dsimp only [v]; linarith [(abs_le.mp hD.1).1]
  have hv_hi : v t ≤ 51 / 50 := by
    dsimp only [v]; linarith [(abs_le.mp hD.1).2]
  have hu_lo : (69 / 100 : ℝ) ≤ u t := by
    dsimp only [u]; linarith [(abs_le.mp hN.1).1]
  have hu_hi : u t ≤ 101 / 100 := by
    dsimp only [u]; linarith [(abs_le.mp hN.1).2]
  constructor
  · rw [hgR_eq]
    have huv : (1 / 2 : ℝ) ≤ u t / v t := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith [cStar_pos]
  · -- Compute `deriv (deriv gR) t` via quotient rule for `u / v`
    have hu_diff : ∀ x : ℝ, DifferentiableAt ℝ u x := fun x =>
      (Real.differentiable_cos.comp ((differentiable_const _).mul differentiable_id)).differentiableAt.add
        (hasDerivAt_re_comp_ofReal differentiable_deltaN.differentiableAt).differentiableAt
    have hv_diff : ∀ x : ℝ, DifferentiableAt ℝ v x := fun x =>
      (differentiableAt_const _).add
        (hasDerivAt_re_comp_ofReal differentiable_deltaD.differentiableAt).differentiableAt
    have hv_ne : ∀ x : ℝ, v x ≠ 0 := fun x => by
      have hx := (deltaD_deriv_bounds x).1
      dsimp only [v]; linarith [(abs_le.mp hx).1]
    have hdu : ∀ x : ℝ, deriv u x = -(Real.pi / 2) * Real.sin (Real.pi / 2 * x) +
        deriv (fun y : ℝ => (deltaN (y : ℂ)).re) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => Real.cos (Real.pi / 2 * y))
          (-Real.sin (Real.pi / 2 * x) * (Real.pi / 2)) x := by
        have hmul : HasDerivAt (fun y : ℝ => Real.pi / 2 * y) (Real.pi / 2) x := by
          simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
        exact (Real.hasDerivAt_cos (Real.pi / 2 * x)).comp x hmul
      have h2 := hasDerivAt_re_comp_ofReal (F := deltaN) (t := x) differentiable_deltaN.differentiableAt
      have h3 : HasDerivAt u (-Real.sin (Real.pi / 2 * x) * (Real.pi / 2) + (deriv deltaN (x : ℂ)).re) x :=
        h1.add h2
      rw [h3.deriv, deriv_re_comp_ofReal differentiable_deltaN.differentiableAt]
      ring
    have hdv : ∀ x : ℝ, deriv v x = deriv (fun y : ℝ => (deltaD (y : ℂ)).re) x := fun x => by
      have h2 := hasDerivAt_re_comp_ofReal (F := deltaD) (t := x) differentiable_deltaD.differentiableAt
      have h3 : HasDerivAt v (0 + (deriv deltaD (x : ℂ)).re) x := (hasDerivAt_const x (1 : ℝ)).add h2
      rw [h3.deriv, zero_add, deriv_re_comp_ofReal differentiable_deltaD.differentiableAt]
    have hd2u : deriv (deriv u) t = -(Real.pi / 2) ^ 2 * Real.cos (Real.pi / 2 * t) +
        deriv (deriv (fun y : ℝ => (deltaN (y : ℂ)).re)) t := by
      have hfun : deriv u = fun x => -(Real.pi / 2) * Real.sin (Real.pi / 2 * x) +
          deriv (fun y : ℝ => (deltaN (y : ℂ)).re) x := funext hdu
      rw [hfun]
      have h1 : HasDerivAt (fun x : ℝ => -(Real.pi / 2) * Real.sin (Real.pi / 2 * x))
          (-(Real.pi / 2) * (Real.cos (Real.pi / 2 * t) * (Real.pi / 2))) t := by
        have hmul : HasDerivAt (fun y : ℝ => Real.pi / 2 * y) (Real.pi / 2) t := by
          simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
        exact ((Real.hasDerivAt_sin (Real.pi / 2 * t)).comp t hmul).const_mul (-(Real.pi / 2))
      have h2 : DifferentiableAt ℝ (deriv (fun y : ℝ => (deltaN (y : ℂ)).re)) t := by
        have hfun2 : deriv (fun y : ℝ => (deltaN (y : ℂ)).re) = fun y : ℝ => (deriv deltaN (y : ℂ)).re :=
          funext fun y => deriv_re_comp_ofReal differentiable_deltaN.differentiableAt
        rw [hfun2]
        exact (hasDerivAt_re_comp_ofReal
          ((differentiable_deltaN.differentiableOn.deriv isOpen_univ).differentiableAt
            (isOpen_univ.mem_nhds (mem_univ _)))).differentiableAt
      have h3 : HasDerivAt (fun x : ℝ => -(Real.pi / 2) * Real.sin (Real.pi / 2 * x) +
          deriv (fun y : ℝ => (deltaN (y : ℂ)).re) x)
          (-(Real.pi / 2) * (Real.cos (Real.pi / 2 * t) * (Real.pi / 2)) +
            deriv (deriv (fun y : ℝ => (deltaN (y : ℂ)).re)) t) t :=
        h1.add h2.hasDerivAt
      rw [h3.deriv]
      ring
    have hd2v : deriv (deriv v) t = deriv (deriv (fun y : ℝ => (deltaD (y : ℂ)).re)) t := by
      have hfun : deriv v = deriv (fun y : ℝ => (deltaD (y : ℂ)).re) := funext hdv
      rw [hfun]
    have hdu_diff : DifferentiableAt ℝ (deriv u) t := by
      have hfun : deriv u = fun x : ℝ => -(Real.pi / 2) * Real.sin (Real.pi / 2 * x) +
          (deriv deltaN (x : ℂ)).re := funext fun x => by
        rw [hdu x, deriv_re_comp_ofReal differentiable_deltaN.differentiableAt]
      rw [hfun]
      exact ((Real.differentiable_sin.comp ((differentiable_const _).mul differentiable_id)).const_mul _).differentiableAt.add
        (hasDerivAt_re_comp_ofReal
          ((differentiable_deltaN.differentiableOn.deriv isOpen_univ).differentiableAt
            (isOpen_univ.mem_nhds (mem_univ _)))).differentiableAt
    have hdv_diff : DifferentiableAt ℝ (deriv v) t := by
      have hfun : deriv v = fun x : ℝ => (deriv deltaD (x : ℂ)).re := funext fun x => by
        rw [hdv x, deriv_re_comp_ofReal differentiable_deltaD.differentiableAt]
      rw [hfun]
      exact (hasDerivAt_re_comp_ofReal
        ((differentiable_deltaD.differentiableOn.deriv isOpen_univ).differentiableAt
          (isOpen_univ.mem_nhds (mem_univ _)))).differentiableAt
    have hd1_q : deriv (fun x => u x / v x) = fun x => (deriv u x * v x - u x * deriv v x) / (v x) ^ 2 := by
      ext x
      exact ((hu_diff x).hasDerivAt.div (hv_diff x).hasDerivAt (hv_ne x)).deriv
    have hd2_q : deriv (deriv (fun x => u x / v x)) t =
        (deriv (deriv u) t * (v t) ^ 2 - 2 * deriv u t * deriv v t * v t -
          u t * deriv (deriv v) t * v t + 2 * u t * (deriv v t) ^ 2) / (v t) ^ 3 := by
      rw [hd1_q]
      have hnum : HasDerivAt (fun x => deriv u x * v x - u x * deriv v x)
          ((deriv (deriv u) t * v t + deriv u t * deriv v t) -
            (deriv u t * deriv v t + u t * deriv (deriv v) t)) t :=
        (hdu_diff.hasDerivAt.mul (hv_diff t).hasDerivAt).sub
          ((hu_diff t).hasDerivAt.mul hdv_diff.hasDerivAt)
      have hden : HasDerivAt (fun x => (v x) ^ 2) (2 * v t * deriv v t) t :=
        ((hv_diff t).hasDerivAt.pow 2).congr_deriv (by ring)
      have hq : HasDerivAt (fun x => (deriv u x * v x - u x * deriv v x) / (v x) ^ 2)
          (((deriv (deriv u) t * v t + deriv u t * deriv v t -
              (deriv u t * deriv v t + u t * deriv (deriv v) t)) * (v t) ^ 2 -
            (deriv u t * v t - u t * deriv v t) * (2 * v t * deriv v t)) / ((v t) ^ 2) ^ 2) t :=
        hnum.div hden (pow_ne_zero 2 (hv_ne t))
      rw [hq.deriv]
      have hv0 : v t ≠ 0 := hv_ne t
      field_simp [hv0]
      ring
    have hd2_gR : deriv (deriv gR) t = -cStar * deriv (deriv (fun x => u x / v x)) t := by
      have h1 : deriv gR = fun x => -cStar * deriv (fun y => u y / v y) x := by
        ext x; rw [hgR_eq]
        exact (((hu_diff x).div (hv_diff x) (hv_ne x)).hasDerivAt.const_mul (-cStar)).deriv
      rw [h1]
      have hdq_diff : DifferentiableAt ℝ (deriv (fun y => u y / v y)) t := by
        rw [hd1_q]
        exact ((hdu_diff.mul (hv_diff t)).sub ((hu_diff t).mul hdv_diff)).div
          ((hv_diff t).pow 2) (pow_ne_zero 2 (hv_ne t))
      exact (hdq_diff.hasDerivAt.const_mul (-cStar)).deriv
    rw [hd2_gR, hd2_q]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
    have hdu_abs : |deriv u t| ≤ 21 / 10 := by
      rw [hdu t]
      calc |-(Real.pi / 2) * Real.sin (Real.pi / 2 * t) + deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t|
          ≤ |-(Real.pi / 2) * Real.sin (Real.pi / 2 * t)| + |deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t| :=
            abs_add_le _ _
        _ ≤ (Real.pi / 2) * 1 + 1 / 50 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
            have hsin1 := hsin_abs
            have hN1 := hN.2.1
            have hmul : Real.pi / 2 * |Real.sin (Real.pi / 2 * t)| ≤ Real.pi / 2 * 1 :=
              mul_le_mul_of_nonneg_left hsin1 (by positivity)
            linarith
        _ ≤ 21 / 10 := by linarith
    have hd2u_le : deriv (deriv u) t ≤ -149 / 100 := by
      rw [hd2u]
      have h1 : (9 / 4 : ℝ) * (7 / 10) ≤ (Real.pi / 2) ^ 2 * Real.cos (Real.pi / 2 * t) := by
        have hsq : (9 / 4 : ℝ) ≤ (Real.pi / 2) ^ 2 := by nlinarith [hpi3]
        exact mul_le_mul hsq hcos_ge (by norm_num) (by positivity)
      linarith [(abs_le.mp hN.2.2).2]
    have hdv_abs : |deriv v t| ≤ 1 / 25 := by rw [hdv t]; exact hD.2.1
    have hd2v_abs : |deriv (deriv v) t| ≤ 4 / 25 := by rw [hd2v]; exact hD.2.2
    have hnum_le : deriv (deriv u) t * (v t) ^ 2 - 2 * deriv u t * deriv v t * v t -
        u t * deriv (deriv v) t * v t + 2 * u t * (deriv v t) ^ 2 ≤ -(v t) ^ 3 := by
      have hv_pos : 0 ≤ v t := by linarith
      have hu_pos : 0 ≤ u t := by linarith
      have hv2_lo : (49 / 50 : ℝ) ^ 2 ≤ (v t) ^ 2 := pow_le_pow_left₀ (by norm_num) hv_lo 2
      have hterm1 : deriv (deriv u) t * (v t) ^ 2 ≤ (-149 / 100) * (49 / 50) ^ 2 := by
        calc deriv (deriv u) t * (v t) ^ 2 ≤ (-149 / 100) * (v t) ^ 2 :=
              mul_le_mul_of_nonneg_right hd2u_le (sq_nonneg _)
          _ ≤ (-149 / 100) * (49 / 50) ^ 2 :=
              mul_le_mul_of_nonpos_left hv2_lo (by norm_num)
      have hterm2 : |2 * deriv u t * deriv v t * v t| ≤ 2 * (21 / 10) * (1 / 25) * (51 / 50) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hv_pos]
        have h1 : |deriv u t| * |deriv v t| ≤ (21 / 10) * (1 / 25) :=
          mul_le_mul hdu_abs hdv_abs (abs_nonneg _) (by norm_num)
        have h2 : 2 * |deriv u t| * |deriv v t| ≤ 2 * (21 / 10) * (1 / 25) := by linarith
        exact mul_le_mul h2 hv_hi hv_pos (by norm_num)
      have hterm3 : |u t * deriv (deriv v) t * v t| ≤ (101 / 100) * (4 / 25) * (51 / 50) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu_pos, abs_of_nonneg hv_pos]
        have h1 : u t * |deriv (deriv v) t| ≤ (101 / 100) * (4 / 25) :=
          mul_le_mul hu_hi hd2v_abs (abs_nonneg _) (by norm_num)
        exact mul_le_mul h1 hv_hi hv_pos (by norm_num)
      have hterm4 : 2 * u t * (deriv v t) ^ 2 ≤ 2 * (101 / 100) * (1 / 25) ^ 2 := by
        have hsq : (deriv v t) ^ 2 ≤ (1 / 25) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdv_abs 2
        have h2u : 2 * u t ≤ 2 * (101 / 100) := by linarith
        exact mul_le_mul h2u hsq (sq_nonneg _) (by norm_num)
      have hv3 : (v t) ^ 3 ≤ (51 / 50) ^ 3 := pow_le_pow_left₀ hv_pos hv_hi 3
      linarith [(abs_le.mp hterm2).1, (abs_le.mp hterm3).1]
    have hq_le : (deriv (deriv u) t * (v t) ^ 2 - 2 * deriv u t * deriv v t * v t -
        u t * deriv (deriv v) t * v t + 2 * u t * (deriv v t) ^ 2) / (v t) ^ 3 ≤ -1 := by
      rw [div_le_iff₀ (pow_pos (by linarith) 3)]
      linarith
    have hcpos := cStar_pos
    nlinarith [hq_le, hcpos]

lemma gR_deriv_ge_on_quarter2 {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    cStar / 2 ≤ deriv gR t := by
  set u : ℝ → ℝ := fun x => Real.cos (Real.pi / 2 * x) + (deltaN (x : ℂ)).re
  set v : ℝ → ℝ := fun x => 1 + (deltaD (x : ℂ)).re
  have hgR_eq : gR = fun x => -cStar * (u x / v x) := funext gR_eq
  have hsin_ge : (7 / 10 : ℝ) ≤ Real.sin (Real.pi / 2 * t) := by
    have h1 : Real.pi / 2 * t = Real.pi / 2 * (t - 1) + Real.pi / 2 := by ring
    rw [h1, Real.sin_add_pi_div_two]
    have hangle1 : -(Real.pi / 4) ≤ Real.pi / 2 * (t - 1) := by nlinarith [Real.pi_pos]
    have hangle2 : Real.pi / 2 * (t - 1) ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
    have hcos_pi4 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / 2 * (t - 1)) := by
      rcases le_total 0 (t - 1) with h0 | h0
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ hangle2
      · rw [← Real.cos_neg (Real.pi / 2 * (t - 1))]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by linarith)
    rw [Real.cos_pi_div_four] at hcos_pi4
    have hsq2 : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
      have : (7 / 5 : ℝ) ^ 2 ≤ 2 := by norm_num
      have h1' : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
        calc (7 / 5 : ℝ) = Real.sqrt ((7 / 5) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt this
      linarith
    linarith
  have hN := deltaN_deriv_bounds t
  have hD := deltaD_deriv_bounds t
  have hv_lo : (49 / 50 : ℝ) ≤ v t := by dsimp only [v]; linarith [(abs_le.mp hD.1).1]
  have hv_hi : v t ≤ 51 / 50 := by dsimp only [v]; linarith [(abs_le.mp hD.1).2]
  have hu_abs : |u t| ≤ 101 / 100 := by
    dsimp only [u]
    calc |Real.cos (Real.pi / 2 * t) + (deltaN (t : ℂ)).re|
        ≤ |Real.cos (Real.pi / 2 * t)| + |(deltaN (t : ℂ)).re| := abs_add_le _ _
      _ ≤ 1 + 1 / 100 := add_le_add (Real.abs_cos_le_one _) hN.1
      _ = 101 / 100 := by norm_num
  have hu_diff : HasDerivAt u (-(Real.pi / 2) * Real.sin (Real.pi / 2 * t) +
      deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t) t := by
    have h1 : HasDerivAt (fun y : ℝ => Real.cos (Real.pi / 2 * y))
        (-(Real.pi / 2) * Real.sin (Real.pi / 2 * t)) t := by
      have hmul : HasDerivAt (fun y : ℝ => Real.pi / 2 * y) (Real.pi / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
      have hc := (Real.hasDerivAt_cos (Real.pi / 2 * t)).comp t hmul
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => (deltaN (y : ℂ)).re)
        (deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t) t := by
      rw [deriv_re_comp_ofReal differentiable_deltaN.differentiableAt]
      exact hasDerivAt_re_comp_ofReal differentiable_deltaN.differentiableAt
    exact h1.add h2
  have hv_diff : HasDerivAt v (deriv (fun y : ℝ => (deltaD (y : ℂ)).re) t) t := by
    have h2 : HasDerivAt (fun y : ℝ => (deltaD (y : ℂ)).re)
        (deriv (fun y : ℝ => (deltaD (y : ℂ)).re) t) t := by
      rw [deriv_re_comp_ofReal differentiable_deltaD.differentiableAt]
      exact hasDerivAt_re_comp_ofReal differentiable_deltaD.differentiableAt
    have h3 : HasDerivAt v (0 + deriv (fun y : ℝ => (deltaD (y : ℂ)).re) t) t :=
      (hasDerivAt_const t (1 : ℝ)).add h2
    rwa [zero_add] at h3
  have hg_deriv : deriv gR t = -cStar *
      (((-(Real.pi / 2) * Real.sin (Real.pi / 2 * t) +
          deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t) * v t -
        u t * deriv (fun y : ℝ => (deltaD (y : ℂ)).re) t) / (v t) ^ 2) := by
    rw [hgR_eq]
    exact ((hu_diff.div hv_diff (by linarith)).const_mul (-cStar)).deriv
  rw [hg_deriv]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdu_le : -(Real.pi / 2) * Real.sin (Real.pi / 2 * t) +
      deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t ≤ -1 := by
    have h1 : (3 / 2 : ℝ) * (7 / 10) ≤ (Real.pi / 2) * Real.sin (Real.pi / 2 * t) :=
      mul_le_mul (by linarith) hsin_ge (by norm_num) (by positivity)
    linarith [(abs_le.mp hN.2.1).2]
  have huv_abs : |u t * deriv (fun y : ℝ => (deltaD (y : ℂ)).re) t| ≤ (101 / 100) * (1 / 25) := by
    rw [abs_mul]
    exact mul_le_mul hu_abs hD.2.1 (abs_nonneg _) (by norm_num)
  have hq_le : ((-(Real.pi / 2) * Real.sin (Real.pi / 2 * t) +
        deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t) * v t -
      u t * deriv (fun y : ℝ => (deltaD (y : ℂ)).re) t) / (v t) ^ 2 ≤ -1 / 2 := by
    rw [div_le_iff₀ (pow_pos (by linarith) 2)]
    have h1 : (-(Real.pi / 2) * Real.sin (Real.pi / 2 * t) +
        deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t) * v t ≤ -1 * (49 / 50) := by
      calc (-(Real.pi / 2) * Real.sin (Real.pi / 2 * t) +
              deriv (fun y : ℝ => (deltaN (y : ℂ)).re) t) * v t
          ≤ (-1) * v t := mul_le_mul_of_nonneg_right hdu_le (by linarith)
        _ ≤ (-1) * (49 / 50) := mul_le_mul_of_nonpos_left hv_lo (by norm_num)
    have hv2 : (v t) ^ 2 ≤ (51 / 50) ^ 2 := pow_le_pow_left₀ (by linarith) hv_hi 2
    linarith [(abs_le.mp huv_abs).1]
  have hcpos := cStar_pos
  nlinarith [hq_le, hcpos]

/-! ## Part 3: Universal recurrence solutions `UUniv` and `VUniv` matching `thetaD` and `thetaN` -/

/-- Base `q = -e^{-1}` of the universal Rogers–Ramanujan limit recurrence. -/
noncomputable def qVal : ℂ := -Complex.exp (-1)

lemma qVal_ne_zero : qVal ≠ 0 := by
  unfold qVal
  exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

lemma norm_qVal : ‖qVal‖ = Real.exp (-1) := by
  unfold qVal
  rw [norm_neg, Complex.norm_exp]
  simp

lemma norm_qVal_le_half : ‖qVal‖ ≤ 1 / 2 := by
  rw [norm_qVal]
  exact rexp_neg_one_le_half

lemma qVal_pow_eq (n : ℕ) : qVal ^ n = ((-1 : ℂ) ^ n) * Complex.exp (-(n : ℂ)) := by
  unfold qVal
  rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
  congr 2; ring

lemma qVal_zpow_eq (n : ℤ) : qVal ^ n = ((-1 : ℂ) ^ n) * Complex.exp (-(n : ℂ)) := by
  unfold qVal
  rw [neg_eq_neg_one_mul, mul_zpow, ← Complex.exp_int_mul]
  congr 2; ring

/-- `q`-Pochhammer symbol `(q; q)_n = ∏_{j=0}^{n-1} (1 - q^{j+1})`. -/
noncomputable def qPoch (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - qVal ^ (j + 1))

lemma qPoch_zero : qPoch 0 = 1 := by simp [qPoch]

lemma qPoch_succ (n : ℕ) : qPoch (n + 1) = qPoch n * (1 - qVal ^ (n + 1)) := by
  simp [qPoch, Finset.prod_range_succ]

/-- Weierstrass product lower bound: if `0 ≤ r j ≤ 1` then `1 - ∑ r j ≤ ∏ (1 - r j)`. -/
lemma one_sub_sum_le_prod_one_sub {r : ℕ → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) :
    ∀ s : Finset ℕ, 1 - ∑ j ∈ s, r j ≤ ∏ j ∈ s, (1 - r j) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ j ∈ s, (1 - r j) :=
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hr1 j)
    have h1a : 0 ≤ 1 - r a := sub_nonneg.mpr (hr1 a)
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, r j := Finset.sum_nonneg fun j _ => hr0 j
    calc 1 - (r a + ∑ j ∈ s, r j)
        ≤ (1 - r a) * (1 - ∑ j ∈ s, r j) := by nlinarith [hr0 a]
      _ ≤ (1 - r a) * ∏ j ∈ s, (1 - r j) := mul_le_mul_of_nonneg_left ih h1a

lemma one_half_le_norm_qPoch (n : ℕ) : (1 / 2 : ℝ) ≤ ‖qPoch n‖ := by
  cases n with
  | zero => simp [qPoch]; norm_num
  | succ m =>
    have hfirst : (1 : ℝ) ≤ ‖1 - qVal ^ 1‖ := by
      rw [pow_one, qVal, sub_neg_eq_add]
      have h1 : (1 : ℂ) + Complex.exp (-1) = ((1 + Real.exp (-1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp]; norm_num
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (-1 : ℝ)]
    have hsplit : qPoch (m + 1) = (1 - qVal ^ 1) * ∏ j ∈ Finset.range m, (1 - qVal ^ (j + 2)) := by
      unfold qPoch
      rw [Finset.prod_range_succ']
      ring
    rw [hsplit, norm_mul]
    have htail : (1 / 2 : ℝ) ≤ ‖∏ j ∈ Finset.range m, (1 - qVal ^ (j + 2))‖ := by
      rw [norm_prod]
      have hge : ∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 2)) ≤
          ∏ j ∈ Finset.range m, ‖1 - qVal ^ (j + 2)‖ := by
        refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
        · have : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        · have htri := norm_sub_norm_le (1 : ℂ) (qVal ^ (j + 2))
          rw [norm_one, norm_pow] at htri
          have hpow : ‖qVal‖ ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (j + 2) :=
            pow_le_pow_left₀ (norm_nonneg _) norm_qVal_le_half (j + 2)
          linarith
      refine le_trans ?_ hge
      refine le_trans ?_ (one_sub_sum_le_prod_one_sub (r := fun j => (1 / 2 : ℝ) ^ (j + 2))
        (fun j => by positivity) (fun j => pow_le_one₀ (by norm_num) (by norm_num)) (Finset.range m))
      have hsum_le : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 2) ≤ 1 / 2 := by
        have heq : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 2) =
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
        rw [heq]
        have hgeo : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
          have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          calc ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j
              ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j := hs.sum_le_tsum (Finset.range m) (fun _ _ => by positivity)
            _ = (1 - 1 / 2 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
            _ = 2 := by norm_num
        linarith
      linarith
    have hprod_pos : 0 ≤ ‖∏ j ∈ Finset.range m, (1 - qVal ^ (j + 2))‖ := norm_nonneg _
    nlinarith

lemma qPoch_ne_zero (n : ℕ) : qPoch n ≠ 0 := by
  intro h
  have := one_half_le_norm_qPoch n
  rw [h, norm_zero] at this
  linarith

lemma norm_qPoch_le (n : ℕ) : ‖qPoch n‖ ≤ 3 := by
  unfold qPoch
  rw [norm_prod]
  have h1 : ∏ j ∈ Finset.range n, ‖1 - qVal ^ (j + 1)‖ ≤
      ∏ j ∈ Finset.range n, Real.exp ((1 / 2 : ℝ) ^ (j + 1)) := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
    calc ‖1 - qVal ^ (j + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖qVal ^ (j + 1)‖ := norm_sub_le _ _
      _ = 1 + ‖qVal‖ ^ (j + 1) := by rw [norm_one, norm_pow]
      _ ≤ 1 + (1 / 2 : ℝ) ^ (j + 1) := by
          gcongr; exact norm_qVal_le_half
      _ ≤ Real.exp ((1 / 2 : ℝ) ^ (j + 1)) := by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (j + 1))]
  refine le_trans h1 ?_
  rw [← Real.exp_sum]
  have hsum : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    have heq : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [heq]
    have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hgeo : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
      calc ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j := hs.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
        _ = (1 - 1 / 2 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    linarith
  exact le_trans (Real.exp_le_exp.mpr hsum) (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num))

/-- Infinite `q`-Pochhammer symbol `(q; q)_∞ = lim_{n → ∞} (q; q)_n`. -/
noncomputable def qPochInf : ℂ := limUnder atTop qPoch

lemma tendsto_qPoch : Tendsto qPoch atTop (𝓝 qPochInf) := by
  have hc : CauchySeq qPoch := by
    refine cauchySeq_of_le_geometric (1 / 2) 3 (by norm_num) fun n => ?_
    rw [dist_eq_norm, qPoch_succ]
    have heq : qPoch n - qPoch n * (1 - qVal ^ (n + 1)) = qPoch n * qVal ^ (n + 1) := by ring
    rw [heq, norm_mul, norm_pow]
    have h1 := norm_qPoch_le n
    have h2 : ‖qVal‖ ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
      calc ‖qVal‖ ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) norm_qVal_le_half _
        _ ≤ (1 / 2 : ℝ) ^ n := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by norm_num)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  rwa [qPochInf, hL.limUnder_eq]

lemma one_half_le_norm_qPochInf : (1 / 2 : ℝ) ≤ ‖qPochInf‖ :=
  ge_of_tendsto (continuous_norm.tendsto _ |>.comp tendsto_qPoch)
    (Eventually.of_forall one_half_le_norm_qPoch)

lemma qPochInf_ne_zero : qPochInf ≠ 0 := by
  intro h
  have := one_half_le_norm_qPochInf
  rw [h, norm_zero] at this
  linarith

/-- Universal recurrence coefficient `b_n(θ) = (-1)^n exp(θ - n)`. -/
noncomputable def bUniv (θ : ℂ) (n : ℤ) : ℂ :=
  ((-1 : ℂ) ^ n) * Complex.exp (θ - (n : ℂ))

/-- Even product normalization `B_{2m}(θ) = exp(m θ - m(m+1))`. -/
noncomputable def BUnivEven (θ : ℂ) (m : ℤ) : ℂ :=
  Complex.exp ((m : ℂ) * θ - (m : ℂ) * ((m : ℂ) + 1))

/-- Odd product normalization `B_{2m+1}(θ) = (-1)^m exp(m θ - m(m+2))`. -/
noncomputable def BUnivOdd (θ : ℂ) (m : ℤ) : ℂ :=
  ((-1 : ℂ) ^ m) * Complex.exp ((m : ℂ) * θ - (m : ℂ) * ((m : ℂ) + 2))

lemma BUnivEven_step (θ : ℂ) (m : ℤ) :
    BUnivEven θ m = bUniv θ (2 * m) * BUnivEven θ (m - 1) := by
  unfold BUnivEven bUniv
  have hsign : (-1 : ℂ) ^ (2 * m) = 1 := by rw [zpow_mul]; norm_num
  rw [hsign, one_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma BUnivOdd_step (θ : ℂ) (m : ℤ) :
    BUnivOdd θ m = bUniv θ (2 * m + 1) * BUnivOdd θ (m - 1) := by
  unfold BUnivOdd bUniv
  have hsign1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
  have hsign2 : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
  rw [hsign1, hsign2]
  have : -1 * Complex.exp (θ - ↑(2 * m + 1)) * (-((-1 : ℂ) ^ m) *
      Complex.exp (↑(m - 1) * θ - ↑(m - 1) * (↑(m - 1) + 2))) =
      (-1 : ℂ) ^ m * (Complex.exp (θ - ↑(2 * m + 1)) *
        Complex.exp (↑(m - 1) * θ - ↑(m - 1) * (↑(m - 1) + 2))) := by ring
  rw [this, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma BUnivOdd_div_BUnivEven (θ : ℂ) (m : ℤ) :
    BUnivOdd θ (m - 1) / BUnivEven θ m = -Complex.exp (1 - θ) * qVal ^ (-m) := by
  unfold BUnivOdd BUnivEven
  rw [qVal_zpow_eq (-m), neg_one_zpow_neg]
  have hsign : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
  rw [hsign, neg_mul, neg_div, mul_div_assoc, ← Complex.exp_sub]
  have : -((-1 : ℂ) ^ m * Complex.exp (↑(m - 1) * θ - ↑(m - 1) * (↑(m - 1) + 2) - (↑m * θ - ↑m * (↑m + 1)))) =
      -((-1 : ℂ) ^ m) * Complex.exp (↑(m - 1) * θ - ↑(m - 1) * (↑(m - 1) + 2) - (↑m * θ - ↑m * (↑m + 1))) := by ring
  rw [this]
  have hrhs : -Complex.exp (1 - θ) * ((-1 : ℂ) ^ m * Complex.exp (-↑(-m))) =
      -((-1 : ℂ) ^ m) * (Complex.exp (1 - θ) * Complex.exp (-↑(-m))) := by ring
  rw [hrhs, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma BUnivEven_div_BUnivOdd (θ : ℂ) (m : ℤ) :
    BUnivEven θ m / BUnivOdd θ m = qVal ^ (-m) := by
  unfold BUnivEven BUnivOdd
  rw [qVal_zpow_eq (-m), neg_one_zpow_neg]
  have hinv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
    rw [← zpow_neg, neg_one_zpow_neg]
  calc Complex.exp ((m : ℂ) * θ - (m : ℂ) * ((m : ℂ) + 1)) /
        (((-1 : ℂ) ^ m) * Complex.exp ((m : ℂ) * θ - (m : ℂ) * ((m : ℂ) + 2)))
      = ((-1 : ℂ) ^ m)⁻¹ *
          (Complex.exp ((m : ℂ) * θ - (m : ℂ) * ((m : ℂ) + 1)) /
            Complex.exp ((m : ℂ) * θ - (m : ℂ) * ((m : ℂ) + 2))) := by ring
    _ = ((-1 : ℂ) ^ m) * Complex.exp (((m : ℂ) * θ - (m : ℂ) * ((m : ℂ) + 1)) -
          ((m : ℂ) * θ - (m : ℂ) * ((m : ℂ) + 2))) := by rw [hinv, ← Complex.exp_sub]
    _ = ((-1 : ℂ) ^ m) * Complex.exp (-((-m : ℤ) : ℂ)) := by congr 2; push_cast; ring

/-- Exact series for the rescaled universal solutions `U` and `V`. -/
noncomputable def uU (θ : ℂ) (m : ℤ) : ℂ :=
  ∑' k : ℕ, ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k)) * qVal ^ (-(2 * (k : ℤ) * m))

noncomputable def vU (θ : ℂ) (m : ℤ) : ℂ :=
  ∑' k : ℕ, ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k + 1)) * qVal ^ (-((2 * (k : ℤ) + 1) * m))

noncomputable def uV (θ : ℂ) (m : ℤ) : ℂ :=
  ∑' k : ℕ, ((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ (k * (k + 1)) / qPoch (2 * k + 1)) * qVal ^ (-((2 * (k : ℤ) + 1) * m))

noncomputable def vV (θ : ℂ) (m : ℤ) : ℂ :=
  ∑' k : ℕ, ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k * (k - 1)) / qPoch (2 * k)) * qVal ^ (-(2 * (k : ℤ) * m))

lemma norm_qVal_zpow (n : ℤ) : ‖qVal ^ n‖ = Real.exp (-(n : ℝ)) := by
  rw [qVal_zpow_eq, norm_mul, Complex.norm_exp]
  have h1 : ‖(-1 : ℂ) ^ n‖ = 1 := by
    rw [norm_zpow, norm_neg, norm_one, one_zpow]
  rw [h1, one_mul]
  simp

lemma summable_uU (θ : ℂ) (m : ℤ) :
    Summable (fun k : ℕ => ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k)) * qVal ^ (-(2 * (k : ℤ) * m))) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_exp_neg_quad 1 ((1 - θ.re) + 2 * (m : ℝ)) 0 zero_lt_one).mul_left 2)
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_exp, norm_pow, norm_qVal,
    norm_qVal_zpow]
  have hq : (1 / 2 : ℝ) ≤ ‖qPoch (2 * k)‖ := one_half_le_norm_qPoch (2 * k)
  have hnum_nonneg : 0 ≤ Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2 := by positivity
  have hdiv : Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2 / ‖qPoch (2 * k)‖ ≤
      2 * (Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine le_trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) ?_
  rw [mul_assoc]
  gcongr
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [sub_re, one_re, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, neg_neg]
  push_cast; linarith

lemma summable_vU (θ : ℂ) (m : ℤ) :
    Summable (fun k : ℕ => ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k + 1)) * qVal ^ (-((2 * (k : ℤ) + 1) * m))) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_exp_neg_quad 1 ((1 - θ.re) + 2 * (m : ℝ)) (m : ℝ) zero_lt_one).mul_left 2)
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_exp, norm_pow, norm_qVal,
    norm_qVal_zpow]
  have hq : (1 / 2 : ℝ) ≤ ‖qPoch (2 * k + 1)‖ := one_half_le_norm_qPoch (2 * k + 1)
  have hnum_nonneg : 0 ≤ Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2 := by positivity
  have hdiv : Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2 / ‖qPoch (2 * k + 1)‖ ≤
      2 * (Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine le_trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) ?_
  rw [mul_assoc]
  gcongr
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [sub_re, one_re, Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_one, neg_neg]
  push_cast; linarith

lemma summable_uV (θ : ℂ) (m : ℤ) :
    Summable (fun k : ℕ => ((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ (k * (k + 1)) / qPoch (2 * k + 1)) * qVal ^ (-((2 * (k : ℤ) + 1) * m))) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_exp_neg_quad 1 (-θ.re + 2 * (m : ℝ)) (1 - θ.re + (m : ℝ)) zero_lt_one).mul_left 2)
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_exp, norm_pow, norm_qVal,
    norm_qVal_zpow]
  have hq : (1 / 2 : ℝ) ≤ ‖qPoch (2 * k + 1)‖ := one_half_le_norm_qPoch (2 * k + 1)
  have hnum_nonneg : 0 ≤ Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k * (k + 1)) := by positivity
  have hdiv : Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k * (k + 1)) / ‖qPoch (2 * k + 1)‖ ≤
      2 * (Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k * (k + 1))) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine le_trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) ?_
  rw [mul_assoc]
  gcongr
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [sub_re, one_re, Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_one, neg_neg]
  push_cast; linarith

lemma summable_vV (θ : ℂ) (m : ℤ) :
    Summable (fun k : ℕ => ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k * (k - 1)) / qPoch (2 * k)) * qVal ^ (-(2 * (k : ℤ) * m))) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_exp_neg_quad 1 ((2 - θ.re) + 2 * (m : ℝ)) 0 zero_lt_one).mul_left 2)
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_exp, norm_pow, norm_qVal,
    norm_qVal_zpow]
  have hq : (1 / 2 : ℝ) ≤ ‖qPoch (2 * k)‖ := one_half_le_norm_qPoch (2 * k)
  have hnum_nonneg : 0 ≤ Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ (k * (k - 1)) := by positivity
  have hdiv : Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ (k * (k - 1)) / ‖qPoch (2 * k)‖ ≤
      2 * (Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ (k * (k - 1))) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine le_trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) ?_
  rw [mul_assoc]
  gcongr
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hkk : ((k * (k - 1) : ℕ) : ℝ) ≥ (k : ℝ) ^ 2 - (k : ℝ) := by
    cases k with
    | zero => simp
    | succ k' => push_cast; ring_nf; rfl
  simp only [sub_re, one_re, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, neg_neg]
  nlinarith

lemma uU_sub_prev (θ : ℂ) (m : ℤ) :
    uU θ m - uU θ (m - 1) = -Complex.exp (1 - θ) * qVal ^ (-m) * vU θ (m - 1) := by
  unfold uU vU
  rw [← (summable_uU θ m).tsum_sub (summable_uU θ (m - 1))]
  have hsub : Summable (fun k : ℕ =>
      ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k)) * qVal ^ (-(2 * (k : ℤ) * m)) -
      ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k)) * qVal ^ (-(2 * (k : ℤ) * (m - 1)))) :=
    (summable_uU θ m).sub (summable_uU θ (m - 1))
  rw [hsub.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, zpow_zero, sub_self, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hq : qPoch (2 * (j + 1)) = qPoch (2 * j + 1) * (1 - qVal ^ (2 * j + 2)) := by
    have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [this, qPoch_succ]
  have h1 : qVal ^ (-(2 * ((j + 1 : ℕ) : ℤ) * (m - 1))) =
      qVal ^ (-(2 * ((j + 1 : ℕ) : ℤ) * m)) * qVal ^ (2 * j + 2) := by
    rw [← zpow_natCast qVal (2 * j + 2), ← zpow_add₀ qVal_ne_zero]
    congr 1; push_cast; ring
  have h2 : qVal ^ (-(2 * ((j + 1 : ℕ) : ℤ) * m)) = qVal ^ (-m) * qVal ^ (-((2 * (j : ℤ) + 1) * (m - 1))) *
      qVal ^ (-(2 * (j : ℤ) + 1)) := by
    rw [← zpow_add₀ qVal_ne_zero, ← zpow_add₀ qVal_ne_zero]
    congr 1; push_cast; ring
  have h3 : qVal ^ ((j + 1) ^ 2) = qVal ^ (j ^ 2) * qVal ^ (2 * j + 1) := by
    rw [← pow_add]; congr 1; ring
  have hcancel : qVal ^ (2 * j + 1) * qVal ^ (-(2 * (j : ℤ) + 1)) = 1 := by
    rw [← zpow_natCast qVal (2 * j + 1), ← zpow_add₀ qVal_ne_zero]
    have : ((2 * j + 1 : ℕ) : ℤ) + -(2 * (j : ℤ) + 1) = 0 := by push_cast; ring
    rw [this, zpow_zero]
  have hne1 : 1 - qVal ^ (2 * j + 2) ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    rw [norm_zero] at hnorm
    have hle : ‖qVal ^ (2 * j + 2)‖ ≤ 1 / 2 := by
      rw [norm_pow]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) norm_qVal_le_half _)
        (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    have htri := norm_sub_norm_le (1 : ℂ) (qVal ^ (2 * j + 2))
    rw [norm_one] at htri; linarith
  have hne2 : qPoch (2 * j + 1) ≠ 0 := qPoch_ne_zero _
  rw [h1, hq, pow_succ', h3, h2]
  have hfac : ((-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ j *
      (qVal ^ j ^ 2 * qVal ^ (2 * j + 1)) / (qPoch (2 * j + 1) * (1 - qVal ^ (2 * j + 2))) *
      (qVal ^ (-m) * qVal ^ (-((2 * (j : ℤ) + 1) * (m - 1))) * qVal ^ (-(2 * (j : ℤ) + 1)))) =
      ((-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ j * qVal ^ j ^ 2 *
        qVal ^ (-m) * qVal ^ (-((2 * (j : ℤ) + 1) * (m - 1))) /
        (qPoch (2 * j + 1) * (1 - qVal ^ (2 * j + 2)))) *
      (qVal ^ (2 * j + 1) * qVal ^ (-(2 * (j : ℤ) + 1))) := by ring
  rw [show (-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ j * (qVal ^ j ^ 2 * qVal ^ (2 * j + 1)) /
        (qPoch (2 * j + 1) * (1 - qVal ^ (2 * j + 2))) *
        (qVal ^ (-m) * qVal ^ (-((2 * (j : ℤ) + 1) * (m - 1))) * qVal ^ (-(2 * (j : ℤ) + 1))) -
      (-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ j * (qVal ^ j ^ 2 * qVal ^ (2 * j + 1)) /
        (qPoch (2 * j + 1) * (1 - qVal ^ (2 * j + 2))) *
        (qVal ^ (-m) * qVal ^ (-((2 * (j : ℤ) + 1) * (m - 1))) * qVal ^ (-(2 * (j : ℤ) + 1)) * qVal ^ (2 * j + 2)) =
      ((-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ j * (qVal ^ j ^ 2 * qVal ^ (2 * j + 1)) /
        (qPoch (2 * j + 1) * (1 - qVal ^ (2 * j + 2))) *
        (qVal ^ (-m) * qVal ^ (-((2 * (j : ℤ) + 1) * (m - 1))) * qVal ^ (-(2 * (j : ℤ) + 1)))) *
        (1 - qVal ^ (2 * j + 2)) by ring, hfac, hcancel, mul_one]
  field_simp [hne1, hne2]

lemma vU_sub_prev (θ : ℂ) (m : ℤ) :
    vU θ m - vU θ (m - 1) = qVal ^ (-m) * uU θ m := by
  unfold vU uU
  rw [← (summable_vU θ m).tsum_sub (summable_vU θ (m - 1)), ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hq : qPoch (2 * k + 1) = qPoch (2 * k) * (1 - qVal ^ (2 * k + 1)) := qPoch_succ (2 * k)
  have h1 : qVal ^ (-((2 * (k : ℤ) + 1) * (m - 1))) =
      qVal ^ (-((2 * (k : ℤ) + 1) * m)) * qVal ^ (2 * k + 1) := by
    rw [← zpow_natCast qVal (2 * k + 1), ← zpow_add₀ qVal_ne_zero]
    congr 1; push_cast; ring
  have h2 : qVal ^ (-((2 * (k : ℤ) + 1) * m)) = qVal ^ (-m) * qVal ^ (-(2 * (k : ℤ) * m)) := by
    rw [← zpow_add₀ qVal_ne_zero]
    congr 1; ring
  have hne1 : 1 - qVal ^ (2 * k + 1) ≠ 0 := by
    intro h
    have hle : ‖qVal ^ (2 * k + 1)‖ ≤ 1 / 2 := by
      rw [norm_pow]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) norm_qVal_le_half _)
        (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    have htri := norm_sub_norm_le (1 : ℂ) (qVal ^ (2 * k + 1))
    rw [h, norm_zero, norm_one] at htri; linarith
  have hne2 : qPoch (2 * k) ≠ 0 := qPoch_ne_zero _
  rw [h1, hq, h2]
  field_simp [hne1, hne2]

lemma uV_sub_prev (θ : ℂ) (m : ℤ) :
    uV θ m - uV θ (m - 1) = -Complex.exp (1 - θ) * qVal ^ (-m) * vV θ (m - 1) := by
  unfold uV vV
  rw [← (summable_uV θ m).tsum_sub (summable_uV θ (m - 1)), ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hq : qPoch (2 * k + 1) = qPoch (2 * k) * (1 - qVal ^ (2 * k + 1)) := qPoch_succ (2 * k)
  have h1 : qVal ^ (-((2 * (k : ℤ) + 1) * (m - 1))) =
      qVal ^ (-((2 * (k : ℤ) + 1) * m)) * qVal ^ (2 * k + 1) := by
    rw [← zpow_natCast qVal (2 * k + 1), ← zpow_add₀ qVal_ne_zero]
    congr 1; push_cast; ring
  have h2 : qVal ^ (-((2 * (k : ℤ) + 1) * m)) =
      qVal ^ (-m) * qVal ^ (-(2 * (k : ℤ) * (m - 1))) * qVal ^ (-(2 * (k : ℤ))) := by
    rw [← zpow_add₀ qVal_ne_zero, ← zpow_add₀ qVal_ne_zero]
    congr 1; ring
  have h3 : qVal ^ (k * (k + 1)) = qVal ^ (k * (k - 1)) * qVal ^ (2 * k) := by
    rw [← pow_add]; congr 1
    cases k with
    | zero => simp
    | succ k' => simp; ring
  have hcancel : qVal ^ (2 * k) * qVal ^ (-(2 * (k : ℤ))) = 1 := by
    rw [← zpow_natCast qVal (2 * k), ← zpow_add₀ qVal_ne_zero]
    have : ((2 * k : ℕ) : ℤ) + -(2 * (k : ℤ)) = 0 := by push_cast; ring
    rw [this, zpow_zero]
  have hne1 : 1 - qVal ^ (2 * k + 1) ≠ 0 := by
    intro h
    have hle : ‖qVal ^ (2 * k + 1)‖ ≤ 1 / 2 := by
      rw [norm_pow]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) norm_qVal_le_half _)
        (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    have htri := norm_sub_norm_le (1 : ℂ) (qVal ^ (2 * k + 1))
    rw [h, norm_zero, norm_one] at htri; linarith
  have hne2 : qPoch (2 * k) ≠ 0 := qPoch_ne_zero _
  rw [h1, hq, pow_succ', h3, h2]
  have hfac : ((-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ k *
      (qVal ^ (k * (k - 1)) * qVal ^ (2 * k)) / (qPoch (2 * k) * (1 - qVal ^ (2 * k + 1))) *
      (qVal ^ (-m) * qVal ^ (-(2 * (k : ℤ) * (m - 1))) * qVal ^ (-(2 * (k : ℤ))))) =
      ((-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ k * qVal ^ (k * (k - 1)) *
        qVal ^ (-m) * qVal ^ (-(2 * (k : ℤ) * (m - 1))) /
        (qPoch (2 * k) * (1 - qVal ^ (2 * k + 1)))) *
      (qVal ^ (2 * k) * qVal ^ (-(2 * (k : ℤ)))) := by ring
  rw [show (-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ k * (qVal ^ (k * (k - 1)) * qVal ^ (2 * k)) /
        (qPoch (2 * k) * (1 - qVal ^ (2 * k + 1))) *
        (qVal ^ (-m) * qVal ^ (-(2 * (k : ℤ) * (m - 1))) * qVal ^ (-(2 * (k : ℤ)))) -
      (-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ k * (qVal ^ (k * (k - 1)) * qVal ^ (2 * k)) /
        (qPoch (2 * k) * (1 - qVal ^ (2 * k + 1))) *
        (qVal ^ (-m) * qVal ^ (-(2 * (k : ℤ) * (m - 1))) * qVal ^ (-(2 * (k : ℤ))) * qVal ^ (2 * k + 1)) =
      ((-Complex.exp (1 - θ)) * (-Complex.exp (1 - θ)) ^ k * (qVal ^ (k * (k - 1)) * qVal ^ (2 * k)) /
        (qPoch (2 * k) * (1 - qVal ^ (2 * k + 1))) *
        (qVal ^ (-m) * qVal ^ (-(2 * (k : ℤ) * (m - 1))) * qVal ^ (-(2 * (k : ℤ))))) *
        (1 - qVal ^ (2 * k + 1)) by ring, hfac, hcancel, mul_one]
  field_simp [hne1, hne2]

lemma vV_sub_prev (θ : ℂ) (m : ℤ) :
    vV θ m - vV θ (m - 1) = qVal ^ (-m) * uV θ m := by
  unfold vV uV
  rw [← (summable_vV θ m).tsum_sub (summable_vV θ (m - 1))]
  have hsub : Summable (fun k : ℕ =>
      ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k * (k - 1)) / qPoch (2 * k)) * qVal ^ (-(2 * (k : ℤ) * m)) -
      ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k * (k - 1)) / qPoch (2 * k)) * qVal ^ (-(2 * (k : ℤ) * (m - 1)))) :=
    (summable_vV θ m).sub (summable_vV θ (m - 1))
  rw [hsub.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, zpow_zero, sub_self, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hq : qPoch (2 * (j + 1)) = qPoch (2 * j + 1) * (1 - qVal ^ (2 * j + 2)) := by
    have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [this, qPoch_succ]
  have h1 : qVal ^ (-(2 * ((j + 1 : ℕ) : ℤ) * (m - 1))) =
      qVal ^ (-(2 * ((j + 1 : ℕ) : ℤ) * m)) * qVal ^ (2 * j + 2) := by
    rw [← zpow_natCast qVal (2 * j + 2), ← zpow_add₀ qVal_ne_zero]
    congr 1; push_cast; ring
  have h2 : qVal ^ (-(2 * ((j + 1 : ℕ) : ℤ) * m)) =
      qVal ^ (-m) * qVal ^ (-((2 * (j : ℤ) + 1) * m)) := by
    rw [← zpow_add₀ qVal_ne_zero]
    congr 1; push_cast; ring
  have hne1 : 1 - qVal ^ (2 * j + 2) ≠ 0 := by
    intro h
    have hle : ‖qVal ^ (2 * j + 2)‖ ≤ 1 / 2 := by
      rw [norm_pow]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) norm_qVal_le_half _)
        (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    have htri := norm_sub_norm_le (1 : ℂ) (qVal ^ (2 * j + 2))
    rw [h, norm_zero, norm_one] at htri; linarith
  have hne2 : qPoch (2 * j + 1) ≠ 0 := qPoch_ne_zero _
  have hjj : (j + 1) * (j + 1 - 1) = j * (j + 1) := by simp [mul_comm]
  rw [h1, hq, h2, hjj]
  field_simp [hne1, hne2]

/-- The two canonical universal solutions `U_n(θ)` and `V_n(θ)` on `ℤ`. -/
noncomputable def UUniv (θ : ℂ) (n : ℤ) : ℂ :=
  if n % 2 = 0 then BUnivEven θ (n / 2) * uU θ (n / 2)
  else BUnivOdd θ ((n - 1) / 2) * vU θ ((n - 1) / 2)

noncomputable def VUniv (θ : ℂ) (n : ℤ) : ℂ :=
  if n % 2 = 0 then BUnivEven θ (n / 2) * uV θ (n / 2)
  else BUnivOdd θ ((n - 1) / 2) * vV θ ((n - 1) / 2)

lemma UUniv_even (θ : ℂ) (m : ℤ) : UUniv θ (2 * m) = BUnivEven θ m * uU θ m := by
  unfold UUniv
  simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

lemma UUniv_odd (θ : ℂ) (m : ℤ) : UUniv θ (2 * m + 1) = BUnivOdd θ m * vU θ m := by
  unfold UUniv
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  rw [if_neg hmod, hdiv]

lemma VUniv_even (θ : ℂ) (m : ℤ) : VUniv θ (2 * m) = BUnivEven θ m * uV θ m := by
  unfold VUniv
  simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

lemma VUniv_odd (θ : ℂ) (m : ℤ) : VUniv θ (2 * m + 1) = BUnivOdd θ m * vV θ m := by
  unfold VUniv
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  rw [if_neg hmod, hdiv]

lemma UUniv_rec (θ : ℂ) (n : ℤ) :
    UUniv θ n = UUniv θ (n - 1) + bUniv θ n * UUniv θ (n - 2) := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by ring
    have hm1 : 2 * m - 1 = 2 * (m - 1) + 1 := by ring
    have hm2 : 2 * m - 2 = 2 * (m - 1) := by ring
    rw [h2m, hm1, hm2, UUniv_even, UUniv_odd, UUniv_even]
    have hsub := uU_sub_prev θ m
    have hB := BUnivEven_step θ m
    have hdiv := BUnivOdd_div_BUnivEven θ m
    have hBe_ne : BUnivEven θ m ≠ 0 := Complex.exp_ne_zero _
    have hmul : BUnivEven θ m * (-Complex.exp (1 - θ) * qVal ^ (-m)) = BUnivOdd θ (m - 1) := by
      rw [← hdiv, mul_div_cancel₀ _ hBe_ne]
    calc BUnivEven θ m * uU θ m
        = BUnivEven θ m * (uU θ (m - 1) + (-Complex.exp (1 - θ) * qVal ^ (-m)) * vU θ (m - 1)) := by
          rw [← hsub]; ring
      _ = (BUnivEven θ m * (-Complex.exp (1 - θ) * qVal ^ (-m))) * vU θ (m - 1) +
            BUnivEven θ m * uU θ (m - 1) := by ring
      _ = BUnivOdd θ (m - 1) * vU θ (m - 1) + bUniv θ (2 * m) * (BUnivEven θ (m - 1) * uU θ (m - 1)) := by
          rw [hmul, hB]; ring
  · have hm1 : 2 * m + 1 - 1 = 2 * m := by ring
    have hm2 : 2 * m + 1 - 2 = 2 * (m - 1) + 1 := by ring
    rw [hm1, hm2, UUniv_odd, UUniv_even, UUniv_odd]
    have hsub := vU_sub_prev θ m
    have hB := BUnivOdd_step θ m
    have hdiv := BUnivEven_div_BUnivOdd θ m
    have hBo_ne : BUnivOdd θ m ≠ 0 := by
      unfold BUnivOdd
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
    have hmul : BUnivOdd θ m * qVal ^ (-m) = BUnivEven θ m := by
      rw [← hdiv, mul_div_cancel₀ _ hBo_ne]
    calc BUnivOdd θ m * vU θ m
        = BUnivOdd θ m * (vU θ (m - 1) + qVal ^ (-m) * uU θ m) := by rw [← hsub]; ring
      _ = (BUnivOdd θ m * qVal ^ (-m)) * uU θ m + BUnivOdd θ m * vU θ (m - 1) := by ring
      _ = BUnivEven θ m * uU θ m + bUniv θ (2 * m + 1) * (BUnivOdd θ (m - 1) * vU θ (m - 1)) := by
          rw [hmul, hB]; ring

lemma VUniv_rec (θ : ℂ) (n : ℤ) :
    VUniv θ n = VUniv θ (n - 1) + bUniv θ n * VUniv θ (n - 2) := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by ring
    have hm1 : 2 * m - 1 = 2 * (m - 1) + 1 := by ring
    have hm2 : 2 * m - 2 = 2 * (m - 1) := by ring
    rw [h2m, hm1, hm2, VUniv_even, VUniv_odd, VUniv_even]
    have hsub := uV_sub_prev θ m
    have hB := BUnivEven_step θ m
    have hdiv := BUnivOdd_div_BUnivEven θ m
    have hBe_ne : BUnivEven θ m ≠ 0 := Complex.exp_ne_zero _
    have hmul : BUnivEven θ m * (-Complex.exp (1 - θ) * qVal ^ (-m)) = BUnivOdd θ (m - 1) := by
      rw [← hdiv, mul_div_cancel₀ _ hBe_ne]
    calc BUnivEven θ m * uV θ m
        = BUnivEven θ m * (uV θ (m - 1) + (-Complex.exp (1 - θ) * qVal ^ (-m)) * vV θ (m - 1)) := by
          rw [← hsub]; ring
      _ = (BUnivEven θ m * (-Complex.exp (1 - θ) * qVal ^ (-m))) * vV θ (m - 1) +
            BUnivEven θ m * uV θ (m - 1) := by ring
      _ = BUnivOdd θ (m - 1) * vV θ (m - 1) + bUniv θ (2 * m) * (BUnivEven θ (m - 1) * uV θ (m - 1)) := by
          rw [hmul, hB]; ring
  · have hm1 : 2 * m + 1 - 1 = 2 * m := by ring
    have hm2 : 2 * m + 1 - 2 = 2 * (m - 1) + 1 := by ring
    rw [hm1, hm2, VUniv_odd, VUniv_even, VUniv_odd]
    have hsub := vV_sub_prev θ m
    have hB := BUnivOdd_step θ m
    have hdiv := BUnivEven_div_BUnivOdd θ m
    have hBo_ne : BUnivOdd θ m ≠ 0 := by
      unfold BUnivOdd
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
    have hmul : BUnivOdd θ m * qVal ^ (-m) = BUnivEven θ m := by
      rw [← hdiv, mul_div_cancel₀ _ hBo_ne]
    calc BUnivOdd θ m * vV θ m
        = BUnivOdd θ m * (vV θ (m - 1) + qVal ^ (-m) * uV θ m) := by rw [← hsub]; ring
      _ = (BUnivOdd θ m * qVal ^ (-m)) * uV θ m + BUnivOdd θ m * vV θ (m - 1) := by ring
      _ = BUnivEven θ m * uV θ m + bUniv θ (2 * m + 1) * (BUnivOdd θ (m - 1) * vV θ (m - 1)) := by
          rw [hmul, hB]; ring

/-- Limiting values `U_∞(θ)` and `V_∞(θ)` expressed via `thetaD` and `thetaN`. -/
noncomputable def UInf (θ : ℂ) : ℂ :=
  (1 / qPochInf) * Complex.exp ((1 - θ) ^ 2 / 4) * thetaD θ

noncomputable def VInf (θ : ℂ) : ℂ :=
  -(1 / qPochInf) * Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2) * thetaN θ

lemma exp_half_mul_VInf_div_UInf (θ : ℂ) (hD : thetaD θ ≠ 0) :
    Complex.exp (θ / 2) * (VInf θ / UInf θ) = gFun θ := by
  unfold VInf UInf gFun
  have h1 : (1 / qPochInf) ≠ 0 := one_div_ne_zero qPochInf_ne_zero
  have h2 : Complex.exp ((1 - θ) ^ 2 / 4) ≠ 0 := Complex.exp_ne_zero _
  have hexp : Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2) =
      Complex.exp ((1 - θ) ^ 2 / 4) * Complex.exp (3 / 4) * Complex.exp (-(θ / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, sub_eq_add_neg]
  have hcancel : Complex.exp (θ / 2) * Complex.exp (-(θ / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hexp]
  have hqp : qPochInf ≠ 0 := qPochInf_ne_zero
  calc Complex.exp (θ / 2) *
        (-(1 / qPochInf) * (Complex.exp ((1 - θ) ^ 2 / 4) * Complex.exp (3 / 4) * Complex.exp (-(θ / 2))) *
            thetaN θ / (1 / qPochInf * Complex.exp ((1 - θ) ^ 2 / 4) * thetaD θ))
      = -(Complex.exp (θ / 2) * Complex.exp (-(θ / 2))) * Complex.exp (3 / 4) * (thetaN θ / thetaD θ) := by
        field_simp [hqp, h2, hD]
    _ = -Complex.exp (3 / 4) * (thetaN θ / thetaD θ) := by rw [hcancel]; ring

/-- Explicit shifted-sum form of `UUniv θ (2 * L)` for `L : ℕ`. -/
lemma UUniv_two_nat_eq (θ : ℂ) (L : ℕ) :
    UUniv θ (2 * (L : ℤ)) =
      ∑' k : ℕ, (1 / qPoch (2 * k)) *
        Complex.exp (-(((k : ℤ) - (L : ℤ)) : ℂ) ^ 2 + (((k : ℤ) - (L : ℤ)) : ℂ) * (1 - θ)) := by
  rw [UUniv_even, uU, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold BUnivEven
  rw [qVal_pow_eq (k ^ 2), qVal_zpow_eq (-(2 * (k : ℤ) * (L : ℤ)))]
  have hsign1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k ^ 2) = 1 := by
    rw [← pow_add]
    have hev : Even (k + k ^ 2) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r + 2 * r ^ 2, by ring⟩
      · exact ⟨2 * r ^ 2 + 3 * r + 1, by ring⟩
    exact hev.neg_one_pow
  have hsign2 : (-1 : ℂ) ^ (-(2 * (k : ℤ) * (L : ℤ))) = 1 := by
    have : -(2 * (k : ℤ) * (L : ℤ)) = 2 * (-((k : ℤ) * (L : ℤ))) := by ring
    rw [this, zpow_mul]; norm_num
  have hnegpow : (-Complex.exp (1 - θ)) ^ k = (-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * (1 - θ)) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
  rw [hnegpow, hsign2, one_mul, Int.cast_natCast]
  have hrearr : Complex.exp ((L : ℂ) * θ - (L : ℂ) * ((L : ℂ) + 1)) *
      (((-1 : ℂ) ^ k * Complex.exp ((k : ℂ) * (1 - θ)) * ((-1 : ℂ) ^ (k ^ 2) * Complex.exp (-(k ^ 2 : ℕ))) /
        qPoch (2 * k)) * Complex.exp (-(-(2 * (k : ℤ) * (L : ℤ)) : ℤ))) =
      (((-1 : ℂ) ^ k * (-1 : ℂ) ^ (k ^ 2)) / qPoch (2 * k)) *
        (Complex.exp ((L : ℂ) * θ - (L : ℂ) * ((L : ℂ) + 1)) *
          Complex.exp ((k : ℂ) * (1 - θ)) * Complex.exp (-(k ^ 2 : ℕ)) *
          Complex.exp (-(-(2 * (k : ℤ) * (L : ℤ)) : ℤ))) := by ring
  rw [hrearr, hsign1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Explicit shifted-sum form of `VUniv θ (2 * L)` for `L : ℕ`. -/
lemma VUniv_two_nat_eq (θ : ℂ) (L : ℕ) :
    VUniv θ (2 * (L : ℤ)) =
      ∑' k : ℕ, (1 / qPoch (2 * k + 1)) *
        ((-1 : ℂ) ^ ((k : ℤ) - (L : ℤ) + 1)) *
        Complex.exp (-(((k : ℤ) - (L : ℤ)) : ℂ) ^ 2 + 1 - ((((k : ℤ) - (L : ℤ)) : ℂ) + 1) * θ) := by
  rw [VUniv_even, uV, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold BUnivEven
  rw [qVal_pow_eq (k * (k + 1)), qVal_zpow_eq (-((2 * (k : ℤ) + 1) * (L : ℤ)))]
  have hsign1 : (-1 : ℂ) ^ (k * (k + 1)) = 1 := (Nat.even_mul_succ_self k).neg_one_pow
  have hsign2 : (-1 : ℂ) ^ (-((2 * (k : ℤ) + 1) * (L : ℤ))) = (-1 : ℂ) ^ (-(L : ℤ)) := by
    have : -((2 * (k : ℤ) + 1) * (L : ℤ)) = 2 * (-((k : ℤ) * (L : ℤ))) + -(L : ℤ) := by ring
    rw [this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
    norm_num
  have hsign3 : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (-(L : ℤ)) = (-1 : ℂ) ^ ((k : ℤ) - (L : ℤ) + 1) := by
    rw [← zpow_natCast (-1 : ℂ) (k + 1), ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    congr 1; push_cast; ring
  have hnegpow : (-Complex.exp (1 - θ)) ^ (k + 1) =
      (-1 : ℂ) ^ (k + 1) * Complex.exp (((k + 1 : ℕ) : ℂ) * (1 - θ)) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
  rw [hnegpow, hsign1, one_mul, hsign2, Int.cast_natCast]
  have hrearr : Complex.exp ((L : ℂ) * θ - (L : ℂ) * ((L : ℂ) + 1)) *
      (((-1 : ℂ) ^ (k + 1) * Complex.exp (((k + 1 : ℕ) : ℂ) * (1 - θ)) * Complex.exp (-(k * (k + 1) : ℕ)) /
        qPoch (2 * k + 1)) * ((-1 : ℂ) ^ (-(L : ℤ)) * Complex.exp (-(-((2 * (k : ℤ) + 1) * (L : ℤ)) : ℤ)))) =
      (1 / qPoch (2 * k + 1)) * ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (-(L : ℤ))) *
        (Complex.exp ((L : ℂ) * θ - (L : ℂ) * ((L : ℂ) + 1)) *
          Complex.exp (((k + 1 : ℕ) : ℂ) * (1 - θ)) * Complex.exp (-(k * (k + 1) : ℕ)) *
          Complex.exp (-(-((2 * (k : ℤ) + 1) * (L : ℤ)) : ℤ))) := by ring
  rw [hrearr, hsign3, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Uniform bounds on `uU, vU, uV, vV` at `m = -L` for `|θ.re| ≤ 3, |θ.im| ≤ 1`. -/
lemma universal_left_bounds {θ : ℂ} (hre : |θ.re| ≤ 3) (L : ℕ) (hL : 10 ≤ L) :
    ‖uU θ (-(L : ℤ)) - 1‖ ≤ 4 * Real.exp (-(L : ℝ)) ∧
    ‖vU θ (-(L : ℤ))‖ ≤ 4 * Real.exp (-(L : ℝ)) ∧
    ‖uV θ (-(L : ℤ))‖ ≤ 4 * Real.exp (4 - (L : ℝ)) ∧
    ‖vV θ (-(L : ℤ)) - 1‖ ≤ 4 * Real.exp (-(L : ℝ)) := by
  have hθ : 1 - θ.re ≤ 4 := by linarith [(abs_le.mp hre).1]
  have hL_real : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  -- Helper: geometric tail bound `∑_{k ≥ 0} 2 * exp(-k^2 - 5*k) ≤ 4`
  have hgeo_sum : ∀ c : ℝ, (∑' k : ℕ, 2 * Real.exp (c - (k : ℝ))) ≤ 4 * Real.exp c := by
    intro c
    have h1 : ∀ k : ℕ, 2 * Real.exp (c - (k : ℝ)) ≤ 2 * Real.exp c * (1 / 2 : ℝ) ^ k := fun k => by
      rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (rexp_neg_nat_le k) (by positivity)
    have hs_geo : Summable (fun k : ℕ => 2 * Real.exp c * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    calc (∑' k : ℕ, 2 * Real.exp (c - (k : ℝ)))
        ≤ ∑' k : ℕ, 2 * Real.exp c * (1 / 2 : ℝ) ^ k :=
          (Summable.of_nonneg_of_le (fun _ => by positivity) h1 hs_geo).tsum_le_tsum h1 hs_geo
      _ = 2 * Real.exp c * (1 - 1 / 2 : ℝ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      _ = 4 * Real.exp c := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `uU θ (-L) - 1`
    have hu := (summable_uU θ (-(L : ℤ))).tsum_eq_zero_add
    have h0 : ((-Complex.exp (1 - θ)) ^ 0 * qVal ^ (0 ^ 2) / qPoch (2 * 0)) *
        qVal ^ (-(2 * ((0 : ℕ) : ℤ) * -(L : ℤ))) = 1 := by simp [qPoch]
    rw [uU, hu, h0, add_sub_cancel_left]
    have hterm : ∀ k : ℕ,
        ‖((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ ((k + 1) ^ 2) / qPoch (2 * (k + 1))) *
          qVal ^ (-(2 * ((k + 1 : ℕ) : ℤ) * -(L : ℤ)))‖ ≤
        2 * Real.exp (-(L : ℝ) - (k : ℝ)) := by
      intro k
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_exp, norm_pow, norm_qVal,
        norm_qVal_zpow]
      have hq : (1 / 2 : ℝ) ≤ ‖qPoch (2 * (k + 1))‖ := one_half_le_norm_qPoch _
      have hdiv : Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k + 1) ^ 2 / ‖qPoch (2 * (k + 1))‖ ≤
          2 * (Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k + 1) ^ 2) := by
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k + 1) ^ 2 := by positivity
        nlinarith
      refine le_trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) ?_
      rw [mul_assoc]
      gcongr
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [sub_re, one_re, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        mul_neg, neg_neg]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
    have hs_b : Summable (fun k : ℕ => 2 * Real.exp (-(L : ℝ) - (k : ℝ))) := by
      have : (fun k : ℕ => 2 * Real.exp (-(L : ℝ) - (k : ℝ))) =
          fun k => (2 * Real.exp (-(L : ℝ))) * (Real.exp (-1)) ^ k := by
        ext k; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [this]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le (lt_of_le_of_lt rexp_neg_one_le_half (by norm_num))).mul_left _
    calc ‖∑' k : ℕ, ((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ ((k + 1) ^ 2) / qPoch (2 * (k + 1))) *
            qVal ^ (-(2 * ((k + 1 : ℕ) : ℤ) * -(L : ℤ)))‖
        ≤ ∑' k : ℕ, ‖((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ ((k + 1) ^ 2) / qPoch (2 * (k + 1))) *
            qVal ^ (-(2 * ((k + 1 : ℕ) : ℤ) * -(L : ℤ)))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_b)
      _ ≤ ∑' k : ℕ, 2 * Real.exp (-(L : ℝ) - (k : ℝ)) :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_b).tsum_le_tsum hterm hs_b
      _ ≤ 4 * Real.exp (-(L : ℝ)) := hgeo_sum _
  · -- `vU θ (-L)`
    unfold vU
    have hterm : ∀ k : ℕ,
        ‖((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k + 1)) *
          qVal ^ (-((2 * (k : ℤ) + 1) * -(L : ℤ)))‖ ≤
        2 * Real.exp (-(L : ℝ) - (k : ℝ)) := by
      intro k
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_exp, norm_pow, norm_qVal,
        norm_qVal_zpow]
      have hq : (1 / 2 : ℝ) ≤ ‖qPoch (2 * k + 1)‖ := one_half_le_norm_qPoch _
      have hdiv : Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2 / ‖qPoch (2 * k + 1)‖ ≤
          2 * (Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2) := by
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ Real.exp (1 - θ).re ^ k * Real.exp (-1) ^ k ^ 2 := by positivity
        nlinarith
      refine le_trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) ?_
      rw [mul_assoc]
      gcongr
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [sub_re, one_re, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_one, mul_neg, neg_neg]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
    have hs_b : Summable (fun k : ℕ => 2 * Real.exp (-(L : ℝ) - (k : ℝ))) := by
      have : (fun k : ℕ => 2 * Real.exp (-(L : ℝ) - (k : ℝ))) =
          fun k => (2 * Real.exp (-(L : ℝ))) * (Real.exp (-1)) ^ k := by
        ext k; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [this]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le (lt_of_le_of_lt rexp_neg_one_le_half (by norm_num))).mul_left _
    calc ‖∑' k : ℕ, ((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k + 1)) *
            qVal ^ (-((2 * (k : ℤ) + 1) * -(L : ℤ)))‖
        ≤ ∑' k : ℕ, ‖((-Complex.exp (1 - θ)) ^ k * qVal ^ (k ^ 2) / qPoch (2 * k + 1)) *
            qVal ^ (-((2 * (k : ℤ) + 1) * -(L : ℤ)))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_b)
      _ ≤ ∑' k : ℕ, 2 * Real.exp (-(L : ℝ) - (k : ℝ)) :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_b).tsum_le_tsum hterm hs_b
      _ ≤ 4 * Real.exp (-(L : ℝ)) := hgeo_sum _
  · -- `uV θ (-L)`
    unfold uV
    have hterm : ∀ k : ℕ,
        ‖((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ (k * (k + 1)) / qPoch (2 * k + 1)) *
          qVal ^ (-((2 * (k : ℤ) + 1) * -(L : ℤ)))‖ ≤
        2 * Real.exp ((4 - (L : ℝ)) - (k : ℝ)) := by
      intro k
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_exp, norm_pow, norm_qVal,
        norm_qVal_zpow]
      have hq : (1 / 2 : ℝ) ≤ ‖qPoch (2 * k + 1)‖ := one_half_le_norm_qPoch _
      have hdiv : Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k * (k + 1)) / ‖qPoch (2 * k + 1)‖ ≤
          2 * (Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k * (k + 1))) := by
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ (k * (k + 1)) := by positivity
        nlinarith
      refine le_trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) ?_
      rw [mul_assoc]
      gcongr
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [sub_re, one_re, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_one, mul_neg, neg_neg]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
    have hs_b : Summable (fun k : ℕ => 2 * Real.exp ((4 - (L : ℝ)) - (k : ℝ))) := by
      have : (fun k : ℕ => 2 * Real.exp ((4 - (L : ℝ)) - (k : ℝ))) =
          fun k => (2 * Real.exp (4 - (L : ℝ))) * (Real.exp (-1)) ^ k := by
        ext k; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [this]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le (lt_of_le_of_lt rexp_neg_one_le_half (by norm_num))).mul_left _
    calc ‖∑' k : ℕ, ((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ (k * (k + 1)) / qPoch (2 * k + 1)) *
            qVal ^ (-((2 * (k : ℤ) + 1) * -(L : ℤ)))‖
        ≤ ∑' k : ℕ, ‖((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ (k * (k + 1)) / qPoch (2 * k + 1)) *
            qVal ^ (-((2 * (k : ℤ) + 1) * -(L : ℤ)))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_b)
      _ ≤ ∑' k : ℕ, 2 * Real.exp ((4 - (L : ℝ)) - (k : ℝ)) :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_b).tsum_le_tsum hterm hs_b
      _ ≤ 4 * Real.exp (4 - (L : ℝ)) := hgeo_sum _
  · -- `vV θ (-L) - 1`
    have hv := (summable_vV θ (-(L : ℤ))).tsum_eq_zero_add
    have h0 : ((-Complex.exp (1 - θ)) ^ 0 * qVal ^ (0 * (0 - 1)) / qPoch (2 * 0)) *
        qVal ^ (-(2 * ((0 : ℕ) : ℤ) * -(L : ℤ))) = 1 := by simp [qPoch]
    rw [vV, hv, h0, add_sub_cancel_left]
    have hterm : ∀ k : ℕ,
        ‖((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ ((k + 1) * (k + 1 - 1)) / qPoch (2 * (k + 1))) *
          qVal ^ (-(2 * ((k + 1 : ℕ) : ℤ) * -(L : ℤ)))‖ ≤
        2 * Real.exp (-(L : ℝ) - (k : ℝ)) := by
      intro k
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_exp, norm_pow, norm_qVal,
        norm_qVal_zpow]
      have hq : (1 / 2 : ℝ) ≤ ‖qPoch (2 * (k + 1))‖ := one_half_le_norm_qPoch _
      have hdiv : Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ ((k + 1) * (k + 1 - 1)) / ‖qPoch (2 * (k + 1))‖ ≤
          2 * (Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ ((k + 1) * (k + 1 - 1))) := by
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ Real.exp (1 - θ).re ^ (k + 1) * Real.exp (-1) ^ ((k + 1) * (k + 1 - 1)) := by positivity
        nlinarith
      refine le_trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) ?_
      rw [mul_assoc]
      gcongr
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [Nat.add_sub_cancel, sub_re, one_re, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, mul_neg, neg_neg]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
    have hs_b : Summable (fun k : ℕ => 2 * Real.exp (-(L : ℝ) - (k : ℝ))) := by
      have : (fun k : ℕ => 2 * Real.exp (-(L : ℝ) - (k : ℝ))) =
          fun k => (2 * Real.exp (-(L : ℝ))) * (Real.exp (-1)) ^ k := by
        ext k; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [this]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le (lt_of_le_of_lt rexp_neg_one_le_half (by norm_num))).mul_left _
    calc ‖∑' k : ℕ, ((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ ((k + 1) * (k + 1 - 1)) / qPoch (2 * (k + 1))) *
            qVal ^ (-(2 * ((k + 1 : ℕ) : ℤ) * -(L : ℤ)))‖
        ≤ ∑' k : ℕ, ‖((-Complex.exp (1 - θ)) ^ (k + 1) * qVal ^ ((k + 1) * (k + 1 - 1)) / qPoch (2 * (k + 1))) *
            qVal ^ (-(2 * ((k + 1 : ℕ) : ℤ) * -(L : ℤ)))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_b)
      _ ≤ ∑' k : ℕ, 2 * Real.exp (-(L : ℝ) - (k : ℝ)) :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_b).tsum_le_tsum hterm hs_b
      _ ≤ 4 * Real.exp (-(L : ℝ)) := hgeo_sum _

/-- Standalone helper: compare `∑_{k:ℕ} c k * T (k - L')` with `∑_{j:ℤ} cInf * T j` under
a uniform summable majorant `M`. -/
lemma tsum_shift_approx_of_majorant (M : ℤ → ℝ) (hM_pos : ∀ j, 0 ≤ M j) (hM_summ : Summable M)
    {ε : ℝ} (hε : 0 < ε) {K N0 L' : ℕ} (hK1 : 1 ≤ K) (hL' : K + N0 ≤ L')
    (hK_pos : ∑' k : ℕ, M ((K + k : ℕ) : ℤ) < ε / 32)
    (hK_neg : ∑' k : ℕ, M (-((K + k : ℕ) : ℤ)) < ε / 32)
    (cInf : ℂ) (hcInf : ‖cInf‖ ≤ 2)
    (c : ℕ → ℂ) (T : ℤ → ℂ)
    (hc_bd : ∀ k, ‖c k‖ ≤ 2)
    (hc_close : ∀ k ≥ N0, ‖c k - cInf‖ < ε / (8 * (∑' j : ℤ, M j)))
    (hSM_pos : 0 < ∑' j : ℤ, M j)
    (hT_le : ∀ j, ‖T j‖ ≤ M j) :
    ‖(∑' k : ℕ, c k * T ((k : ℤ) - (L' : ℤ))) - (∑' j : ℤ, cInf * T j)‖ < ε / 2 := by
  set SM : ℝ := ∑' j : ℤ, M j
  set g : ℤ → ℂ := fun j => (if 0 ≤ j + (L' : ℤ) then c (j + (L' : ℤ)).toNat else 0) * T j
  have hg_norm : ∀ j : ℤ, ‖g j‖ ≤ 2 * M j := fun j => by
    dsimp only [g]
    split_ifs
    · rw [norm_mul]; exact mul_le_mul (hc_bd _) (hT_le _) (norm_nonneg _) (by norm_num)
    · rw [zero_mul, norm_zero]; linarith [hM_pos j]
  have hg_summ : Summable g :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg_norm (hM_summ.mul_left 2))
  have hg_eq : (∑' k : ℕ, c k * T ((k : ℤ) - (L' : ℤ))) = ∑' j : ℤ, g j := by
    refine (tsum_eq_tsum_of_ne_zero_bij (i := fun k : Function.support (fun k : ℕ => c k * T ((k : ℤ) - (L' : ℤ))) =>
        ((k.val : ℤ) - (L' : ℤ))) ?_ ?_ ?_).symm
    · intro a b h; dsimp at h; exact Subtype.ext (by omega)
    · intro j hj
      rw [Function.mem_support] at hj
      have hnn : 0 ≤ j + (L' : ℤ) := by
        by_contra hlt
        exact hj (by dsimp only [g]; rw [if_neg hlt, zero_mul])
      have hsupp : (j + (L' : ℤ)).toNat ∈ Function.support (fun k : ℕ => c k * T ((k : ℤ) - (L' : ℤ))) := by
        rw [Function.mem_support]
        have heq : (((j + (L' : ℤ)).toNat : ℤ) - (L' : ℤ)) = j := by omega
        rw [heq]
        simpa [g, if_pos hnn] using hj
      refine ⟨⟨(j + (L' : ℤ)).toNat, hsupp⟩, ?_⟩
      dsimp; omega
    · intro k
      dsimp only [g]
      have hnn : 0 ≤ ((k.val : ℤ) - (L' : ℤ)) + (L' : ℤ) := by omega
      have hto : (((k.val : ℤ) - (L' : ℤ)) + (L' : ℤ)).toNat = k.val := by omega
      rw [if_pos hnn, hto]
  rw [hg_eq]
  have hinf_summ : Summable (fun j : ℤ => cInf * T j) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [norm_mul]; exact mul_le_mul hcInf (hT_le j) (norm_nonneg _) (by norm_num))
      (hM_summ.mul_left 2))
  rw [← hg_summ.tsum_sub hinf_summ]
  set D : ℤ → ℝ := fun j => if j.natAbs < K then (ε / (8 * SM)) * M j else 4 * M j
  have hD_nonneg : ∀ j, 0 ≤ D j := fun j => by
    dsimp only [D]; split_ifs
    · exact mul_nonneg (by positivity) (hM_pos j)
    · linarith [hM_pos j]
  have hD_summ : Summable D := by
    refine Summable.of_nonneg_of_le hD_nonneg (fun j => ?_) (hM_summ.mul_left (max (ε / (8 * SM)) 4))
    dsimp only [D]
    split_ifs
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hM_pos j)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hM_pos j)
  have hterm_le : ∀ j : ℤ, ‖g j - cInf * T j‖ ≤ D j := fun j => by
    dsimp only [g, D]
    rw [← sub_mul, norm_mul]
    by_cases hlt : j.natAbs < K
    · rw [if_pos hlt]
      have hnn : 0 ≤ j + (L' : ℤ) := by omega
      have hge : N0 ≤ (j + (L' : ℤ)).toNat := by omega
      rw [if_pos hnn]
      exact mul_le_mul (hc_close _ hge).le (hT_le j) (norm_nonneg _) (by positivity)
    · rw [if_neg hlt]
      have hcoeff : ‖(if 0 ≤ j + (L' : ℤ) then c (j + (L' : ℤ)).toNat else 0) - cInf‖ ≤ 4 := by
        calc ‖(if 0 ≤ j + (L' : ℤ) then c (j + (L' : ℤ)).toNat else 0) - cInf‖
            ≤ ‖if 0 ≤ j + (L' : ℤ) then c (j + (L' : ℤ)).toNat else 0‖ + ‖cInf‖ := norm_sub_le _ _
          _ ≤ 2 + 2 := by
              gcongr; split_ifs
              · exact hc_bd _
              · rw [norm_zero]; norm_num
          _ = 4 := by norm_num
      exact mul_le_mul hcoeff (hT_le j) (norm_nonneg _) (by norm_num)
  have hD_le : ∀ j : ℤ, D j ≤ (ε / (8 * SM)) * M j + (if K ≤ j.natAbs then 4 * M j else 0) := fun j => by
    dsimp only [D]
    split_ifs with h1 h2
    · omega
    · linarith
    · have : 0 ≤ (ε / (8 * SM)) * M j := mul_nonneg (by positivity) (hM_pos j)
      linarith
    · omega
  set tailF : ℤ → ℝ := fun j => if K ≤ j.natAbs then 4 * M j else 0
  have htail_summ : Summable tailF := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hM_summ.mul_left 4)
    · dsimp only [tailF]; split_ifs
      · linarith [hM_pos j]
      · exact le_rfl
    · dsimp only [tailF]; split_ifs
      · exact le_rfl
      · linarith [hM_pos j]
  have htail_val : (∑' j : ℤ, tailF j) ≤
      4 * (∑' k : ℕ, M ((K + k : ℕ) : ℤ)) + 4 * (∑' k : ℕ, M (-((K + k : ℕ) : ℤ))) := by
    have hsp := tsum_of_nat_of_neg_add_one (f := tailF)
      (htail_summ.comp_injective Int.ofNat_injective)
      (htail_summ.comp_injective fun a b h => by omega)
    rw [hsp]
    have hpos_part : (∑' n : ℕ, tailF (n : ℤ)) = 4 * ∑' k : ℕ, M ((K + k : ℕ) : ℤ) := by
      have h1 := ((htail_summ.comp_injective Int.ofNat_injective).sum_add_tsum_nat_add K).symm
      change (∑' n : ℕ, tailF (n : ℤ)) =
        (∑ n ∈ Finset.range K, tailF (n : ℤ)) + ∑' k : ℕ, tailF ((k + K : ℕ) : ℤ) at h1
      rw [h1]
      have hfin : ∑ n ∈ Finset.range K, tailF (n : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_range] at hn
        dsimp only [tailF]; rw [if_neg (by simp; omega)]
      rw [hfin, zero_add, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      dsimp only [tailF]; rw [if_pos (by simp; omega)]
      congr 2; omega
    have hneg_part : (∑' n : ℕ, tailF (-((n : ℤ) + 1))) = 4 * ∑' k : ℕ, M (-((K + k : ℕ) : ℤ)) := by
      have hs_neg : Summable (fun n : ℕ => tailF (-((n : ℤ) + 1))) :=
        htail_summ.comp_injective fun a b h => by omega
      have h1 := (hs_neg.sum_add_tsum_nat_add (K - 1)).symm
      rw [h1]
      have hfin : ∑ n ∈ Finset.range (K - 1), tailF (-((n : ℤ) + 1)) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_range] at hn
        dsimp only [tailF]; rw [if_neg (by omega)]
      rw [hfin, zero_add, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      dsimp only [tailF]; rw [if_pos (by omega)]
      congr 2; omega
    rw [hpos_part, hneg_part]
  calc ‖∑' j : ℤ, (g j - cInf * T j)‖
      ≤ ∑' j : ℤ, ‖g j - cInf * T j‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hD_summ)
    _ ≤ ∑' j : ℤ, D j :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hD_summ).tsum_le_tsum hterm_le hD_summ
    _ ≤ ∑' j : ℤ, ((ε / (8 * SM)) * M j + tailF j) :=
        hD_summ.tsum_le_tsum hD_le ((hM_summ.mul_left _).add htail_summ)
    _ = (ε / (8 * SM)) * SM + ∑' j : ℤ, tailF j := by
        rw [(hM_summ.mul_left _).tsum_add htail_summ, tsum_mul_left]
    _ = ε / 8 + ∑' j : ℤ, tailF j := by
        field_simp [hSM_pos.ne']
    _ < ε / 8 + (4 * (ε / 32) + 4 * (ε / 32)) := by linarith
    _ < ε / 2 := by linarith

/-- Uniform convergence `UUniv θ (2L) → UInf θ` and `VUniv θ (2L) → VInf θ` as `L → ∞` on
`{|θ.re| ≤ 3, |θ.im| ≤ 1}`. -/
lemma universal_right_tendsto_uniform :
    ∀ ε > 0, ∃ L0 : ℕ, ∀ L ≥ L0, ∀ θ : ℂ, |θ.re| ≤ 3 → |θ.im| ≤ 1 →
      ‖UUniv θ (2 * (L : ℤ)) - UInf θ‖ < ε ∧
      ‖VUniv θ (2 * (L : ℤ)) - VInf θ‖ < ε ∧
      ‖UUniv θ (2 * (L : ℤ) + 1) - UInf θ‖ < ε ∧
      ‖VUniv θ (2 * (L : ℤ) + 1) - VInf θ‖ < ε := by
  intro ε hε
  set M : ℤ → ℝ := fun j => Real.exp (-(j : ℝ) ^ 2 + 6 * |(j : ℝ)| + 10)
  have hM_summ : Summable M := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine (summable_exp_neg_quad 1 6 10 zero_lt_one).congr fun k => ?_
      dsimp only [M]; congr 1; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    · refine (summable_exp_neg_quad 1 6 10 zero_lt_one).congr fun k => ?_
      dsimp only [M]; congr 1; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  set SM : ℝ := ∑' j : ℤ, M j
  have hSM_pos : 0 < SM := by
    have h0 : 0 < M 0 := Real.exp_pos _
    exact lt_of_lt_of_le h0 (hM_summ.le_tsum 0 fun j _ => (Real.exp_pos _).le)
  have htail_pos : Tendsto (fun K : ℕ => ∑' k : ℕ, M ((K + k : ℕ) : ℤ)) atTop (𝓝 0) := by
    have h1 := tendsto_sum_nat_add (fun k : ℕ => M (k : ℤ))
    simpa only [add_comm] using h1
  have htail_neg : Tendsto (fun K : ℕ => ∑' k : ℕ, M (-((K + k : ℕ) : ℤ))) atTop (𝓝 0) := by
    have h1 := tendsto_sum_nat_add (fun k : ℕ => M (-(k : ℕ) : ℤ))
    simpa only [add_comm] using h1
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp htail_pos (ε / 32) (by positivity)
  obtain ⟨K2, hK2⟩ := Metric.tendsto_atTop.mp htail_neg (ε / 32) (by positivity)
  set K : ℕ := max K1 K2 + 1
  have hqinv : Tendsto (fun n => 1 / qPoch n) atTop (𝓝 (1 / qPochInf)) :=
    tendsto_const_nhds.div tendsto_qPoch qPochInf_ne_zero
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hqinv (ε / (8 * SM)) (by positivity)
  set B_bound : ℝ := 4 * SM + ε
  obtain ⟨L1, hL1⟩ := exists_nat_gt (Real.log (4 * B_bound / ε) + 5)
  refine ⟨max (K + N0) L1 + 2, fun L hL θ hre _him => ?_⟩
  have hUInf_sum : UInf θ = ∑' j : ℤ, (1 / qPochInf) * Complex.exp (-(j : ℂ) ^ 2 + (j : ℂ) * (1 - θ)) := by
    unfold UInf thetaD
    rw [mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [← Complex.exp_add]
    congr 2; ring
  have hVInf_sum : VInf θ = ∑' j : ℤ, (1 / qPochInf) * (((-1 : ℂ) ^ (j + 1)) *
      Complex.exp (-(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ)) := by
    unfold VInf thetaN
    rw [neg_mul, neg_mul, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun j => ?_
    have hsign : (-1 : ℂ) ^ (j + 1) = -((-1 : ℂ) ^ j) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
    rw [hsign]
    have h1 : Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2) *
        ((-1 : ℂ) ^ j * Complex.exp (-((j : ℂ) + θ / 2) ^ 2)) =
        (-1 : ℂ) ^ j * (Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2) *
          Complex.exp (-((j : ℂ) + θ / 2) ^ 2)) := by ring
    have h2 : -(1 / qPochInf * Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2) *
        ((-1 : ℂ) ^ j * Complex.exp (-((j : ℂ) + θ / 2) ^ 2))) =
        -(1 / qPochInf * (Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2) *
          ((-1 : ℂ) ^ j * Complex.exp (-((j : ℂ) + θ / 2) ^ 2)))) := by ring
    rw [h2, h1, ← Complex.exp_add]
    have hexp : (1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2 + -((j : ℂ) + θ / 2) ^ 2 =
        -(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ := by ring
    rw [hexp]
    ring
  have hTU_le : ∀ j : ℤ, ‖Complex.exp (-(j : ℂ) ^ 2 + (j : ℂ) * (1 - θ))‖ ≤ M j := fun j => by
    rw [Complex.norm_exp]
    dsimp only [M]
    apply Real.exp_le_exp.mpr
    have hre_e : (-(j : ℂ) ^ 2 + (j : ℂ) * (1 - θ)).re = -(j : ℝ) ^ 2 + (j : ℝ) * (1 - θ.re) := by
      have : -(j : ℂ) ^ 2 + (j : ℂ) * (1 - θ) = ((-(j : ℝ) ^ 2 : ℝ) : ℂ) + ((j : ℝ) : ℂ) * (1 - θ) := by
        push_cast; ring
      rw [this, add_re, Complex.ofReal_re, Complex.re_ofReal_mul, sub_re, one_re]
    rw [hre_e]
    have h1 : (j : ℝ) * (1 - θ.re) ≤ 4 * |(j : ℝ)| := by
      calc (j : ℝ) * (1 - θ.re) ≤ |(j : ℝ) * (1 - θ.re)| := le_abs_self _
        _ = |(j : ℝ)| * |1 - θ.re| := abs_mul _ _
        _ ≤ |(j : ℝ)| * 4 := by
            gcongr; rw [abs_le]; constructor <;> linarith [(abs_le.mp hre).1, (abs_le.mp hre).2]
        _ = 4 * |(j : ℝ)| := by ring
    linarith [abs_nonneg (j : ℝ)]
  have hTV_le : ∀ j : ℤ, ‖((-1 : ℂ) ^ (j + 1)) * Complex.exp (-(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ)‖ ≤ M j := fun j => by
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
    dsimp only [M]
    apply Real.exp_le_exp.mpr
    have hre_e : (-(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ).re = -(j : ℝ) ^ 2 + 1 - ((j : ℝ) + 1) * θ.re := by
      have : -(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ =
          ((-(j : ℝ) ^ 2 + 1 : ℝ) : ℂ) - (((j : ℝ) + 1 : ℝ) : ℂ) * θ := by push_cast; ring
      rw [this, sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    rw [hre_e]
    have h1 : -((j : ℝ) + 1) * θ.re ≤ 3 * |(j : ℝ)| + 3 := by
      calc -((j : ℝ) + 1) * θ.re = -(((j : ℝ) + 1) * θ.re) := by ring
        _ ≤ |((j : ℝ) + 1) * θ.re| := neg_le_abs _
        _ = |(j : ℝ) + 1| * |θ.re| := abs_mul _ _
        _ ≤ (|(j : ℝ)| + 1) * 3 := mul_le_mul (abs_add_le _ _ |>.trans (by norm_num)) hre (abs_nonneg _) (by positivity)
        _ = 3 * |(j : ℝ)| + 3 := by ring
    linarith [abs_nonneg (j : ℝ)]
  have hK_pos : ∑' k : ℕ, M ((K + k : ℕ) : ℤ) < ε / 32 := by
    have := hK1 K (by dsimp only [K]; omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)] at this
    exact this
  have hK_neg : ∑' k : ℕ, M (-((K + k : ℕ) : ℤ)) < ε / 32 := by
    have := hK2 K (by dsimp only [K]; omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)] at this
    exact this
  have hcInf_le : ‖(1 : ℂ) / qPochInf‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith [one_half_le_norm_qPochInf])]
    linarith [one_half_le_norm_qPochInf]
  have hU_at : ∀ L' : ℕ, K + N0 ≤ L' → ‖UUniv θ (2 * (L' : ℤ)) - UInf θ‖ < ε / 2 := by
    intro L' hL'
    rw [UUniv_two_nat_eq, hUInf_sum]
    have hlhs : (∑' k : ℕ, (1 / qPoch (2 * k)) *
        Complex.exp (-(((k : ℤ) - (L' : ℤ)) : ℂ) ^ 2 + (((k : ℤ) - (L' : ℤ)) : ℂ) * (1 - θ))) =
        ∑' k : ℕ, (1 / qPoch (2 * k)) *
          Complex.exp (-((((k : ℤ) - (L' : ℤ) : ℤ) : ℂ) ^ 2) + ((((k : ℤ) - (L' : ℤ) : ℤ) : ℂ) * (1 - θ))) :=
      tsum_congr fun k => by push_cast; rfl
    rw [hlhs]
    exact tsum_shift_approx_of_majorant M (fun j => (Real.exp_pos _).le) hM_summ hε
      (by dsimp only [K]; omega) hL' hK_pos hK_neg (1 / qPochInf) hcInf_le
      (fun k => 1 / qPoch (2 * k))
      (fun j => Complex.exp (-(j : ℂ) ^ 2 + (j : ℂ) * (1 - θ)))
      (fun k => by
        rw [norm_div, norm_one, div_le_iff₀ (by linarith [one_half_le_norm_qPoch (2 * k)])]
        linarith [one_half_le_norm_qPoch (2 * k)])
      (fun k hk => by have := hN0 (2 * k) (by omega); rwa [dist_eq_norm] at this)
      hSM_pos hTU_le
  have hV_at : ∀ L' : ℕ, K + N0 ≤ L' → ‖VUniv θ (2 * (L' : ℤ)) - VInf θ‖ < ε / 2 := by
    intro L' hL'
    rw [VUniv_two_nat_eq, hVInf_sum]
    have hlhs : (∑' k : ℕ, 1 / qPoch (2 * k + 1) * (-1 : ℂ) ^ ((k : ℤ) - (L' : ℤ) + 1) *
        Complex.exp (-(((k : ℤ) - (L' : ℤ)) : ℂ) ^ 2 + 1 - ((((k : ℤ) - (L' : ℤ)) : ℂ) + 1) * θ)) =
        ∑' k : ℕ, (1 / qPoch (2 * k + 1)) * (((-1 : ℂ) ^ (((k : ℤ) - (L' : ℤ)) + 1)) *
          Complex.exp (-((((k : ℤ) - (L' : ℤ) : ℤ) : ℂ) ^ 2) + 1 - ((((k : ℤ) - (L' : ℤ) : ℤ) : ℂ) + 1) * θ)) :=
      tsum_congr fun k => by push_cast; ring
    rw [hlhs]
    exact tsum_shift_approx_of_majorant M (fun j => (Real.exp_pos _).le) hM_summ hε
      (by dsimp only [K]; omega) hL' hK_pos hK_neg (1 / qPochInf) hcInf_le
      (fun k => 1 / qPoch (2 * k + 1))
      (fun j => ((-1 : ℂ) ^ (j + 1)) * Complex.exp (-(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ))
      (fun k => by
        rw [norm_div, norm_one, div_le_iff₀ (by linarith [one_half_le_norm_qPoch (2 * k + 1)])]
        linarith [one_half_le_norm_qPoch (2 * k + 1)])
      (fun k hk => by have := hN0 (2 * k + 1) (by omega); rwa [dist_eq_norm] at this)
      hSM_pos hTV_le
  have hU_even := hU_at L (by omega)
  have hV_even := hV_at L (by omega)
  have hU_next := hU_at (L + 1) (by omega)
  have hV_next := hV_at (L + 1) (by omega)
  have hUInf_le : ‖UInf θ‖ ≤ 2 * SM := by
    rw [hUInf_sum]
    have hs : Summable (fun j : ℤ => ‖(1 / qPochInf) * Complex.exp (-(j : ℂ) ^ 2 + (j : ℂ) * (1 - θ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => by rw [norm_mul]; exact mul_le_mul hcInf_le (hTU_le j) (norm_nonneg _) (by norm_num))
        (hM_summ.mul_left 2)
    calc ‖∑' j : ℤ, (1 / qPochInf) * Complex.exp (-(j : ℂ) ^ 2 + (j : ℂ) * (1 - θ))‖
        ≤ ∑' j : ℤ, ‖(1 / qPochInf) * Complex.exp (-(j : ℂ) ^ 2 + (j : ℂ) * (1 - θ))‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ ∑' j : ℤ, 2 * M j := hs.tsum_le_tsum
          (fun j => by rw [norm_mul]; exact mul_le_mul hcInf_le (hTU_le j) (norm_nonneg _) (by norm_num))
          (hM_summ.mul_left 2)
      _ = 2 * SM := tsum_mul_left
  have hVInf_le : ‖VInf θ‖ ≤ 2 * SM := by
    rw [hVInf_sum]
    have hs : Summable (fun j : ℤ => ‖(1 / qPochInf) * (((-1 : ℂ) ^ (j + 1)) *
        Complex.exp (-(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => by rw [norm_mul]; exact mul_le_mul hcInf_le (hTV_le j) (norm_nonneg _) (by norm_num))
        (hM_summ.mul_left 2)
    calc ‖∑' j : ℤ, (1 / qPochInf) * (((-1 : ℂ) ^ (j + 1)) *
            Complex.exp (-(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ))‖
        ≤ ∑' j : ℤ, ‖(1 / qPochInf) * (((-1 : ℂ) ^ (j + 1)) *
            Complex.exp (-(j : ℂ) ^ 2 + 1 - ((j : ℂ) + 1) * θ))‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' j : ℤ, 2 * M j := hs.tsum_le_tsum
          (fun j => by rw [norm_mul]; exact mul_le_mul hcInf_le (hTV_le j) (norm_nonneg _) (by norm_num))
          (hM_summ.mul_left 2)
      _ = 2 * SM := tsum_mul_left
  have hb_small : ‖bUniv θ (2 * (L : ℤ) + 2)‖ * B_bound < ε / 2 := by
    unfold bUniv
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
    have hre_b : (θ - ((2 * (L : ℤ) + 2 : ℤ) : ℂ)).re = θ.re - (2 * (L : ℝ) + 2) := by
      simp [sub_re]
    rw [hre_b]
    have hB_pos : 0 < B_bound := by dsimp only [B_bound]; positivity
    have hL_gt : Real.log (4 * B_bound / ε) + 5 < (L : ℝ) := by
      have : (L1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L1 ≤ L)
      linarith
    have hexp_le : Real.exp (θ.re - (2 * (L : ℝ) + 2)) < ε / (2 * B_bound) := by
      have harg : θ.re - (2 * (L : ℝ) + 2) < -(Real.log (4 * B_bound / ε)) := by
        linarith [(abs_le.mp hre).2, (by exact_mod_cast (by omega : 0 ≤ L) : (0 : ℝ) ≤ (L : ℝ))]
      calc Real.exp (θ.re - (2 * (L : ℝ) + 2))
          < Real.exp (-(Real.log (4 * B_bound / ε))) := Real.exp_lt_exp.mpr harg
        _ = (Real.exp (Real.log (4 * B_bound / ε)))⁻¹ := Real.exp_neg _
        _ = (4 * B_bound / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / (4 * B_bound) := by field_simp
        _ < ε / (2 * B_bound) := by
            have : 0 < ε / (4 * B_bound) := by positivity
            have heq : ε / (2 * B_bound) = 2 * (ε / (4 * B_bound)) := by ring
            linarith
    calc Real.exp (θ.re - (2 * (L : ℝ) + 2)) * B_bound
        < (ε / (2 * B_bound)) * B_bound := mul_lt_mul_of_pos_right hexp_le hB_pos
      _ = ε / 2 := by field_simp [hB_pos.ne']
  have hU_odd : ‖UUniv θ (2 * (L : ℤ) + 1) - UInf θ‖ < ε := by
    have hrec := UUniv_rec θ (2 * (L : ℤ) + 2)
    have hidx1 : 2 * (L : ℤ) + 2 - 1 = 2 * (L : ℤ) + 1 := by ring
    have hidx2 : 2 * (L : ℤ) + 2 - 2 = 2 * (L : ℤ) := by ring
    have hidx0 : 2 * ((L + 1 : ℕ) : ℤ) = 2 * (L : ℤ) + 2 := by push_cast; ring
    rw [hidx1, hidx2] at hrec
    rw [hidx0] at hU_next
    have heq : UUniv θ (2 * (L : ℤ) + 1) - UInf θ =
        (UUniv θ (2 * (L : ℤ) + 2) - UInf θ) - bUniv θ (2 * (L : ℤ) + 2) * UUniv θ (2 * (L : ℤ)) := by
      rw [hrec]; ring
    rw [heq]
    have hU_bd : ‖UUniv θ (2 * (L : ℤ))‖ ≤ B_bound := by
      have h1 : ‖UUniv θ (2 * (L : ℤ))‖ ≤ ‖UUniv θ (2 * (L : ℤ)) - UInf θ‖ + ‖UInf θ‖ := by
        simpa [sub_add_cancel] using norm_add_le (UUniv θ (2 * (L : ℤ)) - UInf θ) (UInf θ)
      dsimp only [B_bound]; linarith
    calc ‖(UUniv θ (2 * (L : ℤ) + 2) - UInf θ) - bUniv θ (2 * (L : ℤ) + 2) * UUniv θ (2 * (L : ℤ))‖
        ≤ ‖UUniv θ (2 * (L : ℤ) + 2) - UInf θ‖ + ‖bUniv θ (2 * (L : ℤ) + 2) * UUniv θ (2 * (L : ℤ))‖ :=
          norm_sub_le _ _
      _ ≤ ‖UUniv θ (2 * (L : ℤ) + 2) - UInf θ‖ + ‖bUniv θ (2 * (L : ℤ) + 2)‖ * B_bound := by
          rw [norm_mul]; gcongr
      _ < ε / 2 + ε / 2 := add_lt_add hU_next hb_small
      _ = ε := by ring
  have hV_odd : ‖VUniv θ (2 * (L : ℤ) + 1) - VInf θ‖ < ε := by
    have hrec := VUniv_rec θ (2 * (L : ℤ) + 2)
    have hidx1 : 2 * (L : ℤ) + 2 - 1 = 2 * (L : ℤ) + 1 := by ring
    have hidx2 : 2 * (L : ℤ) + 2 - 2 = 2 * (L : ℤ) := by ring
    have hidx0 : 2 * ((L + 1 : ℕ) : ℤ) = 2 * (L : ℤ) + 2 := by push_cast; ring
    rw [hidx1, hidx2] at hrec
    rw [hidx0] at hV_next
    have heq : VUniv θ (2 * (L : ℤ) + 1) - VInf θ =
        (VUniv θ (2 * (L : ℤ) + 2) - VInf θ) - bUniv θ (2 * (L : ℤ) + 2) * VUniv θ (2 * (L : ℤ)) := by
      rw [hrec]; ring
    rw [heq]
    have hV_bd : ‖VUniv θ (2 * (L : ℤ))‖ ≤ B_bound := by
      have h1 : ‖VUniv θ (2 * (L : ℤ))‖ ≤ ‖VUniv θ (2 * (L : ℤ)) - VInf θ‖ + ‖VInf θ‖ := by
        simpa [sub_add_cancel] using norm_add_le (VUniv θ (2 * (L : ℤ)) - VInf θ) (VInf θ)
      dsimp only [B_bound]; linarith
    calc ‖(VUniv θ (2 * (L : ℤ) + 2) - VInf θ) - bUniv θ (2 * (L : ℤ) + 2) * VUniv θ (2 * (L : ℤ))‖
        ≤ ‖VUniv θ (2 * (L : ℤ) + 2) - VInf θ‖ + ‖bUniv θ (2 * (L : ℤ) + 2) * VUniv θ (2 * (L : ℤ))‖ :=
          norm_sub_le _ _
      _ ≤ ‖VUniv θ (2 * (L : ℤ) + 2) - VInf θ‖ + ‖bUniv θ (2 * (L : ℤ) + 2)‖ * B_bound := by
          rw [norm_mul]; gcongr
      _ < ε / 2 + ε / 2 := add_lt_add hV_next hb_small
      _ = ε := by ring
  exact ⟨lt_trans hU_even (by linarith), lt_trans hV_even (by linarith), hU_odd, hV_odd⟩

/-! ## Part 4: Complex strip asymptotics for `P(-z)` and `W(-z)` -/

/-- Complex scaling factor `μ(z) = (π z / (2 e^3))^{1/4}` on the right half-plane `Re z > 0`. -/
noncomputable def muC (z : ℂ) : ℂ :=
  Complex.exp ((1 / 4 : ℂ) * Complex.log ((Real.pi : ℂ) * z / (2 * Complex.exp 3)))

/-- Complex phase function `φ(z) = e z - (1/2) log(2 π e z)` on `Re z > 0`. -/
noncomputable def phiC (z : ℂ) : ℂ :=
  Complex.exp 1 * z - (1 / 2 : ℂ) * Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)

/-- Real scaling factor `μ_ℝ(x) = (π x / (2 e^3))^{1/4}` for `x > 0`. -/
noncomputable def muR (x : ℝ) : ℝ :=
  Real.exp ((1 / 4 : ℝ) * Real.log (Real.pi * x / (2 * Real.exp 3)))

/-- Real phase function `φ_ℝ(x) = e x - (1/2) log(2 π e x)` for `x > 0`. -/
noncomputable def phiR (x : ℝ) : ℝ :=
  Real.exp 1 * x - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * x)

lemma cexp_one_eq : Complex.exp 1 = (Real.exp 1 : ℂ) := by
  rw [Complex.ofReal_exp]; simp

lemma cexp_three_eq : Complex.exp 3 = (Real.exp 3 : ℂ) := by
  rw [Complex.ofReal_exp]; simp

lemma muC_ofReal {x : ℝ} (hx : 0 < x) : muC (x : ℂ) = (muR x : ℂ) := by
  unfold muC muR
  have harg : (Real.pi : ℂ) * (x : ℂ) / (2 * Complex.exp 3) =
      ((Real.pi * x / (2 * Real.exp 3) : ℝ) : ℂ) := by
    rw [cexp_three_eq]; push_cast; rfl
  rw [harg, ← Complex.ofReal_log (by positivity), Complex.ofReal_exp]
  congr 1; push_cast; ring

lemma phiC_ofReal {x : ℝ} (hx : 0 < x) : phiC (x : ℂ) = (phiR x : ℂ) := by
  unfold phiC phiR
  have harg : 2 * (Real.pi : ℂ) * Complex.exp 1 * (x : ℂ) =
      ((2 * Real.pi * Real.exp 1 * x : ℝ) : ℂ) := by
    rw [cexp_one_eq]; push_cast; rfl
  rw [harg, ← Complex.ofReal_log (by positivity), cexp_one_eq]
  push_cast; ring

lemma muR_pos (x : ℝ) : 0 < muR x := Real.exp_pos _

lemma muC_ne_zero (z : ℂ) : muC z ≠ 0 := Complex.exp_ne_zero _

lemma mem_slitPlane_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ∈ Complex.slitPlane :=
  Or.inl hw

lemma differentiableAt_muC {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ muC z := by
  unfold muC
  have hpos : 0 < ((Real.pi : ℂ) * z / (2 * Complex.exp 3)).re := by
    have hc : (Real.pi : ℂ) * z / (2 * Complex.exp 3) =
        ((Real.pi / (2 * Real.exp 3) : ℝ) : ℂ) * z := by
      rw [cexp_three_eq]; push_cast; ring
    rw [hc, Complex.re_ofReal_mul]
    exact mul_pos (by positivity) hz
  have hlin : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) * w / (2 * Complex.exp 3)) z :=
    ((differentiableAt_const _).mul differentiableAt_id).div_const _
  exact (((Complex.differentiableAt_log (mem_slitPlane_of_re_pos hpos)).comp z hlin).const_mul _).cexp

lemma differentiableAt_phiC {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ phiC z := by
  unfold phiC
  have hpos : 0 < (2 * (Real.pi : ℂ) * Complex.exp 1 * z).re := by
    have hc : 2 * (Real.pi : ℂ) * Complex.exp 1 * z =
        ((2 * Real.pi * Real.exp 1 : ℝ) : ℂ) * z := by
      rw [cexp_one_eq]; push_cast; rfl
    rw [hc, Complex.re_ofReal_mul]
    exact mul_pos (by positivity) hz
  have hlin : DifferentiableAt ℂ (fun w : ℂ => 2 * (Real.pi : ℂ) * Complex.exp 1 * w) z :=
    (differentiableAt_const _).mul differentiableAt_id
  exact ((differentiableAt_const _).mul differentiableAt_id).sub
    (((Complex.differentiableAt_log (mem_slitPlane_of_re_pos hpos)).comp z hlin).const_mul _)

/-- Complex logarithm linear & quadratic bounds on `‖w‖ ≤ 1 / 2`:
`‖log(1 + w)‖ ≤ 2 ‖w‖` and `‖log(1 + w) - w‖ ≤ 2 ‖w‖^2`. -/
lemma norm_log_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 : ℂ) + (t : ℂ) * w‖ ≥ 1 / 2 ∧
      0 < ((1 : ℂ) + (t : ℂ) * w).re := by
    intro t ht
    have htw : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖w‖ ≤ 1 * (1 / 2) := mul_le_mul ht.2 hw (norm_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    constructor
    · have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * w))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
    · have hre : |((t : ℂ) * w).re| ≤ 1 / 2 := le_trans (Complex.abs_re_le_norm _) htw
      rw [add_re, one_re]; linarith [(abs_le.mp hre).1]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * w)) (w / (1 + (t : ℂ) * w)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) + (s : ℂ) * w) w t := by
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.mul_const w).const_add (1 : ℂ)
    have hlog := (((Complex.hasDerivAt_log (mem_slitPlane_of_re_pos (hseg t ht).2)).hasFDerivAt.restrictScalars ℝ).comp
      t h1.hasFDerivAt).hasDerivAt
    exact hlog.congr_deriv (by simp; ring)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w / (1 + (t : ℂ) * w)‖ ≤ 2 * ‖w‖ := by
    intro t ht
    rw [norm_div]
    have hge := (hseg t ht).1
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg w]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Complex.log (1 + (s : ℂ) * w))
    (f' := fun t : ℝ => w / (1 + (t : ℂ) * w))
    (s := Set.Icc (0 : ℝ) 1) (C := 2 * ‖w‖)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa using hmvt

lemma norm_log_one_add_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - w‖ ≤ 2 * ‖w‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 : ℂ) + (t : ℂ) * w‖ ≥ 1 / 2 ∧
      0 < ((1 : ℂ) + (t : ℂ) * w).re := by
    intro t ht
    have htw : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖w‖ ≤ 1 * (1 / 2) := mul_le_mul ht.2 hw (norm_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    constructor
    · have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * w))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
    · have hre : |((t : ℂ) * w).re| ≤ 1 / 2 := le_trans (Complex.abs_re_le_norm _) htw
      rw [add_re, one_re]; linarith [(abs_le.mp hre).1]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * w) - (s : ℂ) * w)
        (-((t : ℂ) * w ^ 2) / (1 + (t : ℂ) * w)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) + (s : ℂ) * w) w t := by
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.mul_const w).const_add (1 : ℂ)
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using hid.mul_const w
    have hlog := (((Complex.hasDerivAt_log (mem_slitPlane_of_re_pos (hseg t ht).2)).hasFDerivAt.restrictScalars ℝ).comp
      t h1.hasFDerivAt).hasDerivAt
    have hne : (1 : ℂ) + (t : ℂ) * w ≠ 0 := by
      intro h; have := (hseg t ht).1; rw [h, norm_zero] at this; linarith
    refine (hlog.sub h2).congr_deriv ?_
    have hne' : (1 : ℂ) + w * (t : ℂ) ≠ 0 := by rwa [mul_comm]
    simp; field_simp [hne']; ring
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖-((t : ℂ) * w ^ 2) / (1 + (t : ℂ) * w)‖ ≤ 2 * ‖w‖ ^ 2 := by
    intro t ht
    rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hge := (hseg t ht).1
    rw [div_le_iff₀ (by linarith)]
    have htw : t * ‖w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)
    nlinarith [sq_nonneg ‖w‖]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Complex.log (1 + (s : ℂ) * w) - (s : ℂ) * w)
    (f' := fun t : ℝ => -((t : ℂ) * w ^ 2) / (1 + (t : ℂ) * w))
    (s := Set.Icc (0 : ℝ) 1) (C := 2 * ‖w‖ ^ 2)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa using hmvt

lemma log_mul_of_re_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    Complex.log ((a : ℂ) * z) = (Real.log a : ℂ) + Complex.log z := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have harg_a : Complex.arg (a : ℂ) = 0 := Complex.arg_ofReal_of_nonneg ha.le
  rw [Complex.log_mul ha_ne hz_ne (by simpa [harg_a] using Complex.arg_mem_Ioc z)]
  rw [Complex.ofReal_log ha.le]

/-- Product sequence `A_k(-z)` with `A_0 = 1`, `A_1 = -z`, `A_{k+2} = a_{k+2}(-z) * A_k`. -/
noncomputable def ASeq (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -z
  | k + 2 => aSeq (-z) (k + 2) * ASeq z k

lemma ASeq_ne_zero {z : ℂ} (hz : z ≠ 0) : ∀ k : ℕ, ASeq z k ≠ 0
  | 0 => one_ne_zero
  | 1 => neg_ne_zero.mpr hz
  | k + 2 => by
      simp only [ASeq, aSeq]
      refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (ASeq_ne_zero hz k)

/-- Coupling coefficients `c_k(-z) = A_{k-1}(-z) / A_k(-z)` for `k ≥ 1`. -/
noncomputable def cSeq (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => ASeq z k / ASeq z (k + 1)

lemma cSeq_one (z : ℂ) : cSeq z 1 = 1 / (-z) := by simp [cSeq, ASeq]

lemma cSeq_two {z : ℂ} (hz : z ≠ 0) : cSeq z 2 = 2 / (-z) := by
  simp only [cSeq, ASeq, aSeq, Nat.factorial]
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  field_simp [hnz]
  ring

lemma cSeq_step {z : ℂ} (hz : z ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    cSeq z (k + 2) = ((k + 2 : ℕ) : ℂ) / (-z) * cSeq z k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : 1 + m = m + 1 := by omega
  rw [hm]
  simp only [cSeq, ASeq, aSeq]
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  have hAk : ASeq z m ≠ 0 := ASeq_ne_zero hz m
  have hAk1 : ASeq z (m + 1) ≠ 0 := ASeq_ne_zero hz (m + 1)
  have hfac1 : ((m + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((m + 3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_rel : ((m + 3).factorial : ℂ) = ((m + 3 : ℕ) : ℂ) * ((m + 2).factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow_rel : (-z) ^ (m + 3) = (-z) * (-z) ^ (m + 2) := by rw [pow_succ']
  have hidx : m + 1 + 2 = m + 3 := by omega
  rw [hidx]
  field_simp [hnz, hAk, hAk1, hfac1, hfac2]
  rw [hfac_rel, hpow_rel]
  push_cast; ring

lemma cSeq_even_eq {z : ℂ} (hz : z ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → cSeq z (2 * m) = ((2 ^ m * m.factorial : ℕ) : ℂ) / (-z) ^ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simpa [Nat.factorial] using cSeq_two hz
  | m + 2, _ => by
      have h1 : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
      rw [h1, cSeq_step hz (2 * (m + 1)) (by omega), cSeq_even_eq hz (m + 1) (by omega)]
      have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
      have hfac : ((m + 2).factorial : ℂ) = ((m + 2 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      field_simp [hnz]
      push_cast [Nat.factorial_succ, pow_succ]
      ring

lemma cSeq_mul_next {z : ℂ} (hz : z ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    cSeq z k * cSeq z (k + 1) = 1 / aSeq (-z) (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : 1 + m = m + 1 := by omega
  rw [hm]
  simp only [cSeq, ASeq]
  have hAm : ASeq z m ≠ 0 := ASeq_ne_zero hz m
  have hAm1 : ASeq z (m + 1) ≠ 0 := ASeq_ne_zero hz (m + 1)
  have ha : aSeq (-z) (m + 2) ≠ 0 := by
    unfold aSeq
    exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  field_simp [hAm, hAm1, ha]

lemma cSeq_odd_eq {z : ℂ} (hz : z ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    cSeq z (2 * m + 1) =
      (((2 * m + 1).factorial : ℂ) / ((2 ^ m * m.factorial : ℕ) : ℂ)) / (-z) ^ (m + 1) := by
  have hmul := cSeq_mul_next hz (2 * m) (by omega)
  rw [cSeq_even_eq hz m hm] at hmul
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  have h2m : ((2 ^ m * m.factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.factorial_ne_zero _))
  have ha : aSeq (-z) (2 * m + 1) = (-z) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ) := rfl
  rw [ha] at hmul
  have hfac : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc_ne : ((2 ^ m * m.factorial : ℕ) : ℂ) / (-z) ^ m ≠ 0 := div_ne_zero h2m (pow_ne_zero _ hnz)
  have hsol : cSeq z (2 * m + 1) = (1 / ((-z) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ))) /
      (((2 ^ m * m.factorial : ℕ) : ℂ) / (-z) ^ m) := by
    rw [← hmul, mul_div_cancel_left₀ _ hc_ne]
  rw [hsol]
  have hpow : (-z) ^ (2 * m + 1) = (-z) ^ m * (-z) ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  field_simp [hnz, h2m, hfac]

/-- Discrete Gronwall bound for the rescaled `(u_m, v_m)` system. -/
lemma gronwall_uv {u v : ℕ → ℂ} {α β : ℕ → ℝ}
    (hα : ∀ m, 0 ≤ α m) (hβ : ∀ m, 0 ≤ β m)
    (hu : ∀ m, 1 ≤ m → ‖u m - u (m - 1)‖ ≤ α m * ‖v (m - 1)‖)
    (hv : ∀ m, 1 ≤ m → ‖v m - v (m - 1)‖ ≤ β m * ‖u m‖) :
    ∀ M : ℕ,
      max ‖u M‖ ‖v M‖ ≤ max ‖u 0‖ ‖v 0‖ * Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m)) ∧
      ‖u M - u 0‖ + ‖v M - v 0‖ ≤
        max ‖u 0‖ ‖v 0‖ * Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m)) *
          (∑ m ∈ Finset.Icc 1 M, (α m + β m)) := by
  -- First prove the max norm bound by induction on M
  have hmax : ∀ M : ℕ, max ‖u M‖ ‖v M‖ ≤ max ‖u 0‖ ‖v 0‖ * Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      set M0 := max ‖u M‖ ‖v M‖
      have hM0_nn : 0 ≤ M0 := le_trans (norm_nonneg _) (le_max_left _ _)
      have hu1 : ‖u (M + 1)‖ ≤ (1 + α (M + 1)) * M0 := by
        have hstep := hu (M + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        have htri : ‖u (M + 1)‖ ≤ ‖u M‖ + ‖u (M + 1) - u M‖ := by
          simpa [sub_add_cancel] using norm_add_le (u (M + 1) - u M) (u M) |>.trans_eq (add_comm _ _)
        calc ‖u (M + 1)‖ ≤ ‖u M‖ + α (M + 1) * ‖v M‖ := by linarith
          _ ≤ M0 + α (M + 1) * M0 :=
              add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) (hα _))
          _ = (1 + α (M + 1)) * M0 := by ring
      have hv1 : ‖v (M + 1)‖ ≤ (1 + β (M + 1)) * (1 + α (M + 1)) * M0 := by
        have hstep := hv (M + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        have htri : ‖v (M + 1)‖ ≤ ‖v M‖ + ‖v (M + 1) - v M‖ := by
          simpa [sub_add_cancel] using norm_add_le (v (M + 1) - v M) (v M) |>.trans_eq (add_comm _ _)
        have hα1 : 0 ≤ α (M + 1) := hα (M + 1)
        have hβ1 : 0 ≤ β (M + 1) := hβ (M + 1)
        have hvM : ‖v M‖ ≤ M0 := le_max_right _ _
        calc ‖v (M + 1)‖ ≤ ‖v M‖ + β (M + 1) * ‖u (M + 1)‖ := by linarith
          _ ≤ M0 + β (M + 1) * ((1 + α (M + 1)) * M0) :=
              add_le_add hvM (mul_le_mul_of_nonneg_left hu1 hβ1)
          _ ≤ (1 + α (M + 1)) * M0 + β (M + 1) * ((1 + α (M + 1)) * M0) := by nlinarith
          _ = (1 + β (M + 1)) * (1 + α (M + 1)) * M0 := by ring
      have hboth : max ‖u (M + 1)‖ ‖v (M + 1)‖ ≤ Real.exp (α (M + 1) + β (M + 1)) * M0 := by
        have heα : 1 + α (M + 1) ≤ Real.exp (α (M + 1)) := by linarith [Real.add_one_le_exp (α (M + 1))]
        have heβ : 1 + β (M + 1) ≤ Real.exp (β (M + 1)) := by linarith [Real.add_one_le_exp (β (M + 1))]
        have hprod : (1 + β (M + 1)) * (1 + α (M + 1)) ≤ Real.exp (α (M + 1) + β (M + 1)) := by
          rw [Real.exp_add, mul_comm (Real.exp (α (M + 1)))]
          exact mul_le_mul heβ heα (by linarith [hα (M + 1)]) (Real.exp_pos _).le
        have h1 : 1 + α (M + 1) ≤ Real.exp (α (M + 1) + β (M + 1)) := by
          have hβ1 : 0 ≤ β (M + 1) := hβ (M + 1)
          have hα1 : 0 ≤ α (M + 1) := hα (M + 1)
          nlinarith
        exact max_le (le_trans hu1 (mul_le_mul_of_nonneg_right h1 hM0_nn))
          (le_trans hv1 (mul_le_mul_of_nonneg_right hprod hM0_nn))
      have hsum_succ : ∑ m ∈ Finset.Icc 1 (M + 1), (α m + β m) =
          (∑ m ∈ Finset.Icc 1 M, (α m + β m)) + (α (M + 1) + β (M + 1)) := by
        have hmem : M + 1 ∉ Finset.Icc 1 M := by simp
        have hins : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert hmem, add_comm]
      rw [hsum_succ, Real.exp_add]
      calc max ‖u (M + 1)‖ ‖v (M + 1)‖
          ≤ Real.exp (α (M + 1) + β (M + 1)) * M0 := hboth
        _ ≤ Real.exp (α (M + 1) + β (M + 1)) *
              (max ‖u 0‖ ‖v 0‖ * Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m))) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = max ‖u 0‖ ‖v 0‖ * (Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m)) *
              Real.exp (α (M + 1) + β (M + 1))) := by ring
  intro M
  refine ⟨hmax M, ?_⟩
  set C := max ‖u 0‖ ‖v 0‖ * Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m))
  have hmono : ∀ m ≤ M, max ‖u m‖ ‖v m‖ ≤ C := fun m hm => by
    refine le_trans (hmax m) ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_trans (norm_nonneg _) (le_max_left _ _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
      fun j _ _ => add_nonneg (hα j) (hβ j)
  have htel : ∀ k ≤ M, ‖u k - u 0‖ + ‖v k - v 0‖ ≤ C * ∑ m ∈ Finset.Icc 1 k, (α m + β m) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkM : k ≤ M := by omega
      have h1 : ‖u (k + 1) - u 0‖ ≤ ‖u (k + 1) - u k‖ + ‖u k - u 0‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u (k + 1) - u k) (u k - u 0)
      have h2 : ‖v (k + 1) - v 0‖ ≤ ‖v (k + 1) - v k‖ + ‖v k - v 0‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (v (k + 1) - v k) (v k - v 0)
      have hu_s : ‖u (k + 1) - u k‖ ≤ α (k + 1) * C :=
        le_trans (hu (k + 1) (by omega))
          (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (hmono k hkM)) (hα _))
      have hv_s : ‖v (k + 1) - v k‖ ≤ β (k + 1) * C :=
        le_trans (hv (k + 1) (by omega))
          (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (hmono (k + 1) hk)) (hβ _))
      have hsum_succ : ∑ m ∈ Finset.Icc 1 (k + 1), (α m + β m) =
          (∑ m ∈ Finset.Icc 1 k, (α m + β m)) + (α (k + 1) + β (k + 1)) := by
        have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
        have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert hmem, add_comm]
      rw [hsum_succ]
      have ih' := ih hkM
      linarith
  exact htel M le_rfl

/-- Chosen transition half-index `m_0(z) = ⌊(φ_ℝ(Re z) + 1) / 2⌋`. -/
noncomputable def m0 (z : ℂ) : ℕ := Int.toNat ⌊(phiR z.re + 1) / 2⌋

/-- Reduced complex transition phase `θ_act(z) = φ(z) - 2 m_0(z)`. -/
noncomputable def θAct (z : ℂ) : ℂ := phiC z - (2 * (m0 z : ℤ) : ℂ)

lemma phiR_gt_two_mul {x : ℝ} (hx : 100 ≤ x) : 2 * x < phiR x := by
  unfold phiR
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * x) ≤ x / 2 := by
    have h1 : Real.log (2 * Real.pi * Real.exp 1 * x) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log x := by
      rw [Real.log_mul (by positivity) (by linarith)]
    have h2 : 2 * Real.pi * Real.exp 1 ≤ Real.exp 4 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have he4 : Real.exp 4 = Real.exp 3 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [he4]; nlinarith [Real.exp_pos (1 : ℝ)]
    have hlog1 : Real.log (2 * Real.pi * Real.exp 1) ≤ 4 := by
      calc Real.log (2 * Real.pi * Real.exp 1) ≤ Real.log (Real.exp 4) := Real.log_le_log (by positivity) h2
        _ = 4 := Real.log_exp 4
    have hlogx : Real.log x ≤ x / 4 := by
      have hsub := Real.log_le_sub_one_of_pos (by linarith : 0 < x / 8)
      have hlog8 : Real.log 8 ≤ 3 := by
        have h8 : (8 : ℝ) ≤ Real.exp 3 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h8
          _ = 3 := Real.log_exp 3
      have hdiv : Real.log (x / 8) = Real.log x - Real.log 8 := Real.log_div (by linarith) (by norm_num)
      linarith
    linarith
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith

lemma m0_bounds {z : ℂ} (hx : 100 ≤ z.re) :
    phiR z.re - 1 < 2 * (m0 z : ℝ) ∧ 2 * (m0 z : ℝ) ≤ phiR z.re + 1 := by
  have hphi_pos : 0 ≤ (phiR z.re + 1) / 2 := by
    have := phiR_gt_two_mul hx; linarith
  have hfl_nn : 0 ≤ ⌊(phiR z.re + 1) / 2⌋ := Int.floor_nonneg.mpr hphi_pos
  have hm0_cast : (m0 z : ℝ) = (⌊(phiR z.re + 1) / 2⌋ : ℝ) := by
    unfold m0
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
  rw [hm0_cast]
  have h1 := Int.sub_one_lt_floor ((phiR z.re + 1) / 2)
  have h2 := Int.floor_le ((phiR z.re + 1) / 2)
  constructor <;> linarith

lemma θAct_bounds {z : ℂ} (hx : 100 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    |(θAct z).re| ≤ 2 ∧ |(θAct z).im| ≤ 3 / 4 := by
  have hz_pos : 0 < z.re := by linarith
  set w : ℂ := Complex.I * ((z.im / z.re : ℝ) : ℂ)
  have hw_norm : ‖w‖ ≤ 1 / (4 * z.re) := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hz_pos]
    rw [div_le_div_iff₀ hz_pos (by positivity)]
    nlinarith
  have hw_half : ‖w‖ ≤ 1 / 2 := le_trans hw_norm (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hz_fac : z = (z.re : ℂ) * (1 + w) := by
    apply Complex.ext
    · simp [w]
    · simp [w, mul_div_cancel₀ _ hz_pos.ne']
  have hlog_diff : Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z) =
      (Real.log (2 * Real.pi * Real.exp 1 * z.re) : ℂ) + Complex.log (1 + w) := by
    have hprod : 2 * (Real.pi : ℂ) * Complex.exp 1 * z =
        ((2 * Real.pi * Real.exp 1 * z.re : ℝ) : ℂ) * (1 + w) := by
      conv_lhs => rw [hz_fac]
      rw [cexp_one_eq]; push_cast; ring
    rw [hprod]
    exact log_mul_of_re_pos (by positivity) (by simp [w])
  have hθ_eq : θAct z = ((phiR z.re - 2 * (m0 z : ℝ) : ℝ) : ℂ) +
      Complex.I * ((Real.exp 1 * z.im : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.log (1 + w) := by
    unfold θAct phiC phiR
    rw [hlog_diff, cexp_one_eq]
    have hz_ri : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp
    conv_lhs => enter [1, 1, 2]; rw [hz_ri]
    push_cast; ring
  have hlog_bd : ‖Complex.log (1 + w)‖ ≤ 1 / (2 * z.re) := by
    calc ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := norm_log_one_add_le hw_half
      _ ≤ 2 * (1 / (4 * z.re)) := by linarith
      _ = 1 / (2 * z.re) := by ring
  have hlog_re : |(Complex.log (1 + w)).re| ≤ 1 / 200 := by
    refine le_trans (Complex.abs_re_le_norm _) (le_trans hlog_bd ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlog_im : |(Complex.log (1 + w)).im| ≤ 1 / 200 := by
    refine le_trans (Complex.abs_im_le_norm _) (le_trans hlog_bd ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm0 := m0_bounds hx
  constructor
  · have hre : (θAct z).re = (phiR z.re - 2 * (m0 z : ℝ)) - (1 / 2) * (Complex.log (1 + w)).re := by
      rw [hθ_eq]
      simp only [sub_re, add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
        Complex.one_im, zero_mul, sub_zero, zero_div]
      ring
    rw [hre, abs_le]
    constructor <;> linarith [(abs_le.mp hlog_re).1, (abs_le.mp hlog_re).2]
  · have him : (θAct z).im = Real.exp 1 * z.im - (1 / 2) * (Complex.log (1 + w)).im := by
      rw [hθ_eq]
      simp only [sub_im, add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
        Complex.one_im, zero_mul, add_zero, zero_div]
      ring
    rw [him, abs_le]
    have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hy1 := (abs_le.mp hy).1
    have hy2 := (abs_le.mp hy).2
    constructor <;> nlinarith [(abs_le.mp hlog_im).1, (abs_le.mp hlog_im).2, Real.exp_pos (1 : ℝ)]

/-! ### Section 4b: Stirling asymptotics at `k = 2 m_0(z)` -/

lemma norm_log_le_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi / 2 := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => by rw [h, zero_re] at hw; exact lt_irrefl _ hw)
  have h1 : ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre : (Complex.log w).re = Real.log ‖w‖ := Complex.log_re w
  have him : |(Complex.log w).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im]
    exact le_of_lt (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  rw [hre] at h1
  linarith

lemma stirling_log_aSeq_tendsto :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ‖((2 * m0 z : ℕ) : ℂ) * Complex.log z - (Real.log ((2 * m0 z).factorial : ℝ) : ℂ) - θAct z‖ < ε := by
  intro ε hε
  -- From `Stirling.tendsto_stirlingSeq_sqrt_pi`, `Real.log (stirlingSeq k) → Real.log (√π)`
  have hst : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k) - Real.log (Real.sqrt Real.pi))
      atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_log (Real.sqrt_ne_zero'.mpr Real.pi_pos)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
    simpa [Function.comp_def] using h1.sub (tendsto_const_nhds (x := Real.log (Real.sqrt Real.pi)))
  obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp hst (ε / 3) (by positivity)
  -- Also `(Real.log x + 5)^2 / x → 0` as `x → ∞`: use `Real.log x ≤ 2 * x^(1/4)` (or `Real.log x ≤ 4 * (x^(1/4))`)
  -- Simpler: for `x ≥ 1`, `Real.log (x^(1/4)) ≤ x^(1/4) - 1`, so `Real.log x ≤ 4 * x^(1/4)`!
  -- Actually even simpler: `isLittleO_log_rpow_atTop` in Mathlib gives `(Real.log x) / x^(1/4) → 0`!
  have hlog_small : Tendsto (fun x : ℝ => (Real.log x + 10) ^ 2 / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (10 : ℝ) / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    have h3 : Tendsto (fun x : ℝ => (Real.log x + 10) / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have : (fun x : ℝ => (Real.log x + 10) / x ^ (1 / 4 : ℝ)) =
          fun x => Real.log x / x ^ (1 / 4 : ℝ) + 10 / x ^ (1 / 4 : ℝ) := by ext x; ring
      rw [this]; simpa using h1.add h2
    have h4 : Tendsto (fun x : ℝ => ((Real.log x + 10) / x ^ (1 / 4 : ℝ)) ^ 2 * (1 / x ^ (1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => ((Real.log x + 10) / x ^ (1 / 4 : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using h3.pow 2
      have hhalf : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      simpa using hsq.mul hhalf
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx.le]
    have h12 : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
    rw [h12, div_mul_div_comm, mul_one, ← Real.rpow_add hx]
    norm_num
  obtain ⟨X1, hX1⟩ := Metric.tendsto_atTop.mp hlog_small (min (1 / 16) (ε / 12)) (by positivity)
  set X0 : ℝ := max (max 100 (K0 : ℝ)) (max X1 (16 / ε + 100))
  refine ⟨X0, le_trans (le_max_left _ _) (le_max_left _ _), fun z hz hy => ?_⟩
  have hx100 : 100 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hxK0 : (K0 : ℝ) ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hxX1 : X1 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hm0 := m0_bounds hx100
  have hphi_gt := phiR_gt_two_mul hx100
  set k : ℕ := 2 * m0 z
  have hk_cast : (k : ℝ) = 2 * (m0 z : ℝ) := by dsimp only [k]; push_cast; ring
  have hk_gt : 2 * z.re - 1 < (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ge_K0 : K0 ≤ k := by
    have : (K0 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hθ := θAct_bounds hx100 hy
  set η : ℂ := (Complex.exp 1 * z - (k : ℂ)) / (k : ℂ)
  have hnum_eq : Complex.exp 1 * z - (k : ℂ) = θAct z + (1 / 2 : ℂ) * Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z) := by
    unfold θAct phiC
    have : (k : ℂ) = (2 * (m0 z : ℤ) : ℂ) := by dsimp only [k]; push_cast; rfl
    rw [this]; ring
  have hlog_arg_re : 0 < (2 * (Real.pi : ℂ) * Complex.exp 1 * z).re := by
    have hc : 2 * (Real.pi : ℂ) * Complex.exp 1 * z = ((2 * Real.pi * Real.exp 1 : ℝ) : ℂ) * z := by
      rw [cexp_one_eq]; push_cast; rfl
    rw [hc, Complex.re_ofReal_mul]; exact mul_pos (by positivity) (by linarith)
  have hnorm_z_le : ‖z‖ ≤ z.re + 1 / 4 := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = z.re + |z.im| := by rw [abs_of_pos (by linarith)]
      _ ≤ z.re + 1 / 4 := by linarith
  have hnorm_z_ge : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
  have hlog_norm_le : ‖Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)‖ ≤ Real.log z.re + 6 := by
    have h1 := norm_log_le_of_re_pos hlog_arg_re
    have harg_norm : ‖2 * (Real.pi : ℂ) * Complex.exp 1 * z‖ = 2 * Real.pi * Real.exp 1 * ‖z‖ := by
      rw [cexp_one_eq, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [harg_norm] at h1
    have hge1 : 1 ≤ 2 * Real.pi * Real.exp 1 * ‖z‖ := by
      have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hnz1 : 1 ≤ ‖z‖ := by linarith
      calc (1 : ℝ) = (1 * 1) * 1 := by norm_num
        _ ≤ (2 * Real.pi * Real.exp 1) * ‖z‖ :=
            mul_le_mul (mul_le_mul h2pi he1 zero_le_one (by positivity)) hnz1 zero_le_one (by positivity)
    rw [abs_of_nonneg (Real.log_nonneg hge1)] at h1
    have hlog_mul : Real.log (2 * Real.pi * Real.exp 1 * ‖z‖) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log ‖z‖ :=
      Real.log_mul (by positivity) (by linarith)
    have hlog_c : Real.log (2 * Real.pi * Real.exp 1) ≤ 3 := by
      have hc : 2 * Real.pi * Real.exp 1 ≤ Real.exp 3 := by
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : (27 / 10 : ℝ) ^ 2 ≤ Real.exp 2 := by
          calc (27 / 10 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1.le 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        -- Wait: 2 * π * e ≈ 17.08, e^3 ≈ 20.08! Check: 2 * 3.15 = 6.3 < 7.29 = (27/10)^2!
        have hpi2 : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        rw [he3]; nlinarith [Real.exp_pos (1 : ℝ)]
      calc Real.log (2 * Real.pi * Real.exp 1) ≤ Real.log (Real.exp 3) := Real.log_le_log (by positivity) hc
        _ = 3 := Real.log_exp 3
    have hlog_z : Real.log ‖z‖ ≤ Real.log z.re + 1 := by
      have hle : ‖z‖ ≤ Real.exp 1 * z.re := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      calc Real.log ‖z‖ ≤ Real.log (Real.exp 1 * z.re) := Real.log_le_log (by linarith) hle
        _ = Real.log (Real.exp 1) + Real.log z.re := Real.log_mul (Real.exp_pos _).ne' (by linarith)
        _ = 1 + Real.log z.re := by rw [Real.log_exp]
        _ = Real.log z.re + 1 := by ring
    have hpi_half : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    linarith
  have hη_num_le : ‖Complex.exp 1 * z - (k : ℂ)‖ ≤ Real.log z.re + 10 := by
    rw [hnum_eq]
    have hθ_norm : ‖θAct z‖ ≤ 3 := by
      calc ‖θAct z‖ ≤ |(θAct z).re| + |(θAct z).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 + 3 / 4 := add_le_add hθ.1 hθ.2
        _ ≤ 3 := by norm_num
    have hlog_nn : 0 ≤ Real.log z.re := Real.log_nonneg (by linarith)
    calc ‖θAct z + (1 / 2 : ℂ) * Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)‖
        ≤ ‖θAct z‖ + ‖(1 / 2 : ℂ) * Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)‖ := norm_add_le _ _
      _ = ‖θAct z‖ + (1 / 2) * ‖Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)‖ := by
          rw [norm_mul]; norm_num
      _ ≤ 3 + (1 / 2) * (Real.log z.re + 6) := by linarith
      _ ≤ Real.log z.re + 10 := by linarith
  have hη_le : ‖η‖ ≤ (Real.log z.re + 10) / (k : ℝ) := by
    dsimp only [η]
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hη_num_le hk_pos.le
  have hsmall := hX1 z.re hxX1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hsmall_min1 : (Real.log z.re + 10) ^ 2 / z.re < 1 / 16 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hsmall_min2 : (Real.log z.re + 10) ^ 2 / z.re < ε / 12 := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hk_ge_z : z.re ≤ (k : ℝ) := by linarith
  have hk_η_sq : (k : ℝ) * ‖η‖ ^ 2 < ε / 12 := by
    have h1 : (k : ℝ) * ‖η‖ ^ 2 ≤ (Real.log z.re + 10) ^ 2 / (k : ℝ) := by
      have hsq : ‖η‖ ^ 2 ≤ ((Real.log z.re + 10) / (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hη_le 2
      calc (k : ℝ) * ‖η‖ ^ 2 ≤ (k : ℝ) * ((Real.log z.re + 10) / (k : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hk_pos.le
        _ = (Real.log z.re + 10) ^ 2 / (k : ℝ) := by field_simp [hk_pos.ne']
    have h2 : (Real.log z.re + 10) ^ 2 / (k : ℝ) ≤ (Real.log z.re + 10) ^ 2 / z.re :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hk_ge_z
    linarith
  have hη_half : ‖η‖ ≤ 1 / 2 := by
    have hlog_nn : 0 ≤ Real.log z.re := Real.log_nonneg (by linarith)
    have hsq : ‖η‖ ^ 2 ≤ 1 / 16 := by
      calc ‖η‖ ^ 2 ≤ ((Real.log z.re + 10) / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hη_le 2
        _ ≤ (Real.log z.re + 10) ^ 2 / z.re := by
            rw [div_pow]
            have hkz : z.re ≤ (k : ℝ) ^ 2 := by nlinarith
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hkz
        _ ≤ 1 / 16 := hsmall_min1.le
    nlinarith [norm_nonneg η]
  have hη_lt : ‖η‖ < ε / 3 := by
    have hlog_nn : 0 ≤ Real.log z.re := Real.log_nonneg (by linarith)
    calc ‖η‖ ≤ (Real.log z.re + 10) / (k : ℝ) := hη_le
      _ ≤ (Real.log z.re + 10) ^ 2 / z.re := by
          have h1 : (Real.log z.re + 10) ≤ (Real.log z.re + 10) ^ 2 := by nlinarith
          calc (Real.log z.re + 10) / (k : ℝ) ≤ (Real.log z.re + 10) ^ 2 / (k : ℝ) :=
                div_le_div_of_nonneg_right h1 hk_pos.le
            _ ≤ (Real.log z.re + 10) ^ 2 / z.re :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hk_ge_z
      _ < ε / 12 := hsmall_min2
      _ < ε / 3 := by linarith
  -- Exact identity: `k * log z - log(k!) - θAct z = k*(log(1+η) - η) + (1/2)*log(1+η) - (log(stirlingSeq k) - log √π)`
  have h1η_re : 0 < (1 + η).re := by
    have := (abs_le.mp (le_trans (Complex.abs_re_le_norm η) hη_half)).1
    rw [add_re, one_re]; linarith
  have hz_eq : z = (((k : ℝ) / Real.exp 1 : ℝ) : ℂ) * (1 + η) := by
    dsimp only [η]
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    have he_ne : Complex.exp 1 ≠ 0 := Complex.exp_ne_zero 1
    push_cast
    field_simp [hk_ne, he_ne]
    ring
  have hlogz : Complex.log z = (Real.log ((k : ℝ) / Real.exp 1) : ℂ) + Complex.log (1 + η) := by
    conv_lhs => rw [hz_eq]
    exact log_mul_of_re_pos (by positivity) h1η_re
  have h2piez : 2 * (Real.pi : ℂ) * Complex.exp 1 * z = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (1 + η) := by
    conv_lhs => rw [hz_eq]
    rw [cexp_one_eq]; push_cast
    have he_ne : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'
    field_simp [he_ne]
  have hlog2piez : Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z) =
      (Real.log (2 * Real.pi * (k : ℝ)) : ℂ) + Complex.log (1 + η) := by
    rw [h2piez]
    exact log_mul_of_re_pos (by positivity) h1η_re
  have hst_form := Stirling.log_stirlingSeq_formula k
  have hlog_fac : (Real.log (k.factorial : ℝ) : ℂ) =
      (Real.log (Stirling.stirlingSeq k) : ℂ) + (1 / 2 : ℂ) * (Real.log (2 * (k : ℝ)) : ℂ) +
        (k : ℂ) * (Real.log ((k : ℝ) / Real.exp 1) : ℂ) := by
    have hr : Real.log (k.factorial : ℝ) =
        Real.log (Stirling.stirlingSeq k) + 1 / 2 * Real.log (2 * (k : ℝ)) +
          (k : ℝ) * Real.log ((k : ℝ) / Real.exp 1) := by linarith [hst_form]
    rw [hr]; push_cast; ring
  have hlog_2pik : Real.log (2 * Real.pi * (k : ℝ)) = Real.log (2 * (k : ℝ)) + 2 * Real.log (Real.sqrt Real.pi) := by
    have h1 : 2 * Real.pi * (k : ℝ) = (2 * (k : ℝ)) * Real.pi := by ring
    rw [h1, Real.log_mul (by positivity) Real.pi_pos.ne', Real.log_sqrt Real.pi_pos.le]
    ring
  have hkη : (k : ℂ) * η = Complex.exp 1 * z - (k : ℂ) := by
    dsimp only [η]
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    exact mul_div_cancel₀ _ hk_ne
  have hident : (k : ℂ) * Complex.log z - (Real.log (k.factorial : ℝ) : ℂ) - θAct z =
      (k : ℂ) * (Complex.log (1 + η) - η) + (1 / 2 : ℂ) * Complex.log (1 + η) -
        ((Real.log (Stirling.stirlingSeq k) - Real.log (Real.sqrt Real.pi) : ℝ) : ℂ) := by
    have hθ_def : θAct z = (k : ℂ) * η - (1 / 2 : ℂ) * Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z) := by
      rw [hkη, hnum_eq]; ring
    rw [hlogz, hlog_fac, hθ_def, hlog2piez, hlog_2pik]
    push_cast; ring
  rw [hident]
  have ht1 : ‖(k : ℂ) * (Complex.log (1 + η) - η)‖ < ε / 3 := by
    rw [norm_mul, Complex.norm_natCast]
    calc (k : ℝ) * ‖Complex.log (1 + η) - η‖ ≤ (k : ℝ) * (2 * ‖η‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_log_one_add_sub_le hη_half) hk_pos.le
      _ = 2 * ((k : ℝ) * ‖η‖ ^ 2) := by ring
      _ < 2 * (ε / 12) := by linarith
      _ < ε / 3 := by linarith
  have ht2 : ‖(1 / 2 : ℂ) * Complex.log (1 + η)‖ < ε / 3 := by
    rw [norm_mul]; norm_num
    calc (1 / 2 : ℝ) * ‖Complex.log (1 + η)‖ ≤ (1 / 2 : ℝ) * (2 * ‖η‖) := by
          gcongr; exact norm_log_one_add_le hη_half
      _ = ‖η‖ := by ring
      _ < ε / 3 := hη_lt
  have ht3 : ‖((Real.log (Stirling.stirlingSeq k) - Real.log (Real.sqrt Real.pi) : ℝ) : ℂ)‖ < ε / 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := hK0 k hk_ge_K0
    rwa [Real.dist_eq, sub_zero] at this
  calc ‖(k : ℂ) * (Complex.log (1 + η) - η) + (1 / 2 : ℂ) * Complex.log (1 + η) -
          ((Real.log (Stirling.stirlingSeq k) - Real.log (Real.sqrt Real.pi) : ℝ) : ℂ)‖
      ≤ ‖(k : ℂ) * (Complex.log (1 + η) - η) + (1 / 2 : ℂ) * Complex.log (1 + η)‖ +
          ‖((Real.log (Stirling.stirlingSeq k) - Real.log (Real.sqrt Real.pi) : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖(k : ℂ) * (Complex.log (1 + η) - η)‖ + ‖(1 / 2 : ℂ) * Complex.log (1 + η)‖ +
          ‖((Real.log (Stirling.stirlingSeq k) - Real.log (Real.sqrt Real.pi) : ℝ) : ℂ)‖ := by
          gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

lemma norm_exp_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.exp w - 1‖ ≤ 3 * ‖w‖ := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const w
    have h2 := (((Complex.hasDerivAt_exp ((t : ℂ) * w)).hasFDerivAt.restrictScalars ℝ).comp
      t h1.hasFDerivAt).hasDerivAt
    exact h2.congr_deriv (by simp)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ 3 * ‖w‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ 1 := by
      calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
        _ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        _ ≤ 1 * 1 := mul_le_mul ht.2 hw (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    have hexp : Real.exp ((t : ℂ) * w).re ≤ 3 :=
      le_trans (Real.exp_le_exp.mpr hre) (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num))
    nlinarith [norm_nonneg w]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Complex.exp ((s : ℂ) * w))
    (f' := fun t : ℝ => w * Complex.exp ((t : ℂ) * w))
    (s := Set.Icc (0 : ℝ) 1) (C := 3 * ‖w‖)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa using hmvt

lemma norm_exp_mul_sub_two_m0_le {z : ℂ} (hx : 100 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ)‖ ≤ Real.log z.re + 10 := by
  have hθ := θAct_bounds hx hy
  have hnum_eq : Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ) =
      θAct z + (1 / 2 : ℂ) * Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z) := by
    unfold θAct phiC; push_cast; ring
  have hlog_arg_re : 0 < (2 * (Real.pi : ℂ) * Complex.exp 1 * z).re := by
    have hc : 2 * (Real.pi : ℂ) * Complex.exp 1 * z = ((2 * Real.pi * Real.exp 1 : ℝ) : ℂ) * z := by
      rw [cexp_one_eq]; push_cast; rfl
    rw [hc, Complex.re_ofReal_mul]; exact mul_pos (by positivity) (by linarith)
  have hnorm_z_le : ‖z‖ ≤ z.re + 1 / 4 := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = z.re + |z.im| := by rw [abs_of_pos (by linarith)]
      _ ≤ z.re + 1 / 4 := by linarith
  have hnorm_z_ge : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
  have hlog_norm_le : ‖Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)‖ ≤ Real.log z.re + 6 := by
    have h1 := norm_log_le_of_re_pos hlog_arg_re
    have harg_norm : ‖2 * (Real.pi : ℂ) * Complex.exp 1 * z‖ = 2 * Real.pi * Real.exp 1 * ‖z‖ := by
      rw [cexp_one_eq, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [harg_norm] at h1
    have hge1 : 1 ≤ 2 * Real.pi * Real.exp 1 * ‖z‖ := by
      have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hnz1 : 1 ≤ ‖z‖ := by linarith
      calc (1 : ℝ) = (1 * 1) * 1 := by norm_num
        _ ≤ (2 * Real.pi * Real.exp 1) * ‖z‖ :=
            mul_le_mul (mul_le_mul h2pi he1 zero_le_one (by positivity)) hnz1 zero_le_one (by positivity)
    rw [abs_of_nonneg (Real.log_nonneg hge1)] at h1
    have hlog_mul : Real.log (2 * Real.pi * Real.exp 1 * ‖z‖) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log ‖z‖ :=
      Real.log_mul (by positivity) (by linarith)
    have hlog_c : Real.log (2 * Real.pi * Real.exp 1) ≤ 3 := by
      have hc : 2 * Real.pi * Real.exp 1 ≤ Real.exp 3 := by
        have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : (27 / 10 : ℝ) ^ 2 ≤ Real.exp 2 := by
          calc (27 / 10 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1.le 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hpi2 : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        rw [he3]; nlinarith [Real.exp_pos (1 : ℝ)]
      calc Real.log (2 * Real.pi * Real.exp 1) ≤ Real.log (Real.exp 3) := Real.log_le_log (by positivity) hc
        _ = 3 := Real.log_exp 3
    have hlog_z : Real.log ‖z‖ ≤ Real.log z.re + 1 := by
      have hle : ‖z‖ ≤ Real.exp 1 * z.re := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      calc Real.log ‖z‖ ≤ Real.log (Real.exp 1 * z.re) := Real.log_le_log (by linarith) hle
        _ = Real.log (Real.exp 1) + Real.log z.re := Real.log_mul (Real.exp_pos _).ne' (by linarith)
        _ = 1 + Real.log z.re := by rw [Real.log_exp]
        _ = Real.log z.re + 1 := by ring
    have hpi_half : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    linarith
  rw [hnum_eq]
  have hθ_norm : ‖θAct z‖ ≤ 3 := by
    calc ‖θAct z‖ ≤ |(θAct z).re| + |(θAct z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 + 3 / 4 := add_le_add hθ.1 hθ.2
      _ ≤ 3 := by norm_num
  have hlog_nn : 0 ≤ Real.log z.re := Real.log_nonneg (by linarith)
  calc ‖θAct z + (1 / 2 : ℂ) * Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)‖
      ≤ ‖θAct z‖ + ‖(1 / 2 : ℂ) * Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)‖ := norm_add_le _ _
    _ = ‖θAct z‖ + (1 / 2) * ‖Complex.log (2 * (Real.pi : ℂ) * Complex.exp 1 * z)‖ := by
        rw [norm_mul]; norm_num
    _ ≤ 3 + (1 / 2) * (Real.log z.re + 6) := by linarith
    _ ≤ Real.log z.re + 10 := by linarith

lemma tendsto_log_add_div_self (C : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x + C) / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h1' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [Real.rpow_one]
  have h2 : Tendsto (fun x : ℝ => C / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have heq : (fun x : ℝ => (Real.log x + C) / x) = fun x => Real.log x / x + C / x := by
    ext x; ring
  rw [heq]; simpa using h1'.add h2

/-- Uniform convergence of `aSeq (-z) (2 * m0 z + n).toNat` to `bUniv (θAct z) n` for any fixed `n : ℤ`. -/
lemma aSeq_window_tendsto (n : ℤ) :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      0 ≤ 2 * (m0 z : ℤ) + n ∧
      ‖aSeq (-z) (2 * (m0 z : ℤ) + n).toNat - bUniv (θAct z) n‖ < ε := by
  -- Base case `n = 0`
  have hbase : ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ‖aSeq (-z) (2 * m0 z) - bUniv (θAct z) 0‖ < ε := by
    intro ε hε
    obtain ⟨X0, hX0, hst⟩ := stirling_log_aSeq_tendsto (min 1 (ε / 24)) (by positivity)
    refine ⟨X0, hX0, fun z hz hy => ?_⟩
    have hx100 : 100 ≤ z.re := le_trans hX0 hz
    have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
    have hθ := θAct_bounds hx100 hy
    set k : ℕ := 2 * m0 z
    set w : ℂ := (k : ℂ) * Complex.log z - (Real.log (k.factorial : ℝ) : ℂ) - θAct z
    have hw_lt : ‖w‖ < min 1 (ε / 24) := hst z hz hy
    have hw1 : ‖w‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hw_lt (min_le_left _ _))
    have hw2 : ‖w‖ < ε / 24 := lt_of_lt_of_le hw_lt (min_le_right _ _)
    have ha_eq : aSeq (-z) k = bUniv (θAct z) 0 * Complex.exp w := by
      unfold aSeq bUniv
      have hneg : (-z) ^ k = z ^ k := by
        dsimp only [k]; rw [pow_mul, pow_mul, neg_sq]
      rw [hneg]
      simp only [zpow_zero, one_mul, Int.cast_zero, sub_zero]
      rw [← Complex.exp_add]
      have hexp_eq : θAct z + w = (k : ℂ) * Complex.log z - (Real.log (k.factorial : ℝ) : ℂ) := by
        dsimp only [w]; ring
      rw [hexp_eq, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_log hz_ne,
        ← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos k))]
      push_cast; rfl
    have hb0_le : ‖bUniv (θAct z) 0‖ ≤ 8 := by
      unfold bUniv
      simp only [zpow_zero, one_mul, Int.cast_zero, sub_zero, Complex.norm_exp]
      have hre : (θAct z).re ≤ 2 := (abs_le.mp hθ.1).2
      have he2 : Real.exp 2 ≤ 8 := by
        have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (272 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 2
          _ ≤ 8 := by norm_num
      exact le_trans (Real.exp_le_exp.mpr hre) he2
    rw [ha_eq]
    have hfac : bUniv (θAct z) 0 * Complex.exp w - bUniv (θAct z) 0 =
        bUniv (θAct z) 0 * (Complex.exp w - 1) := by ring
    rw [hfac, norm_mul]
    calc ‖bUniv (θAct z) 0‖ * ‖Complex.exp w - 1‖
        ≤ 8 * (3 * ‖w‖) := mul_le_mul hb0_le (norm_exp_sub_one_le hw1) (norm_nonneg _) (by norm_num)
      _ = 24 * ‖w‖ := by ring
      _ < 24 * (ε / 24) := by linarith
      _ = ε := by ring
  -- Non-negative offsets `d : ℕ` by induction
  have hpos : ∀ d : ℕ, ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ‖aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ)‖ < ε := by
    intro d
    induction d with
    | zero =>
      intro ε hε
      simpa using hbase ε hε
    | succ d ih =>
      intro ε hε
      have hMb : ∀ θ : ℂ, |θ.re| ≤ 2 → ‖bUniv θ (d : ℤ)‖ ≤ 8 := fun θ hre => by
        unfold bUniv
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
        have h1 : (θ - ((d : ℤ) : ℂ)).re ≤ 2 := by
          simp only [sub_re, Int.cast_natCast, Complex.natCast_re]
          linarith [(abs_le.mp hre).2, (Nat.cast_nonneg (α := ℝ) d)]
        have he2 : Real.exp 2 ≤ 8 := by
          have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
          calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (272 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 2
            _ ≤ 8 := by norm_num
        exact le_trans (Real.exp_le_exp.mpr h1) he2
      obtain ⟨X1, hX1, hprev⟩ := ih (min 1 (ε / 2)) (by positivity)
      obtain ⟨X2, hX2⟩ := Metric.tendsto_atTop.mp (tendsto_log_add_div_self (11 + (d : ℝ)))
        (ε / 32) (by positivity)
      refine ⟨max X1 (max X2 100), le_trans (le_max_right _ _) (le_max_right _ _), fun z hz hy => ?_⟩
      have hxX1 : X1 ≤ z.re := le_trans (le_max_left _ _) hz
      have hxX2 : X2 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
      have hx100 : 100 ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
      have hθ := θAct_bounds hx100 hy
      have hm0 := m0_bounds hx100
      have hphi := phiR_gt_two_mul hx100
      have hstep_a : aSeq (-z) (2 * m0 z + (d + 1)) =
          (-z / ((2 * m0 z + d + 1 : ℕ) : ℂ)) * aSeq (-z) (2 * m0 z + d) := by
        have hidx : 2 * m0 z + (d + 1) = (2 * m0 z + d) + 1 := by omega
        rw [hidx]
        unfold aSeq
        rw [pow_succ', Nat.factorial_succ]
        have hf1 : ((2 * m0 z + d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hf2 : (((2 * m0 z + d).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp [hf1, hf2]
      have hstep_b : bUniv (θAct z) ((d + 1 : ℕ) : ℤ) =
          (-Complex.exp (-1)) * bUniv (θAct z) (d : ℤ) := by
        unfold bUniv
        rw [Nat.cast_add, Nat.cast_one, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        have hexp : Complex.exp (θAct z - (((d : ℤ) + 1 : ℤ) : ℂ)) =
            Complex.exp (-1) * Complex.exp (θAct z - ((d : ℤ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      set rA : ℂ := -z / ((2 * m0 z + d + 1 : ℕ) : ℂ)
      set rB : ℂ := -Complex.exp (-1)
      have hrB_le : ‖rB‖ ≤ 1 / 2 := by
        dsimp only [rB]; rw [norm_neg, Complex.norm_exp]
        have : (-1 : ℂ).re = -1 := by simp
        rw [this]
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
      have hr_diff : ‖rA - rB‖ < ε / 32 := by
        have hden_pos : (0 : ℝ) < ((2 * m0 z + d + 1 : ℕ) : ℝ) := by positivity
        have hden_ge : z.re ≤ ((2 * m0 z + d + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hden_ne : ((2 * m0 z + d + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
        have hdiff_eq : rA - rB = Complex.exp (-1) *
            (((2 * m0 z + d + 1 : ℕ) : ℂ) - Complex.exp 1 * z) / ((2 * m0 z + d + 1 : ℕ) : ℂ) := by
          dsimp only [rA, rB]
          have h1 : Complex.exp (-1) * Complex.exp 1 = 1 := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          field_simp [hden_ne]
          calc -z - -(((2 * m0 z + d + 1 : ℕ) : ℂ) * Complex.exp (-1))
              = Complex.exp (-1) * ((2 * m0 z + d + 1 : ℕ) : ℂ) - (Complex.exp (-1) * Complex.exp 1) * z := by
                rw [h1]; ring
            _ = Complex.exp (-1) * (((2 * m0 z + d + 1 : ℕ) : ℂ) - z * Complex.exp 1) := by ring
        rw [hdiff_eq, norm_div, norm_mul, Complex.norm_exp, Complex.norm_natCast]
        have hexp1_le : Real.exp (-1 : ℂ).re ≤ 1 := by
          have : (-1 : ℂ).re = -1 := by simp
          rw [this]; exact Real.exp_le_one_iff.mpr (by norm_num)
        have hnum_le : ‖((2 * m0 z + d + 1 : ℕ) : ℂ) - Complex.exp 1 * z‖ ≤ Real.log z.re + (11 + (d : ℝ)) := by
          have hsp : ((2 * m0 z + d + 1 : ℕ) : ℂ) - Complex.exp 1 * z =
              -(Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ)) + ((d + 1 : ℕ) : ℂ) := by
            push_cast; ring
          rw [hsp]
          calc ‖-(Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ)) + ((d + 1 : ℕ) : ℂ)‖
              ≤ ‖-(Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ))‖ + ‖((d + 1 : ℕ) : ℂ)‖ := norm_add_le _ _
            _ = ‖Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ)‖ + ((d + 1 : ℕ) : ℝ) := by
                rw [norm_neg, Complex.norm_natCast]
            _ ≤ (Real.log z.re + 10) + ((d : ℝ) + 1) := by
                have hle := norm_exp_mul_sub_two_m0_le hx100 hy
                push_cast at hle ⊢; linarith
            _ = Real.log z.re + (11 + (d : ℝ)) := by ring
        have hsmall := hX2 z.re hxX2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
          have : 0 ≤ Real.log z.re := Real.log_nonneg (by linarith)
          positivity)] at hsmall
        calc Real.exp (-1 : ℂ).re * ‖((2 * m0 z + d + 1 : ℕ) : ℂ) - Complex.exp 1 * z‖ /
                ((2 * m0 z + d + 1 : ℕ) : ℝ)
            ≤ 1 * (Real.log z.re + (11 + (d : ℝ))) / ((2 * m0 z + d + 1 : ℕ) : ℝ) := by
              gcongr
          _ = (Real.log z.re + (11 + (d : ℝ))) / ((2 * m0 z + d + 1 : ℕ) : ℝ) := by ring
          _ ≤ (Real.log z.re + (11 + (d : ℝ))) / z.re := by
              have hnn : 0 ≤ Real.log z.re + (11 + (d : ℝ)) := by
                have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ z.re); positivity
              exact div_le_div_of_nonneg_left hnn (by linarith) hden_ge
          _ < ε / 32 := hsmall
      have hprev_z := hprev z hxX1 hy
      have hprev1 : ‖aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ)‖ < 1 :=
        lt_of_lt_of_le hprev_z (min_le_left _ _)
      have hprev2 : ‖aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ)‖ < ε / 2 :=
        lt_of_lt_of_le hprev_z (min_le_right _ _)
      have ha_bd : ‖aSeq (-z) (2 * m0 z + d)‖ ≤ 9 := by
        have htri : ‖aSeq (-z) (2 * m0 z + d)‖ ≤
            ‖aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ)‖ + ‖bUniv (θAct z) (d : ℤ)‖ := by
          simpa [sub_add_cancel] using norm_add_le (aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ)) (bUniv (θAct z) (d : ℤ))
        linarith [hMb (θAct z) hθ.1]
      rw [hstep_a, hstep_b]
      have hsp : rA * aSeq (-z) (2 * m0 z + d) - rB * bUniv (θAct z) (d : ℤ) =
          (rA - rB) * aSeq (-z) (2 * m0 z + d) + rB * (aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ)) := by
        ring
      rw [hsp]
      calc ‖(rA - rB) * aSeq (-z) (2 * m0 z + d) + rB * (aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ))‖
          ≤ ‖(rA - rB) * aSeq (-z) (2 * m0 z + d)‖ + ‖rB * (aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ))‖ :=
            norm_add_le _ _
        _ = ‖rA - rB‖ * ‖aSeq (-z) (2 * m0 z + d)‖ + ‖rB‖ * ‖aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ (ε / 32) * 9 + (1 / 2) * (ε / 2) := by
            have h1 : ‖rA - rB‖ * ‖aSeq (-z) (2 * m0 z + d)‖ ≤ (ε / 32) * 9 :=
              mul_le_mul hr_diff.le ha_bd (norm_nonneg _) (by positivity)
            have h2 : ‖rB‖ * ‖aSeq (-z) (2 * m0 z + d) - bUniv (θAct z) (d : ℤ)‖ ≤ (1 / 2) * (ε / 2) :=
              mul_le_mul hrB_le hprev2.le (norm_nonneg _) (by norm_num)
            linarith
        _ < ε := by linarith
  -- Negative offsets `-d` by induction on `d : ℕ`
  have hneg : ∀ d : ℕ, ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      d ≤ 2 * m0 z ∧ ‖aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ))‖ < ε := by
    intro d
    induction d with
    | zero =>
      intro ε hε
      obtain ⟨X0, hX0, hb⟩ := hbase ε hε
      exact ⟨X0, hX0, fun z hz hy => ⟨Nat.zero_le _, by simpa using hb z hz hy⟩⟩
    | succ d ih =>
      intro ε hε
      set Mb : ℝ := Real.exp (2 + (d : ℝ))
      have hMb_pos : 0 < Mb := Real.exp_pos _
      have hMb : ∀ θ : ℂ, |θ.re| ≤ 2 → ‖bUniv θ (-(d : ℤ))‖ ≤ Mb := fun θ hre => by
        unfold bUniv
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        simp only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add, add_re, Complex.natCast_re]
        linarith [(abs_le.mp hre).2]
      obtain ⟨X1, hX1, hprev⟩ := ih (min 1 (ε / 6)) (by positivity)
      obtain ⟨X2, hX2⟩ := Metric.tendsto_atTop.mp (tendsto_log_add_div_self (10 + (d : ℝ)))
        (ε / (2 * (Mb + 1))) (by positivity)
      refine ⟨max (max X1 X2) (max 100 ((d : ℝ) + 2)), le_trans (le_max_left _ _) (le_max_right _ _), fun z hz hy => ?_⟩
      have hxX1 : X1 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
      have hxX2 : X2 ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
      have hx100 : 100 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
      have hxd : (d : ℝ) + 2 ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
      have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
      have hθ := θAct_bounds hx100 hy
      have hm0 := m0_bounds hx100
      have hphi := phiR_gt_two_mul hx100
      have hd_le : d + 1 ≤ 2 * m0 z := by
        have : ((d + 1 : ℕ) : ℝ) ≤ (2 * m0 z : ℝ) := by push_cast; linarith
        exact_mod_cast this
      refine ⟨hd_le, ?_⟩
      have hstep_a : aSeq (-z) (2 * m0 z - (d + 1)) =
          (((2 * m0 z - d : ℕ) : ℂ) / (-z)) * aSeq (-z) (2 * m0 z - d) := by
        have hidx : 2 * m0 z - d = (2 * m0 z - (d + 1)) + 1 := by omega
        have hnz : -z ≠ 0 := neg_ne_zero.mpr hz_ne
        have hfac_ne : (((2 * m0 z - (d + 1)).factorial : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmul : aSeq (-z) (2 * m0 z - d) =
            (-z / (((2 * m0 z - d : ℕ) : ℂ))) * aSeq (-z) (2 * m0 z - (d + 1)) := by
          conv_lhs => rw [hidx]
          unfold aSeq
          rw [pow_succ', Nat.factorial_succ, ← hidx]
          push_cast; ring
        have hk_ne : ((2 * m0 z - d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hmul]; field_simp [hnz, hk_ne]
      have hstep_b : bUniv (θAct z) (-((d + 1 : ℕ) : ℤ)) =
          (-Complex.exp 1) * bUniv (θAct z) (-(d : ℤ)) := by
        unfold bUniv
        have hsign : (-1 : ℂ) ^ (-((d + 1 : ℕ) : ℤ)) = -((-1 : ℂ) ^ (-(d : ℤ))) := by
          have : -((d + 1 : ℕ) : ℤ) = -(d : ℤ) + (-1) := by push_cast; ring
          rw [this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
        rw [hsign]
        have hexp : Complex.exp (θAct z - ((-((d + 1 : ℕ) : ℤ) : ℤ) : ℂ)) =
            Complex.exp 1 * Complex.exp (θAct z - ((-(d : ℤ) : ℤ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      set rA : ℂ := ((2 * m0 z - d : ℕ) : ℂ) / (-z)
      set rB : ℂ := -Complex.exp 1
      have hrB_le : ‖rB‖ ≤ 3 := by
        dsimp only [rB]; rw [norm_neg, cexp_one_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        linarith [Real.exp_one_lt_d9]
      have hr_diff : ‖rA - rB‖ < ε / (2 * (Mb + 1)) := by
        have hdiff_eq : rA - rB = (Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ) + (d : ℂ)) / z := by
          dsimp only [rA, rB]
          have hcast : ((2 * m0 z - d : ℕ) : ℂ) = ((2 * m0 z : ℕ) : ℂ) - (d : ℂ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hcast]; field_simp [hz_ne]; ring
        rw [hdiff_eq, norm_div]
        have hnum_le : ‖Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ) + (d : ℂ)‖ ≤ Real.log z.re + (10 + (d : ℝ)) := by
          calc ‖Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ) + (d : ℂ)‖
              ≤ ‖Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ)‖ + ‖(d : ℂ)‖ := norm_add_le _ _
            _ = ‖Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ)‖ + (d : ℝ) := by rw [Complex.norm_natCast]
            _ ≤ (Real.log z.re + 10) + (d : ℝ) := by linarith [norm_exp_mul_sub_two_m0_le hx100 hy]
            _ = Real.log z.re + (10 + (d : ℝ)) := by ring
        have hnz_ge : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
        have hsmall := hX2 z.re hxX2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
          have : 0 ≤ Real.log z.re := Real.log_nonneg (by linarith)
          positivity)] at hsmall
        calc ‖Complex.exp 1 * z - ((2 * m0 z : ℕ) : ℂ) + (d : ℂ)‖ / ‖z‖
            ≤ (Real.log z.re + (10 + (d : ℝ))) / ‖z‖ := div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
          _ ≤ (Real.log z.re + (10 + (d : ℝ))) / z.re := by
              have hnn : 0 ≤ Real.log z.re + (10 + (d : ℝ)) := by
                have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ z.re); positivity
              exact div_le_div_of_nonneg_left hnn (by linarith) hnz_ge
          _ < ε / (2 * (Mb + 1)) := hsmall
      have hprev_z := (hprev z hxX1 hy).2
      have hprev1 : ‖aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ))‖ < 1 :=
        lt_of_lt_of_le hprev_z (min_le_left _ _)
      have hprev2 : ‖aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ))‖ < ε / 6 :=
        lt_of_lt_of_le hprev_z (min_le_right _ _)
      have ha_bd : ‖aSeq (-z) (2 * m0 z - d)‖ ≤ Mb + 1 := by
        have htri : ‖aSeq (-z) (2 * m0 z - d)‖ ≤
            ‖aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ))‖ + ‖bUniv (θAct z) (-(d : ℤ))‖ := by
          simpa [sub_add_cancel] using norm_add_le (aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ))) (bUniv (θAct z) (-(d : ℤ)))
        linarith [hMb (θAct z) hθ.1]
      rw [hstep_a, hstep_b]
      have hsp : rA * aSeq (-z) (2 * m0 z - d) - rB * bUniv (θAct z) (-(d : ℤ)) =
          (rA - rB) * aSeq (-z) (2 * m0 z - d) + rB * (aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ))) := by
        ring
      rw [hsp]
      calc ‖(rA - rB) * aSeq (-z) (2 * m0 z - d) + rB * (aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ)))‖
          ≤ ‖(rA - rB) * aSeq (-z) (2 * m0 z - d)‖ + ‖rB * (aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ)))‖ :=
            norm_add_le _ _
        _ = ‖rA - rB‖ * ‖aSeq (-z) (2 * m0 z - d)‖ + ‖rB‖ * ‖aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ))‖ := by
            rw [norm_mul, norm_mul]
        _ < (ε / (2 * (Mb + 1))) * (Mb + 1) + 3 * (ε / 6) := by
            have h1 : ‖rA - rB‖ * ‖aSeq (-z) (2 * m0 z - d)‖ < (ε / (2 * (Mb + 1))) * (Mb + 1) := by
              calc ‖rA - rB‖ * ‖aSeq (-z) (2 * m0 z - d)‖
                  ≤ ‖rA - rB‖ * (Mb + 1) := mul_le_mul_of_nonneg_left ha_bd (norm_nonneg _)
                _ < (ε / (2 * (Mb + 1))) * (Mb + 1) := mul_lt_mul_of_pos_right hr_diff (by positivity)
            have h2 : ‖rB‖ * ‖aSeq (-z) (2 * m0 z - d) - bUniv (θAct z) (-(d : ℤ))‖ ≤ 3 * (ε / 6) :=
              mul_le_mul hrB_le hprev2.le (norm_nonneg _) (by norm_num)
            linarith
        _ = ε := by field_simp [(by positivity : 0 < Mb + 1).ne']; ring
  -- Combine `n ≥ 0` and `n < 0`
  intro ε hε
  cases n with
  | ofNat d =>
    obtain ⟨X0, hX0, hp⟩ := hpos d ε hε
    refine ⟨X0, hX0, fun z hz hy => ?_⟩
    have hnn : 0 ≤ 2 * (m0 z : ℤ) + Int.ofNat d := by simp only [Int.ofNat_eq_natCast]; omega
    have hto : (2 * (m0 z : ℤ) + Int.ofNat d).toNat = 2 * m0 z + d := by simp only [Int.ofNat_eq_natCast]; omega
    rw [hto]
    exact ⟨hnn, hp z hz hy⟩
  | negSucc d =>
    obtain ⟨X0, hX0, hn⟩ := hneg (d + 1) ε hε
    refine ⟨X0, hX0, fun z hz hy => ?_⟩
    obtain ⟨hd_le, hbound⟩ := hn z hz hy
    have hnn : 0 ≤ 2 * (m0 z : ℤ) + Int.negSucc d := by omega
    have hto : (2 * (m0 z : ℤ) + Int.negSucc d).toNat = 2 * m0 z - (d + 1) := by omega
    have hneg_eq : Int.negSucc d = -((d + 1 : ℕ) : ℤ) := by omega
    rw [hto, hneg_eq]
    exact ⟨hnn, hbound⟩

/-- Uniform convergence of the odd-to-even transition ratio:
`1 / (cSeq z (2 * m0 z + 1) * muC z) - (-1)^(m0 z + 1) * exp (θAct z / 2) → 0`. -/
lemma cSeq_odd_mul_muC_tendsto :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ‖1 / (cSeq z (2 * m0 z + 1) * muC z) - ((-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2))‖ < ε := by
  intro ε hε
  set δ : ℝ := min 1 (ε / 12)
  have hδ : 0 < δ := by positivity
  obtain ⟨X1, hX1, hst_a⟩ := stirling_log_aSeq_tendsto (δ / 2) (by positivity)
  have hst_m : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq m) -
      (1 / 2 : ℝ) * Real.log (Stirling.stirlingSeq (2 * m)) - (1 / 4 : ℝ) * Real.log Real.pi)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq m)) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (Real.sqrt_ne_zero'.mpr Real.pi_pos)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
    have h2 : Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (2 * m))) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) :=
      h1.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have hlim : Real.log (Real.sqrt Real.pi) - (1 / 2 : ℝ) * Real.log (Real.sqrt Real.pi) -
        (1 / 4 : ℝ) * Real.log Real.pi = 0 := by
      rw [Real.log_sqrt Real.pi_pos.le]; ring
    rw [← hlim]
    exact (h1.sub (h2.const_mul (1 / 2 : ℝ))).sub tendsto_const_nhds
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp hst_m (δ / 4) (by positivity)
  obtain ⟨X2, hX2⟩ := Metric.tendsto_atTop.mp (tendsto_log_add_div_self 10) (min (1 / 2) (δ / 8)) (by positivity)
  set X0 : ℝ := max (max X1 X2) (max (max 100 (2 * (M0 : ℝ) + 4)) (16 / δ + 10))
  refine ⟨X0, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _), fun z hz hy => ?_⟩
  have hxX1 : X1 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hxX2 : X2 ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hx100 : 100 ≤ z.re := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hz
  have hxM0 : 2 * (M0 : ℝ) + 4 ≤ z.re := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hz
  have hxδ : 16 / δ + 10 ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
  have hθ := θAct_bounds hx100 hy
  have hm0 := m0_bounds hx100
  have hphi := phiR_gt_two_mul hx100
  set m : ℕ := m0 z
  have hm_ge1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_ge_M0 : M0 ≤ m := by
    have : (M0 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := by positivity
  -- Exact identity for `1 / (cSeq z (2m+1) * muC z)`
  set w1 : ℂ := ((2 * m : ℕ) : ℂ) * Complex.log z - (Real.log ((2 * m).factorial : ℝ) : ℂ) - θAct z
  set η : ℂ := (Complex.exp 1 * z - ((2 * m : ℕ) : ℂ)) / ((2 * m : ℕ) : ℂ)
  have hη_le : ‖η‖ ≤ (Real.log z.re + 10) / z.re := by
    dsimp only [η]
    rw [norm_div, Complex.norm_natCast]
    have hnum := norm_exp_mul_sub_two_m0_le hx100 hy
    have hden_ge : z.re ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith
    have hnn : 0 ≤ Real.log z.re + 10 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ z.re)]
    exact le_trans (div_le_div_of_nonneg_right hnum (by positivity)) (div_le_div_of_nonneg_left hnn (by linarith) hden_ge)
  have hX2_bd := hX2 z.re hxX2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ z.re); positivity)] at hX2_bd
  have hη_half : ‖η‖ ≤ 1 / 2 := le_trans hη_le (le_trans hX2_bd.le (min_le_left _ _))
  have hη_small : ‖η‖ < δ / 8 := lt_of_le_of_lt hη_le (lt_of_lt_of_le hX2_bd (min_le_right _ _))
  have h1η_re : 0 < (1 + η).re := by
    have := (abs_le.mp (le_trans (Complex.abs_re_le_norm η) hη_half)).1
    rw [add_re, one_re]; linarith
  have h2m_ne : ((2 * m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h2m_pos.ne'
  have hez_eq : Complex.exp 1 * z = (((2 * m : ℕ) : ℝ) : ℂ) * (1 + η) := by
    dsimp only [η]
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    push_cast; field_simp [hm_ne]; ring
  have hlog_ez : Complex.log z + 1 = (Real.log ((2 * m : ℕ) : ℝ) : ℂ) + Complex.log (1 + η) := by
    have hl1 : Complex.log (Complex.exp 1 * z) = 1 + Complex.log z := by
      rw [cexp_one_eq, log_mul_of_re_pos (Real.exp_pos 1) (by linarith), Real.log_exp]; push_cast; ring
    have hl2 : Complex.log (Complex.exp 1 * z) = (Real.log ((2 * m : ℕ) : ℝ) : ℂ) + Complex.log (1 + η) := by
      rw [hez_eq]; exact log_mul_of_re_pos h2m_pos h1η_re
    linear_combination hl2 - hl1
  -- Exact exponent `Δ`
  set w2 : ℂ := ((Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log (Stirling.stirlingSeq (2 * m)) -
      (1 / 4 : ℝ) * Real.log Real.pi : ℝ) : ℂ) +
      (3 / 4 : ℂ) * Complex.log (1 + η) - (Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) : ℂ)
  have hmain_eq : 1 / (cSeq z (2 * m + 1) * muC z) =
      ((-1 : ℂ) ^ (m + 1) * Complex.exp (θAct z / 2)) * Complex.exp ((1 / 2 : ℂ) * w1 + w2) := by
    rw [cSeq_odd_eq hz_ne m hm_ge1]
    have hpow_neg : (-z) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) * z ^ (m + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hpow_neg]
    have hfac_ne : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m_fac_ne : ((2 ^ m * m.factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.factorial_ne_zero _))
    have hmu_ne : muC z ≠ 0 := muC_ne_zero z
    have hpow_ne : (-1 : ℂ) ^ (m + 1) * z ^ (m + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hz_ne)
    have hlhs : 1 / ((((2 * m + 1).factorial : ℂ) / ((2 ^ m * m.factorial : ℕ) : ℂ) /
        ((-1 : ℂ) ^ (m + 1) * z ^ (m + 1))) * muC z) =
        (-1 : ℂ) ^ (m + 1) * ((((2 ^ m * m.factorial : ℕ) : ℂ) * z ^ (m + 1)) /
          (((2 * m + 1).factorial : ℂ) * muC z)) := by
      field_simp [hfac_ne, h2m_fac_ne, hmu_ne, hpow_ne]
    rw [hlhs, mul_assoc]
    congr 1
    -- Prove `((2^m * m!) * z^(m+1)) / ((2m+1)! * muC z) = exp(θAct z / 2 + (1/2) * w1 + w2)`
    rw [← Complex.exp_add]
    have hlog_mu : Complex.log ((Real.pi : ℂ) * z / (2 * Complex.exp 3)) =
        (Real.log (Real.pi / (2 * Real.exp 3)) : ℂ) + Complex.log z := by
      have harg : (Real.pi : ℂ) * z / (2 * Complex.exp 3) =
          ((Real.pi / (2 * Real.exp 3) : ℝ) : ℂ) * z := by
        rw [cexp_three_eq]; push_cast; ring
      rw [harg]; exact log_mul_of_re_pos (by positivity) (by linarith)
    have hst_m_eq := Stirling.log_stirlingSeq_formula m
    have hst_2m_eq := Stirling.log_stirlingSeq_formula (2 * m)
    have hlog_real_id : Real.log ((2 ^ m * m.factorial : ℕ) : ℝ) -
        (1 / 2 : ℝ) * Real.log ((2 * m).factorial : ℝ) - Real.log ((2 * m + 1 : ℕ) : ℝ) -
        (1 / 4 : ℝ) * Real.log (Real.pi / (2 * Real.exp 3)) =
        (Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log (Stirling.stirlingSeq (2 * m)) -
          (1 / 4 : ℝ) * Real.log Real.pi) + (3 / 4 : ℝ) - (3 / 4 : ℝ) * Real.log ((2 * m : ℕ) : ℝ) -
          Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) := by
      have h1 : Real.log ((2 ^ m * m.factorial : ℕ) : ℝ) =
          (m : ℝ) * Real.log 2 + Real.log (m.factorial : ℝ) := by
        push_cast
        rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', Real.log_pow]
      have h2 : Real.log (m.factorial : ℝ) = Real.log (Stirling.stirlingSeq m) +
          (1 / 2 : ℝ) * Real.log (2 * (m : ℝ)) + (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) := by
        linarith [hst_m_eq]
      have h3 : Real.log ((2 * m).factorial : ℝ) = Real.log (Stirling.stirlingSeq (2 * m)) +
          (1 / 2 : ℝ) * Real.log (2 * ((2 * m : ℕ) : ℝ)) + ((2 * m : ℕ) : ℝ) * Real.log (((2 * m : ℕ) : ℝ) / Real.exp 1) := by
        linarith [hst_2m_eq]
      have h4 : Real.log ((m : ℝ) / Real.exp 1) = Real.log (m : ℝ) - 1 := by
        rw [Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      have h5 : Real.log (((2 * m : ℕ) : ℝ) / Real.exp 1) = Real.log 2 + Real.log (m : ℝ) - 1 := by
        rw [Real.log_div h2m_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
        push_cast; rw [Real.log_mul (by norm_num) hm_pos.ne']
      have h6 : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
        Real.log_mul (by norm_num) hm_pos.ne'
      have h7 : Real.log (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.log 2 + Real.log (m : ℝ) := by
        push_cast
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) hm_pos.ne']; ring
      have h8 : Real.log ((2 * m + 1 : ℕ) : ℝ) = Real.log ((2 * m : ℕ) : ℝ) + Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) := by
        have hmul : ((2 * m + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) * (1 + 1 / ((2 * m : ℕ) : ℝ)) := by
          push_cast; field_simp [hm_pos.ne']
        rw [hmul, Real.log_mul h2m_pos.ne' (by positivity)]
      have h9 : Real.log (Real.pi / (2 * Real.exp 3)) = Real.log Real.pi - Real.log 2 - 3 := by
        rw [Real.log_div Real.pi_pos.ne' (by positivity), Real.log_mul (by norm_num) (Real.exp_pos 3).ne',
          Real.log_exp]; ring
      have h10 : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
        push_cast; exact Real.log_mul (by norm_num) hm_pos.ne'
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      push_cast; ring
    have hexp_eq : θAct z / 2 + ((1 / 2 : ℂ) * w1 + w2) =
        (Real.log ((2 ^ m * m.factorial : ℕ) : ℝ) : ℂ) + ((m + 1 : ℕ) : ℂ) * Complex.log z -
        (Real.log ((2 * m + 1).factorial : ℝ) : ℂ) -
        (1 / 4 : ℂ) * Complex.log ((Real.pi : ℂ) * z / (2 * Complex.exp 3)) := by
      have hfac_log : Real.log ((2 * m + 1).factorial : ℝ) =
          Real.log ((2 * m + 1 : ℕ) : ℝ) + Real.log ((2 * m).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast
        exact Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      rw [hlog_mu, hfac_log]
      have hreal_c : ((Real.log ((2 ^ m * m.factorial : ℕ) : ℝ) -
          (1 / 2 : ℝ) * Real.log ((2 * m).factorial : ℝ) - Real.log ((2 * m + 1 : ℕ) : ℝ) -
          (1 / 4 : ℝ) * Real.log (Real.pi / (2 * Real.exp 3)) : ℝ) : ℂ) =
          (((Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log (Stirling.stirlingSeq (2 * m)) -
            (1 / 4 : ℝ) * Real.log Real.pi) + (3 / 4 : ℝ) - (3 / 4 : ℝ) * Real.log ((2 * m : ℕ) : ℝ) -
            Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) : ℝ) : ℂ) := by
        rw [hlog_real_id]
      dsimp only [w1, w2]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_one] at hreal_c ⊢
      have hcast_m1 : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
      have hcast_2m : ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) := by push_cast; ring
      rw [hcast_m1, hcast_2m]
      linear_combination -(3 / 4 : ℂ) * hlog_ez - hreal_c
    rw [hexp_eq, Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_log hz_ne, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Real.exp_log (Nat.cast_pos.mpr (mul_pos (pow_pos (by norm_num) m) (Nat.factorial_pos m))),
      Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m + 1)))]
    unfold muC
    rw [div_div]
    push_cast; rfl
  -- Now bound `‖(1/2) * w1 + w2‖ < δ` and apply `norm_exp_sub_one_le`
  have hw1_lt : ‖w1‖ < δ / 2 := hst_a z hxX1 hy
  have hw2_lt : ‖w2‖ < 3 * δ / 4 := by
    have ht1 : ‖((Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log (Stirling.stirlingSeq (2 * m)) -
        (1 / 4 : ℝ) * Real.log Real.pi : ℝ) : ℂ)‖ < δ / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := hM0 m hm_ge_M0
      rwa [Real.dist_eq, sub_zero] at this
    have ht2 : ‖(3 / 4 : ℂ) * Complex.log (1 + η)‖ < δ / 4 := by
      rw [norm_mul]; norm_num
      calc (3 / 4 : ℝ) * ‖Complex.log (1 + η)‖ ≤ (3 / 4 : ℝ) * (2 * ‖η‖) := by
            gcongr; exact norm_log_one_add_le hη_half
        _ = (3 / 2 : ℝ) * ‖η‖ := by ring
        _ < (3 / 2 : ℝ) * (δ / 8) := by linarith
        _ < δ / 4 := by linarith
    have ht3 : ‖(Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) : ℂ)‖ < δ / 4 := by
      have hinv_pos : (0 : ℝ) < 1 / ((2 * m : ℕ) : ℝ) := by positivity
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
      have h1 : Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) ≤ 1 / ((2 * m : ℕ) : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / ((2 * m : ℕ) : ℝ))
        linarith
      have h2 : 1 / ((2 * m : ℕ) : ℝ) < δ / 4 := by
        have hden : 4 / δ < ((2 * m : ℕ) : ℝ) := by
          have h1 : 16 / δ < z.re := by linarith
          have h2 : z.re < ((2 * m : ℕ) : ℝ) := by push_cast; linarith
          have h3 : 4 / δ < 16 / δ := by rw [div_lt_div_iff_of_pos_right hδ]; norm_num
          linarith
        rw [div_lt_iff₀ h2m_pos]
        have := (div_lt_iff₀ hδ).mp hden
        linarith
      linarith
    dsimp only [w2]
    calc ‖((Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log (Stirling.stirlingSeq (2 * m)) -
            (1 / 4 : ℝ) * Real.log Real.pi : ℝ) : ℂ) +
            (3 / 4 : ℂ) * Complex.log (1 + η) - (Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) : ℂ)‖
        ≤ ‖((Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log (Stirling.stirlingSeq (2 * m)) -
            (1 / 4 : ℝ) * Real.log Real.pi : ℝ) : ℂ) + (3 / 4 : ℂ) * Complex.log (1 + η)‖ +
            ‖(Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖((Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log (Stirling.stirlingSeq (2 * m)) -
            (1 / 4 : ℝ) * Real.log Real.pi : ℝ) : ℂ)‖ + ‖(3 / 4 : ℂ) * Complex.log (1 + η)‖ +
            ‖(Real.log (1 + 1 / ((2 * m : ℕ) : ℝ)) : ℂ)‖ := by
            gcongr; exact norm_add_le _ _
      _ < δ / 4 + δ / 4 + δ / 4 := by linarith
      _ = 3 * δ / 4 := by ring
  have hw_lt : ‖(1 / 2 : ℂ) * w1 + w2‖ < δ := by
    calc ‖(1 / 2 : ℂ) * w1 + w2‖ ≤ ‖(1 / 2 : ℂ) * w1‖ + ‖w2‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖w1‖ + ‖w2‖ := by rw [norm_mul]; norm_num
      _ < (1 / 2 : ℝ) * (δ / 2) + 3 * δ / 4 := by linarith
      _ = δ := by ring
  have hw_le1 : ‖(1 / 2 : ℂ) * w1 + w2‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hw_lt (min_le_left _ _))
  have hw_lt_e : ‖(1 / 2 : ℂ) * w1 + w2‖ < ε / 12 := lt_of_lt_of_le hw_lt (min_le_right _ _)
  have hpre_le : ‖(-1 : ℂ) ^ (m + 1) * Complex.exp (θAct z / 2)‖ ≤ 4 := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
    have hre : (θAct z / 2).re ≤ 1 := by
      rw [div_ofNat_re]; linarith [(abs_le.mp hθ.1).2]
    exact le_trans (Real.exp_le_exp.mpr hre) (by linarith [Real.exp_one_lt_d9])
  rw [hmain_eq]
  have hfac : ((-1 : ℂ) ^ (m + 1) * Complex.exp (θAct z / 2)) * Complex.exp ((1 / 2 : ℂ) * w1 + w2) -
      ((-1 : ℂ) ^ (m + 1) * Complex.exp (θAct z / 2)) =
      ((-1 : ℂ) ^ (m + 1) * Complex.exp (θAct z / 2)) * (Complex.exp ((1 / 2 : ℂ) * w1 + w2) - 1) := by ring
  rw [hfac, norm_mul]
  calc ‖(-1 : ℂ) ^ (m + 1) * Complex.exp (θAct z / 2)‖ * ‖Complex.exp ((1 / 2 : ℂ) * w1 + w2) - 1‖
      ≤ 4 * (3 * ‖(1 / 2 : ℂ) * w1 + w2‖) := mul_le_mul hpre_le (norm_exp_sub_one_le hw_le1) (norm_nonneg _) (by norm_num)
    _ = 12 * ‖(1 / 2 : ℂ) * w1 + w2‖ := by ring
    _ < 12 * (ε / 12) := by linarith
    _ = ε := by ring

/-- Uniform boundedness of the rescaled coupling coefficients at the transition index `m_0(z)`. -/
lemma cSeq_endpoint_bounded :
    ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ‖cSeq z (2 * m0 z) / muC z‖ ≤ 200 ∧ ‖muC z * cSeq z (2 * m0 z + 1)‖ ≤ 5 := by
  obtain ⟨X1, hX1, hodd⟩ := cSeq_odd_mul_muC_tendsto (1 / 10) (by norm_num)
  obtain ⟨X2, hX2, ha1⟩ := aSeq_window_tendsto 1 (1 / 50) (by norm_num)
  refine ⟨max X1 X2, le_trans hX1 (le_max_left _ _), fun z hz hy => ?_⟩
  have hx1 : X1 ≤ z.re := le_trans (le_max_left _ _) hz
  have hx2 : X2 ≤ z.re := le_trans (le_max_right _ _) hz
  have hx100 : 100 ≤ z.re := le_trans hX1 hx1
  have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
  have hθ := θAct_bounds hx100 hy
  have hodd_z := hodd z hx1 hy
  have hpre_ge : (1 / 3 : ℝ) ≤ ‖(-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2)‖ := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
    have hre : (-1 : ℝ) ≤ (θAct z / 2).re := by
      rw [div_ofNat_re]; linarith [(abs_le.mp hθ.1).1]
    have he : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    exact le_trans he (Real.exp_le_exp.mpr hre)
  have hpre_le : ‖(-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2)‖ ≤ 3 := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
    have hre : (θAct z / 2).re ≤ 1 := by
      rw [div_ofNat_re]; linarith [(abs_le.mp hθ.1).2]
    exact le_trans (Real.exp_le_exp.mpr hre) (by linarith [Real.exp_one_lt_d9])
  have hinv_ge : (1 / 5 : ℝ) ≤ ‖1 / (cSeq z (2 * m0 z + 1) * muC z)‖ := by
    have htri := norm_sub_norm_le ((-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2))
      (1 / (cSeq z (2 * m0 z + 1) * muC z))
    rw [norm_sub_rev] at htri; linarith
  have hinv_le : ‖1 / (cSeq z (2 * m0 z + 1) * muC z)‖ ≤ 4 := by
    have htri := norm_sub_norm_le (1 / (cSeq z (2 * m0 z + 1) * muC z))
      ((-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2))
    linarith
  have hodd_bd : ‖muC z * cSeq z (2 * m0 z + 1)‖ ≤ 5 := by
    rw [mul_comm]
    rw [norm_div, norm_one] at hinv_ge
    have hpos : 0 < ‖cSeq z (2 * m0 z + 1) * muC z‖ := by
      by_contra h
      have hle : ‖cSeq z (2 * m0 z + 1) * muC z‖ ≤ 0 := not_lt.mp h
      have h0 : ‖cSeq z (2 * m0 z + 1) * muC z‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, div_zero] at hinv_ge; linarith
    rw [le_div_iff₀ hpos] at hinv_ge; linarith
  refine ⟨?_, hodd_bd⟩
  have hm0_pos : 1 ≤ m0 z := by
    have := m0_bounds hx100; have := phiR_gt_two_mul hx100
    have : (1 : ℝ) ≤ (m0 z : ℝ) := by linarith
    exact_mod_cast this
  have hmul := cSeq_mul_next hz_ne (2 * m0 z) (by omega)
  have ha_ne : aSeq (-z) (2 * m0 z + 1) ≠ 0 := by
    unfold aSeq
    exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz_ne))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hc_ne : cSeq z (2 * m0 z + 1) ≠ 0 := by
    intro h; rw [h, mul_zero] at hmul; exact one_div_ne_zero ha_ne hmul.symm
  have hmu_ne : muC z ≠ 0 := muC_ne_zero z
  have hev_eq : cSeq z (2 * m0 z) / muC z =
      (1 / (cSeq z (2 * m0 z + 1) * muC z)) / aSeq (-z) (2 * m0 z + 1) := by
    have h1 : cSeq z (2 * m0 z) = 1 / (aSeq (-z) (2 * m0 z + 1) * cSeq z (2 * m0 z + 1)) := by
      rw [eq_div_iff (mul_ne_zero ha_ne hc_ne)]
      calc cSeq z (2 * m0 z) * (aSeq (-z) (2 * m0 z + 1) * cSeq z (2 * m0 z + 1))
          = aSeq (-z) (2 * m0 z + 1) * (cSeq z (2 * m0 z) * cSeq z (2 * m0 z + 1)) := by ring
        _ = aSeq (-z) (2 * m0 z + 1) * (1 / aSeq (-z) (2 * m0 z + 1)) := by rw [hmul]
        _ = 1 := mul_one_div_cancel ha_ne
    rw [h1]; field_simp [ha_ne, hc_ne, hmu_ne]
  have ha1_z := (ha1 z hx2 hy).2
  have hto : (2 * (m0 z : ℤ) + 1).toNat = 2 * m0 z + 1 := by omega
  rw [hto] at ha1_z
  have hb1_ge : (1 / 25 : ℝ) ≤ ‖bUniv (θAct z) 1‖ := by
    unfold bUniv
    rw [norm_mul, zpow_one, norm_neg, norm_one, one_mul, Complex.norm_exp]
    have hre : (-3 : ℝ) ≤ (θAct z - ((1 : ℤ) : ℂ)).re := by
      simp only [sub_re, Int.cast_one, one_re]; linarith [(abs_le.mp hθ.1).1]
    have he3 : (1 / 25 : ℝ) ≤ Real.exp (-3) := by
      have he1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
      have he3_lt : Real.exp 3 < 25 := by
        calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (28 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 3
          _ < 25 := by norm_num
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 3)]
      linarith
    exact le_trans he3 (Real.exp_le_exp.mpr hre)
  have ha_ge : (1 / 50 : ℝ) ≤ ‖aSeq (-z) (2 * m0 z + 1)‖ := by
    have htri := norm_sub_norm_le (bUniv (θAct z) 1) (aSeq (-z) (2 * m0 z + 1))
    rw [norm_sub_rev] at htri; linarith
  rw [hev_eq, norm_div]
  rw [div_le_iff₀ (by linarith)]
  linarith

/-! ### Section 4c: Stages A, B, C and uniform complex strip theorem `strip_asymptotic` -/

lemma norm_muC_bounds {z : ℂ} (hx : 100 ≤ z.re) :
    1 ≤ ‖muC z‖ ∧ ‖muC z‖ ^ 2 ≤ ‖z‖ ∧ ‖muC z‖ ≤ ‖z‖ := by
  have hnz_ge : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
  have harg_norm : ‖(Real.pi : ℂ) * z / (2 * Complex.exp 3)‖ = Real.pi * ‖z‖ / (2 * Real.exp 3) := by
    rw [cexp_three_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmu_eq : ‖muC z‖ = Real.exp ((1 / 4 : ℝ) * Real.log (Real.pi * ‖z‖ / (2 * Real.exp 3))) := by
    unfold muC
    rw [Complex.norm_exp]
    have hre : ((1 / 4 : ℂ) * Complex.log ((Real.pi : ℂ) * z / (2 * Complex.exp 3))).re =
        (1 / 4 : ℝ) * Real.log (Real.pi * ‖z‖ / (2 * Real.exp 3)) := by
      have hc : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.re_ofReal_mul, Complex.log_re, harg_norm]
    rw [hre]
  have he3_lt : Real.exp 3 < 25 := by
    have he1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (28 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 3
      _ < 25 := by norm_num
  have he3_gt : (8 : ℝ) ≤ Real.exp 3 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hge1 : 1 ≤ Real.pi * ‖z‖ / (2 * Real.exp 3) := by
    rw [one_le_div (by positivity)]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hle_z : Real.pi * ‖z‖ / (2 * Real.exp 3) ≤ ‖z‖ := by
    rw [div_le_iff₀ (by positivity)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  have h1 : 1 ≤ ‖muC z‖ := by
    rw [hmu_eq]
    exact Real.one_le_exp (mul_nonneg (by norm_num) (Real.log_nonneg hge1))
  have hpow4 : ‖muC z‖ ^ 4 ≤ ‖z‖ := by
    rw [hmu_eq, ← Real.exp_nat_mul]
    have h4 : (4 : ℕ) * ((1 / 4 : ℝ) * Real.log (Real.pi * ‖z‖ / (2 * Real.exp 3))) =
        Real.log (Real.pi * ‖z‖ / (2 * Real.exp 3)) := by push_cast; ring
    rw [h4, Real.exp_log (by positivity)]
    exact hle_z
  have h2 : ‖muC z‖ ^ 2 ≤ ‖z‖ := by
    have hsq : 1 ≤ ‖muC z‖ ^ 2 := by nlinarith
    have hle4 : ‖muC z‖ ^ 2 ≤ ‖muC z‖ ^ 4 := by nlinarith
    linarith
  have h3 : ‖muC z‖ ≤ ‖z‖ := by nlinarith
  exact ⟨h1, h2, h3⟩

lemma two_thirds_pow_le (n : ℕ) (hn : 1 ≤ n) : (2 / 3 : ℝ) ^ n ≤ 100 / (n : ℝ) ^ 2 := by
  have hind : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 100 * (3 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> norm_num
      · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 5 ≤ k)
        have hstep : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by
          push_cast; nlinarith
        calc ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := hstep
          _ ≤ (3 / 2 : ℝ) * (100 * (3 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 100 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  have hinv : (2 / 3 : ℝ) ^ n * (3 / 2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have h1 := mul_le_mul_of_nonneg_left (hind n) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) n)
  calc (2 / 3 : ℝ) ^ n * (n : ℝ) ^ 2 ≤ (2 / 3 : ℝ) ^ n * (100 * (3 / 2 : ℝ) ^ n) := h1
    _ = 100 * ((2 / 3 : ℝ) ^ n * (3 / 2 : ℝ) ^ n) := by ring
    _ = 100 := by rw [hinv, mul_one]

set_option maxHeartbeats 400000 in
/-- Stage A coupling sum bound on `1 ≤ m ≤ m0 z - L`. -/
lemma cSeq_sum_bound :
    ∀ ε > 0, ∃ L0 : ℕ, 10 ≤ L0 ∧ ∀ L ≥ L0, ∃ X0 : ℝ, 100 ≤ X0 ∧
      ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
        L + 2 ≤ m0 z ∧
        ∑ m ∈ Finset.Icc 1 (m0 z - L),
          (‖cSeq z (2 * m) / muC z‖ + ‖muC z * cSeq z (2 * m + 1)‖) < ε := by
  intro ε hε
  have ht23 : Tendsto (fun L : ℕ => (615 : ℝ) * (2 / 3 : ℝ) ^ L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).const_mul 615
  obtain ⟨L1, hL1⟩ := Metric.tendsto_atTop.mp ht23 (ε / 3) (by positivity)
  obtain ⟨X1, hX1, hend⟩ := cSeq_endpoint_bounded
  refine ⟨max 10 L1, le_max_left _ _, fun L hL => ?_⟩
  set X0 : ℝ := max (max X1 (8 * (L : ℝ) + 400)) (max (200 / ε) (6000000 / ε))
  refine ⟨X0, le_trans hX1 (le_trans (le_max_left _ _) (le_max_left _ _)), fun z hz hy => ?_⟩
  have hx1 : X1 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hxL : 8 * (L : ℝ) + 400 ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hxε1 : 200 / ε ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hxε2 : 6000000 / ε ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  have hx100 : 100 ≤ z.re := le_trans hX1 hx1
  have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
  have hnz_ge : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
  have hnz_le : ‖z‖ ≤ z.re + 1 / 4 := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = z.re + |z.im| := by rw [abs_of_pos (by linarith)]
      _ ≤ z.re + 1 / 4 := by linarith
  have hnz_pos : 0 < ‖z‖ := by linarith
  have hmu := norm_muC_bounds hx100
  have hm0 := m0_bounds hx100
  have hphi := phiR_gt_two_mul hx100
  have hm0_gt : z.re - 1 / 2 < (m0 z : ℝ) := by linarith
  have hL_le_m0 : L + 2 ≤ m0 z := by
    have : ((L + 2 : ℕ) : ℝ) ≤ (m0 z : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨hL_le_m0, ?_⟩
  set f : ℕ → ℝ := fun m => ‖cSeq z (2 * m) / muC z‖
  set g : ℕ → ℝ := fun m => ‖muC z * cSeq z (2 * m + 1)‖
  have hf_nn : ∀ m, 0 ≤ f m := fun _ => norm_nonneg _
  have hg_nn : ∀ m, 0 ≤ g m := fun _ => norm_nonneg _
  have hf_step : ∀ k ≥ 1, f (k + 1) = (2 * ((k + 1 : ℕ) : ℝ) / ‖z‖) * f k := by
    intro k hk
    dsimp only [f]
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx, cSeq_step hz_ne (2 * k) (by omega), mul_div_assoc, norm_mul, norm_div,
      Complex.norm_natCast, norm_neg]
    push_cast; ring
  have hg_step : ∀ k ≥ 1, g (k + 1) = (((2 * k + 3 : ℕ) : ℝ) / ‖z‖) * g k := by
    intro k hk
    dsimp only [g]
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hidx, cSeq_step hz_ne (2 * k + 1) (by omega)]
    have hmul : muC z * (((2 * k + 1 + 2 : ℕ) : ℂ) / (-z) * cSeq z (2 * k + 1)) =
        (((2 * k + 3 : ℕ) : ℂ) / (-z)) * (muC z * cSeq z (2 * k + 1)) := by
      have : 2 * k + 1 + 2 = 2 * k + 3 := by omega
      rw [this]; ring
    rw [hmul, norm_mul, norm_div, Complex.norm_natCast, norm_neg]
  set M1 : ℕ := Nat.floor (‖z‖ / 2)
  set M2 : ℕ := Nat.ceil (3 * ‖z‖ / 4)
  have hM1_le : (M1 : ℝ) ≤ ‖z‖ / 2 := Nat.floor_le (by positivity)
  have hM1_gt : ‖z‖ / 2 - 1 < (M1 : ℝ) := by linarith [Nat.lt_floor_add_one (‖z‖ / 2)]
  have hM2_ge : 3 * ‖z‖ / 4 ≤ (M2 : ℝ) := Nat.le_ceil _
  have hM2_lt : (M2 : ℝ) < 3 * ‖z‖ / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM1_ge2 : 2 ≤ M1 := by
    have : (2 : ℝ) ≤ (M1 : ℝ) := by linarith
    exact_mod_cast this
  have hM1_lt_M2 : M1 < M2 := by
    have : (M1 : ℝ) < (M2 : ℝ) := by linarith
    exact_mod_cast this
  have hM2_lt_m0L : M2 < m0 z - L := by
    have h1 : (M2 : ℝ) + (L : ℝ) + 1 < (m0 z : ℝ) := by linarith
    have h2 : M2 + L + 1 ≤ m0 z := by
      have : ((M2 + L + 1 : ℕ) : ℝ) ≤ (m0 z : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  -- Split `Icc 1 (m0 z - L)` into `Icc 1 M1`, `Icc (M1 + 1) M2`, `Icc (M2 + 1) (m0 z - L)`
  have hsplit1 : Finset.Icc 1 (m0 z - L) = Finset.Icc 1 M1 ∪ Finset.Icc (M1 + 1) (m0 z - L) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 M1) (Finset.Icc (M1 + 1) (m0 z - L)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsplit2 : Finset.Icc (M1 + 1) (m0 z - L) = Finset.Icc (M1 + 1) M2 ∪ Finset.Icc (M2 + 1) (m0 z - L) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc (M1 + 1) M2) (Finset.Icc (M2 + 1) (m0 z - L)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum_split : ∑ m ∈ Finset.Icc 1 (m0 z - L), (f m + g m) =
      (∑ m ∈ Finset.Icc 1 M1, (f m + g m)) +
      (∑ m ∈ Finset.Icc (M1 + 1) M2, (f m + g m)) +
      (∑ m ∈ Finset.Icc (M2 + 1) (m0 z - L), (f m + g m)) := by
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2, add_assoc]
  -- Bound on Interval 1: `1 ≤ m ≤ M1`
  have hf1 : f 1 = 2 / (‖z‖ * ‖muC z‖) := by
    dsimp only [f]; rw [mul_one, cSeq_two hz_ne, norm_div, norm_div, Complex.norm_ofNat, norm_neg, div_div]
  have hf2 : f 2 = 8 / (‖z‖ ^ 2 * ‖muC z‖) := by
    rw [hf_step 1 le_rfl, hf1]; push_cast; ring
  have hg1 : g 1 = 3 * ‖muC z‖ / ‖z‖ ^ 2 := by
    dsimp only [g]
    rw [cSeq_odd_eq hz_ne 1 le_rfl]
    norm_num [Nat.factorial]
    ring
  have hg2 : g 2 = 15 * ‖muC z‖ / ‖z‖ ^ 3 := by
    rw [hg_step 1 le_rfl, hg1]; push_cast; ring
  have hf_le_f2 : ∀ m, 2 ≤ m → m ≤ M1 → f m ≤ f 2 := by
    intro m hm2 hmM1
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk; exact le_rfl
      · have hk2 : 2 ≤ k := by omega
        have hstep := hf_step k (by omega)
        have hrat : 2 * ((k + 1 : ℕ) : ℝ) / ‖z‖ ≤ 1 := by
          rw [div_le_one hnz_pos]
          have : ((k + 1 : ℕ) : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hmM1
          linarith
        calc f (k + 1) = (2 * ((k + 1 : ℕ) : ℝ) / ‖z‖) * f k := hstep
          _ ≤ 1 * f k := mul_le_mul_of_nonneg_right hrat (hf_nn k)
          _ = f k := one_mul _
          _ ≤ f 2 := ih hk2 (by omega)
  have hg_le_g2 : ∀ m, 2 ≤ m → m ≤ M1 - 1 → g m ≤ g 2 := by
    intro m hm2 hmM1
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk; exact le_rfl
      · have hk2 : 2 ≤ k := by omega
        have hstep := hg_step k (by omega)
        have hrat : ((2 * k + 3 : ℕ) : ℝ) / ‖z‖ ≤ 1 := by
          rw [div_le_one hnz_pos]
          have : ((k + 1 : ℕ) : ℝ) ≤ ((M1 - 1 : ℕ) : ℝ) := by exact_mod_cast hmM1
          have hsub : ((M1 - 1 : ℕ) : ℝ) = (M1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
          have h23 : ((2 * k + 3 : ℕ) : ℝ) = 2 * (k : ℝ) + 3 := by push_cast; ring
          push_cast at this; linarith
        calc g (k + 1) = (((2 * k + 3 : ℕ) : ℝ) / ‖z‖) * g k := hstep
          _ ≤ 1 * g k := mul_le_mul_of_nonneg_right hrat (hg_nn k)
          _ = g k := one_mul _
          _ ≤ g 2 := ih hk2 (by omega)
  have hg_M1 : g M1 ≤ 2 * g 2 := by
    have hidx : M1 = (M1 - 1) + 1 := by omega
    by_cases hM1_2 : M1 = 2
    · rw [hM1_2]; linarith [hg_nn 2]
    · have hprev : g (M1 - 1) ≤ g 2 := hg_le_g2 (M1 - 1) (by omega) le_rfl
      rw [hidx, hg_step (M1 - 1) (by omega)]
      have hrat : ((2 * (M1 - 1) + 3 : ℕ) : ℝ) / ‖z‖ ≤ 2 := by
        rw [div_le_iff₀ hnz_pos]
        have : ((2 * (M1 - 1) + 3 : ℕ) : ℝ) = 2 * (M1 : ℝ) + 1 := by
          have : 2 * (M1 - 1) + 3 = 2 * M1 + 1 := by omega
          rw [this]; push_cast; ring
        linarith
      calc (((2 * (M1 - 1) + 3 : ℕ) : ℝ) / ‖z‖) * g (M1 - 1)
          ≤ 2 * g (M1 - 1) := mul_le_mul_of_nonneg_right hrat (hg_nn _)
        _ ≤ 2 * g 2 := by linarith
  have hI1_bd : ∑ m ∈ Finset.Icc 1 M1, (f m + g m) < ε / 3 := by
    have hsplit1' : Finset.Icc 1 M1 = insert 1 (Finset.Icc 2 M1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1', Finset.sum_insert (by simp)]
    have h2M1 : ∑ m ∈ Finset.Icc 2 M1, (f m + g m) ≤ (M1 : ℝ) * (f 2 + 2 * g 2) := by
      have hle : ∑ m ∈ Finset.Icc 2 M1, (f m + g m) ≤ ∑ _m ∈ Finset.Icc 2 M1, (f 2 + 2 * g 2) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hf_m := hf_le_f2 m hm.1 hm.2
        have hg_m : g m ≤ 2 * g 2 := by
          by_cases heq : m = M1
          · rw [heq]; exact hg_M1
          · linarith [hg_le_g2 m hm.1 (by omega), hg_nn 2]
        linarith
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hle
      have hcard : ((M1 + 1 - 2 : ℕ) : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast (by omega : M1 + 1 - 2 ≤ M1)
      have hnn : 0 ≤ f 2 + 2 * g 2 := by linarith [hf_nn 2, hg_nn 2]
      exact le_trans hle (mul_le_mul_of_nonneg_right hcard hnn)
    have hf1_le : f 1 ≤ 2 / z.re := by
      rw [hf1]
      have hden : z.re ≤ ‖z‖ * ‖muC z‖ := by
        calc z.re ≤ ‖z‖ := hnz_ge
          _ = ‖z‖ * 1 := (mul_one _).symm
          _ ≤ ‖z‖ * ‖muC z‖ := mul_le_mul_of_nonneg_left hmu.1 hnz_pos.le
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
    have hg1_le : g 1 ≤ 3 / z.re := by
      rw [hg1, div_le_div_iff₀ (pow_pos hnz_pos 2) (by linarith)]
      have h1 : ‖muC z‖ * z.re ≤ ‖z‖ * ‖z‖ := mul_le_mul hmu.2.2 hnz_ge (by linarith) hnz_pos.le
      calc 3 * ‖muC z‖ * z.re = 3 * (‖muC z‖ * z.re) := by ring
        _ ≤ 3 * (‖z‖ * ‖z‖) := by linarith
        _ = 3 * ‖z‖ ^ 2 := by ring
    have hMf2_le : (M1 : ℝ) * f 2 ≤ 4 / z.re := by
      rw [hf2]
      have hden : z.re ≤ ‖z‖ * ‖muC z‖ := by
        calc z.re ≤ ‖z‖ := hnz_ge
          _ = ‖z‖ * 1 := (mul_one _).symm
          _ ≤ ‖z‖ * ‖muC z‖ := mul_le_mul_of_nonneg_left hmu.1 hnz_pos.le
      calc (M1 : ℝ) * (8 / (‖z‖ ^ 2 * ‖muC z‖))
          ≤ (‖z‖ / 2) * (8 / (‖z‖ ^ 2 * ‖muC z‖)) := mul_le_mul_of_nonneg_right hM1_le (by positivity)
        _ = 4 / (‖z‖ * ‖muC z‖) := by field_simp [hnz_pos.ne', (by linarith [hmu.1] : ‖muC z‖ ≠ 0)]; ring
        _ ≤ 4 / z.re := div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
    have hMg2_le : (M1 : ℝ) * (2 * g 2) ≤ 15 / z.re := by
      rw [hg2]
      have h1 : ‖muC z‖ * z.re ≤ ‖z‖ * ‖z‖ := mul_le_mul hmu.2.2 hnz_ge (by linarith) hnz_pos.le
      calc (M1 : ℝ) * (2 * (15 * ‖muC z‖ / ‖z‖ ^ 3))
          ≤ (‖z‖ / 2) * (2 * (15 * ‖muC z‖ / ‖z‖ ^ 3)) := mul_le_mul_of_nonneg_right hM1_le (by positivity)
        _ = 15 * ‖muC z‖ / ‖z‖ ^ 2 := by field_simp [hnz_pos.ne']
        _ ≤ 15 / z.re := by
            rw [div_le_div_iff₀ (pow_pos hnz_pos 2) (by linarith)]
            calc 15 * ‖muC z‖ * z.re = 15 * (‖muC z‖ * z.re) := by ring
              _ ≤ 15 * (‖z‖ * ‖z‖) := by linarith
              _ = 15 * ‖z‖ ^ 2 := by ring
    have htot : (f 1 + g 1) + (M1 : ℝ) * (f 2 + 2 * g 2) ≤ 24 / z.re := by
      have hdist : (M1 : ℝ) * (f 2 + 2 * g 2) = (M1 : ℝ) * f 2 + (M1 : ℝ) * (2 * g 2) := by ring
      have hfrac : 2 / z.re + 3 / z.re + 4 / z.re + 15 / z.re = 24 / z.re := by ring
      linarith only [hf1_le, hg1_le, hMf2_le, hMg2_le, hdist, hfrac]
    have h24 : 24 / z.re < ε / 3 := by
      rw [div_lt_iff₀ (by linarith)]
      have := (div_le_iff₀ hε).mp hxε1
      linarith
    linarith
  -- Decay on `[M2, m0 z]`
  have hdec : ∀ d : ℕ, d ≤ m0 z - M2 →
      f (m0 z - d) ≤ 200 * (2 / 3 : ℝ) ^ d ∧ g (m0 z - d) ≤ 5 * (2 / 3 : ℝ) ^ d := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, mul_one]
      exact hend z hx1 hy
    | succ d ih =>
      have hk_ge : M2 ≤ m0 z - (d + 1) := by omega
      have hidx : m0 z - d = (m0 z - (d + 1)) + 1 := by omega
      have hprev := ih (by omega)
      have hk1 : 1 ≤ m0 z - (d + 1) := by omega
      have hstep_f := hf_step (m0 z - (d + 1)) hk1
      have hstep_g := hg_step (m0 z - (d + 1)) hk1
      rw [← hidx] at hstep_f hstep_g
      have hrat_f : (3 / 2 : ℝ) ≤ 2 * ((m0 z - d : ℕ) : ℝ) / ‖z‖ := by
        rw [le_div_iff₀ hnz_pos]
        have : (M2 : ℝ) ≤ ((m0 z - d : ℕ) : ℝ) := by exact_mod_cast (by omega : M2 ≤ m0 z - d)
        linarith
      have hrat_g : (3 / 2 : ℝ) ≤ ((2 * (m0 z - (d + 1)) + 3 : ℕ) : ℝ) / ‖z‖ := by
        rw [le_div_iff₀ hnz_pos]
        have : (M2 : ℝ) ≤ ((m0 z - (d + 1) : ℕ) : ℝ) := by exact_mod_cast hk_ge
        push_cast; linarith
      constructor
      · have h1 : (3 / 2 : ℝ) * f (m0 z - (d + 1)) ≤ f (m0 z - d) := by
          rw [hstep_f]; exact mul_le_mul_of_nonneg_right hrat_f (hf_nn _)
        have h2 : f (m0 z - (d + 1)) ≤ (2 / 3 : ℝ) * f (m0 z - d) := by linarith
        calc f (m0 z - (d + 1)) ≤ (2 / 3 : ℝ) * f (m0 z - d) := h2
          _ ≤ (2 / 3 : ℝ) * (200 * (2 / 3 : ℝ) ^ d) := mul_le_mul_of_nonneg_left hprev.1 (by norm_num)
          _ = 200 * (2 / 3 : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
      · have h1 : (3 / 2 : ℝ) * g (m0 z - (d + 1)) ≤ g (m0 z - d) := by
          rw [hstep_g]; exact mul_le_mul_of_nonneg_right hrat_g (hg_nn _)
        have h2 : g (m0 z - (d + 1)) ≤ (2 / 3 : ℝ) * g (m0 z - d) := by linarith
        calc g (m0 z - (d + 1)) ≤ (2 / 3 : ℝ) * g (m0 z - d) := h2
          _ ≤ (2 / 3 : ℝ) * (5 * (2 / 3 : ℝ) ^ d) := mul_le_mul_of_nonneg_left hprev.2 (by norm_num)
          _ = 5 * (2 / 3 : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
  -- Bound on Interval 2: `M1 + 1 ≤ m ≤ M2`
  have hmono2 : ∀ m, M1 ≤ m → m ≤ M2 → f m ≤ f M2 ∧ g m ≤ g M2 := by
    intro m hm1 hm2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm2
    induction k generalizing m with
    | zero =>
      have : m = M2 := by omega
      subst this; exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      have hnext := ih (m + 1) (by omega) (by omega) (by omega)
      have hm_ge1 : 1 ≤ m := by omega
      have hrat_f : 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) / ‖z‖ := by
        rw [one_le_div hnz_pos]
        have : (M1 : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M1 + 1 ≤ m + 1)
        linarith
      have hrat_g : 1 ≤ ((2 * m + 3 : ℕ) : ℝ) / ‖z‖ := by
        rw [one_le_div hnz_pos]
        have : (M1 : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M1 + 1 ≤ m + 1)
        push_cast at this ⊢; linarith
      constructor
      · have h1 : f m ≤ f (m + 1) := by
          rw [hf_step m hm_ge1]
          calc f m = 1 * f m := (one_mul _).symm
            _ ≤ (2 * ((m + 1 : ℕ) : ℝ) / ‖z‖) * f m := mul_le_mul_of_nonneg_right hrat_f (hf_nn m)
        linarith [hnext.1]
      · have h1 : g m ≤ g (m + 1) := by
          rw [hg_step m hm_ge1]
          calc g m = 1 * g m := (one_mul _).symm
            _ ≤ (((2 * m + 3 : ℕ) : ℝ) / ‖z‖) * g m := mul_le_mul_of_nonneg_right hrat_g (hg_nn m)
        linarith [hnext.2]
  have hI2_bd : ∑ m ∈ Finset.Icc (M1 + 1) M2, (f m + g m) < ε / 3 := by
    have hM2_dec := hdec (m0 z - M2) le_rfl
    have hsub_eq : m0 z - (m0 z - M2) = M2 := by omega
    rw [hsub_eq] at hM2_dec
    have hD_ge : z.re / 8 ≤ ((m0 z - M2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    have hD_pos : 1 ≤ m0 z - M2 := by
      have : (1 : ℝ) ≤ ((m0 z - M2 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have h23_le : (2 / 3 : ℝ) ^ (m0 z - M2) ≤ 6400 / z.re ^ 2 := by
      have h1 := two_thirds_pow_le (m0 z - M2) hD_pos
      have hsq : (z.re / 8) ^ 2 ≤ ((m0 z - M2 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hD_ge 2
      calc (2 / 3 : ℝ) ^ (m0 z - M2) ≤ 100 / ((m0 z - M2 : ℕ) : ℝ) ^ 2 := h1
        _ ≤ 100 / (z.re / 8) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
        _ = 6400 / z.re ^ 2 := by ring
    have hterm_le : ∀ m ∈ Finset.Icc (M1 + 1) M2, f m + g m ≤ 205 * (6400 / z.re ^ 2) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hmo := hmono2 m (by omega) hm.2
      have h1 : f m + g m ≤ 205 * (2 / 3 : ℝ) ^ (m0 z - M2) := by linarith [hmo.1, hmo.2, hM2_dec.1, hM2_dec.2]
      linarith
    have hsum_le : ∑ m ∈ Finset.Icc (M1 + 1) M2, (f m + g m) ≤
        (M2 : ℝ) * (205 * (6400 / z.re ^ 2)) := by
      calc ∑ m ∈ Finset.Icc (M1 + 1) M2, (f m + g m)
          ≤ ∑ _m ∈ Finset.Icc (M1 + 1) M2, (205 * (6400 / z.re ^ 2)) := Finset.sum_le_sum hterm_le
        _ = ((M2 + 1 - (M1 + 1) : ℕ) : ℝ) * (205 * (6400 / z.re ^ 2)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        _ ≤ (M2 : ℝ) * (205 * (6400 / z.re ^ 2)) := by
            have hcard : ((M2 + 1 - (M1 + 1) : ℕ) : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast (by omega : M2 + 1 - (M1 + 1) ≤ M2)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hM2_le_z : (M2 : ℝ) ≤ z.re := by linarith
    have hfin : (M2 : ℝ) * (205 * (6400 / z.re ^ 2)) < ε / 3 := by
      calc (M2 : ℝ) * (205 * (6400 / z.re ^ 2))
          ≤ z.re * (205 * (6400 / z.re ^ 2)) := mul_le_mul_of_nonneg_right hM2_le_z (by positivity)
        _ = 1312000 / z.re := by field_simp [(by linarith : z.re ≠ 0)]; ring
        _ < ε / 3 := by
            rw [div_lt_iff₀ (by linarith)]
            have := (div_le_iff₀ hε).mp hxε2
            linarith
    linarith only [hsum_le, hfin]
  -- Bound on Interval 3: `M2 + 1 ≤ m ≤ m0 z - L`
  have hI3_bd : ∑ m ∈ Finset.Icc (M2 + 1) (m0 z - L), (f m + g m) < ε / 3 := by
    have hterm_le : ∀ m ∈ Finset.Icc (M2 + 1) (m0 z - L), f m + g m ≤ 205 * (2 / 3 : ℝ) ^ (m0 z - m) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hd := hdec (m0 z - m) (by omega)
      have hsub : m0 z - (m0 z - m) = m := by omega
      rw [hsub] at hd
      linarith only [hd.1, hd.2]
    have hsum1 : ∑ m ∈ Finset.Icc (M2 + 1) (m0 z - L), (f m + g m) ≤
        205 * ∑ m ∈ Finset.Icc (M2 + 1) (m0 z - L), (2 / 3 : ℝ) ^ (m0 z - m) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
    -- Reindex by `d = m0 z - m`, which maps `Icc (M2 + 1) (m0 z - L)` into `Icc L (m0 z - M2)`
    have hgeo : ∑ m ∈ Finset.Icc (M2 + 1) (m0 z - L), (2 / 3 : ℝ) ^ (m0 z - m) ≤ 3 * (2 / 3 : ℝ) ^ L := by
      have hinj : ∀ a ∈ Finset.Icc (M2 + 1) (m0 z - L), ∀ b ∈ Finset.Icc (M2 + 1) (m0 z - L),
          m0 z - a = m0 z - b → a = b := by
        intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      have himg : (Finset.Icc (M2 + 1) (m0 z - L)).image (fun m => m0 z - m) ⊆
          (Finset.range (m0 z)).image (fun j => L + j) := by
        intro d hd
        rw [Finset.mem_image] at hd ⊢
        obtain ⟨m, hm, rfl⟩ := hd
        rw [Finset.mem_Icc] at hm
        refine ⟨m0 z - m - L, Finset.mem_range.mpr (by omega), by omega⟩
      have h1 : ∑ m ∈ Finset.Icc (M2 + 1) (m0 z - L), (2 / 3 : ℝ) ^ (m0 z - m) =
          ∑ d ∈ (Finset.Icc (M2 + 1) (m0 z - L)).image (fun m => m0 z - m), (2 / 3 : ℝ) ^ d := by
        rw [Finset.sum_image hinj]
      rw [h1]
      have h2 : ∑ d ∈ (Finset.Icc (M2 + 1) (m0 z - L)).image (fun m => m0 z - m), (2 / 3 : ℝ) ^ d ≤
          ∑ d ∈ (Finset.range (m0 z)).image (fun j => L + j), (2 / 3 : ℝ) ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
      have h3 : ∑ d ∈ (Finset.range (m0 z)).image (fun j => L + j), (2 / 3 : ℝ) ^ d =
          (2 / 3 : ℝ) ^ L * ∑ j ∈ Finset.range (m0 z), (2 / 3 : ℝ) ^ j := by
        rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
      have h4 : ∑ j ∈ Finset.range (m0 z), (2 / 3 : ℝ) ^ j ≤ 3 := by
        have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
        calc ∑ j ∈ Finset.range (m0 z), (2 / 3 : ℝ) ^ j
            ≤ ∑' j : ℕ, (2 / 3 : ℝ) ^ j := hs.sum_le_tsum _ (fun _ _ => by positivity)
          _ = (1 - 2 / 3 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
          _ = 3 := by norm_num
      calc ∑ d ∈ (Finset.Icc (M2 + 1) (m0 z - L)).image (fun m => m0 z - m), (2 / 3 : ℝ) ^ d
          ≤ (2 / 3 : ℝ) ^ L * ∑ j ∈ Finset.range (m0 z), (2 / 3 : ℝ) ^ j := by linarith
        _ ≤ (2 / 3 : ℝ) ^ L * 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 3 * (2 / 3 : ℝ) ^ L := by ring
    have hL_bd := hL1 L (le_trans (le_max_right _ _) hL)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hL_bd
    linarith
  rw [hsum_split]
  linarith

/-- Stage A result for `PSeq (-z)` and `WSeq (-z) / muC z` at index `m0 z - L`. -/
lemma stage_A_PW :
    ∀ ε > 0, ∃ L0 : ℕ, 10 ≤ L0 ∧ ∀ L ≥ L0, ∃ X0 : ℝ, 100 ≤ X0 ∧
      ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
        L + 2 ≤ m0 z ∧
        ‖PSeq (-z) (2 * (m0 z - L)) / ASeq z (2 * (m0 z - L)) - 1‖ < ε ∧
        ‖muC z * PSeq (-z) (2 * (m0 z - L) + 1) / ASeq z (2 * (m0 z - L) + 1)‖ < ε ∧
        ‖(WSeq (-z) (2 * (m0 z - L)) / muC z) / ASeq z (2 * (m0 z - L))‖ < ε ∧
        ‖WSeq (-z) (2 * (m0 z - L) + 1) / ASeq z (2 * (m0 z - L) + 1) - 1‖ < ε := by
  intro ε hε
  set δ : ℝ := min 1 (ε / 6)
  have hδ : 0 < δ := by positivity
  obtain ⟨L0, hL0, hsum⟩ := cSeq_sum_bound δ hδ
  refine ⟨L0, hL0, fun L hL => ?_⟩
  obtain ⟨X1, hX1, hS⟩ := hsum L hL
  set X0 : ℝ := max X1 (16 / ε ^ 2 + 100)
  refine ⟨X0, le_trans hX1 (le_max_left _ _), fun z hz hy => ?_⟩
  have hx1 : X1 ≤ z.re := le_trans (le_max_left _ _) hz
  have hxε : 16 / ε ^ 2 + 100 ≤ z.re := le_trans (le_max_right _ _) hz
  have hx100 : 100 ≤ z.re := le_trans hX1 hx1
  have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
  have hnz_ge : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
  have hmu := norm_muC_bounds hx100
  obtain ⟨hLm0, hS_lt⟩ := hS z hx1 hy
  refine ⟨hLm0, ?_⟩
  set M : ℕ := m0 z - L
  -- Helper applying `gronwall_uv` to any solution `Y`
  have hgron : ∀ Y : ℕ → ℂ, (∀ k, Y (k + 2) = Y (k + 1) + aSeq (-z) (k + 2) * Y k) →
      ‖Y (2 * M) / ASeq z (2 * M) - Y 0 / ASeq z 0‖ +
      ‖muC z * Y (2 * M + 1) / ASeq z (2 * M + 1) - muC z * Y 1 / ASeq z 1‖ ≤
        max ‖Y 0 / ASeq z 0‖ ‖muC z * Y 1 / ASeq z 1‖ * 3 * δ := by
    intro Y hY
    set u : ℕ → ℂ := fun m => Y (2 * m) / ASeq z (2 * m)
    set v : ℕ → ℂ := fun m => muC z * Y (2 * m + 1) / ASeq z (2 * m + 1)
    set α : ℕ → ℝ := fun m => ‖cSeq z (2 * m) / muC z‖
    set β : ℕ → ℝ := fun m => ‖muC z * cSeq z (2 * m + 1)‖
    have hu_step : ∀ m, 1 ≤ m → ‖u m - u (m - 1)‖ ≤ α m * ‖v (m - 1)‖ := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hk : 1 + k = k + 1 := by omega
      rw [hk, Nat.add_sub_cancel]
      dsimp only [u, v, α]
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      have hA1 : ASeq z (2 * k) ≠ 0 := ASeq_ne_zero hz_ne _
      have hA2 : ASeq z (2 * k + 1) ≠ 0 := ASeq_ne_zero hz_ne _
      have ha : aSeq (-z) (2 * k + 2) ≠ 0 := by
        unfold aSeq
        exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz_ne))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hmu_ne : muC z ≠ 0 := muC_ne_zero z
      have heq : Y (2 * (k + 1)) / ASeq z (2 * (k + 1)) - Y (2 * k) / ASeq z (2 * k) =
          (cSeq z (2 * (k + 1)) / muC z) * (muC z * Y (2 * k + 1) / ASeq z (2 * k + 1)) := by
        rw [hidx, hY (2 * k)]
        have hA_rec : ASeq z (2 * k + 2) = aSeq (-z) (2 * k + 2) * ASeq z (2 * k) := rfl
        have hc_def : cSeq z (2 * k + 2) = ASeq z (2 * k + 1) / ASeq z (2 * k + 2) := rfl
        rw [hc_def, hA_rec]
        field_simp [hA1, hA2, ha, hmu_ne]
        ring
      rw [heq, norm_mul]
    have hv_step : ∀ m, 1 ≤ m → ‖v m - v (m - 1)‖ ≤ β m * ‖u m‖ := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hk : 1 + k = k + 1 := by omega
      rw [hk, Nat.add_sub_cancel]
      dsimp only [u, v, β]
      have hidx1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hidx2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hA1 : ASeq z (2 * k + 1) ≠ 0 := ASeq_ne_zero hz_ne _
      have hA2 : ASeq z (2 * k + 2) ≠ 0 := ASeq_ne_zero hz_ne _
      have ha : aSeq (-z) (2 * k + 3) ≠ 0 := by
        unfold aSeq
        exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz_ne))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have heq : muC z * Y (2 * (k + 1) + 1) / ASeq z (2 * (k + 1) + 1) -
          muC z * Y (2 * k + 1) / ASeq z (2 * k + 1) =
          (muC z * cSeq z (2 * (k + 1) + 1)) * (Y (2 * (k + 1)) / ASeq z (2 * (k + 1))) := by
        rw [hidx1, hY (2 * k + 1), hidx2]
        have hA_rec : ASeq z (2 * k + 1 + 2) = aSeq (-z) (2 * k + 1 + 2) * ASeq z (2 * k + 1) := rfl
        have hc_def : cSeq z (2 * k + 1 + 2) = ASeq z (2 * k + 1 + 1) / ASeq z (2 * k + 1 + 2) := rfl
        rw [hc_def, hA_rec]
        have h23 : 2 * k + 1 + 2 = 2 * k + 3 := by omega
        have h22 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [h23, h22]
        field_simp [hA1, hA2, ha]
        ring
      rw [heq, norm_mul]
    have hg := (gronwall_uv (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hu_step hv_step M).2
    have hS_le1 : ∑ m ∈ Finset.Icc 1 M, (α m + β m) ≤ 1 := le_trans hS_lt.le (min_le_left _ _)
    have hexp_le : Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m)) ≤ 3 :=
      le_trans (Real.exp_le_exp.mpr hS_le1) (by linarith [Real.exp_one_lt_d9])
    have hS_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 M, (α m + β m) := Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hm0_nn : 0 ≤ max ‖u 0‖ ‖v 0‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    calc ‖u M - u 0‖ + ‖v M - v 0‖
        ≤ max ‖u 0‖ ‖v 0‖ * Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m)) *
            ∑ m ∈ Finset.Icc 1 M, (α m + β m) := hg
      _ ≤ max ‖u 0‖ ‖v 0‖ * 3 * δ := by
          have h1 : max ‖u 0‖ ‖v 0‖ * Real.exp (∑ m ∈ Finset.Icc 1 M, (α m + β m)) ≤ max ‖u 0‖ ‖v 0‖ * 3 :=
            mul_le_mul_of_nonneg_left hexp_le hm0_nn
          exact mul_le_mul h1 hS_lt.le hS_nn (by positivity)
  -- Apply to `PSeq (-z)`
  have hP := hgron (PSeq (-z)) (fun k => rfl)
  have hP0 : PSeq (-z) 0 / ASeq z 0 = 1 := by simp [PSeq, ASeq]
  have hP1 : muC z * PSeq (-z) 1 / ASeq z 1 = muC z / (-z) := by simp [PSeq, ASeq]
  have hvP0_le : ‖muC z / (-z)‖ < min 1 (ε / 2) := by
    rw [norm_div, norm_neg]
    have hsq : (‖muC z‖ / ‖z‖) ^ 2 ≤ 1 / z.re := by
      rw [div_pow]
      calc ‖muC z‖ ^ 2 / ‖z‖ ^ 2 ≤ ‖z‖ / ‖z‖ ^ 2 := div_le_div_of_nonneg_right hmu.2.1 (sq_nonneg _)
        _ = 1 / ‖z‖ := by field_simp [(by linarith : ‖z‖ ≠ 0)]
        _ ≤ 1 / z.re := div_le_div_of_nonneg_left zero_le_one (by linarith) hnz_ge
    refine lt_min ?_ ?_
    · have : (‖muC z‖ / ‖z‖) ^ 2 < 1 := by
        calc (‖muC z‖ / ‖z‖) ^ 2 ≤ 1 / z.re := hsq
          _ < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith [div_nonneg (norm_nonneg (muC z)) (norm_nonneg z)]
    · have : (‖muC z‖ / ‖z‖) ^ 2 < (ε / 2) ^ 2 := by
        calc (‖muC z‖ / ‖z‖) ^ 2 ≤ 1 / z.re := hsq
          _ < (ε / 2) ^ 2 := by
              rw [div_lt_iff₀ (by linarith)]
              have h1 : 16 / ε ^ 2 < z.re := by linarith
              have h2 := (div_lt_iff₀ (pow_pos hε 2)).mp h1
              nlinarith
      nlinarith [div_nonneg (norm_nonneg (muC z)) (norm_nonneg z)]
  have hvP0_1 : ‖muC z / (-z)‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hvP0_le (min_le_left _ _))
  have hvP0_e : ‖muC z / (-z)‖ < ε / 2 := lt_of_lt_of_le hvP0_le (min_le_right _ _)
  rw [hP0, hP1, norm_one, max_eq_left hvP0_1, one_mul] at hP
  have h3δ : 3 * δ ≤ ε / 2 := by
    have : δ ≤ ε / 6 := min_le_right _ _
    linarith
  have hP_u : ‖PSeq (-z) (2 * M) / ASeq z (2 * M) - 1‖ < ε := by
    linarith [norm_nonneg (muC z * PSeq (-z) (2 * M + 1) / ASeq z (2 * M + 1) - muC z / (-z))]
  have hP_v : ‖muC z * PSeq (-z) (2 * M + 1) / ASeq z (2 * M + 1)‖ < ε := by
    have htri : ‖muC z * PSeq (-z) (2 * M + 1) / ASeq z (2 * M + 1)‖ ≤
        ‖muC z * PSeq (-z) (2 * M + 1) / ASeq z (2 * M + 1) - muC z / (-z)‖ + ‖muC z / (-z)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (muC z * PSeq (-z) (2 * M + 1) / ASeq z (2 * M + 1) - muC z / (-z)) (muC z / (-z))
    linarith [norm_nonneg (PSeq (-z) (2 * M) / ASeq z (2 * M) - 1)]
  -- Apply to `fun k => WSeq (-z) k / muC z`
  have hW_rec : ∀ k, WSeq (-z) (k + 2) / muC z =
      WSeq (-z) (k + 1) / muC z + aSeq (-z) (k + 2) * (WSeq (-z) k / muC z) := fun k => by
    change (WSeq (-z) (k + 1) + aSeq (-z) (k + 2) * WSeq (-z) k) / muC z = _
    ring
  have hW := hgron (fun k => WSeq (-z) k / muC z) hW_rec
  have hW0 : (WSeq (-z) 0 / muC z) / ASeq z 0 = 0 := by simp [WSeq, ASeq]
  have hW1 : muC z * (WSeq (-z) 1 / muC z) / ASeq z 1 = 1 := by
    simp only [WSeq, ASeq]
    rw [mul_div_cancel₀ _ (muC_ne_zero z), div_self (neg_ne_zero.mpr hz_ne)]
  have hW_odd_simp : muC z * (WSeq (-z) (2 * M + 1) / muC z) / ASeq z (2 * M + 1) =
      WSeq (-z) (2 * M + 1) / ASeq z (2 * M + 1) := by
    rw [mul_div_cancel₀ _ (muC_ne_zero z)]
  rw [hW0, hW1, hW_odd_simp, sub_zero, norm_zero, norm_one, max_eq_right zero_le_one, one_mul] at hW
  have hW_u : ‖(WSeq (-z) (2 * M) / muC z) / ASeq z (2 * M)‖ < ε := by
    linarith [norm_nonneg (WSeq (-z) (2 * M + 1) / ASeq z (2 * M + 1) - 1)]
  have hW_v : ‖WSeq (-z) (2 * M + 1) / ASeq z (2 * M + 1) - 1‖ < ε := by
    linarith [norm_nonneg ((WSeq (-z) (2 * M) / muC z) / ASeq z (2 * M))]
  exact ⟨hP_u, hP_v, hW_u, hW_v⟩

/-- 2×2 Cramer inversion at the left matching index `m = -L` for the universal basis `(uU, vU), (uV, vV)`. -/
lemma cramer_match_left {θ : ℂ} (hre : |θ.re| ≤ 3) {L : ℕ} (hL : 10 ≤ L) (a b : ℂ) :
    ∃ α β : ℂ,
      α * uU θ (-(L : ℤ)) + β * uV θ (-(L : ℤ)) = a ∧
      α * vU θ (-(L : ℤ)) + β * vV θ (-(L : ℤ)) = b ∧
      ‖α - a‖ ≤ 1000 * Real.exp (-(L : ℝ)) * (‖a‖ + ‖b‖) ∧
      ‖β - b‖ ≤ 1000 * Real.exp (-(L : ℝ)) * (‖a‖ + ‖b‖) := by
  have hb := universal_left_bounds hre L hL
  set eL : ℝ := Real.exp (-(L : ℝ))
  have heL_pos : 0 < eL := Real.exp_pos _
  have heL_le : eL ≤ 1 / 1000 := by
    have h1 : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h2 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 10 ≤ Real.exp (L : ℝ) := Real.exp_le_exp.mpr h1
    dsimp only [eL]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    norm_num at h2; linarith
  have he4_le : Real.exp 4 ≤ 55 := by
    have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 4
      _ ≤ 55 := by norm_num
  set ε1 : ℂ := uU θ (-(L : ℤ)) - 1
  set ε2 : ℂ := vU θ (-(L : ℤ))
  set ε3 : ℂ := uV θ (-(L : ℤ))
  set ε4 : ℂ := vV θ (-(L : ℤ)) - 1
  have hε1 : ‖ε1‖ ≤ 4 * eL := hb.1
  have hε2 : ‖ε2‖ ≤ 4 * eL := hb.2.1
  have hε3 : ‖ε3‖ ≤ 220 * eL := by
    have h1 : Real.exp (4 - (L : ℝ)) = Real.exp 4 * eL := by
      dsimp only [eL]; rw [sub_eq_add_neg, Real.exp_add]
    have := hb.2.2.1
    rw [h1] at this
    nlinarith
  have hε4 : ‖ε4‖ ≤ 4 * eL := hb.2.2.2
  set det : ℂ := uU θ (-(L : ℤ)) * vV θ (-(L : ℤ)) - uV θ (-(L : ℤ)) * vU θ (-(L : ℤ))
  have hdet_eq : det - 1 = ε1 + ε4 + ε1 * ε4 - ε2 * ε3 := by
    dsimp only [det, ε1, ε2, ε3, ε4]; ring
  have hdet_sub : ‖det - 1‖ ≤ 10 * eL := by
    rw [hdet_eq]
    have h14 : ‖ε1 * ε4‖ ≤ 16 * eL ^ 2 := by
      rw [norm_mul]; nlinarith [norm_nonneg ε1, norm_nonneg ε4]
    have h23 : ‖ε2 * ε3‖ ≤ 880 * eL ^ 2 := by
      rw [norm_mul]; nlinarith [norm_nonneg ε2, norm_nonneg ε3]
    calc ‖ε1 + ε4 + ε1 * ε4 - ε2 * ε3‖
        ≤ ‖ε1 + ε4 + ε1 * ε4‖ + ‖ε2 * ε3‖ := norm_sub_le _ _
      _ ≤ ‖ε1 + ε4‖ + ‖ε1 * ε4‖ + ‖ε2 * ε3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖ε1‖ + ‖ε4‖ + ‖ε1 * ε4‖ + ‖ε2 * ε3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * eL + 4 * eL + 16 * eL ^ 2 + 880 * eL ^ 2 := by linarith
      _ ≤ 10 * eL := by nlinarith
  have hdet_ge : (1 / 2 : ℝ) ≤ ‖det‖ := by
    have htri : 1 - ‖det‖ ≤ ‖det - 1‖ := by
      simpa [norm_one, norm_sub_rev] using norm_sub_norm_le (1 : ℂ) det
    linarith
  have hdet_ne : det ≠ 0 := by
    intro h; rw [h, norm_zero] at hdet_ge; linarith
  refine ⟨(vV θ (-(L : ℤ)) * a - uV θ (-(L : ℤ)) * b) / det,
          (-vU θ (-(L : ℤ)) * a + uU θ (-(L : ℤ)) * b) / det, ?_, ?_, ?_, ?_⟩
  · have h1 : (vV θ (-(L : ℤ)) * a - uV θ (-(L : ℤ)) * b) / det * uU θ (-(L : ℤ)) +
        (-vU θ (-(L : ℤ)) * a + uU θ (-(L : ℤ)) * b) / det * uV θ (-(L : ℤ)) =
        (uU θ (-(L : ℤ)) * vV θ (-(L : ℤ)) - uV θ (-(L : ℤ)) * vU θ (-(L : ℤ))) * a / det := by ring
    rw [h1]; exact mul_div_cancel_left₀ a hdet_ne
  · have h1 : (vV θ (-(L : ℤ)) * a - uV θ (-(L : ℤ)) * b) / det * vU θ (-(L : ℤ)) +
        (-vU θ (-(L : ℤ)) * a + uU θ (-(L : ℤ)) * b) / det * vV θ (-(L : ℤ)) =
        (uU θ (-(L : ℤ)) * vV θ (-(L : ℤ)) - uV θ (-(L : ℤ)) * vU θ (-(L : ℤ))) * b / det := by ring
    rw [h1]; exact mul_div_cancel_left₀ b hdet_ne
  · have hdiff : (vV θ (-(L : ℤ)) * a - uV θ (-(L : ℤ)) * b) / det - a =
        ((ε4 - (det - 1)) * a - ε3 * b) / det := by
      dsimp only [ε3, ε4]; field_simp [hdet_ne]; ring
    rw [hdiff, norm_div]
    have hnum : ‖(ε4 - (det - 1)) * a - ε3 * b‖ ≤ 500 * eL * (‖a‖ + ‖b‖) := by
      have h1 : ‖ε4 - (det - 1)‖ ≤ 14 * eL := by
        calc ‖ε4 - (det - 1)‖ ≤ ‖ε4‖ + ‖det - 1‖ := norm_sub_le _ _
          _ ≤ 4 * eL + 10 * eL := by linarith
          _ = 14 * eL := by ring
      calc ‖(ε4 - (det - 1)) * a - ε3 * b‖
          ≤ ‖(ε4 - (det - 1)) * a‖ + ‖ε3 * b‖ := norm_sub_le _ _
        _ = ‖ε4 - (det - 1)‖ * ‖a‖ + ‖ε3‖ * ‖b‖ := by rw [norm_mul, norm_mul]
        _ ≤ (14 * eL) * ‖a‖ + (220 * eL) * ‖b‖ :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hε3 (norm_nonneg _))
        _ ≤ 500 * eL * (‖a‖ + ‖b‖) := by nlinarith only [heL_pos, norm_nonneg a, norm_nonneg b]
    rw [div_le_iff₀ (by linarith)]
    have hpos : 0 ≤ eL * (‖a‖ + ‖b‖) := mul_nonneg heL_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hmul : 500 * (eL * (‖a‖ + ‖b‖)) ≤ 1000 * (eL * (‖a‖ + ‖b‖)) * ‖det‖ := by nlinarith only [hdet_ge, hpos]
    linarith
  · have hdiff : (-vU θ (-(L : ℤ)) * a + uU θ (-(L : ℤ)) * b) / det - b =
        (-ε2 * a + (ε1 - (det - 1)) * b) / det := by
      dsimp only [ε1, ε2]; field_simp [hdet_ne]; ring
    rw [hdiff, norm_div]
    have hnum : ‖-ε2 * a + (ε1 - (det - 1)) * b‖ ≤ 500 * eL * (‖a‖ + ‖b‖) := by
      have h1 : ‖ε1 - (det - 1)‖ ≤ 14 * eL := by
        calc ‖ε1 - (det - 1)‖ ≤ ‖ε1‖ + ‖det - 1‖ := norm_sub_le _ _
          _ ≤ 4 * eL + 10 * eL := by linarith
          _ = 14 * eL := by ring
      calc ‖-ε2 * a + (ε1 - (det - 1)) * b‖
          ≤ ‖-ε2 * a‖ + ‖(ε1 - (det - 1)) * b‖ := norm_add_le _ _
        _ = ‖ε2‖ * ‖a‖ + ‖ε1 - (det - 1)‖ * ‖b‖ := by rw [norm_mul, norm_neg, norm_mul]
        _ ≤ (4 * eL) * ‖a‖ + (14 * eL) * ‖b‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hε2 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        _ ≤ 500 * eL * (‖a‖ + ‖b‖) := by nlinarith only [heL_pos, norm_nonneg a, norm_nonneg b]
    rw [div_le_iff₀ (by linarith)]
    have hpos : 0 ≤ eL * (‖a‖ + ‖b‖) := mul_nonneg heL_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hmul : 500 * (eL * (‖a‖ + ‖b‖)) ≤ 1000 * (eL * (‖a‖ + ‖b‖)) * ‖det‖ := by nlinarith only [hdet_ge, hpos]
    linarith

/-- Finite-window recurrence propagator `y(k+2) = y(k+1) + c(k+2) * y(k)`. -/
noncomputable def propRec (c : ℕ → ℂ) (y0 y1 : ℂ) : ℕ → ℂ
  | 0 => y0
  | 1 => y1
  | k + 2 => propRec c y0 y1 (k + 1) + c (k + 2) * propRec c y0 y1 k

lemma propRec_eq {c y : ℕ → ℂ} (hrec : ∀ k, y (k + 2) = y (k + 1) + c (k + 2) * y k) :
    ∀ k, y k = propRec c (y 0) (y 1) k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      simp only [propRec, hrec k, propRec_eq hrec (k + 1), propRec_eq hrec k]

lemma propRec_perturbation {c1 c2 : ℕ → ℂ} {y0' y1' y0 y1 : ℂ} {N : ℕ} {B M δ δ0 : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hδ0 : 0 ≤ δ0) (hδ_nn : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc2 : ∀ k ≤ N, ‖c2 k‖ ≤ B) (hcd : ∀ k ≤ N, ‖c1 k - c2 k‖ ≤ δ)
    (hy0 : ‖y0‖ ≤ M) (hy1 : ‖y1‖ ≤ M) (hd0 : ‖y0' - y0‖ ≤ δ0) (hd1 : ‖y1' - y1‖ ≤ δ0) :
    ∀ k ≤ N,
      ‖propRec c2 y0 y1 k‖ ≤ (1 + B) ^ k * M ∧
      ‖propRec c1 y0' y1' k - propRec c2 y0 y1 k‖ ≤ (2 + B) ^ k * (δ0 + δ * M) := by
  have h1 : ∀ k ≤ N, ‖propRec c2 y0 y1 k‖ ≤ (1 + B) ^ k * M := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      match k with
      | 0 => simpa [propRec] using hy0
      | 1 =>
        simp only [propRec, pow_one]
        calc ‖y1‖ ≤ M := hy1
          _ ≤ (1 + B) * M := by nlinarith
      | k + 2 =>
        have hk1 := ih (k + 1) (by omega) (by omega)
        have hk0 := ih k (by omega) (by omega)
        have hc := hc2 (k + 2) hk
        simp only [propRec]
        calc ‖propRec c2 y0 y1 (k + 1) + c2 (k + 2) * propRec c2 y0 y1 k‖
            ≤ ‖propRec c2 y0 y1 (k + 1)‖ + ‖c2 (k + 2)‖ * ‖propRec c2 y0 y1 k‖ := by
              simpa [norm_mul] using norm_add_le (propRec c2 y0 y1 (k + 1)) (c2 (k + 2) * propRec c2 y0 y1 k)
          _ ≤ (1 + B) ^ (k + 1) * M + B * ((1 + B) ^ k * M) :=
              add_le_add hk1 (mul_le_mul hc hk0 (norm_nonneg _) hB)
          _ = (1 + B) ^ k * (1 + 2 * B) * M := by rw [pow_succ]; ring
          _ ≤ (1 + B) ^ k * (1 + B) ^ 2 * M := by
              have hsq : 1 + 2 * B ≤ (1 + B) ^ 2 := by nlinarith
              have hpow : 0 ≤ (1 + B) ^ k := pow_nonneg (by linarith) k
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hpow) hM
          _ = (1 + B) ^ (k + 2) * M := by rw [pow_add]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    refine ⟨h1 k hk, ?_⟩
    set D : ℝ := δ0 + δ * M
    have hD_nn : 0 ≤ D := by positivity
    match k with
    | 0 =>
      simp only [propRec, pow_zero, one_mul]
      dsimp only [D]; linarith [mul_nonneg hδ_nn hM]
    | 1 =>
      simp only [propRec, pow_one]
      have : δ0 ≤ D := by dsimp only [D]; linarith [mul_nonneg hδ_nn hM]
      calc ‖y1' - y1‖ ≤ D := by linarith
        _ ≤ (2 + B) * D := by nlinarith
    | k + 2 =>
      have hk1 := (ih (k + 1) (by omega) (by omega)).2
      have hk0 := (ih k (by omega) (by omega)).2
      have hy2k := h1 k (by omega)
      have hc1_le : ‖c1 (k + 2)‖ ≤ B + 1 := by
        have htri : ‖c1 (k + 2)‖ ≤ ‖c1 (k + 2) - c2 (k + 2)‖ + ‖c2 (k + 2)‖ := by
          simpa [sub_add_cancel] using norm_add_le (c1 (k + 2) - c2 (k + 2)) (c2 (k + 2))
        linarith [hcd (k + 2) hk, hc2 (k + 2) hk]
      have hdiff_eq : propRec c1 y0' y1' (k + 2) - propRec c2 y0 y1 (k + 2) =
          (propRec c1 y0' y1' (k + 1) - propRec c2 y0 y1 (k + 1)) +
          c1 (k + 2) * (propRec c1 y0' y1' k - propRec c2 y0 y1 k) +
          (c1 (k + 2) - c2 (k + 2)) * propRec c2 y0 y1 k := by
        simp only [propRec]; ring
      rw [hdiff_eq]
      have hpow_le : (1 + B) ^ k ≤ (2 + B) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      have hterm3 : ‖(c1 (k + 2) - c2 (k + 2)) * propRec c2 y0 y1 k‖ ≤ (2 + B) ^ k * D := by
        rw [norm_mul]
        calc ‖c1 (k + 2) - c2 (k + 2)‖ * ‖propRec c2 y0 y1 k‖
            ≤ δ * ((1 + B) ^ k * M) := mul_le_mul (hcd (k + 2) hk) hy2k (norm_nonneg _) hδ_nn
          _ = (1 + B) ^ k * (δ * M) := by ring
          _ ≤ (2 + B) ^ k * D :=
              mul_le_mul hpow_le (by dsimp only [D]; linarith) (mul_nonneg hδ_nn hM) (pow_nonneg (by linarith) k)
      calc ‖(propRec c1 y0' y1' (k + 1) - propRec c2 y0 y1 (k + 1)) +
              c1 (k + 2) * (propRec c1 y0' y1' k - propRec c2 y0 y1 k) +
              (c1 (k + 2) - c2 (k + 2)) * propRec c2 y0 y1 k‖
          ≤ ‖(propRec c1 y0' y1' (k + 1) - propRec c2 y0 y1 (k + 1)) +
              c1 (k + 2) * (propRec c1 y0' y1' k - propRec c2 y0 y1 k)‖ +
              ‖(c1 (k + 2) - c2 (k + 2)) * propRec c2 y0 y1 k‖ := norm_add_le _ _
        _ ≤ ‖propRec c1 y0' y1' (k + 1) - propRec c2 y0 y1 (k + 1)‖ +
              ‖c1 (k + 2)‖ * ‖propRec c1 y0' y1' k - propRec c2 y0 y1 k‖ +
              ‖(c1 (k + 2) - c2 (k + 2)) * propRec c2 y0 y1 k‖ := by
              gcongr
              simpa [norm_mul] using norm_add_le (propRec c1 y0' y1' (k + 1) - propRec c2 y0 y1 (k + 1))
                (c1 (k + 2) * (propRec c1 y0' y1' k - propRec c2 y0 y1 k))
        _ ≤ (2 + B) ^ (k + 1) * D + (B + 1) * ((2 + B) ^ k * D) + (2 + B) ^ k * D := by
              have h2 := mul_le_mul hc1_le hk0 (norm_nonneg _) (by linarith)
              linarith
        _ = (2 + B) ^ k * (4 + 2 * B) * D := by rw [pow_succ]; ring
        _ ≤ (2 + B) ^ k * (2 + B) ^ 2 * D := by
              have hsq : 4 + 2 * B ≤ (2 + B) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (pow_nonneg (by linarith) k)) hD_nn
        _ = (2 + B) ^ (k + 2) * D := by rw [pow_add]

/-- Uniform convergence of `ASeq z (2 * (m0 z - L)) / ASeq z (2 * m0 z)` to `BUnivEven (θAct z) (-L)`
for fixed `L : ℕ`. -/
lemma ASeq_ratio_even_tendsto (L : ℕ) :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      L + 2 ≤ m0 z ∧
      ‖ASeq z (2 * (m0 z - L)) / ASeq z (2 * m0 z) - BUnivEven (θAct z) (-(L : ℤ))‖ < ε := by
  induction L with
  | zero =>
    intro ε hε
    refine ⟨100, le_rfl, fun z hz _ => ?_⟩
    have hm0 := m0_bounds hz; have hphi := phiR_gt_two_mul hz
    have hm2 : 2 ≤ m0 z := by
      have : (2 : ℝ) ≤ (m0 z : ℝ) := by linarith
      exact_mod_cast this
    have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hz; linarith
    refine ⟨by omega, ?_⟩
    simp only [Nat.sub_zero, Nat.cast_zero, neg_zero, Int.cast_zero, BUnivEven, zero_mul, zero_add,
      Complex.exp_zero, div_self (ASeq_ne_zero hz_ne _), sub_self, norm_zero]
    exact hε
  | succ L ih =>
    intro ε hε
    -- For `|θ.re| ≤ 2`: `‖BUnivEven θ (-L)‖ ≤ exp(L^2 + 3 L)` and `‖bUniv θ (-2L)‖ ≥ exp(-2 + 2L) ≥ 1/8`
    set MB : ℝ := Real.exp ((L : ℝ) ^ 2 + 3 * (L : ℝ))
    have hMB_pos : 0 < MB := Real.exp_pos _
    have hMB : ∀ θ : ℂ, |θ.re| ≤ 2 → ‖BUnivEven θ (-(L : ℤ))‖ ≤ MB := fun θ hre => by
      unfold BUnivEven
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre_e : (((-(L : ℤ) : ℤ) : ℂ) * θ - ((-(L : ℤ) : ℤ) : ℂ) * (((-(L : ℤ) : ℤ) : ℂ) + 1)).re =
          -(L : ℝ) * θ.re - (L : ℝ) ^ 2 + (L : ℝ) := by
        have h1 : (((-(L : ℤ) : ℤ) : ℂ) * θ - ((-(L : ℤ) : ℤ) : ℂ) * (((-(L : ℤ) : ℤ) : ℂ) + 1)) =
            ((-(L : ℝ) : ℝ) : ℂ) * θ + (((-(L : ℝ) ^ 2 + (L : ℝ) : ℝ) : ℂ)) := by push_cast; ring
        rw [h1, add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
      rw [hre_e]
      have h1 : -(L : ℝ) * θ.re ≤ 2 * (L : ℝ) := by nlinarith [(abs_le.mp hre).1, Nat.cast_nonneg (α := ℝ) L]
      nlinarith [sq_nonneg (L : ℝ)]
    have hb_ge : ∀ θ : ℂ, |θ.re| ≤ 2 → (1 / 8 : ℝ) ≤ ‖bUniv θ (-2 * (L : ℤ))‖ := fun θ hre => by
      unfold bUniv
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
      have hre_e : (-2 : ℝ) ≤ (θ - ((-2 * (L : ℤ) : ℤ) : ℂ)).re := by
        have : (θ - ((-2 * (L : ℤ) : ℤ) : ℂ)).re = θ.re + 2 * (L : ℝ) := by
          simp only [sub_re, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
            Complex.mul_re, neg_re, Complex.re_ofNat, Complex.natCast_re, neg_im, Complex.im_ofNat,
            Complex.natCast_im, mul_zero, sub_zero]
          ring
        rw [this]; linarith [(abs_le.mp hre).1, Nat.cast_nonneg (α := ℝ) L]
      have he2 : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
        have he1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
        have he2_lt : Real.exp 2 < 8 := by
          calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (28 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 2
            _ < 8 := by norm_num
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 2)]
        linarith
      exact le_trans he2 (Real.exp_le_exp.mpr hre_e)
    obtain ⟨X1, hX1, hprev⟩ := ih (min 1 (ε / 32)) (by positivity)
    obtain ⟨X2, hX2, ha⟩ := aSeq_window_tendsto (-2 * (L : ℤ)) (min (1 / 16) (ε / (256 * (MB + 1)))) (by positivity)
    refine ⟨max (max X1 X2) (2 * (L : ℝ) + 100), le_trans hX1 (le_trans (le_max_left _ _) (le_max_left _ _)),
      fun z hz hy => ?_⟩
    have hx1 : X1 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    have hx2 : X2 ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    have hxL : 2 * (L : ℝ) + 100 ≤ z.re := le_trans (le_max_right _ _) hz
    have hx100 : 100 ≤ z.re := le_trans hX1 hx1
    have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
    have hθ := θAct_bounds hx100 hy
    have hm0 := m0_bounds hx100; have hphi := phiR_gt_two_mul hx100
    have hL1_m0 : L + 1 + 2 ≤ m0 z := by
      have : ((L + 3 : ℕ) : ℝ) ≤ (m0 z : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨hL1_m0, ?_⟩
    have hprev_z := (hprev z hx1 hy).2
    have ha_z := (ha z hx2 hy).2
    have hto : (2 * (m0 z : ℤ) + -2 * (L : ℤ)).toNat = 2 * (m0 z - L) := by omega
    rw [hto] at ha_z
    set rA : ℂ := ASeq z (2 * (m0 z - L)) / ASeq z (2 * m0 z)
    set rB : ℂ := BUnivEven (θAct z) (-(L : ℤ))
    set aA : ℂ := aSeq (-z) (2 * (m0 z - L))
    set aB : ℂ := bUniv (θAct z) (-2 * (L : ℤ))
    have haA_ne : aA ≠ 0 := by
      dsimp only [aA, aSeq]
      exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz_ne))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have haB_ne : aB ≠ 0 := by
      have hge := hb_ge (θAct z) hθ.1
      intro h; dsimp only [aB] at h; rw [h, norm_zero] at hge; linarith
    have haA_ge : (1 / 16 : ℝ) ≤ ‖aA‖ := by
      have h1 := lt_of_lt_of_le ha_z (min_le_left _ _)
      have htri := norm_sub_norm_le aB aA
      rw [norm_sub_rev] at htri
      linarith [hb_ge (θAct z) hθ.1]
    have hstep_A : ASeq z (2 * (m0 z - (L + 1))) / ASeq z (2 * m0 z) = rA / aA := by
      dsimp only [rA, aA]
      have hidx : 2 * (m0 z - L) = 2 * (m0 z - (L + 1)) + 2 := by omega
      have hA_rec : ASeq z (2 * (m0 z - L)) = aSeq (-z) (2 * (m0 z - L)) * ASeq z (2 * (m0 z - (L + 1))) := by
        conv_lhs => rw [hidx]
        simp only [ASeq, ← hidx]
      rw [hA_rec, mul_div_assoc, mul_div_cancel_left₀ _ haA_ne]
    have hstep_B : BUnivEven (θAct z) (-((L + 1 : ℕ) : ℤ)) = rB / aB := by
      dsimp only [rB, aB]
      have hB := BUnivEven_step (θAct z) (-(L : ℤ))
      have hidx1 : 2 * (-(L : ℤ)) = -2 * (L : ℤ) := by ring
      have hidx2 : -(L : ℤ) - 1 = -((L + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx1, hidx2] at hB
      rw [hB, mul_div_cancel_left₀ _ haB_ne]
    rw [hstep_A, hstep_B]
    have hdiv_diff : rA / aA - rB / aB = (rA - rB) / aA + rB * (aB - aA) / (aA * aB) := by
      field_simp [haA_ne, haB_ne]; ring
    rw [hdiv_diff]
    have ht1 : ‖(rA - rB) / aA‖ < ε / 2 := by
      rw [norm_div, div_lt_iff₀ (by linarith)]
      have h1 := lt_of_lt_of_le hprev_z (min_le_right _ _)
      nlinarith
    have ht2 : ‖rB * (aB - aA) / (aA * aB)‖ < ε / 2 := by
      rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
      have hden : (1 / 128 : ℝ) ≤ ‖aA‖ * ‖aB‖ := by
        have := hb_ge (θAct z) hθ.1
        nlinarith
      have ha_small : ‖aA - aB‖ < ε / (256 * (MB + 1)) := lt_of_lt_of_le ha_z (min_le_right _ _)
      have hrB_le : ‖rB‖ ≤ MB := hMB (θAct z) hθ.1
      rw [div_lt_iff₀ (by linarith)]
      calc ‖rB‖ * ‖aA - aB‖ ≤ MB * ‖aA - aB‖ := mul_le_mul_of_nonneg_right hrB_le (norm_nonneg _)
        _ < MB * (ε / (256 * (MB + 1))) := mul_lt_mul_of_pos_left ha_small hMB_pos
        _ ≤ (MB + 1) * (ε / (256 * (MB + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 256 := by field_simp [(by positivity : 0 < MB + 1).ne']
        _ ≤ (ε / 2) * (‖aA‖ * ‖aB‖) := by nlinarith
    calc ‖(rA - rB) / aA + rB * (aB - aA) / (aA * aB)‖
        ≤ ‖(rA - rB) / aA‖ + ‖rB * (aB - aA) / (aA * aB)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := by ring

/-- Uniform convergence of `ASeq z (2 * (m0 z - L) + 1) / (muC z * ASeq z (2 * m0 z))` to
`((-1)^(m0 z + 1) * exp(θAct z / 2)) * BUnivOdd (θAct z) (-L)` for fixed `L : ℕ`. -/
lemma ASeq_ratio_odd_tendsto (L : ℕ) :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      L + 2 ≤ m0 z ∧
      ‖ASeq z (2 * (m0 z - L) + 1) / (muC z * ASeq z (2 * m0 z)) -
        ((-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2)) * BUnivOdd (θAct z) (-(L : ℤ))‖ < ε := by
  induction L with
  | zero =>
    intro ε hε
    obtain ⟨X0, hX0, hodd⟩ := cSeq_odd_mul_muC_tendsto ε hε
    refine ⟨X0, hX0, fun z hz hy => ?_⟩
    have hx100 : 100 ≤ z.re := le_trans hX0 hz
    have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
    have hm0 := m0_bounds hx100; have hphi := phiR_gt_two_mul hx100
    have hm2 : 2 ≤ m0 z := by
      have : (2 : ℝ) ≤ (m0 z : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨by omega, ?_⟩
    have hB0 : BUnivOdd (θAct z) 0 = 1 := by simp [BUnivOdd]
    have hratio : ASeq z (2 * (m0 z - 0) + 1) / (muC z * ASeq z (2 * m0 z)) =
        1 / (cSeq z (2 * m0 z + 1) * muC z) := by
      simp only [Nat.sub_zero, cSeq]
      have hA1 : ASeq z (2 * m0 z) ≠ 0 := ASeq_ne_zero hz_ne _
      have hA2 : ASeq z (2 * m0 z + 1) ≠ 0 := ASeq_ne_zero hz_ne _
      have hmu : muC z ≠ 0 := muC_ne_zero z
      field_simp [hA1, hA2, hmu]
    simp only [Nat.cast_zero, neg_zero, hB0, mul_one, hratio]
    exact hodd z hz hy
  | succ L ih =>
    intro ε hε
    set MB : ℝ := 4 * Real.exp ((L : ℝ) ^ 2 + 4 * (L : ℝ))
    have hMB_pos : 0 < MB := by dsimp only [MB]; positivity
    have hMB : ∀ z : ℂ, 100 ≤ z.re → |z.im| ≤ 1 / 4 →
        ‖((-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2)) * BUnivOdd (θAct z) (-(L : ℤ))‖ ≤ MB := by
      intro z hx hy
      have hθ := θAct_bounds hx hy
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
      have hpre : Real.exp (θAct z / 2).re ≤ 4 := by
        have hre : (θAct z / 2).re ≤ 1 := by rw [div_ofNat_re]; linarith [(abs_le.mp hθ.1).2]
        exact le_trans (Real.exp_le_exp.mpr hre) (by linarith [Real.exp_one_lt_d9])
      have hBo : ‖BUnivOdd (θAct z) (-(L : ℤ))‖ ≤ Real.exp ((L : ℝ) ^ 2 + 4 * (L : ℝ)) := by
        unfold BUnivOdd
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre_e : (((-(L : ℤ) : ℤ) : ℂ) * θAct z - ((-(L : ℤ) : ℤ) : ℂ) * (((-(L : ℤ) : ℤ) : ℂ) + 2)).re =
            -(L : ℝ) * (θAct z).re - (L : ℝ) ^ 2 + 2 * (L : ℝ) := by
          have h1 : (((-(L : ℤ) : ℤ) : ℂ) * θAct z - ((-(L : ℤ) : ℤ) : ℂ) * (((-(L : ℤ) : ℤ) : ℂ) + 2)) =
              ((-(L : ℝ) : ℝ) : ℂ) * θAct z + (((-(L : ℝ) ^ 2 + 2 * (L : ℝ) : ℝ) : ℂ)) := by push_cast; ring
          rw [h1, add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
        rw [hre_e]
        have h1 : -(L : ℝ) * (θAct z).re ≤ 2 * (L : ℝ) := by nlinarith [(abs_le.mp hθ.1).1, Nat.cast_nonneg (α := ℝ) L]
        nlinarith [sq_nonneg (L : ℝ)]
      exact mul_le_mul hpre hBo (norm_nonneg _) (by norm_num)
    have hb_ge : ∀ θ : ℂ, |θ.re| ≤ 2 → (1 / 25 : ℝ) ≤ ‖bUniv θ (-2 * (L : ℤ) + 1)‖ := fun θ hre => by
      unfold bUniv
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
      have hre_e : (-3 : ℝ) ≤ (θ - ((-2 * (L : ℤ) + 1 : ℤ) : ℂ)).re := by
        have : (θ - ((-2 * (L : ℤ) + 1 : ℤ) : ℂ)).re = θ.re + 2 * (L : ℝ) - 1 := by
          simp only [sub_re, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
            Int.cast_one, add_re, Complex.mul_re, neg_re, Complex.re_ofNat, Complex.natCast_re,
            neg_im, Complex.im_ofNat, Complex.natCast_im, one_re, mul_zero, sub_zero]
          ring
        rw [this]; linarith [(abs_le.mp hre).1, Nat.cast_nonneg (α := ℝ) L]
      have he3 : (1 / 25 : ℝ) ≤ Real.exp (-3) := by
        have he1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
        have he3_lt : Real.exp 3 < 25 := by
          calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (28 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 3
            _ < 25 := by norm_num
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 3)]
        linarith
      exact le_trans he3 (Real.exp_le_exp.mpr hre_e)
    obtain ⟨X1, hX1, hprev⟩ := ih (min 1 (ε / 100)) (by positivity)
    obtain ⟨X2, hX2, ha⟩ := aSeq_window_tendsto (-2 * (L : ℤ) + 1) (min (1 / 50) (ε / (2500 * (MB + 1)))) (by positivity)
    refine ⟨max (max X1 X2) (2 * (L : ℝ) + 100), le_trans hX1 (le_trans (le_max_left _ _) (le_max_left _ _)),
      fun z hz hy => ?_⟩
    have hx1 : X1 ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    have hx2 : X2 ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    have hxL : 2 * (L : ℝ) + 100 ≤ z.re := le_trans (le_max_right _ _) hz
    have hx100 : 100 ≤ z.re := le_trans hX1 hx1
    have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
    have hθ := θAct_bounds hx100 hy
    have hm0 := m0_bounds hx100; have hphi := phiR_gt_two_mul hx100
    have hL1_m0 : L + 1 + 2 ≤ m0 z := by
      have : ((L + 3 : ℕ) : ℝ) ≤ (m0 z : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨hL1_m0, ?_⟩
    have hprev_z := (hprev z hx1 hy).2
    have ha_z := (ha z hx2 hy).2
    have hto : (2 * (m0 z : ℤ) + (-2 * (L : ℤ) + 1)).toNat = 2 * (m0 z - L) + 1 := by omega
    rw [hto] at ha_z
    set σ : ℂ := (-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2)
    set rA : ℂ := ASeq z (2 * (m0 z - L) + 1) / (muC z * ASeq z (2 * m0 z))
    set rB : ℂ := σ * BUnivOdd (θAct z) (-(L : ℤ))
    set aA : ℂ := aSeq (-z) (2 * (m0 z - L) + 1)
    set aB : ℂ := bUniv (θAct z) (-2 * (L : ℤ) + 1)
    have haA_ne : aA ≠ 0 := by
      dsimp only [aA, aSeq]
      exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz_ne))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have haB_ne : aB ≠ 0 := by
      have hge := hb_ge (θAct z) hθ.1
      intro h; dsimp only [aB] at h; rw [h, norm_zero] at hge; linarith
    have haA_ge : (1 / 50 : ℝ) ≤ ‖aA‖ := by
      have h1 := lt_of_lt_of_le ha_z (min_le_left _ _)
      have htri := norm_sub_norm_le aB aA
      rw [norm_sub_rev] at htri
      linarith [hb_ge (θAct z) hθ.1]
    have hstep_A : ASeq z (2 * (m0 z - (L + 1)) + 1) / (muC z * ASeq z (2 * m0 z)) = rA / aA := by
      dsimp only [rA, aA]
      have hidx : 2 * (m0 z - L) + 1 = (2 * (m0 z - (L + 1)) + 1) + 2 := by omega
      have hA_rec : ASeq z (2 * (m0 z - L) + 1) =
          aSeq (-z) (2 * (m0 z - L) + 1) * ASeq z (2 * (m0 z - (L + 1)) + 1) := by
        conv_lhs => rw [hidx]
        simp only [ASeq, ← hidx]
      rw [hA_rec, mul_div_assoc, mul_div_cancel_left₀ _ haA_ne]
    have hstep_B : σ * BUnivOdd (θAct z) (-((L + 1 : ℕ) : ℤ)) = rB / aB := by
      have hB := BUnivOdd_step (θAct z) (-(L : ℤ))
      have hidx1 : 2 * (-(L : ℤ)) + 1 = -2 * (L : ℤ) + 1 := by ring
      have hidx2 : -(L : ℤ) - 1 = -((L + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx1, hidx2] at hB
      calc σ * BUnivOdd (θAct z) (-((L + 1 : ℕ) : ℤ))
          = aB * (σ * BUnivOdd (θAct z) (-((L + 1 : ℕ) : ℤ))) / aB := (mul_div_cancel_left₀ _ haB_ne).symm
        _ = (σ * (aB * BUnivOdd (θAct z) (-((L + 1 : ℕ) : ℤ)))) / aB := by ring
        _ = rB / aB := by dsimp only [rB, aB]; rw [← hB]
    rw [hstep_A, hstep_B]
    have hdiv_diff : rA / aA - rB / aB = (rA - rB) / aA + rB * (aB - aA) / (aA * aB) := by
      field_simp [haA_ne, haB_ne]; ring
    rw [hdiv_diff]
    have ht1 : ‖(rA - rB) / aA‖ < ε / 2 := by
      rw [norm_div, div_lt_iff₀ (by linarith)]
      have h1 := lt_of_lt_of_le hprev_z (min_le_right _ _)
      nlinarith
    have ht2 : ‖rB * (aB - aA) / (aA * aB)‖ < ε / 2 := by
      rw [norm_div, norm_mul rB (aB - aA), norm_mul aA aB, norm_sub_rev]
      have hden : (1 / 1250 : ℝ) ≤ ‖aA‖ * ‖aB‖ := by
        have := hb_ge (θAct z) hθ.1
        nlinarith only [haA_ge, this]
      have ha_small : ‖aA - aB‖ < ε / (2500 * (MB + 1)) := lt_of_lt_of_le ha_z (min_le_right _ _)
      have hrB_le : ‖rB‖ ≤ MB := hMB z hx100 hy
      rw [div_lt_iff₀ (by linarith)]
      calc ‖rB‖ * ‖aA - aB‖ ≤ MB * ‖aA - aB‖ := mul_le_mul_of_nonneg_right hrB_le (norm_nonneg _)
        _ < MB * (ε / (2500 * (MB + 1))) := mul_lt_mul_of_pos_left ha_small hMB_pos
        _ ≤ (MB + 1) * (ε / (2500 * (MB + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2500 := by field_simp [(by positivity : 0 < MB + 1).ne']
        _ ≤ (ε / 2) * (‖aA‖ * ‖aB‖) := by nlinarith only [hε, hden]
    calc ‖(rA - rB) / aA + rB * (aB - aA) / (aA * aB)‖
        ≤ ‖(rA - rB) / aA‖ + ‖rB * (aB - aA) / (aA * aB)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := by ring

/-- Stage C right-tail bound from `k0 = 2 * m0 z + 2 * L` to `∞`. -/
lemma stage_C_tail_bound {z : ℂ} (hx : 100 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (L : ℕ)
    {Y : ℕ → ℂ} {Ylim : ℂ}
    (hrec : ∀ k, Y (k + 2) = Y (k + 1) + aSeq (-z) (k + 2) * Y k)
    (hlim : Tendsto Y atTop (𝓝 Ylim)) :
    ‖Ylim - Y (2 * m0 z + 2 * L + 1)‖ ≤
      max ‖Y (2 * m0 z + 2 * L + 1)‖ ‖Y (2 * m0 z + 2 * L)‖ *
        Real.exp (3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖) *
        (3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖) := by
  set k0 : ℕ := 2 * m0 z + 2 * L
  have hm0 := m0_bounds hx; have hphi := phiR_gt_two_mul hx
  have hnz_le : ‖z‖ ≤ z.re + 1 / 4 := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = z.re + |z.im| := by rw [abs_of_pos (by linarith)]
      _ ≤ z.re + 1 / 4 := by linarith
  have hk0_ge : 2 * z.re - 1 ≤ (k0 : ℝ) := by
    dsimp only [k0]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) L]
  have ha_dec : ∀ j : ℕ, ‖aSeq (-z) (k0 + j + 2)‖ ≤ (2 / 3 : ℝ) ^ j * ‖aSeq (-z) (k0 + 2)‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : aSeq (-z) (k0 + (j + 1) + 2) =
          (-z / ((k0 + j + 3 : ℕ) : ℂ)) * aSeq (-z) (k0 + j + 2) := by
        have h1 : k0 + (j + 1) + 2 = (k0 + j + 2) + 1 := by omega
        rw [h1]; unfold aSeq; rw [pow_succ', Nat.factorial_succ]
        have hf1 : ((k0 + j + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hf2 : (((k0 + j + 2).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast; field_simp [hf1, hf2]; ring
      rw [hstep, norm_mul, norm_div, norm_neg, Complex.norm_natCast]
      have hrat : ‖z‖ / ((k0 + j + 3 : ℕ) : ℝ) ≤ 2 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      calc ‖z‖ / ((k0 + j + 3 : ℕ) : ℝ) * ‖aSeq (-z) (k0 + j + 2)‖
          ≤ (2 / 3 : ℝ) * ‖aSeq (-z) (k0 + j + 2)‖ := mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
        _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ j * ‖aSeq (-z) (k0 + 2)‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 / 3 : ℝ) ^ (j + 1) * ‖aSeq (-z) (k0 + 2)‖ := by rw [pow_succ']; ring
  have hsum_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, ‖aSeq (-z) (k0 + j + 2)‖ ≤
      3 * ‖aSeq (-z) (k0 + 2)‖ := fun n => by
    have h1 : ∑ j ∈ Finset.range n, ‖aSeq (-z) (k0 + j + 2)‖ ≤
        (∑ j ∈ Finset.range n, (2 / 3 : ℝ) ^ j) * ‖aSeq (-z) (k0 + 2)‖ := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => ha_dec j
    have hgeo : ∑ j ∈ Finset.range n, (2 / 3 : ℝ) ^ j ≤ 3 := by
      have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      calc ∑ j ∈ Finset.range n, (2 / 3 : ℝ) ^ j
          ≤ ∑' j : ℕ, (2 / 3 : ℝ) ^ j := hs.sum_le_tsum _ (fun _ _ => by positivity)
        _ = (1 - 2 / 3 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
        _ = 3 := by norm_num
    calc ∑ j ∈ Finset.range n, ‖aSeq (-z) (k0 + j + 2)‖
        ≤ (∑ j ∈ Finset.range n, (2 / 3 : ℝ) ^ j) * ‖aSeq (-z) (k0 + 2)‖ := h1
      _ ≤ 3 * ‖aSeq (-z) (k0 + 2)‖ := mul_le_mul_of_nonneg_right hgeo (norm_nonneg _)
  -- Apply `rec_tail_norm_le` to the shifted sequence `n ↦ Y (k0 + n)`
  set Ys : ℕ → ℂ := fun n => Y (k0 + n)
  set as : ℕ → ℂ := fun n => aSeq (-z) (k0 + n)
  have hrec_s : ∀ n, Ys (n + 2) = Ys (n + 1) + as (n + 2) * Ys n := fun n => by
    dsimp only [Ys, as]
    have h1 : k0 + (n + 2) = (k0 + n) + 2 := by omega
    have h2 : k0 + (n + 1) = (k0 + n) + 1 := by omega
    rw [h1, h2]; exact hrec (k0 + n)
  have hS_s : ∀ n, ∑ j ∈ Finset.range n, ‖as (j + 2)‖ ≤ 3 * ‖aSeq (-z) (k0 + 2)‖ := fun n => by
    dsimp only [as]
    have heq : ∑ j ∈ Finset.range n, ‖aSeq (-z) (k0 + (j + 2))‖ =
        ∑ j ∈ Finset.range n, ‖aSeq (-z) (k0 + j + 2)‖ :=
      Finset.sum_congr rfl fun j _ => congrArg (fun m => ‖aSeq (-z) m‖) (Nat.add_assoc k0 j 2).symm
    rw [heq]; exact hsum_le n
  have htail : ∀ k : ℕ, ‖Y (k0 + k + 1) - Y (k0 + 1)‖ ≤
      max ‖Y (k0 + 1)‖ ‖Y k0‖ * Real.exp (3 * ‖aSeq (-z) (k0 + 2)‖) * (3 * ‖aSeq (-z) (k0 + 2)‖) := by
    intro k
    have ht := rec_tail_norm_le hrec_s hS_s 0 k
    simp only [zero_add, Ys, as, add_zero] at ht
    have h1 : k0 + (k + 1) = k0 + k + 1 := by omega
    rw [h1] at ht
    exact le_trans ht (mul_le_mul_of_nonneg_left (hS_s k) (by positivity))
  have htend : Tendsto (fun k : ℕ => ‖Y (k0 + k + 1) - Y (k0 + 1)‖) atTop
      (𝓝 ‖Ylim - Y (k0 + 1)‖) := by
    have hshift : Tendsto (fun k : ℕ => Y (k0 + k + 1)) atTop (𝓝 Ylim) :=
      hlim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    exact (continuous_norm.tendsto _).comp (hshift.sub tendsto_const_nhds)
  exact le_of_tendsto htend (Eventually.of_forall htail)

/-- Uniform bounds on `UInf θ` and `VInf θ` for `|θ.re| ≤ 2, |θ.im| ≤ 3 / 4`. -/
lemma norm_UInf_VInf_bounds {θ : ℂ} (hre : |θ.re| ≤ 2) (him : |θ.im| ≤ 3 / 4) :
    (1 / 9 : ℝ) ≤ ‖UInf θ‖ ∧ ‖UInf θ‖ ≤ 100 ∧ ‖VInf θ‖ ≤ 1500 := by
  have him1 : |θ.im| ≤ 1 := by linarith
  have hq_ge := one_half_le_norm_qPochInf
  have hq_le : ‖qPochInf‖ ≤ 3 :=
    le_of_tendsto ((continuous_norm.tendsto _).comp tendsto_qPoch) (Eventually.of_forall norm_qPoch_le)
  have hD_ge : 1 ≤ ‖thetaD θ‖ := norm_thetaD_ge_one him1
  have hD_le : ‖thetaD θ‖ ≤ 4 := by
    rw [thetaD_eq_sqrt_pi_mul_one_add_deltaD, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsp : Real.sqrt Real.pi ≤ 2 := by
      calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_lt_four.le
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hd : ‖deltaD θ‖ ≤ 1 := by
      have hterm := deltaD_term_norm_le (B := 1) zero_le_one him1
      have hle : ∀ k : ℕ, 2 * Real.exp (-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * 1) ≤
          (1 / 2 : ℝ) ^ (k + 1) := by
        intro k
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [hpi]
        have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hk1]
        have harg : -Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * 1 ≤
            -2 * ((k + 1 : ℕ) : ℝ) := by nlinarith only [hk1, hpi4, hpi2, hk2]
        have h2 : Real.exp (-2 * ((k + 1 : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) ^ (k + 1) := by
          have h1 : Real.exp (-2 * ((k + 1 : ℕ) : ℝ)) = Real.exp (-2) ^ (k + 1) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [h1]; apply pow_le_pow_left₀ (Real.exp_pos _).le
          have he2 : (4 : ℝ) ≤ Real.exp 2 := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]; linarith
        have hpow : 2 * (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
          have h1 : (1 / 4 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [← mul_pow]; norm_num
          rw [h1]
          have h2' : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
            rw [pow_succ]; nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
        linarith [Real.exp_le_exp.mpr harg]
      have hs_g : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (fun a b h => by omega)
      have hsum1 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
        calc ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
              rw [← tsum_mul_left]; refine tsum_congr fun k => by rw [pow_succ']
          _ = (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ = 1 := by norm_num
      unfold deltaD
      have hs_n : Summable (fun k : ℕ => ‖2 * (-1 : ℂ) ^ (k + 1) *
          Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
          Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm ((summable_exp_neg_pi_sq_quad 1).mul_left 2)
      calc ‖∑' k : ℕ, 2 * (-1 : ℂ) ^ (k + 1) *
              Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
              Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖
          ≤ ∑' k : ℕ, ‖2 * (-1 : ℂ) ^ (k + 1) *
              Complex.exp (-((Real.pi : ℂ) ^ 2) * ((k + 1 : ℕ) : ℂ) ^ 2) *
              Complex.cos ((Real.pi : ℂ) * ((k + 1 : ℕ) : ℂ) * θ)‖ := norm_tsum_le_tsum_norm hs_n
        _ ≤ ∑' k : ℕ, 2 * Real.exp (-Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + Real.pi * ((k + 1 : ℕ) : ℝ) * 1) :=
            hs_n.tsum_le_tsum hterm ((summable_exp_neg_pi_sq_quad 1).mul_left 2)
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := ((summable_exp_neg_pi_sq_quad 1).mul_left 2).tsum_le_tsum hle hs_g
        _ = 1 := hsum1
    have h1d : ‖(1 : ℂ) + deltaD θ‖ ≤ 2 := by
      calc ‖(1 : ℂ) + deltaD θ‖ ≤ ‖(1 : ℂ)‖ + ‖deltaD θ‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    nlinarith [Real.sqrt_nonneg Real.pi]
  have hre_sq : ((1 - θ) ^ 2 / 4).re = ((1 - θ.re) ^ 2 - θ.im ^ 2) / 4 := by
    simp only [div_ofNat_re, sq, Complex.mul_re, sub_re, sub_im, one_re, one_im]; ring
  have hre_lo : (-1 : ℝ) ≤ ((1 - θ) ^ 2 / 4).re := by
    rw [hre_sq]
    have him_sq : θ.im ^ 2 ≤ 1 := by nlinarith [(abs_le.mp him1).1, (abs_le.mp him1).2]
    nlinarith [sq_nonneg (1 - θ.re)]
  have hre_hi : ((1 - θ) ^ 2 / 4).re ≤ 9 / 4 := by
    rw [hre_sq]
    have h1 : (1 - θ.re) ^ 2 ≤ 9 := by nlinarith [(abs_le.mp hre).1, (abs_le.mp hre).2]
    nlinarith [sq_nonneg θ.im]
  have hexp_ge : (1 / 3 : ℝ) ≤ ‖Complex.exp ((1 - θ) ^ 2 / 4)‖ := by
    rw [Complex.norm_exp]
    have he : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    exact le_trans he (Real.exp_le_exp.mpr hre_lo)
  have hexp_le : ‖Complex.exp ((1 - θ) ^ 2 / 4)‖ ≤ 10 := by
    rw [Complex.norm_exp]
    have he3 : Real.exp (9 / 4 : ℝ) ≤ 10 := by
      have he9 : Real.exp 9 ≤ 10 ^ 4 := by
        have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (272 / 100 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 9
          _ ≤ 10 ^ 4 := by norm_num
      have hpow4 : (Real.exp (9 / 4 : ℝ)) ^ 4 ≤ 10 ^ 4 := by
        rw [← Real.exp_nat_mul]
        have hmul : (4 : ℕ) * (9 / 4 : ℝ) = 9 := by norm_num
        rw [hmul]; exact he9
      by_contra hlt
      have h10 : (10 : ℝ) < Real.exp (9 / 4 : ℝ) := not_le.mp hlt
      have h4 := pow_lt_pow_left₀ h10 (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : 4 ≠ 0)
      linarith
    exact le_trans (Real.exp_le_exp.mpr hre_hi) he3
  have hN_le : ‖thetaN θ‖ ≤ 10 := by
    rw [thetaN_eq_factor_mul_cos_add_deltaN]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    have hsp : Real.sqrt Real.pi ≤ 2 := by
      calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_lt_four.le
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcos_le : ‖Complex.cos ((Real.pi : ℂ) / 2 * θ)‖ ≤ 5 := by
      have h1 := norm_cos_le_exp_abs_im ((Real.pi : ℂ) / 2 * θ)
      have him_arg2 : |((Real.pi : ℂ) / 2 * θ).im| ≤ 3 / 2 := by
        have hc : (Real.pi : ℂ) / 2 * θ = ((Real.pi / 2 : ℝ) : ℂ) * θ := by push_cast; rfl
        rw [hc, Complex.im_ofReal_mul, abs_mul, abs_of_pos (by positivity)]
        have hpi : Real.pi < 4 := Real.pi_lt_four
        nlinarith [abs_nonneg θ.im]
      have he15 : Real.exp (3 / 2 : ℝ) ≤ 5 := by
        have he3 : Real.exp 3 ≤ 25 := by
          have he1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
          calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (28 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 3
            _ ≤ 25 := by norm_num
        have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (3 / 2 : ℝ)]
      exact le_trans h1 (le_trans (Real.exp_le_exp.mpr him_arg2) he15)
    have hdelN : ‖deltaN θ‖ ≤ 1 := by
      have hterm := deltaN_term_norm_le (B := 1) zero_le_one him1
      have hle : ∀ k : ℕ, Real.exp (-Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
          (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        intro k
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [hpi3]
        have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hk1]
        have harg : -Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
            (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * 1 ≤ -((k + 1 : ℕ) : ℝ) := by
          nlinarith only [hk1, hpi4, hpi2, hk2]
        have h1 : Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
          simpa using rexp_neg_nat_le (k + 1)
        exact le_trans (Real.exp_le_exp.mpr harg) h1
      have hs_g : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (fun a b h => by omega)
      have hsum1 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
        calc ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
              rw [← tsum_mul_left]; refine tsum_congr fun k => by rw [pow_succ']
          _ = (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ = 1 := by norm_num
      unfold deltaN
      have hs_n : Summable (fun k : ℕ => ‖Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ))) *
          Complex.cos ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (summable_exp_neg_pi_sq_N 1)
      calc ‖∑' k : ℕ, Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ))) *
              Complex.cos ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)‖
          ≤ ∑' k : ℕ, ‖Complex.exp (-((Real.pi : ℂ) ^ 2) * (((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ))) *
              Complex.cos ((((k + 1 : ℕ) : ℂ) + 1 / 2) * (Real.pi : ℂ) * θ)‖ :=
            norm_tsum_le_tsum_norm hs_n
        _ ≤ ∑' k : ℕ, Real.exp (-Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
              (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi * 1) :=
            hs_n.tsum_le_tsum hterm (summable_exp_neg_pi_sq_N 1)
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
            (summable_exp_neg_pi_sq_N 1).tsum_le_tsum hle hs_g
        _ = 1 := hsum1
    have hsum_cos : ‖Complex.cos ((Real.pi : ℂ) / 2 * θ) + deltaN θ‖ ≤ 6 :=
      le_trans (norm_add_le _ _) (by linarith)
    have hexp_pi4 : Real.exp (-((Real.pi : ℂ) ^ 2) / 4).re ≤ 1 / 4 := by
      have : (-((Real.pi : ℂ) ^ 2) / 4).re = -(Real.pi ^ 2 / 4) := by
        have hc : -((Real.pi : ℂ) ^ 2) / 4 = ((-(Real.pi ^ 2 / 4) : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.ofReal_re]
      rw [this]
      have harg : -(Real.pi ^ 2 / 4) ≤ -2 := by nlinarith [Real.pi_gt_three]
      have he2 : Real.exp (-2) ≤ 1 / 4 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he2_ge : (4 : ℝ) ≤ Real.exp 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
        linarith
      exact le_trans (Real.exp_le_exp.mpr harg) he2
    have h1 : 2 * Real.sqrt Real.pi * Real.exp (-((Real.pi : ℂ) ^ 2) / 4).re ≤ 1 := by
      have h2 : 2 * Real.sqrt Real.pi ≤ 4 := by linarith
      exact le_trans (mul_le_mul h2 hexp_pi4 (Real.exp_pos _).le (by norm_num)) (by norm_num)
    calc 2 * Real.sqrt Real.pi * Real.exp (-((Real.pi : ℂ) ^ 2) / 4).re *
            ‖Complex.cos ((Real.pi : ℂ) / 2 * θ) + deltaN θ‖
        ≤ 1 * 6 := mul_le_mul h1 hsum_cos (norm_nonneg _) zero_le_one
      _ ≤ 10 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold UInf
    rw [norm_mul, norm_mul, norm_div, norm_one]
    have hqinv : (1 / 3 : ℝ) ≤ 1 / ‖qPochInf‖ := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have h1 : (1 / 9 : ℝ) ≤ (1 / ‖qPochInf‖) * ‖Complex.exp ((1 - θ) ^ 2 / 4)‖ := by
      calc (1 / 9 : ℝ) = (1 / 3) * (1 / 3) := by norm_num
        _ ≤ (1 / ‖qPochInf‖) * ‖Complex.exp ((1 - θ) ^ 2 / 4)‖ :=
            mul_le_mul hqinv hexp_ge (by norm_num) (by positivity)
    calc (1 / 9 : ℝ) = (1 / 9) * 1 := by ring
      _ ≤ ((1 / ‖qPochInf‖) * ‖Complex.exp ((1 - θ) ^ 2 / 4)‖) * ‖thetaD θ‖ :=
          mul_le_mul h1 hD_ge zero_le_one (by positivity)
  · unfold UInf
    rw [norm_mul, norm_mul, norm_div, norm_one]
    have hqinv : 1 / ‖qPochInf‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : (1 / ‖qPochInf‖) * ‖Complex.exp ((1 - θ) ^ 2 / 4)‖ ≤ 20 :=
      le_trans (mul_le_mul hqinv hexp_le (norm_nonneg _) (by norm_num)) (by norm_num)
    calc (1 / ‖qPochInf‖) * ‖Complex.exp ((1 - θ) ^ 2 / 4)‖ * ‖thetaD θ‖
        ≤ 20 * 4 := mul_le_mul h1 hD_le (norm_nonneg _) (by norm_num)
      _ ≤ 100 := by norm_num
  · unfold VInf
    rw [norm_mul, norm_mul, norm_neg, norm_div, norm_one]
    have hqinv : 1 / ‖qPochInf‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hexpV : ‖Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2)‖ ≤ 60 := by
      rw [Complex.norm_exp]
      have hreV : ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2).re ≤ 4 := by
        have h1 : ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2).re = ((1 - θ) ^ 2 / 4).re + 3 / 4 - θ.re / 2 := by
          simp [add_re, sub_re, div_ofNat_re]
        rw [h1, hre_sq]
        have h2 : (1 - θ.re) ^ 2 - 2 * θ.re ≤ 13 := by
          nlinarith [(abs_le.mp hre).1, (abs_le.mp hre).2]
        nlinarith [sq_nonneg θ.im]
      have he4 : Real.exp 4 ≤ 60 := by
        have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 4
          _ ≤ 60 := by norm_num
      exact le_trans (Real.exp_le_exp.mpr hreV) he4
    have h1 : (1 / ‖qPochInf‖) * ‖Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2)‖ ≤ 120 :=
      le_trans (mul_le_mul hqinv hexpV (norm_nonneg _) (by norm_num)) (by norm_num)
    calc (1 / ‖qPochInf‖) * ‖Complex.exp ((1 - θ) ^ 2 / 4 + 3 / 4 - θ / 2)‖ * ‖thetaN θ‖
        ≤ 120 * 10 := mul_le_mul h1 hN_le (norm_nonneg _) (by norm_num)
      _ ≤ 1500 := by norm_num

lemma aSeq_window_tendsto_finset (S : Finset ℤ) :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ∀ n ∈ S, 0 ≤ 2 * (m0 z : ℤ) + n ∧
        ‖aSeq (-z) (2 * (m0 z : ℤ) + n).toNat - bUniv (θAct z) n‖ < ε := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε _; exact ⟨100, le_rfl, fun _ _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a S _ ih =>
    intro ε hε
    obtain ⟨X1, hX1, h1⟩ := aSeq_window_tendsto a ε hε
    obtain ⟨X2, hX2, h2⟩ := ih ε hε
    refine ⟨max X1 X2, le_trans hX1 (le_max_left _ _), fun z hz hy n hn => ?_⟩
    rcases Finset.mem_insert.mp hn with rfl | hnS
    · exact h1 z (le_trans (le_max_left _ _) hz) hy
    · exact h2 z (le_trans (le_max_right _ _) hz) hy n hnS

set_option maxHeartbeats 400000 in
/-- Uniform strip asymptotics for the rescaled entire limits `PFun (-z) / A_{2 m_0}` and
`WFun (-z) / (μ(z) A_{2 m_0})`. -/
lemma strip_asymptotic_PW :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ‖PFun (-z) / ASeq z (2 * m0 z) - UInf (θAct z)‖ < ε ∧
      ‖WFun (-z) / (muC z * ASeq z (2 * m0 z)) -
        ((-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2)) * VInf (θAct z)‖ < ε := by
  intro ε hε
  set ε1 : ℝ := min 1 ε
  have hε1 : 0 < ε1 := by positivity
  -- 1. Choose `L` large enough for Stage A, Cramer left-matching, universal right limit, and Stage C tail
  set εA : ℝ := min (1 / 2) (ε1 / (128 * 1501))
  obtain ⟨LA, hLA_ge10, hStageA⟩ := stage_A_PW εA (by positivity)
  obtain ⟨Luniv, hUniv⟩ := universal_right_tendsto_uniform (min 1 (ε1 / 64)) (by positivity)
  set tailTol : ℝ := min 1 (ε1 / (75000))
  obtain ⟨Lexp1, hLexp1⟩ := exists_nat_gt (Real.log (10000 * 32 * 1501 / ε1) + 1)
  obtain ⟨Lexp2, hLexp2⟩ := exists_nat_gt (Real.log (6 / tailTol) + 1)
  set L : ℕ := max (max LA Luniv) (max Lexp1 Lexp2)
  have hL_ge10 : 10 ≤ L := le_trans hLA_ge10 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hL_LA : LA ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL_univ : Luniv ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL_cram : 10000 * Real.exp (-(L : ℝ)) < ε1 / (32 * 1501) := by
    have hgt : Real.log (10000 * 32 * 1501 / ε1) < (L : ℝ) := by
      have : (Lexp1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hexp : Real.exp (-(L : ℝ)) < ε1 / (10000 * 32 * 1501) := by
      calc Real.exp (-(L : ℝ)) < Real.exp (-Real.log (10000 * 32 * 1501 / ε1)) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ = (10000 * 32 * 1501 / ε1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε1 / (10000 * 32 * 1501) := by field_simp
    calc 10000 * Real.exp (-(L : ℝ)) < 10000 * (ε1 / (10000 * 32 * 1501)) := by linarith
      _ = ε1 / (32 * 1501) := by ring
  have hL_tail : Real.exp (-(2 * (L : ℝ))) < tailTol / 6 := by
    have hgt : Real.log (6 / tailTol) < 2 * (L : ℝ) := by
      have : (Lexp2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
      have h0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith
    calc Real.exp (-(2 * (L : ℝ))) < Real.exp (-Real.log (6 / tailTol)) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = (6 / tailTol)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = tailTol / 6 := by field_simp
  -- 2. Now with `L` FIXED, choose `X0` for Stage A, Stage B (coefficients & A-ratios), and Stage C (`a_{2m0 + 2L + 2}`)
  obtain ⟨XA, hXA, hA⟩ := hStageA L hL_LA
  set BL : ℝ := Real.exp (2 + 2 * (L : ℝ))
  set ML : ℝ := 8 * Real.exp ((L : ℝ) ^ 2 + 4 * (L : ℝ))
  have hBL_pos : 0 < BL := Real.exp_pos _
  have hML_pos : 0 < ML := by dsimp only [ML]; positivity
  have hpow_pos : 0 < (2 + BL) ^ (4 * L + 1) := pow_pos (by linarith) _
  set δ0 : ℝ := (ε1 / 8) / (2 + BL) ^ (4 * L + 1)
  set δc : ℝ := min 1 ((ε1 / 8) / ((2 + BL) ^ (4 * L + 1) * (ML + 1)))
  have hδ0_pos : 0 < δ0 := by positivity
  have hδc_pos : 0 < δc := by positivity
  set winSet : Finset ℤ := (Finset.range (4 * L + 3)).image (fun j : ℕ => (j : ℤ) - 2 * (L : ℤ))
  obtain ⟨Xwin, hXwin, hwin⟩ := aSeq_window_tendsto_finset winSet (min δc (tailTol / 6)) (by positivity)
  obtain ⟨Xev, hXev, hev⟩ := ASeq_ratio_even_tendsto L (δ0 / 2) (by positivity)
  obtain ⟨Xod, hXod, hod⟩ := ASeq_ratio_odd_tendsto L (δ0 / 2) (by positivity)
  set X0 : ℝ := max (max XA Xwin) (max Xev Xod)
  refine ⟨X0, le_trans hXA (le_trans (le_max_left _ _) (le_max_left _ _)), fun z hz hy => ?_⟩
  have hxA : XA ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hxWin : Xwin ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hxEv : Xev ≤ z.re := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hxOd : Xod ≤ z.re := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  have hx100 : 100 ≤ z.re := le_trans hXA hxA
  have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
  have hθ := θAct_bounds hx100 hy
  have hθ_re3 : |(θAct z).re| ≤ 3 := by linarith [hθ.1]
  have hθ_im1 : |(θAct z).im| ≤ 1 := by linarith [hθ.2]
  have hUV_bd := norm_UInf_VInf_bounds hθ.1 hθ.2
  obtain ⟨hLm0, huP_err, hvP_err, huW_err, hvW_err⟩ := hA z hxA hy
  have hev_z := (hev z hxEv hy).2
  have hod_z := (hod z hxOd hy).2
  set σ : ℂ := (-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2)
  have hσ_le : ‖σ‖ ≤ 4 := by
    dsimp only [σ]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
    have hre : (θAct z / 2).re ≤ 1 := by rw [div_ofNat_re]; linarith [(abs_le.mp hθ.1).2]
    exact le_trans (Real.exp_le_exp.mpr hre) (by linarith [Real.exp_one_lt_d9])
  -- Helper for universal right values at `2L` and `2L + 1`
  have huniv_z := hUniv L hL_univ (θAct z) hθ_re3 hθ_im1
  have hU2L_bd : ‖UUniv (θAct z) (2 * (L : ℤ))‖ ≤ 101 := by
    have h1 := lt_of_lt_of_le huniv_z.1 (min_le_left _ _)
    have htri : ‖UUniv (θAct z) (2 * (L : ℤ))‖ ≤ ‖UUniv (θAct z) (2 * (L : ℤ)) - UInf (θAct z)‖ + ‖UInf (θAct z)‖ := by
      simpa [sub_add_cancel] using norm_add_le (UUniv (θAct z) (2 * (L : ℤ)) - UInf (θAct z)) (UInf (θAct z))
    linarith [hUV_bd.2.1]
  have hV2L_bd : ‖VUniv (θAct z) (2 * (L : ℤ))‖ ≤ 1501 := by
    have h1 := lt_of_lt_of_le huniv_z.2.1 (min_le_left _ _)
    have htri : ‖VUniv (θAct z) (2 * (L : ℤ))‖ ≤ ‖VUniv (θAct z) (2 * (L : ℤ)) - VInf (θAct z)‖ + ‖VInf (θAct z)‖ := by
      simpa [sub_add_cancel] using norm_add_le (VUniv (θAct z) (2 * (L : ℤ)) - VInf (θAct z)) (VInf (θAct z))
    linarith [hUV_bd.2.2]
  have hU2L1_bd : ‖UUniv (θAct z) (2 * (L : ℤ) + 1)‖ ≤ 101 := by
    have h1 := lt_of_lt_of_le huniv_z.2.2.1 (min_le_left _ _)
    have htri : ‖UUniv (θAct z) (2 * (L : ℤ) + 1)‖ ≤
        ‖UUniv (θAct z) (2 * (L : ℤ) + 1) - UInf (θAct z)‖ + ‖UInf (θAct z)‖ := by
      simpa [sub_add_cancel] using norm_add_le (UUniv (θAct z) (2 * (L : ℤ) + 1) - UInf (θAct z)) (UInf (θAct z))
    linarith [hUV_bd.2.1]
  have hV2L1_bd : ‖VUniv (θAct z) (2 * (L : ℤ) + 1)‖ ≤ 1501 := by
    have h1 := lt_of_lt_of_le huniv_z.2.2.2 (min_le_left _ _)
    have htri : ‖VUniv (θAct z) (2 * (L : ℤ) + 1)‖ ≤
        ‖VUniv (θAct z) (2 * (L : ℤ) + 1) - VInf (θAct z)‖ + ‖VInf (θAct z)‖ := by
      simpa [sub_add_cancel] using norm_add_le (VUniv (θAct z) (2 * (L : ℤ) + 1) - VInf (θAct z)) (VInf (θAct z))
    linarith [hUV_bd.2.2]
  -- Bounds on `BUnivEven (θAct z) (-L)` and `BUnivOdd (θAct z) (-L)`
  have hBe_le : ‖BUnivEven (θAct z) (-(L : ℤ))‖ ≤ Real.exp ((L : ℝ) ^ 2 + 4 * (L : ℝ)) := by
    unfold BUnivEven; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have hre_e : (((-(L : ℤ) : ℤ) : ℂ) * θAct z - ((-(L : ℤ) : ℤ) : ℂ) * (((-(L : ℤ) : ℤ) : ℂ) + 1)).re =
        -(L : ℝ) * (θAct z).re - (L : ℝ) ^ 2 + (L : ℝ) := by
      have h1 : (((-(L : ℤ) : ℤ) : ℂ) * θAct z - ((-(L : ℤ) : ℤ) : ℂ) * (((-(L : ℤ) : ℤ) : ℂ) + 1)) =
          ((-(L : ℝ) : ℝ) : ℂ) * θAct z + (((-(L : ℝ) ^ 2 + (L : ℝ) : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
    rw [hre_e]
    have h1 : -(L : ℝ) * (θAct z).re ≤ 2 * (L : ℝ) := by nlinarith only [(abs_le.mp hθ.1).1, Nat.cast_nonneg (α := ℝ) L]
    nlinarith only [h1, sq_nonneg (L : ℝ), Nat.cast_nonneg (α := ℝ) L]
  have hBo_le : ‖BUnivOdd (θAct z) (-(L : ℤ))‖ ≤ Real.exp ((L : ℝ) ^ 2 + 4 * (L : ℝ)) := by
    unfold BUnivOdd; rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_e : (((-(L : ℤ) : ℤ) : ℂ) * θAct z - ((-(L : ℤ) : ℤ) : ℂ) * (((-(L : ℤ) : ℤ) : ℂ) + 2)).re =
        -(L : ℝ) * (θAct z).re - (L : ℝ) ^ 2 + 2 * (L : ℝ) := by
      have h1 : (((-(L : ℤ) : ℤ) : ℂ) * θAct z - ((-(L : ℤ) : ℤ) : ℂ) * (((-(L : ℤ) : ℤ) : ℂ) + 2)) =
          ((-(L : ℝ) : ℝ) : ℂ) * θAct z + (((-(L : ℝ) ^ 2 + 2 * (L : ℝ) : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
    rw [hre_e]
    have h1 : -(L : ℝ) * (θAct z).re ≤ 2 * (L : ℝ) := by nlinarith only [(abs_le.mp hθ.1).1, Nat.cast_nonneg (α := ℝ) L]
    nlinarith only [h1, sq_nonneg (L : ℝ)]
  -- Shifted window sequences
  set kBase : ℕ := 2 * (m0 z - L)
  set cAct : ℕ → ℂ := fun j => aSeq (-z) (kBase + j)
  set cUni : ℕ → ℂ := fun j => bUniv (θAct z) ((j : ℤ) - 2 * (L : ℤ))
  have hcUni_le : ∀ j ≤ 4 * L + 1, ‖cUni j‖ ≤ BL := fun j hj => by
    dsimp only [cUni, bUniv, BL]
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_e : (θAct z - (((j : ℤ) - 2 * (L : ℤ) : ℤ) : ℂ)).re = (θAct z).re - (j : ℝ) + 2 * (L : ℝ) := by
      simp only [sub_re, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
        Complex.natCast_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im,
        mul_zero, sub_zero]
      ring
    rw [hre_e]; linarith [(abs_le.mp hθ.1).2, Nat.cast_nonneg (α := ℝ) j]
  have hto_shift : ∀ a b c : ℕ, b ≤ a → (2 * (a : ℤ) + ((c : ℤ) - 2 * (b : ℤ))).toNat = 2 * (a - b) + c :=
    fun a b c h => by omega
  have hc_diff : ∀ j ≤ 4 * L + 1, ‖cAct j - cUni j‖ ≤ δc := fun j hj => by
    have hmem : ((j : ℤ) - 2 * (L : ℤ)) ∈ winSet :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
    have hw := (hwin z hxWin hy _ hmem).2
    have hto : (2 * (m0 z : ℤ) + ((j : ℤ) - 2 * (L : ℤ))).toNat = kBase + j :=
      hto_shift (m0 z) L j (by omega)
    rw [hto] at hw
    exact le_of_lt (lt_of_lt_of_le hw (min_le_left _ _))
  -- Tail coefficient bound `3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖ < tailTol`
  have htail_a : 3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖ < tailTol := by
    have hmem : (((4 * L + 2 : ℕ) : ℤ) - 2 * (L : ℤ)) ∈ winSet :=
      Finset.mem_image.mpr ⟨4 * L + 2, Finset.mem_range.mpr (by omega), rfl⟩
    have hw := (hwin z hxWin hy _ hmem).2
    have hidx1 : (2 * (m0 z : ℤ) + (((4 * L + 2 : ℕ) : ℤ) - 2 * (L : ℤ))).toNat = 2 * m0 z + 2 * L + 2 := by
      have h1 := hto_shift (m0 z) L (4 * L + 2) (by omega)
      have h2 : 2 * (m0 z - L) + (4 * L + 2) = 2 * m0 z + 2 * L + 2 := by
        have : L ≤ m0 z := by omega
        omega
      rw [h1, h2]
    have hidx2 : (((4 * L + 2 : ℕ) : ℤ) - 2 * (L : ℤ)) = 2 * (L : ℤ) + 2 := by push_cast; ring
    rw [hidx1, hidx2] at hw
    have hw2 : ‖aSeq (-z) (2 * m0 z + 2 * L + 2) - bUniv (θAct z) (2 * (L : ℤ) + 2)‖ < tailTol / 6 :=
      lt_of_lt_of_le hw (min_le_right _ _)
    have hb_le : ‖bUniv (θAct z) (2 * (L : ℤ) + 2)‖ ≤ Real.exp (-(2 * (L : ℝ))) := by
      unfold bUniv
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre_e : (θAct z - ((2 * (L : ℤ) + 2 : ℤ) : ℂ)).re = (θAct z).re - (2 * (L : ℝ) + 2) := by
        simp only [sub_re, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
          Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
          Complex.natCast_im, mul_zero, sub_zero]
      rw [hre_e]; linarith [(abs_le.mp hθ.1).2]
    have htri : ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖ ≤
        ‖aSeq (-z) (2 * m0 z + 2 * L + 2) - bUniv (θAct z) (2 * (L : ℤ) + 2)‖ +
        ‖bUniv (θAct z) (2 * (L : ℤ) + 2)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (aSeq (-z) (2 * m0 z + 2 * L + 2) - bUniv (θAct z) (2 * (L : ℤ) + 2))
        (bUniv (θAct z) (2 * (L : ℤ) + 2))
    linarith
  -- Master helper for any normalized solution `Y` (used for both `P` and `W / μ`)
  have hmaster : ∀ (Y : ℕ → ℂ) (Ylim : ℂ) (aTgt bTgt : ℂ),
      (∀ k, Y (k + 2) = Y (k + 1) + aSeq (-z) (k + 2) * Y k) →
      Tendsto Y atTop (𝓝 Ylim) →
      ‖Y (2 * (m0 z - L)) / ASeq z (2 * (m0 z - L)) - aTgt‖ < εA →
      ‖muC z * Y (2 * (m0 z - L) + 1) / ASeq z (2 * (m0 z - L) + 1) - bTgt‖ < εA →
      ‖aTgt‖ ≤ 1 → ‖bTgt‖ ≤ 1 →
      ‖Ylim / ASeq z (2 * m0 z) - (aTgt * UInf (θAct z) + (σ * bTgt) * VInf (θAct z))‖ < ε1 := by
    intro Y Ylim aTgt bTgt hYrec hYlim ha_err hb_err haT hbT
    set uM : ℂ := Y (2 * (m0 z - L)) / ASeq z (2 * (m0 z - L))
    set vM : ℂ := muC z * Y (2 * (m0 z - L) + 1) / ASeq z (2 * (m0 z - L) + 1)
    have huM_le : ‖uM‖ ≤ 2 := by
      have h1 : ‖uM - aTgt‖ < 1 / 2 := lt_of_lt_of_le ha_err (min_le_left _ _)
      have htri : ‖uM‖ ≤ ‖uM - aTgt‖ + ‖aTgt‖ := by simpa [sub_add_cancel] using norm_add_le (uM - aTgt) aTgt
      linarith
    have hvM_le : ‖vM‖ ≤ 2 := by
      have h1 : ‖vM - bTgt‖ < 1 / 2 := lt_of_lt_of_le hb_err (min_le_left _ _)
      have htri : ‖vM‖ ≤ ‖vM - bTgt‖ + ‖bTgt‖ := by simpa [sub_add_cancel] using norm_add_le (vM - bTgt) bTgt
      linarith
    obtain ⟨α, β, hα_eq, hβ_eq, hα_diff, hβ_diff⟩ :=
      cramer_match_left hθ_re3 hL_ge10 uM (σ * vM)
    have hu_sv_le : ‖uM‖ + ‖σ * vM‖ ≤ 10 := by
      rw [norm_mul]
      have : ‖σ‖ * ‖vM‖ ≤ 4 * 2 := mul_le_mul hσ_le hvM_le (norm_nonneg _) (by norm_num)
      linarith
    have hα_tgt : ‖α - aTgt‖ < ε1 / (16 * 101) := by
      have h1 : ‖α - uM‖ < ε1 / (32 * 1501) := by
        calc ‖α - uM‖ ≤ 1000 * Real.exp (-(L : ℝ)) * (‖uM‖ + ‖σ * vM‖) := hα_diff
          _ ≤ 1000 * Real.exp (-(L : ℝ)) * 10 := mul_le_mul_of_nonneg_left hu_sv_le (by positivity)
          _ = 10000 * Real.exp (-(L : ℝ)) := by ring
          _ < ε1 / (32 * 1501) := hL_cram
      have h2 : ‖uM - aTgt‖ < ε1 / (128 * 1501) := lt_of_lt_of_le ha_err (min_le_right _ _)
      have htri : ‖α - aTgt‖ ≤ ‖α - uM‖ + ‖uM - aTgt‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (α - uM) (uM - aTgt)
      linarith
    have hβ_tgt : ‖β - σ * bTgt‖ < ε1 / (16 * 1501) := by
      have h1 : ‖β - σ * vM‖ < ε1 / (32 * 1501) := by
        calc ‖β - σ * vM‖ ≤ 1000 * Real.exp (-(L : ℝ)) * (‖uM‖ + ‖σ * vM‖) := hβ_diff
          _ ≤ 1000 * Real.exp (-(L : ℝ)) * 10 := mul_le_mul_of_nonneg_left hu_sv_le (by positivity)
          _ = 10000 * Real.exp (-(L : ℝ)) := by ring
          _ < ε1 / (32 * 1501) := hL_cram
      have h2 : ‖σ * vM - σ * bTgt‖ < ε1 / (32 * 1501) := by
        rw [← mul_sub, norm_mul]
        have hvb : ‖vM - bTgt‖ < ε1 / (128 * 1501) := lt_of_lt_of_le hb_err (min_le_right _ _)
        calc ‖σ‖ * ‖vM - bTgt‖ ≤ 4 * ‖vM - bTgt‖ := mul_le_mul_of_nonneg_right hσ_le (norm_nonneg _)
          _ < 4 * (ε1 / (128 * 1501)) := by linarith
          _ = ε1 / (32 * 1501) := by ring
      have htri : ‖β - σ * bTgt‖ ≤ ‖β - σ * vM‖ + ‖σ * vM - σ * bTgt‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (β - σ * vM) (σ * vM - σ * bTgt)
      linarith
    -- Define shifted actual & universal sequences on `0 ≤ j ≤ 4*L + 1`
    set yAct : ℕ → ℂ := fun j => Y (kBase + j) / ASeq z (2 * m0 z)
    set yUni : ℕ → ℂ := fun j =>
      α * UUniv (θAct z) ((j : ℤ) - 2 * (L : ℤ)) + β * VUniv (θAct z) ((j : ℤ) - 2 * (L : ℤ))
    have hyAct_rec : ∀ j, yAct (j + 2) = yAct (j + 1) + cAct (j + 2) * yAct j := fun j => by
      dsimp only [yAct, cAct]
      have h1 : kBase + (j + 2) = (kBase + j) + 2 := by omega
      have h2 : kBase + (j + 1) = (kBase + j) + 1 := by omega
      rw [h1, h2, hYrec (kBase + j)]; ring
    have hyUni_rec : ∀ j, yUni (j + 2) = yUni (j + 1) + cUni (j + 2) * yUni j := fun j => by
      dsimp only [yUni, cUni]
      set n : ℤ := ((j + 2 : ℕ) : ℤ) - 2 * (L : ℤ)
      have hn1 : n - 1 = ((j + 1 : ℕ) : ℤ) - 2 * (L : ℤ) := by dsimp only [n]; push_cast; ring
      have hn2 : n - 2 = (j : ℤ) - 2 * (L : ℤ) := by dsimp only [n]; push_cast; ring
      have hU := UUniv_rec (θAct z) n
      have hV := VUniv_rec (θAct z) n
      rw [hn1, hn2] at hU hV
      rw [hU, hV]; ring
    have hyUni0 : yUni 0 = BUnivEven (θAct z) (-(L : ℤ)) * uM := by
      dsimp only [yUni]
      have hidx : ((0 : ℕ) : ℤ) - 2 * (L : ℤ) = 2 * (-(L : ℤ)) := by ring
      rw [hidx, UUniv_even, VUniv_even]
      calc α * (BUnivEven (θAct z) (-(L : ℤ)) * uU (θAct z) (-(L : ℤ))) +
              β * (BUnivEven (θAct z) (-(L : ℤ)) * uV (θAct z) (-(L : ℤ)))
          = BUnivEven (θAct z) (-(L : ℤ)) * (α * uU (θAct z) (-(L : ℤ)) + β * uV (θAct z) (-(L : ℤ))) := by ring
        _ = BUnivEven (θAct z) (-(L : ℤ)) * uM := by rw [hα_eq]
    have hyUni1 : yUni 1 = BUnivOdd (θAct z) (-(L : ℤ)) * (σ * vM) := by
      dsimp only [yUni]
      have hidx : ((1 : ℕ) : ℤ) - 2 * (L : ℤ) = 2 * (-(L : ℤ)) + 1 := by ring
      rw [hidx, UUniv_odd, VUniv_odd]
      calc α * (BUnivOdd (θAct z) (-(L : ℤ)) * vU (θAct z) (-(L : ℤ))) +
              β * (BUnivOdd (θAct z) (-(L : ℤ)) * vV (θAct z) (-(L : ℤ)))
          = BUnivOdd (θAct z) (-(L : ℤ)) * (α * vU (θAct z) (-(L : ℤ)) + β * vV (θAct z) (-(L : ℤ))) := by ring
        _ = BUnivOdd (θAct z) (-(L : ℤ)) * (σ * vM) := by rw [hβ_eq]
    have hyAct0 : yAct 0 = (ASeq z (2 * (m0 z - L)) / ASeq z (2 * m0 z)) * uM := by
      dsimp only [yAct, uM, kBase]; rw [add_zero]
      have hA1 : ASeq z (2 * (m0 z - L)) ≠ 0 := ASeq_ne_zero hz_ne _
      have hA2 : ASeq z (2 * m0 z) ≠ 0 := ASeq_ne_zero hz_ne _
      field_simp [hA1, hA2]
    have hyAct1 : yAct 1 = (ASeq z (2 * (m0 z - L) + 1) / (muC z * ASeq z (2 * m0 z))) * vM := by
      dsimp only [yAct, vM, kBase]
      have hA1 : ASeq z (2 * (m0 z - L) + 1) ≠ 0 := ASeq_ne_zero hz_ne _
      have hA2 : ASeq z (2 * m0 z) ≠ 0 := ASeq_ne_zero hz_ne _
      have hmu : muC z ≠ 0 := muC_ne_zero z
      field_simp [hA1, hA2, hmu]
    have hyUni0_bd : ‖yUni 0‖ ≤ ML := by
      rw [hyUni0, norm_mul]
      calc ‖BUnivEven (θAct z) (-(L : ℤ))‖ * ‖uM‖ ≤ Real.exp ((L : ℝ) ^ 2 + 4 * (L : ℝ)) * 2 :=
            mul_le_mul hBe_le huM_le (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ ML := by dsimp only [ML]; linarith [Real.exp_pos ((L : ℝ) ^ 2 + 4 * (L : ℝ))]
    have hyUni1_bd : ‖yUni 1‖ ≤ ML := by
      rw [hyUni1, norm_mul, norm_mul]
      have h1 : ‖σ‖ * ‖vM‖ ≤ 8 := by
        calc ‖σ‖ * ‖vM‖ ≤ 4 * 2 := mul_le_mul hσ_le hvM_le (norm_nonneg _) (by norm_num)
          _ = 8 := by norm_num
      calc ‖BUnivOdd (θAct z) (-(L : ℤ))‖ * (‖σ‖ * ‖vM‖) ≤ Real.exp ((L : ℝ) ^ 2 + 4 * (L : ℝ)) * 8 :=
            mul_le_mul hBo_le h1 (by positivity) (Real.exp_pos _).le
        _ = ML := by dsimp only [ML]; ring
    have hd0 : ‖yAct 0 - yUni 0‖ ≤ δ0 := by
      rw [hyAct0, hyUni0, ← sub_mul, norm_mul]
      calc ‖ASeq z (2 * (m0 z - L)) / ASeq z (2 * m0 z) - BUnivEven (θAct z) (-(L : ℤ))‖ * ‖uM‖
          ≤ (δ0 / 2) * 2 := mul_le_mul hev_z.le huM_le (norm_nonneg _) (by positivity)
        _ = δ0 := by ring
    have hd1 : ‖yAct 1 - yUni 1‖ ≤ δ0 := by
      have heq : yAct 1 - yUni 1 =
          (ASeq z (2 * (m0 z - L) + 1) / (muC z * ASeq z (2 * m0 z)) -
            σ * BUnivOdd (θAct z) (-(L : ℤ))) * vM := by
        rw [hyAct1, hyUni1]; ring
      rw [heq, norm_mul]
      calc ‖ASeq z (2 * (m0 z - L) + 1) / (muC z * ASeq z (2 * m0 z)) -
              σ * BUnivOdd (θAct z) (-(L : ℤ))‖ * ‖vM‖
          ≤ (δ0 / 2) * 2 := mul_le_mul hod_z.le hvM_le (norm_nonneg _) (by positivity)
        _ = δ0 := by ring
    have hpert := propRec_perturbation hBL_pos.le hML_pos.le hδ0_pos.le hδc_pos.le (min_le_left _ _)
      hcUni_le hc_diff hyUni0_bd hyUni1_bd hd0 hd1
    have hB_err : ∀ k ≤ 4 * L + 1, ‖yAct k - yUni k‖ ≤ ε1 / 4 := fun k hk => by
      rw [propRec_eq hyAct_rec k, propRec_eq hyUni_rec k]
      have hpk := (hpert k hk).2
      have hpow_le : (2 + BL) ^ k ≤ (2 + BL) ^ (4 * L + 1) :=
        pow_le_pow_right₀ (by linarith) hk
      have hterm1 : (2 + BL) ^ (4 * L + 1) * δ0 = ε1 / 8 := by
        dsimp only [δ0]; field_simp [hpow_pos.ne']
      have hterm2 : (2 + BL) ^ (4 * L + 1) * (δc * ML) ≤ ε1 / 8 := by
        have hδc_le : δc ≤ (ε1 / 8) / ((2 + BL) ^ (4 * L + 1) * (ML + 1)) := min_le_right _ _
        calc (2 + BL) ^ (4 * L + 1) * (δc * ML)
            ≤ (2 + BL) ^ (4 * L + 1) * (((ε1 / 8) / ((2 + BL) ^ (4 * L + 1) * (ML + 1))) * ML) := by
              gcongr
          _ ≤ (2 + BL) ^ (4 * L + 1) * (((ε1 / 8) / ((2 + BL) ^ (4 * L + 1) * (ML + 1))) * (ML + 1)) := by
              gcongr; linarith
          _ = ε1 / 8 := by field_simp [hpow_pos.ne', (by positivity : (0 : ℝ) < ML + 1).ne']
      calc ‖propRec cAct (yAct 0) (yAct 1) k - propRec cUni (yUni 0) (yUni 1) k‖
          ≤ (2 + BL) ^ k * (δ0 + δc * ML) := hpk
        _ ≤ (2 + BL) ^ (4 * L + 1) * (δ0 + δc * ML) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = (2 + BL) ^ (4 * L + 1) * δ0 + (2 + BL) ^ (4 * L + 1) * (δc * ML) := by ring
        _ ≤ ε1 / 8 + ε1 / 8 := add_le_add hterm1.le hterm2
        _ = ε1 / 4 := by ring
    -- Compare `yUni (4 * L)` and `yUni (4 * L + 1)` with `aTgt * UInf + (σ * bTgt) * VInf`
    set Tgt : ℂ := aTgt * UInf (θAct z) + (σ * bTgt) * VInf (θAct z)
    have hTgt_bd : ‖Tgt‖ ≤ 6100 := by
      dsimp only [Tgt]
      calc ‖aTgt * UInf (θAct z) + (σ * bTgt) * VInf (θAct z)‖
          ≤ ‖aTgt‖ * ‖UInf (θAct z)‖ + ‖σ‖ * ‖bTgt‖ * ‖VInf (θAct z)‖ := by
            simpa [norm_mul] using norm_add_le (aTgt * UInf (θAct z)) ((σ * bTgt) * VInf (θAct z))
        _ ≤ 1 * 100 + 4 * 1 * 1500 := by
            have h1 : ‖aTgt‖ * ‖UInf (θAct z)‖ ≤ 1 * 100 :=
              mul_le_mul haT hUV_bd.2.1 (norm_nonneg _) zero_le_one
            have h2 : ‖σ‖ * ‖bTgt‖ ≤ 4 * 1 := mul_le_mul hσ_le hbT (norm_nonneg _) (by norm_num)
            have h3 : ‖σ‖ * ‖bTgt‖ * ‖VInf (θAct z)‖ ≤ 4 * 1 * 1500 :=
              mul_le_mul h2 hUV_bd.2.2 (norm_nonneg _) (by norm_num)
            linarith
        _ = 6100 := by norm_num
    have hUni_close : ∀ (k : ℕ), (k = 4 * L ∨ k = 4 * L + 1) → ‖yUni k - Tgt‖ < ε1 / 4 := by
      intro k hk
      have hidx : ((k : ℤ) - 2 * (L : ℤ)) = 2 * (L : ℤ) ∨ ((k : ℤ) - 2 * (L : ℤ)) = 2 * (L : ℤ) + 1 := by
        rcases hk with rfl | rfl
        · left; push_cast; ring
        · right; push_cast; ring
      set m : ℤ := (k : ℤ) - 2 * (L : ℤ)
      have hUm_bd : ‖UUniv (θAct z) m‖ ≤ 101 := by rcases hidx with hm | hm <;> rw [hm] <;> assumption
      have hVm_bd : ‖VUniv (θAct z) m‖ ≤ 1501 := by rcases hidx with hm | hm <;> rw [hm] <;> assumption
      have hUm_diff : ‖UUniv (θAct z) m - UInf (θAct z)‖ < ε1 / 64 := by
        rcases hidx with hm | hm <;> rw [hm]
        · exact lt_of_lt_of_le huniv_z.1 (min_le_right _ _)
        · exact lt_of_lt_of_le huniv_z.2.2.1 (min_le_right _ _)
      have hVm_diff : ‖VUniv (θAct z) m - VInf (θAct z)‖ < ε1 / 64 := by
        rcases hidx with hm | hm <;> rw [hm]
        · exact lt_of_lt_of_le huniv_z.2.1 (min_le_right _ _)
        · exact lt_of_lt_of_le huniv_z.2.2.2 (min_le_right _ _)
      have hsp : yUni k - Tgt =
          (α - aTgt) * UUniv (θAct z) m + (β - σ * bTgt) * VUniv (θAct z) m +
          aTgt * (UUniv (θAct z) m - UInf (θAct z)) + (σ * bTgt) * (VUniv (θAct z) m - VInf (θAct z)) := by
        dsimp only [yUni, Tgt, m]; ring
      rw [hsp]
      have ht1 : ‖(α - aTgt) * UUniv (θAct z) m‖ < ε1 / 16 := by
        rw [norm_mul]
        calc ‖α - aTgt‖ * ‖UUniv (θAct z) m‖ ≤ ‖α - aTgt‖ * 101 := mul_le_mul_of_nonneg_left hUm_bd (norm_nonneg _)
          _ < (ε1 / (16 * 101)) * 101 := by linarith
          _ = ε1 / 16 := by ring
      have ht2 : ‖(β - σ * bTgt) * VUniv (θAct z) m‖ < ε1 / 16 := by
        rw [norm_mul]
        calc ‖β - σ * bTgt‖ * ‖VUniv (θAct z) m‖ ≤ ‖β - σ * bTgt‖ * 1501 := mul_le_mul_of_nonneg_left hVm_bd (norm_nonneg _)
          _ < (ε1 / (16 * 1501)) * 1501 := by linarith
          _ = ε1 / 16 := by ring
      have ht3 : ‖aTgt * (UUniv (θAct z) m - UInf (θAct z))‖ < ε1 / 16 := by
        rw [norm_mul]
        calc ‖aTgt‖ * ‖UUniv (θAct z) m - UInf (θAct z)‖ ≤ 1 * ‖UUniv (θAct z) m - UInf (θAct z)‖ :=
              mul_le_mul_of_nonneg_right haT (norm_nonneg _)
          _ < ε1 / 64 := by linarith
          _ < ε1 / 16 := by linarith
      have ht4 : ‖(σ * bTgt) * (VUniv (θAct z) m - VInf (θAct z))‖ < ε1 / 16 := by
        rw [norm_mul, norm_mul]
        have hsb : ‖σ‖ * ‖bTgt‖ ≤ 4 := by
          calc ‖σ‖ * ‖bTgt‖ ≤ 4 * 1 := mul_le_mul hσ_le hbT (norm_nonneg _) (by norm_num)
            _ = 4 := mul_one _
        calc ‖σ‖ * ‖bTgt‖ * ‖VUniv (θAct z) m - VInf (θAct z)‖
            ≤ 4 * ‖VUniv (θAct z) m - VInf (θAct z)‖ := mul_le_mul_of_nonneg_right hsb (norm_nonneg _)
          _ < 4 * (ε1 / 64) := by linarith
          _ = ε1 / 16 := by ring
      calc ‖(α - aTgt) * UUniv (θAct z) m + (β - σ * bTgt) * VUniv (θAct z) m +
              aTgt * (UUniv (θAct z) m - UInf (θAct z)) + (σ * bTgt) * (VUniv (θAct z) m - VInf (θAct z))‖
          ≤ ‖(α - aTgt) * UUniv (θAct z) m + (β - σ * bTgt) * VUniv (θAct z) m +
              aTgt * (UUniv (θAct z) m - UInf (θAct z))‖ +
            ‖(σ * bTgt) * (VUniv (θAct z) m - VInf (θAct z))‖ := norm_add_le _ _
        _ ≤ ‖(α - aTgt) * UUniv (θAct z) m + (β - σ * bTgt) * VUniv (θAct z) m‖ +
            ‖aTgt * (UUniv (θAct z) m - UInf (θAct z))‖ +
            ‖(σ * bTgt) * (VUniv (θAct z) m - VInf (θAct z))‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖(α - aTgt) * UUniv (θAct z) m‖ + ‖(β - σ * bTgt) * VUniv (θAct z) m‖ +
            ‖aTgt * (UUniv (θAct z) m - UInf (θAct z))‖ +
            ‖(σ * bTgt) * (VUniv (θAct z) m - VInf (θAct z))‖ := by gcongr; exact norm_add_le _ _
        _ < ε1 / 16 + ε1 / 16 + ε1 / 16 + ε1 / 16 := by linarith only [ht1, ht2, ht3, ht4]
        _ = ε1 / 4 := by ring
    have hy4L_close : ‖yAct (4 * L) - Tgt‖ < ε1 / 2 := by
      have h1 := hB_err (4 * L) (by omega)
      have h2 := hUni_close (4 * L) (Or.inl rfl)
      have htri : ‖yAct (4 * L) - Tgt‖ ≤ ‖yAct (4 * L) - yUni (4 * L)‖ + ‖yUni (4 * L) - Tgt‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (yAct (4 * L) - yUni (4 * L)) (yUni (4 * L) - Tgt)
      linarith only [h1, h2, htri]
    have hy4L1_close : ‖yAct (4 * L + 1) - Tgt‖ < ε1 / 2 := by
      have h1 := hB_err (4 * L + 1) le_rfl
      have h2 := hUni_close (4 * L + 1) (Or.inr rfl)
      have htri : ‖yAct (4 * L + 1) - Tgt‖ ≤ ‖yAct (4 * L + 1) - yUni (4 * L + 1)‖ + ‖yUni (4 * L + 1) - Tgt‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (yAct (4 * L + 1) - yUni (4 * L + 1)) (yUni (4 * L + 1) - Tgt)
      linarith only [h1, h2, htri]
    -- Stage C right tail bound on `Y / A_{2 m0}`
    have hYdiv_rec : ∀ k, Y (k + 2) / ASeq z (2 * m0 z) =
        Y (k + 1) / ASeq z (2 * m0 z) + aSeq (-z) (k + 2) * (Y k / ASeq z (2 * m0 z)) := fun k => by
      rw [hYrec k]; ring
    have hYdiv_lim : Tendsto (fun k => Y k / ASeq z (2 * m0 z)) atTop (𝓝 (Ylim / ASeq z (2 * m0 z))) :=
      hYlim.div_const _
    have hC := stage_C_tail_bound hx100 hy L hYdiv_rec hYdiv_lim
    have hk4L : kBase + 4 * L = 2 * m0 z + 2 * L := by dsimp only [kBase]; omega
    have hk4L1 : kBase + (4 * L + 1) = 2 * m0 z + 2 * L + 1 := by dsimp only [kBase]; omega
    have hy4L_norm : ‖Y (2 * m0 z + 2 * L) / ASeq z (2 * m0 z)‖ ≤ 6101 := by
      have h1 : ‖yAct (4 * L)‖ ≤ ‖yAct (4 * L) - Tgt‖ + ‖Tgt‖ := by
        simpa [sub_add_cancel] using norm_add_le (yAct (4 * L) - Tgt) Tgt
      have h2 : Y (2 * m0 z + 2 * L) / ASeq z (2 * m0 z) = yAct (4 * L) := by dsimp only [yAct]; rw [hk4L]
      rw [h2]; have h3 : ε1 ≤ 1 := min_le_left _ _; linarith only [h1, hy4L_close, hTgt_bd, h3]
    have hy4L1_norm : ‖Y (2 * m0 z + 2 * L + 1) / ASeq z (2 * m0 z)‖ ≤ 6101 := by
      have h1 : ‖yAct (4 * L + 1)‖ ≤ ‖yAct (4 * L + 1) - Tgt‖ + ‖Tgt‖ := by
        simpa [sub_add_cancel] using norm_add_le (yAct (4 * L + 1) - Tgt) Tgt
      have h2 : Y (2 * m0 z + 2 * L + 1) / ASeq z (2 * m0 z) = yAct (4 * L + 1) := by dsimp only [yAct]; rw [hk4L1]
      rw [h2]; have h3 : ε1 ≤ 1 := min_le_left _ _; linarith only [h1, hy4L1_close, hTgt_bd, h3]
    have hC_lt : ‖Ylim / ASeq z (2 * m0 z) - yAct (4 * L + 1)‖ < ε1 / 2 := by
      have heq : yAct (4 * L + 1) = Y (2 * m0 z + 2 * L + 1) / ASeq z (2 * m0 z) := by
        dsimp only [yAct]; rw [hk4L1]
      rw [heq]
      have hmax : max ‖Y (2 * m0 z + 2 * L + 1) / ASeq z (2 * m0 z)‖ ‖Y (2 * m0 z + 2 * L) / ASeq z (2 * m0 z)‖ ≤ 6101 :=
        max_le hy4L1_norm hy4L_norm
      have hexp3 : Real.exp (3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖) ≤ 3 := by
        have h1 : 3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖ ≤ 1 :=
          le_of_lt (lt_of_lt_of_le htail_a (min_le_left _ _))
        exact le_trans (Real.exp_le_exp.mpr h1) (by linarith only [Real.exp_one_lt_d9])
      have hta_lt : 3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖ < ε1 / 75000 :=
        lt_of_lt_of_le htail_a (min_le_right _ _)
      calc ‖Ylim / ASeq z (2 * m0 z) - Y (2 * m0 z + 2 * L + 1) / ASeq z (2 * m0 z)‖
          ≤ max ‖Y (2 * m0 z + 2 * L + 1) / ASeq z (2 * m0 z)‖ ‖Y (2 * m0 z + 2 * L) / ASeq z (2 * m0 z)‖ *
              Real.exp (3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖) *
              (3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖) := hC
        _ ≤ 6101 * 3 * (3 * ‖aSeq (-z) (2 * m0 z + 2 * L + 2)‖) := by
            have h1 := mul_le_mul hmax hexp3 (Real.exp_pos _).le (by norm_num)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ < 6101 * 3 * (ε1 / 75000) := by linarith only [hta_lt]
        _ < ε1 / 2 := by linarith only [hε1]
    have htri : ‖Ylim / ASeq z (2 * m0 z) - Tgt‖ ≤
        ‖Ylim / ASeq z (2 * m0 z) - yAct (4 * L + 1)‖ + ‖yAct (4 * L + 1) - Tgt‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (Ylim / ASeq z (2 * m0 z) - yAct (4 * L + 1)) (yAct (4 * L + 1) - Tgt)
    linarith only [htri, hC_lt, hy4L1_close]
  -- Apply `hmaster` to `PSeq (-z)` and `WSeq (-z) / muC z`
  have hP_fin := hmaster (PSeq (-z)) (PFun (-z)) 1 0 (fun _ => rfl) (tendsto_PSeq (-z))
    huP_err (by simpa using hvP_err) (by norm_num) (by norm_num)
  have hW_rec : ∀ k, WSeq (-z) (k + 2) / muC z =
      WSeq (-z) (k + 1) / muC z + aSeq (-z) (k + 2) * (WSeq (-z) k / muC z) := fun k => by
    change (WSeq (-z) (k + 1) + aSeq (-z) (k + 2) * WSeq (-z) k) / muC z = _; ring
  have hW_fin := hmaster (fun k => WSeq (-z) k / muC z) (WFun (-z) / muC z) 0 1 hW_rec
    ((tendsto_WSeq (-z)).div_const (muC z))
    (by simpa using huW_err)
    (by simpa [mul_div_cancel₀ _ (muC_ne_zero z)] using hvW_err)
    (by norm_num) (by norm_num)
  have hε1_le : ε1 ≤ ε := min_le_right _ _
  refine ⟨?_, ?_⟩
  · simp only [one_mul, mul_zero, zero_mul, add_zero] at hP_fin
    linarith
  · simp only [zero_mul, mul_one, zero_add, div_div] at hW_fin
    linarith

/-- Uniform complex strip asymptotic theorem:
for every `ε > 0`, there exists `X0 ≥ 100` such that for all `z` with `Re z ≥ X0, |Im z| ≤ 1/4`,
`PFun (-z) ≠ 0` and `‖WFun (-z) / (muC z * PFun (-z)) + gFun (phiC z)‖ < ε`. -/
theorem strip_asymptotic :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ z : ℂ, X0 ≤ z.re → |z.im| ≤ 1 / 4 →
      PFun (-z) ≠ 0 ∧ ‖WFun (-z) / (muC z * PFun (-z)) + gFun (phiC z)‖ < ε := by
  intro ε hε
  set δ : ℝ := min (1 / 18) (ε / (18 * 100000))
  obtain ⟨X0, hX0, hPW⟩ := strip_asymptotic_PW δ (by positivity)
  refine ⟨X0, hX0, fun z hz hy => ?_⟩
  have hx100 : 100 ≤ z.re := le_trans hX0 hz
  have hz_ne : z ≠ 0 := fun h => by rw [h, zero_re] at hx100; linarith
  have hθ := θAct_bounds hx100 hy
  have hUV := norm_UInf_VInf_bounds hθ.1 hθ.2
  obtain ⟨hP, hW⟩ := hPW z hz hy
  set σ : ℂ := (-1 : ℂ) ^ (m0 z + 1) * Complex.exp (θAct z / 2)
  have hσ_le : ‖σ‖ ≤ 4 := by
    dsimp only [σ]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
    have hre : (θAct z / 2).re ≤ 1 := by rw [div_ofNat_re]; linarith [(abs_le.mp hθ.1).2]
    exact le_trans (Real.exp_le_exp.mpr hre) (by linarith [Real.exp_one_lt_d9])
  set pHat : ℂ := PFun (-z) / ASeq z (2 * m0 z)
  set wHat : ℂ := WFun (-z) / (muC z * ASeq z (2 * m0 z))
  have hpHat_ge : (1 / 18 : ℝ) ≤ ‖pHat‖ := by
    have hδ1 : δ ≤ 1 / 18 := min_le_left _ _
    have htri := norm_sub_norm_le (UInf (θAct z)) pHat
    rw [norm_sub_rev] at htri
    linarith [hUV.1]
  have hpHat_ne : pHat ≠ 0 := by
    intro h; rw [h, norm_zero] at hpHat_ge; linarith
  have hP_ne : PFun (-z) ≠ 0 := by
    intro h; apply hpHat_ne; dsimp only [pHat]; rw [h, zero_div]
  refine ⟨hP_ne, ?_⟩
  have hU_ne : UInf (θAct z) ≠ 0 := by
    intro h; have := hUV.1; rw [h, norm_zero] at this; linarith
  have hD_ne : thetaD (θAct z) ≠ 0 := thetaD_ne_zero_of_abs_im_le_one (by linarith [hθ.2])
  -- Exact identity: `σ * (VInf (θAct z) / UInf (θAct z)) = -gFun (phiC z)`
  have hlim_eq : σ * VInf (θAct z) / UInf (θAct z) = -gFun (phiC z) := by
    have h1 : σ * VInf (θAct z) / UInf (θAct z) =
        (-1 : ℂ) ^ (m0 z + 1) * (Complex.exp (θAct z / 2) * (VInf (θAct z) / UInf (θAct z))) := by
      dsimp only [σ]; ring
    rw [h1, exp_half_mul_VInf_div_UInf _ hD_ne]
    have hphi_eq : phiC z = θAct z + 2 * ((m0 z : ℤ) : ℂ) := by
      unfold θAct; push_cast; ring
    rw [hphi_eq, gFun_add_two_mul_int (θAct z) (m0 z : ℤ), zpow_natCast, pow_succ]
    ring
  have hrat_eq : WFun (-z) / (muC z * PFun (-z)) = wHat / pHat := by
    dsimp only [wHat, pHat]
    have hA : ASeq z (2 * m0 z) ≠ 0 := ASeq_ne_zero hz_ne _
    have hmu : muC z ≠ 0 := muC_ne_zero z
    field_simp [hA, hmu, hP_ne]
  rw [hrat_eq, ← sub_neg_eq_add, ← hlim_eq]
  have hdiv_diff : wHat / pHat - σ * VInf (θAct z) / UInf (θAct z) =
      ((wHat - σ * VInf (θAct z)) * UInf (θAct z) - σ * VInf (θAct z) * (pHat - UInf (θAct z))) /
        (pHat * UInf (θAct z)) := by
    field_simp [hpHat_ne, hU_ne]; ring
  rw [hdiv_diff, norm_div, norm_mul]
  have hden_ge : (1 / 162 : ℝ) ≤ ‖pHat‖ * ‖UInf (θAct z)‖ := by
    calc (1 / 162 : ℝ) = (1 / 18) * (1 / 9) := by norm_num
      _ ≤ ‖pHat‖ * ‖UInf (θAct z)‖ := mul_le_mul hpHat_ge hUV.1 (by norm_num) (norm_nonneg _)
  have hnum_lt : ‖(wHat - σ * VInf (θAct z)) * UInf (θAct z) - σ * VInf (θAct z) * (pHat - UInf (θAct z))‖ <
      6100 * δ := by
    have ht1 : ‖(wHat - σ * VInf (θAct z)) * UInf (θAct z)‖ < 100 * δ := by
      rw [norm_mul]
      calc ‖wHat - σ * VInf (θAct z)‖ * ‖UInf (θAct z)‖
          ≤ ‖wHat - σ * VInf (θAct z)‖ * 100 := mul_le_mul_of_nonneg_left hUV.2.1 (norm_nonneg _)
        _ < δ * 100 := by linarith
        _ = 100 * δ := by ring
    have ht2 : ‖σ * VInf (θAct z) * (pHat - UInf (θAct z))‖ < 6000 * δ := by
      rw [norm_mul, norm_mul]
      have h1 : ‖σ‖ * ‖VInf (θAct z)‖ ≤ 6000 := by
        calc ‖σ‖ * ‖VInf (θAct z)‖ ≤ 4 * 1500 := mul_le_mul hσ_le hUV.2.2 (norm_nonneg _) (by norm_num)
          _ = 6000 := by norm_num
      calc ‖σ‖ * ‖VInf (θAct z)‖ * ‖pHat - UInf (θAct z)‖
          ≤ 6000 * ‖pHat - UInf (θAct z)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < 6000 * δ := by linarith
    calc ‖(wHat - σ * VInf (θAct z)) * UInf (θAct z) - σ * VInf (θAct z) * (pHat - UInf (θAct z))‖
        ≤ ‖(wHat - σ * VInf (θAct z)) * UInf (θAct z)‖ +
          ‖σ * VInf (θAct z) * (pHat - UInf (θAct z))‖ := norm_sub_le _ _
      _ < 100 * δ + 6000 * δ := add_lt_add ht1 ht2
      _ = 6100 * δ := by ring
  have hδ2 : δ ≤ ε / (18 * 100000) := min_le_right _ _
  rw [div_lt_iff₀ (by linarith)]
  have hbound : 6100 * δ < ε * (1 / 162) := by linarith
  nlinarith only [hnum_lt, hbound, hden_ge, hε]

/-! ## Part 5: Cauchy `C^2` asymptotics on `ℝ` for `RFun` -/

/-- Real ratio `R(x) = Re(W(-x)) / Re(P(-x))`. -/
noncomputable def RFun (x : ℝ) : ℝ :=
  (WFun (-(x : ℂ))).re / (PFun (-(x : ℂ))).re

/-- Complex error function `hErr(z) = W(-z) / (μ(z) P(-z)) + g(φ(z))`. -/
noncomputable def hErr (z : ℂ) : ℂ :=
  WFun (-z) / (muC z * PFun (-z)) + gFun (phiC z)

/-- Real error function `hR(x) = R(x) / μ_ℝ(x) + gR(φ_ℝ(x))`. -/
noncomputable def hR (x : ℝ) : ℝ :=
  RFun x / muR x + gR (phiR x)

lemma hErr_ofReal_re {x : ℝ} (hx : 0 < x) :
    (hErr (x : ℂ)).re = hR x := by
  unfold hErr hR RFun gR
  have hneg : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; rfl
  have hW_eq : WFun (-(x : ℂ)) = ((WFun (-(x : ℂ))).re : ℂ) := by
    apply Complex.ext
    · simp
    · rw [hneg, WFun_ofReal_im]; simp
  have hP_eq : PFun (-(x : ℂ)) = ((PFun (-(x : ℂ))).re : ℂ) := by
    apply Complex.ext
    · simp
    · rw [hneg, PFun_ofReal_im]; simp
  rw [muC_ofReal hx, phiC_ofReal hx, hW_eq, hP_eq]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_div, add_re, Complex.ofReal_re]
  rw [div_mul_eq_div_div, div_right_comm]
  simp only [Complex.ofReal_re]

lemma hR_C2_tendsto :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      PFun (-(x : ℂ)) ≠ 0 ∧
      (PFun (-(x : ℂ))).re ≠ 0 ∧
      DifferentiableAt ℝ hR x ∧
      DifferentiableAt ℝ (deriv hR) x ∧
      |hR x| < ε ∧
      |deriv hR x| < ε ∧
      |deriv (deriv hR) x| < ε := by
  intro ε hε
  obtain ⟨X1, hX1, hstrip⟩ := strip_asymptotic (ε / 100) (by positivity)
  set U : Set ℂ := {z : ℂ | X1 < z.re ∧ |z.im| < 1 / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hdiff_U : DifferentiableOn ℂ hErr U := by
    intro z hz
    have hPne : PFun (-z) ≠ 0 := (hstrip z hz.1.le hz.2.le).1
    have hre : 0 < z.re := by linarith [hz.1]
    have hθ := θAct_bounds (le_trans hX1 hz.1.le) hz.2.le
    have hphi_im : |(phiC z).im| < 1 := by
      have him : (phiC z).im = (θAct z).im := by
        unfold θAct; simp [sub_im]
      rw [him]; linarith [hθ.2]
    have hW : DifferentiableAt ℂ (fun w => WFun (-w)) z :=
      (differentiable_WFun (-z)).comp z differentiableAt_id.neg
    have hP : DifferentiableAt ℂ (fun w => PFun (-w)) z :=
      (differentiable_PFun (-z)).comp z differentiableAt_id.neg
    have hden : DifferentiableAt ℂ (fun w => muC w * PFun (-w)) z :=
      (differentiableAt_muC hre).mul hP
    have hden_ne : muC z * PFun (-z) ≠ 0 := mul_ne_zero (muC_ne_zero z) hPne
    have hg : DifferentiableAt ℂ (fun w => gFun (phiC w)) z :=
      (differentiableAt_gFun_of_abs_im_lt_one hphi_im).comp z (differentiableAt_phiC hre)
    exact ((hW.div hden hden_ne).add hg).differentiableWithinAt
  refine ⟨X1 + 1, by linarith, fun x hx => ?_⟩
  have hx1 : X1 < x := by linarith
  have hx100 : 100 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hPne : PFun (-(x : ℂ)) ≠ 0 := (hstrip (x : ℂ) (by simp; linarith) (by simp)).1
  have hPre_ne : (PFun (-(x : ℂ))).re ≠ 0 := by
    intro h0
    apply hPne
    apply Complex.ext
    · simpa using h0
    · have hneg : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; rfl
      rw [hneg, PFun_ofReal_im]; simp
  have hball_sub : Metric.closedBall (x : ℂ) (1 / 5) ⊆ U := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff : |z.re - x| ≤ 1 / 5 := by
      have : z.re - x = (z - (x : ℂ)).re := by simp
      rw [this]; exact le_trans (Complex.abs_re_le_norm _) hz
    have him_diff : |z.im| ≤ 1 / 5 := by
      have : z.im = (z - (x : ℂ)).im := by simp
      rw [this]; exact le_trans (Complex.abs_im_le_norm _) hz
    exact ⟨by linarith [(abs_le.mp hre_diff).1], by linarith⟩
  have hdiff_cl : DiffContOnCl ℂ hErr (Metric.ball (x : ℂ) (1 / 5)) :=
    ⟨hdiff_U.mono (Metric.ball_subset_closedBall.trans hball_sub),
      (hdiff_U.mono hball_sub).continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hsph : ∀ z ∈ Metric.sphere (x : ℂ) (1 / 5), ‖hErr z‖ ≤ ε / 100 := by
    intro z hz
    have hmem := hball_sub (Metric.sphere_subset_closedBall hz)
    exact le_of_lt (hstrip z hmem.1.le hmem.2.le).2
  have hd0 : ‖hErr (x : ℂ)‖ < ε / 100 := (hstrip (x : ℂ) (by simp; linarith) (by simp)).2
  have hd1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 5)
    hdiff_cl hsph
  have hd2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num : (0 : ℝ) < 1 / 5)
    hdiff_cl hsph
  have hloc_eq : hR =ᶠ[𝓝 x] fun t : ℝ => (hErr (t : ℂ)).re := by
    filter_upwards [eventually_gt_nhds hx_pos] with t ht
    exact (hErr_ofReal_re ht).symm
  have hxU : (x : ℂ) ∈ U := ⟨by simp; linarith, by simp⟩
  have hre_diff : DifferentiableAt ℝ (fun t : ℝ => (hErr (t : ℂ)).re) x :=
    (hasDerivAt_re_comp_ofReal (hdiff_U.differentiableAt (hU_open.mem_nhds hxU))).differentiableAt
  have hre_deriv_eq : deriv hR =ᶠ[𝓝 x] fun t : ℝ => (deriv hErr (t : ℂ)).re := by
    have hU_nhds : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ U :=
      (Complex.continuous_ofReal.tendsto x).eventually (hU_open.mem_nhds hxU)
    have hEq_nhds : ∀ᶠ t : ℝ in 𝓝 x, hR =ᶠ[𝓝 t] fun s : ℝ => (hErr (s : ℂ)).re :=
      hloc_eq.eventually_nhds
    filter_upwards [hU_nhds, hEq_nhds] with t htU htEq
    rw [htEq.deriv_eq, deriv_re_comp_ofReal (hdiff_U.differentiableAt (hU_open.mem_nhds htU))]
  have hre_d2_diff : DifferentiableAt ℝ (fun t : ℝ => (deriv hErr (t : ℂ)).re) x :=
    (hasDerivAt_re_comp_ofReal ((hdiff_U.deriv hU_open).differentiableAt (hU_open.mem_nhds hxU))).differentiableAt
  have hd1_eq : deriv hR x = (deriv hErr (x : ℂ)).re := hre_deriv_eq.self_of_nhds
  have hd2_eq : deriv (deriv hR) x = (iteratedDeriv 2 hErr (x : ℂ)).re := by
    rw [hre_deriv_eq.deriv_eq, deriv_re_comp_ofReal ((hdiff_U.deriv hU_open).differentiableAt (hU_open.mem_nhds hxU)),
      iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨hPne, hPre_ne, hre_diff.congr_of_eventuallyEq hloc_eq,
    hre_d2_diff.congr_of_eventuallyEq hre_deriv_eq, ?_, ?_, ?_⟩
  · rw [← hErr_ofReal_re hx_pos]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (by linarith)
  · rw [hd1_eq]
    have h1 := le_trans (Complex.abs_re_le_norm _) hd1
    norm_num at h1; linarith
  · rw [hd2_eq]
    have h2 := le_trans (Complex.abs_re_le_norm _) hd2
    norm_num [Nat.factorial] at h2; linarith

lemma hasDerivAt_muR {x : ℝ} (hx : 0 < x) :
    HasDerivAt muR (muR x / (4 * x)) x := by
  unfold muR
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t / (2 * Real.exp 3)) (Real.pi / (2 * Real.exp 3)) x := by
    simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const (2 * Real.exp 3)
  have harg_ne : Real.pi * x / (2 * Real.exp 3) ≠ 0 := by positivity
  have h2 := (Real.hasDerivAt_log harg_ne).comp x h1
  have h3 := (h2.const_mul (1 / 4 : ℝ)).exp
  refine h3.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have he3 : Real.exp 3 ≠ 0 := (Real.exp_pos 3).ne'
  simp only [Function.comp_def]
  field_simp [hpi, he3, hx.ne']

lemma hasDerivAt_deriv_muR {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => muR t / (4 * t)) (-3 * muR x / (16 * x ^ 2)) x := by
  have h1 := hasDerivAt_muR hx
  have h2 : HasDerivAt (fun t : ℝ => 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
  refine (h1.div h2 (by linarith)).congr_deriv ?_
  field_simp [hx.ne']
  ring

lemma hasDerivAt_phiR {x : ℝ} (hx : 0 < x) :
    HasDerivAt phiR (Real.exp 1 - 1 / (2 * x)) x := by
  unfold phiR
  have h1 : HasDerivAt (fun t : ℝ => Real.exp 1 * t) (Real.exp 1) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.exp 1)
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * Real.exp 1 * t) (2 * Real.pi * Real.exp 1) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * Real.exp 1)
  have harg_ne : 2 * Real.pi * Real.exp 1 * x ≠ 0 := by positivity
  have h3 := ((Real.hasDerivAt_log harg_ne).comp x h2).const_mul (1 / 2 : ℝ)
  refine (h1.sub h3).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp [hpi, he1, hx.ne']

lemma hasDerivAt_deriv_phiR {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.exp 1 - 1 / (2 * t)) (1 / (2 * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have h2 := (hasDerivAt_const x (1 : ℝ)).div h1 (by linarith)
  have h3 := (hasDerivAt_const x (Real.exp 1)).sub h2
  refine h3.congr_deriv ?_
  field_simp [hx.ne']
  ring

/-- Global uniform `C^2` bounds on `gR` and its first two derivatives. -/
lemma gR_C2_bounds (t : ℝ) :
    DifferentiableAt ℝ gR t ∧
    DifferentiableAt ℝ (deriv gR) t ∧
    |gR t| ≤ 40 ∧
    |deriv gR t| ≤ 80 ∧
    |deriv (deriv gR) t| ≤ 320 := by
  set U : Set ℂ := {θ : ℂ | |θ.im| < 1}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hball_sub : Metric.closedBall (t : ℂ) (1 / 2) ⊆ U := by
    intro θ hθ
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have him : |θ.im| ≤ 1 / 2 := by
      have : θ.im = (θ - (t : ℂ)).im := by simp
      rw [this]; exact le_trans (Complex.abs_im_le_norm _) hθ
    show |θ.im| < 1; linarith
  have hdiff_cl : DiffContOnCl ℂ gFun (Metric.ball (t : ℂ) (1 / 2)) :=
    ⟨differentiableOn_gFun_strip.mono (Metric.ball_subset_closedBall.trans hball_sub),
      (differentiableOn_gFun_strip.mono hball_sub).continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  -- Bound `‖gFun θ‖ ≤ 40` on `|θ.im| ≤ 1 / 2`
  have hbd_strip : ∀ θ : ℂ, |θ.im| ≤ 1 / 2 → ‖gFun θ‖ ≤ 40 := by
    intro θ him
    have hD : 1 ≤ ‖thetaD θ‖ := norm_thetaD_ge_one (by linarith)
    have hN : ‖thetaN θ‖ ≤ 10 := by
      rw [thetaN_eq_factor_mul_cos_add_deltaN, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
      have hsp : Real.sqrt Real.pi ≤ 2 := by
        calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_lt_four.le
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hcos_le : ‖Complex.cos ((Real.pi : ℂ) / 2 * θ)‖ ≤ 5 := by
        have h1 := norm_cos_le_exp_abs_im ((Real.pi : ℂ) / 2 * θ)
        have him_arg : |((Real.pi : ℂ) / 2 * θ).im| ≤ 1 := by
          have hc : (Real.pi : ℂ) / 2 * θ = ((Real.pi / 2 : ℝ) : ℂ) * θ := by push_cast; rfl
          rw [hc, Complex.im_ofReal_mul, abs_mul, abs_of_pos (by positivity)]
          nlinarith [Real.pi_lt_four, abs_nonneg θ.im]
        exact le_trans h1 (le_trans (Real.exp_le_exp.mpr him_arg) (by linarith [Real.exp_one_lt_d9]))
      have hdelN : ‖deltaN θ‖ ≤ 1 / 100 := norm_deltaN_le_of_abs_im_le_half him
      have hsum_cos : ‖Complex.cos ((Real.pi : ℂ) / 2 * θ) + deltaN θ‖ ≤ 6 :=
        le_trans (norm_add_le _ _) (by linarith)
      have hexp_pi4 : Real.exp (-((Real.pi : ℂ) ^ 2) / 4).re ≤ 1 / 4 := by
        have : (-((Real.pi : ℂ) ^ 2) / 4).re = -(Real.pi ^ 2 / 4) := by
          have hc : -((Real.pi : ℂ) ^ 2) / 4 = ((-(Real.pi ^ 2 / 4) : ℝ) : ℂ) := by push_cast; ring
          rw [hc, Complex.ofReal_re]
        rw [this]
        have harg : -(Real.pi ^ 2 / 4) ≤ -2 := by nlinarith [Real.pi_gt_three]
        have he2 : Real.exp (-2) ≤ 1 / 4 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have he2_ge : (4 : ℝ) ≤ Real.exp 2 := by
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
          linarith
        exact le_trans (Real.exp_le_exp.mpr harg) he2
      have h1 : 2 * Real.sqrt Real.pi * Real.exp (-((Real.pi : ℂ) ^ 2) / 4).re ≤ 1 := by
        have h2 : 2 * Real.sqrt Real.pi ≤ 4 := by linarith
        exact le_trans (mul_le_mul h2 hexp_pi4 (Real.exp_pos _).le (by norm_num)) (by norm_num)
      calc 2 * Real.sqrt Real.pi * Real.exp (-((Real.pi : ℂ) ^ 2) / 4).re *
              ‖Complex.cos ((Real.pi : ℂ) / 2 * θ) + deltaN θ‖
          ≤ 1 * 6 := mul_le_mul h1 hsum_cos (norm_nonneg _) zero_le_one
        _ ≤ 10 := by norm_num
    unfold gFun
    rw [norm_mul, norm_neg, Complex.norm_exp, norm_div]
    have he34 : Real.exp (3 / 4 : ℂ).re ≤ 4 := by
      have : (3 / 4 : ℂ).re = 3 / 4 := by simp
      rw [this]
      exact le_trans (Real.exp_le_exp.mpr (by norm_num : (3 / 4 : ℝ) ≤ 1)) (by linarith [Real.exp_one_lt_d9])
    have hdiv : ‖thetaN θ‖ / ‖thetaD θ‖ ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc Real.exp (3 / 4 : ℂ).re * (‖thetaN θ‖ / ‖thetaD θ‖)
        ≤ 4 * 10 := mul_le_mul he34 hdiv (by positivity) (by norm_num)
      _ = 40 := by norm_num
  have hsph : ∀ θ ∈ Metric.sphere (t : ℂ) (1 / 2), ‖gFun θ‖ ≤ 40 := by
    intro θ hθ
    rw [Metric.mem_sphere, dist_eq_norm] at hθ
    have him : |θ.im| ≤ 1 / 2 := by
      have : θ.im = (θ - (t : ℂ)).im := by simp
      rw [this]; exact le_trans (Complex.abs_im_le_norm _) hθ.le
    exact hbd_strip θ him
  have hd0 : ‖gFun (t : ℂ)‖ ≤ 40 := hbd_strip (t : ℂ) (by simp)
  have hd1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
    hdiff_cl hsph
  have hd2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num : (0 : ℝ) < 1 / 2)
    hdiff_cl hsph
  have htU : (t : ℂ) ∈ U := by show |(t : ℂ).im| < 1; simp
  have hdgR : DifferentiableAt ℝ gR t :=
    (hasDerivAt_re_comp_ofReal (differentiableOn_gFun_strip.differentiableAt (hU_open.mem_nhds htU))).differentiableAt
  have hderiv_eq : deriv gR = fun x : ℝ => (deriv gFun (x : ℂ)).re := by
    ext x
    exact deriv_re_comp_ofReal (differentiableOn_gFun_strip.differentiableAt (hU_open.mem_nhds (by show |(x : ℂ).im| < 1; simp)))
  have hd2gR : DifferentiableAt ℝ (deriv gR) t := by
    rw [hderiv_eq]
    exact (hasDerivAt_re_comp_ofReal ((differentiableOn_gFun_strip.deriv hU_open).differentiableAt (hU_open.mem_nhds htU))).differentiableAt
  refine ⟨hdgR, hd2gR, le_trans (Complex.abs_re_le_norm _) hd0, ?_, ?_⟩
  · rw [hderiv_eq]
    have h1 := le_trans (Complex.abs_re_le_norm _) hd1
    norm_num at h1; linarith
  · change |deriv (deriv (fun x : ℝ => (gFun (x : ℂ)).re)) t| ≤ 320
    rw [deriv_deriv_re_comp_ofReal hU_open differentiableOn_gFun_strip htU]
    have h2 := le_trans (Complex.abs_re_le_norm _) hd2
    norm_num [Nat.factorial] at h2; linarith

/-- `C^2` real asymptotics for `RFun(x) = Re(W(-x)) / Re(P(-x))`. -/
theorem RFun_C2_asymptotic :
    ∀ ε > 0, ∃ X0 : ℝ, 100 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      PFun (-(x : ℂ)) ≠ 0 ∧
      (PFun (-(x : ℂ))).re ≠ 0 ∧
      DifferentiableAt ℝ RFun x ∧
      DifferentiableAt ℝ (deriv RFun) x ∧
      |RFun x / muR x + gR (phiR x)| < ε ∧
      |deriv RFun x / muR x + Real.exp 1 * deriv gR (phiR x)| < ε ∧
      |deriv (deriv RFun) x / muR x + Real.exp 1 ^ 2 * deriv (deriv gR) (phiR x)| < ε := by
  intro ε hε
  obtain ⟨X1, hX1, hh⟩ := hR_C2_tendsto (min 1 (ε / 4)) (by positivity)
  set X0 : ℝ := max (X1 + 1) (2000 / ε + 100)
  refine ⟨X0, by linarith [le_max_left (X1 + 1) (2000 / ε + 100)], fun x hx => ?_⟩
  have hx1 : X1 < x := by linarith [le_max_left (X1 + 1) (2000 / ε + 100)]
  have hxε : 2000 / ε + 100 ≤ x := le_trans (le_max_right _ _) hx
  have hx100 : 100 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hhx := hh x hx1.le
  have hg := gR_C2_bounds (phiR x)
  have hR_eq : ∀ t : ℝ, RFun t = muR t * (hR t - gR (phiR t)) := fun t => by
    unfold hR
    have hmu : muR t ≠ 0 := (muR_pos t).ne'
    field_simp [hmu]
    ring
  set u : ℝ → ℝ := fun t => hR t - gR (phiR t)
  have hu_deriv : ∀ t : ℝ, X1 ≤ t →
      HasDerivAt u (deriv hR t - deriv gR (phiR t) * (Real.exp 1 - 1 / (2 * t))) t := fun t ht => by
    have ht_pos : 0 < t := by linarith
    have hht := hh t ht
    have hgt := gR_C2_bounds (phiR t)
    have h1 := hht.2.2.1.hasDerivAt
    have h2 := hgt.1.hasDerivAt.comp t (hasDerivAt_phiR ht_pos)
    exact h1.sub h2
  have hRFun_deriv : ∀ t : ℝ, X1 ≤ t →
      HasDerivAt RFun (muR t * (u t / (4 * t) + deriv hR t -
        deriv gR (phiR t) * (Real.exp 1 - 1 / (2 * t)))) t := fun t ht => by
    have ht_pos : 0 < t := by linarith
    have hprod : RFun = fun s => muR s * u s := funext hR_eq
    rw [hprod]
    exact ((hasDerivAt_muR ht_pos).mul (hu_deriv t ht)).congr_deriv (by ring)
  have hRFun_d1_eq : deriv RFun =ᶠ[𝓝 x] fun t =>
      muR t * (u t / (4 * t) + deriv hR t - deriv gR (phiR t) * (Real.exp 1 - 1 / (2 * t))) := by
    filter_upwards [eventually_gt_nhds hx1] with t ht
    exact (hRFun_deriv t ht.le).deriv
  have hdu_deriv : HasDerivAt (fun t => deriv hR t - deriv gR (phiR t) * (Real.exp 1 - 1 / (2 * t)))
      (deriv (deriv hR) x -
        (deriv (deriv gR) (phiR x) * (Real.exp 1 - 1 / (2 * x)) ^ 2 +
          deriv gR (phiR x) * (1 / (2 * x ^ 2)))) x := by
    have h1 := hhx.2.2.2.1.hasDerivAt
    have h2 := hg.2.1.hasDerivAt.comp x (hasDerivAt_phiR hx_pos)
    have h3 := h2.mul (hasDerivAt_deriv_phiR hx_pos)
    exact (h1.sub h3).congr_deriv (by simp only [Function.comp_def]; ring)
  have hu_over_4t : HasDerivAt (fun t => u t / (4 * t))
      (((deriv hR x - deriv gR (phiR x) * (Real.exp 1 - 1 / (2 * x))) * (4 * x) - u x * 4) / (4 * x) ^ 2) x := by
    have h4t : HasDerivAt (fun t : ℝ => 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
    exact (hu_deriv x hx1.le).div h4t (by linarith)
  have hinner_deriv : HasDerivAt
      (fun t => u t / (4 * t) + deriv hR t - deriv gR (phiR t) * (Real.exp 1 - 1 / (2 * t)))
      ((((deriv hR x - deriv gR (phiR x) * (Real.exp 1 - 1 / (2 * x))) * (4 * x) - u x * 4) / (4 * x) ^ 2) +
        (deriv (deriv hR) x -
          (deriv (deriv gR) (phiR x) * (Real.exp 1 - 1 / (2 * x)) ^ 2 +
            deriv gR (phiR x) * (1 / (2 * x ^ 2))))) x := by
    have heq : (fun t => u t / (4 * t) + deriv hR t - deriv gR (phiR t) * (Real.exp 1 - 1 / (2 * t))) =
        fun t => u t / (4 * t) + (deriv hR t - deriv gR (phiR t) * (Real.exp 1 - 1 / (2 * t))) := by
      ext t; ring
    rw [heq]
    exact hu_over_4t.add hdu_deriv
  have hRFun_d2 : HasDerivAt (deriv RFun)
      ((muR x / (4 * x)) * (u x / (4 * x) + deriv hR x - deriv gR (phiR x) * (Real.exp 1 - 1 / (2 * x))) +
        muR x * ((((deriv hR x - deriv gR (phiR x) * (Real.exp 1 - 1 / (2 * x))) * (4 * x) - u x * 4) / (4 * x) ^ 2) +
          (deriv (deriv hR) x -
            (deriv (deriv gR) (phiR x) * (Real.exp 1 - 1 / (2 * x)) ^ 2 +
              deriv gR (phiR x) * (1 / (2 * x ^ 2)))))) x :=
    ((hasDerivAt_muR hx_pos).mul hinner_deriv).congr_of_eventuallyEq hRFun_d1_eq
  have hh0_1 : |hR x| < 1 := lt_of_lt_of_le hhx.2.2.2.2.1 (min_le_left _ _)
  have hh0_e : |hR x| < ε / 4 := lt_of_lt_of_le hhx.2.2.2.2.1 (min_le_right _ _)
  have hh1_1 : |deriv hR x| < 1 := lt_of_lt_of_le hhx.2.2.2.2.2.1 (min_le_left _ _)
  have hh1_e : |deriv hR x| < ε / 4 := lt_of_lt_of_le hhx.2.2.2.2.2.1 (min_le_right _ _)
  have hh2_e : |deriv (deriv hR) x| < ε / 4 := lt_of_lt_of_le hhx.2.2.2.2.2.2 (min_le_right _ _)
  have hu_bd : |u x| ≤ 41 := by
    dsimp only [u]; calc |hR x - gR (phiR x)| ≤ |hR x| + |gR (phiR x)| := abs_sub _ _
      _ ≤ 1 + 40 := by linarith [hg.2.2.1]
      _ = 41 := by norm_num
  have he1_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h1_over_x : 1 / x < ε / 2000 := by
    rw [div_lt_iff₀ hx_pos]
    have h1 : 2000 / ε < x := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have h1_over_x2 : 1 / x ^ 2 ≤ 1 / x := by
    rw [div_le_div_iff₀ (pow_pos hx_pos 2) hx_pos]; nlinarith
  refine ⟨hhx.1, hhx.2.1, (hRFun_deriv x hx1.le).differentiableAt, hRFun_d2.differentiableAt, ?_, ?_, ?_⟩
  · change |hR x| < ε; linarith
  · rw [(hRFun_deriv x hx1.le).deriv, mul_div_cancel_left₀ _ (muR_pos x).ne']
    have heq : (u x / (4 * x) + deriv hR x - deriv gR (phiR x) * (Real.exp 1 - 1 / (2 * x))) +
        Real.exp 1 * deriv gR (phiR x) =
        deriv hR x + (u x / 4 + deriv gR (phiR x) / 2) * (1 / x) := by
      field_simp [hx_pos.ne']; ring
    rw [heq]
    have hcoeff : |u x / 4 + deriv gR (phiR x) / 2| ≤ 60 := by
      calc |u x / 4 + deriv gR (phiR x) / 2| ≤ |u x / 4| + |deriv gR (phiR x) / 2| := abs_add_le _ _
        _ = |u x| / 4 + |deriv gR (phiR x)| / 2 := by rw [abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_of_pos (by norm_num : (0:ℝ) < 2)]
        _ ≤ 41 / 4 + 80 / 2 := by linarith [hg.2.2.2.1]
        _ ≤ 60 := by norm_num
    calc |deriv hR x + (u x / 4 + deriv gR (phiR x) / 2) * (1 / x)|
        ≤ |deriv hR x| + |(u x / 4 + deriv gR (phiR x) / 2) * (1 / x)| := abs_add_le _ _
      _ = |deriv hR x| + |u x / 4 + deriv gR (phiR x) / 2| * (1 / x) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / x)]
      _ ≤ |deriv hR x| + 60 * (1 / x) := by linarith [mul_le_mul_of_nonneg_right hcoeff (by positivity : (0 : ℝ) ≤ 1 / x)]
      _ < ε / 4 + 60 * (ε / 2000) := by linarith
      _ < ε := by linarith
  · rw [hRFun_d2.deriv]
    have hmu_ne : muR x ≠ 0 := (muR_pos x).ne'
    have hsimp : ((muR x / (4 * x)) * (u x / (4 * x) + deriv hR x - deriv gR (phiR x) * (Real.exp 1 - 1 / (2 * x))) +
        muR x * ((((deriv hR x - deriv gR (phiR x) * (Real.exp 1 - 1 / (2 * x))) * (4 * x) - u x * 4) / (4 * x) ^ 2) +
          (deriv (deriv hR) x -
            (deriv (deriv gR) (phiR x) * (Real.exp 1 - 1 / (2 * x)) ^ 2 +
              deriv gR (phiR x) * (1 / (2 * x ^ 2)))))) / muR x +
        Real.exp 1 ^ 2 * deriv (deriv gR) (phiR x) =
        deriv (deriv hR) x +
          ((deriv hR x - Real.exp 1 * deriv gR (phiR x)) / 2 + Real.exp 1 * deriv (deriv gR) (phiR x)) * (1 / x) +
          (-3 * u x / 16 - deriv gR (phiR x) / 4 - deriv (deriv gR) (phiR x) / 4) * (1 / x ^ 2) := by
      field_simp [hmu_ne, hx_pos.ne']; ring
    rw [hsimp]
    have hc1 : |(deriv hR x - Real.exp 1 * deriv gR (phiR x)) / 2 + Real.exp 1 * deriv (deriv gR) (phiR x)| ≤ 1100 := by
      have h1 : |Real.exp 1 * deriv gR (phiR x)| ≤ 240 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos 1)]
        exact le_trans (mul_le_mul he1_le hg.2.2.2.1 (abs_nonneg _) (by norm_num)) (by norm_num)
      have h2 : |Real.exp 1 * deriv (deriv gR) (phiR x)| ≤ 960 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos 1)]
        exact le_trans (mul_le_mul he1_le hg.2.2.2.2 (abs_nonneg _) (by norm_num)) (by norm_num)
      have h3 : |deriv hR x - Real.exp 1 * deriv gR (phiR x)| ≤ 241 :=
        le_trans (abs_sub _ _) (by linarith)
      calc |(deriv hR x - Real.exp 1 * deriv gR (phiR x)) / 2 + Real.exp 1 * deriv (deriv gR) (phiR x)|
          ≤ |(deriv hR x - Real.exp 1 * deriv gR (phiR x)) / 2| + |Real.exp 1 * deriv (deriv gR) (phiR x)| := abs_add_le _ _
        _ = |deriv hR x - Real.exp 1 * deriv gR (phiR x)| / 2 + |Real.exp 1 * deriv (deriv gR) (phiR x)| := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 241 / 2 + 960 := by linarith
        _ ≤ 1100 := by norm_num
    have hc2 : |-3 * u x / 16 - deriv gR (phiR x) / 4 - deriv (deriv gR) (phiR x) / 4| ≤ 120 := by
      calc |-3 * u x / 16 - deriv gR (phiR x) / 4 - deriv (deriv gR) (phiR x) / 4|
          ≤ |-3 * u x / 16 - deriv gR (phiR x) / 4| + |deriv (deriv gR) (phiR x) / 4| := abs_sub _ _
        _ ≤ |-3 * u x / 16| + |deriv gR (phiR x) / 4| + |deriv (deriv gR) (phiR x) / 4| := by
            gcongr; exact abs_sub _ _
        _ = 3 * |u x| / 16 + |deriv gR (phiR x)| / 4 + |deriv (deriv gR) (phiR x)| / 4 := by
            rw [abs_div, abs_div, abs_div, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 16),
              abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 3 * 41 / 16 + 80 / 4 + 320 / 4 := by linarith [hg.2.2.2.1, hg.2.2.2.2]
        _ ≤ 120 := by norm_num
    calc |deriv (deriv hR) x +
            ((deriv hR x - Real.exp 1 * deriv gR (phiR x)) / 2 + Real.exp 1 * deriv (deriv gR) (phiR x)) * (1 / x) +
            (-3 * u x / 16 - deriv gR (phiR x) / 4 - deriv (deriv gR) (phiR x) / 4) * (1 / x ^ 2)|
        ≤ |deriv (deriv hR) x +
            ((deriv hR x - Real.exp 1 * deriv gR (phiR x)) / 2 + Real.exp 1 * deriv (deriv gR) (phiR x)) * (1 / x)| +
          |(-3 * u x / 16 - deriv gR (phiR x) / 4 - deriv (deriv gR) (phiR x) / 4) * (1 / x ^ 2)| := abs_add_le _ _
      _ ≤ |deriv (deriv hR) x| +
          |((deriv hR x - Real.exp 1 * deriv gR (phiR x)) / 2 + Real.exp 1 * deriv (deriv gR) (phiR x)) * (1 / x)| +
          |(-3 * u x / 16 - deriv gR (phiR x) / 4 - deriv (deriv gR) (phiR x) / 4) * (1 / x ^ 2)| := by
          gcongr; exact abs_add_le _ _
      _ = |deriv (deriv hR) x| +
          |(deriv hR x - Real.exp 1 * deriv gR (phiR x)) / 2 + Real.exp 1 * deriv (deriv gR) (phiR x)| * (1 / x) +
          |-3 * u x / 16 - deriv gR (phiR x) / 4 - deriv (deriv gR) (phiR x) / 4| * (1 / x ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / x),
            abs_of_pos (by positivity : (0 : ℝ) < 1 / x ^ 2)]
      _ ≤ |deriv (deriv hR) x| + 1100 * (1 / x) + 120 * (1 / x) := by
          have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 1 / x)
          have h2 : |-3 * u x / 16 - deriv gR (phiR x) / 4 - deriv (deriv gR) (phiR x) / 4| * (1 / x ^ 2) ≤ 120 * (1 / x) :=
            mul_le_mul hc2 h1_over_x2 (by positivity) (by norm_num)
          linarith
      _ < ε / 4 + 1100 * (ε / 2000) + 120 * (ε / 2000) := by linarith
      _ < ε := by linarith

/-! ## Part 6: Local minima enumeration and period convergence to `4 / e` -/

lemma gR_add_four (t : ℝ) : gR (t + 4) = gR t := by
  have h : t + 4 = (t + 2) + 2 := by ring
  rw [h, gR_add_two, gR_add_two, neg_neg]

lemma gR_add_four_mul_nat (n : ℕ) (t : ℝ) : gR (t + 4 * (n : ℝ)) = gR t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : t + 4 * ((n + 1 : ℕ) : ℝ) = (t + 4 * (n : ℝ)) + 4 := by push_cast; ring
    rw [h, gR_add_four, ih]

lemma deriv_gR_add_two (t : ℝ) : deriv gR (t + 2) = -deriv gR t := by
  have h1 : HasDerivAt (fun s : ℝ => gR (s + 2)) (deriv gR (t + 2)) t := by
    have hadd : HasDerivAt (fun s : ℝ => s + 2) 1 t := (hasDerivAt_id t).add_const 2
    simpa [Function.comp_def] using (gR_C2_bounds (t + 2)).1.hasDerivAt.comp t hadd
  have h2 : HasDerivAt (fun s : ℝ => -gR s) (-deriv gR t) t := (gR_C2_bounds t).1.hasDerivAt.neg
  have heq : (fun s : ℝ => gR (s + 2)) = fun s : ℝ => -gR s := funext gR_add_two
  rw [heq] at h1
  exact h1.unique h2

lemma deriv_gR_add_four (t : ℝ) : deriv gR (t + 4) = deriv gR t := by
  have h : t + 4 = (t + 2) + 2 := by ring
  rw [h, deriv_gR_add_two, deriv_gR_add_two, neg_neg]

lemma deriv_gR_add_four_mul_nat (n : ℕ) (t : ℝ) : deriv gR (t + 4 * (n : ℝ)) = deriv gR t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : t + 4 * ((n + 1 : ℕ) : ℝ) = (t + 4 * (n : ℝ)) + 4 := by push_cast; ring
    rw [h, deriv_gR_add_four, ih]

lemma deriv2_gR_add_two (t : ℝ) : deriv (deriv gR) (t + 2) = -deriv (deriv gR) t := by
  have h1 : HasDerivAt (fun s : ℝ => deriv gR (s + 2)) (deriv (deriv gR) (t + 2)) t := by
    have hadd : HasDerivAt (fun s : ℝ => s + 2) 1 t := (hasDerivAt_id t).add_const 2
    simpa [Function.comp_def] using (gR_C2_bounds (t + 2)).2.1.hasDerivAt.comp t hadd
  have h2 : HasDerivAt (fun s : ℝ => -deriv gR s) (-deriv (deriv gR) t) t :=
    (gR_C2_bounds t).2.1.hasDerivAt.neg
  have heq : (fun s : ℝ => deriv gR (s + 2)) = fun s : ℝ => -deriv gR s := funext deriv_gR_add_two
  rw [heq] at h1
  exact h1.unique h2

lemma deriv2_gR_add_four (t : ℝ) : deriv (deriv gR) (t + 4) = deriv (deriv gR) t := by
  have h : t + 4 = (t + 2) + 2 := by ring
  rw [h, deriv2_gR_add_two, deriv2_gR_add_two, neg_neg]

lemma deriv2_gR_add_four_mul_nat (n : ℕ) (t : ℝ) :
    deriv (deriv gR) (t + 4 * (n : ℝ)) = deriv (deriv gR) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : t + 4 * ((n + 1 : ℕ) : ℝ) = (t + 4 * (n : ℝ)) + 4 := by push_cast; ring
    rw [h, deriv2_gR_add_four, ih]

lemma deriv_gR_neg (t : ℝ) : deriv gR (-t) = -deriv gR t := by
  have h1 : HasDerivAt (fun s : ℝ => gR (-s)) (-deriv gR (-t)) t := by
    simpa [Function.comp_def] using (gR_C2_bounds (-t)).1.hasDerivAt.comp t (hasDerivAt_id t).neg
  have h2 : HasDerivAt gR (deriv gR t) t := (gR_C2_bounds t).1.hasDerivAt
  have heq : (fun s : ℝ => gR (-s)) = gR := funext gR_neg
  rw [heq] at h1
  linarith [h1.unique h2]

lemma deriv_gR_zero : deriv gR 0 = 0 := by
  have h := deriv_gR_neg 0
  rw [neg_zero] at h
  linarith

lemma tendsto_muR_atTop : Tendsto muR atTop atTop := by
  unfold muR
  have h1 : Tendsto (fun x : ℝ => Real.pi * x / (2 * Real.exp 3)) atTop atTop :=
    (tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const (by positivity)
  have h2 : Tendsto (fun x : ℝ => (1 / 4 : ℝ) * Real.log (Real.pi * x / (2 * Real.exp 3))) atTop atTop :=
    (Real.tendsto_log_atTop.comp h1).const_mul_atTop (by norm_num)
  exact Real.tendsto_exp_atTop.comp h2

lemma tendsto_phiR_atTop : Tendsto phiR atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with x hx
  exact (phiR_gt_two_mul hx).le

lemma phiR_le_three_mul {x : ℝ} (hx : 100 ≤ x) : phiR x ≤ 3 * x := by
  unfold phiR
  have hge1 : 1 ≤ 2 * Real.pi * Real.exp 1 * x := by
    have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (1 : ℝ) = (1 * 1) * 1 := by norm_num
      _ ≤ (2 * Real.pi * Real.exp 1) * x :=
          mul_le_mul (mul_le_mul h2pi he1 zero_le_one (by positivity)) (by linarith) zero_le_one (by positivity)
  have hlog_nn : 0 ≤ Real.log (2 * Real.pi * Real.exp 1 * x) := Real.log_nonneg hge1
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

lemma hasCFLimit_and_deriv_of_RFun {X0 x : ℝ} (hX0 : 100 ≤ X0) (hx : X0 < x)
    (hP : ∀ t ≥ X0, (PFun (-(t : ℂ))).re ≠ 0)
    (hRdiff : DifferentiableAt ℝ RFun x) :
    (HasCFLimit (-x) ↔ 1 + RFun x ≠ 0) ∧
    (1 + RFun x ≠ 0 → cfValue (-x) = 1 / (1 + RFun x) ∧
      HasDerivAt cfValue (deriv RFun x / (1 + RFun x) ^ 2) (-x)) := by
  have hQ_eq : ∀ t : ℝ, (QFun ((-t : ℝ) : ℂ)).re = (PFun (-(t : ℂ))).re + (WFun (-(t : ℂ))).re := fun t => by
    have hneg : ((-t : ℝ) : ℂ) = -(t : ℂ) := by push_cast; rfl
    rw [hneg]; rfl
  have hQ_fac : ∀ t ≥ X0, (QFun ((-t : ℝ) : ℂ)).re = (PFun (-(t : ℂ))).re * (1 + RFun t) := fun t ht => by
    rw [hQ_eq t]; unfold RFun
    have hPt := hP t ht
    field_simp [hPt]
  have hPx := hP x hx.le
  constructor
  · constructor
    · intro hlim h0
      have hQx : (QFun ((-x : ℝ) : ℂ)).re = 0 := by rw [hQ_fac x hx.le, h0, mul_zero]
      have hPre : (PFun ((-x : ℝ) : ℂ)).re ≠ 0 := by
        have hneg : ((-x : ℝ) : ℂ) = -(x : ℂ) := by push_cast; rfl
        rwa [hneg]
      exact not_hasCFLimit_of_QFun_eq_zero (by linarith) hQx hPre hlim
    · intro hne
      have hQx : (QFun ((-x : ℝ) : ℂ)).re ≠ 0 := by rw [hQ_fac x hx.le]; exact mul_ne_zero hPx hne
      exact (hasCFLimit_and_cfValue_of_QFun_ne_zero hQx).1
  · intro hne
    have hcf_at : ∀ t ≥ X0, 1 + RFun t ≠ 0 → cfValue (-t) = 1 / (1 + RFun t) := by
      intro t ht htne
      have hPt := hP t ht
      have hQt : (QFun ((-t : ℝ) : ℂ)).re ≠ 0 := by rw [hQ_fac t ht]; exact mul_ne_zero hPt htne
      have hv := (hasCFLimit_and_cfValue_of_QFun_ne_zero hQt).2
      rw [hv, hQ_fac t ht]
      have hneg : ((-t : ℝ) : ℂ) = -(t : ℂ) := by push_cast; rfl
      rw [hneg]
      field_simp [hPt, htne]
    refine ⟨hcf_at x hx.le hne, ?_⟩
    have hcont : ContinuousAt (fun s : ℝ => 1 + RFun (-s)) (-x) := by
      have hR_neg : ContinuousAt (fun s : ℝ => RFun (-s)) (-x) :=
        (by simpa using hRdiff.continuousAt : ContinuousAt RFun (-(-x))).comp continuous_neg.continuousAt
      exact continuousAt_const.add hR_neg
    have hne_nhds : ∀ᶠ s : ℝ in 𝓝 (-x), 1 + RFun (-s) ≠ 0 :=
      hcont.eventually_ne (by simpa using hne)
    have hgt_nhds : ∀ᶠ s : ℝ in 𝓝 (-x), X0 < -s :=
      continuous_neg.continuousAt.eventually (by simpa using eventually_gt_nhds hx)
    have hloc : cfValue =ᶠ[𝓝 (-x)] fun s : ℝ => 1 / (1 + RFun (-s)) := by
      filter_upwards [hne_nhds, hgt_nhds] with s hsne hsgt
      have h := hcf_at (-s) hsgt.le hsne
      simpa using h
    have h1 : HasDerivAt (fun s : ℝ => 1 + RFun (-s)) (-deriv RFun x) (-x) := by
      have hcomp := (by simpa using hRdiff.hasDerivAt : HasDerivAt RFun (deriv RFun x) (-(-x))).comp (-x) (hasDerivAt_id (-x)).neg
      exact (hcomp.const_add 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 / (1 + RFun (-s))) (deriv RFun x / (1 + RFun x) ^ 2) (-x) := by
      have hd := (hasDerivAt_const (-x) (1 : ℝ)).div h1 (by simpa using hne)
      refine hd.congr_deriv ?_
      simp
    exact h2.congr_of_eventuallyEq hloc

set_option maxHeartbeats 400000 in
lemma main_proof :
    ∃ (M : ℝ) (a : ℕ → ℝ),
      StrictAnti a ∧
      Filter.Tendsto a Filter.atTop Filter.atBot ∧
      (∀ n : ℕ, a n < M) ∧
      (∀ s : ℝ, s < M → ((HasCFLimit s ∧ IsLocalMin cfValue s) ↔ ∃ n : ℕ, a n = s)) ∧
      Filter.Tendsto (fun n => a n - a (n + 1)) Filter.atTop (nhds (4 / Real.exp 1)) := by
  have hcpos : 0 < cStar := cStar_pos
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  obtain ⟨Xas, hXas, hRas⟩ := RFun_C2_asymptotic (cStar / 4) (by positivity)
  obtain ⟨Xmu, hXmu⟩ := Filter.eventually_atTop.mp (tendsto_muR_atTop.eventually_ge_atTop (8 / cStar))
  set Xmin : ℝ := max Xas (max Xmu 100) + 1
  have hXmin_gt : Xas < Xmin := by dsimp only [Xmin]; linarith [le_max_left Xas (max Xmu 100)]
  have hXmin_100 : 100 ≤ Xmin := by dsimp only [Xmin]; linarith [le_max_right Xmu 100, le_max_right Xas (max Xmu 100)]
  have hXmin_mu : ∀ x ≥ Xmin, 8 / cStar ≤ muR x := fun x hx =>
    hXmu x (by dsimp only [Xmin] at hx; linarith [le_max_left Xmu 100, le_max_right Xas (max Xmu 100)])
  have hXmin_as : ∀ x ≥ Xmin,
      (PFun (-(x : ℂ))).re ≠ 0 ∧
      DifferentiableAt ℝ RFun x ∧
      DifferentiableAt ℝ (deriv RFun) x ∧
      |RFun x / muR x + gR (phiR x)| < cStar / 4 ∧
      |deriv RFun x / muR x + Real.exp 1 * deriv gR (phiR x)| < cStar / 4 ∧
      |deriv (deriv RFun) x / muR x + Real.exp 1 ^ 2 * deriv (deriv gR) (phiR x)| < cStar / 4 := by
    intro x hx
    have h := hRas x (by linarith)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  -- `phiR` is strictly increasing and continuous on `Ici Xmin`
  have hphi_cont : ContinuousOn phiR (Ici Xmin) := fun x hx =>
    (hasDerivAt_phiR (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  have hphi_strict : StrictMonoOn phiR (Ici Xmin) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici Xmin) hphi_cont fun x hx => ?_
    have hxge : Xmin ≤ x := interior_subset hx
    rw [(hasDerivAt_phiR (by linarith)).deriv]
    have h1 : 1 / (2 * x) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hphi_surj : Ici (phiR Xmin) ⊆ phiR '' Ici Xmin :=
    intermediate_value_Ici hphi_cont tendsto_phiR_atTop
  -- Choose `N0` so `phiR Xmin < 4 * N0 - 1 / 2`
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((phiR Xmin + 1) / 4 + 1)
  have hN0_gt : phiR Xmin < 4 * (N0 : ℝ) - 1 / 2 := by linarith
  -- Endpoint preimages `xL n`, `xR n` for `n ≥ N0`
  have hex_pre : ∀ y : ℝ, 4 * (N0 : ℝ) - 1 / 2 ≤ y → ∃ x ∈ Ici Xmin, phiR x = y := fun y hy =>
    hphi_surj (Set.mem_Ici.mpr (by linarith))
  -- Quarter 1 existence & uniqueness for each `n ≥ N0`
  have hQ1_unique : ∀ n : ℕ, N0 ≤ n →
      ∃ x0 ∈ Ici Xmin,
        4 * (n : ℝ) - 1 / 2 < phiR x0 ∧ phiR x0 < 4 * (n : ℝ) + 1 / 2 ∧
        deriv RFun x0 = 0 ∧
        (∀ x ∈ Ici Xmin, 4 * (n : ℝ) - 1 / 2 ≤ phiR x → phiR x ≤ 4 * (n : ℝ) + 1 / 2 →
          deriv RFun x = 0 → x = x0) ∧
        HasCFLimit (-x0) ∧ IsLocalMin cfValue (-x0) := by
    intro n hn
    have hn_ge : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    obtain ⟨xL, hxL_mem, hxL_phi⟩ := hex_pre (4 * (n : ℝ) - 1 / 2) (by linarith)
    obtain ⟨xR, hxR_mem, hxR_phi⟩ := hex_pre (4 * (n : ℝ) + 1 / 2) (by linarith)
    have hxL_lt_xR : xL < xR := by
      by_contra hle
      have hxRL : xR ≤ xL := not_lt.mp hle
      rcases eq_or_lt_of_le hxRL with rfl | hlt
      · linarith
      · have := hphi_strict hxR_mem hxL_mem hlt; linarith
    have hIcc_sub : Icc xL xR ⊆ Ici Xmin := fun x hx => le_trans hxL_mem hx.1
    have hQ1_props : ∀ x ∈ Icc xL xR,
        3 < 1 + RFun x ∧ deriv (deriv RFun) x < 0 := by
      intro x hx
      have hxge : Xmin ≤ x := hIcc_sub hx
      have hphi_lo : 4 * (n : ℝ) - 1 / 2 ≤ phiR x := by
        rw [← hxL_phi]; exact hphi_strict.monotoneOn hxL_mem hxge hx.1
      have hphi_hi : phiR x ≤ 4 * (n : ℝ) + 1 / 2 := by
        rw [← hxR_phi]; exact hphi_strict.monotoneOn hxge hxR_mem hx.2
      set t : ℝ := phiR x - 4 * (n : ℝ)
      have ht_lo : -1 / 2 ≤ t := by dsimp only [t]; linarith
      have ht_hi : t ≤ 1 / 2 := by dsimp only [t]; linarith
      have hg1 := gR_bounds_on_quarter1 ht_lo ht_hi
      have hphi_eq : phiR x = t + 4 * (n : ℝ) := by dsimp only [t]; ring
      have hg_val : gR (phiR x) ≤ -cStar / 2 := by rw [hphi_eq, gR_add_four_mul_nat]; exact hg1.1
      have hg_d2 : cStar ≤ deriv (deriv gR) (phiR x) := by rw [hphi_eq, deriv2_gR_add_four_mul_nat]; exact hg1.2
      have hxa := hXmin_as x hxge
      have hmu_ge := hXmin_mu x hxge
      have hmu_pos : 0 < muR x := muR_pos x
      constructor
      · have hR_div : cStar / 4 < RFun x / muR x := by
          linarith [(abs_lt.mp hxa.2.2.2.1).1]
        have hR_gt : muR x * (cStar / 4) < RFun x := by
          rwa [lt_div_iff₀ hmu_pos, mul_comm] at hR_div
        have h2 : 2 ≤ muR x * (cStar / 4) := by
          have h1 := mul_le_mul_of_nonneg_right hmu_ge (by positivity : (0 : ℝ) ≤ cStar / 4)
          have h3 : (8 / cStar) * (cStar / 4) = 2 := by field_simp [hcpos.ne']; ring
          linarith
        linarith
      · have hd2_div : deriv (deriv RFun) x / muR x < -Real.exp 1 ^ 2 * cStar + cStar / 4 := by
          have h1 := (abs_lt.mp hxa.2.2.2.2.2).2
          have h2 : Real.exp 1 ^ 2 * cStar ≤ Real.exp 1 ^ 2 * deriv (deriv gR) (phiR x) :=
            mul_le_mul_of_nonneg_left hg_d2 (sq_nonneg _)
          linarith
        have hneg : -Real.exp 1 ^ 2 * cStar + cStar / 4 < 0 := by
          have he2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
          nlinarith
        have hd2_lt : deriv (deriv RFun) x / muR x < 0 := lt_trans hd2_div hneg
        have hmul := mul_neg_of_neg_of_pos hd2_lt hmu_pos
        rwa [div_mul_cancel₀ _ hmu_pos.ne'] at hmul
    have hdR_cont : ContinuousOn (deriv RFun) (Icc xL xR) := fun x hx =>
      (hXmin_as x (hIcc_sub hx)).2.2.1.continuousAt.continuousWithinAt
    have hdR_anti : StrictAntiOn (deriv RFun) (Icc xL xR) :=
      strictAntiOn_of_deriv_neg (convex_Icc xL xR) hdR_cont fun x hx =>
        (hQ1_props x (interior_subset hx)).2
    have hdR_L : 0 < deriv RFun xL := by
      have hxa := hXmin_as xL hxL_mem
      have hgL : deriv gR (phiR xL) ≤ -cStar / 2 := by
        have h1 : phiR xL = (-1 / 2 : ℝ) + 4 * (n : ℝ) := by linarith
        rw [h1, deriv_gR_add_four_mul_nat, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, deriv_gR_neg]
        have := gR_deriv_ge_on_quarter2 (t := 1 / 2) le_rfl (by norm_num)
        linarith
      have hdiv : 0 < deriv RFun xL / muR xL := by
        have h1 := (abs_lt.mp hxa.2.2.2.2.1).1
        have h2 : Real.exp 1 * deriv gR (phiR xL) ≤ Real.exp 1 * (-cStar / 2) :=
          mul_le_mul_of_nonneg_left hgL (Real.exp_pos 1).le
        nlinarith
      exact (div_pos_iff_of_pos_right (muR_pos xL)).mp hdiv
    have hdR_R : deriv RFun xR < 0 := by
      have hxa := hXmin_as xR hxR_mem
      have hgR : cStar / 2 ≤ deriv gR (phiR xR) := by
        have h1 : phiR xR = (1 / 2 : ℝ) + 4 * (n : ℝ) := by linarith
        rw [h1, deriv_gR_add_four_mul_nat]
        exact gR_deriv_ge_on_quarter2 (t := 1 / 2) le_rfl (by norm_num)
      have hdiv : deriv RFun xR / muR xR < 0 := by
        have h1 := (abs_lt.mp hxa.2.2.2.2.1).2
        have h2 : Real.exp 1 * (cStar / 2) ≤ Real.exp 1 * deriv gR (phiR xR) :=
          mul_le_mul_of_nonneg_left hgR (Real.exp_pos 1).le
        nlinarith
      have hmul := mul_neg_of_neg_of_pos hdiv (muR_pos xR)
      rwa [div_mul_cancel₀ _ (muR_pos xR).ne'] at hmul
    have h0_mem : (0 : ℝ) ∈ Icc (deriv RFun xR) (deriv RFun xL) := ⟨hdR_R.le, hdR_L.le⟩
    obtain ⟨x0, hx0_icc, hx0_d0⟩ := intermediate_value_Icc' hxL_lt_xR.le hdR_cont h0_mem
    have hx0_gt_L : xL < x0 := lt_of_le_of_ne hx0_icc.1 (fun h => by rw [← h] at hx0_d0; linarith)
    have hx0_lt_R : x0 < xR := lt_of_le_of_ne hx0_icc.2 (fun h => by rw [h] at hx0_d0; linarith)
    have hx0_mem : x0 ∈ Ici Xmin := hIcc_sub hx0_icc
    have hR_cont : ContinuousOn RFun (Icc xL xR) := fun x hx =>
      (hXmin_as x (hIcc_sub hx)).2.1.continuousAt.continuousWithinAt
    have hR_inc : StrictMonoOn RFun (Icc xL x0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc xL x0) (hR_cont.mono (Icc_subset_Icc_right hx0_icc.2)) fun x hx => ?_
      rw [interior_Icc] at hx
      have := hdR_anti ⟨hx.1.le, le_trans hx.2.le hx0_icc.2⟩ hx0_icc hx.2
      linarith
    have hR_dec : StrictAntiOn RFun (Icc x0 xR) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x0 xR) (hR_cont.mono (Icc_subset_Icc_left hx0_icc.1)) fun x hx => ?_
      rw [interior_Icc] at hx
      have := hdR_anti hx0_icc ⟨le_trans hx0_icc.1 hx.1.le, hx.2.le⟩ hx.1
      linarith
    have hcf_x0 : HasCFLimit (-x0) ∧ cfValue (-x0) = 1 / (1 + RFun x0) := by
      have h1R : 1 + RFun x0 ≠ 0 := by linarith [(hQ1_props x0 hx0_icc).1]
      have hcf := hasCFLimit_and_deriv_of_RFun hXas (lt_of_lt_of_le hXmin_gt hx0_mem)
        (fun t ht => (hRas t ht).2.1) (hXmin_as x0 hx0_mem).2.1
      exact ⟨hcf.1.mpr h1R, (hcf.2 h1R).1⟩
    have hloc_min : IsLocalMin cfValue (-x0) := by
      rw [IsLocalMin, IsMinFilter]
      have hnhds : Ioo (-xR) (-xL) ∈ 𝓝 (-x0) := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      filter_upwards [hnhds] with s hs
      set t : ℝ := -s
      have ht_icc : t ∈ Icc xL xR := ⟨by dsimp only [t]; linarith [hs.2], by dsimp only [t]; linarith [hs.1]⟩
      have ht_mem : t ∈ Ici Xmin := hIcc_sub ht_icc
      have h1R_t : 3 < 1 + RFun t := (hQ1_props t ht_icc).1
      have hcf_t : cfValue s = 1 / (1 + RFun t) := by
        have hcf := hasCFLimit_and_deriv_of_RFun hXas (lt_of_lt_of_le hXmin_gt ht_mem)
          (fun u hu => (hRas u hu).2.1) (hXmin_as t ht_mem).2.1
        have hs_eq : -t = s := by dsimp only [t]; ring
        rw [← hs_eq]
        exact (hcf.2 (by linarith)).1
      have hR_le : RFun t ≤ RFun x0 := by
        rcases le_total t x0 with hle | hge
        · exact hR_inc.monotoneOn ⟨ht_icc.1, hle⟩ ⟨hx0_icc.1, le_rfl⟩ hle
        · exact hR_dec.antitoneOn ⟨le_rfl, hx0_icc.2⟩ ⟨hge, ht_icc.2⟩ hge
      rw [hcf_x0.2, hcf_t]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    refine ⟨x0, hx0_mem, by rw [← hxL_phi]; exact hphi_strict hxL_mem hx0_mem hx0_gt_L,
      by rw [← hxR_phi]; exact hphi_strict hx0_mem hxR_mem hx0_lt_R, hx0_d0, ?_, hcf_x0.1, hloc_min⟩
    intro x hx_mem hphi_lo hphi_hi hdx
    have hx_icc : x ∈ Icc xL xR := by
      constructor
      · by_contra hlt; have := hphi_strict hx_mem hxL_mem (not_le.mp hlt); linarith
      · by_contra hlt; have := hphi_strict hxR_mem hx_mem (not_le.mp hlt); linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hdR_anti hx_icc hx0_icc hlt; linarith
    · have := hdR_anti hx0_icc hx_icc hgt; linarith
  -- Fix `x0_base = xL N0` and the sequence `xSeq k` of unique Quarter-1 minima for `n = N0 + k`
  obtain ⟨xBase, hxBase_mem, hxBase_phi⟩ := hex_pre (4 * (N0 : ℝ) - 1 / 2) le_rfl
  let xSeq : ℕ → ℝ := fun k => Classical.choose (hQ1_unique (N0 + k) (Nat.le_add_right N0 k))
  have hxSeq_spec : ∀ k : ℕ,
      xSeq k ∈ Ici Xmin ∧
      4 * ((N0 + k : ℕ) : ℝ) - 1 / 2 < phiR (xSeq k) ∧
      phiR (xSeq k) < 4 * ((N0 + k : ℕ) : ℝ) + 1 / 2 ∧
      deriv RFun (xSeq k) = 0 ∧
      (∀ x ∈ Ici Xmin, 4 * ((N0 + k : ℕ) : ℝ) - 1 / 2 ≤ phiR x → phiR x ≤ 4 * ((N0 + k : ℕ) : ℝ) + 1 / 2 →
        deriv RFun x = 0 → x = xSeq k) ∧
      HasCFLimit (-(xSeq k)) ∧ IsLocalMin cfValue (-(xSeq k)) :=
    fun k => Classical.choose_spec (hQ1_unique (N0 + k) (Nat.le_add_right N0 k))
  have hxSeq_mono : StrictMono xSeq := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h1 := hxSeq_spec k
    have h2 := hxSeq_spec (k + 1)
    have hphi_lt : phiR (xSeq k) < phiR (xSeq (k + 1)) := by
      have : ((N0 + (k + 1) : ℕ) : ℝ) = ((N0 + k : ℕ) : ℝ) + 1 := by push_cast; ring
      linarith [h1.2.2.1, h2.2.1]
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · rw [heq] at hphi_lt; exact lt_irrefl _ hphi_lt
    · have := hphi_strict h2.1 h1.1 hgt; linarith
  have hxSeq_atTop : Tendsto xSeq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt (max B 0 + 1)
    refine ⟨K, fun k hk => ?_⟩
    have hspec := hxSeq_spec k
    have hphi_le : phiR (xSeq k) ≤ 3 * xSeq k := phiR_le_three_mul (le_trans hXmin_100 hspec.1)
    have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hB_lt : B < (K : ℝ) - 1 := by linarith [le_max_left B 0]
    have h0_lt : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg N0
    have hcast : ((N0 + k : ℕ) : ℝ) = (N0 : ℝ) + (k : ℝ) := by push_cast; ring
    linarith [hspec.2.1]
  refine ⟨-xBase, fun k => -(xSeq k), ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `StrictAnti a`
    intro i j hij
    exact neg_lt_neg (hxSeq_mono hij)
  · -- 2. `Tendsto a atTop atBot`
    exact tendsto_neg_atTop_atBot.comp hxSeq_atTop
  · -- 3. `∀ k, a k < M`
    intro k
    have hspec := hxSeq_spec k
    have hphi_lt : phiR xBase < phiR (xSeq k) := by
      have h0 : (N0 : ℝ) ≤ ((N0 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N0 k
      linarith [hxBase_phi, hspec.2.1]
    have hlt : xBase < xSeq k := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · rw [heq] at hphi_lt; exact lt_irrefl _ hphi_lt
      · have := hphi_strict hspec.1 hxBase_mem hgt; linarith
    exact neg_lt_neg hlt
  · -- 4. Characterization of convergent local minima below `M`
    intro s hs
    constructor
    · rintro ⟨hlim, hmin⟩
      set x : ℝ := -s
      have hx_gt_base : xBase < x := by dsimp only [x]; linarith
      have hx_mem : x ∈ Ici Xmin := le_trans hxBase_mem hx_gt_base.le
      have hphi_gt : 4 * (N0 : ℝ) - 1 / 2 < phiR x := by
        rw [← hxBase_phi]; exact hphi_strict hxBase_mem hx_mem hx_gt_base
      have hcf := hasCFLimit_and_deriv_of_RFun hXas (lt_of_lt_of_le hXmin_gt hx_mem)
        (fun t ht => (hRas t ht).2.1) (hXmin_as x hx_mem).2.1
      have hlim' : HasCFLimit (-x) := by simpa [x] using hlim
      have hmin' : IsLocalMin cfValue (-x) := by simpa [x] using hmin
      have h1R_ne : 1 + RFun x ≠ 0 := hcf.1.mp hlim'
      have hdR_zero : deriv RFun x = 0 := by
        have hzero := hmin'.hasDerivAt_eq_zero (hcf.2 h1R_ne).2
        exact (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 h1R_ne)
      -- Locate period `n = ⌊(phiR x + 1 / 2) / 4⌋ ≥ N0`
      have hq_ge : (N0 : ℝ) ≤ (phiR x + 1 / 2) / 4 := by linarith
      have hfl_ge : (N0 : ℤ) ≤ ⌊(phiR x + 1 / 2) / 4⌋ := Int.le_floor.mpr (by exact_mod_cast hq_ge)
      set n : ℕ := Int.toNat ⌊(phiR x + 1 / 2) / 4⌋
      have hn_cast : (n : ℝ) = (⌊(phiR x + 1 / 2) / 4⌋ : ℝ) := by
        dsimp only [n]; rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      have hn_ge_N0 : N0 ≤ n := by omega
      have hphi_lo : 4 * (n : ℝ) - 1 / 2 ≤ phiR x := by
        have := Int.floor_le ((phiR x + 1 / 2) / 4); linarith
      have hphi_hi : phiR x < 4 * (n : ℝ) + 7 / 2 := by
        have := Int.lt_floor_add_one ((phiR x + 1 / 2) / 4); linarith
      set t : ℝ := phiR x - 4 * (n : ℝ)
      have hphi_eq : phiR x = t + 4 * (n : ℝ) := by dsimp only [t]; ring
      have hxa := hXmin_as x hx_mem
      have hmu_ge := hXmin_mu x hx_mem
      have hmu_pos : 0 < muR x := muR_pos x
      -- Split into the 4 quarters
      by_cases hQ1 : t ≤ 1 / 2
      · -- Quarter 1: unique minimum `xSeq (n - N0)`
        refine ⟨n - N0, ?_⟩
        have hidx : N0 + (n - N0) = n := by omega
        have hspec := hxSeq_spec (n - N0)
        rw [hidx] at hspec
        have hx_eq : x = xSeq (n - N0) :=
          hspec.2.2.2.2.1 x hx_mem hphi_lo (by dsimp only [t] at hQ1; linarith) hdR_zero
        dsimp only [x] at hx_eq
        linarith
      · push Not at hQ1
        by_cases hQ2 : t ≤ 3 / 2
        · -- Quarter 2: `deriv gR t ≥ cStar / 2`, so `deriv RFun x < 0`, contradiction!
          have hg2 : cStar / 2 ≤ deriv gR (phiR x) := by
            rw [hphi_eq, deriv_gR_add_four_mul_nat]
            exact gR_deriv_ge_on_quarter2 hQ1.le hQ2
          have h1 := (abs_lt.mp hxa.2.2.2.2.1).2
          rw [hdR_zero, zero_div, zero_add] at h1
          have h2 : Real.exp 1 * (cStar / 2) ≤ Real.exp 1 * deriv gR (phiR x) :=
            mul_le_mul_of_nonneg_left hg2 (Real.exp_pos 1).le
          nlinarith only [h1, h2, he_gt2, hcpos]
        · push Not at hQ2
          by_cases hQ3 : t ≤ 5 / 2
          · -- Quarter 3: `1 + RFun x < -1` and `deriv (deriv RFun) x > 0` → strict local MAX of `cfValue`, contradiction!
            have hg3_lo : cStar / 2 ≤ gR (phiR x) := by
              have h1 : phiR x = ((t - 2) + 2) + 4 * (n : ℝ) := by dsimp only [t]; ring
              rw [h1, gR_add_four_mul_nat, gR_add_two]
              linarith [(gR_bounds_on_quarter1 (t := t - 2) (by linarith) (by linarith)).1]
            have hg3_d2 : deriv (deriv gR) (phiR x) ≤ -cStar := by
              have h1 : phiR x = ((t - 2) + 2) + 4 * (n : ℝ) := by dsimp only [t]; ring
              rw [h1, deriv2_gR_add_four_mul_nat, deriv2_gR_add_two]
              linarith [(gR_bounds_on_quarter1 (t := t - 2) (by linarith) (by linarith)).2]
            have h1R_neg : 1 + RFun x < -1 := by
              have h1 := (abs_lt.mp hxa.2.2.2.1).2
              have hR_div : RFun x / muR x < -cStar / 4 := by linarith only [h1, hg3_lo]
              have hR_lt : RFun x < muR x * (-cStar / 4) := by
                have := (div_lt_iff₀ hmu_pos).mp hR_div; linarith only [this]
              have h2 : 2 ≤ muR x * (cStar / 4) := by
                have h3 := mul_le_mul_of_nonneg_right hmu_ge (by positivity : (0 : ℝ) ≤ cStar / 4)
                have h4 : (8 / cStar) * (cStar / 4) = 2 := by field_simp [hcpos.ne']; ring
                linarith only [h3, h4]
              linarith only [hR_lt, h2]
            have hd2_pos : 0 < deriv (deriv RFun) x := by
              have h1 := (abs_lt.mp hxa.2.2.2.2.2).1
              have h2 : Real.exp 1 ^ 2 * deriv (deriv gR) (phiR x) ≤ Real.exp 1 ^ 2 * (-cStar) :=
                mul_le_mul_of_nonneg_left hg3_d2 (sq_nonneg _)
              have hdiv : 0 < deriv (deriv RFun) x / muR x := by
                have he2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith only [he_gt2]
                nlinarith only [h1, h2, he2, hcpos]
              exact (div_pos_iff_of_pos_right hmu_pos).mp hdiv
            -- Since `deriv RFun x = 0` and `deriv (deriv RFun) x > 0`, `RFun` strictly increases right of `x`!
            have hslope := hasDerivAt_iff_tendsto_slope.mp hxa.2.2.1.hasDerivAt
            have hgt0 : ∀ᶠ u : ℝ in 𝓝[≠] x, 0 < slope (deriv RFun) x u :=
              hslope.eventually (eventually_gt_nhds hd2_pos)
            have hdR_pos_ev : ∀ᶠ u : ℝ in 𝓝[>] x, 0 < deriv RFun u := by
              filter_upwards [nhdsWithin_mono x (fun u (hu : x < u) => ne_of_gt hu) hgt0,
                self_mem_nhdsWithin] with u hu hux
              rw [slope_def_field, hdR_zero, sub_zero] at hu
              have hmul := mul_pos hu (sub_pos.mpr hux)
              rwa [div_mul_cancel₀ _ (sub_pos.mpr hux).ne'] at hmul
            -- Pick `δ > 0` so on `(x, x + δ]` we have `deriv RFun > 0`, `1 + RFun < 0`, and `cfValue (-u) ≥ cfValue (-x)`
            have hmin_ev : ∀ᶠ u : ℝ in 𝓝 x, cfValue (-x) ≤ cfValue (-u) := by
              have hneg_t : Tendsto (fun u : ℝ => -u) (𝓝 x) (𝓝 (-x)) := continuous_neg.tendsto x
              exact hneg_t.eventually hmin'
            have h1R_ev : ∀ᶠ u : ℝ in 𝓝 x, 1 + RFun u < 0 := by
              have hcont : ContinuousAt (fun u : ℝ => 1 + RFun u) x := continuousAt_const.add hxa.2.1.continuousAt
              exact hcont.eventually (eventually_lt_nhds (by linarith only [h1R_neg]))
            have hcomb : ∀ᶠ u : ℝ in 𝓝[>] x, 0 < deriv RFun u ∧ 1 + RFun u < 0 ∧ cfValue (-x) ≤ cfValue (-u) :=
              hdR_pos_ev.and ((h1R_ev.filter_mono nhdsWithin_le_nhds).and (hmin_ev.filter_mono nhdsWithin_le_nhds))
            rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
            obtain ⟨δ, hδ_pos, hδ⟩ := hcomb
            set y : ℝ := x + δ / 2
            have hxy : x < y := by dsimp only [y]; linarith only [hδ_pos]
            have hR_cont_xy : ContinuousOn RFun (Icc x y) := fun u hu =>
              (hXmin_as u (le_trans hx_mem hu.1)).2.1.continuousAt.continuousWithinAt
            have hR_mono_xy : StrictMonoOn RFun (Icc x y) := by
              refine strictMonoOn_of_deriv_pos (convex_Icc x y) hR_cont_xy fun u hu => ?_
              rw [interior_Icc] at hu
              have hdist : dist u x < δ := by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; dsimp only [y] at hu; linarith only [hu.2, hδ_pos]
              exact (hδ hdist hu.1).1
            have hR_lt : RFun x < RFun y := hR_mono_xy (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
            have hy_dist : dist y x < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]; dsimp only [y]; linarith only [hδ_pos]
            have hy_props := hδ hy_dist hxy
            have hcf_y : cfValue (-y) = 1 / (1 + RFun y) := by
              have hy_mem : y ∈ Ici Xmin := le_trans hx_mem hxy.le
              have hcfy := hasCFLimit_and_deriv_of_RFun hXas (lt_of_lt_of_le hXmin_gt hy_mem)
                (fun u hu => (hRas u hu).2.1) (hXmin_as y hy_mem).2.1
              exact (hcfy.2 hy_props.2.1.ne).1
            have hcf_lt' : 1 / (1 + RFun y) < 1 / (1 + RFun x) := by
              have h1 : 1 / (1 + RFun x) - 1 / (1 + RFun y) =
                  (RFun y - RFun x) / ((1 + RFun x) * (1 + RFun y)) := by
                field_simp [h1R_ne, hy_props.2.1.ne]; ring
              have hpos : 0 < (RFun y - RFun x) / ((1 + RFun x) * (1 + RFun y)) :=
                div_pos (sub_pos.mpr hR_lt) (mul_pos_of_neg_of_neg (by linarith only [h1R_neg]) hy_props.2.1)
              linarith only [h1, hpos]
            rw [hcf_y, (hcf.2 h1R_ne).1] at hy_props
            linarith only [hcf_lt', hy_props.2.2]
          · -- Quarter 4: `t ∈ (5/2, 7/2)`, so `t - 2 ∈ (1/2, 3/2)` → `deriv gR t ≤ -cStar / 2`, so `deriv RFun x > 0`, contradiction!
            push Not at hQ3
            have hg4 : deriv gR (phiR x) ≤ -cStar / 2 := by
              have h1 : phiR x = ((t - 2) + 2) + 4 * (n : ℝ) := by dsimp only [t]; ring
              rw [h1, deriv_gR_add_four_mul_nat, deriv_gR_add_two]
              have := gR_deriv_ge_on_quarter2 (t := t - 2) (by linarith only [hQ3]) (by dsimp only [t]; linarith only [hphi_hi])
              linarith only [this]
            have h1 := (abs_lt.mp hxa.2.2.2.2.1).1
            rw [hdR_zero, zero_div, zero_add] at h1
            have h2 : Real.exp 1 * deriv gR (phiR x) ≤ Real.exp 1 * (-cStar / 2) :=
              mul_le_mul_of_nonneg_left hg4 (Real.exp_pos 1).le
            nlinarith only [h1, h2, he_gt2, hcpos]
    · rintro ⟨k, rfl⟩
      exact ⟨(hxSeq_spec k).2.2.2.2.2.1, (hxSeq_spec k).2.2.2.2.2.2⟩
  · -- 5. Spacing `a k - a (k + 1) = xSeq (k + 1) - xSeq k → 4 / Real.exp 1`
    have hrem_zero : Tendsto (fun k : ℕ => phiR (xSeq k) - 4 * ((N0 + k : ℕ) : ℝ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨Xε, hXε, hRε⟩ := RFun_C2_asymptotic (cStar * ε) (by positivity)
      obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hxSeq_atTop) Xε
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hspec := hxSeq_spec k
      set t : ℝ := phiR (xSeq k) - 4 * ((N0 + k : ℕ) : ℝ)
      have ht_lo : -1 / 2 ≤ t := by dsimp only [t]; linarith [hspec.2.1]
      have ht_hi : t ≤ 1 / 2 := by dsimp only [t]; linarith [hspec.2.2.1]
      have hR_k := hRε (xSeq k) (hK k hk)
      have hdg_small : |deriv gR t| < cStar * ε := by
        have h1 := hR_k.2.2.2.2.2.1
        rw [hspec.2.2.2.1, zero_div, zero_add, abs_mul, abs_of_pos (Real.exp_pos 1)] at h1
        have hphi_eq : phiR (xSeq k) = t + 4 * ((N0 + k : ℕ) : ℝ) := by dsimp only [t]; ring
        rw [hphi_eq, deriv_gR_add_four_mul_nat] at h1
        have h2 : |deriv gR t| ≤ Real.exp 1 * |deriv gR t| := by nlinarith [abs_nonneg (deriv gR t)]
        linarith
      -- MVT on `deriv gR` between `0` and `t`
      have hdg_ge : cStar * |t| ≤ |deriv gR t| := by
        rcases eq_or_ne t 0 with ht0 | htne
        · simp [ht0]
        · rcases lt_or_gt_of_ne htne with hneg | hpos
          · have hmvt := exists_hasDerivAt_eq_slope (deriv gR) (deriv (deriv gR)) hneg
              (fun u _ => (gR_C2_bounds u).2.1.continuousAt.continuousWithinAt)
              (fun u _ => (gR_C2_bounds u).2.1.hasDerivAt)
            obtain ⟨c, hc, hceq⟩ := hmvt
            have hc_d2 : cStar ≤ deriv (deriv gR) c :=
              (gR_bounds_on_quarter1 (by linarith [hc.1]) (by linarith [hc.2])).2
            rw [deriv_gR_zero, zero_sub, zero_sub, neg_div_neg_eq] at hceq
            have hmul : deriv gR t = deriv (deriv gR) c * t := by
              rw [hceq, div_mul_cancel₀ _ hneg.ne]
            rw [hmul, abs_mul, abs_of_pos (by linarith : 0 < deriv (deriv gR) c)]
            exact mul_le_mul_of_nonneg_right hc_d2 (abs_nonneg t)
          · have hmvt := exists_hasDerivAt_eq_slope (deriv gR) (deriv (deriv gR)) hpos
              (fun u _ => (gR_C2_bounds u).2.1.continuousAt.continuousWithinAt)
              (fun u _ => (gR_C2_bounds u).2.1.hasDerivAt)
            obtain ⟨c, hc, hceq⟩ := hmvt
            have hc_d2 : cStar ≤ deriv (deriv gR) c :=
              (gR_bounds_on_quarter1 (by linarith [hc.1]) (by linarith [hc.2])).2
            rw [deriv_gR_zero, sub_zero, sub_zero] at hceq
            have hmul : deriv gR t = deriv (deriv gR) c * t := by
              rw [hceq, div_mul_cancel₀ _ hpos.ne']
            rw [hmul, abs_mul, abs_of_pos (by linarith : 0 < deriv (deriv gR) c)]
            exact mul_le_mul_of_nonneg_right hc_d2 (abs_nonneg t)
      have : cStar * |t| < cStar * ε := lt_of_le_of_lt hdg_ge hdg_small
      exact lt_of_mul_lt_mul_left this hcpos.le
    have hphi_diff : Tendsto (fun k : ℕ => phiR (xSeq (k + 1)) - phiR (xSeq k)) atTop (𝓝 4) := by
      have hshift : Tendsto (fun k : ℕ => phiR (xSeq (k + 1)) - 4 * ((N0 + (k + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
        hrem_zero.comp (tendsto_add_atTop_nat 1)
      have hsub := (tendsto_const_nhds (x := (4 : ℝ))).add (hshift.sub hrem_zero)
      have hlim : (4 : ℝ) + (0 - 0) = 4 := by norm_num
      rw [hlim] at hsub
      refine hsub.congr fun k => ?_
      push_cast; ring
    have hmvt_ex : ∀ k : ℕ, ∃ ξ ∈ Ioo (xSeq k) (xSeq (k + 1)),
        Real.exp 1 - 1 / (2 * ξ) = (phiR (xSeq (k + 1)) - phiR (xSeq k)) / (xSeq (k + 1) - xSeq k) := by
      intro k
      have hlt : xSeq k < xSeq (k + 1) := hxSeq_mono (Nat.lt_succ_self k)
      have hx_ge : 100 ≤ xSeq k := le_trans hXmin_100 (Set.mem_Ici.mp (hxSeq_spec k).1)
      exact exists_hasDerivAt_eq_slope phiR (fun t => Real.exp 1 - 1 / (2 * t)) hlt
        (fun t ht => (hasDerivAt_phiR (by linarith only [hx_ge, ht.1])).continuousAt.continuousWithinAt)
        (fun t ht => hasDerivAt_phiR (by linarith only [hx_ge, ht.1]))
    let ξSeq : ℕ → ℝ := fun k => Classical.choose (hmvt_ex k)
    have hξ_spec : ∀ k : ℕ, ξSeq k ∈ Ioo (xSeq k) (xSeq (k + 1)) ∧
        Real.exp 1 - 1 / (2 * ξSeq k) = (phiR (xSeq (k + 1)) - phiR (xSeq k)) / (xSeq (k + 1) - xSeq k) :=
      fun k => Classical.choose_spec (hmvt_ex k)
    have hξ_atTop : Tendsto ξSeq atTop atTop :=
      tendsto_atTop_mono (fun k => (hξ_spec k).1.1.le) hxSeq_atTop
    have hslope_tendsto : Tendsto (fun k : ℕ => Real.exp 1 - 1 / (2 * ξSeq k)) atTop (𝓝 (Real.exp 1)) := by
      have h1 : Tendsto (fun k : ℕ => 1 / (2 * ξSeq k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hξ_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa using tendsto_const_nhds.sub h1
    have hdiv_tendsto := hphi_diff.div hslope_tendsto (Real.exp_pos 1).ne'
    refine hdiv_tendsto.congr fun k => ?_
    have hlt : xSeq k < xSeq (k + 1) := hxSeq_mono (Nat.lt_succ_self k)
    have hdiff_ne : xSeq (k + 1) - xSeq k ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hξ_ge : 100 ≤ ξSeq k := le_trans hXmin_100 (le_trans (hxSeq_spec k).1 (hξ_spec k).1.1.le)
    have hslope_ne : Real.exp 1 - 1 / (2 * ξSeq k) ≠ 0 := by
      have h1 : 1 / (2 * ξSeq k) ≤ 1 / 200 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hmul : (Real.exp 1 - 1 / (2 * ξSeq k)) * (xSeq (k + 1) - xSeq k) =
        phiR (xSeq (k + 1)) - phiR (xSeq k) := by
      rw [(hξ_spec k).2, div_mul_cancel₀ _ hdiff_ne]
    calc (phiR (xSeq (k + 1)) - phiR (xSeq k)) / (Real.exp 1 - 1 / (2 * ξSeq k))
        = xSeq (k + 1) - xSeq k := by rw [← hmul, mul_div_cancel_left₀ _ hslope_ne]
      _ = -xSeq k - -xSeq (k + 1) := by ring

end OMA.P_mo_448408

theorem OMA.solution : type_of% @OMA.S_mo_448408.main := OMA.P_mo_448408.main_proof
