import OMAStatements.S_mo_269453
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_269453.Pf
open OMA.S_mo_269453

theorem norm_term (q ξ : ℂ) (hξ : ‖ξ‖ = 1) (k : ℕ) (v : ℕ × ℕ) :
    ‖term q ξ k v‖ = (‖q‖ ^ (v.1 + 1)) ^ v.2 / v.2 * ((v.2 : ℝ) ^ k / k.factorial) := by
  simp [term, norm_div, norm_mul, norm_pow, hξ]

theorem pow_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m d : ℕ) (hd : d ≠ 0) :
    (r ^ (m + 1)) ^ d ≤ r ^ m * r ^ d := by
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_of_le_one hr0 hr1
  have : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  nlinarith

theorem bnd1 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m d k : ℕ) :
    (r ^ (m + 1)) ^ d / d * ((d : ℝ) ^ k / k.factorial) ≤ r ^ m * ((d : ℝ) ^ k * r ^ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, div_zero, zero_mul]
    positivity
  have hX : 0 ≤ (r ^ (m + 1)) ^ d := by positivity
  have hdk : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
  have h1 : (r ^ (m + 1)) ^ d / d ≤ (r ^ (m + 1)) ^ d :=
    div_le_self hX (by exact_mod_cast hd)
  have h2 : (d : ℝ) ^ k / k.factorial ≤ (d : ℝ) ^ k :=
    div_le_self hdk (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
  have h3 := pow_bound r hr0 hr1 m d (by omega)
  calc (r ^ (m + 1)) ^ d / d * ((d : ℝ) ^ k / k.factorial)
      ≤ (r ^ (m + 1)) ^ d * (d : ℝ) ^ k :=
        mul_le_mul h1 h2 (by positivity) hX
    _ ≤ (r ^ m * r ^ d) * (d : ℝ) ^ k := mul_le_mul_of_nonneg_right h3 hdk
    _ = r ^ m * ((d : ℝ) ^ k * r ^ d) := by ring

theorem summ_term (q ξ : ℂ) (hq : ‖q‖ < 1) (hξ : ‖ξ‖ = 1) (k : ℕ) :
    Summable (term q ξ k) := by
  have hg : Summable (fun v : ℕ × ℕ => ‖q‖ ^ v.1 * ((v.2 : ℝ) ^ k * ‖q‖ ^ v.2)) := by
    apply Summable.mul_of_nonneg (f := fun m : ℕ => ‖q‖ ^ m)
      (g := fun d : ℕ => (d : ℝ) ^ k * ‖q‖ ^ d)
    · exact summable_geometric_of_lt_one (norm_nonneg _) hq
    · exact summable_pow_mul_geometric_of_norm_lt_one k (by simpa using hq)
    · intro m; positivity
    · intro d; positivity
  refine Summable.of_norm_bounded hg (fun v => ?_)
  rw [norm_term q ξ hξ]
  exact bnd1 _ (norm_nonneg _) hq.le _ _ _

noncomputable def S (q w : ℂ) : ℂ := ∑' v : ℕ × ℕ, (w * q ^ (v.1 + 1)) ^ v.2 / v.2

theorem lemA (q w : ℂ) (hq : ‖q‖ < 1) (hw : ‖w‖ * ‖q‖ < 1) :
    HasSum (fun m : ℕ => -Complex.log (1 - w * q ^ (m + 1))) (S q w) := by
  set t := ‖w‖ * ‖q‖ with ht
  have hg : Summable (fun v : ℕ × ℕ => ‖q‖ ^ v.1 * t ^ v.2) := by
    apply Summable.mul_of_nonneg (f := fun m : ℕ => ‖q‖ ^ m) (g := fun d : ℕ => t ^ d)
    · exact summable_geometric_of_lt_one (norm_nonneg _) hq
    · exact summable_geometric_of_lt_one (by positivity) hw
    · intro m; positivity
    · intro d; positivity
  have hf : Summable (fun v : ℕ × ℕ => (w * q ^ (v.1 + 1)) ^ v.2 / v.2) := by
    refine Summable.of_norm_bounded hg (fun v => ?_)
    obtain ⟨m, d⟩ := v
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, div_zero]; positivity
    have e : (‖w‖ * ‖q‖ ^ (m + 1)) ^ d = t ^ d * (‖q‖ ^ m) ^ d := by
      rw [ht, ← mul_pow]; ring
    rw [e]
    have h1 : (‖q‖ ^ m) ^ d ≤ ‖q‖ ^ m := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_mul_of_pos_right m hd)
    have hX : 0 ≤ t ^ d * (‖q‖ ^ m) ^ d := by positivity
    calc t ^ d * (‖q‖ ^ m) ^ d / d ≤ t ^ d * (‖q‖ ^ m) ^ d :=
          div_le_self hX (by exact_mod_cast hd)
      _ ≤ t ^ d * ‖q‖ ^ m := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖q‖ ^ m * t ^ d := by ring
  have hfib : ∀ m : ℕ, HasSum (fun d : ℕ => (w * q ^ (m + 1)) ^ d / d)
      (-Complex.log (1 - w * q ^ (m + 1))) := by
    intro m
    apply Complex.hasSum_taylorSeries_neg_log
    rw [norm_mul, norm_pow]
    calc ‖w‖ * ‖q‖ ^ (m + 1) ≤ ‖w‖ * ‖q‖ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
      _ < 1 := hw
  exact hf.hasSum.prod_fiberwise (fun m => hfib m)


theorem hasSum_cexp (x : ℂ) : HasSum (fun n => x ^ n / (n.factorial : ℂ)) (Complex.exp x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem hasSum_rexp (x : ℝ) : HasSum (fun n => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem bnd2 (r s : ℝ) (hr0 : 0 ≤ r) (hs : 0 ≤ s) (m d k : ℕ) :
    (r ^ (m + 1)) ^ d / d * ((d : ℝ) ^ k / k.factorial) * s ^ k ≤
      (d : ℝ) * (r ^ (m + 1)) ^ d * (((d : ℝ) * s) ^ k / k.factorial) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, div_zero, zero_mul, le_refl]
  have hX : 0 ≤ (r ^ (m + 1)) ^ d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (r ^ (m + 1)) ^ d / d ≤ (d : ℝ) * (r ^ (m + 1)) ^ d := by
    calc (r ^ (m + 1)) ^ d / d ≤ (r ^ (m + 1)) ^ d := div_le_self hX hd1
      _ ≤ (d : ℝ) * (r ^ (m + 1)) ^ d := le_mul_of_one_le_left hX hd1
  have e : (d : ℝ) ^ k / k.factorial * s ^ k = ((d : ℝ) * s) ^ k / k.factorial := by
    rw [mul_pow]; ring
  rw [mul_assoc, e]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem lemB (q ξ z : ℂ) (hq : ‖q‖ < 1) (hξ : ‖ξ‖ = 1) (hρ : ‖q‖ * Real.exp ‖z‖ < 1) :
    HasSum (fun k => coeff q ξ k * z ^ k) (S q (ξ * Complex.exp z)) := by
  set r := ‖q‖ with hr
  set s := ‖z‖ with hs
  set ρ := r * Real.exp s with hρdef
  let U : (ℕ × ℕ) × ℕ → ℂ := fun p => term q ξ p.2 p.1 * z ^ p.2
  let N : (ℕ × ℕ) × ℕ → ℝ := fun p =>
    (p.1.2 : ℝ) * (r ^ (p.1.1 + 1)) ^ p.1.2 * (((p.1.2 : ℝ) * s) ^ p.2 / p.2.factorial)
  have hN0 : 0 ≤ N := fun p => by positivity
  have hfibN : ∀ v : ℕ × ℕ, HasSum (fun k => N (v, k))
      ((v.2 : ℝ) * (r ^ (v.1 + 1)) ^ v.2 * Real.exp ((v.2 : ℝ) * s)) :=
    fun v => (hasSum_rexp _).mul_left _
  have hg : Summable (fun v : ℕ × ℕ => r ^ v.1 * ((v.2 : ℝ) ^ 1 * ρ ^ v.2)) := by
    apply Summable.mul_of_nonneg (f := fun m : ℕ => r ^ m)
      (g := fun d : ℕ => (d : ℝ) ^ 1 * ρ ^ d)
    · exact summable_geometric_of_lt_one (norm_nonneg _) hq
    · exact summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg (by positivity)]; exact hρ)
    · intro m; positivity
    · intro d; positivity
  have hN : Summable N := by
    refine (summable_prod_of_nonneg hN0).2 ⟨fun v => (hfibN v).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun v => tsum_nonneg (fun k => hN0 _)) (fun v => ?_) hg
    rw [(hfibN v).tsum_eq]
    obtain ⟨m, d⟩ := v
    simp only
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, zero_mul]; positivity
    rw [Real.exp_nat_mul, ← mul_assoc, mul_assoc (d : ℝ), ← mul_pow, pow_one]
    have e : r ^ (m + 1) * Real.exp s = r ^ m * ρ := by rw [hρdef]; ring
    rw [e, mul_pow]
    have h1 : (r ^ m) ^ d ≤ r ^ m := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_mul_of_pos_right m hd)
    calc (d : ℝ) * ((r ^ m) ^ d * ρ ^ d) = ((d : ℝ) * ρ ^ d) * (r ^ m) ^ d := by ring
      _ ≤ ((d : ℝ) * ρ ^ d) * r ^ m := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r ^ m * d * ρ ^ d := by ring
  have hU : Summable U := by
    refine Summable.of_norm_bounded hN (fun p => ?_)
    obtain ⟨⟨m, d⟩, k⟩ := p
    simp only [U, N, norm_mul, norm_pow]
    rw [norm_term q ξ hξ]
    exact bnd2 r s (norm_nonneg _) (norm_nonneg _) m d k
  have hUs : Summable (fun p : ℕ × (ℕ × ℕ) => U (p.2, p.1)) :=
    (Equiv.prodComm (ℕ × ℕ) ℕ).symm.summable_iff.mpr hU |>.congr (fun _ => rfl)
  -- inner sums over k
  have hfibU : ∀ v : ℕ × ℕ, HasSum (fun k => U (v, k))
      ((ξ * Complex.exp z * q ^ (v.1 + 1)) ^ v.2 / v.2) := by
    intro v
    have h := (hasSum_cexp ((v.2 : ℂ) * z)).mul_left
      ((ξ * q ^ (v.1 + 1)) ^ v.2 / v.2)
    have e1 : (fun k => U (v, k)) = fun k => (ξ * q ^ (v.1 + 1)) ^ v.2 / v.2 *
        (((v.2 : ℂ) * z) ^ k / (k.factorial : ℂ)) := by
      funext k
      simp only [U, term]
      rw [mul_pow]; ring
    have e2 : (ξ * Complex.exp z * q ^ (v.1 + 1)) ^ v.2 / v.2 =
        (ξ * q ^ (v.1 + 1)) ^ v.2 / v.2 * Complex.exp ((v.2 : ℂ) * z) := by
      rw [Complex.exp_nat_mul]; ring
    rw [e1, e2]
    exact h
  have hfibU' : ∀ k : ℕ, HasSum (fun v => U (v, k)) (coeff q ξ k * z ^ k) := by
    intro k
    show HasSum (fun v => term q ξ k v * z ^ k) (coeff q ξ k * z ^ k)
    unfold coeff
    exact (summ_term q ξ hq hξ k).hasSum.mul_right (z ^ k)
  have hT1 : HasSum (fun v : ℕ × ℕ => (ξ * Complex.exp z * q ^ (v.1 + 1)) ^ v.2 / v.2)
      (∑' p, U p) := hU.hasSum.prod_fiberwise hfibU
  have hT2 : HasSum (fun k => coeff q ξ k * z ^ k) (∑' p : ℕ × (ℕ × ℕ), U (p.2, p.1)) :=
    hUs.hasSum.prod_fiberwise (fun k => hfibU' k)
  have e : ∑' p : ℕ × (ℕ × ℕ), U (p.2, p.1) = ∑' p, U p :=
    (Equiv.prodComm (ℕ × ℕ) ℕ).symm.tsum_eq U
  rw [e] at hT2
  unfold S
  rw [hT1.tsum_eq]
  exact hT2


theorem one_sub_ne (x : ℂ) (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at hx
  exact lt_irrefl _ hx

theorem norm_mul_pow_lt (w q : ℂ) (hq : ‖q‖ < 1) (hw : ‖w‖ * ‖q‖ < 1) (m : ℕ) :
    ‖w * q ^ (m + 1)‖ < 1 := by
  rw [norm_mul, norm_pow]
  calc ‖w‖ * ‖q‖ ^ (m + 1) ≤ ‖w‖ * ‖q‖ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
    _ < 1 := hw

theorem exp_factor (q W : ℂ) (hq : ‖q‖ < 1) (h1 : ‖Complex.exp W‖ * ‖q‖ < 1)
    (h2 : ‖Complex.exp (-W)‖ * ‖q‖ < 1) (m : ℕ) :
    Complex.exp (Complex.log (1 - Complex.exp W * q ^ (m + 1)) +
      Complex.log (1 - Complex.exp (-W) * q ^ (m + 1)) - 2 * Complex.log (1 - 1 * q ^ (m + 1)))
      = factor q W m := by
  have n1 := one_sub_ne _ (norm_mul_pow_lt _ q hq h1 m)
  have n2 := one_sub_ne _ (norm_mul_pow_lt _ q hq h2 m)
  have n0 := one_sub_ne _ (norm_mul_pow_lt 1 q hq (by simpa using hq) m)
  rw [Complex.exp_sub, Complex.exp_add, two_mul, Complex.exp_add, Complex.exp_log n1,
    Complex.exp_log n2, Complex.exp_log n0]
  unfold factor
  rw [one_mul]
  ring

theorem norm_exp_le (W z a : ℂ) (hW : W = a + z) (ha : a.re = 0) :
    ‖Complex.exp W‖ ≤ Real.exp ‖z‖ ∧ ‖Complex.exp (-W)‖ ≤ Real.exp ‖z‖ := by
  have hz := Complex.abs_re_le_norm z
  rw [Complex.norm_exp, Complex.norm_exp, hW, Complex.neg_re, Complex.add_re, ha, zero_add]
  constructor
  · exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hz)
  · exact Real.exp_le_exp.mpr (le_trans (neg_le_abs _) hz)

theorem solution' : ∀ q : ℂ, ‖q‖ < 1 →
      (∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ k, Summable (term q ξ k)) ∧
      ∀ a z : ℂ, a.re = 0 → ‖q‖ * Real.exp ‖z‖ < 1 →
        Summable (fun k => coeff q (Complex.exp a) k * z^k) ∧
        Summable (fun k => coeff q (Complex.exp (-a)) k * (-z)^k) ∧
        Multipliable (factor q (a+z)) ∧
        theta q (a+z) =
          (Complex.exp ((a+z)/2) - Complex.exp (-(a+z)/2)) *
          Complex.exp (2 * coeff q 1 0 - series q (Complex.exp a) z -
            series q (Complex.exp (-a)) (-z)) := by
  intro q hq
  refine ⟨fun ξ hξ k => summ_term q ξ hq hξ k, fun a z ha hρ => ?_⟩
  have hea : ‖Complex.exp a‖ = 1 := by rw [Complex.norm_exp, ha, Real.exp_zero]
  have hena : ‖Complex.exp (-a)‖ = 1 := by
    rw [Complex.norm_exp, Complex.neg_re, ha, neg_zero, Real.exp_zero]
  have hB1 := lemB q (Complex.exp a) z hq hea hρ
  have hB2 := lemB q (Complex.exp (-a)) (-z) hq hena (by rwa [norm_neg])
  have hB0 := lemB q 1 0 hq (by simp) (by simpa using hq)
  refine ⟨hB1.summable, hB2.summable, ?_⟩
  set W := a + z with hW
  obtain ⟨hn1, hn2⟩ := norm_exp_le W z a hW ha
  have h1 : ‖Complex.exp W‖ * ‖q‖ < 1 := by
    calc ‖Complex.exp W‖ * ‖q‖ ≤ Real.exp ‖z‖ * ‖q‖ :=
          mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)
      _ < 1 := by rw [mul_comm]; exact hρ
  have h2 : ‖Complex.exp (-W)‖ * ‖q‖ < 1 := by
    calc ‖Complex.exp (-W)‖ * ‖q‖ ≤ Real.exp ‖z‖ * ‖q‖ :=
          mul_le_mul_of_nonneg_right hn2 (norm_nonneg _)
      _ < 1 := by rw [mul_comm]; exact hρ
  have hA1 := lemA q (Complex.exp W) hq h1
  have hA2 := lemA q (Complex.exp (-W)) hq h2
  have hA0 := lemA q 1 hq (by simpa using hq)
  have hsum := ((hA0.mul_left 2).sub hA1).sub hA2
  have hprod := hsum.cexp
  have hfun : (Complex.exp ∘ fun m : ℕ => 2 * -Complex.log (1 - 1 * q ^ (m + 1)) -
      -Complex.log (1 - Complex.exp W * q ^ (m + 1)) -
      -Complex.log (1 - Complex.exp (-W) * q ^ (m + 1))) = factor q W := by
    funext m
    rw [Function.comp_apply, ← exp_factor q W hq h1 h2 m]
    congr 1
    ring
  rw [hfun] at hprod
  refine ⟨hprod.multipliable, ?_⟩
  unfold theta
  rw [hprod.tprod_eq]
  congr 2
  have e1 : series q (Complex.exp a) z = S q (Complex.exp W) := by
    unfold series
    rw [hB1.tsum_eq, hW, Complex.exp_add]
  have e2 : series q (Complex.exp (-a)) (-z) = S q (Complex.exp (-W)) := by
    unfold series
    rw [hB2.tsum_eq, ← Complex.exp_add, hW, neg_add]
  have e0 : coeff q 1 0 = S q 1 := by
    have hs : HasSum (fun k => coeff q 1 k * (0 : ℂ) ^ k) (coeff q 1 0) := by
      have := hasSum_single (f := fun k => coeff q 1 k * (0 : ℂ) ^ k) 0
        (fun k hk => by simp [zero_pow hk])
      simpa using this
    have := hs.unique hB0
    rw [this, Complex.exp_zero, one_mul]
  rw [e1, e2, e0]

end OMA.S_mo_269453.Pf

theorem OMA.solution : type_of% @OMA.S_mo_269453.main := OMA.S_mo_269453.Pf.solution'
