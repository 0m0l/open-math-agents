import OMAStatements.S_mo_512381

-- The Gamma reformulation is from Bazin's answer, https://mathoverflow.net/a/512656.
-- Compare Euler products in blocks, without derivative or trigonometric estimates.
open Filter Topology Real Finset

namespace BetaBlocks

private noncomputable def term (a b : ℝ) (i : ℕ) :=
  (1 + a + b + i) * (1 + (i : ℝ)) / ((1 + a + i) * (1 + b + i))

-- Take the ratio of four Euler limits. The powers and factorials cancel.
private theorem limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun m => ∏ i ∈ range m, term a b i) atTop
      (𝓝 (Gamma (1+a) * Gamma (1+b) / Gamma (1+a+b))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := ((GammaSeq_tendsto_Gamma (1+a)).mul (GammaSeq_tendsto_Gamma (1+b))).div
    ((GammaSeq_tendsto_Gamma (1+a+b)).mul (GammaSeq_tendsto_Gamma 1))
    (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne' (Gamma_pos_of_pos (by norm_num)).ne')
  rw [Gamma_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp (u : ℝ) (hu : 0 < u) :
      0 < ∏ j ∈ range (m+1), (u + j) := prod_pos fun _ _ => by positivity
  have e : (m : ℝ)^(1+a) * (m : ℝ)^(1+b) = (m : ℝ)^(1+a+b) * (m : ℝ)^(1:ℝ) := by
    rw [← Real.rpow_add hm', ← Real.rpow_add hm']; ring_nf
  simp only [Pi.div_apply, GammaSeq, term, prod_div_distrib, prod_mul_distrib]
  field_simp [(hp _ (by positivity : 0 < 1+a+b)).ne', (hp 1 one_pos).ne',
    (hp _ (by positivity : 0 < 1+a)).ne', (hp _ (by positivity : 0 < 1+b)).ne']
  exact e

-- For every positive a,b the normalized Gamma ratio at (n*a,n*b) is at
-- most the nth power of its value at (a,b). The mth block at scale n
-- corresponds to points m+(i+1)/n, all at most m+1.
theorem scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (hn : 0 < n) :
    Gamma (1+n*a) * Gamma (1+n*b) / Gamma (1+n*a+n*b) ≤
      (Gamma (1+a) * Gamma (1+b) / Gamma (1+a+b))^n := by
  have ht : Tendsto (fun m : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hn) tendsto_id
  apply le_of_tendsto_of_tendsto'
    ((limit (show 0 < (n:ℝ)*a by positivity) (show 0 < (n:ℝ)*b by positivity)).comp ht)
    ((limit ha hb).pow n)
  intro m
  simp only [Function.comp_apply]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, prod_range_add, prod_range_succ, mul_pow]
    apply mul_le_mul ih _ (prod_nonneg fun _ _ => by unfold term; positivity)
      (pow_nonneg (prod_nonneg fun _ _ => by unfold term; positivity) _)
    have h : ∏ _i ∈ range n, term a b m = term a b m ^ n := by simp
    rw [← h]
    apply prod_le_prod (fun _ _ => by unfold term; positivity)
    intro i hi
    have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast (mem_range.mp hi)
    unfold term
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hi'))
      (show 0 ≤ (n:ℝ)*(1+m) + (1+(m:ℝ)*n+i) + n*(a+b) by positivity)]

end BetaBlocks

theorem OMA.solution : type_of% @OMA.S_mo_512381.main := by
  intro n x hn hx hx'
  have hy : 0 < 1-x := by linarith
  have h := BetaBlocks.scale hx hy n (by omega)
  rw [show 1+(n:ℝ)*x+n*(1-x) = 1+n by ring, show (1:ℝ)+x+(1-x)=2 by ring,
    show Gamma 2 = 1 by norm_num, div_one, add_comm 1 x, Gamma_add_one hx.ne',
    add_comm 1 (1-x), Gamma_add_one hy.ne',
    show x * Gamma x * ((1-x) * Gamma (1-x)) = (1-x)*(π*x/sin (π*x)) by
      rw [show x * Gamma x * ((1-x) * Gamma (1-x)) =
        (1-x)*x*(Gamma x * Gamma (1-x)) by ring, Gamma_mul_Gamma_one_sub]; ring, mul_pow] at h
  refine le_trans ?_ h
  rw [show 2+(n:ℝ) = (1+n)+1 by ring, Gamma_add_one (by positivity)]
  apply le_of_eq
  field_simp
  ring
