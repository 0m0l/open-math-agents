import OMAReductions.R_mo_281138_R1
import Mathlib

/-! Random arithmetic formulas, MathOverflow 281138. Original statement,
reduction and proof: LeftToSolve receipts 28114, 28113 and 28112.
The two exponential-tail hypotheses also exclude separated quantiles
for discontinuous limiting laws. -/

open Filter Set OMA.S_mo_281138
open scoped Topology

namespace FormulaQuantiles

/-- If an affine threshold has positive limiting mass at x, every threshold
strictly to its right in the convergence set S already has limiting mass
at least one. S can be the continuity points of a limiting CDF. -/
theorem no_separated_quantiles (D : ℕ → ℝ → ℝ) (mon : ∀ n, Monotone (D n))
    (below : ∀ n t, t < 0 → D n t = 0) {u a b : ℕ → ℝ}
    (G : ℝ → ℝ) {S : Set ℝ} (growth : Tendsto u atTop atTop)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n in atTop, 1-ε < D n (Real.exp (B*u n)))
    (tail : ∀ B : ℝ, 0 < B → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, D n (Real.exp (B*u n)) ≤ 1-δ)
    (limit : ∀ z ∈ S, Tendsto (fun n => D n (b n+a n*z)) atTop (𝓝 (G z)))
    (top : Tendsto G atTop (𝓝 1)) (cofinal : ∃ᶠ z in atTop, z ∈ S)
    {x y : ℝ} (xs : x ∈ S) (ys : y ∈ S) (xy : x < y) (hx : 0 < G x) :
    1 ≤ G y := by
  by_contra! hy
  let mid := (1 + G y)/2
  obtain ⟨B, hB, typical⟩ := tight (1-mid) (by dsimp [mid]; linarith)
  obtain ⟨δ, hδ, rare⟩ := tail (B+1) (by linarith)
  obtain ⟨z, zs, hz, hzMass⟩ := (cofinal.and_eventually ((eventually_ge_atTop y).and
    (top.eventually_const_lt (show 1-δ < 1 by linarith)))).exists
  let r := (z-y)/(y-x)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hz) (sub_pos.mpr xy).le
  have hrz : r*(y-x) = z-y := div_mul_cancel₀ _ (sub_ne_zero.mpr xy.ne')
  have far := (Real.tendsto_exp_atTop.comp growth).eventually_ge_atTop (r+1)
  suffices h : ∀ᶠ _ : ℕ in atTop, False from h.exists.elim fun _ h => h
  filter_upwards [(limit x xs).eventually_const_lt hx,
    (limit y ys).eventually_lt_const (show G y < mid by dsimp [mid]; linarith),
    (limit z zs).eventually_const_lt hzMass, typical, far, rare] with n pos small high low large upper
  have left : 0 ≤ b n+a n*x := by
    by_contra! h
    simp [below n _ h] at pos
  have right : b n+a n*y ≤ Real.exp (B*u n) := by
    by_contra! h
    linarith [mon n h.le]
  have extrap : b n+a n*z ≤ Real.exp ((B+1)*u n) := by
    rw [add_mul, one_mul, Real.exp_add]
    calc
      _ = (b n+a n*y) + r*((b n+a n*y)-(b n+a n*x)) := by linear_combination -(a n)*hrz
      _ ≤ Real.exp (B*u n)*(r+1) := by nlinarith [mul_le_mul_of_nonneg_left right hr, mul_nonneg hr left]
      _ ≤ _ := mul_le_mul_of_nonneg_left large (Real.exp_pos _).le
  exact (not_lt_of_ge ((mon n extrap).trans upper)) high

end FormulaQuantiles

theorem OMA.solution : OMA.R_mo_281138_R1.H1 := by
  classical
  rintro u growth tight tail ⟨a,b,F,_,mono,cont,bot,top,limit⟩
  have attains (t : ℝ) (h : 0 < t) (h' : t < 1) :=
    mem_range_of_exists_le_of_exists_ge cont (bot.eventually_le_const h).exists
      (top.eventually_const_le h').exists
  obtain ⟨x,hx⟩ := attains (1/3) (by norm_num) (by norm_num)
  obtain ⟨y,hy⟩ := attains (2/3) (by norm_num) (by norm_num)
  have xy : x < y := mono.reflect_lt (by rw [hx, hy]; norm_num)
  have h := FormulaQuantiles.no_separated_quantiles (fun n => cdf (fiber leaves n) value) (by
    intro n p q hpq
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs, h.trans hpq⟩) (by
    intro n t ht
    simp [cdf, fun s => not_le.mpr (ht.trans_le (Nat.cast_nonneg (value s)))])
    F (S := univ) growth tight tail (fun z _ => limit z) top
    (Eventually.of_forall (fun z : ℝ => mem_univ z)).frequently (mem_univ x) (mem_univ y) xy (by rw [hx]; norm_num)
  linarith
