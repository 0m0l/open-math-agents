import OMAStatements.S_mo_134121
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X276W1B

open OMA.S_mo_134121

variable {n : ℕ}

theorem left_zero (X : Cells n) : left X 0 = 1 := by
  simp [left]

theorem left_succ (X : Cells n) (i : Fin n) : left X i.succ = X i := by
  simp [left]

theorem right_last (X : Cells n) : right X (Fin.last n) = 1 := by
  simp [right]

theorem right_castSucc (X : Cells n) (i : Fin n) : right X i.castSucc = X i := by
  simp [right]

theorem left_pos (X : Cells n) (h : ∀ i, 0 < X i) (e : Fin (n+1)) : 0 < left X e := by
  induction e using Fin.cases with
  | zero => rw [left_zero]; norm_num
  | succ i => rw [left_succ]; exact h i

theorem right_pos (X : Cells n) (h : ∀ i, 0 < X i) (e : Fin (n+1)) : 0 < right X e := by
  induction e using Fin.lastCases with
  | last => rw [right_last]; norm_num
  | cast i => rw [right_castSucc]; exact h i

theorem lm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < lm a b := by
  unfold lm
  split_ifs with h
  · exact ha
  · rcases lt_or_gt_of_ne h with h1 | h1
    · have := Real.log_lt_log ha h1
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · have := Real.log_lt_log hb h1
      exact div_pos (by linarith) (by linarith)

theorem lm_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lm a b * (Real.log a - Real.log b) = a - b := by
  unfold lm
  split_ifs with h
  · subst h; simp
  · have hl : Real.log a - Real.log b ≠ 0 := by
      intro h0
      apply h
      have : Real.log a = Real.log b := by linarith
      exact Real.log_injOn_pos ha hb this
    field_simp

theorem mobility_nonneg (d : ℝ) (hd : 0 < d) (X : Cells n) (h : ∀ i, 0 < X i)
    (e : Fin (n+1)) : 0 ≤ mobility d X e := by
  unfold mobility
  split_ifs
  · exact le_refl _
  · exact (mul_pos hd (lm_pos (left_pos X h e) (right_pos X h e))).le

theorem mobility_pos (d : ℝ) (hd : 0 < d) (X : Cells n) (h : ∀ i, 0 < X i)
    (e : Fin (n+1)) (h0 : e ≠ 0) (hl : e ≠ Fin.last n) : 0 < mobility d X e := by
  unfold mobility
  rw [if_neg (by tauto)]
  exact mul_pos hd (lm_pos (left_pos X h e) (right_pos X h e))

theorem cost_pos {v a s : ℝ} (hv : 0 < v) (ha : 0 < a) (hs : 0 < s) : 0 < cost v a s := by
  unfold cost; positivity

theorem resistance_pos {v κ : ℝ} (hv : 0 < v) (hκ : 0 < κ) (X S : Cells n)
    (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (e : Fin (n+1)) : 0 < resistance v κ X S e := by
  unfold resistance
  have := cost_pos hv (left_pos X hX e) (left_pos S hS e)
  have := cost_pos hv (right_pos X hX e) (right_pos S hS e)
  linarith

theorem damping_pos {τ w R g : ℝ} (hτ : 0 < τ) (hw : 0 ≤ w) (hR : 0 ≤ R) :
    0 < damping τ w R g := by
  unfold damping
  have : 0 ≤ τ * w * R * (1 + |g|) := by positivity
  linarith

theorem transfer_abs {τ w R g : ℝ} (hτ : 0 < τ) (hw : 0 ≤ w) (hR : 0 < R) :
    |transfer τ w R g| * R < 1 := by
  have hD := damping_pos (g := g) hτ hw hR.le
  unfold transfer
  rw [abs_div, abs_of_pos hD, div_mul_eq_mul_div, div_lt_one hD]
  unfold damping
  rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_nonneg hw]
  have : 0 ≤ τ * w * R := by positivity
  nlinarith [abs_nonneg g]

theorem transfer_edge {τ w R g : ℝ} (hτ : 0 < τ) (hw : 0 ≤ w) (hR : 0 ≤ R) :
    R * (transfer τ w R g)^2 ≤ transfer τ w R g * g - τ * w * (g / damping τ w R g)^2 := by
  have hD := damping_pos (g := g) hτ hw hR
  unfold transfer
  have key : transfer τ w R g * g - τ * w * (g / damping τ w R g)^2 =
      R * (1 + |g|) * (τ * w * g / damping τ w R g)^2 := by
    unfold transfer
    field_simp
    unfold damping
    ring
  unfold transfer at key
  rw [key]
  have : 0 ≤ R * (τ * w * g / damping τ w R g) ^ 2 := by positivity
  nlinarith [abs_nonneg g]

theorem entropy_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    entropy y ≤ entropy x + (Real.log x + 1) * (y - x) + (y - x)^2 / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have key : y * (Real.log y - Real.log x) ≤ y * (y / x - 1) := mul_le_mul_of_nonneg_left h hy.le
  have e : (y - x)^2 / x = y * (y / x - 1) - y + x := by field_simp; ring
  unfold entropy
  rw [e]
  nlinarith [key]

theorem sum_parts (μ : Cells n) (F : Edges n) :
    ∑ i : Fin n, μ i * (F i.castSucc - F i.succ) =
      ∑ e, F e * (Fin.snoc (α := fun _ => ℝ) μ 0 e - Fin.cons (α := fun _ => ℝ) 0 μ e) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (f := fun e => F e * Fin.snoc (α := fun _ => ℝ) μ 0 e),
    Fin.sum_univ_succ (f := fun e => F e * Fin.cons (α := fun _ => ℝ) 0 μ e)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, mul_zero,
    add_zero, zero_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem sum_parts' (μ : Cells n) (F : Edges n) :
    ∑ i : Fin n, μ i * (F i.castSucc + F i.succ) =
      ∑ e, F e * (Fin.snoc (α := fun _ => ℝ) μ 0 e + Fin.cons (α := fun _ => ℝ) 0 μ e) := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (f := fun e => F e * Fin.snoc (α := fun _ => ℝ) μ 0 e),
    Fin.sum_univ_succ (f := fun e => F e * Fin.cons (α := fun _ => ℝ) 0 μ e)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, mul_zero,
    add_zero, zero_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem cumulative_zero (ρ : Cells n) : cumulative ρ 0 = 0 := by
  simp [cumulative]

theorem cumulative_succ (ρ : Cells n) (i : Fin n) :
    cumulative ρ i.succ = cumulative ρ i.castSucc + ρ i := by
  simp [cumulative, Fin.induction_succ]

theorem cumulative_add (ρ δ : Cells n) (e : Fin (n+1)) :
    cumulative (ρ + δ) e = cumulative ρ e + cumulative δ e := by
  induction e using Fin.induction with
  | zero => simp [cumulative_zero]
  | succ i ih => rw [cumulative_succ, cumulative_succ, cumulative_succ, ih]; simp; ring

theorem cumulative_advance (A : Edges n) (hA : A 0 = 0) (e : Fin (n+1)) :
    cumulative (fun i => A i.castSucc - A i.succ) e = - A e := by
  induction e using Fin.induction with
  | zero => rw [cumulative_zero, hA]; simp
  | succ i ih => rw [cumulative_succ, ih]; ring

theorem centered_sum (A : Edges n) : ∑ e, centered A e = 0 := by
  unfold centered mean
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem centered_add (A B : Edges n) (e : Fin (n+1)) :
    centered (A + B) e = centered A e + centered B e := by
  unfold centered mean
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem centered_sq_le (A : Edges n) : ∑ e, (centered A e)^2 ≤ ∑ e, (A e)^2 := by
  have h0 := centered_sum A
  have h1 : ∑ e, (centered A e)^2 = ∑ e, centered A e * A e - mean A * ∑ e, centered A e := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _; unfold centered; ring
  have h2 : ∑ e, centered A e * A e = ∑ e, (A e)^2 - mean A * ∑ e, A e := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _; unfold centered; ring
  have h3 : ∑ e, A e = ((n:ℝ)+1) * mean A := by
    unfold mean; field_simp
  rw [h1, h0, h2, h3]
  have : 0 ≤ ((n:ℝ)+1) * mean A * mean A := by
    have : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
    have := mul_self_nonneg (mean A)
    nlinarith
  nlinarith

theorem electric_add (κ U : ℝ) (ρ δ : Cells n) :
    electric κ U (ρ + δ) = electric κ U ρ +
      ∑ e, (κ * centered (cumulative ρ) e - U) * cumulative δ e +
      κ / 2 * ∑ e, (centered (cumulative δ) e)^2 := by
  have hc : cumulative (ρ + δ) = cumulative ρ + cumulative δ := by
    funext e; rw [cumulative_add]; rfl
  have hlin : ∑ e, centered (cumulative ρ) e * centered (cumulative δ) e =
      ∑ e, centered (cumulative ρ) e * cumulative δ e := by
    have : ∑ e, centered (cumulative ρ) e * centered (cumulative δ) e =
        ∑ e, centered (cumulative ρ) e * cumulative δ e -
          mean (cumulative δ) * ∑ e, centered (cumulative ρ) e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _
      show _ = _ * (cumulative δ e) - _
      unfold centered; ring
    rw [this, centered_sum]; ring
  unfold electric
  rw [hc]
  simp only [centered_add, Pi.add_apply]
  rw [Finset.mul_sum]
  have : ∀ e, κ / 2 * (centered (cumulative ρ) e + centered (cumulative δ) e) ^ 2 -
      U * (cumulative ρ e + cumulative δ e) =
      (κ / 2 * centered (cumulative ρ) e ^ 2 - U * cumulative ρ e) +
      (κ * (centered (cumulative ρ) e * centered (cumulative δ) e) - U * cumulative δ e) +
      κ / 2 * centered (cumulative δ) e ^ 2 := by intro e; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hlin]
  congr 2
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]

theorem chem_right (X S : Cells n) (e : Fin (n+1)) :
    chem (right X e) (right S e) =
      Fin.snoc (α := fun _ => ℝ) (fun i => chem (X i) (S i)) 0 e := by
  induction e using Fin.lastCases with
  | last => rw [right_last, right_last]; simp [chem]
  | cast i => rw [right_castSucc, right_castSucc]; simp

theorem chem_left (X S : Cells n) (e : Fin (n+1)) :
    chem (left X e) (left S e) =
      Fin.cons (α := fun _ => ℝ) 0 (fun i => chem (X i) (S i)) e := by
  induction e using Fin.cases with
  | zero => rw [left_zero, left_zero]; simp [chem]
  | succ i => rw [left_succ, left_succ]; simp

theorem coef_le {v κ : ℝ} (hv : 0 < v) (X S : Cells n)
    (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (e : Fin (n+1)) :
    Fin.snoc (α := fun _ => ℝ) (fun i => 2 / X i + 4 * v / S i) 0 e +
      Fin.cons (α := fun _ => ℝ) 0 (fun i => 2 / X i + 4 * v / S i) e + κ ≤
      resistance v κ X S e := by
  have h1 : Fin.cons (α := fun _ => ℝ) 0 (fun i => 2 / X i + 4 * v / S i) e ≤
      cost v (left X e) (left S e) := by
    induction e using Fin.cases with
    | zero => rw [left_zero, left_zero]; simp [cost]; positivity
    | succ i =>
      rw [left_succ, left_succ]; simp only [Fin.cons_succ, cost]
      have := hX i; have := hS i
      have : 2 / X i ≤ 4 / X i := by gcongr; norm_num
      have : 4 * (1 / X i + v / S i) = 4 / X i + 4 * v / S i := by ring
      linarith
  have h2 : Fin.snoc (α := fun _ => ℝ) (fun i => 2 / X i + 4 * v / S i) 0 e ≤
      cost v (right X e) (right S e) := by
    induction e using Fin.lastCases with
    | last => rw [right_last, right_last]; simp [cost]; positivity
    | cast i =>
      rw [right_castSucc, right_castSucc]; simp only [Fin.snoc_castSucc, cost]
      have := hX i; have := hS i
      have : 2 / X i ≤ 4 / X i := by gcongr; norm_num
      have : 4 * (1 / X i + v / S i) = 4 / X i + 4 * v / S i := by ring
      linarith
  unfold resistance
  linarith

theorem small_of_cost {v p s a : ℝ} (hv : 0 < v) (hp : 0 < p) (hs : 0 < s)
    (h : |a| * cost v p s < 1) : 4 * |a| < p ∧ 4 * v * |a| < s := by
  unfold cost at h
  have ha := abs_nonneg a
  have e1 : |a| * (4 * (1 / p + v / s)) = 4 * |a| / p + 4 * v * |a| / s := by ring
  rw [e1] at h
  have h1 : 0 ≤ 4 * |a| / p := by positivity
  have h2 : 0 ≤ 4 * v * |a| / s := by positivity
  constructor
  · have : 4 * |a| / p < 1 := by linarith
    rwa [div_lt_one hp] at this
  · have : 4 * v * |a| / s < 1 := by linarith
    rwa [div_lt_one hs] at this

theorem adj_bound {τ d v κ : ℝ} (hτ : 0 < τ) (hd : 0 < d) (hv : 0 < v) (hκ : 0 < κ)
    (X S : Cells n) (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (H : Edges n) (i : Fin n) :
    |flux τ d v κ X S H i.castSucc| * cost v (X i) (S i) < 1 ∧
    |flux τ d v κ X S H i.succ| * cost v (X i) (S i) < 1 := by
  have hR := resistance_pos hv hκ X S hX hS
  have hw := mobility_nonneg d hd X hX
  constructor
  · have h := transfer_abs (g := force X S H i.castSucc) hτ (hw i.castSucc) (hR i.castSucc)
    have hle : cost v (X i) (S i) ≤ resistance v κ X S i.castSucc := by
      unfold resistance
      rw [right_castSucc, right_castSucc]
      have := cost_pos hv (left_pos X hX i.castSucc) (left_pos S hS i.castSucc)
      linarith
    calc |flux τ d v κ X S H i.castSucc| * cost v (X i) (S i)
        ≤ |flux τ d v κ X S H i.castSucc| * resistance v κ X S i.castSucc :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ < 1 := h
  · have h := transfer_abs (g := force X S H i.succ) hτ (hw i.succ) (hR i.succ)
    have hle : cost v (X i) (S i) ≤ resistance v κ X S i.succ := by
      unfold resistance
      rw [left_succ, left_succ]
      have := cost_pos hv (right_pos X hX i.succ) (right_pos S hS i.succ)
      linarith
    calc |flux τ d v κ X S H i.succ| * cost v (X i) (S i)
        ≤ |flux τ d v κ X S H i.succ| * resistance v κ X S i.succ :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ < 1 := h

theorem node_le {v p q s a1 a2 b1 b2 : ℝ} (hv : 0 < v) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hp' : 0 < p + (a1 - a2)) (hq' : 0 < q + (b1 - b2))
    (hs' : 0 < s - v * ((a1 - a2) + (b1 - b2))) :
    entropy (p + (a1 - a2)) + entropy (q + (b1 - b2)) +
      entropy (s - v * ((a1 - a2) + (b1 - b2))) / v ≤
    entropy p + entropy q + entropy s / v +
      (Real.log p - Real.log s) * (a1 - a2) + (Real.log q - Real.log s) * (b1 - b2) +
      (2 / p + 4 * v / s) * (a1^2 + a2^2) + (2 / q + 4 * v / s) * (b1^2 + b2^2) := by
  have e1 := entropy_le hp hp'
  have e2 := entropy_le hq hq'
  have e3 := entropy_le hs hs'
  have e3' : entropy (s - v * ((a1 - a2) + (b1 - b2))) / v ≤
      (entropy s + (Real.log s + 1) * (s - v * ((a1 - a2) + (b1 - b2)) - s) +
        (s - v * ((a1 - a2) + (b1 - b2)) - s) ^ 2 / s) / v :=
    div_le_div_of_nonneg_right e3 hv.le
  have e4 : (entropy s + (Real.log s + 1) * (s - v * ((a1 - a2) + (b1 - b2)) - s) +
        (s - v * ((a1 - a2) + (b1 - b2)) - s) ^ 2 / s) / v =
      entropy s / v - (Real.log s + 1) * ((a1 - a2) + (b1 - b2)) +
        v * ((a1 - a2) + (b1 - b2))^2 / s := by
    field_simp; ring
  have q1 : (p + (a1 - a2) - p) ^ 2 / p ≤ 2 / p * (a1^2 + a2^2) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hp.le
    nlinarith [sq_nonneg (a1 + a2)]
  have q2 : (q + (b1 - b2) - q) ^ 2 / q ≤ 2 / q * (b1^2 + b2^2) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hq.le
    nlinarith [sq_nonneg (b1 + b2)]
  have q3 : v * ((a1 - a2) + (b1 - b2))^2 / s ≤ 4 * v / s * (a1^2 + a2^2 + b1^2 + b2^2) := by
    rw [div_mul_eq_mul_div, mul_assoc]
    apply div_le_div_of_nonneg_right _ hs.le
    have hc : ((a1 - a2) + (b1 - b2))^2 ≤ 4 * (a1^2 + a2^2 + b1^2 + b2^2) := by
      nlinarith [sq_nonneg (a1 + a2), sq_nonneg (a1 - b1), sq_nonneg (a1 + b2),
        sq_nonneg (a2 + b1), sq_nonneg (a2 - b2), sq_nonneg (b1 + b2)]
    nlinarith [mul_le_mul_of_nonneg_left hc hv.le]
  linarith [e1, e2, e3', e4, q1, q2, q3]

end OMA.X276W1B

namespace OMA.X276W1B
open OMA.S_mo_134121

theorem part_limit {n : ℕ} (d v κ : ℝ) (S : Cells n) (X : Cells n) (H : Edges n)
    (hX : ∀ i, 0 < X i) (e : Fin (n+1)) (he0 : e ≠ 0) (hel : e ≠ Fin.last n) :
    Tendsto (fun τ => flux τ d v κ X S H e / τ) (𝓝[>] 0)
      (𝓝 (d * ((left X e - right X e) + lm (left X e) (right X e) *
        (Real.log (right S e) - Real.log (left S e) - H e)))) := by
  have hw : mobility d X e = d * lm (left X e) (right X e) := by
    unfold mobility; rw [if_neg (by tauto)]
  set w := mobility d X e
  set R := resistance v κ X S e
  set g := force X S H e
  have hc : ContinuousAt (fun τ : ℝ => w * g / (1 + τ * w * R * (1 + |g|))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have hlim := hc.tendsto
  have h0 : w * g / (1 + 0 * w * R * (1 + |g|)) =
      d * ((left X e - right X e) + lm (left X e) (right X e) *
        (Real.log (right S e) - Real.log (left S e) - H e)) := by
    simp only [zero_mul, add_zero, div_one]
    have hlm := lm_mul_log (left_pos X hX e) (right_pos X hX e)
    rw [hw]
    simp only [g, force, chem]
    linear_combination d * hlm
  rw [h0] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : τ ≠ 0 := ne_of_gt hτ
  show w * g / (1 + τ * w * R * (1 + |g|)) = transfer τ w R g / τ
  unfold transfer damping
  rw [div_right_comm]
  congr 1
  rw [mul_assoc, mul_div_cancel_left₀ _ hτ']

theorem loss_nonneg {n : ℕ} {τ d v κ : ℝ} (hτ : 0 < τ) (hd : 0 < d) (X S : Cells n)
    (hX : ∀ i, 0 < X i) (H : Edges n) : 0 ≤ loss τ d v κ X S H := by
  unfold loss
  apply Finset.sum_nonneg
  intro e _
  have := mobility_nonneg d hd X hX e
  positivity

theorem loss_zero_iff {n : ℕ} {τ d v κ : ℝ} (hτ : 0 < τ) (hd : 0 < d) (hv : 0 < v)
    (hκ : 0 < κ) (X S : Cells n)
    (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (H : Edges n) :
    loss τ d v κ X S H = 0 ↔ flux τ d v κ X S H = 0 := by
  unfold loss
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by
    have := mobility_nonneg d hd X hX e
    positivity)]
  simp only [Finset.mem_univ, true_implies, funext_iff, Pi.zero_apply]
  apply forall_congr'
  intro e
  have hD := damping_pos (g := force X S H e) hτ (mobility_nonneg d hd X hX e)
    (resistance_pos hv hκ X S hX hS e).le
  unfold flux transfer
  simp [hτ.ne', hD.ne', mul_eq_zero, div_eq_zero_iff]

end OMA.X276W1B

namespace OMA.X276W1B
open OMA.S_mo_134121

theorem energy_step {n : ℕ} (P N : Cells n) (d v κ U τ : ℝ) (hd : 0 < d) (hv : 0 < v)
    (hκ : 0 < κ) (hτ : 0 < τ) (hP : ∀ i, 0 < P i) (hN : ∀ i, 0 < N i)
    (hS : ∀ i, 0 < free v P N i)
    (hP' : ∀ i, 0 < advance P (flux τ d v κ P (free v P N) (field κ U P N)) i)
    (hN' : ∀ i, 0 < advance N (flux τ d v κ N (free v P N) (-field κ U P N)) i)
    (hS' : ∀ i, 0 < free v (advance P (flux τ d v κ P (free v P N) (field κ U P N)))
      (advance N (flux τ d v κ N (free v P N) (-field κ U P N))) i)
    (hA0 : flux τ d v κ P (free v P N) (field κ U P N) 0 = 0)
    (hB0 : flux τ d v κ N (free v P N) (-field κ U P N) 0 = 0) :
    energy v κ U (advance P (flux τ d v κ P (free v P N) (field κ U P N)))
      (advance N (flux τ d v κ N (free v P N) (-field κ U P N))) +
      (loss τ d v κ P (free v P N) (field κ U P N) +
        loss τ d v κ N (free v P N) (-field κ U P N)) ≤ energy v κ U P N := by
  set S := free v P N with hSdef
  set E := field κ U P N with hEdef
  set A := flux τ d v κ P S E with hAdef
  set B := flux τ d v κ N S (-E) with hBdef
  -- node inequality
  have hnode : ∀ i, entropy (advance P A i) + entropy (advance N B i) +
      entropy (free v (advance P A) (advance N B) i) / v ≤
      entropy (P i) + entropy (N i) + entropy (S i) / v +
      chem (P i) (S i) * (A i.castSucc - A i.succ) +
      chem (N i) (S i) * (B i.castSucc - B i.succ) +
      (2 / P i + 4 * v / S i) * ((A i.castSucc)^2 + (A i.succ)^2) +
      (2 / N i + 4 * v / S i) * ((B i.castSucc)^2 + (B i.succ)^2) := by
    intro i
    have e1 : free v (advance P A) (advance N B) i =
        S i - v * ((A i.castSucc - A i.succ) + (B i.castSucc - B i.succ)) := by
      simp only [hSdef, free, advance]; ring
    have h1 := hP' i
    have h2 := hN' i
    have h3 := hS' i
    rw [e1] at h3 ⊢
    exact node_le hv (hP i) (hN i) (hS i) h1 h2 h3
  -- summation by parts for the linear terms
  have hlinP : ∑ i : Fin n, chem (P i) (S i) * (A i.castSucc - A i.succ) =
      ∑ e, A e * (- force P S E e - E e) := by
    rw [sum_parts]
    apply Finset.sum_congr rfl; intro e _
    rw [← chem_right, ← chem_left]
    unfold force; ring
  have hlinN : ∑ i : Fin n, chem (N i) (S i) * (B i.castSucc - B i.succ) =
      ∑ e, B e * (- force N S (-E) e + E e) := by
    rw [sum_parts]
    apply Finset.sum_congr rfl; intro e _
    rw [← chem_right, ← chem_left]
    unfold force; simp only [Pi.neg_apply]; ring
  have hqP : ∑ i : Fin n, (2 / P i + 4 * v / S i) * ((A i.castSucc)^2 + (A i.succ)^2) =
      ∑ e, (A e)^2 * (Fin.snoc (α := fun _ => ℝ) (fun i => 2 / P i + 4 * v / S i) 0 e +
        Fin.cons (α := fun _ => ℝ) 0 (fun i => 2 / P i + 4 * v / S i) e) :=
    sum_parts' (fun i => 2 / P i + 4 * v / S i) (fun e => (A e)^2)
  have hqN : ∑ i : Fin n, (2 / N i + 4 * v / S i) * ((B i.castSucc)^2 + (B i.succ)^2) =
      ∑ e, (B e)^2 * (Fin.snoc (α := fun _ => ℝ) (fun i => 2 / N i + 4 * v / S i) 0 e +
        Fin.cons (α := fun _ => ℝ) 0 (fun i => 2 / N i + 4 * v / S i) e) :=
    sum_parts' (fun i => 2 / N i + 4 * v / S i) (fun e => (B e)^2)
  -- electric part
  have hρ : advance P A - advance N B =
      (P - N) + (fun i => (A - B) i.castSucc - (A - B) i.succ) := by
    funext i; simp only [advance, Pi.sub_apply, Pi.add_apply]; ring
  have hcum : ∀ e, cumulative (fun i => (A - B) i.castSucc - (A - B) i.succ) e =
      -(A e - B e) := by
    intro e
    rw [cumulative_advance (A - B) (by simp [hA0, hB0])]
    rfl
  have hel := electric_add κ U (P - N) (fun i => (A - B) i.castSucc - (A - B) i.succ)
  rw [← hρ] at hel
  have hsq := centered_sq_le (cumulative (fun i => (A - B) i.castSucc - (A - B) i.succ))
  simp only [hcum] at hel hsq
  have hlinE : ∑ e, (κ * centered (cumulative (P - N)) e - U) * -(A e - B e) =
      ∑ e, E e * (A e - B e) := by
    apply Finset.sum_congr rfl; intro e _
    simp only [hEdef, field]; ring
  rw [hlinE] at hel
  -- node sums
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hnode i)
  simp only [Finset.sum_add_distrib] at hsum
  rw [hlinP, hlinN, hqP, hqN] at hsum
  -- per edge
  have hedge : ∑ e, A e * (- force P S E e - E e) + ∑ e, B e * (- force N S (-E) e + E e) +
      ∑ e, (A e)^2 * (Fin.snoc (α := fun _ => ℝ) (fun i => 2 / P i + 4 * v / S i) 0 e +
        Fin.cons (α := fun _ => ℝ) 0 (fun i => 2 / P i + 4 * v / S i) e) +
      ∑ e, (B e)^2 * (Fin.snoc (α := fun _ => ℝ) (fun i => 2 / N i + 4 * v / S i) 0 e +
        Fin.cons (α := fun _ => ℝ) 0 (fun i => 2 / N i + 4 * v / S i) e) +
      ∑ e, E e * (A e - B e) + κ / 2 * ∑ e, (-(A e - B e))^2 ≤
      -(loss τ d v κ P S E + loss τ d v κ N S (-E)) := by
    unfold loss
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro e _
    have hPpos : ∀ i, 0 < P i := hP
    have cP := coef_le (κ := κ) hv P S hP hS e
    have cN := coef_le (κ := κ) hv N S hN hS e
    have eP := transfer_edge (g := force P S E e) hτ (mobility_nonneg d hd P hP e)
      (resistance_pos hv hκ P S hP hS e).le
    have eN := transfer_edge (g := force N S (-E) e) hτ (mobility_nonneg d hd N hN e)
      (resistance_pos hv hκ N S hN hS e).le
    have hAe : A e = transfer τ (mobility d P e) (resistance v κ P S e) (force P S E e) := rfl
    have hBe : B e = transfer τ (mobility d N e) (resistance v κ N S e) (force N S (-E) e) :=
      rfl
    rw [← hAe] at eP
    rw [← hBe] at eN
    have m1 := mul_le_mul_of_nonneg_left cP (sq_nonneg (A e))
    have m2 := mul_le_mul_of_nonneg_left cN (sq_nonneg (B e))
    have m3 : κ / 2 * (-(A e - B e))^2 ≤ κ * ((A e)^2 + (B e)^2) := by
      have := mul_le_mul_of_nonneg_left (sq_nonneg (A e + B e)) hκ.le
      nlinarith
    linarith [m1, m2, m3, eP, eN]
  have hsq' := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ κ / 2)
  unfold energy
  rw [hel]
  simp only [Finset.sum_add_distrib]
  linarith [hsum, hedge, hsq']

end OMA.X276W1B

theorem OMA.solution : type_of% @OMA.S_mo_134121.main := by
  intro n P N d v κ U hd hv hκ hphys S E
  have hP : ∀ i, 0 < P i := fun i => (hphys i).1
  have hN : ∀ i, 0 < N i := fun i => (hphys i).2.1
  have hS : ∀ i, 0 < S i := fun i => (hphys i).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ∑ e, OMA.S_mo_134121.field κ U P N e = _
    unfold OMA.S_mo_134121.field
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, OMA.X276W1B.centered_sum]
    simp
  · intro i
    show OMA.S_mo_134121.field κ U P N i.castSucc - OMA.S_mo_134121.field κ U P N i.succ = _
    unfold OMA.S_mo_134121.field OMA.S_mo_134121.centered
    rw [OMA.X276W1B.cumulative_succ]
    simp only [Pi.sub_apply]
    ring
  · intro X H hX e he0 hel
    exact OMA.X276W1B.part_limit d v κ S X H hX e he0 hel
  · intro τ hτ A B P' N' D
    have hw0 : ∀ (X : OMA.S_mo_134121.Cells n), OMA.S_mo_134121.mobility d X 0 = 0 := by
      intro X; simp [OMA.S_mo_134121.mobility]
    have hwl : ∀ (X : OMA.S_mo_134121.Cells n),
        OMA.S_mo_134121.mobility d X (Fin.last n) = 0 := by
      intro X; simp [OMA.S_mo_134121.mobility]
    have hA0 : A 0 = 0 := by
      show OMA.S_mo_134121.transfer _ _ _ _ = 0
      rw [hw0]; simp [OMA.S_mo_134121.transfer]
    have hAl : A (Fin.last n) = 0 := by
      show OMA.S_mo_134121.transfer _ _ _ _ = 0
      rw [hwl]; simp [OMA.S_mo_134121.transfer]
    have hB0 : B 0 = 0 := by
      show OMA.S_mo_134121.transfer _ _ _ _ = 0
      rw [hw0]; simp [OMA.S_mo_134121.transfer]
    have hBl : B (Fin.last n) = 0 := by
      show OMA.S_mo_134121.transfer _ _ _ _ = 0
      rw [hwl]; simp [OMA.S_mo_134121.transfer]
    -- positivity
    have hbound : ∀ i, 0 < P' i ∧ 0 < N' i ∧ 0 < OMA.S_mo_134121.free v P' N' i := by
      intro i
      obtain ⟨a1, a2⟩ := OMA.X276W1B.adj_bound hτ hd hv hκ P S hP hS E i
      obtain ⟨b1, b2⟩ := OMA.X276W1B.adj_bound hτ hd hv hκ N S hN hS (-E) i
      obtain ⟨a1p, a1s⟩ := OMA.X276W1B.small_of_cost hv (hP i) (hS i) a1
      obtain ⟨a2p, a2s⟩ := OMA.X276W1B.small_of_cost hv (hP i) (hS i) a2
      obtain ⟨b1p, b1s⟩ := OMA.X276W1B.small_of_cost hv (hN i) (hS i) b1
      obtain ⟨b2p, b2s⟩ := OMA.X276W1B.small_of_cost hv (hN i) (hS i) b2
      have hA1 : A i.castSucc = OMA.S_mo_134121.flux τ d v κ P S E i.castSucc := rfl
      have hA2 : A i.succ = OMA.S_mo_134121.flux τ d v κ P S E i.succ := rfl
      have hB1 : B i.castSucc = OMA.S_mo_134121.flux τ d v κ N S (-E) i.castSucc := rfl
      have hB2 : B i.succ = OMA.S_mo_134121.flux τ d v κ N S (-E) i.succ := rfl
      rw [← hA1] at a1p a1s
      rw [← hA2] at a2p a2s
      rw [← hB1] at b1p b1s
      rw [← hB2] at b2p b2s
      have eP : P' i = P i + (A i.castSucc - A i.succ) := rfl
      have eN : N' i = N i + (B i.castSucc - B i.succ) := rfl
      have eS : OMA.S_mo_134121.free v P' N' i =
          S i - v * ((A i.castSucc - A i.succ) + (B i.castSucc - B i.succ)) := by
        show 1 - v * (P' i + N' i) = 1 - v * (P i + N i) - _
        rw [eP, eN]; ring
      have k1 := le_abs_self (A i.castSucc)
      have k2 := neg_abs_le (A i.succ)
      have k3 := le_abs_self (B i.castSucc)
      have k4 := neg_abs_le (B i.succ)
      have k5 := neg_abs_le (A i.castSucc)
      have k6 := le_abs_self (A i.succ)
      have k7 := neg_abs_le (B i.castSucc)
      have k8 := le_abs_self (B i.succ)
      refine ⟨?_, ?_, ?_⟩
      · rw [eP]; linarith
      · rw [eN]; linarith
      · rw [eS]
        have : v * ((A i.castSucc - A i.succ) + (B i.castSucc - B i.succ)) ≤
            v * (|A i.castSucc| + |A i.succ| + |B i.castSucc| + |B i.succ|) := by
          apply mul_le_mul_of_nonneg_left _ hv.le
          linarith
        linarith
    refine ⟨⟨hA0, hAl, hB0, hBl⟩, hbound, ?_, ?_, ?_, ?_, ?_⟩
    · show ∑ i, (P i + (A i.castSucc - A i.succ)) = _
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 := Fin.sum_univ_castSucc (fun e => A e)
      have h2 := Fin.sum_univ_succ (fun e => A e)
      linarith
    · show ∑ i, (N i + (B i.castSucc - B i.succ)) = _
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 := Fin.sum_univ_castSucc (fun e => B e)
      have h2 := Fin.sum_univ_succ (fun e => B e)
      linarith
    · exact add_nonneg (OMA.X276W1B.loss_nonneg hτ hd P S hP E)
        (OMA.X276W1B.loss_nonneg hτ hd N S hN (-E))
    · constructor
      · intro h0
        have h1 := OMA.X276W1B.loss_nonneg hτ hd P S hP E (v := v) (κ := κ)
        have h2 := OMA.X276W1B.loss_nonneg hτ hd N S hN (-E) (v := v) (κ := κ)
        exact ⟨(OMA.X276W1B.loss_zero_iff hτ hd hv hκ P S hP hS E).1 (by
          show OMA.S_mo_134121.loss τ d v κ P S E = 0
          have : D = _ := rfl
          linarith),
          (OMA.X276W1B.loss_zero_iff hτ hd hv hκ N S hN hS (-E)).1 (by
          show OMA.S_mo_134121.loss τ d v κ N S (-E) = 0
          have : D = _ := rfl
          linarith)⟩
      · rintro ⟨h1, h2⟩
        show OMA.S_mo_134121.loss τ d v κ P S E + OMA.S_mo_134121.loss τ d v κ N S (-E) = 0
        rw [(OMA.X276W1B.loss_zero_iff hτ hd hv hκ P S hP hS E).2 h1,
          (OMA.X276W1B.loss_zero_iff hτ hd hv hκ N S hN hS (-E)).2 h2, add_zero]
    · exact OMA.X276W1B.energy_step P N d v κ U τ hd hv hκ hτ hP hN hS
        (fun i => (hbound i).1) (fun i => (hbound i).2.1) (fun i => (hbound i).2.2) hA0 hB0
