import OMAStatements.S_mo_134121

/-!
# A conservative explicit method with local damping

Source: https://mathoverflow.net/questions/134121
Credit: @asieke. For background see the finite volume work on ionic volume
constraints at https://doi.org/10.1007/s00211-022-01279-y.

The cumulative charge changes by minus the net transfer on each face.
Thus the quadratic part of the change of electric energy is a variance.
The tangent error of x log x is bounded by the square of the increment
divided by x. Summing these local estimates leaves one quadratic on
each face. A single rational denominator pays for this quadratic and
prevents any of the four transfers at a cell from exhausting its solvent.
-/

open Filter Topology
open OMA.S_mo_134121
noncomputable section
namespace BlockingIons

variable {n : ℕ} {P N X S : Cells n} {A B E : Edges n}
variable {d v κ U τ w R g a b s : ℝ} {e : Fin (n+1)}

lemma centered_sum (A : Edges n) : ∑ e, centered A e = 0 := by
  simp only [centered, mean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma voltage (P N : Cells n) (κ U : ℝ) :
    (∑ e, field κ U P N e) = ((n:ℝ)+1)*U := by
  simp [field, Finset.sum_sub_distrib, ← Finset.mul_sum, centered_sum]

lemma gauss (P N : Cells n) (κ U : ℝ) (i : Fin n) :
    field κ U P N i.castSucc - field κ U P N i.succ = κ * (P i - N i) := by
  simp only [field, centered, cumulative, Fin.induction_succ, Pi.sub_apply]
  ring

lemma cumulative_change (P N : Cells n) (hA : A 0 = 0) (hB : B 0 = 0)
    (e : Fin (n+1)) :
    cumulative (advance P A - advance N B) e = cumulative (P-N) e - (A e - B e) := by
  induction e using Fin.induction with
  | zero => simp [cumulative, hA, hB]
  | succ i ih =>
      simp only [cumulative, Fin.induction_succ, Pi.sub_apply, advance] at ih ⊢
      rw [ih]
      ring

lemma min_variance (A : Edges n) (m : ℝ) :
    (∑ e, (centered A e)^2) ≤ ∑ e, (A e - m)^2 := by
  have he (e : Fin (n+1)) : (A e - m)^2 = (centered A e)^2 +
      2 * (mean A - m) * centered A e + (mean A - m)^2 := by
    unfold centered
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, centered_sum, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma electric_step (P N : Cells n) (U : ℝ) (hκ : 0 < κ) (hA : A 0 = 0) (hB : B 0 = 0) :
    electric κ U (advance P A - advance N B) ≤ electric κ U (P-N) +
      ∑ e, (field κ U P N e * (A e - B e) + κ * ((A e)^2 + (B e)^2)) := by
  let C := cumulative (advance P A - advance N B)
  let m := mean (cumulative (P-N))
  calc
    _ ≤ ∑ e, (κ/2 * (C e - m)^2 - U * C e) := by
      simp only [electric, Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (min_variance C m)
        (half_pos hκ).le) _
    _ ≤ _ := by
      rw [electric, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      dsimp only [C, m]
      rw [cumulative_change P N hA hB, field, centered]
      linarith only [mul_nonneg hκ.le (sq_nonneg (A e + B e))]

lemma lm_pos (ha : 0 < a) (hb : 0 < b) : 0 < lm a b := by
  unfold lm
  split
  next => exact ha
  next h =>
    rcases lt_or_gt_of_ne h with h|h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log ha h))
    · exact div_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hb h))

lemma lm_rule (ha : 0 < a) (hb : 0 < b) :
    lm a b * (Real.log a - Real.log b) = a-b := by
  unfold lm
  split
  next h => simp [h]
  next h =>
    apply div_mul_cancel₀
    exact sub_ne_zero.mpr (fun hlog => h (Real.log_injOn_pos ha hb hlog))

lemma damp_pos (ht : 0 < τ) (hw : 0 ≤ w) (hR : 0 ≤ R) (g : ℝ) :
    0 < damping τ w R g := by
  unfold damping
  positivity

lemma limited (ht : 0 < τ) (hw : 0 ≤ w) (hR : 0 ≤ R) (g : ℝ) :
    R * |transfer τ w R g| < 1 := by
  have hp := damp_pos ht hw hR g
  rw [transfer, abs_div, abs_of_pos hp, abs_mul, abs_of_nonneg (mul_nonneg ht.le hw),
    ← mul_div_assoc, div_lt_iff₀ hp]
  unfold damping
  linarith only [mul_nonneg (mul_nonneg ht.le hw) hR]

lemma transfer_bound (ht : 0 < τ) (hw : 0 ≤ w) (hR : 0 ≤ R) (g : ℝ) :
    R * (transfer τ w R g)^2 - g * transfer τ w R g +
      τ*w*(g / damping τ w R g)^2 ≤ 0 := by
  have hp := damp_pos ht hw hR g
  let z := g / damping τ w R g
  have hz : z * damping τ w R g = g := div_mul_cancel₀ _ hp.ne'
  have hx : transfer τ w R g = τ*w*z := by unfold transfer z; ring
  rw [hx]
  change R*(τ*w*z)^2 - g*(τ*w*z) + τ*w*z^2 ≤ 0
  unfold damping at hz
  have hn : 0 ≤ R * (τ*w*z)^2 * |g| := by positivity
  linarith only [congrArg (fun x => τ*w*z*x) hz, hn]

lemma transfer_zero (τ w R g : ℝ) :
    τ*w*(g / damping τ w R g)^2 = 0 ↔ transfer τ w R g = 0 := by
  rw [transfer, mul_div_assoc]
  simp only [mul_eq_zero, sq_eq_zero_iff]

lemma left_pos (hX : ∀ i, 0 < X i) (e : Fin (n+1)) : 0 < left X e := by
  cases e using Fin.cases with
  | zero => simp [left]
  | succ i => simpa [left] using hX i

lemma right_pos (hX : ∀ i, 0 < X i) (e : Fin (n+1)) : 0 < right X e := by
  cases e using Fin.lastCases with
  | last => simp [right]
  | cast i => simpa [right] using hX i

lemma cost_pos (hv : 0 < v) (ha : 0 < a) (hs : 0 < s) : 0 < cost v a s := by
  unfold cost
  positivity

lemma mobility_nn (hd : 0 < d) (hX : ∀ i, 0 < X i) (e : Fin (n+1)) :
    0 ≤ mobility d X e := by
  unfold mobility
  split
  · exact le_rfl
  · exact (mul_pos hd (lm_pos (left_pos hX e) (right_pos hX e))).le

lemma resistance_nn (hv : 0 < v) (hκ : 0 < κ)
    (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (e : Fin (n+1)) :
    0 ≤ resistance v κ X S e :=
  (add_pos (add_pos (cost_pos hv (left_pos hX e) (left_pos hS e))
    (cost_pos hv (right_pos hX e) (right_pos hS e))) hκ).le

def blocked (A : Edges n) := A 0 = 0 ∧ A (Fin.last n) = 0

lemma flux_blocked (τ d v κ : ℝ) (X S : Cells n) (E : Edges n) :
    blocked (flux τ d v κ X S E) := by
  simp [blocked, flux, transfer, mobility]

lemma safe_face {x : ℝ} (hv : 0 < v) (ha : 0 < a) (hs : 0 < s) (hR : cost v a s ≤ R)
    (hx : R*|x| < 1) : 4*|x| < a ∧ 4*v*|x| < s := by
  have h := (mul_le_mul_of_nonneg_right hR (abs_nonneg x)).trans_lt hx
  have ht : 4*|x|/a + 4*v*|x|/s < 1 := by
    convert h using 1 <;> try rfl
    unfold cost
    ring
  constructor
  · simpa using (div_lt_iff₀ ha).mp
      ((le_add_of_nonneg_right (by positivity : 0 ≤ 4*v*|x|/s)).trans_lt ht)
  · simpa using (div_lt_iff₀ hs).mp
      ((le_add_of_nonneg_left (by positivity : 0 ≤ 4*|x|/a)).trans_lt ht)

lemma transfer_limit (w R g : ℝ) :
    Tendsto (fun τ => transfer τ w R g / τ) (𝓝[>] 0) (𝓝 (w*g)) := by
  have hd : Tendsto (fun τ => damping τ w R g) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun τ => damping τ w R g) := by unfold damping; fun_prop
    simpa [damping] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have h := (tendsto_const_nhds (x := w*g)).div hd one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  change 0 < τ at hτ
  simp only [Pi.div_apply, transfer]
  rw [div_right_comm, mul_assoc τ, mul_div_cancel_left₀ _ hτ.ne']

lemma consistency (d v κ : ℝ) (S : Cells n) (E : Edges n) (hX : ∀ i, 0 < X i)
    (e : Fin (n+1)) (h0 : e ≠ 0) (hn : e ≠ Fin.last n) :
    Tendsto (fun τ => flux τ d v κ X S E e / τ) (𝓝[>] 0)
      (𝓝 (d * ((left X e - right X e) + lm (left X e) (right X e) *
        (Real.log (right S e) - Real.log (left S e) - E e)))) := by
  have he : mobility d X e * force X S E e =
      d * ((left X e - right X e) + lm (left X e) (right X e) *
        (Real.log (right S e) - Real.log (left S e) - E e)) := by
    rw [mobility, if_neg (not_or.mpr ⟨h0,hn⟩), force, chem, chem,
      ← lm_rule (left_pos hX e) (right_pos hX e)]
    ring
  rw [← he]
  exact transfer_limit _ _ _

def Safe (v : ℝ) (X S : Cells n) (A : Edges n) : Prop :=
  ∀ i : Fin n,
    (4*|A i.castSucc| < X i ∧ 4*v*|A i.castSucc| < S i) ∧
    (4*|A i.succ| < X i ∧ 4*v*|A i.succ| < S i)

lemma flux_safe (ht : 0 < τ) (hd : 0 < d) (hv : 0 < v) (hκ : 0 < κ)
    (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (E : Edges n) :
    Safe v X S (flux τ d v κ X S E) := by
  have h (e : Fin (n+1)) : resistance v κ X S e * |flux τ d v κ X S E e| < 1 :=
    limited ht (mobility_nn hd hX e) (resistance_nn hv hκ hX hS e) _
  intro i
  constructor
  · apply safe_face hv (hX i) (hS i) _ (h i.castSucc)
    simp only [resistance, right, Fin.snoc_castSucc]
    linarith [cost_pos hv (left_pos hX i.castSucc) (left_pos hS i.castSucc)]
  · apply safe_face hv (hX i) (hS i) _ (h i.succ)
    simp only [resistance, left, Fin.cons_succ]
    linarith [cost_pos hv (right_pos hX i.succ) (right_pos hS i.succ)]

lemma advance_pos (hX : ∀ i, 0 < X i) (h : Safe v X S A) (i : Fin n) :
    0 < advance X A i := by
  have h₁ := (h i).1.1
  have h₂ := (h i).2.1
  rw [advance]
  linarith [hX i, neg_le_abs (A i.castSucc), le_abs_self (A i.succ)]

lemma stays_physical (hv : 0 < v) (h : physical v P N)
    (hA : Safe v P (free v P N) A) (hB : Safe v N (free v P N) B) :
    physical v (advance P A) (advance N B) := by
  intro i
  refine ⟨advance_pos (fun i => (h i).1) hA i, advance_pos (fun i => (h i).2.1) hB i, ?_⟩
  have ha := (hA i).1.2
  have hb := (hA i).2.2
  have hc := (hB i).1.2
  have hd := (hB i).2.2
  unfold free at ha hb hc hd ⊢
  simp only [advance]
  linarith only [ha,hb,hc,hd, mul_le_mul_of_nonneg_left (le_abs_self (A i.castSucc)) hv.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (A i.succ)) hv.le,
    mul_le_mul_of_nonneg_left (le_abs_self (B i.castSucc)) hv.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (B i.succ)) hv.le]

lemma conserve (X : Cells n) (hA : blocked A) :
    (∑ i, advance X A i) = ∑ i, X i := by
  have hs := (Fin.sum_univ_castSucc A).symm.trans (Fin.sum_univ_succ A)
  rw [hA.1, hA.2, zero_add, add_zero] at hs
  simp [advance, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]

def burden (v x s a b : ℝ) :=
  chem x s * (a-b) + cost v x s * (a^2+b^2)

def share (v : ℝ) (X S : Cells n) (A : Edges n) (e : Fin (n+1)) :=
  (chem (right X e) (right S e) - chem (left X e) (left S e)) * A e +
  (cost v (left X e) (left S e) + cost v (right X e) (right S e)) * (A e)^2

lemma regroup (v : ℝ) (X S : Cells n) (hA : blocked A) :
    (∑ i : Fin n, burden v (X i) (S i) (A i.castSucc) (A i.succ)) =
    ∑ e, share v X S A e := by
  let L (e : Fin (n+1)) :=
    -chem (left X e) (left S e) * A e + cost v (left X e) (left S e) * (A e)^2
  let R (e : Fin (n+1)) :=
    chem (right X e) (right S e) * A e + cost v (right X e) (right S e) * (A e)^2
  have hs (e : Fin (n+1)) : share v X S A e = L e + R e := by
    unfold share L R
    ring
  have hl : L 0 = 0 := by simp [L,hA.1]
  have hr : R (Fin.last n) = 0 := by simp [R,hA.2]
  simp_rw [hs]
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ L, Fin.sum_univ_castSucc R,
    hl, hr, zero_add, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [burden, L, R, left, right, Fin.cons_succ, Fin.snoc_castSucc]
  ring

lemma entropy_majorant (ha : 0 < a) (hb : 0 < b) :
    entropy b ≤ entropy a + (1 + Real.log a)*(b-a) + (1/a)*(b-a)^2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hb.le
  unfold entropy
  calc
    _ ≤ b * Real.log a + b * (b/a-1) := by linarith
    _ = _ := by field_simp; ring

lemma ion_majorant {x : ℝ} (hx : 0 < x) (ha : 0 < x+(a-b)) :
    entropy (x+(a-b)) ≤ entropy x + (1+Real.log x)*(a-b) +
      4*(1/x)*(a^2+b^2) := by
  have h := entropy_majorant hx ha
  rw [add_sub_cancel_left] at h
  have hs : (a-b)^2 ≤ 4*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
  linarith only [h, mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/x)]

lemma solvent_majorant {c f : ℝ} (hv : 0 < v) (hs : 0 < s)
    (ha : 0 < s-v*((a-b)+(c-f))) :
    entropy (s-v*((a-b)+(c-f))) / v ≤ entropy s / v -
      (1+Real.log s)*((a-b)+(c-f)) + 4*(v/s)*(a^2+b^2+c^2+f^2) := by
  have h := entropy_majorant hs ha
  rw [sub_right_comm, sub_self, zero_sub] at h
  have hi : ((a-b)+(c-f))^2 ≤ 4*(a^2+b^2+c^2+f^2) := by
    linarith [sq_nonneg (a+b), sq_nonneg (c+f), sq_nonneg (a-b-(c-f))]
  refine (div_le_div_of_nonneg_right h hv.le).trans ?_
  have he : (entropy s + (1+Real.log s)*(-(v*((a-b)+(c-f)))) +
      1/s*(-(v*((a-b)+(c-f))))^2)/v =
      entropy s/v - (1+Real.log s)*((a-b)+(c-f)) + (v/s)*((a-b)+(c-f))^2 := by
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hi (div_pos hv hs).le]

def mixing (v : ℝ) (P N : Cells n) (i : Fin n) :=
  entropy (P i) + entropy (N i) + entropy (free v P N i) / v

lemma mixing_cell (hv : 0 < v) (h : physical v P N)
    (h' : physical v (advance P A) (advance N B)) (i : Fin n) :
    mixing v (advance P A) (advance N B) i ≤ mixing v P N i +
      burden v (P i) (free v P N i) (A i.castSucc) (A i.succ) +
      burden v (N i) (free v P N i) (B i.castSucc) (B i.succ) := by
  have h₁ := ion_majorant (a := A i.castSucc) (b := A i.succ) (h i).1 (h' i).1
  have h₂ := ion_majorant (a := B i.castSucc) (b := B i.succ) (h i).2.1 (h' i).2.1
  have hs : free v (advance P A) (advance N B) i =
      free v P N i - v*((A i.castSucc - A i.succ) + (B i.castSucc - B i.succ)) := by
    simp only [free, advance]
    ring
  have hs' := (h' i).2.2
  rw [hs] at hs'
  have h₃ := solvent_majorant hv (h i).2.2 hs'
  rw [mixing, mixing, hs]
  simp only [advance, burden, chem, cost]
  linarith only [h₁,h₂,h₃]

lemma mixing_step (hv : 0 < v) (h : physical v P N)
    (h' : physical v (advance P A) (advance N B)) (hA : blocked A) (hB : blocked B) :
    (∑ i, mixing v (advance P A) (advance N B) i) ≤ (∑ i, mixing v P N i) +
      (∑ e, share v P (free v P N) A e) + (∑ e, share v N (free v P N) B e) := by
  rw [← regroup _ _ _ hA, ← regroup _ _ _ hB, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => mixing_cell hv h h' i)

def work (v κ : ℝ) (X S : Cells n) (E A : Edges n) : ℝ :=
  ∑ e, (resistance v κ X S e * (A e)^2 - force X S E e * A e)

lemma work_split (v κ : ℝ) (X S : Cells n) (E A : Edges n) :
    work v κ X S E A =
      (∑ e, share v X S A e) + (∑ e, (E e * A e + κ * (A e)^2)) := by
  rw [work, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold share resistance force
  ring

lemma global_bound (hv : 0 < v) (hκ : 0 < κ) (U : ℝ)
    (h : physical v P N) (h' : physical v (advance P A) (advance N B))
    (hA : blocked A) (hB : blocked B) :
    energy v κ U (advance P A) (advance N B) ≤ energy v κ U P N +
      work v κ P (free v P N) (field κ U P N) A +
      work v κ N (free v P N) (-(field κ U P N)) B := by
  have he := electric_step P N U hκ hA.1 hB.1
  have hm := mixing_step hv h h' hA hB
  have hc : (∑ e, (field κ U P N e * (A e - B e) + κ * ((A e)^2 + (B e)^2))) =
      (∑ e, (field κ U P N e * A e + κ * (A e)^2)) +
      (∑ e, ((-field κ U P N) e * B e + κ * (B e)^2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Pi.neg_apply]
    ring
  rw [hc] at he
  rw [work_split, work_split]
  unfold energy
  unfold mixing at hm
  linarith only [he,hm]

lemma work_loss (ht : 0 < τ) (hd : 0 < d) (hv : 0 < v) (hκ : 0 < κ)
    (hX : ∀ i, 0 < X i) (hS : ∀ i, 0 < S i) (E : Edges n) :
    work v κ X S E (flux τ d v κ X S E) + loss τ d v κ X S E ≤ 0 := by
  rw [work, loss, ← Finset.sum_add_distrib]
  exact Finset.sum_nonpos fun e _ => transfer_bound ht (mobility_nn hd hX e)
    (resistance_nn hv hκ hX hS e) _

lemma loss_info (ht : 0 < τ) (hd : 0 < d) (v κ : ℝ) (hX : ∀ i, 0 < X i)
    (S : Cells n) (E : Edges n) :
    0 ≤ loss τ d v κ X S E ∧ (loss τ d v κ X S E = 0 ↔ flux τ d v κ X S E = 0) := by
  have hn (e : Fin (n+1)) (_ : e ∈ Finset.univ) :
      0 ≤ τ * mobility d X e * (force X S E e /
        damping τ (mobility d X e) (resistance v κ X S e) (force X S E e))^2 :=
    mul_nonneg (mul_nonneg ht.le (mobility_nn hd hX e)) (sq_nonneg _)
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  rw [loss, Finset.sum_eq_zero_iff_of_nonneg hn]
  simp only [Finset.mem_univ, forall_true_left, transfer_zero, funext_iff, flux, Pi.zero_apply]

lemma energy_decay (ht : 0 < τ) (hd : 0 < d) (hv : 0 < v) (hκ : 0 < κ) (h : physical v P N)
    (U : ℝ) :
    let S := free v P N
    let E := field κ U P N
    let A := flux τ d v κ P S E
    let B := flux τ d v κ N S (-E)
    energy v κ U (advance P A) (advance N B) +
      (loss τ d v κ P S E + loss τ d v κ N S (-E)) ≤ energy v κ U P N := by
  let E := field κ U P N
  have hp := fun i => (h i).1
  have hn := fun i => (h i).2.1
  have hs := fun i => (h i).2.2
  have h' := stays_physical hv h (flux_safe ht hd hv hκ hp hs E)
    (flux_safe ht hd hv hκ hn hs (-E))
  have hg := global_bound hv hκ U h h' (flux_blocked _ _ _ _ _ _ _) (flux_blocked _ _ _ _ _ _ _)
  dsimp only
  unfold E at hg
  linarith only [hg, work_loss ht hd hv hκ hp hs (field κ U P N),
    work_loss ht hd hv hκ hn hs (-field κ U P N)]


end BlockingIons
end

open BlockingIons

theorem OMA.solution : type_of% @OMA.S_mo_134121.main := by
  intro n P N d v κ U hd hv hκ h
  let S := free v P N
  let E := field κ U P N
  refine ⟨voltage P N κ U, gauss P N κ U, fun _ H hX => consistency d v κ S H hX, ?_⟩
  intro τ ht
  have hp := fun i => (h i).1
  have hn := fun i => (h i).2.1
  have hs := fun i => (h i).2.2
  have hA := flux_blocked τ d v κ P S E
  have hB := flux_blocked τ d v κ N S (-E)
  obtain ⟨hpa, hza⟩ := loss_info ht hd v κ hp S E
  obtain ⟨hpb, hzb⟩ := loss_info ht hd v κ hn S (-E)
  refine ⟨⟨hA.1, hA.2, hB.1, hB.2⟩, stays_physical hv h (flux_safe ht hd hv hκ hp hs E)
    (flux_safe ht hd hv hκ hn hs (-E)), conserve P hA, conserve N hB, add_nonneg hpa hpb,
    ?_, energy_decay ht hd hv hκ h U⟩
  exact (add_eq_zero_iff_of_nonneg hpa hpb).trans (and_congr hza hzb)
