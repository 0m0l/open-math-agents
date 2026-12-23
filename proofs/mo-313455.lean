import OMAStatements.S_mo_313455
import Mathlib
open Filter Set
open scoped Topology
private lemma descend (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (t c : ℝ) (hc : 0 < c) (N : ℕ) (h : ∀ n ≥ N, t ≤ a n → a (n+1) ≤ a n - c) (h' : ∀ n ≥ N, a n < t → a (n+1) < t+c) : ∀ᶠ n in atTop, a n < t+c := by
  have hex : ∃ n ≥ N, a n < t := by
    by_contra! hn
    have hb (k : ℕ) : a (N+k) ≤ a N - k*c := by
      induction k with
      | zero => simp
      | succ k ih => have := h (N+k) (by omega) (hn _ (by omega)); push_cast; rw [← Nat.add_assoc]; nlinarith 
    obtain ⟨k,hk⟩ := exists_nat_gt (a N / c)
    have := (div_lt_iff₀ hc).mp hk
    linarith [hb k, ha (N+k)]
  obtain ⟨n,hn,hnt⟩ := hex
  apply eventually_atTop.2 ⟨n, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => linarith
  | succ k hk ih => by_cases hh : t ≤ a k
                    · linarith [h k (by omega) hh]
                    · exact h' k (by omega) (lt_of_not_ge hh)

theorem OMA.solution : type_of% @OMA.S_mo_313455.main := by
  intro m r g y hr hg hconc hz hy hasc herr
  obtain ⟨z,hz⟩ := hz
  obtain ⟨D,hD⟩ := Metric.isBounded_iff_subset_closedBall z |>.mp hy
  let a := fun n => g z - g (y n)
  have gap (n : ℕ) : a n ≤ ‖gradient g (y n)‖ * (|D|+1) := by
    let L := AffineMap.lineMap (k := ℝ) (y n) z
    have hd := ((hg.differentiable (by decide)).differentiableAt (x := L 0)).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 (AffineMap.hasDerivAt_lineMap (a := y n) (b := z))
    have ht := (hconc.comp_affineMap L).slope_le_deriv (x := 0) (y := 1) (by simp) (by simp) zero_lt_one hd.differentiableAt
    rw [hd.deriv] at ht
    simp [L, slope_def_field, InnerProductSpace.toDual_apply_apply] at ht
    have hb := hD (mem_range_self n)
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hb
    have hi := real_inner_le_norm (gradient g (y n)) (z-y n)
    rw [inner_gradient_left, map_sub] at hi
    have hm := mul_le_mul_of_nonneg_left (show ‖z-y n‖ ≤ |D|+1 by linarith [le_abs_self D]) (norm_nonneg (gradient g (y n)))
    dsimp [a]; linarith
  apply tendsto_order.2
  constructor
  · intro b hb; exact Eventually.of_forall fun n => hb.trans_le (norm_nonneg _)
  intro e he
  let t := r*e^2/2
  let B := |D|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have ht' : 0 < t := by dsimp [t]; positivity
  let c := min (t/2) (r*(t/B)^2/2)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (herr.eventually_const_lt (show -c < 0 by linarith))
  have drift (n) (hn : N ≤ n) : a (n+1) < a n - r*‖gradient g (y n)‖^2 + c := by dsimp [a]; linarith [hasc n,hN n hn]
  have ev := descend a (fun n => sub_nonneg.mpr (hz _)) t c hc N (by
    intro n hn hh
    have hq : t/B ≤ ‖gradient g (y n)‖ := (div_le_iff₀ hB).2 (hh.trans (gap n))
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ t/B) hq 2) hr.le
    linarith [drift n hn,min_le_right (t/2) (r*(t/B)^2/2)]) (by
    intro n hn hh; linarith [drift n hn, mul_nonneg hr.le (sq_nonneg ‖gradient g (y n)‖)])
  filter_upwards [ev] with n hn
  by_contra! bad
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le bad 2) hr.le
  have h := hz (OMA.S_mo_313455.step r g (y n))
  dsimp [a,t,c] at hn
  dsimp [t] at *
  linarith [hasc n,min_le_left (r*e^2/2/2) (r*(r*e^2/2/B)^2/2)]
