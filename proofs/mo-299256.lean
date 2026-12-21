import OMAStatements.S_mo_299256

open OMA.S_mo_299256
open Set Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_299256

noncomputable def S (k : ℕ) (t : ℝ) := ∑' n : ℕ, t ^ n / ((n.factorial : ℝ) * ((n+k).factorial : ℝ))

lemma coeff_bound (k n : ℕ) (R t : ℝ) (ht : |t| ≤ R) :
    ‖t ^ n / ((n.factorial : ℝ) * ((n+k).factorial : ℝ))‖ ≤ R ^ n / (n.factorial : ℝ) := by
  have h : (1 : ℝ) ≤ ((n+k).factorial : ℝ) := by exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (n+k))
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hk : (0 : ℝ) < (n+k).factorial := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hn, abs_of_pos hk, abs_pow]
  rw [← div_div]
  exact (div_le_self (by positivity) h).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) hn.le)

lemma sumS (k : ℕ) (t : ℝ) :
    Summable (fun n : ℕ => t ^ n / ((n.factorial : ℝ) * ((n+k).factorial : ℝ))) :=
  (Real.summable_pow_div_factorial |t|).of_norm_bounded (fun n => coeff_bound k n |t| t le_rfl)

set_option maxHeartbeats 1000000 in
lemma shift_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, x ^ (n+1) / (((n+1).factorial : ℝ) * ((n+1+k).factorial : ℝ))) (S (k+1) t) t := by
  let R := |t|+1
  have ht : t ∈ Ioo (-R) R := by dsimp [R]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
  unfold S
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (x : ℝ) => x ^ (n+1) / (((n+1).factorial : ℝ) * ((n+1+k).factorial : ℝ)))
    (g' := fun (n : ℕ) (x : ℝ) => x ^ n / ((n.factorial : ℝ) * ((n+(k+1)).factorial : ℝ)))
    (Real.summable_pow_div_factorial R) isOpen_Ioo (convex_Ioo _ _).isPreconnected ?_ ?_ ht ((summable_nat_add_iff 1).2 (sumS k t)) ht
  · intro n x hx
    convert ((hasDerivAt_id x).pow (n+1)).div_const (((n+1).factorial : ℝ) * ((n+1+k).factorial : ℝ)) using 1 <;> try rfl
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (0 : ℝ) < n.factorial := by positivity
    have h2 : (0 : ℝ) < (n+(k+1)).factorial := by positivity
    have he : n+1+k = n+(k+1) := by omega
    rw [he]
    simp only [id_eq]
    push_cast
    field_simp
    <;> ring
  · intro n x hx
    exact coeff_bound (k+1) n R x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)

lemma dS (k : ℕ) (t : ℝ) : HasDerivAt (S k) (S (k+1) t) t := by
  have h (x : ℝ) : S k x = 1 / (k.factorial : ℝ) + ∑' n : ℕ, x ^ (n+1) / (((n+1).factorial : ℝ) * ((n+1+k).factorial : ℝ)) := by
    rw [S, (sumS k x).tsum_eq_zero_add]
    simp
  convert (shift_deriv k t).const_add (1 / (k.factorial : ℝ)) using 1 <;> try rfl
  funext x
  exact h x

lemma S0 : S 0 0 = 1 := by
  unfold S
  rw [tsum_eq_single 0]
  · norm_num
  · intro n hn
    simp [zero_pow hn]

lemma recurrence (t : ℝ) : S 1 t + t * S 2 t = S 0 t := by
  let f := fun n : ℕ => t ^ (n+1) / (((n+1).factorial : ℝ) * ((n+1+1).factorial : ℝ))
  let g := fun n : ℕ => t ^ n / ((n.factorial : ℝ) * ((n+2).factorial : ℝ))
  have hf : Summable f := (summable_nat_add_iff 1).2 (sumS 1 t)
  have hg : Summable g := sumS 2 t
  have h1 : S 1 t = 1 + ∑' n, f n := by
    rw [S, (sumS 1 t).tsum_eq_zero_add]
    norm_num [f]
  have h0 : S 0 t = 1 + ∑' n : ℕ, t^(n+1) / (((n+1).factorial : ℝ)*((n+1).factorial : ℝ)) := by
    rw [S, (sumS 0 t).tsum_eq_zero_add]
    norm_num
  have h2 : S 2 t = ∑' n, g n := rfl
  rw [h1, h0, h2, add_assoc, ← tsum_mul_left, ← hf.tsum_add (hg.mul_left t)]
  congr 1
  apply tsum_congr
  intro n
  dsimp [f,g]
  rw [show n+1+1 = n+2 by omega, show n+2 = (n+1)+1 by omega, Nat.factorial_succ (n+1), Nat.factorial_succ n, pow_succ]
  push_cast
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

noncomputable def Y (b r : ℝ) := S 0 (-(b*r/2)^2)
noncomputable def V (b r : ℝ) := 2 * (-(b*r/2)^2) * S 1 (-(b*r/2)^2)
noncomputable def D (b r : ℝ) := -(b^2/2)*r*S 1 (-(b*r/2)^2)

lemma eqY (b r : ℝ) : Y b r = besselJ0 (b*r) := by simp [Y, S, besselJ0, pow_two]
lemma Yzero (b : ℝ) : Y b 0 = 1 := by simpa [Y] using S0
lemma Vzero (b : ℝ) : V b 0 = 0 := by simp [V]
lemma rD (b r : ℝ) : r * D b r = V b r := by unfold D V; ring

lemma dT (b r : ℝ) : HasDerivAt (fun x : ℝ => -(b*x/2)^2) (-(b^2/2)*r) r := by
  convert ((((hasDerivAt_id r).const_mul b).div_const 2).pow 2).neg using 1 <;> try rfl
  change -(b^2/2)*r = -(2*(b*r/2)^1*(b*1/2))
  ring
lemma dY (b r : ℝ) : HasDerivAt (Y b) (D b r) r := by
  convert (dS 0 (-(b*r/2)^2)).comp r (dT b r) using 1 <;> try rfl
  simp [D, id] <;> ring
lemma dV (b r : ℝ) : HasDerivAt (V b) (-(b^2)*r*Y b r) r := by
  have h := ((dT b r).mul ((dS 1 (-(b*r/2)^2)).comp r (dT b r))).const_mul 2
  convert h using 1 <;> try rfl
  · funext x
    simp [V, Function.comp_apply, Pi.mul_apply]
    <;> ring
  · simp only [Y, Function.comp_apply, Pi.mul_apply]
    rw [← recurrence (-(b*r/2)^2)]
    ring
lemma cY (b : ℝ) : Continuous (Y b) := continuous_iff_continuousAt.2 fun x => (dY b x).continuousAt
lemma cV (b : ℝ) : Continuous (V b) := continuous_iff_continuousAt.2 fun x => (dV b x).continuousAt

lemma boundary (b : ℝ) (h : deriv (fun r : ℝ => besselJ0 (b*r)) 1 = 0) : V b 1 = 0 := by
  have hh : Y b = (fun r : ℝ => besselJ0 (b*r)) := funext (eqY b)
  rw [← rD, ← (dY b 1).deriv, hh, h, mul_zero]

lemma inner (a b : ℝ) (ha : V a 1 = 0) (hb : V b 1 = 0) :
    (∫ r in (0 : ℝ)..1, r * Y b r ^ 2 * (Y a r ^ 2 + 2*Y a r*V a r)) = Y b 1 ^ 2 * Y a 1 ^ 2 / 2 := by
  have ca := cY a
  have cb := cY b
  have cv := cV a
  let W := fun r => Y b r * V a r - Y a r * V b r
  have dw (r : ℝ) : HasDerivAt W ((b^2-a^2)*r*Y a r*Y b r) r := by
    convert ((dY b r).mul (dV a r)).sub ((dY a r).mul (dV b r)) using 1 <;> try rfl
    rw [← rD, ← rD]
    ring
  let f := fun r => r * Y b r ^ 2 * (Y a r ^ 2 + 2*Y a r*V a r)
  have cf : Continuous f := by unfold f; fun_prop
  have p (r : ℝ) :
      HasDerivAt (fun x => x^2 * Y b x^2 * Y a x^2 / 2)
        (f r - r*Y a r*Y b r*W r) r := by
    convert ((((hasDerivAt_id r).pow 2).mul ((dY b r).pow 2)).mul ((dY a r).pow 2)).div_const 2 using 1 <;> try rfl
    unfold f W
    rw [← rD, ← rD]
    simp only [id_eq, Pi.pow_apply, Pi.mul_apply]
    ring
  by_cases h : b^2 = a^2
  · have hw (r : ℝ) : W r = 0 := by
      have hw' : HasDerivAt W 0 r := by simpa [h] using dw r
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r) (fun x _ => show HasDerivAt W 0 x by simpa [h] using dw x) (continuous_const.intervalIntegrable 0 r)
      simpa [W, Vzero] using hh.symm
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => by simpa [hw x] using p x) (cf.intervalIntegrable 0 1)
    simpa [f] using hf
  · have hp (r : ℝ) : HasDerivAt (fun x => x^2 * Y b x^2 * Y a x^2 / 2 + W x^2 / (2*(b^2-a^2))) (f r) r := by
      convert (p r).add (((dw r).pow 2).div_const (2*(b^2-a^2))) using 1 <;> try rfl
      field_simp [sub_ne_zero.mpr h]
      <;> ring
    simpa [f, W, ha, hb, Vzero] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => hp x) (cf.intervalIntegrable 0 1)

lemma Ynull (r : ℝ) : Y 0 r = 1 := by simpa [Y] using S0
lemma Vnull (r : ℝ) : V 0 r = 0 := by simp [V]

end OMA.P_mo_299256

open OMA.P_mo_299256

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_299256.main := by
  by_cases h : ∃ a : ℝ, 0 < a ∧ V a 1 = 0
  · obtain ⟨a, ha, ha'⟩ := h
    have ca := cY a
    have cv := cV a
    let g := fun r : ℝ => r*(Y a r^2 + 2*Y a r*V a r - Y a 1^2)
    refine ⟨g, (show Continuous g by unfold g; fun_prop).continuousOn, ?_, ?_⟩
    · by_contra! hn
      have hd (x : ℝ) : HasDerivAt (fun r => r * Y a r^2) (Y a x^2+2*Y a x*V a x) x := by
        convert (hasDerivAt_id x).mul ((dY a x).pow 2) using 1 <;> try rfl
        rw [← rD]
        simp only [id_eq, Pi.pow_apply, Pi.mul_apply]
        ring
      have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : Y a x^2+2*Y a x*V a x = Y a 1^2 := by
        have := hn x ⟨hx.1.le,hx.2.le⟩
        dsimp [g] at this
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx.1.ne')
      have hc (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : Y a x^2 = Y a 1^2 := by
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => Y a 1^2) hx.1.le (show ContinuousOn (fun r => r * Y a r^2) (Icc 0 x) by fun_prop)
          (fun y hy => by rw [← he y ⟨hy.1, hy.2.trans hx.2⟩]; exact hd y) (continuous_const.intervalIntegrable 0 x)
        simp at hi
        exact (hi.resolve_right hx.1.ne').symm
      have heq : EqOn (fun r => Y a r ^ 2) (fun _ => Y a 1 ^ 2) (Ioo (0:ℝ) 1) := hc
      have heq' := heq.closure (show Continuous (fun r => Y a r ^ 2) by fun_prop) continuous_const
      rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at heq'
      have hc1 : Y a 1 ^ 2 = 1 := by simpa [Yzero] using (heq' (show (0:ℝ) ∈ Icc 0 1 by norm_num)).symm
      have hv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : V a x = 0 := by
        have hh := he x hx
        rw [hc x hx] at hh
        have hn : Y a x ≠ 0 := by rw [hc1] at hh; intro hz; have := hc x hx; simp [hz,hc1] at this
        exact (mul_eq_zero.mp (by linarith : 2*Y a x*V a x = 0)).resolve_left (mul_ne_zero (by norm_num) hn)
      have hx : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
      have hz : HasDerivAt (V a) 0 (1/2:ℝ) :=
        (hasDerivAt_const (1/2:ℝ) 0).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, Ioo_mem_nhds hx.1 hx.2, hv⟩)
      have hh := (dV a (1/2)).unique hz
      have hn : Y a (1/2) ≠ 0 := by intro hz; have hh := hc _ hx; rw [hz,hc1] at hh; norm_num at hh
      exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha.ne')) (by norm_num)) hn) hh
    · intro b hb hb'
      have cb := cY b
      have hi := inner a b ha' (boundary b hb')
      have hj := inner 0 b (Vnull 1) (boundary b hb')
      simp [Ynull,Vnull] at hj
      simp_rw [← eqY]
      have hcont : Continuous (fun r => r * Y b r ^ 2) := by fun_prop
      have hcont' : Continuous (fun r => r * Y b r ^ 2 * (Y a r^2+2*Y a r*V a r)) := by fun_prop
      have hcont'' : Continuous (fun r => Y a 1^2 * (r*Y b r^2)) := by fun_prop
      calc
        _ = ∫ r in (0:ℝ)..1, (r * Y b r ^ 2 * (Y a r^2+2*Y a r*V a r) - Y a 1^2*(r * Y b r ^ 2)) := by congr 1; funext r; dsimp [g]; ring
        _ = 0 := by rw [intervalIntegral.integral_sub (hcont'.intervalIntegrable _ _) (hcont''.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hi, hj]; ring
  · refine ⟨fun r => r-1/2, by fun_prop, ⟨0, by norm_num, by norm_num⟩, ?_⟩
    intro b hb hb'
    have hz : b = 0 := by by_contra hn; exact h ⟨b, lt_of_le_of_ne hb (Ne.symm hn), boundary b hb'⟩
    subst b
    simp_rw [← eqY, Ynull]
    simp only [one_pow, one_mul]
    rw [intervalIntegral.integral_sub (f := fun r : ℝ => r) (g := fun _ : ℝ => (1/2:ℝ)) (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
    norm_num
