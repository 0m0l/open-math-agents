import OMAStatements.S_mo_332796
import Mathlib

open scoped BigOperators ContDiff

namespace OMA.X_mo_332796

open OMA.S_mo_332796

lemma dot_swap (u v : V) : dot u v = dot v u := by unfold dot; ring

lemma dot_add (u v w : V) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply]; ring

lemma dot_sub (u v w : V) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply]; ring

lemma dot_smul (u v : V) (a : ℝ) : dot u (a • v) = a * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

lemma omega_add (u v w : V) : omega u (v + w) = omega u v + omega u w := by
  simp only [omega, Pi.add_apply]; ring

lemma omega_sub (u v w : V) : omega u (v - w) = omega u v - omega u w := by
  simp only [omega, Pi.sub_apply]; ring

lemma omega_smul (u v : V) (a : ℝ) : omega u (a • v) = a * omega u v := by
  simp only [omega, Pi.smul_apply, smul_eq_mul]; ring

lemma omega_swap (u v : V) : omega u v = -omega v u := by unfold omega; ring

lemma omega_self (u : V) : omega u u = 0 := by
  unfold omega
  ring

lemma dot_rot (u v : V) : dot (rot u) v = omega u v := by
  simp [dot, omega, rot] <;> ring

lemma omega_rot (u : V) : omega u (rot u) = dot u u := by
  simp [dot, omega, rot] <;> ring

lemma dot_nonneg (u : V) : 0 ≤ dot u u := by
  unfold dot
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]

lemma dot_sq_le (u : V) (i : Fin 4) : u i ^ 2 ≤ dot u u := by
  have h (a b c d : ℝ) : a ^ 2 ≤ a * a + b * b + c * c + d * d := by
    nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  unfold dot
  fin_cases i
  · exact h _ _ _ _
  · have h' := h (u 1) (u 0) (u 2) (u 3)
    change u 1 ^ 2 ≤ _
    linarith
  · have h' := h (u 2) (u 0) (u 1) (u 3)
    change u 2 ^ 2 ≤ _
    linarith
  · have h' := h (u 3) (u 0) (u 1) (u 2)
    change u 3 ^ 2 ≤ _
    linarith

lemma dot_pos (u : V) (hu : u ≠ 0) : 0 < dot u u := by
  have h : ∃ i, u i ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  obtain ⟨i, hi⟩ := h
  exact (sq_pos_of_ne_zero hi).trans_le (dot_sq_le u i)

lemma scale_pos (x : V) : 0 < scale x := by
  unfold scale
  linarith [dot_nonneg x]

lemma denom_pos (x : V) : 0 < scale x + 2 * dot x x := by
  linarith [scale_pos x, dot_nonneg x]

lemma metric_swap (x u v : V) : metric x u v = metric x v u := by
  unfold metric
  rw [dot_swap u v]
  ring

lemma metric_add (x u v w : V) : metric x u (v + w) = metric x u v + metric x u w := by
  simp only [metric, dot_add, omega_add]
  ring

lemma metric_sub (x u v w : V) : metric x u (v - w) = metric x u v - metric x u w := by
  simp only [metric, dot_sub, omega_sub]
  ring

lemma metric_smul (x u v : V) (a : ℝ) : metric x u (a • v) = a * metric x u v := by
  simp only [metric, dot_smul, omega_smul]
  ring

lemma metric_zero (x u : V) : metric x u 0 = 0 := by
  simp [metric, dot, omega]

lemma lower_swap (x u v : V) : lower x u v = lower x v u := by
  ext i
  simp only [lower, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dot_swap u v]
  ring

lemma connection_swap (x u v : V) : connection x u v = connection x v u := by
  unfold connection
  rw [lower_swap]

lemma inverse_spec (x y z : V) : metric x (inverseMetric x y) z = dot y z := by
  rw [metric_swap]
  simp only [metric, inverseMetric, dot_sub, omega_sub, dot_smul, omega_smul, omega_rot,
    dot_swap z (rot x), dot_rot]
  rw [dot_swap z y]
  field_simp [(scale_pos x).ne', (denom_pos x).ne']
  <;> ring

lemma connection_spec (x u v w : V) : metric x (connection x u v) w = dot (lower x u v) w :=
  inverse_spec x (lower x u v) w

lemma affine_deriv (x h : V) :
    HasDerivAt (fun t : ℝ ↦ x + t • h) h 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x

lemma dot_deriv {f g : ℝ → V} {f' g' : V} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t ↦ dot (f t) (g t)) (dot f' (g 0) + dot (f 0) g') 0 := by
  rw [hasDerivAt_pi] at hf hg
  unfold dot
  convert ((((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add
    ((hf 2).mul (hg 2))).add ((hf 3).mul (hg 3)) using 1 <;> first | rfl | ring

lemma omega_deriv {f g : ℝ → V} {f' g' : V} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t ↦ omega (f t) (g t)) (omega f' (g 0) + omega (f 0) g') 0 := by
  rw [hasDerivAt_pi] at hf hg
  unfold omega
  convert (((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))).add
    (((hf 2).mul (hg 3)).sub ((hf 3).mul (hg 2))) using 1 <;> first | rfl | ring

noncomputable def metricVariation (x u v w : V) : ℝ :=
  dot x u * dot v w + 2 * (omega u v * omega x w + omega x v * omega u w)

lemma metric_deriv {f : ℝ → V} {b : V} (hf : HasDerivAt f b 0) (x u w : V) :
    HasDerivAt (fun t : ℝ ↦ metric (x + t • u) (f t) w)
      (metricVariation x u (f 0) w + metric x b w) 0 := by
  have hx := affine_deriv x u
  have hw := hasDerivAt_const (0 : ℝ) w
  have hs := (((dot_deriv hx hx).div_const 2).const_add 1)
  have hd := dot_deriv hf hw
  have h₁ := (omega_deriv hx hf).const_mul 2
  have h₂ := omega_deriv hx hw
  unfold metric
  convert (hs.mul hd).add (h₁.mul h₂) using 1
  all_goals first | rfl | (simp [metricVariation, dot, omega, scale]; ring)

lemma metric_compat_aux (x u v w : V) :
    metricVariation x u v w = dot (lower x u v) w + dot (lower x u w) v := by
  simp [metricVariation, lower, dot, omega, rot, smul_eq_mul]
  ring

lemma metric_compat (x u v w : V) : along (fun p ↦ metric p v w) x u =
    metric x (connection x u v) w + metric x v (connection x u w) := by
  unfold along
  have h := (metric_deriv (hasDerivAt_const (0 : ℝ) v) x u w).deriv
  rw [h, metric_swap x v, connection_spec, connection_spec, metric_compat_aux]
  simp [metric_zero, metric_swap x (0 : V) w]

lemma lower_affine (x u v w : V) (t : ℝ) :
    lower (x + t • u) v w = lower x v w + t • lower u v w := by
  ext i
  simp [lower, dot, omega, smul_eq_mul]
  ring

lemma connection_smooth : ContDiff ℝ ∞ (fun p : V × V × V ↦ connection p.1 p.2.1 p.2.2) := by
  unfold connection inverseMetric
  have hrot : ContDiff ℝ ∞ rot := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [rot] <;> fun_prop
  have hs : ContDiff ℝ ∞ scale := by
    unfold scale dot
    fun_prop
  have hden : ∀ p : V × V × V, scale p.1 * (scale p.1 + 2 * dot p.1 p.1) ≠ 0 :=
    fun p ↦ (mul_pos (scale_pos p.1) (denom_pos p.1)).ne'
  have hsne : ∀ p : V × V × V, scale p.1 ≠ 0 := fun p ↦ (scale_pos p.1).ne'
  unfold lower dot omega
  fun_prop (disch := first | apply hden | apply hsne)

lemma curvature_eq (x u v z w : V) :
    curvature x u v z w =
    dot (lower u v w) z - dot (lower v u w) z
      - metric x (connection x v w) (connection x u z)
      + metric x (connection x u w) (connection x v z) := by
  have step (u v : V) :
      metric x (along (fun p ↦ connection p v w) x u) z =
        dot (lower u v w) z - (metric x (connection x u (connection x v w)) z
          + metric x (connection x v w) (connection x u z)) := by
    let f := fun t : ℝ ↦ connection (x + t • u) v w
    have hf : DifferentiableAt ℝ f 0 := by
      have he : ContDiff ℝ ∞ (fun t : ℝ ↦ (x + t • u, v, w)) := by fun_prop
      exact (connection_smooth.comp he).differentiable (by simp) 0
    have hl : HasDerivAt (fun t : ℝ ↦ dot (lower (x + t • u) v w) z)
        (dot (lower u v w) z) 0 := by
      simpa [lower_affine, dot] using
        dot_deriv (affine_deriv (lower x v w) (lower u v w)) (hasDerivAt_const 0 z)
    have h := (metric_deriv hf.hasDerivAt x u z).deriv
    have hfun : (fun t : ℝ ↦ metric (x + t • u) (f t) z) =
        (fun t : ℝ ↦ dot (lower (x + t • u) v w) z) := by
      funext t
      exact connection_spec _ _ _ _
    rw [hfun, hl.deriv] at h
    have hc := metric_compat x u (connection x v w) z
    have hv := (metric_deriv (hasDerivAt_const (0 : ℝ) (connection x v w)) x u z).deriv
    simp only [metric_swap x (0 : V) z, metric_zero, add_zero] at hv
    dsimp [along] at hc ⊢
    rw [hv] at hc
    have h0 : f 0 = connection x v w := by simp [f]
    rw [h0, hc] at h
    change metric x (deriv f 0) z = _
    linarith
  unfold curvature
  rw [metric_swap x _ z, metric_sub, metric_add, metric_sub]
  simp only [metric_swap x z, step]
  ring

lemma lower_zero (v w : V) : lower 0 v w = 0 := by
  ext i
  simp [lower, dot, omega]

lemma origin_curvature (u v z w : V) :
    curvature 0 u v z w = dot (lower u v w) z - dot (lower v u w) z := by
  rw [curvature_eq]
  simp [connection, lower_zero, inverseMetric, dot, metric_zero]

lemma sectional_eq (x u v : V) :
    curvature x u v u v =
      dot u v ^ 2 - dot u u * dot v v - 6 * omega u v ^ 2
        - metric x (connection x v v) (connection x u u)
        + metric x (connection x u v) (connection x u v) := by
  rw [curvature_eq, connection_swap x v u]
  simp [dot, lower, omega, rot, smul_eq_mul]
  ring

lemma connection_add (x u v w : V) : connection x u (v + w) =
    connection x u v + connection x u w := by
  have hl : lower x u (v + w) = lower x u v + lower x u w := by
    ext i
    simp only [lower, dot_add, omega_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hr : rot (v + w) i = rot v i + rot w i := by
      unfold rot
      split_ifs <;> simp [add_comm]
    rw [hr]
    ring
  rw [connection, hl]
  ext i
  simp only [connection, inverseMetric, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, dot_add]
  ring

lemma connection_smul (x u v : V) (a : ℝ) : connection x u (a • v) =
    a • connection x u v := by
  have hl : lower x u (a • v) = a • lower x u v := by
    ext i
    simp only [lower, dot_smul, omega_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hr : rot (a • v) i = a * rot v i := by
      unfold rot
      split_ifs <;> simp [smul_eq_mul]
    rw [hr]
    ring
  rw [connection, hl]
  ext i
  simp only [connection, inverseMetric, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, dot_smul]
  ring

lemma connection_zero (x u : V) : connection x u 0 = 0 := by
  simpa using connection_smul x u u 0

lemma section_zero_right (x u : V) : curvature x u 0 u 0 = 0 := by
  simp [sectional_eq, connection_zero, metric_zero, metric_swap x (0 : V), dot, omega]

lemma section_zero_left (x v : V) : curvature x 0 v 0 v = 0 := by
  simp [sectional_eq, connection_zero, connection_swap x (0 : V) v, metric_zero, dot, omega]

lemma dot_add_left (u v w : V) : dot (u + v) w = dot u w + dot v w := by
  rw [dot_swap (u + v), dot_add, dot_swap w u, dot_swap w v]

lemma dot_smul_left (u v : V) (a : ℝ) : dot (a • u) v = a * dot u v := by
  rw [dot_swap (a • u), dot_smul, dot_swap v u]

lemma omega_smul_left (u v : V) (a : ℝ) : omega (a • u) v = a * omega u v := by
  rw [omega_swap (a • u), omega_smul, omega_swap v u]
  ring

lemma metric_add_left (x u v w : V) : metric x (u + v) w = metric x u w + metric x v w := by
  rw [metric_swap x (u + v), metric_add, metric_swap x w u, metric_swap x w v]

lemma metric_smul_left (x u v : V) (a : ℝ) : metric x (a • u) v = a * metric x u v := by
  rw [metric_swap x (a • u), metric_smul, metric_swap x v u]

lemma connection_add_left (x u v w : V) :
    connection x (u + v) w = connection x u w + connection x v w := by
  rw [connection_swap x (u + v), connection_add, connection_swap x w u, connection_swap x w v]

lemma connection_smul_left (x u v : V) (a : ℝ) :
    connection x (a • u) v = a • connection x u v := by
  rw [connection_swap x (a • u), connection_smul, connection_swap x v u]

lemma section_shear (x u v : V) (a : ℝ) :
    curvature x u (v + a • u) u (v + a • u) = curvature x u v u v := by
  simp only [sectional_eq, dot_add, dot_add_left, dot_smul, dot_smul_left, omega_add, omega_smul,
    omega_self, mul_zero, add_zero, connection_add, connection_add_left,
    connection_smul, connection_smul_left, metric_add, metric_add_left, metric_smul, metric_smul_left,
    dot_swap v u, connection_swap x v u, metric_swap x (connection x u u) (connection x u v)]
  ring

lemma section_smul (x u v : V) (a b : ℝ) :
    curvature x (a • u) (b • v) (a • u) (b • v) =
      a ^ 2 * b ^ 2 * curvature x u v u v := by
  simp only [sectional_eq, dot_smul_left, dot_smul, omega_smul_left, omega_smul, connection_smul,
    connection_smul_left, metric_smul, metric_smul_left]
  ring

lemma metric_smooth : ContDiff ℝ ∞ (fun p : V × V × V ↦ metric p.1 p.2.1 p.2.2) := by
  unfold metric scale dot omega
  fun_prop

lemma negative_near_origin :
    ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ ∀ x ∈ U, ∀ u v, curvature x u v u v ≤ 0 := by
  let K : Set (V × V) :=
    {p | dot p.1 p.1 = 1} ∩ {p | dot p.2 p.2 = 1} ∩ {p | dot p.1 p.2 = 0}
  have hKclosed : IsClosed K := by
    unfold K
    apply IsClosed.inter (IsClosed.inter ?_ ?_)
    all_goals apply isClosed_eq <;> (try unfold dot) <;> fun_prop
  have hnorm (u : V) (hu : dot u u = 1) : ‖u‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hi := dot_sq_le u i
    rw [hu] at hi
    constructor <;> nlinarith
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : V × V) 1).of_isClosed_subset hKclosed ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨hnorm p.1 hp.1.1, hnorm p.2 hp.1.2⟩
  have hF : Continuous (fun p : V × (V × V) ↦ curvature p.1 p.2.1 p.2.2 p.2.1 p.2.2) := by
    simp only [sectional_eq]
    have hc := connection_smooth.continuous
    have hm := metric_smooth.continuous
    have hdot : Continuous (fun p : V × V ↦ dot p.1 p.2) := by unfold dot; fun_prop
    have homega : Continuous (fun p : V × V ↦ omega p.1 p.2) := by unfold omega; fun_prop
    change Continuous (fun p : V × (V × V) ↦
      (fun q : V × V ↦ dot q.1 q.2) (p.2.1, p.2.2) ^ 2 -
      (fun q : V × V ↦ dot q.1 q.2) (p.2.1, p.2.1) *
      (fun q : V × V ↦ dot q.1 q.2) (p.2.2, p.2.2) -
      6 * (fun q : V × V ↦ omega q.1 q.2) (p.2.1, p.2.2) ^ 2 -
      (fun q : V × V × V ↦ metric q.1 q.2.1 q.2.2)
        (p.1, (fun q : V × V × V ↦ connection q.1 q.2.1 q.2.2) (p.1, p.2.2, p.2.2),
         (fun q : V × V × V ↦ connection q.1 q.2.1 q.2.2) (p.1, p.2.1, p.2.1)) +
      (fun q : V × V × V ↦ metric q.1 q.2.1 q.2.2)
        (p.1, (fun q : V × V × V ↦ connection q.1 q.2.1 q.2.2) (p.1, p.2.1, p.2.2),
         (fun q : V × V × V ↦ connection q.1 q.2.1 q.2.2) (p.1, p.2.1, p.2.2)))
    fun_prop
  let N : Set (V × (V × V)) := {p | curvature p.1 p.2.1 p.2.2 p.2.1 p.2.2 < 0}
  have hN : IsOpen N := isOpen_lt hF continuous_const
  have hprod : ({0} : Set V) ×ˢ K ⊆ N := by
    rintro ⟨x, u, v⟩ ⟨hx, hp⟩
    have hx' : x = 0 := hx
    subst x
    have hu : dot u u = 1 := hp.1.1
    have hv : dot v v = 1 := hp.1.2
    have huv : dot u v = 0 := hp.2
    change curvature 0 u v u v < 0
    rw [sectional_eq, hu, hv, huv]
    simp [connection, lower_zero, inverseMetric, dot, metric_zero]
    nlinarith [sq_nonneg (omega u v)]
  obtain ⟨U, B, hU, _, h0, hB, hUB⟩ := generalized_tube_lemma isCompact_singleton hK hN hprod
  refine ⟨U, hU, h0 rfl, ?_⟩
  intro x hx u v
  by_cases hu : u = 0
  · simp [hu, section_zero_left]
  let a := -(dot u v / dot u u)
  let w := v + a • u
  have huw : dot u w = 0 := by
    dsimp [w, a]
    rw [dot_add, dot_smul]
    field_simp [(dot_pos u hu).ne']
    <;> ring
  have heq : curvature x u w u w = curvature x u v u v := section_shear x u v a
  rw [← heq]
  by_cases hw : w = 0
  · simp [hw, section_zero_right]
  let c := (Real.sqrt (dot u u))⁻¹
  let d := (Real.sqrt (dot w w))⁻¹
  have normalized (z : V) (hz : z ≠ 0) :
      dot ((Real.sqrt (dot z z))⁻¹ • z) ((Real.sqrt (dot z z))⁻¹ • z) = 1 := by
    rw [dot_smul_left, dot_smul, ← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt (dot_nonneg z)]
    exact inv_mul_cancel₀ (dot_pos z hz).ne'
  have hmem : (c • u, d • w) ∈ K := by
    refine ⟨⟨normalized u hu, normalized w hw⟩, ?_⟩
    change dot (c • u) (d • w) = 0
    rw [dot_smul_left, dot_smul, huw, mul_zero, mul_zero]
  have hneg : curvature x (c • u) (d • w) (c • u) (d • w) < 0 :=
    hUB (show (x, c • u, d • w) ∈ U ×ˢ B from ⟨hx, hB hmem⟩)
  rw [section_smul] at hneg
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 (dot_pos u hu))
  have hd : 0 < d := inv_pos.mpr (Real.sqrt_pos.2 (dot_pos w hw))
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg (by positivity) h.le)) hneg

lemma hermitian_example :
    hermitian 0 ![1, Complex.I, 0, 0] ![0, 0, 1, Complex.I] = 4 := by
  simp [hermitian, Fin.sum_univ_four]
  simp only [origin_curvature]
  apply Complex.ext <;>
    norm_num [dot, lower, omega, rot, unit, Fin.ext_iff, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_mul_I]

end OMA.X_mo_332796

open OMA.S_mo_332796 OMA.X_mo_332796 in
theorem OMA.solution : type_of% @OMA.S_mo_332796.main := by
  refine ⟨metric_smooth, metric_swap, ?_, connection_swap, metric_compat, ?_⟩
  · intro x u hu
    exact add_pos_of_pos_of_nonneg (mul_pos (scale_pos x) (dot_pos u hu))
      (by nlinarith [sq_nonneg (omega x u)])
  · obtain ⟨U, hU, h0, hneg⟩ := negative_near_origin
    exact ⟨U, hU, h0, hneg, _, _, hermitian_example⟩
