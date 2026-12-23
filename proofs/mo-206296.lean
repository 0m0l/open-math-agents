import OMAStatements.S_mo_206296
import Mathlib

namespace OMA.P_mo_206296

open Filter Topology

/-- positive part to the power k -/
def G (k : ℕ) (t : ℝ) : ℝ := (max t 0) ^ k

lemma G_cont (k : ℕ) : Continuous (G k) := (continuous_id.max continuous_const).pow k

lemma G_neg (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (h : t ≤ 0) : G k t = 0 := by
  have hk' : k ≠ 0 := by omega
  simp [G, max_eq_right h, hk']

lemma G_pos (k : ℕ) (t : ℝ) (h : 0 ≤ t) : G k t = t ^ k := by
  simp [G, max_eq_left h]

lemma G_deriv (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (G (k + 1)) ((k + 1 : ℝ) * G k t) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 : G (k + 1) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact G_neg (k + 1) (by omega) s (le_of_lt hs)
    rw [G_neg k hk t h.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h1
  · subst h
    rw [hasDerivAt_iff_tendsto_slope_zero, G_neg k hk 0 le_rfl, mul_zero]
    have hc : Tendsto (G k) (𝓝[≠] 0) (𝓝 0) := by
      have h2 := (G_cont k).tendsto 0
      rw [G_neg k hk 0 le_rfl] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [zero_add, G_neg (k + 1) (by omega) 0 le_rfl, sub_zero, smul_eq_mul]
    rcases le_or_gt s 0 with h | h
    · rw [G_neg k hk s h, G_neg (k + 1) (by omega) s h, mul_zero]
    · rw [G_pos k s h.le, G_pos (k + 1) s h.le, pow_succ]
      field_simp
  · have h1 : G (k + 1) =ᶠ[𝓝 t] fun s => s ^ (k + 1) := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact G_pos (k + 1) s (le_of_lt hs)
    rw [G_pos k t h.le]
    have h2 := (hasDerivAt_pow (k + 1) t).congr_of_eventuallyEq h1
    exact h2.congr_deriv (by push_cast; simp)

/-- the factor in the first coordinate and its two derivatives -/
def A (t : ℝ) : ℝ := 4 * G 3 t - 7 * G 4 t + 3 * G 5 t
def A1 (t : ℝ) : ℝ := 12 * G 2 t - 28 * G 3 t + 15 * G 4 t
def A2 (t : ℝ) : ℝ := 24 * G 1 t - 84 * G 2 t + 60 * G 3 t

lemma hA (t : ℝ) : HasDerivAt A (A1 t) t := by
  have h3 := G_deriv 2 (by norm_num) t
  have h4 := G_deriv 3 (by norm_num) t
  have h5 := G_deriv 4 (by norm_num) t
  have h := ((h3.const_mul 4).sub (h4.const_mul 7)).add (h5.const_mul 3)
  exact h.congr_deriv (by simp only [A1]; push_cast; ring)

lemma hA1 (t : ℝ) : HasDerivAt A1 (A2 t) t := by
  have h3 := G_deriv 1 (by norm_num) t
  have h4 := G_deriv 2 (by norm_num) t
  have h5 := G_deriv 3 (by norm_num) t
  have h := ((h3.const_mul 12).sub (h4.const_mul 28)).add (h5.const_mul 15)
  exact h.congr_deriv (by simp only [A2]; push_cast; ring)

lemma A2_cont : Continuous A2 :=
  ((continuous_const.mul (G_cont 1)).sub (continuous_const.mul (G_cont 2))).add
    (continuous_const.mul (G_cont 3))

/-- the factor in the second coordinate and its two derivatives -/
def C (y : ℝ) : ℝ := y - 2 * y ^ 3 + y ^ 4
def C1 (y : ℝ) : ℝ := 1 - 6 * y ^ 2 + 4 * y ^ 3
def C2 (y : ℝ) : ℝ := -12 * y + 12 * y ^ 2

lemma hC (y : ℝ) : HasDerivAt C (C1 y) y := by
  have h := ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).const_mul 2)).add (hasDerivAt_pow 4 y)
  exact h.congr_deriv (by simp only [C1]; push_cast; ring)

lemma hC1 (y : ℝ) : HasDerivAt C1 (C2 y) y := by
  have h := ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).const_mul 6)).add
    ((hasDerivAt_pow 3 y).const_mul 4)
  exact h.congr_deriv (by simp only [C2]; push_cast; ring)

lemma C2_cont : Continuous C2 := by
  unfold C2
  fun_prop

/-- the zero function -/
def Z (_ : ℝ) : ℝ := 0

lemma hZ (t : ℝ) : HasDerivAt Z (Z t) t := hasDerivAt_const t (0 : ℝ)

lemma Z_cont : Continuous Z := continuous_const

/-- a product of functions of the two coordinates -/
def V (a c : ℝ → ℝ) (q : Fin 2 → ℝ) : ℝ := a (q 0) * c (q 1)

lemma V_fderiv (a a1 c c1 : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (a1 t) t)
    (hc : ∀ t, HasDerivAt c (c1 t) t) (q : Fin 2 → ℝ) :
    HasFDerivAt (V a c)
      ((a1 (q 0) * c (q 1)) • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
        (a (q 0) * c1 (q 1)) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)) q := by
  have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => a (q 0))
      (a1 (q 0) • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) q :=
    (ha (q 0)).comp_hasFDerivAt q (hasFDerivAt_apply 0 q)
  have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => c (q 1))
      (c1 (q 1) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)) q :=
    (hc (q 1)).comp_hasFDerivAt q (hasFDerivAt_apply 1 q)
  have h := h0.mul h1
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

lemma V_d0 (a a1 c c1 : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (a1 t) t)
    (hc : ∀ t, HasDerivAt c (c1 t) t) (q : Fin 2 → ℝ) :
    fderiv ℝ (V a c) q (Pi.single 0 (1 : ℝ)) = a1 (q 0) * c (q 1) := by
  rw [(V_fderiv a a1 c c1 ha hc q).fderiv]
  simp

lemma V_d1 (a a1 c c1 : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (a1 t) t)
    (hc : ∀ t, HasDerivAt c (c1 t) t) (q : Fin 2 → ℝ) :
    fderiv ℝ (V a c) q (Pi.single 1 (1 : ℝ)) = a (q 0) * c1 (q 1) := by
  rw [(V_fderiv a a1 c c1 ha hc q).fderiv]
  simp

lemma lap_V (a a1 a2 c c1 c2 : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (a1 t) t)
    (ha1 : ∀ t, HasDerivAt a1 (a2 t) t) (hc : ∀ t, HasDerivAt c (c1 t) t)
    (hc1 : ∀ t, HasDerivAt c1 (c2 t) t) (p : Fin 2 → ℝ) :
    ∑ i : Fin 2, (fderiv ℝ (fun y : Fin 2 → ℝ => (fderiv ℝ (V a c) y) (Pi.single i (1 : ℝ))) p)
      (Pi.single i (1 : ℝ)) = a2 (p 0) * c (p 1) + a (p 0) * c2 (p 1) := by
  rw [Fin.sum_univ_two]
  have e0 : (fun y : Fin 2 → ℝ => (fderiv ℝ (V a c) y) (Pi.single 0 (1 : ℝ))) = V a1 c :=
    funext fun y => V_d0 a a1 c c1 ha hc y
  have e1 : (fun y : Fin 2 → ℝ => (fderiv ℝ (V a c) y) (Pi.single 1 (1 : ℝ))) = V a c1 :=
    funext fun y => V_d1 a a1 c c1 ha hc y
  rw [e0, e1, V_d0 a1 a2 c c1 ha1 hc p, V_d1 a a1 c1 c2 ha hc1 p]

lemma lap_congr (u v : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) (h : u =ᶠ[𝓝 p] v) :
    ∑ i : Fin 2, (fderiv ℝ (fun y : Fin 2 → ℝ => (fderiv ℝ u y) (Pi.single i (1 : ℝ))) p)
      (Pi.single i (1 : ℝ)) =
    ∑ i : Fin 2, (fderiv ℝ (fun y : Fin 2 → ℝ => (fderiv ℝ v y) (Pi.single i (1 : ℝ))) p)
      (Pi.single i (1 : ℝ)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (fun y : Fin 2 → ℝ => (fderiv ℝ u y) (Pi.single i (1 : ℝ))) =ᶠ[𝓝 p]
      (fun y : Fin 2 → ℝ => (fderiv ℝ v y) (Pi.single i (1 : ℝ))) :=
    h.fderiv.mono (fun y hy => by simp only; rw [hy])
  rw [h2.fderiv_eq]

lemma cd2 (a a1 a2 : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (a1 t) t)
    (ha1 : ∀ t, HasDerivAt a1 (a2 t) t) (h2 : Continuous a2) : ContDiff ℝ 2 a := by
  have e1 : deriv a = a1 := funext fun t => (ha t).deriv
  have e2 : deriv a1 = a2 := funext fun t => (ha1 t).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (ha t).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv, e2]
  exact ⟨fun t => (ha1 t).differentiableAt, h2⟩

lemma V_contDiff (a a1 a2 c c1 c2 : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (a1 t) t)
    (ha1 : ∀ t, HasDerivAt a1 (a2 t) t) (h2 : Continuous a2) (hc : ∀ t, HasDerivAt c (c1 t) t)
    (hc1 : ∀ t, HasDerivAt c1 (c2 t) t) (h2c : Continuous c2) : ContDiff ℝ 2 (V a c) :=
  ((cd2 a a1 a2 ha ha1 h2).comp (contDiff_apply ℝ ℝ 0)).mul
    ((cd2 c c1 c2 hc hc1 h2c).comp (contDiff_apply ℝ ℝ 1))

/-- the slit square -/
def U : Set (Fin 2 → ℝ) :=
  {p | (-1 < p 0 ∧ p 0 < 1) ∧ (-1 < p 1 ∧ p 1 < 1) ∧ ¬ (p 1 = 0 ∧ 0 ≤ p 0)}

/-- the counterexample function -/
def u (p : Fin 2 → ℝ) : ℝ := A (p 0) * C (max (p 1) 0)

/-- its Laplacian, extended continuously -/
def L (p : Fin 2 → ℝ) : ℝ := A2 (p 0) * C (max (p 1) 0) + A (p 0) * C2 (max (p 1) 0)

lemma rep_pos (p : Fin 2 → ℝ) (h : 0 < p 1) : u =ᶠ[𝓝 p] V A C := by
  have h1 : {q : Fin 2 → ℝ | 0 < q 1} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds h
  filter_upwards [h1] with q hq
  have hq' : (0 : ℝ) < q 1 := hq
  simp [u, V, max_eq_left hq'.le]

lemma rep_neg (p : Fin 2 → ℝ) (h : p 1 < 0) : u =ᶠ[𝓝 p] V A Z := by
  have h1 : {q : Fin 2 → ℝ | q 1 < 0} ∈ 𝓝 p :=
    (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds h
  filter_upwards [h1] with q hq
  have hq' : q 1 < 0 := hq
  simp [u, V, Z, C, max_eq_right hq'.le]

lemma A_neg (t : ℝ) (h : t ≤ 0) : A t = 0 := by
  simp [A, G_neg 3 (by norm_num) t h, G_neg 4 (by norm_num) t h, G_neg 5 (by norm_num) t h]

lemma A2_neg (t : ℝ) (h : t ≤ 0) : A2 t = 0 := by
  simp [A2, G_neg 1 (by norm_num) t h, G_neg 2 (by norm_num) t h, G_neg 3 (by norm_num) t h]

lemma rep_left (p : Fin 2 → ℝ) (h : p 0 < 0) : u =ᶠ[𝓝 p] V Z C := by
  have h1 : {q : Fin 2 → ℝ | q 0 < 0} ∈ 𝓝 p :=
    (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds h
  filter_upwards [h1] with q hq
  have hq' : q 0 < 0 := hq
  simp [u, V, Z, A_neg (q 0) hq'.le]

lemma A_cont : Continuous A := continuous_iff_continuousAt.2 fun t => (hA t).continuousAt

lemma C_cont : Continuous C := by
  unfold C
  fun_prop

lemma C1_cont : Continuous C1 := by
  unfold C1
  fun_prop

lemma max_cont : Continuous (fun p : Fin 2 → ℝ => max (p 1) 0) :=
  (continuous_apply 1).max continuous_const

lemma u_cont : Continuous u :=
  (A_cont.comp (continuous_apply 0)).mul (C_cont.comp max_cont)

lemma L_cont : Continuous L :=
  ((A2_cont.comp (continuous_apply 0)).mul (C_cont.comp max_cont)).add
    ((A_cont.comp (continuous_apply 0)).mul (C2_cont.comp max_cont))

lemma U_open : IsOpen U :=
  ((isOpen_lt continuous_const (continuous_apply 0)).and
    (isOpen_lt (continuous_apply 0) continuous_const)).and
  (((isOpen_lt continuous_const (continuous_apply 1)).and
    (isOpen_lt (continuous_apply 1) continuous_const)).and
  ((isClosed_eq (continuous_apply 1) continuous_const).and
    (isClosed_le continuous_const (continuous_apply 0))).not)

lemma U_bdd : Bornology.IsBounded U := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset (fun p hp => ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, _⟩ := hp
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · exact ⟨h1.le, h2.le⟩
  · exact ⟨h3.le, h4.le⟩

lemma U_preconn : IsPreconnected U := by
  have hc : (![-1 / 2, 0] : Fin 2 → ℝ) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  have hstar : StarConvex ℝ (![-1 / 2, 0] : Fin 2 → ℝ) U := by
    intro p hp a b ha hb hab
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hp
    have e0 : (a • (![-1 / 2, 0] : Fin 2 → ℝ) + b • p) 0 = a * (-1 / 2) + b * p 0 := by simp
    have e1 : (a • (![-1 / 2, 0] : Fin 2 → ℝ) + b • p) 1 = b * p 1 := by simp
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [e0]; norm_num
      · rw [e0]; norm_num
      · rw [e1]; norm_num
      · rw [e1]; norm_num
      · rw [e0, e1]; norm_num
    · have m1 := mul_pos hb0 (by linarith : (0 : ℝ) < p 0 + 1)
      have m2 := mul_pos hb0 (by linarith : (0 : ℝ) < 1 - p 0)
      have m3 := mul_pos hb0 (by linarith : (0 : ℝ) < p 1 + 1)
      have m4 := mul_pos hb0 (by linarith : (0 : ℝ) < 1 - p 1)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [e0]; linarith
      · rw [e0]; linarith
      · rw [e1]; linarith
      · rw [e1]; linarith
      · rw [e0, e1]
        rintro ⟨hy, hx⟩
        have hp1 : p 1 = 0 := by
          rcases mul_eq_zero.mp hy with h | h
          · exact absurd h hb0.ne'
          · exact h
        have hp0 : p 0 < 0 := by
          by_contra hh
          exact h5 ⟨hp1, not_lt.mp hh⟩
        have := mul_neg_of_pos_of_neg hb0 hp0
        linarith
  exact (hstar.isPathConnected hc).isConnected.isPreconnected

lemma u_cd : ContDiffOn ℝ 2 u U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  rcases lt_trichotomy (p 1) 0 with h | h | h
  · exact (V_contDiff A A1 A2 Z Z Z hA hA1 A2_cont hZ hZ Z_cont).contDiffAt.congr_of_eventuallyEq
      (rep_neg p h)
  · have h0 : p 0 < 0 := by
      by_contra hh
      exact hp.2.2 ⟨h, not_lt.mp hh⟩
    exact (V_contDiff Z Z Z C C1 C2 hZ hZ Z_cont hC hC1 C2_cont).contDiffAt.congr_of_eventuallyEq
      (rep_left p h0)
  · exact (V_contDiff A A1 A2 C C1 C2 hA hA1 A2_cont hC hC1 C2_cont).contDiffAt.congr_of_eventuallyEq
      (rep_pos p h)

lemma L_eq (p : Fin 2 → ℝ) (hp : p ∈ U) :
    L p = ∑ i : Fin 2,
      (fderiv ℝ (fun y : Fin 2 → ℝ => (fderiv ℝ u y) (Pi.single i (1 : ℝ))) p)
        (Pi.single i (1 : ℝ)) := by
  rcases lt_trichotomy (p 1) 0 with h | h | h
  · rw [lap_congr u _ p (rep_neg p h), lap_V A A1 A2 Z Z Z hA hA1 hZ hZ p]
    simp [L, Z, max_eq_right h.le, C, C2]
  · have h0 : p 0 < 0 := by
      by_contra hh
      exact hp.2.2 ⟨h, not_lt.mp hh⟩
    rw [lap_congr u _ p (rep_left p h0), lap_V Z Z Z C C1 C2 hZ hZ hC hC1 p]
    simp [L, Z, A_neg _ h0.le, A2_neg _ h0.le]
  · rw [lap_congr u _ p (rep_pos p h), lap_V A A1 A2 C C1 C2 hA hA1 hC hC1 p]
    simp [L, max_eq_left h.le]

lemma A_one : A 1 = 0 := by
  simp [A, G]
  norm_num

lemma A2_one : A2 1 = 0 := by
  simp [A2, G]
  norm_num

lemma A_half : A (1 / 2) = 5 / 32 := by
  have h : max (1 / 2 : ℝ) 0 = 1 / 2 := max_eq_left (by norm_num)
  simp only [A, G, h]
  norm_num

lemma frontier_zero (p : Fin 2 → ℝ) (hp : p ∈ frontier U) : u p = 0 ∧ L p = 0 := by
  have hcl : closure U ⊆ {p : Fin 2 → ℝ | (-1 ≤ p 0 ∧ p 0 ≤ 1) ∧ (-1 ≤ p 1 ∧ p 1 ≤ 1)} :=
    closure_minimal (fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.1.le, hp.2.1.2.le⟩⟩)
      (((isClosed_le continuous_const (continuous_apply 0)).and
        (isClosed_le (continuous_apply 0) continuous_const)).and
      ((isClosed_le continuous_const (continuous_apply 1)).and
        (isClosed_le (continuous_apply 1) continuous_const)))
  rw [frontier, U_open.interior_eq] at hp
  have h1 := hcl hp.1
  have h2 : p 0 = -1 ∨ p 0 = 1 ∨ p 1 = -1 ∨ p 1 = 1 ∨ (p 1 = 0 ∧ 0 ≤ p 0) := by
    by_contra hcon
    simp only [not_or] at hcon
    exact hp.2 ⟨⟨lt_of_le_of_ne h1.1.1 (Ne.symm hcon.1), lt_of_le_of_ne h1.1.2 hcon.2.1⟩,
      ⟨lt_of_le_of_ne h1.2.1 (Ne.symm hcon.2.2.1), lt_of_le_of_ne h1.2.2 hcon.2.2.2.1⟩,
      hcon.2.2.2.2⟩
  have m1 : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  have m2 : max (1 : ℝ) 0 = 1 := max_eq_left (by norm_num)
  rcases h2 with h | h | h | h | ⟨h, -⟩
  · have hn : p 0 ≤ 0 := by rw [h]; norm_num
    simp [u, L, A_neg _ hn, A2_neg _ hn]
  · simp [u, L, h, A_one, A2_one]
  · simp [u, L, h, C, C2]
  · simp only [u, L, h, m2, C, C2]
    norm_num
  · simp [u, L, h, C, C2]

lemma no_ext (D : (Fin 2 → ℝ) → ((Fin 2 → ℝ) →L[ℝ] ℝ)) (hD : ContinuousOn D (closure U))
    (hDU : ∀ x ∈ U, D x = fderiv ℝ u x) : False := by
  let γ : ℝ → Fin 2 → ℝ := fun s => ![1 / 2, s]
  have g0 : ∀ s, γ s 0 = 1 / 2 := fun s => rfl
  have g1 : ∀ s, γ s 1 = s := fun s => rfl
  have hγ : Continuous γ := by
    refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hmemU : ∀ s : ℝ, s ≠ 0 → -1 < s → s < 1 → γ s ∈ U := by
    intro s h0 h1 h2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [g0]; norm_num
    · rw [g0]; norm_num
    · rw [g1]; exact h1
    · rw [g1]; exact h2
    · rw [g1]; exact fun h => h0 h.1
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ U := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact hmemU s hs.1.ne' (by linarith [hs.1]) hs.2
  have hev_neg : ∀ᶠ s in 𝓝[<] (0 : ℝ), γ s ∈ U := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with s hs
    exact hmemU s hs.2.ne hs.1 (by linarith [hs.2])
  have hz : γ 0 ∈ closure U :=
    mem_closure_of_tendsto ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds) hev_pos
  have hDz := hD (γ 0) hz
  have key : ∀ l : Filter ℝ, l ≤ 𝓝 0 → (∀ᶠ s in l, γ s ∈ U) →
      Tendsto (fun s => D (γ s) (Pi.single 1 (1 : ℝ))) l
        (𝓝 (D (γ 0) (Pi.single 1 (1 : ℝ)))) := by
    intro l hl hev
    have h1 : Tendsto γ l (𝓝[closure U] (γ 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hγ.tendsto 0).mono_left hl,
        hev.mono (fun s hs => subset_closure hs)⟩
    have h2 : Tendsto (fun s => D (γ s)) l (𝓝 (D (γ 0))) := hDz.tendsto.comp h1
    have h3 : Continuous (fun f : (Fin 2 → ℝ) →L[ℝ] ℝ => f (Pi.single 1 (1 : ℝ))) :=
      continuous_id.clm_apply continuous_const
    exact (h3.tendsto _).comp h2
  have hp := key (𝓝[>] 0) nhdsWithin_le_nhds hev_pos
  have hn := key (𝓝[<] 0) nhdsWithin_le_nhds hev_neg
  have vp : ∀ᶠ s in 𝓝[>] (0 : ℝ), D (γ s) (Pi.single 1 (1 : ℝ)) = A (1 / 2) * C1 s := by
    filter_upwards [hev_pos, self_mem_nhdsWithin] with s hs hs0
    have hs0' : (0 : ℝ) < γ s 1 := hs0
    rw [hDU _ hs, (rep_pos (γ s) hs0').fderiv_eq, V_d1 A A1 C C1 hA hC, g0, g1]
  have vn : ∀ᶠ s in 𝓝[<] (0 : ℝ), D (γ s) (Pi.single 1 (1 : ℝ)) = 0 := by
    filter_upwards [hev_neg, self_mem_nhdsWithin] with s hs hs0
    have hs0' : γ s 1 < 0 := hs0
    rw [hDU _ hs, (rep_neg (γ s) hs0').fderiv_eq, V_d1 A A1 Z Z hA hZ]
    simp [Z]
  have e1 : D (γ 0) (Pi.single 1 (1 : ℝ)) = 0 :=
    tendsto_nhds_unique (hn.congr' vn) tendsto_const_nhds
  have e2 : D (γ 0) (Pi.single 1 (1 : ℝ)) = A (1 / 2) * C1 0 :=
    tendsto_nhds_unique (hp.congr' vp)
      (((continuous_const.mul C1_cont).tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [e1, A_half] at e2
  norm_num [C1] at e2

end OMA.P_mo_206296

open OMA.P_mo_206296 in
theorem OMA.solution : type_of% @OMA.S_mo_206296.main := by
  intro H
  obtain ⟨D, hD, hDU⟩ := H 2 U u L U_preconn U_open U_bdd u_cont.continuousOn u_cd
    L_cont.continuousOn L_eq frontier_zero
  exact no_ext D hD hDU
