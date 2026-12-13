import OMAStatements.S_mo_511698

open Filter Set Matrix
open scoped Matrix Topology

namespace Spectral511698

noncomputable section

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev Vec := Fin 2 → ℝ
private def eigenvalue (a w : ℝ) : ℝ := w^2 + (a/2)^2
private def sn (w x : ℝ) : ℝ := Real.sin (w*x) / w
private def cs (w x : ℝ) : ℝ := Real.cos (w*x)

private def core (a w x : ℝ) : Mat :=
  !![cs w x - (a/2) * sn w x, sn w x;
    -eigenvalue a w * sn w x, cs w x + (a/2) * sn w x]

private def prop (a w x : ℝ) : Mat := Real.exp (a*x/2) • core a w x

private theorem prop_zero (a w : ℝ) : prop a w 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [prop, core, sn, cs]

private theorem diff_sn {w : ℝ} (hw : w ≠ 0) (x : ℝ) :
    HasDerivAt (sn w) (cs w x) x := by
  have hh := ((Real.hasDerivAt_sin (w*x)).comp x ((hasDerivAt_id x).const_mul w)).div_const w
  convert! hh using 1
  unfold cs
  rw [mul_one, mul_div_cancel_right₀ _ hw]

private theorem diff_cs (w x : ℝ) :
    HasDerivAt (cs w) (-(w^2) * sn w x) x := by
  by_cases hw : w = 0
  · subst w
    have hh : cs 0 = fun _ : ℝ => 1 := by funext t; simp [cs]
    simpa [hh] using (hasDerivAt_const x (1 : ℝ))
  have hh := (Real.hasDerivAt_cos (w*x)).comp x ((hasDerivAt_id x).const_mul w)
  convert! hh using 1
  unfold sn
  field_simp

private theorem diff_prop_zero (a : ℝ) {w : ℝ} (hw : w ≠ 0) (p : Vec) (x : ℝ) :
    HasDerivAt (fun t => (prop a w t *ᵥ p) 0) ((prop a w x *ᵥ p) 1) x := by
  have he := (Real.hasDerivAt_exp (a*x/2)).comp x (((hasDerivAt_id x).const_mul a).div_const 2)
  have hc := diff_cs w x
  have hs := diff_sn hw x
  have hh := he.mul (((hc.sub (hs.const_mul (a/2))).mul_const (p 0)).add (hs.mul_const (p 1)))
  convert! hh using 1
  · funext t
    simp [prop, core, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.mul_apply, Pi.add_apply,
      Pi.sub_apply, Function.comp_apply]
    ring
  · simp [prop, core, Matrix.mulVec, dotProduct, Fin.sum_univ_two, eigenvalue, Pi.add_apply,
      Pi.sub_apply, Function.comp_apply]
    ring

private theorem diff_prop_one (a : ℝ) {w : ℝ} (hw : w ≠ 0) (p : Vec) (x : ℝ) :
    HasDerivAt (fun t => (prop a w t *ᵥ p) 1)
      (a * (prop a w x *ᵥ p) 1 - eigenvalue a w * (prop a w x *ᵥ p) 0) x := by
  have he := (Real.hasDerivAt_exp (a*x/2)).comp x (((hasDerivAt_id x).const_mul a).div_const 2)
  have hc := diff_cs w x
  have hs := diff_sn hw x
  have hh := he.mul (((hs.const_mul (-eigenvalue a w)).mul_const (p 0)).add
    ((hc.add (hs.const_mul (a/2))).mul_const (p 1)))
  convert! hh using 1
  · funext t
    simp [prop, core, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.mul_apply, Pi.add_apply,
      Function.comp_apply]
    ring
  · simp [prop, core, Matrix.mulVec, dotProduct, Fin.sum_univ_two, eigenvalue, Pi.add_apply,
      Function.comp_apply]
    ring

private theorem cs_sq_add (w x : ℝ) : cs w x ^ 2 + w^2 * sn w x ^ 2 = 1 := by
  by_cases hw : w = 0
  · simp [hw, cs, sn]
  have h : w * sn w x = Real.sin (w*x) := by
    unfold sn
    field_simp
  have hs : w^2 * sn w x^2 = Real.sin (w*x)^2 := by rw [← h, mul_pow]
  rw [hs, cs, add_comm, Real.sin_sq_add_cos_sq]

private theorem core_det (a w x : ℝ) : (core a w x).det = 1 := by
  rw [core, Matrix.det_fin_two_of]
  unfold eigenvalue
  linear_combination cs_sq_add w x

private def transMat (a w L : ℝ) : Mat := prop a w L * prop (-a) w L

private theorem transMat_eq (a w L : ℝ) : transMat a w L = core a w L * core (-a) w L := by
  simp only [transMat, prop, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add]
  rw [show -a*L/2 + a*L/2 = 0 by ring, Real.exp_zero, one_smul]

private theorem transMat_det (a w L : ℝ) : (transMat a w L).det = 1 := by
  rw [transMat_eq, Matrix.det_mul, core_det, core_det, mul_one]

private theorem transMat_upper (a w L : ℝ) :
    transMat a w L 0 1 = 2 * sn w L * (cs w L - a/2 * sn w L) := by
  simp [transMat_eq, core, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def delta (a L w : ℝ) : ℝ := 1 - 2 * eigenvalue a w * sn w L ^ 2

private theorem transMat_trace (a w L : ℝ) : (transMat a w L).trace = 2 * delta a L w := by
  rw [transMat_eq, Matrix.trace_fin_two]
  simp [core, Matrix.mul_apply, Fin.sum_univ_two, delta, eigenvalue]
  linear_combination 2 * cs_sq_add w L

private theorem delta_cont (a L : ℝ) {u v : ℝ} (hu : 0 < u) :
    ContinuousOn (delta a L) (Icc u v) := by
  intro w hw
  have hden : w ≠ 0 := (hu.trans_le hw.1).ne'
  apply ContinuousAt.continuousWithinAt
  have hs : ContinuousAt (fun t : ℝ => Real.sin (t * L) / t) w :=
    ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt).div
      continuousAt_id hden
  unfold delta eigenvalue sn
  fun_prop

private theorem ch {T : Mat} (hT : T.det = 1) :
    T*T = T.trace • T - 1 := by
  rw [Matrix.det_fin_two] at hT
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    nlinarith only [hT]

private theorem upper_power {T : Mat} (hT : T.det = 1) {θ : ℝ}
    (ht : T.trace = 2 * Real.cos θ) (hs : Real.sin θ ≠ 0) (n : ℕ) :
    (T^n) 0 1 = Real.sin ((n : ℝ) * θ) / Real.sin θ * T 0 1 := by
  have hrec (m : ℕ) : (T^(m+2)) 0 1 = (2 * Real.cos θ) * (T^(m+1)) 0 1 - (T^m) 0 1 := by
    rw [pow_add, pow_two, ch hT, ht, mul_sub, Matrix.mul_smul, mul_one, ← pow_succ]
    rfl
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hs]
  | more m hm hmp =>
    rw [hrec, hm, hmp]
    push_cast
    have h₁ : ((m : ℝ) + 2) * θ = (((m : ℝ) + 1) * θ) + θ := by ring
    have h₂ : (m : ℝ) * θ = (((m : ℝ) + 1) * θ) - θ := by ring
    rw [h₁, Real.sin_add, h₂, Real.sin_sub]
    ring

private theorem upper_power_zero {T : Mat} (h : T 0 1 = 0) (n : ℕ) : (T^n) 0 1 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h, ih]

private theorem sn_bounds {w L : ℝ} (hw : 0 < w) (hL : 0 ≤ L) (h : w*L ≤ Real.pi/2) :
    2*L/Real.pi ≤ sn w L ∧ sn w L ≤ L := by
  unfold sn
  constructor
  · apply (le_div_iff₀ hw).2
    simpa only [mul_assoc, mul_div_assoc, mul_comm, mul_left_comm] using
      Real.mul_le_sin (mul_nonneg hw.le hL) h
  · apply (div_le_iff₀ hw).2
    rw [mul_comm]
    simpa only [mul_comm] using Real.sin_le (mul_nonneg hw.le hL)

private theorem length_mul {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi / 2 := by
  have hh : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp

private theorem freq_top {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    let L := Real.pi / (2 * (k : ℝ))
    ∃ b ∈ Ioo (1/4 : ℝ) (k : ℝ),
      cs b L = a/2 * sn b L ∧ b ≤ (k : ℝ) - a/Real.pi := by
  dsimp only
  let L := Real.pi / (2 * (k : ℝ))
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < L := by dsimp [L]; positivity
  have hκ : (k : ℝ) * L = Real.pi / 2 := length_mul (by omega)
  let f := fun w : ℝ => cs w L - a/2 * sn w L
  have hf : ContinuousOn f (Icc (1/4 : ℝ) (k : ℝ)) := by
    intro w hw
    have hden : w ≠ 0 := (show 0 < w by linarith [hw.1]).ne'
    have hsn : ContinuousAt (fun t : ℝ => Real.sin (t * L) / t) w :=
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt.div
        continuousAt_id hden
    apply ContinuousAt.continuousWithinAt
    dsimp [f,cs,sn]
    fun_prop
  have hlo : (1/4 : ℝ) * L ≤ Real.pi/3 := by
    have h := mul_le_mul_of_nonneg_right hkr hL.le
    linarith [Real.pi_pos]
  have hlo' : 0 < f (1/4) := by
    have hcos : (1/2 : ℝ) ≤ cs (1/4) L := by
      unfold cs
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hlo
    have hs := (sn_bounds (by norm_num : (0 : ℝ) < 1/4) hL.le (by linarith [Real.pi_pos])).2
    have hsmall : a / 2 * sn (1/4) L ≤ L / 4 := by
      calc
        _ ≤ a/2 * L := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ L / 4 := by nlinarith
    have hL' : L < 1 := by linarith [mul_le_mul_of_nonneg_right hkr hL.le, Real.pi_lt_four]
    dsimp [f]
    linarith
  have hhi : f (k : ℝ) < 0 := by
    have hsn : 0 < sn (k : ℝ) L := lt_of_lt_of_le (by positivity) (sn_bounds (by positivity) hL.le hκ.le).1
    dsimp [f,cs]
    rw [hκ, Real.cos_pi_div_two, zero_sub]
    exact neg_neg_of_pos (mul_pos (by positivity) hsn)
  obtain ⟨b,hb,hfb⟩ := intermediate_value_Icc' (show (1/4 : ℝ) ≤ k by linarith) hf
    (show (0 : ℝ) ∈ Icc (f k) (f (1/4)) from ⟨hhi.le,hlo'.le⟩)
  have hb' : b ∈ Ioo (1/4 : ℝ) (k : ℝ) := by
    refine ⟨hb.1.lt_of_ne ?_, hb.2.lt_of_ne ?_⟩ <;> intro he
    · rw [he, hfb] at hlo'
      exact (lt_irrefl _ hlo')
    · rw [← he, hfb] at hhi
      exact (lt_irrefl _ hhi)
  have hroot : cs b L = a/2 * sn b L := sub_eq_zero.1 hfb
  refine ⟨b, hb', hroot, ?_⟩
  have hs := (sn_bounds (by linarith [hb'.1]) hL.le
    ((mul_le_mul_of_nonneg_right hb.2 hL.le).trans hκ.le)).1
  have hcos : cs b L ≤ ((k : ℝ) - b)*L := by
    have he : b*L = Real.pi/2 - ((k : ℝ)-b)*L := by linarith
    rw [cs, he, Real.cos_pi_div_two_sub]
    exact Real.sin_le (mul_nonneg (sub_nonneg.2 hb.2) hL.le)
  rw [hroot] at hcos
  have hm := (mul_le_mul_of_nonneg_left hs (show 0 ≤ a/2 by positivity)).trans hcos
  have hm' : (a/Real.pi)*L ≤ ((k : ℝ)-b)*L := by
    rw [show a/2 * (2*L/Real.pi) = (a/Real.pi)*L by ring] at hm
    exact hm
  linarith [(le_of_mul_le_mul_right hm' hL)]

private theorem delta_top {a b L : ℝ} (hh : cs b L = a/2 * sn b L) : delta a L b = -1 := by
  have hs := cs_sq_add b L
  rw [hh] at hs
  unfold delta eigenvalue
  linear_combination -2 * hs

private theorem delta_low {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    let L := Real.pi / (2 * (k : ℝ))
    Real.cos (Real.pi / (k : ℝ)) < delta a L (1/4) := by
  dsimp only
  let L := Real.pi / (2 * (k : ℝ))
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < L := by dsimp [L]; positivity
  have hL' : L ≤ Real.pi/2 := by
    have hκ : (k : ℝ) * L = Real.pi/2 := length_mul (by omega)
    linarith [mul_le_mul_of_nonneg_right hkr hL.le]
  have hs := sn_bounds (by norm_num : (0 : ℝ) < 1/4) hL.le (by linarith [Real.pi_pos])
  have hs0 : 0 ≤ sn (1/4) L := le_trans (by positivity) hs.1
  have hsin := Real.mul_le_sin hL.le hL'
  have hsin' : L / 2 < Real.sin L := by
    have h : L / 2 < 2 / Real.pi * L := by
      rw [show L / 2 = (1/2 : ℝ)*L by ring]
      apply mul_lt_mul_of_pos_right _ hL
      exact (lt_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
    exact h.trans_le hsin
  have hμ : eigenvalue a (1/4) ≤ 1/8 := by
    unfold eigenvalue
    nlinarith [sq_le_sq₀ ha.le (by norm_num : (0 : ℝ) ≤ 1/2) |>.2 ha']
  have hsq : sn (1/4) L ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hs0 hL.le).2 hs.2
  have hlt : (L / 2) ^ 2 < Real.sin L ^ 2 := (sq_lt_sq₀ (by positivity)
    (by linarith : 0 ≤ Real.sin L)).2 hsin'
  have hh := mul_le_mul hμ hsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/8)
  change Real.cos (Real.pi / (k : ℝ)) < delta a L (1/4)
  have he : Real.pi / (k : ℝ) = 2*L := by
    dsimp [L]
    ring
  rw [he, Real.cos_two_mul, delta]
  nlinarith [Real.sin_sq_add_cos_sq L, sq_nonneg L]

private def cellDrift (a : ℝ) (r : ℕ) : ℝ := if r % 2 = 0 then -a else a

private theorem cellDrift_sq (a : ℝ) (r : ℕ) :
    eigenvalue (cellDrift a r) = eigenvalue a := by
  funext w
  unfold cellDrift eigenvalue
  split_ifs <;> ring

private def drift (a L : ℝ) (x : ℝ) : ℝ := cellDrift a ⌊x / L⌋₊

private theorem drift_abs {a : ℝ} (ha : 0 ≤ a) (L x : ℝ) : |drift a L x| = a := by
  unfold drift cellDrift
  split_ifs <;> simp [abs_of_nonneg ha]

private theorem drift_cell (a : ℝ) {L : ℝ} (hL : 0 < L) (r : ℕ) {x : ℝ}
    (hx : x ∈ Ioo ((r : ℝ) * L) (((r : ℝ) + 1) * L)) : drift a L x = cellDrift a r := by
  have hx0 : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg _) hL.le).trans hx.1.le
  unfold drift
  rw [(Nat.floor_eq_iff (div_nonneg hx0 hL.le)).2
    ⟨(le_div_iff₀ hL).2 hx.1.le, (div_lt_iff₀ hL).2 hx.2⟩]

private def initial : Vec := ![0, 1]

private def states (a w L : ℝ) : ℕ → Vec
  | 0 => initial
  | n+1 => prop (cellDrift a n) w L *ᵥ states a w L n

private theorem states_even (a w L : ℝ) (n : ℕ) :
    states a w L (2*n) = (transMat a w L)^n *ᵥ initial := by
  induction n with
  | zero => simp [states]
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, states, states, ih]
    have h₀ : (2*n) % 2 = 0 := by omega
    have h₁ : (2*n+1) % 2 ≠ 0 := by omega
    simp only [cellDrift, h₀, h₁, if_true, if_false]
    rw [Matrix.mulVec_mulVec, ← transMat, Matrix.mulVec_mulVec, ← pow_succ']

private def piece (a w L : ℝ) (r : ℕ) (i : Fin 2) (x : ℝ) : ℝ :=
  (prop (cellDrift a r) w (x - (r : ℝ)*L) *ᵥ states a w L r) i

private theorem piece_boundary (a w L : ℝ) (r : ℕ) (i : Fin 2) :
    piece a w L r i (((r+1 : ℕ) : ℝ)*L) = piece a w L (r+1) i (((r+1 : ℕ) : ℝ)*L) := by
  have h : ((r+1 : ℕ) : ℝ)*L - (r : ℝ)*L = L := by push_cast; ring
  unfold piece
  rw [h, sub_self, prop_zero, Matrix.one_mulVec]
  rfl

private theorem piece_diff (a : ℝ) {w : ℝ} (hw : w ≠ 0) (L : ℝ) (r : ℕ) (x : ℝ) :
    HasDerivAt (piece a w L r 0) (piece a w L r 1 x) x := by
  have hh := (diff_prop_zero (cellDrift a r) hw (states a w L r) (x - (r : ℝ)*L)).comp x
      ((hasDerivAt_id x).sub_const ((r : ℝ)*L))
  convert! hh using 1
  simp [piece]

private theorem piece_diff' (a : ℝ) {w : ℝ} (hw : w ≠ 0) (L : ℝ) (r : ℕ) (x : ℝ) :
    HasDerivAt (piece a w L r 1)
      (cellDrift a r * piece a w L r 1 x - eigenvalue a w * piece a w L r 0 x) x := by
  have hh := (diff_prop_one (cellDrift a r) hw (states a w L r) (x - (r : ℝ)*L)).comp x
      ((hasDerivAt_id x).sub_const ((r : ℝ)*L))
  convert! hh using 1
  simp [piece, cellDrift_sq]

private def stitch (L : ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f 0
  | n+1 => fun x => if x ≤ ((n+1 : ℕ) : ℝ)*L then stitch L f n x else f (n+1) x

private theorem stitch_last (L : ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) {x : ℝ}
    (hx : (n : ℝ)*L < x) : stitch L f n x = f n x := by
  cases n with
  | zero => rfl
  | succ n => exact if_neg hx.not_ge

private theorem stitch_first {L : ℝ} (hL : 0 ≤ L) (f : ℕ → ℝ → ℝ) (n : ℕ) {x : ℝ}
    (hx : x ≤ L) : stitch L f n x = f 0 x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
    have hle : x ≤ ((n+1 : ℕ) : ℝ)*L := hx.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h hL)
    simp only [stitch, if_pos hle, ih]

private theorem stitch_cell {L : ℝ} (hL : 0 ≤ L) (f : ℕ → ℝ → ℝ) (n r : ℕ)
    (hr : r ≤ n) {x : ℝ} (hx : x ∈ Ioo ((r : ℝ)*L) (((r+1 : ℕ) : ℝ)*L)) :
    stitch L f n x = f r x := by
  induction n with
  | zero =>
    have he : r = 0 := by omega
    subst r
    rfl
  | succ n ih =>
    by_cases h : r = n+1
    · subst r
      exact stitch_last L f (n+1) hx.1
    · have h' : r ≤ n := by omega
      have hh : ((r+1 : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ) :=
        by exact_mod_cast (Nat.add_le_add_right h' 1)
      simp only [stitch, if_pos (hx.2.le.trans (mul_le_mul_of_nonneg_right hh hL)), ih h']

private theorem hasDerivAt_switch (b : ℝ) (f g f' g' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hm : f b = g b) (hm' : f' b = g' b) (x : ℝ) :
    HasDerivAt (fun t => if t ≤ b then f t else g t) (if x ≤ b then f' x else g' x) x := by
  rcases lt_trichotomy x b with h | rfl | h
  · rw [if_pos h.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with y hy
    exact if_pos hy.le
  · rw [if_pos le_rfl]
    have hleft := (hf x).hasDerivWithinAt (s := Iic x)
    have hright := (hg x).hasDerivWithinAt (s := Ici x)
    rw [← hm'] at hright
    have hl : HasDerivWithinAt (fun t => if t ≤ x then f t else g t) (f' x) (Iic x) x :=
      hleft.congr_of_mem (fun y hy => if_pos hy) self_mem_Iic
    have hr : HasDerivWithinAt (fun t => if t ≤ x then f t else g t) (f' x) (Ici x) x :=
      hright.congr_of_mem (fun y hy => by
        by_cases hy' : y ≤ x
        · have e := le_antisymm hy' hy
          subst y
          simpa using hm
        · exact if_neg hy') self_mem_Ici
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [if_neg h.not_ge]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with y hy
    exact if_neg hy.not_ge

private theorem stitch_continuous {L : ℝ} (hL : 0 < L) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Continuous (f n)) (h : ∀ n, f n (((n+1 : ℕ) : ℝ)*L) = f (n+1) (((n+1 : ℕ) : ℝ)*L))
    (n : ℕ) : Continuous (stitch L f n) := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    apply ih.if_le (hf (n+1)) continuous_id continuous_const
    intro x hx
    change x = _ at hx
    subst x
    rw [stitch_last, h]
    push_cast
    nlinarith

private theorem stitch_deriv {L : ℝ} (hL : 0 < L) (f g : ℕ → ℝ → ℝ)
    (hf : ∀ n x, HasDerivAt (f n) (g n x) x)
    (h : ∀ n, f n (((n+1 : ℕ) : ℝ)*L) = f (n+1) (((n+1 : ℕ) : ℝ)*L))
    (h' : ∀ n, g n (((n+1 : ℕ) : ℝ)*L) = g (n+1) (((n+1 : ℕ) : ℝ)*L))
    (n : ℕ) (x : ℝ) :
    HasDerivAt (stitch L f n) (stitch L g n x) x := by
  induction n generalizing x with
  | zero => exact hf 0 x
  | succ n ih =>
    have hn : (n : ℝ)*L < ((n+1 : ℕ) : ℝ)*L := by push_cast; nlinarith
    exact hasDerivAt_switch _ _ _ _ _ ih (hf (n+1))
      ((stitch_last L f n hn).trans (h n)) ((stitch_last L g n hn).trans (h' n)) x

private theorem eigenpair {k : ℕ} (hk : k ≠ 0) (a : ℝ) {w : ℝ} (hw : 0 < w)
    (hzero : ((transMat a w (Real.pi / (2 * (k : ℝ))))^k) 0 1 = 0) :
    let L := Real.pi / (2 * (k : ℝ))
    ∃ u, OMA.S_mo_511698.IsDirichletEigenpair k (drift a L) (eigenvalue a w) u := by
  dsimp only
  let L := Real.pi / (2 * (k : ℝ))
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have hL : 0 < L := by dsimp [L]; positivity
  have hκ : (k : ℝ) * L = Real.pi / 2 := length_mul hk
  let n := 2*k-1
  have hn : n+1 = 2*k := by dsimp [n]; omega
  have hf (r : ℕ) (x : ℝ) := piece_diff a hw.ne' L r x
  have hg (r : ℕ) (x : ℝ) := piece_diff' a hw.ne' L r x
  let f := fun r => piece a w L r 0
  let g := fun r => piece a w L r 1
  let u := stitch L f n
  let v := stitch L g n
  have hp : ((n+1 : ℕ) : ℝ)*L = Real.pi := by rw [hn]; push_cast; linarith
  have hlast : (n : ℝ)*L < Real.pi := by rw [← hp]; push_cast; nlinarith
  have h0 : u 0 = 0 := by
    change stitch L f n 0 = 0
    rw [stitch_first hL.le f n hL.le]
    simp [f, piece, prop_zero, states, initial]
  refine ⟨u,h0,?_,?_,v,?_,?_,?_⟩
  · change stitch L f n Real.pi = 0
    rw [stitch_last L f n hlast]
    have ht : Real.pi - (n : ℝ)*L = L := by rw [← hp]; push_cast; ring
    change (prop (cellDrift a n) w (Real.pi - (n : ℝ)*L) *ᵥ states a w L n) 0 = 0
    rw [ht, ← states]
    change states a w L (n+1) 0 = 0
    rw [hn, states_even]
    simpa [initial, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hzero
  · by_contra hnz
    have hvan : ∀ x ∈ Ioo (0 : ℝ) L, f 0 x = 0 := by
      intro x hx
      rw [← stitch_first hL.le f n hx.2.le]
      by_contra hh
      apply hnz
      have hlπ : L ≤ Real.pi := by
        have h := mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ k by exact_mod_cast (Nat.pos_of_ne_zero hk)) hL.le
        linarith [Real.pi_pos]
      exact ⟨x, ⟨hx.1, hx.2.trans_le hlπ⟩, hh⟩
    have hz : f 0 0 = 0 := by change piece a w L 0 0 0 = _; simp [piece, prop_zero, states, initial]
    have h1 : g 0 0 = 1 := by change piece a w L 0 1 0 = _; simp [piece, prop_zero, states, initial]
    have hh : HasDerivWithinAt (f 0) (1 : ℝ) (Ioi 0) 0 := h1 ▸ (hf 0 0).hasDerivWithinAt
    have heq : f 0 =ᶠ[𝓝[Ioi (0 : ℝ)] 0] (fun _ => 0) := by
      have hleft : ∀ᶠ x in 𝓝[Ioi (0 : ℝ)] 0, 0 < x := self_mem_nhdsWithin
      have hright := (eventually_lt_nhds hL).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
      filter_upwards [hleft,hright] with x hx hx'
      exact hvan x ⟨hx,hx'⟩
    have hh0 : HasDerivWithinAt (f 0) (0 : ℝ) (Ioi 0) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq heq hz
    exact one_ne_zero ((hh.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (hh0.derivWithin (uniqueDiffWithinAt_Ioi 0)))
  · exact (stitch_continuous hL g (fun r => continuous_iff_continuousAt.2 (fun x => (hg r x).continuousAt))
      (fun r => piece_boundary a w L r 1) n).continuousOn
  · intro x _
    exact stitch_deriv hL f g hf (fun r => piece_boundary a w L r 0)
      (fun r => piece_boundary a w L r 1) n x
  · intro r x hx
    have hr : (r : ℕ) ≤ n := by have := r.isLt; omega
    have hx' : x ∈ Ioo ((r : ℕ) * L) ((((r : ℕ) : ℝ)+1)*L) := by
      simpa only [L, mul_div_assoc] using hx
    have hlocal (F : ℕ → ℝ → ℝ) : stitch L F n =ᶠ[𝓝 x] F r := by
      filter_upwards [eventually_gt_nhds hx'.1, eventually_lt_nhds hx'.2] with z h₁ h₂
      exact stitch_cell hL.le F n r hr ⟨h₁, by simpa using h₂⟩
    have hu := (hlocal f).eq_of_nhds
    have hv := (hlocal g).eq_of_nhds
    change HasDerivAt v (drift a L x * v x - eigenvalue a w * u x) x
    rw [drift_cell a hL (r : ℕ) hx', show v x = g r x from hv, show u x = f r x from hu]
    exact (hg r x).congr_of_eventuallyEq (hlocal g)

private def angle {k : ℕ} (j : Fin k) : ℝ := (((j : ℕ) : ℝ) + 1) * Real.pi / (k : ℝ)

private theorem angle_bounds {k : ℕ} (hk : k ≠ 0) (j : Fin k) :
    Real.pi / (k : ℝ) ≤ angle j ∧ angle j ≤ Real.pi := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hj : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
  have hj' : 0 ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold angle
  constructor
  · apply (div_le_div_iff_of_pos_right hk').2
    nlinarith [Real.pi_pos, mul_nonneg hj' Real.pi_pos.le]
  · exact (div_le_iff₀ hk').2 (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hj Real.pi_pos.le)

private theorem angle_injective {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun j : Fin k => Real.cos (angle j)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hp : 0 < Real.pi / (k : ℝ) := by positivity
  intro i j h
  have he := Real.strictAntiOn_cos.injOn
    (show angle i ∈ Icc 0 Real.pi from ⟨hp.le.trans (angle_bounds hk i).1, (angle_bounds hk i).2⟩)
    (show angle j ∈ Icc 0 Real.pi from ⟨hp.le.trans (angle_bounds hk j).1, (angle_bounds hk j).2⟩)
    h
  unfold angle at he
  have h' := (mul_right_cancel₀ Real.pi_ne_zero) ((div_left_inj' hk'.ne').1 he)
  exact Fin.ext (by exact_mod_cast (add_right_cancel h'))

private theorem frequencies {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    let L := Real.pi / (2 * (k : ℝ))
    ∃ (b : ℝ) (w : Fin k → ℝ),
      0 < b ∧ b ≤ (k : ℝ) - a/Real.pi ∧ Function.Injective w ∧
      ∀ j, 0 < w j ∧ w j ≤ b ∧ ((transMat a (w j) L)^k) 0 1 = 0 := by
  classical
  dsimp only
  let L := Real.pi / (2 * (k : ℝ))
  have hk0 : k ≠ 0 := by omega
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hkπ : 0 < Real.pi / (k : ℝ) := by positivity
  obtain ⟨b,hb,hbroot,hbb⟩ := freq_top hk ha ha'
  have htop : delta a L b = -1 := delta_top hbroot
  have hex (j : Fin k) : ∃ w ∈ Icc (1/4 : ℝ) b,
      delta a L w = Real.cos (angle j) ∧ ((transMat a w L)^k) 0 1 = 0 := by
    rcases eq_or_lt_of_le (show (j : ℕ) + 1 ≤ k by omega) with he | hj
    · have hangle : angle j = Real.pi := by
        have hcast : ((j : ℕ) : ℝ) + 1 = k := by exact_mod_cast he
        rw [angle, hcast, mul_comm, mul_div_cancel_right₀ _ hk'.ne']
      refine ⟨b, ⟨hb.1.le, le_rfl⟩, ?_, ?_⟩
      · rw [htop, hangle, Real.cos_pi]
      · apply upper_power_zero
        rw [transMat_upper, sub_eq_zero.2 hbroot, mul_zero]
    · have hj' : ((j : ℕ) : ℝ) + 1 < k := by exact_mod_cast hj
      have hangle : angle j < Real.pi := (div_lt_iff₀ hk').2
        (by simpa only [mul_comm] using mul_lt_mul_of_pos_right hj' Real.pi_pos)
      have hangle0 : 0 < angle j := hkπ.trans_le (angle_bounds hk0 j).1
      have hlow : Real.cos (angle j) ≤ delta a L (1/4) :=
        (Real.cos_le_cos_of_nonneg_of_le_pi hkπ.le (angle_bounds hk0 j).2
          (angle_bounds hk0 j).1).trans (delta_low hk ha ha').le
      have hhi : delta a L b ≤ Real.cos (angle j) := by rw [htop]; exact Real.neg_one_le_cos _
      obtain ⟨w, hw, hd⟩ := intermediate_value_Icc' hb.1.le
        (delta_cont a L (by norm_num)) (show Real.cos (angle j) ∈ _ from ⟨hhi,hlow⟩)
      refine ⟨w,hw,hd,?_⟩
      rw [upper_power (transMat_det a w L) (by rw [transMat_trace, hd])
        (Real.sin_pos_of_pos_of_lt_pi hangle0 hangle).ne']
      have hs : (k : ℝ) * angle j = (((j : ℕ) : ℝ) + 1)*Real.pi := by
        unfold angle
        field_simp
      rw [hs, ← Nat.cast_add_one, Real.sin_nat_mul_pi, zero_div, zero_mul]
  choose w hw hd hz using hex
  refine ⟨b, w, by linarith [hb.1], hbb, ?_, fun j => ⟨by linarith [(hw j).1], (hw j).2, hz j⟩⟩
  intro i j hij
  apply angle_injective hk0
  change Real.cos (angle i) = Real.cos (angle j)
  rw [← hd i, ← hd j, hij]

private theorem spectral : type_of% @OMA.S_mo_511698.main := by
  intro R hR C
  let a := min R (1/2)
  have ha : 0 < a := lt_min hR (by norm_num)
  have ha' : a ≤ 1/2 := min_le_right _ _
  let d := a / Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 ((C + d^2 + (a/2)^2) / (2*d)))
  have hk2 : 2 ≤ k := by
    have hh := (le_max_left (2 : ℝ) ((C+d^2+(a/2)^2)/(2*d))).trans_lt hk
    exact_mod_cast hh.le
  have hk0 : k ≠ 0 := by omega
  have hkC := (div_lt_iff₀ (show 0 < 2*d by positivity)).1 ((le_max_right _ _).trans_lt hk)
  let L := Real.pi / (2 * (k : ℝ))
  obtain ⟨b,w,hb,hbb,hinj,hw⟩ := frequencies hk2 ha ha'
  refine ⟨k, drift a L, fun j => eigenvalue a (w j), by omega, ?_, ?_, ?_⟩
  · intro x
    exact (drift_abs ha.le L x).le.trans (min_le_left _ _)
  · intro i j he
    apply hinj
    have heq : w i ^ 2 = w j ^ 2 := by
      unfold eigenvalue at he
      linarith
    have hp := (hw i).1
    have hq := (hw j).1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with he | he
    · exact he
    · linarith
  · intro j
    have hj : w j ≤ (k : ℝ) - d := (hw j).2.1.trans hbb
    have hx := (hw j).1
    have hs := (sq_le_sq₀ hx.le (hx.le.trans hj)).2 hj
    refine ⟨by unfold eigenvalue; positivity, ?_, eigenpair hk0 a hx (hw j).2.2⟩
    unfold eigenvalue
    nlinarith


end

end Spectral511698

theorem OMA.solution : type_of% @OMA.S_mo_511698.main := Spectral511698.spectral
