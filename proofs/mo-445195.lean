import OMAStatements.S_mo_445195

/-! Bounds for a truncated exponential on both sides of the spectral edge. -/

noncomputable section
open Real Finset Filter Topology
namespace Ginibre

def truncExp (k : ℕ) (t : ℝ) := ∑ j ∈ range k, t ^ j / j.factorial

def mass (k : ℕ) (x : ℝ) := exp (-(x^2)) * truncExp k (x^2)

theorem truncExp_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ truncExp k t :=
  sum_nonneg fun _ _ => by positivity

theorem mass_nonneg (k : ℕ) (x : ℝ) : 0 ≤ mass k x :=
  mul_nonneg (exp_pos _).le (truncExp_nonneg k (sq_nonneg x))

theorem tilt {k : ℕ} {s x : ℝ} (hs : 0 < s) (hk : s^2 = k) (hx : 0 ≤ x) :
    exp (-(x^2)) * ((x / s)^2)^k * exp (s^2) ≤ exp (-((x-s)^2)) := by
  have h : x / s ≤ exp (x / s - 1) := by linarith [add_one_le_exp (x / s - 1)]
  calc
    _ ≤ exp (-(x^2)) * (exp (x / s - 1)^2)^k * exp (s^2) := by gcongr
    _ = _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← hk]
      congr 1
      push_cast
      field_simp
      ring

theorem tilt_term {s x : ℝ} (hs : 0 < s) (j : ℕ) :
    (x^2)^j / (j.factorial : ℝ) = ((x/s)^2)^j * ((s^2)^j / j.factorial) := by
  rw [← mul_div_assoc, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ hs.ne']

theorem mass_upper {k : ℕ} {s x : ℝ} (hs : 0 < s) (hk : s^2 = k) (hx : s ≤ x) :
    mass k x ≤ exp (-((x-s)^2)) := by
  refine le_trans ?_ (tilt hs hk (hs.le.trans hx))
  unfold mass
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (sq_nonneg s) k)
    (pow_nonneg (sq_nonneg (x/s)) k))
  unfold truncExp
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [tilt_term hs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀
    ((one_le_div hs).mpr hx)) (mem_range.mp hi).le) (by positivity)

theorem mass_complement {k : ℕ} {s x : ℝ} (hs : 0 < s) (hk : s^2 = k)
    (hx : 0 ≤ x) (hxs : x ≤ s) : 1 - mass k x ≤ exp (-((x-s)^2)) := by
  have ht : Tendsto (fun m => truncExp m (x^2)) atTop (𝓝 (exp (x^2))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (x^2)).tendsto_sum_nat
  have h : exp (x^2) - truncExp k (x^2) ≤ ((x/s)^2)^k * exp (s^2) := by
    apply le_of_tendsto (ht.sub_const _)
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [truncExp, sum_range_add, add_sub_cancel_left]
    have hsum := sum_le_exp_of_nonneg (sq_nonneg s) (k+d)
    rw [sum_range_add] at hsum
    have htail := le_trans (le_add_of_nonneg_left (truncExp_nonneg k (sq_nonneg s))) hsum
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htail (pow_nonneg (sq_nonneg (x/s)) k))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [tilt_term hs]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (by positivity)
      ((div_le_one hs).mpr hxs)) (Nat.le_add_right k j)
  refine le_trans ?_ (tilt hs hk hx)
  rw [mul_assoc]
  have hh := mul_le_mul_of_nonneg_left h (exp_pos (-(x^2))).le
  rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero] at hh
  exact hh

theorem mass_transfer {k : ℕ} {a x y : ℝ} (he : a^2 = x*y) :
    mass k a ^ 2 ≤ mass k x * exp ((x-y)^2) := by
  have h : truncExp k (a^2) ^ 2 ≤ truncExp k (x^2) * truncExp k (y^2) := by
    unfold truncExp
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intros; positivity
    · intros; positivity
    · intro i _
      rw [he, mul_pow]
      apply le_of_eq
      ring
  have h' := h.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (sq_nonneg y) k)
    (truncExp_nonneg k (sq_nonneg x)))
  unfold mass
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq ?_
  rw [show exp (-(a^2))^2 * (truncExp k (x^2) * exp (y^2)) =
    exp (-(a^2)) * exp (-(a^2)) * exp (y^2) * truncExp k (x^2) by ring,
    mul_right_comm (exp (-(x^2))), ← exp_add, ← exp_add, ← exp_add, he]
  congr 2
  ring

theorem mass_lower {k : ℕ} {s x D : ℝ} (hs : 1 ≤ s) (hk : s^2 = k)
    (hx : s ≤ x) (hd : x ≤ s + D) :
    (1 - exp (-1))^2 / exp ((2*(D+1))^2) ≤ mass k x := by
  let a := s - 1
  let y := a^2 / x
  have hx' : 0 < x := by linarith
  have ha : 0 ≤ a := by unfold a; linarith
  have h := mass_complement (by linarith : 0 < s) hk ha (by unfold a; linarith)
  rw [show -((a-s)^2) = -1 by unfold a; ring] at h
  have hxy : a^2 = x*y := (mul_div_cancel₀ _ hx'.ne').symm
  have hax : a ≤ x := by unfold a; linarith
  have hy : y ≤ x := (div_le_iff₀ hx').mpr (by nlinarith)
  have hd' : x-y ≤ 2*(D+1) := by
    have hl : 2*a-x ≤ y := (le_div_iff₀ hx').mpr (by nlinarith [sq_nonneg (a-x)])
    unfold a at hl
    linarith
  apply (div_le_iff₀ (exp_pos _)).mpr
  calc
    _ ≤ mass k a ^ 2 := by
      have : 0 ≤ 1 - exp (-1) := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
      exact pow_le_pow_left₀ this (by linarith) _
    _ ≤ mass k x * exp ((x-y)^2) := mass_transfer hxy
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (pow_le_pow_left₀ (sub_nonneg.mpr hy) hd' _)) (mass_nonneg k x)

end Ginibre
end

/-! Bounds for the upper half plane correlation functions in the real Ginibre ensemble.
The index k is one less than the matrix dimension. -/

noncomputable section
open MeasureTheory Real Finset Set ComplexConjugate
namespace Ginibre

def weightIntegrand (y u : ℝ) := exp (-u - u^2 / (8*y^2))

def weight (y : ℝ) := (∫ u in Ioi 0, weightIntegrand y u) / π

theorem weight_lower {y : ℝ} (hy : 1 ≤ y) : exp (-2) / π ≤ weight y := by
  have hi : IntegrableOn (weightIntegrand y) (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' ?_ (ae_of_all _ fun u => ?_)
    · unfold weightIntegrand
      exact (by fun_prop : Continuous (fun u : ℝ => exp (-u - u^2 / (8*y^2)))).aestronglyMeasurable
    · simp only [weightIntegrand, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (sub_le_self _ (by positivity))
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ hx => hx.1
  apply div_le_div_of_nonneg_right _ pi_pos.le
  calc
    _ = ∫ _u : ℝ in Ioc 0 1, exp (-2) := by simp
    _ ≤ ∫ u in Ioc 0 1, weightIntegrand y u := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
        measurableSet_Ioc ?_
      rintro u ⟨hu, hu'⟩
      have ht : u^2 / (8*y^2) ≤ 1 := by
        apply (div_le_iff₀ (by positivity : 0 < 8*y^2)).mpr
        nlinarith
      exact exp_le_exp.mpr (by linarith)
    _ ≤ _ := setIntegral_mono_set hi (ae_of_all _ fun u => (exp_pos _).le) hsub.eventuallyLE

def cexpSum (k : ℕ) (z : ℂ) := ∑ j ∈ range k, z ^ j / (j.factorial : ℂ)

theorem cexpSum_sq (k : ℕ) (z w : ℂ) :
    ‖cexpSum k (z*w)‖^2 ≤ truncExp k (‖z‖^2) * truncExp k (‖w‖^2) := by
  unfold cexpSum truncExp
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intros; positivity
  · intros; positivity
  · intro i _
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, mul_pow]
    exact le_of_eq (by ring)

def rho (k : ℕ) (z : ℂ) := weight z.im * mass k ‖z‖

def crossTerm (k : ℕ) (z w : ℂ) :=
  ‖z-w‖^2 * ‖cexpSum k (z*w)‖^2

def rhoPair (k : ℕ) (z w : ℂ) :=
  rho k z * rho k w +
  (weight z.im * weight w.im * exp (-(‖z‖^2)) * exp (-(‖w‖^2))) *
    ((crossTerm k z w - crossTerm k z (conj w)) / (4*z.im*w.im))

theorem rho_lower {k : ℕ} {s D : ℝ} {z : ℂ} (hy : 1 ≤ z.im)
    (hs : 1 ≤ s) (hk : s^2 = k) (hl : s ≤ ‖z‖) (hu : ‖z‖ ≤ s+D) :
    exp (-2) / π * ((1-exp (-1))^2 / exp ((2*(D+1))^2)) ≤ rho k z :=
  mul_le_mul (weight_lower hy) (mass_lower hs hk hl hu) (by positivity)
    (le_trans (by positivity) (weight_lower hy))

theorem rhoPair_upper (k : ℕ) {z w : ℂ} (hz : 1 ≤ z.im) (hw : 1 ≤ w.im)
    {δ : ℝ} (hd : ‖z-w‖^2 ≤ δ * (4*z.im*w.im)) :
    rhoPair k z w ≤ (1+δ) * (rho k z * rho k w) := by
  have hz' : 0 ≤ weight z.im := le_trans (by positivity) (weight_lower hz)
  have hw' : 0 ≤ weight w.im := le_trans (by positivity) (weight_lower hw)
  have hd' : (crossTerm k z w - crossTerm k z (conj w)) / (4*z.im*w.im) ≤
      δ * (truncExp k (‖z‖^2) * truncExp k (‖w‖^2)) := by
    apply (div_le_iff₀ (by positivity : 0 < 4*z.im*w.im)).mpr
    refine (sub_le_self _ (show 0 ≤ crossTerm k z (conj w) by unfold crossTerm; positivity)).trans ?_
    rw [mul_right_comm δ]
    exact mul_le_mul hd (cexpSum_sq k z w) (sq_nonneg _)
      ((sq_nonneg _).trans hd)
  unfold rhoPair
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hd' (by positivity))).trans_eq ?_
  unfold rho mass
  ring

end Ginibre
end

/-! Determinant factors for one real Schur step. The Sylvester operator for
a plane with block [[x,b],[-c,x]] acts on two columns simultaneously. -/

noncomputable section
open Matrix ComplexConjugate
namespace Ginibre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def transverse {K : Type} [CommRing K] (A : Matrix ι ι K) (b c : K) :=
  fromBlocks A (scalar ι (-c)) (scalar ι b) A

theorem transverse_det {K : Type} [CommRing K] (A : Matrix ι ι K)
    {b c r : K} (hr : b = r * (-c*r)) :
    (transverse A b c).det =
      (A + scalar ι (-c*r)).det * (A - scalar ι (-c*r)).det := by
  let T := fromBlocks (1 : Matrix ι ι K) 0 (scalar ι r) (1 : Matrix ι ι K)
  have ht : T.det = 1 := by simp [T]
  have he : transverse A b c * T = T * fromBlocks
      (A + scalar ι (-c*r)) (scalar ι (-c)) 0 (A - scalar ι (-c*r)) := by
    unfold T transverse
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, mul_add, ← map_mul]
    rw [hr, (scalar_commute r (fun _ => Commute.all _ _) A).eq, mul_comm r (-c)]
    simp [add_comm, sub_eq_add_neg, add_assoc]
  have := congrArg Matrix.det he
  rwa [det_mul, det_mul, ht, one_mul, mul_one, det_fromBlocks_zero₂₁] at this

theorem transverse_complex (A : Matrix ι ι ℂ) {b c y : ℂ} (hc : c ≠ 0) (hy : y^2 = b*c) :
    (transverse A b c).det =
      (A + scalar ι (y*Complex.I)).det * (A - scalar ι (y*Complex.I)).det := by
  let r := y*Complex.I / (-c)
  have hr : -c*r = y*Complex.I := mul_div_cancel₀ _ (neg_ne_zero.mpr hc)
  have hb : b = r * (-c*r) := by
    rw [hr]
    unfold r
    rw [div_mul_eq_mul_div, ← sq, mul_pow, hy, Complex.I_sq]
    field_simp
  rw [transverse_det A hb, hr]

theorem transverse_map (A : Matrix ι ι ℝ) (b c : ℝ) :
    (transverse A b c).map (algebraMap ℝ ℂ) =
      transverse (A.map (algebraMap ℝ ℂ)) (b : ℂ) (c : ℂ) := by
  ext i j
  cases i <;> cases j <;> simp [transverse, scalar_apply, diagonal_apply, apply_ite] <;> split <;> grind

theorem block_factor (A : Matrix ι ι ℝ) {b c y : ℝ} (hc : 0 < c) (hy : y^2 = b*c) :
    (transverse A b c).det =
      ‖(A.map (algebraMap ℝ ℂ) + scalar ι ((y : ℂ)*Complex.I)).det‖^2 := by
  let D := A.map (algebraMap ℝ ℂ)
  have he : (D - scalar ι ((y : ℂ)*Complex.I)).det =
      conj (D + scalar ι ((y : ℂ)*Complex.I)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j
      simp [D, scalar_apply, sub_eq_add_neg]
    · simp [D, scalar_apply, diagonal_apply_ne _ h]
  apply Complex.ofReal_injective
  change algebraMap ℝ ℂ (transverse A b c).det = _
  rw [RingHom.map_det]
  change ((transverse A b c).map (algebraMap ℝ ℂ)).det = _
  rw [transverse_map, transverse_complex _ (by exact_mod_cast hc.ne')
    (show (y : ℂ)^2 = b*c by exact_mod_cast hy), he, Complex.mul_conj, Complex.sq_norm]

theorem plane_factor (B : Matrix ι ι ℝ) (x : ℝ) {b c y : ℝ} (hc : 0 < c) (hy : y^2 = b*c) :
    (transverse (scalar ι x - B) b c).det =
      ‖(B.map (algebraMap ℝ ℂ)).charpoly.eval ((x : ℂ) + (y : ℂ)*Complex.I)‖^2 := by
  rw [block_factor _ hc hy, Matrix.eval_charpoly]
  have he : (scalar ι x - B).map (algebraMap ℝ ℂ) + scalar ι ((y : ℂ)*Complex.I) =
      scalar ι ((x : ℂ) + (y : ℂ)*Complex.I) - B.map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [scalar_apply]
      ring
    · simp [scalar_apply, diagonal_apply_ne _ h]
  rw [he]

theorem line_factor (B : Matrix ι ι ℝ) (x : ℝ) :
    (scalar ι x - B).det = B.charpoly.eval x :=
  (Matrix.eval_charpoly B x).symm

theorem plane_roots (x b c y : ℝ) (hy : y^2 = b*c) :
    ((!![x,b; -c,x] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)).charpoly.roots =
      {(x : ℂ) + (y : ℂ)*Complex.I, (x : ℂ) - (y : ℂ)*Complex.I} := by
  have h : ((!![x,b; -c,x] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - Polynomial.C ((x : ℂ) + (y : ℂ)*Complex.I)) *
      (Polynomial.X - Polynomial.C ((x : ℂ) - (y : ℂ)*Complex.I)) := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [scalar_apply]
    have hy' : (y : ℂ)^2 = b*c := by exact_mod_cast hy
    linear_combination (y : ℂ)^2 * Complex.I_sq - hy'
  rw [h, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _))]
  rw [Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

end Ginibre
end

/-! Integration of the two off-diagonal variables in a real Schur plane.
The coordinates y and u cancel the angular factor b-c. -/

noncomputable section
open Set Real MeasureTheory
namespace Ginibre

def sector : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}

def planeY (p : ℝ × ℝ) := √(p.1 * p.2)

def coordinates (p : ℝ × ℝ) :=
  (planeY p, 2*planeY p * (p.1+p.2-2*planeY p))

theorem planeY_pos {p : ℝ × ℝ} (h : p ∈ sector) : 0 < planeY p :=
  sqrt_pos_of_pos (mul_pos (h.1.trans h.2) h.1)

theorem planeY_sq {p : ℝ × ℝ} (h : p ∈ sector) : planeY p ^ 2 = p.1*p.2 :=
  sq_sqrt (mul_pos (h.1.trans h.2) h.1).le

theorem coord_inj : InjOn coordinates sector := by
  intro p hp q hq he
  have hy : planeY p = planeY q := congrArg Prod.fst he
  have hu : 2*planeY p*(p.1+p.2-2*planeY p) =
      2*planeY q*(q.1+q.2-2*planeY q) := congrArg Prod.snd he
  rw [← hy] at hu
  have hs : p.1+p.2 = q.1+q.2 := sub_left_inj.mp
    (mul_left_cancel₀ (mul_pos two_pos (planeY_pos hp)).ne' hu)
  have hm := planeY_sq hq
  rw [← hy, planeY_sq hp] at hm
  have hd : p.1 - p.2 = q.1 - q.2 := by
    have hsq : (p.1-p.2)^2 = (q.1-q.2)^2 := by
      nlinarith [congrArg (fun x : ℝ => x^2) hs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact h
    · linarith [hp.2, hq.2]
  exact Prod.ext (by linarith) (by linarith)

theorem coord_image : coordinates '' sector = Ioi 0 ×ˢ Ioi 0 := by
  ext ⟨y,u⟩
  constructor
  · rintro ⟨p,hp,he⟩
    have hy := planeY_pos hp
    have ht : 0 < p.1+p.2-2*planeY p := by
      nlinarith [planeY_sq hp, sq_pos_of_pos (sub_pos.mpr hp.2), hp.1, hp.2]
    rw [← he]
    exact ⟨hy, mul_pos (mul_pos two_pos hy) ht⟩
  · rintro ⟨(hy : 0 < y), (hu : 0 < u)⟩
    let t := 2*y + u/(2*y)
    let d := √(t^2-4*y^2)
    have ht : 2*y < t := lt_add_of_pos_right _ (by positivity)
    have ha : 0 < t^2-4*y^2 := by nlinarith
    have hd : 0 < d := sqrt_pos_of_pos ha
    have hs : d^2 = t^2-4*y^2 := sq_sqrt ha.le
    let p := ((t+d)/2,(t-d)/2)
    have he : planeY p = y := by
      unfold planeY p
      dsimp
      rw [show (t+d)/2*((t-d)/2) = y^2 by nlinarith, sqrt_sq hy.le]
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · change 0 < (t-d)/2
      nlinarith
    · change (t-d)/2 < (t+d)/2
      linarith
    · unfold coordinates
      rw [he, show p.1+p.2 = t by dsimp [p]; ring]
      unfold t
      rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity)]

theorem coord_deriv {p : ℝ × ℝ} (hp : p ∈ sector) :
    DifferentiableAt ℝ coordinates p ∧ (fderiv ℝ coordinates p).det = p.2-p.1 := by
  have h : HasFDerivAt planeY _ p :=
    (hasFDerivAt_fst.mul hasFDerivAt_snd).sqrt (mul_pos (hp.1.trans hp.2) hp.1).ne'
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) (2 : ℝ) p).mul h
  have hu := h2.mul ((hasFDerivAt_fst.add hasFDerivAt_snd).sub h2)
  have hv : HasFDerivAt coordinates _ p := h.prodMk hu
  refine ⟨hv.differentiableAt, ?_⟩
  rw [hv.fderiv]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, planeY]
  have hy : 0 < √(p.1*p.2) := planeY_pos hp
  field_simp
  ring

theorem coord_integral (g : ℝ × ℝ → ℝ) :
    ∫ p in Ioi 0 ×ˢ Ioi 0, g p =
      ∫ p in sector, (p.1-p.2)*g (coordinates p) := by
  have hm : MeasurableSet sector := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).measurableSet
  rw [← coord_image, integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun _ hp => (coord_deriv hp).1.hasFDerivAt.hasFDerivWithinAt) coord_inj]
  apply setIntegral_congr_fun hm
  intro p hp
  dsimp only
  rw [(coord_deriv hp).2, abs_of_neg (sub_neg.mpr hp.2), neg_sub, smul_eq_mul]

theorem plane_gaussian {p : ℝ × ℝ} (hp : p ∈ sector) (x : ℝ) :
    exp (-x^2 - (coordinates p).1^2) * weightIntegrand (coordinates p).1 (coordinates p).2 =
      exp (-x^2 - (p.1^2+p.2^2)/2) := by
  unfold coordinates weightIntegrand
  dsimp
  rw [← exp_add]
  congr 1
  have h := planeY_pos hp
  rw [show (2*planeY p*(p.1+p.2-2*planeY p))^2 / (8*planeY p^2) =
      (p.1+p.2-2*planeY p)^2 / 2 by field_simp; ring]
  nlinarith [planeY_sq hp]

theorem plane_integral (x : ℝ) (F : ℝ → ℝ) :
    (∫ p in sector, (p.1-p.2)* (exp (-x^2 - (p.1^2+p.2^2)/2) * F (planeY p))) =
      ∫ q in Ioi 0 ×ˢ Ioi 0, exp (-x^2-q.1^2) * weightIntegrand q.1 q.2 * F q.1 := by
  rw [coord_integral]
  have hm : MeasurableSet sector := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).measurableSet
  apply setIntegral_congr_fun hm
  intro p hp
  dsimp only
  rw [plane_gaussian hp]
  rfl

theorem plane_inner (x y : ℝ) (F : ℝ → ℝ) :
    (∫ u in Ioi 0, exp (-x^2-y^2) * weightIntegrand y u * F y) =
      exp (-x^2-y^2) * (π * weight y) * F y := by
  rw [integral_mul_const, integral_const_mul, weight, mul_div_cancel₀ _ pi_pos.ne']

end Ginibre
end

/-! Tangent determinants in the frame adapted to one invariant subspace. -/
noncomputable section
open Matrix
namespace Ginibre

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Fintype τ] [DecidableEq τ]

theorem lower_tangent (D H E : Matrix κ κ ℝ) (B G : Matrix ι ι ℝ)
    (r u : Matrix κ ι ℝ) (T : Matrix ι κ ℝ) :
    let R := fromBlocks D r 0 B
    let S := fromBlocks H (-T.transpose) T 0
    let dR := fromBlocks E u 0 G
    (dR + S*R - R*S).toBlocks₂₁ = T*D - B*T := by
  ext i j
  simp [fromBlocks_multiply, toBlocks₂₁]

def internalJac (b c : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks !![1,b-c;1,c-b] 0 0 !![1,0;0,-1]

theorem internal_tangent (x b c dx db dc s : ℝ) :
    let D := !![x,b;-c,x]
    let H := !![0,s;-s,0]
    let dD := !![dx,db;-dc,dx]
    let V := dD + H*D - D*H
    internalJac b c *ᵥ Sum.elim ![dx,s] ![db,dc] =
      Sum.elim ![V 0 0,V 1 1] ![V 0 1,V 1 0] := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [internalJac, mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two] <;> ring

theorem internal_det (b c : ℝ) : (internalJac b c).det = 2*(b-c) := by
  rw [internalJac, det_fromBlocks_zero₂₁, det_fin_two, det_fin_two]
  simp
  ring

def tangentPlane (B : Matrix ι ι ℝ) (x b c : ℝ)
    (F : Matrix (Fin 2 ⊕ Fin 2) (ι ⊕ ι) ℝ)
    (G : Matrix τ ((ι ⊕ ι) ⊕ (Fin 2 ⊕ Fin 2)) ℝ) :=
  fromBlocks (fromBlocks (transverse (scalar ι x - B) b c) 0 F (internalJac b c)) 0 G (1 : Matrix τ τ ℝ)

theorem tangentPlane_det (B : Matrix ι ι ℝ) (x : ℝ) {p : ℝ × ℝ} (hp : p ∈ sector)
    (F : Matrix (Fin 2 ⊕ Fin 2) (ι ⊕ ι) ℝ)
    (G : Matrix τ ((ι ⊕ ι) ⊕ (Fin 2 ⊕ Fin 2)) ℝ) :
    (tangentPlane B x p.1 p.2 F G).det =
      2 * |(fderiv ℝ coordinates p).det| *
      ‖(B.map (algebraMap ℝ ℂ)).charpoly.eval ((x:ℂ)+(planeY p:ℂ)*Complex.I)‖^2 := by
  rw [tangentPlane, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_one, mul_one,
    internal_det, plane_factor B x hp.1 (planeY_sq hp), (coord_deriv hp).2,
    abs_of_neg (sub_neg.mpr hp.2), neg_sub, mul_comm]

theorem tangentLine_det (B : Matrix ι ι ℝ) (x : ℝ) (G : Matrix τ ι ℝ) :
    (fromBlocks (scalar ι x - B) 0 G 1).det = B.charpoly.eval x := by
  rw [det_fromBlocks_zero₁₂, det_one, mul_one, line_factor]

end Ginibre
end

/-! A graph chart for a marked invariant subspace. The columns outside the
marked block are held fixed. No choice of orthogonal complement is needed. -/
noncomputable section
open Matrix
namespace Ginibre

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def graphBlock (D : Matrix κ κ ℝ) (V : Matrix ι κ ℝ)
    (W : Matrix κ ι ℝ) (B : Matrix ι ι ℝ) :=
  fromBlocks (D - W*V) W (V*D - B*V) B

theorem graph_charpoly (D : Matrix κ κ ℝ) (V : Matrix ι κ ℝ)
    (W : Matrix κ ι ℝ) (B : Matrix ι ι ℝ) :
    (graphBlock D V W B).charpoly = D.charpoly * (B-V*W).charpoly := by
  let T := fromBlocks (1 : Matrix κ κ ℝ) 0 V (1 : Matrix ι ι ℝ)
  let U := fromBlocks (1 : Matrix κ κ ℝ) 0 (-V) (1 : Matrix ι ι ℝ)
  let R := fromBlocks D W 0 (B-V*W)
  have h : U*T = 1 := by simp [U,T,fromBlocks_multiply,fromBlocks_one]
  have he : graphBlock D V W B = T*R*U := by
    simp [graphBlock,T,R,U,fromBlocks_multiply,sub_eq_add_neg,add_comm]
  rw [he, charpoly_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
  exact charpoly_fromBlocks_zero₂₁ _ _ _

abbrev LineIndex (ι : Type) := Unit ⊕ ι

def graphLinear (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) :=
  fromBlocks (1 : Matrix Unit Unit ℝ) (-W) (0 : Matrix ι Unit ℝ) (-B)

def lowerProj (ι : Type) [DecidableEq ι] :=
  fromBlocks (0 : Matrix Unit Unit ℝ) (0 : Matrix Unit ι ℝ) 0 (1 : Matrix ι ι ℝ)

def graphColumn (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (z : LineIndex ι → ℝ) :=
  graphLinear W B *ᵥ z + z (.inl ()) • (lowerProj ι *ᵥ z)

def graphJac (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (z : LineIndex ι → ℝ) :=
  fromBlocks (1 : Matrix Unit Unit ℝ) (-W) (Matrix.of fun i _ => z (.inr i))
    (scalar ι (z (.inl ())) - B)

theorem graphColumn_deriv (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (z : LineIndex ι → ℝ) :
    HasFDerivAt (graphColumn W B) (graphJac W B z).toLin'.toContinuousLinearMap z := by
  let A := (graphLinear W B).toLin'.toContinuousLinearMap
  let P := (lowerProj ι).toLin'.toContinuousLinearMap
  have hd := (A.hasFDerivAt (x := z)).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (.inl ()) z).smul (P.hasFDerivAt (x := z)))
  convert! hd using 1
  ext u i
  rcases i with i|i <;>
    simp [A, P, graphJac, graphLinear, lowerProj, fromBlocks_mulVec, sub_mul, Finset.sum_sub_distrib, ite_mul,
      scalar_apply, mulVec, dotProduct, Fintype.sum_sum_type, diagonal_apply]
  ring

def graphV (z : LineIndex ι → ℝ) : Matrix ι Unit ℝ := Matrix.of fun i _ => z (.inr i)

theorem graphColumn_det (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (z : LineIndex ι → ℝ) :
    (fderiv ℝ (graphColumn W B) z).det =
      (B-graphV z * W).charpoly.eval (z (.inl ())) := by
  rw [(graphColumn_deriv W B z).fderiv, ContinuousLinearMap.det]
  change LinearMap.det (graphJac W B z).toLin' = _
  rw [LinearMap.det_toLin', graphJac, det_fromBlocks_one₁₁, Matrix.mul_neg,
    Matrix.eval_charpoly, sub_neg_eq_add, sub_sub_eq_add_sub, add_sub_right_comm]
  rfl

theorem graphColumn_eq (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (z : LineIndex ι → ℝ) :
    graphColumn W B z = fun i =>
      graphBlock (scalar Unit (z (.inl ()))) (graphV z) W B i (.inl ()) := by
  funext i
  rcases i with i|i <;>
    simp [graphColumn, graphLinear, lowerProj, graphBlock, graphV, scalar_apply,
      Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, ite_mul] <;> ring

theorem graph_derivative_eq (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (z : LineIndex ι → ℝ) :
    let x := z (.inl ())
    let A := graphBlock (scalar Unit x) (graphV z) W B
    A.charpoly.eval x = 0 ∧ A.charpoly.derivative.eval x = (fderiv ℝ (graphColumn W B) z).det := by
  simp [graphColumn_det, graph_charpoly, scalar_apply, charpoly_diagonal,
    Polynomial.derivative_mul]

end Ginibre
end

/-! A real root off the spectrum of the complementary minor has one graph coordinate. -/
noncomputable section
open Matrix
namespace Ginibre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem line_residual (B : Matrix ι ι ℝ) (x : ℝ) (V : Matrix ι Unit ℝ) :
    V * scalar Unit x - B * V = (scalar ι x - B) * V := by
  rw [Matrix.sub_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]

theorem graph_fiber (a : Matrix Unit Unit ℝ) (W : Matrix Unit ι ℝ)
    (C : Matrix ι Unit ℝ) (B : Matrix ι ι ℝ) (x : ℝ)
    (hb : B.charpoly.eval x ≠ 0) :
    (fromBlocks a W C B).charpoly.eval x = 0 ↔
      ∃! V : Matrix ι Unit ℝ, graphBlock (scalar Unit x) V W B = fromBlocks a W C B := by
  let L := scalar ι x - B
  have hL : L.det ≠ 0 := by rw [Matrix.eval_charpoly] at hb; exact hb
  let _ := Matrix.invertibleOfIsUnitDet L (isUnit_iff_ne_zero.mpr hL)
  constructor
  · intro hx
    rw [Matrix.eval_charpoly] at hx
    have he : scalar (Unit ⊕ ι) x - fromBlocks a W C B =
        fromBlocks (scalar Unit x - a) (-W) (-C) L := by
      ext i j
      cases i <;> cases j <;> simp [L, scalar_apply, diagonal_apply]
    rw [he, det_fromBlocks₂₂, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc] at hx
    have hh : scalar Unit x - a - W * (⅟L * C) = 0 := by
      have hv := (mul_eq_zero.mp hx).resolve_left hL
      rw [det_unique] at hv
      ext i j
      cases i
      cases j
      exact hv
    have ha : scalar Unit x - W * (⅟L * C) = a := by
      rw [sub_right_comm] at hh
      exact sub_eq_zero.mp hh
    refine ⟨⅟L * C, ?_, ?_⟩
    · change graphBlock (scalar Unit x) (⅟L * C) W B = _
      rw [graphBlock, ha, line_residual]
      change fromBlocks a W (L * (⅟L * C)) B = _
      rw [Matrix.mul_invOf_cancel_left]
    · intro V hV
      have hv := congrArg Matrix.toBlocks₂₁ hV
      change V * scalar Unit x - B * V = C at hv
      rw [line_residual] at hv
      rw [← hv]
      exact (Matrix.invOf_mul_cancel_left L V).symm
  · rintro ⟨V,he,_⟩
    rw [← he, graph_charpoly]
    simp [scalar_apply, charpoly_diagonal]

end Ginibre
end

/-! Change of variables with a sum over all regular inverse images. -/
noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal
namespace Ginibre

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def regularSet (f : E → E) := {x | (fderiv ℝ f x).det ≠ 0}

theorem regular_partition {f : E → E} (hf : ContDiff ℝ 1 f) :
    ∃ s : ℕ → Set E, (∀ i, MeasurableSet (s i)) ∧
      (∀ i, InjOn f (s i)) ∧ Pairwise (fun i j => Disjoint (s i) (s j)) ∧
      ⋃ i, s i = regularSet f := by
  classical
  have := FiniteDimensional.complete ℝ E
  have ho : IsOpen (regularSet f) := isOpen_ne_fun
    (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)) continuous_const
  have hloc (x : E) : ∃ U : Set E, IsOpen U ∧ InjOn f U ∧
      U ⊆ regularSet f ∧ (x ∈ regularSet f → x ∈ U) := by
    by_cases hx : x ∈ regularSet f
    · let e := (LinearMap.equivOfIsUnitDet (f := (fderiv ℝ f x).toLinearMap)
        (isUnit_iff_ne_zero.mpr hx)).toContinuousLinearEquiv
      have he : (e : E →L[ℝ] E) = fderiv ℝ f x := by
        ext y
        exact LinearMap.equivOfIsUnitDet_apply _ _
      have hd : HasStrictFDerivAt f (e : E →L[ℝ] E) x := by
        rw [he]
        exact hf.hasStrictFDerivAt one_ne_zero
      let p := hd.toOpenPartialHomeomorph f
      exact ⟨p.source ∩ regularSet f, p.open_source.inter ho,
        p.injOn.mono inter_subset_left, inter_subset_right,
        fun h => ⟨hd.mem_toOpenPartialHomeomorph_source, h⟩⟩
    · exact ⟨∅, isOpen_empty, injOn_empty _, empty_subset _, fun h => (hx h).elim⟩
  choose U hu hi hs hx using hloc
  obtain ⟨T,hT,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hu
  obtain ⟨v,hv⟩ := (hT.insert 0).exists_eq_range (insert_nonempty _ _)
  refine ⟨disjointed (U ∘ v), MeasurableSet.disjointed (fun i => (hu (v i)).measurableSet),
    fun i => (hi (v i)).mono (disjointed_subset _ _), disjoint_disjointed _, ?_⟩
  rw [iUnion_disjointed]
  refine subset_antisymm (iUnion_subset fun i => hs (v i)) ?_
  intro x h
  have hh : x ∈ ⋃ i ∈ T, U i := hcover.symm ▸ mem_iUnion.mpr ⟨x, hx x h⟩
  obtain ⟨i,hi',hu'⟩ := mem_iUnion₂.mp hh
  obtain ⟨j,rfl⟩ := (show i ∈ range v by rw [← hv]; exact mem_insert_of_mem _ hi')
  exact mem_iUnion.mpr ⟨j,hu'⟩

def fiberMass (f : E → E) (g : E → ℝ≥0∞) (s : Set E) (y : E) :=
  ∑' x, (s ∩ f ⁻¹' {y}).indicator g x

theorem fiber_piece {f : E → E} (hf : ContDiff ℝ 1 f)
    {g : E → ℝ≥0∞} (hg : Measurable g) {s : Set E} (hs : MeasurableSet s)
    (hi : InjOn f s) (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    Measurable (fiberMass f g s) ∧
    (∫⁻ y, fiberMass f g s y ∂μ) =
      ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * g x ∂μ := by
  have hd : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x :=
    fun x _ => ((hf.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt
  obtain ⟨u,hu,he⟩ := (measurableEmbedding_of_fderivWithin hs hd hi).exists_measurable_extend
    (hg.comp (measurable_subtype_coe (p := fun x => x ∈ s))) (fun _ => inferInstance)
  have hval (x : E) (hx : x ∈ s) : u (f x) = g x := congrFun he ⟨x,hx⟩
  have h : fiberMass f g s = (f '' s).indicator u := by
    funext y
    unfold fiberMass
    by_cases hy : y ∈ f '' s
    · rw [indicator_of_mem hy]
      obtain ⟨x,hx,rfl⟩ := hy
      rw [tsum_eq_single x, indicator_of_mem (show x ∈ s ∩ f ⁻¹' {f x} from ⟨hx,rfl⟩),
        hval x hx]
      exact fun z hz => indicator_of_notMem (fun h => hz (hi h.1 hx h.2)) _
    · rw [indicator_of_notMem hy]
      exact ENNReal.tsum_eq_zero.mpr fun x =>
        indicator_of_notMem (fun h => hy ⟨x,h.1,h.2⟩) _
  rw [h]
  have hm := measurable_image_of_fderivWithin hs hd hi
  refine ⟨hu.indicator hm, ?_⟩
  rw [lintegral_indicator hm, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hd hi]
  exact setLIntegral_congr_fun hs fun x hx => by rw [hval x hx]

theorem regular_area (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {f : E → E} (hf : ContDiff ℝ 1 f) {g : E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, fiberMass f g (regularSet f) y ∂μ) =
      ∫⁻ x, ENNReal.ofReal |(fderiv ℝ f x).det| * g x ∂μ := by
  classical
  obtain ⟨s,hm,hi,hd,he⟩ := regular_partition hf
  have hsum (y : E) : fiberMass f g (regularSet f) y = ∑' i, fiberMass f g (s i) y := by
    unfold fiberMass
    rw [ENNReal.tsum_comm (α := ℕ)]
    apply tsum_congr
    intro x
    by_cases hx : x ∈ regularSet f ∩ f ⁻¹' {y}
    · obtain ⟨i,hi'⟩ := mem_iUnion.mp (he.symm ▸ hx.1 : x ∈ ⋃ i, s i)
      rw [indicator_of_mem hx, tsum_eq_single i, indicator_of_mem
        (show x ∈ s i ∩ f ⁻¹' {y} from ⟨hi',hx.2⟩)]
      exact fun j hj => indicator_of_notMem (fun h => disjoint_left.mp (hd hj) h.1 hi') _
    · rw [indicator_of_notMem hx, eq_comm]
      exact ENNReal.tsum_eq_zero.mpr fun i =>
        indicator_of_notMem (fun h => hx ⟨he ▸ mem_iUnion.mpr ⟨i,h.1⟩,h.2⟩) _
  have hp (i : ℕ) := fiber_piece hf hg (hm i) (hi i) μ
  simp_rw [hsum]
  rw [lintegral_tsum (fun i => (hp i).1.aemeasurable)]
  simp_rw [fun i => (hp i).2]
  rw [← lintegral_iUnion hm hd, ← lintegral_indicator (MeasurableSet.iUnion hm), he]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ regularSet f
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    simp [show (fderiv ℝ f x).det = 0 from not_ne_iff.mp h]

end Ginibre
end

/-! Conjugate pairs and an outer measure bound for MathOverflow 445195. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology ComplexConjugate
open scoped ENNReal
open OMA.S_mo_445195

namespace Ginibre

abbrev Sample (n : ℕ) := Fin n × Fin n → ℝ

def law (n : ℕ) : Measure (Sample n) :=
  Measure.pi fun _ => gaussianReal 0 1

theorem law_prob (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

def spectrumOf {n : ℕ} (f : Sample n) := eigs n (Matrix.of fun i j => f (i, j))

theorem conj_mem_eigs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    (hz : z ∈ eigs n A) : conj z ∈ eigs n A := by
  have h0 := (Matrix.charpoly_monic (A.map (algebraMap ℝ ℂ))).ne_zero
  rw [eigs, Polynomial.mem_roots h0, Matrix.charpoly_map] at hz ⊢
  have h := hz.map (f := (starRingEnd ℂ))
  have hc : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext x
    simp
  rw [Polynomial.map_map, hc] at h
  exact h

theorem dominant_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    (hz : z ∈ eigs n A) (h : ∀ w ∈ (eigs n A).erase z, ‖w‖ < ‖z‖) :
    z.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  by_contra hn
  have hlt := h _ ((Multiset.mem_erase_of_ne hn).mpr (conj_mem_eigs hz))
  simp at hlt

def threshold (n : ℕ) (M : ℝ) := Real.sqrt n + M

def realOut (n : ℕ) (M : ℝ) : Set ℂ :=
  {z | z.im = 0 ∧ threshold n M ≤ |z.re|}

def annulus (n : ℕ) (M : ℝ) : Set ℂ :=
  {z | threshold n M ≤ ‖z‖ ∧ ‖z‖ ≤ threshold n M + 1 ∧ 0 < z.im}

def hit (n : ℕ) (s : Set ℂ) : Set (Sample n) :=
  {f | ∃ z ∈ spectrumOf f, z ∈ s}

theorem dominant_subset (n : ℕ) (M : ℝ) :
    {f : Sample n | DomSimple (spectrumOf f)} ⊆
      hit n (realOut n M) ∪ (hit n (annulus n M))ᶜ := by
  rintro f ⟨z, hz, h⟩
  have hr := dominant_real hz h
  by_cases ha : f ∈ hit n (annulus n M)
  · obtain ⟨w, hw, hwlo, _, hwim⟩ := ha
    have hne : w ≠ z := fun he => by subst w; exact hwim.ne hr.symm
    have hlt := h w ((Multiset.mem_erase_of_ne hne).mpr hw)
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hr]
    have hn : ‖z‖ = |z.re| := by
      calc
        _ = ‖(z.re : ℂ)‖ := congrArg norm he.symm
        _ = _ := by simp
    exact Or.inl ⟨z, hz, hr, hn ▸ hwlo.trans hlt.le⟩
  · exact Or.inr ha

theorem union_bound (n : ℕ) (M : ℝ) :
    p n ≤ law n (hit n (realOut n M)) + law n (hit n (annulus n M))ᶜ :=
  (measure_mono (μ := law n) (dominant_subset n M)).trans (measure_union_le _ _)

def RealEdgeTail : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧
    ∀ᶠ n in atTop, law n (hit n (realOut n M)) ≤ ε

def ComplexAnnulusHit : Prop :=
  ∀ M : ℝ, 1 ≤ M → Tendsto (fun n => law n (hit n (annulus n M))ᶜ) atTop (𝓝 0)

theorem of_real_tail_and_complex_hit (hr : RealEdgeTail) (hc : ComplexAnnulusHit) :
    Tendsto p atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hh := ENNReal.half_pos hε.ne'
  obtain ⟨M, hM, h⟩ := hr _ hh
  filter_upwards [h, ENNReal.tendsto_nhds_zero.mp (hc M hM) _ hh] with n hn hn'
  exact (union_bound n M).trans ((add_le_add hn hn').trans_eq ε.add_halves)

open scoped Classical in
def count {n : ℕ} (s : Set ℂ) (f : Sample n) : ℝ :=
  ((spectrumOf f).filter (· ∈ s)).card

theorem count_nonneg {n : ℕ} (s : Set ℂ) (f : Sample n) : 0 ≤ count s f := by
  unfold count
  positivity

theorem count_pos {n : ℕ} {s : Set ℂ} {f : Sample n} :
    0 < count s f ↔ f ∈ hit n s := by
  classical
  simp [count, Multiset.card_pos_iff_exists_mem, hit]

theorem real_markov {n : ℕ} {s : Set ℂ} (hi : Integrable (count s) (law n)) :
    law n (hit n s) ≤ ENNReal.ofReal (∫ f, count s f ∂law n) := by
  have := law_prob n
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (count_nonneg s)) hi 1
  rw [one_mul] at h
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_mono
  intro f hf
  have hp := count_pos.mpr hf
  change 1 ≤ count s f
  unfold count at hp ⊢
  exact_mod_cast Nat.succ_le_iff.mpr (Nat.cast_pos.mp hp)

end Ginibre
end

/-! A rectangular window in the outer annulus. -/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace Ginibre

def box (t L : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Icc 0 L ×ˢ Icc t (t+1/2))

theorem box_mem {t L : ℝ} {z : ℂ} (h : z ∈ box t L) :
    (0 ≤ z.re ∧ z.re ≤ L) ∧ (t ≤ z.im ∧ z.im ≤ t+1/2) := h

theorem box_meas (t L : ℝ) : MeasurableSet (box t L) :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage
    Complex.measurableEquivRealProd.measurable

theorem box_volume (t L : ℝ) : volume (box t L) = ENNReal.ofReal L * ENNReal.ofReal (1/2) := by
  unfold box
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp

theorem box_norm {t L : ℝ} {z : ℂ} (hL : L^2 ≤ t) (h : z ∈ box t L) :
    t ≤ ‖z‖ ∧ ‖z‖ ≤ t+1 := by
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := box_mem h
  refine ⟨hy.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)), ?_⟩
  have ht := (sq_nonneg _).trans hL
  have hsq : ‖z‖^2 ≤ (t+1)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [pow_le_pow_left₀ hx hx' 2, pow_le_pow_left₀ (ht.trans hy) hy' 2]
  nlinarith [norm_nonneg z]

theorem box_dist {t L : ℝ} {z w : ℂ} (hl : 1 ≤ L) (hL : L^2 ≤ t)
    (hz : z ∈ box t L) (hw : w ∈ box t L) :
    ‖z-w‖^2 ≤ (1/L) * (4*z.im*w.im) := by
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := box_mem hz
  obtain ⟨⟨hu, hu'⟩, hv, hv'⟩ := box_mem hw
  have h1 : (z.re - w.re)^2 ≤ L^2 := by
    nlinarith [mul_nonneg (show 0 ≤ L-(z.re-w.re) by linarith)
      (show 0 ≤ L+(z.re-w.re) by linarith)]
  have h2 : (z.im - w.im)^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-(z.im-w.im) by linarith)
      (show 0 ≤ 1+(z.im-w.im) by linarith)]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by linarith : 0 < L)]
  have h3 : (z.re-w.re)*(z.re-w.re)+(z.im-w.im)*(z.im-w.im) ≤ 4*z.im := by nlinarith
  have h4 : L ≤ w.im := by nlinarith
  exact mul_le_mul h3 h4 (by linarith) (by nlinarith)

def floorDensity (M : ℝ) :=
  exp (-2) / π * ((1-exp (-1))^2 / exp ((2*((M+2)+1))^2))

theorem floorDensity_pos (M : ℝ) : 0 < floorDensity M := by
  have h : 0 < 1-exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold floorDensity
  positivity

theorem edge_sqrt {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ √((n-1 : ℕ) : ℝ) ∧ √((n-1 : ℕ) : ℝ) ≤ √n ∧ √n ≤ √((n-1 : ℕ) : ℝ) + 1 := by
  have he : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := Nat.cast_sub (by omega : 1 ≤ n) |>.trans
    (by simp)
  rw [he]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ)-1 := by linarith
  refine ⟨?_, sqrt_le_sqrt (by linarith), sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  · nlinarith [sq_sqrt h0, sqrt_nonneg ((n : ℝ)-1)]
  · nlinarith [sq_sqrt h0, sqrt_nonneg ((n : ℝ)-1)]

theorem box_rho {n : ℕ} {M L : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ M)
    (hL : L^2 ≤ threshold n M) {z : ℂ} (hz : z ∈ box (threshold n M) L) :
    floorDensity M ≤ rho (n-1) z := by
  obtain ⟨hs, hs', hs''⟩ := edge_sqrt hn
  obtain ⟨h1, h2⟩ := box_norm hL hz
  have h3 := (box_mem hz).2.1
  unfold threshold at h1 h2 h3
  exact rho_lower (D := M+2) (by linarith) hs (sq_sqrt (by positivity))
    (by linarith) (by linarith)

theorem box_subset {n : ℕ} {M L : ℝ} (hm : 1 ≤ M)
    (hL : L^2 ≤ threshold n M) : box (threshold n M) L ⊆ annulus n M := by
  intro z hz
  obtain ⟨h1,h2⟩ := box_norm hL hz
  refine ⟨h1,h2, lt_of_lt_of_le ?_ (box_mem hz).2.1⟩
  unfold threshold
  positivity

end Ginibre
end

/-! Integrate the two terms of the real eigenvalue density bound separately. -/

noncomputable section
open MeasureTheory Filter Set Real Topology
open scoped ENNReal
namespace Ginibre

def radial (k : ℕ) (x : ℝ) := x^k * exp (-(1/2)*x^2)

def normalizer (k : ℕ) := ∫ x in Ioi 0, radial k x

theorem radial_shift {k : ℕ} {x M : ℝ} (hx : 0 < x) (hk : (k : ℝ) ≤ x^2) (hm : 0 ≤ M) :
    radial k (x+M) ≤ exp (-(M^2)/2) * radial k x := by
  have hr : (x+M)/x ≤ exp (M/x) := by
    rw [add_div, div_self hx.ne', add_comm]
    exact add_one_le_exp _
  have hp : (x+M)^k ≤ exp (x*M) * x^k := by
    rw [← div_le_iff₀ (by positivity : 0 < x^k), ← div_pow]
    refine (pow_le_pow_left₀ (by positivity) hr k).trans ?_
    rw [← exp_nat_mul, exp_le_exp]
    calc
      _ ≤ x^2 * (M/x) := by gcongr
      _ = _ := by field_simp
  unfold radial
  refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans_eq ?_
  rw [mul_right_comm, ← exp_add, mul_left_comm (exp (-(M^2)/2)), mul_comm _ (x^k),
    ← exp_add]
  congr 2
  ring

theorem radial_tail {k : ℕ} {s M : ℝ} (hs : 0 < s) (hk : (k : ℝ) ≤ s^2) (hm : 0 ≤ M) :
    (∫ u in Ioi 0, radial k (s+M+u)) / normalizer k ≤ exp (-(M^2)/2) := by
  let g := (Ioi (0 : ℝ)).indicator (radial k)
  have hg : 0 ≤ g := by
    intro x
    by_cases hx : 0 < x
    · simp only [g, Pi.zero_apply, indicator_of_mem (mem_Ioi.mpr hx), radial]
      positivity
    · simp [g, hx]
  have he : normalizer k = ∫ u, g (s+u) := by
    rw [integral_add_left_eq_self g s]
    exact (integral_indicator measurableSet_Ioi).symm
  rw [he]
  rcases (integral_nonneg (μ := volume) (f := fun u => g (s+u)) (fun u => hg (s+u))).eq_or_lt with h|h
  · rw [← h, div_zero]
    exact (exp_pos _).le
  apply (div_le_iff₀ h).mpr
  have hi : Integrable (fun u => g (s+u)) := by
    by_contra hn
    exact h.ne' (integral_undef hn)
  rw [← integral_const_mul]
  have hi' := hi.const_mul (exp (-(M^2)/2))
  refine le_trans ?_ (setIntegral_le_integral (s := Ioi 0) hi'
    (ae_of_all _ fun u => mul_nonneg (exp_pos _).le (hg (s+u))))
  refine integral_mono_of_nonneg ?_ hi'.integrableOn ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    have hu' := mem_Ioi.mp hu
    change 0 ≤ radial k (s+M+u)
    unfold radial
    positivity
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    have hu' := mem_Ioi.mp hu
    have hp : 0 < s+u := by positivity
    change radial k (s+M+u) ≤ _ * g (s+u)
    rw [show g (s+u) = radial k (s+u) from indicator_of_mem (mem_Ioi.mpr hp) _, add_right_comm]
    exact radial_shift hp (by nlinarith) hm

theorem mass_tail {k : ℕ} {s t M : ℝ} (hs : 0 < s) (hk : s^2 = k) (ht : s ≤ t)
    (hm : 1 ≤ M) : (∫ u in Ioi 0, mass k (t+M+u)) ≤ exp (-(M^2)) := by
  have hi := (integrableOn_exp_neg_Ioi 0).const_mul (exp (-(M^2)))
  calc
    _ ≤ ∫ u in Ioi 0, exp (-(M^2)) * exp (-u) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => mass_nonneg _ _) hi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      have hu' := mem_Ioi.mp hu
      change mass k (t+M+u) ≤ exp (-(M^2)) * exp (-u)
      rw [← exp_add]
      refine (mass_upper hs hk (by linarith : s ≤ t+M+u)).trans (exp_le_exp.mpr ?_)
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ M+u)
        (by linarith : M+u ≤ t+M+u-s) 2]
    _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- The two-sided bound obtained by replacing the lower incomplete integral
in the second term by the full integral. -/
def RealDensityBound : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 1 ≤ M →
    Integrable (count (realOut n M)) (law n) ∧
    (∫ f, count (realOut n M) f ∂law n) ≤
      2 * (∫ u in Ioi 0, mass (n-1) (√n+M+u)) +
      (∫ u in Ioi 0, radial (n-1) (√n+M+u)) / normalizer (n-1)

theorem real_edge_tail (h : RealDensityBound) : RealEdgeTail := by
  intro ε hε
  have ht : Tendsto (fun M : ℝ => ENNReal.ofReal (3 * exp (-M))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.const_mul 3)
  obtain ⟨M, hM, hb⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp ht ε hε)).exists
  refine ⟨M, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨hi, he⟩ := h n hn M (by linarith)
  refine (real_markov hi).trans ((ENNReal.ofReal_le_ofReal (he.trans ?_)).trans hb)
  obtain ⟨hs,hs',_⟩ := edge_sqrt hn
  have h1 := mass_tail (by linarith : 0 < √((n-1 : ℕ) : ℝ))
    (sq_sqrt (by positivity)) hs' (by linarith : 1 ≤ M)
  have h2 := radial_tail (by linarith : 0 < √n)
    (show ((n-1 : ℕ) : ℝ) ≤ (√n)^2 by rw [sq_sqrt (by positivity)]; exact_mod_cast Nat.sub_le n 1)
    (by linarith : 0 ≤ M)
  linarith [exp_le_exp.mpr (show -(M^2) ≤ -M by nlinarith),
    exp_le_exp.mpr (show -(M^2)/2 ≤ -M by nlinarith)]

end Ginibre
end

/-! The first two factorial moments on a growing rectangle suffice. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped ENNReal
namespace Ginibre

def window (n : ℕ) (M : ℝ) := box (threshold n M) (√(√n))

def meanCount (n : ℕ) (S : Set ℂ) := ∫ f, count S f ∂law n

structure Correlations (n : ℕ) (S : Set ℂ) : Prop where
  square : MemLp (count S) 2 (law n)
  one_int : IntegrableOn (rho (n-1)) S
  two_int : IntegrableOn (fun p : ℂ × ℂ => rhoPair (n-1) p.1 p.2) (S ×ˢ S)
  one : meanCount n S = ∫ z in S, rho (n-1) z
  two : (∫ f, (count S f)^2 ∂law n) - meanCount n S =
    ∫ p : ℂ × ℂ in S ×ˢ S, rhoPair (n-1) p.1 p.2

def ComplexDensity : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 1 ≤ M → Correlations n (window n M)

theorem mean_lower {n : ℕ} {M L : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ M)
    (hl : 1 ≤ L) (hL : L^2 ≤ threshold n M)
    (hc : Correlations n (box (threshold n M) L)) :
    L * (1/2) * floorDensity M ≤ meanCount n (box (threshold n M) L) := by
  rw [hc.one]
  have hv := box_volume (threshold n M) L
  have hf : volume (box (threshold n M) L) ≠ ⊤ := by rw [hv]; finiteness
  have h := setIntegral_ge_of_const_le (box_meas _ _) hf
    (fun _ hz => box_rho hn hm hL hz) hc.one_int
  rw [smul_eq_mul, measureReal_def, hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L), ENNReal.toReal_ofReal (by norm_num)] at h
  exact h

theorem pair_integral {n : ℕ} {S : Set ℂ} {δ : ℝ} (hs : MeasurableSet S)
    (hc : Correlations n S)
    (hp : ∀ z ∈ S, ∀ w ∈ S, rhoPair (n-1) z w ≤ (1+δ) * (rho (n-1) z * rho (n-1) w)) :
    (∫ f, (count S f)^2 ∂law n) - meanCount n S ≤ (1+δ) * (meanCount n S)^2 := by
  rw [hc.two, hc.one, sq, ← integral_prod_mul, ← integral_const_mul, Measure.prod_restrict]
  have hi := (Integrable.mul_prod hc.one_int hc.one_int).const_mul (1+δ)
  rw [Measure.prod_restrict] at hi
  exact setIntegral_mono_on hc.two_int hi (hs.prod hs) fun p h => hp _ h.1 _ h.2

theorem box_variance {n : ℕ} {M L : ℝ} (hm : 1 ≤ M)
    (hl : 1 ≤ L) (hL : L^2 ≤ threshold n M)
    (hc : Correlations n (box (threshold n M) L)) :
    variance (count (box (threshold n M) L)) (law n) ≤
      meanCount n (box (threshold n M) L) +
      (1/L) * meanCount n (box (threshold n M) L)^2 := by
  have := law_prob n
  have ht : 1 ≤ threshold n M := by unfold threshold; linarith [sqrt_nonneg n]
  have h := pair_integral (δ := 1/L) (box_meas _ _) hc fun _ hz _ hw =>
    rhoPair_upper _ (ht.trans (box_mem hz).2.1) (ht.trans (box_mem hw).2.1)
      (box_dist hl hL hz hw)
  rw [variance_eq_sub hc.square]
  simp only [Pi.pow_apply]
  unfold meanCount at *
  linarith

theorem empty_bound {n : ℕ} {S : Set ℂ} {L c : ℝ} (hl : 0 < L) (hc : 0 < c)
    (hi : MemLp (count S) 2 (law n)) (hm : L*(1/2)*c ≤ meanCount n S)
    (hv : variance (count S) (law n) ≤ meanCount n S + (1/L) * meanCount n S^2) :
    law n (hit n S)ᶜ ≤ ENNReal.ofReal ((2/c+1)/L) := by
  have := law_prob n
  have hp : 0 < meanCount n S := lt_of_lt_of_le (by positivity) hm
  refine le_trans ?_ ((meas_ge_le_variance_div_sq hi hp).trans (ENNReal.ofReal_le_ofReal ?_))
  · apply measure_mono
    intro f hf
    have hz := le_antisymm (not_lt.mp (mt count_pos.mp hf)) (count_nonneg S f)
    change meanCount n S ≤ |count S f - meanCount n S|
    rw [hz, zero_sub, abs_neg, abs_of_pos hp]
  · refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans ?_
    calc
      _ = 1 / meanCount n S + 1/L := by field_simp
      _ ≤ 1 / (L*(1/2)*c) + 1/L := by gcongr
      _ = _ := by field_simp

theorem window_bound {n : ℕ} {M : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ M)
    (hc : Correlations n (window n M)) :
    law n (hit n (annulus n M))ᶜ ≤ ENNReal.ofReal ((2 / floorDensity M + 1) / √(√n)) := by
  have hl : 1 ≤ √(√n) := by
    have h1 := (edge_sqrt hn).1.trans (edge_sqrt hn).2.1
    nlinarith [sq_sqrt (sqrt_nonneg (n : ℝ)), sqrt_nonneg (√n)]
  have hL : (√(√n))^2 ≤ threshold n M := by
    rw [sq_sqrt (sqrt_nonneg _)]
    unfold threshold
    linarith
  refine le_trans ?_ (empty_bound (by linarith) (floorDensity_pos M) hc.square
    (mean_lower hn hm hl hL hc) (box_variance hm hl hL hc))
  apply measure_mono
  apply compl_subset_compl.mpr
  rintro f ⟨z, hz, hz'⟩
  exact ⟨z, hz, box_subset hm hL hz'⟩

theorem complex_annulus_hit (hc : ComplexDensity) : ComplexAnnulusHit := by
  intro M hm
  have ht : Tendsto (fun n : ℕ => √(√n)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := ENNReal.tendsto_ofReal
    (tendsto_const_nhds (x := 2 / floorDensity M + 1) |>.div_atTop ht)
  rw [ENNReal.ofReal_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact window_bound hn hm (hc n hn M hm)

end Ginibre
end

/-! Reduction to finite dimensional correlation identities for MathOverflow 445195.
The radial normalizers express the real one-point function without incomplete gamma functions. -/

noncomputable section
open MeasureTheory Set Real Filter Topology
open OMA.S_mo_445195
namespace Ginibre

def radialCDF (k : ℕ) (x : ℝ) :=
  (∫ u in Ioc 0 x, radial k u) / normalizer k

/-- Two times the real density at x > 0, accounting for both signs. -/
def bothSigns (k : ℕ) (x : ℝ) :=
  2 * mass k x / √(2*π) + radial k x / normalizer k * radialCDF (k-1) x

def RealDensity : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 1 ≤ M →
    Integrable (count (realOut n M)) (law n) ∧
    meanCount n (realOut n M) = ∫ u in Ioi 0, bothSigns (n-1) (√n+M+u)

theorem radial_integrable (k : ℕ) : Integrable (radial k) := by
  unfold radial
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))
      (show (-1 : ℝ) < k by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem normalizer_nonneg (k : ℕ) : 0 ≤ normalizer k := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro x hx
  have := mem_Ioi.mp hx
  unfold radial
  positivity

theorem radialCDF_bounds (k : ℕ) (x : ℝ) : 0 ≤ radialCDF k x ∧ radialCDF k x ≤ 1 := by
  have h : 0 ≤ ∫ u in Ioc 0 x, radial k u := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro u hu
    have := hu.1
    unfold radial
    positivity
  refine ⟨div_nonneg h (normalizer_nonneg k), ?_⟩
  unfold radialCDF
  rcases (normalizer_nonneg k).eq_or_lt with hz|hp
  · simp [← hz]
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  refine setIntegral_mono_set (radial_integrable k).integrableOn ?_
    (show Ioc 0 x ⊆ Ioi 0 from fun _ hu => hu.1).eventuallyLE
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  have := mem_Ioi.mp hu
  change 0 ≤ radial k u
  unfold radial
  positivity

theorem bothSigns_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bothSigns k x ∧ bothSigns k x ≤ 2 * mass k x + radial k x / normalizer k := by
  have hr : 0 ≤ radial k x / normalizer k :=
    div_nonneg (by unfold radial; positivity) (normalizer_nonneg k)
  obtain ⟨h1, h2⟩ := radialCDF_bounds (k-1) x
  have hm := mass_nonneg k x
  have hp : 1 ≤ √(2*π) := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 2*π), sqrt_nonneg (2*π), pi_gt_three]
  unfold bothSigns
  exact ⟨by positivity, add_le_add (div_le_self (by positivity) hp) (mul_le_of_le_one_right hr h2)⟩

theorem mass_integrable (k : ℕ) : Integrable (mass k) := by
  have he : mass k = fun x => ∑ i ∈ Finset.range k,
      (x^(2*i) * exp (-1 * x^2)) / i.factorial := by
    funext x
    simp only [mass, truncExp, Finset.mul_sum, pow_mul, neg_one_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  apply integrable_finsetSum
  intro i _
  apply Integrable.div_const
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (show (-1 : ℝ) < ((2*i : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (2*i)])

theorem real_density_bound (h : RealDensity) : RealDensityBound := by
  intro n hn M hM
  obtain ⟨hi, he⟩ := h n hn M hM
  refine ⟨hi, ?_⟩
  let k := n-1
  let t := √n + M
  have ht : 0 < t := by unfold t; positivity
  change meanCount n (realOut n M) ≤ _
  rw [he, ← integral_const_mul, ← integral_div]
  have h1 := ((mass_integrable k).comp_add_left t).integrableOn (s := Ioi 0)
  have h2 := ((radial_integrable k).comp_add_left t).integrableOn (s := Ioi 0)
  have ha := h1.const_mul 2
  have hb := h2.div_const (normalizer k)
  rw [← integral_add ha hb]
  refine integral_mono_of_nonneg ?_ (ha.add hb) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    exact (bothSigns_bounds k (add_nonneg ht.le (mem_Ioi.mp hu).le)).1
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    exact (bothSigns_bounds k (add_nonneg ht.le (mem_Ioi.mp hu).le)).2

theorem of_densities (hr : RealDensity) (hc : ComplexDensity) :
    Tendsto p atTop (𝓝 0) :=
  of_real_tail_and_complex_hit (real_edge_tail (real_density_bound hr)) (complex_annulus_hit hc)

end Ginibre
end

/-! Algebraic evaluation of the skew polynomial sum, including the odd-size correction. -/

noncomputable section
open Finset
namespace Ginibre

def oddPoly (j : ℕ) (z : ℂ) := z^(2*j+1) - 2*j*z^(2*j-1)

def evenBlock (j : ℕ) (z w : ℂ) :=
  (z^(2*j)*oddPoly j w - oddPoly j z*w^(2*j)) / (2*j).factorial

theorem evenBlock_succ (j : ℕ) (z w : ℂ) :
    evenBlock (j+1) z w =
    (w-z)*((z*w)^(2*j+1)/(2*j+1).factorial + (z*w)^(2*j+2)/(2*j+2).factorial) := by
  unfold evenBlock oddPoly
  rw [show 2*(j+1)-1 = 2*j+1 by omega, show 2*(j+1) = 2*j+2 by omega,
    Nat.factorial_succ (2*j+1)]
  push_cast
  simp only [pow_succ, mul_pow]
  have h : (2*(j:ℂ)+1+1) ≠ 0 := by exact_mod_cast (by omega : 2*j+1+1 ≠ 0)
  have hf : ((2*j+1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  field_simp
  ring

theorem even_sum (m : ℕ) (z w : ℂ) :
    ∑ j ∈ range (m+1), evenBlock j z w = (w-z)*cexpSum (2*m+1) (z*w) := by
  induction m with
  | zero => simp [evenBlock, oddPoly, cexpSum]
  | succ m ih =>
    rw [sum_range_succ, ih, evenBlock_succ, show 2*(m+1)+1 = 2*m+1+1+1 by omega]
    unfold cexpSum
    rw [sum_range_succ _ (2*m+1+1), sum_range_succ _ (2*m+1)]
    ring

def scaledMoment (j : ℕ) : ℂ := 2^j * j.factorial

theorem scaledMoment_ne (j : ℕ) : scaledMoment j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero j)

theorem scaledMoment_succ (j : ℕ) :
    scaledMoment (j+1) = 2*((j : ℂ)+1)*scaledMoment j := by
  unfold scaledMoment
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

theorem odd_telescopes (m : ℕ) (z : ℂ) :
    ∑ j ∈ range (m+1), oddPoly j z / scaledMoment j =
      z^(2*m+1) / scaledMoment m := by
  induction m with
  | zero => simp [oddPoly]
  | succ m ih =>
    rw [sum_range_succ, ih, scaledMoment_succ]
    unfold oddPoly
    rw [show 2*(m+1)-1 = 2*m+1 by omega]
    push_cast
    have h := scaledMoment_ne m
    have h' : (m : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp
    ring

def oddAdjust (m : ℕ) (z : ℂ) :=
  z^(2*m) * scaledMoment m / (2*m).factorial

def adjustedEven (m j : ℕ) (z : ℂ) :=
  z^(2*j) - oddAdjust m z * (2*j).factorial / scaledMoment j

def oddBlock (m j : ℕ) (z w : ℂ) :=
  (adjustedEven m j z * oddPoly j w - oddPoly j z * adjustedEven m j w) /
    (2*j).factorial

theorem oddBlock_eq (m j : ℕ) (z w : ℂ) :
    oddBlock m j z w = evenBlock j z w +
      (oddAdjust m w * (oddPoly j z / scaledMoment j) -
        oddAdjust m z * (oddPoly j w / scaledMoment j)) := by
  unfold oddBlock adjustedEven evenBlock
  have h := scaledMoment_ne j
  have hf : ((2*j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  ring

theorem oddAdjust_term (m : ℕ) (z w : ℂ) :
    oddAdjust (m+1) w * (z^(2*m+1) / scaledMoment m) =
      w * ((z*w)^(2*m+1) / (2*m+1).factorial) := by
  unfold oddAdjust
  rw [scaledMoment_succ, show 2*(m+1) = 2*m+1+1 by omega,
    Nat.factorial_succ (2*m+1), pow_succ w (2*m+1), mul_pow]
  push_cast
  have h := scaledMoment_ne m
  have h' : (2*(m:ℂ)+1+1) ≠ 0 := by exact_mod_cast (by omega : 2*m+1+1 ≠ 0)
  have hf : ((2*m+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  ring

theorem odd_sum (m : ℕ) (z w : ℂ) :
    ∑ j ∈ range (m+1), oddBlock (m+1) j z w = (w-z)*cexpSum (2*m+2) (z*w) := by
  simp_rw [oddBlock_eq]
  rw [sum_add_distrib, even_sum, sum_sub_distrib, ← mul_sum, ← mul_sum,
    odd_telescopes, odd_telescopes, oddAdjust_term, oddAdjust_term, mul_comm w z]
  unfold cexpSum
  rw [sum_range_succ _ (2*m+1)]
  ring

end Ginibre
end

/-! Evaluate the two and four variable Pfaffians for conjugate pairs.
The weight of an upper half plane eigenvalue includes the factor i. -/

noncomputable section
open ComplexConjugate
namespace Ginibre

def preKernel (k : ℕ) (z w : ℂ) := (w-z) * cexpSum k (z*w)

theorem even_preKernel (m : ℕ) (z w : ℂ) :
    ∑ j ∈ Finset.range (m+1), evenBlock j z w = preKernel (2*m+1) z w :=
  even_sum m z w

theorem odd_preKernel (m : ℕ) (z w : ℂ) :
    ∑ j ∈ Finset.range (m+1), oddBlock (m+1) j z w = preKernel (2*m+2) z w :=
  odd_sum m z w

def pairWeight (z : ℂ) :=
  Complex.I * ((weight z.im * Real.exp (-(‖z‖^2)) / (2*z.im) : ℝ) : ℂ)

def pfFour (K : ℂ → ℂ → ℂ) (a b c d : ℂ) :=
  K a b * K c d - K a c * K b d + K a d * K b c

theorem preKernel_conj (k : ℕ) (z w : ℂ) :
    preKernel k (conj z) (conj w) = conj (preKernel k z w) := by
  simp [preKernel, cexpSum]

theorem cexpSum_real (k : ℕ) (t : ℝ) : cexpSum k (t : ℂ) = (truncExp k t : ℂ) := by
  simp [cexpSum, truncExp]

theorem pair_one (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    pairWeight z * preKernel k z (conj z) = (rho k z : ℂ) := by
  have h : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  unfold pairWeight preKernel rho mass
  rw [Complex.mul_conj, cexpSum_real, ← Complex.sq_norm,
    ← neg_sub z, Complex.sub_conj]
  push_cast
  field_simp
  linear_combination -(weight z.im : ℂ) * (truncExp k (‖z‖^2) : ℂ) * Complex.I_sq

theorem preKernel_norm (k : ℕ) (z w : ℂ) :
    preKernel k z w * preKernel k (conj z) (conj w) = (crossTerm k z w : ℂ) := by
  rw [preKernel_conj, Complex.mul_conj, ← Complex.sq_norm]
  unfold crossTerm preKernel
  rw [norm_mul, norm_sub_rev w z, mul_pow]

theorem pfFour_pairs (k : ℕ) (z w : ℂ) :
    pfFour (preKernel k) z (conj z) w (conj w) =
    preKernel k z (conj z) * preKernel k w (conj w) -
      ((crossTerm k z w - crossTerm k z (conj w) : ℝ) : ℂ) := by
  have h := preKernel_norm k z (conj w)
  rw [starRingEnd_self_apply] at h
  unfold pfFour
  rw [preKernel_norm, h, Complex.ofReal_sub]
  ring

theorem pair_weight_mul (z w : ℂ) :
    pairWeight z * pairWeight w =
      -((weight z.im * weight w.im * Real.exp (-(‖z‖^2)) * Real.exp (-(‖w‖^2)) /
        (4*z.im*w.im) : ℝ) : ℂ) := by
  unfold pairWeight
  rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_mul]
  congr 2
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem pair_two (k : ℕ) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    pairWeight z * pairWeight w * pfFour (preKernel k) z (conj z) w (conj w) =
      (rhoPair k z w : ℂ) := by
  rw [pfFour_pairs, mul_sub, mul_mul_mul_comm (pairWeight z) (pairWeight w),
    pair_one k hz, pair_one k hw, pair_weight_mul, neg_mul, sub_neg_eq_add]
  unfold rhoPair
  push_cast
  ring

end Ginibre
end

/-! Counts in closed regions are measurable, including roots with multiplicity.
We project a closed relation with a tuple of all roots from a sigma compact space. -/

noncomputable section
open MeasureTheory Set Polynomial OMA.S_mo_445195
namespace Ginibre

def complexMatrix {n : ℕ} (f : Sample n) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.of fun i j => f (i,j)).map (algebraMap ℝ ℂ)

theorem spectrum_card {n : ℕ} (f : Sample n) : (spectrumOf f).card = n := by
  change (complexMatrix f).charpoly.roots.card = n
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

theorem enumerate {n : ℕ} (f : Sample n) :
    ∃ w : Fin n → ℂ, Finset.univ.val.map w = spectrumOf f := by
  let s := spectrumOf f
  let e : Fin n ≃ s := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Multiset.card_coe, spectrum_card])
  refine ⟨(fun a : s => (a : ℂ)) ∘ e, ?_⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

def rootGraph (n : ℕ) : Set (Sample n × (Fin n → ℂ)) :=
  {p | Finset.univ.val.map p.2 = spectrumOf p.1}

theorem rootGraph_iff {n : ℕ} (p : Sample n × (Fin n → ℂ)) :
    p ∈ rootGraph n ↔ ∀ z : ℂ, (complexMatrix p.1).charpoly.eval z =
      ∏ i, (z - p.2 i) := by
  change Finset.univ.val.map p.2 = (complexMatrix p.1).charpoly.roots ↔ _
  constructor
  · intro he z
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic _) z,
      ← he, Multiset.map_map]
    rfl
  · intro h
    have he : (complexMatrix p.1).charpoly =
        ((Finset.univ.val.map p.2).map fun a => X - C a).prod := by
      apply Polynomial.funext
      intro z
      rw [h, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
      simp [Function.comp_def, Finset.prod]
    rw [he, roots_multiset_prod_X_sub_C]

theorem rootGraph_closed (n : ℕ) : IsClosed (rootGraph n) := by
  rw [show rootGraph n = {p : Sample n × (Fin n → ℂ) | ∀ z : ℂ,
      (complexMatrix p.1).charpoly.eval z = ∏ i, (z-p.2 i)} from Set.ext rootGraph_iff]
  rw [ofPred_forall]
  apply isClosed_iInter
  intro z
  simp only [Matrix.eval_charpoly]
  apply isClosed_eq
  · apply Continuous.matrix_det
    apply continuous_const.sub
    apply continuous_matrix
    intro i j
    change Continuous (fun p : Sample n × (Fin n → ℂ) => (p.1 (i,j) : ℂ))
    fun_prop
  · fun_prop

def witness (n : ℕ) (s : Set ℂ) (r : ℝ) : Set (Sample n × (Fin n → ℂ)) :=
  {p | ∃ I : Finset (Fin n), r ≤ I.card ∧ ∀ i ∈ I, p.2 i ∈ s}

theorem witness_closed (n : ℕ) {s : Set ℂ} (hs : IsClosed s) (r : ℝ) :
    IsClosed (witness n s r) := by
  unfold witness
  rw [ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro I
  by_cases h : r ≤ I.card
  · simp only [h, true_and, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      hs.preimage ((continuous_apply i).comp continuous_snd)
  · simp [h]

theorem count_projection (n : ℕ) (s : Set ℂ) (r : ℝ) :
    (count s : Sample n → ℝ) ⁻¹' Ici r =
      Prod.fst '' (rootGraph n ∩ witness n s r) := by
  classical
  ext f
  constructor
  · intro h
    obtain ⟨w, hw⟩ := enumerate f
    refine ⟨(f,w), ⟨hw, ?_⟩, rfl⟩
    refine ⟨Finset.univ.filter (fun i => w i ∈ s), ?_, fun _ hi => (Finset.mem_filter.mp hi).2⟩
    change r ≤ count s f at h
    unfold count at h
    rw [← hw, Multiset.filter_map, Multiset.card_map] at h
    exact h
  · rintro ⟨⟨f,w⟩, ⟨hw, I, hr, hi⟩, rfl⟩
    change Finset.univ.val.map w = spectrumOf f at hw
    change r ≤ count s f
    unfold count
    rw [← hw, Multiset.filter_map, Multiset.card_map]
    refine hr.trans (Nat.cast_le.mpr ?_)
    change I.card ≤ (Finset.univ.filter (fun i => w i ∈ s)).card
    exact Finset.card_le_card fun i h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi i h⟩

theorem measurable_count (n : ℕ) {s : Set ℂ} (hs : IsClosed s) :
    Measurable (count s : Sample n → ℝ) := by
  apply measurable_of_Ici
  intro r
  rw [count_projection]
  have hc := (rootGraph_closed n).inter (witness_closed n hs r)
  have h := isSigmaCompact_iff_sigmaCompactSpace.mpr hc.sigmaCompactSpace
  obtain ⟨K, hk, he⟩ := h.image continuous_fst
  rw [← he]
  exact MeasurableSet.iUnion fun i => (hk i).measurableSet

theorem count_square (n : ℕ) {s : Set ℂ} (hs : IsClosed s) :
    MemLp (count s) 2 (law n) := by
  classical
  have := law_prob n
  apply MemLp.of_bound (measurable_count n hs).aestronglyMeasurable n
  apply ae_of_all
  intro f
  rw [Real.norm_eq_abs, abs_of_nonneg (count_nonneg _ _)]
  unfold count
  exact Nat.cast_le.mpr ((Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (spectrum_card f))

end Ginibre
end

/-! Conditional reduction to three integral identities. -/

noncomputable section
open Filter Topology MeasureTheory Set Real OMA.S_mo_445195
namespace Ginibre

theorem weight_cont {y : ℝ} (hy : 0 < y) : ContinuousAt weight y := by
  unfold weight
  apply ContinuousAt.div_const
  refine continuousAt_of_dominated (F := weightIntegrand) ?_ ?_ (integrableOn_exp_neg_Ioi 0) ?_
  · apply Eventually.of_forall
    intro x
    apply Continuous.aestronglyMeasurable
    unfold weightIntegrand
    fun_prop
  · refine Eventually.of_forall fun x => ae_of_all _ fun u => ?_
    simp only [weightIntegrand, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (sub_le_self _ (by positivity))
  · apply ae_of_all
    intro u
    unfold weightIntegrand
    fun_prop (disch := positivity)

theorem window_compact (n : ℕ) (M : ℝ) : IsCompact (window n M) := by
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

theorem window_im {n : ℕ} {M : ℝ} (hm : 1 ≤ M) {z : ℂ} (hz : z ∈ window n M) :
    0 < z.im := by
  refine lt_of_lt_of_le ?_ (box_mem hz).2.1
  unfold threshold
  positivity

theorem rho_cont (k : ℕ) {z : ℂ} (hz : 0 < z.im) : ContinuousAt (rho k) z := by
  refine ((weight_cont hz).comp Complex.continuous_im.continuousAt).mul ?_
  unfold mass truncExp
  fun_prop

theorem rhoPair_cont (k : ℕ) {p : ℂ × ℂ} (hz : 0 < p.1.im) (hw : 0 < p.2.im) :
    ContinuousAt (fun t : ℂ × ℂ => rhoPair k t.1 t.2) p := by
  have h1 : ContinuousAt (fun t : ℂ × ℂ => weight t.1.im) p :=
    ((weight_cont hz).comp Complex.continuous_im.continuousAt).comp continuousAt_fst
  have h2 : ContinuousAt (fun t : ℂ × ℂ => weight t.2.im) p :=
    ((weight_cont hw).comp Complex.continuous_im.continuousAt).comp continuousAt_snd
  unfold rhoPair
  apply ContinuousAt.add
  · exact ((rho_cont k hz).comp continuousAt_fst).mul ((rho_cont k hw).comp continuousAt_snd)
  · unfold crossTerm cexpSum
    fun_prop (disch := positivity)

theorem realOut_closed (n : ℕ) (M : ℝ) : IsClosed (realOut n M) :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re.abs)

/-- The expected number of real roots outside the two thresholds. -/
def RealIdentity : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 1 ≤ M →
    meanCount n (realOut n M) = ∫ u in Ioi 0, bothSigns (n-1) (√n+M+u)

/-- The expected number of roots in the window. -/
def FirstIdentity : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 1 ≤ M →
    meanCount n (window n M) = ∫ z in window n M, rho (n-1) z

/-- The expected number of ordered pairs of distinct occurrences in the window. -/
def SecondIdentity : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℝ, 1 ≤ M →
    (∫ f, (count (window n M) f)^2 ∂law n) - meanCount n (window n M) =
      ∫ p : ℂ × ℂ in (window n M) ×ˢ (window n M), rhoPair (n-1) p.1 p.2

theorem of_three_identities (hr : RealIdentity) (h1 : FirstIdentity) (h2 : SecondIdentity) :
    Tendsto p atTop (𝓝 0) := by
  apply of_densities
  · intro n hn M hm
    have := law_prob n
    exact ⟨(count_square n (realOut_closed n M)).integrable (by norm_num), hr n hn M hm⟩
  · intro n hn M hm
    have h := window_compact n M
    refine ⟨count_square n h.isClosed, ?_, ?_, h1 n hn M hm, h2 n hn M hm⟩
    · apply ContinuousOn.integrableOn_compact h
      exact fun _ hz => (rho_cont _ (window_im hm hz)).continuousWithinAt
    · apply ContinuousOn.integrableOn_compact (h.prod h)
      exact fun p hp => (rhoPair_cont _ (p := p) (window_im hm hp.1)
        (window_im hm hp.2)).continuousWithinAt

end Ginibre
end

/-! The Gaussian matrix almost surely has simple complex spectrum.
Integrate the zero set one coordinate at a time, starting at a diagonal witness. -/
noncomputable section
open MeasureTheory ProbabilityTheory Polynomial Filter
open scoped ENNReal
namespace Ginibre

variable {n : ℕ}

theorem ae_from_slices (F : Sample n → ℝ) (hF : Measurable F)
    (hs : ∀ (x : Sample n) i, ∃ p : ℝ[X], ∀ t, p.eval t = F (Function.update x i t))
    (x : Sample n) (hx : F x ≠ 0) : ∀ᵐ y ∂law n, F y ≠ 0 := by
  let μ := fun _ : Fin n × Fin n => gaussianReal 0 1
  let S := {y | F y = 0}
  let g : Sample n → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hm : MeasurableSet S := hF (measurableSet_singleton 0)
  have hg : Measurable g := measurable_const.indicator hm
  have h : ∀ (s : Finset (Fin n × Fin n)) (y : Sample n), F y ≠ 0 →
      lmarginal μ s g y = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy
      rw [lmarginal_empty]
      exact Set.indicator_of_notMem (show y ∉ S from hy) _
    | @insert i s hi ih =>
      intro y hy
      rw [lmarginal_insert g hg hi]
      obtain ⟨p,hp⟩ := hs y i
      have hn : p ≠ 0 := by
        intro he
        have he' := hp (y i)
        rw [he, eval_zero, Function.update_eq_self] at he'
        exact hy he'.symm
      have ha : ∀ᵐ t ∂μ i, t ∉ p.roots := by
        have hab : μ i ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
        apply Filter.Eventually.filter_mono hab.ae_le
        filter_upwards [p.roots.toFinset.finite_toSet.countable.ae_notMem volume] with t ht
        exact fun ht' => ht (Multiset.mem_toFinset.mpr ht')
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ha] with t ht
      apply ih
      rw [← hp]
      exact fun he => ht ((mem_roots hn).mpr he)
  change ∀ᵐ y ∂Measure.pi μ, y ∉ S
  rw [← measure_eq_zero_iff_ae_notMem, ← lintegral_indicator_one hm,
    lintegral_eq_lmarginal_univ x]
  exact h _ x hx

def testResultant {R : Type} [CommRing R] (x : Fin n × Fin n → R) : R :=
  let p := (Matrix.of fun i j => x (i,j)).charpoly
  resultant p p.derivative n (n-1)

theorem testResultant_map {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (x : Fin n × Fin n → R) :
    f (testResultant x) = testResultant (f ∘ x) := by
  unfold testResultant
  rw [← resultant_map_map, ← derivative_map, ← Matrix.charpoly_map]
  rfl

theorem resultant_measurable :
    Measurable (testResultant : Sample n → ℝ) := by
  let p := testResultant (n := n) (MvPolynomial.X :
    Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℝ)
  have he : (fun y : Sample n => MvPolynomial.eval y p) = testResultant := by
    funext y
    unfold p
    rw [testResultant_map]
    simp [Function.comp_def]
  rw [← he]
  exact (MvPolynomial.continuous_eval p).measurable

theorem resultant_slices (x : Sample n) (i : Fin n × Fin n) :
    ∃ p : ℝ[X], ∀ t, p.eval t = testResultant (Function.update x i t) := by
  let a : Fin n × Fin n → ℝ[X] := Function.update (C ∘ x) i X
  refine ⟨testResultant a, fun t => ?_⟩
  change evalRingHom t _ = _
  rw [testResultant_map]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [a]
  · simp [a, Function.update_of_ne hj]

theorem testResultant_iff (x : Sample n) :
    testResultant x ≠ 0 ↔ (Matrix.of fun i j => x (i,j)).charpoly.Separable := by
  have he := isUnit_resultant_iff_isCoprime
    (g := (Matrix.of fun i j => x (i,j)).charpoly.derivative)
    (Matrix.charpoly_monic (Matrix.of fun i j => x (i,j)))
  rw [isUnit_iff_ne_zero, natDegree_derivative, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin] at he
  exact he

theorem simple_spectrum (n : ℕ) : ∀ᵐ x ∂law n, (spectrumOf x).Nodup := by
  let d : Fin n → ℝ := fun i => i.val
  let a : Sample n := fun ij => Matrix.diagonal d ij.1 ij.2
  have ha : testResultant a ≠ 0 := by
    rw [testResultant_iff]
    change (Matrix.diagonal d).charpoly.Separable
    rw [Matrix.charpoly_diagonal, separable_prod_X_sub_C_iff]
    exact fun i j hij => Fin.ext (Nat.cast_injective (R := ℝ) hij)
  filter_upwards [ae_from_slices _ resultant_measurable resultant_slices a ha] with x hx
  unfold spectrumOf OMA.S_mo_445195.eigs
  rw [Matrix.charpoly_map]
  exact nodup_roots ((testResultant_iff x).mp hx).map

end Ginibre
end

/-! A signed count of crossings removes the absolute value in a one-line Schur integral. -/
noncomputable section
open MeasureTheory Polynomial Filter
namespace Ginibre

def above (p : ℝ[X]) (x : ℝ) := p.roots.toFinset.filter (x < ·)

theorem mem_above {p : ℝ[X]} (hp : p ≠ 0) {x y : ℝ} :
    y ∈ above p x ↔ p.eval y = 0 ∧ x < y := by
  simp only [above, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]

theorem last_interval {p : ℝ[X]} (hp : p.Monic) {x : ℝ} (he : above p x = ∅) :
    0 ≤ p.eval x := by
  by_cases hd : p.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hp hd, eval_one]
    exact zero_le_one
  have ht := p.tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast Nat.pos_of_ne_zero hd)
    (by rw [hp.leadingCoeff]; exact zero_le_one)
  obtain ⟨y,hy,hp'⟩ := ((eventually_ge_atTop x).and (ht.eventually_ge_atTop 0)).exists
  by_contra! hn
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hy p.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval y) from ⟨hn.le,hp'⟩)
  have hlt : x < z := hz.1.lt_of_ne (by rintro rfl; exact hn.ne hz')
  have := (mem_above hp.ne_zero).mpr ⟨hz', hlt⟩
  simp [he] at this

def crossings (p : ℝ[X]) (x : ℝ) :=
  ∑ y ∈ above p x, Real.sign (p.derivative.eval y)

theorem remove_last {p : ℝ[X]} {x y : ℝ}
    (hp : p.Monic) (hs : p.Separable) (hy : y ∈ above p x)
    (hm : ∀ z ∈ above p x, z ≤ y) :
    ∃ q : ℝ[X], q.Monic ∧ q.Separable ∧ above q x = (above p x).erase y ∧
      p.eval x = (x-y)*q.eval x ∧ crossings p x = 1 - crossings q x := by
  obtain ⟨hr,hxy⟩ := (mem_above hp.ne_zero).mp hy
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr hr
  have hq := Monic.of_mul_monic_left (monic_X_sub_C y) hp
  have hn : q.eval y ≠ 0 := by
    obtain ⟨a,b,h⟩ := hs.isCoprime
    intro he
    have hh := congrArg (eval y) h
    simp [he] at hh
  have hset : above q x = (above ((X-C y)*q) x).erase y := by
    ext z
    rw [Finset.mem_erase, mem_above hp.ne_zero, mem_above hq.ne_zero,
      eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
    grind
  have hlt : ∀ z ∈ above q x, z < y := by
    intro z hz
    rw [hset, Finset.mem_erase] at hz
    exact (hm _ hz.2).lt_of_ne hz.1
  have hem : above q y = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨he,h⟩ := (mem_above hq.ne_zero).mp hz
    exact h.not_ge (hlt z ((mem_above hq.ne_zero).mpr ⟨he,hxy.trans h⟩)).le
  have hpos := (last_interval hq hem).lt_of_ne (Ne.symm hn)
  refine ⟨q,hq,hs.of_mul_right,hset,by simp,?_⟩
  unfold crossings
  rw [← Finset.add_sum_erase _ _ hy, ← hset, derivative_mul, derivative_sub, derivative_X,
    derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, zero_mul, add_zero, Real.sign_of_pos hpos, sub_eq_add_neg (1 : ℝ), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  have hneg := sub_neg.mpr (hlt z hz)
  rw [eval_add, eval_mul, eval_sub, eval_X, eval_C, ((mem_above hq.ne_zero).mp hz).1, zero_add]
  rcases lt_trichotomy (q.derivative.eval z) 0 with h|h|h
  · rw [Real.sign_of_neg h, Real.sign_of_pos (mul_pos_of_neg_of_neg hneg h), neg_neg]
  · simp [h]
  · rw [Real.sign_of_pos h, Real.sign_of_neg (mul_neg_of_neg_of_pos hneg h)]

theorem signed_abs (p : ℝ[X]) (hp : p.Monic) (hs : p.Separable) (x : ℝ) :
    |p.eval x| = p.eval x - 2 * p.eval x * crossings p x := by
  induction h : above p x using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|h0
    · have he := h.trans h0
      rw [abs_of_nonneg (last_interval hp he)]
      simp [crossings, he]
    let y := s.max' h0
    have hy : y ∈ above p x := h.symm ▸ s.max'_mem h0
    have hl := ((mem_above hp.ne_zero).mp hy).2
    obtain ⟨q,hq,hqs,he,hv,hc⟩ := remove_last hp hs hy
      (fun z hz => s.le_max' z (h ▸ hz))
    rw [h] at he
    have hi := ih _ (Finset.erase_ssubset (s.max'_mem h0)) q hq hqs he
    rw [hv, abs_mul, abs_of_neg (sub_neg.mpr hl), hi, hc]
    ring

end Ginibre
end

/-! Entrywise calculation for the first two characteristic polynomial moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Equiv Finset
namespace Ginibre

abbrev standard := gaussianReal 0 1

theorem standard_L2 : MemLp (fun t : ℝ => t) 2 standard :=
  memLp_id_gaussianReal' _ (by simp)

theorem standard_mean (x : ℝ) : (∫ t, x-t ∂standard) = x := by
  rw [integral_sub (integrable_const _) (standard_L2.integrable (by norm_num))]
  simp [standard]

theorem standard_cross (x y : ℝ) : (∫ t, (x-t)*(y-t) ∂standard) = 1+x*y := by
  have hi := standard_L2.integrable (by norm_num)
  have h : (∫ t, t^2 ∂standard) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa [standard] using hv
  simp_rw [show ∀ t : ℝ, (x-t)*(y-t) = t^2 + x*y - (x+y)*t by intro; ring]
  have h2 : Integrable (fun t => t^2 + x*y) standard :=
    standard_L2.integrable_sq.add (integrable_const _)
  rw [integral_sub h2 (hi.const_mul (x+y)),
    integral_add standard_L2.integrable_sq (integrable_const _), h]
  rw [integral_const_mul (x+y)]
  simp [standard]

variable {n : ℕ}

def factor (x : ℝ) (σ : Perm (Fin n)) (a : Fin n × Fin n) (t : ℝ) :=
  if σ a.2 = a.1 then (if a.1 = a.2 then x else 0) - t else 1

def term (x : ℝ) (σ : Perm (Fin n)) (f : Sample n) :=
  ∏ a, factor x σ a (f a)

def realChar (f : Sample n) := (Matrix.of fun i j => f (i,j)).charpoly

def parity (σ : Perm (Fin n)) : ℝ := ((Perm.sign σ : ℤ) : ℝ)

theorem char_expansion (f : Sample n) (x : ℝ) :
    (realChar f).eval x = ∑ σ : Perm (Fin n), parity σ * term x σ f := by
  rw [realChar, Matrix.eval_charpoly, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  unfold term
  rw [Fintype.prod_prod_type_right]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp [factor, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem factor_L2 (x : ℝ) (σ : Perm (Fin n)) (a : Fin n × Fin n) :
    MemLp (factor x σ a) 2 standard := by
  unfold factor
  split_ifs <;> first | exact memLp_const _ | exact (memLp_const _).sub standard_L2

theorem term_int (x : ℝ) (σ : Perm (Fin n)) : Integrable (term x σ) (law n) :=
  Integrable.fintype_prod (μ := fun _ => standard) (f := factor x σ)
    fun a => (factor_L2 x σ a).integrable (by norm_num)

theorem term_pair_int (x y : ℝ) (σ τ : Perm (Fin n)) :
    Integrable (fun f => term x σ f * term y τ f) (law n) := by
  simp only [term, ← prod_mul_distrib]
  exact Integrable.fintype_prod (μ := fun _ => standard)
    (f := fun a t => factor x σ a t * factor y τ a t)
    fun a => (factor_L2 x σ a).integrable_mul (factor_L2 y τ a)

theorem term_mean (x : ℝ) (σ : Perm (Fin n)) :
    (∫ f, term x σ f ∂law n) = if σ = 1 then x^n else 0 := by
  rw [show law n = Measure.pi (fun _ => standard) from rfl]
  unfold term
  rw [integral_fintype_prod_eq_prod (factor x σ)]
  split
  next he =>
    subst σ
    rw [Fintype.prod_prod_type_right]
    have hc : (∏ _j : Fin n, x) = x^n := by simp
    rw [← hc]
    refine prod_congr rfl fun j _ => ?_
    rw [prod_eq_single j]
    · simp [factor, standard_mean]
    · intro i _ hi
      simp [factor, Ne.symm hi]
    · simp
  next he =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show (σ : Fin n → Fin n) ≠ id from
      fun h => he (Equiv.ext fun i => congrFun h i))
    change σ j ≠ j at hj
    apply prod_eq_zero (mem_univ (σ j,j))
    simp only [factor, if_true, if_neg hj]
    exact standard_mean 0

end Ginibre
end

/-! Almost surely the full characteristic polynomial is coprime to that of the minor.
A cyclic permutation specializes the minor to a strictly upper triangular matrix. -/
noncomputable section
open MeasureTheory Polynomial
namespace Ginibre

variable {n : ℕ}

def minorTest {R : Type} [CommRing R] (f : Fin (n+1) × Fin (n+1) → R) : R :=
  resultant (Matrix.of fun i j => f (i,j)).charpoly
    (Matrix.of fun i j : Fin n => f (i.succ,j.succ)).charpoly (n+1) n

theorem minorTest_map {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T)
    (f : Fin (n+1) × Fin (n+1) → R) :
    φ (minorTest f) = minorTest (φ ∘ f) := by
  unfold minorTest
  rw [← resultant_map_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map]
  rfl

theorem minor_measurable : Measurable (minorTest : Sample (n+1) → ℝ) := by
  let p := minorTest (n := n) (MvPolynomial.X :
    Fin (n+1) × Fin (n+1) → MvPolynomial (Fin (n+1) × Fin (n+1)) ℝ)
  have he : (fun y : Sample (n+1) => MvPolynomial.eval y p) = minorTest := by
    funext y
    unfold p
    rw [minorTest_map]
    simp [Function.comp_def]
  rw [← he]
  exact (MvPolynomial.continuous_eval p).measurable

theorem minor_slices (x : Sample (n+1)) (i : Fin (n+1) × Fin (n+1)) :
    ∃ p : ℝ[X], ∀ t, p.eval t = minorTest (Function.update x i t) := by
  let a : Fin (n+1) × Fin (n+1) → ℝ[X] := Function.update (C ∘ x) i X
  refine ⟨minorTest a, fun t => ?_⟩
  change evalRingHom t _ = _
  rw [minorTest_map]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [a]
  · simp [a, Function.update_of_ne hj]

theorem minor_witness (n : ℕ) : ∃ a : Sample (n+1), minorTest a ≠ 0 := by
  let A := (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).submatrix
    (finRotate (n+1)) (Equiv.refl _)
  let B := A.submatrix Fin.succ Fin.succ
  have hb (i j : Fin n) (hle : j ≤ i) : B i j = 0 := by
    apply Matrix.one_apply_ne
    change finRotate (n+1) i.succ ≠ j.succ
    intro he
    have hv := congrArg Fin.val he
    rw [coe_finRotate, Fin.val_succ, Fin.val_succ] at hv
    split at hv <;> omega
  have hB : B.charpoly = X^n := by
    rw [Matrix.charpoly_of_isUpperTriangular B (fun i j h => hb i j (le_of_lt h))]
    simp [fun i => hb i i le_rfl]
  have hA : A.charpoly.coeff 0 ≠ 0 := by
    have h : |A.det| = 1 := by rw [Matrix.abs_det_submatrix_equiv_equiv, Matrix.det_one, abs_one]
    intro hz
    rw [Matrix.det_eq_sign_charpoly_coeff, hz, mul_zero, abs_zero] at h
    exact zero_ne_one h
  refine ⟨fun ij => A ij.1 ij.2, ?_⟩
  change resultant A.charpoly B.charpoly (n+1) n ≠ 0
  rw [hB, resultant_X_pow_right _ _ _ (by simp)]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hA)

theorem minor_coprime (n : ℕ) : ∀ᵐ f ∂law (n+1),
    IsCoprime (realChar f) (realChar (n := n) (fun ij => f (ij.1.succ,ij.2.succ))) := by
  obtain ⟨a,ha⟩ := minor_witness n
  filter_upwards [ae_from_slices _ minor_measurable minor_slices a ha] with f hf
  unfold realChar
  rw [← isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _), isUnit_iff_ne_zero,
    Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, Fintype.card_fin]
  exact hf

end Ginibre
end

/-! The first-column area formula, indexed by real roots. -/
noncomputable section
open Set MeasureTheory Matrix Polynomial
open scoped ENNReal
namespace Ginibre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def lineMatrix (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (c : LineIndex ι → ℝ) :=
  fromBlocks (Matrix.of fun _ _ => c (.inl ())) W (graphV c) B

theorem lineMatrix_column (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (z : LineIndex ι → ℝ) :
    lineMatrix W B (graphColumn W B z) =
      graphBlock (scalar Unit (z (.inl ()))) (graphV z) W B := by
  rw [graphColumn_eq]
  ext i j
  cases i <;> cases j <;> rfl

theorem coprime_eval {p q : ℝ[X]} (h : IsCoprime p q) {x : ℝ} (hx : p.eval x = 0) :
    q.eval x ≠ 0 := by
  obtain ⟨a,b,he⟩ := h
  intro hq
  have := congrArg (eval x) he
  simp [hx,hq] at this

theorem line_inverse (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (c : LineIndex ι → ℝ)
    (hs : (lineMatrix W B c).charpoly.Separable)
    (hb : IsCoprime (lineMatrix W B c).charpoly B.charpoly)
    {x : ℝ} (hx : (lineMatrix W B c).charpoly.eval x = 0) :
    ∃! z : LineIndex ι → ℝ, z (.inl ()) = x ∧
      z ∈ regularSet (graphColumn W B) ∩ graphColumn W B ⁻¹' {c} := by
  obtain ⟨V,hV,hu⟩ := (graph_fiber (Matrix.of fun _ _ => c (.inl ())) W (graphV c) B x
    (coprime_eval hb hx)).mp hx
  let z : LineIndex ι → ℝ := Sum.elim (fun _ => x) (fun i => V i ())
  have he : graphColumn W B z = c := by
    rw [graphColumn_eq]
    change (fun i => graphBlock (scalar Unit x) V W B i (.inl ())) = c
    rw [hV]
    funext i
    cases i <;> rfl
  refine ⟨z,⟨rfl,?_,he⟩,?_⟩
  · change (fderiv ℝ (graphColumn W B) z).det ≠ 0
    rw [← (graph_derivative_eq W B z).2, ← lineMatrix_column, he]
    rw [show z (.inl ()) = x from rfl]
    exact coprime_eval (p := (lineMatrix W B c).charpoly)
      (q := (lineMatrix W B c).charpoly.derivative) hs hx
  · rintro y ⟨hy,_,(hc : graphColumn W B y = c)⟩
    have hv : graphV y = V := by
      apply hu
      rw [← hy, ← lineMatrix_column, hc]
      rfl
    funext i
    rcases i with i|i
    · cases i
      exact hy
    · exact congrArg (fun A : Matrix ι Unit ℝ => A i ()) hv

theorem fiber_roots (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) (c : LineIndex ι → ℝ)
    (hs : (lineMatrix W B c).charpoly.Separable)
    (hb : IsCoprime (lineMatrix W B c).charpoly B.charpoly)
    (g : (LineIndex ι → ℝ) → ℝ → ℝ≥0∞) :
    fiberMass (graphColumn W B) (fun z => g (graphColumn W B z) (z (.inl ())))
      (regularSet (graphColumn W B)) c =
      ∑ x ∈ (lineMatrix W B c).charpoly.roots.toFinset, g c x := by
  classical
  let S := regularSet (graphColumn W B) ∩ graphColumn W B ⁻¹' {c}
  let F := fun z : LineIndex ι → ℝ => z (.inl ())
  unfold fiberMass
  rw [← ENNReal.tsum_fiberwise _ F]
  have hroot (z : LineIndex ι → ℝ) (hz : z ∈ S) :
      (lineMatrix W B c).charpoly.eval (F z) = 0 := by
    rw [← (show graphColumn W B z = c from hz.2), lineMatrix_column]
    exact (graph_derivative_eq W B z).1
  rw [tsum_eq_sum (s := (lineMatrix W B c).charpoly.roots.toFinset)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic _).ne_zero,
      IsRoot.def] at hx
    obtain ⟨z,⟨hz,hc⟩,hu⟩ := line_inverse W B c hs hb hx
    rw [tsum_eq_single (⟨z,hz⟩ : ↥(F ⁻¹' {x}))]
    · exact (indicator_of_mem hc _).trans (by
        rw [hz, show graphColumn W B z = c from hc.2])
    · intro y hy
      exact indicator_of_notMem (fun h => hy (Subtype.ext (hu y ⟨y.property,h⟩))) _
  · intro x hx
    refine ENNReal.tsum_eq_zero.mpr fun y => indicator_of_notMem (fun h => hx ?_) _
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic _).ne_zero,
      IsRoot.def, ← (show F y = x from y.property)]
    exact hroot y h

theorem column_smooth (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ) :
    ContDiff ℝ 1 (graphColumn W B) := by
  let A := (graphLinear W B).toLin'.toContinuousLinearMap
  let P := (lowerProj ι).toLin'.toContinuousLinearMap
  change ContDiff ℝ 1 (fun z => A z + z (.inl ()) • P z)
  fun_prop

theorem column_area (W : Matrix Unit ι ℝ) (B : Matrix ι ι ℝ)
    (g : (LineIndex ι → ℝ) → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (h : ∀ᵐ c ∂volume, (lineMatrix W B c).charpoly.Separable ∧
        IsCoprime (lineMatrix W B c).charpoly B.charpoly) :
    (∫⁻ c, ∑ x ∈ (lineMatrix W B c).charpoly.roots.toFinset, g c x) =
      ∫⁻ z, ENNReal.ofReal |(B-graphV z * W).charpoly.eval (z (.inl ()))| *
        g (graphColumn W B z) (z (.inl ())) := by
  have hd := column_smooth W B
  have hm := hg.comp (hd.continuous.measurable.prodMk (measurable_pi_apply (.inl ())))
  have he := regular_area volume hd hm
  simp only [Function.comp_def, Function.uncurry_apply_pair, graphColumn_det] at he
  rw [← he]
  apply lintegral_congr_ae
  filter_upwards [h] with c hc
  exact (fiber_roots W B c hc.1 hc.2 g).symm

end Ginibre
end

/-! Evaluate the correction from a second, signed real Schur step. -/
noncomputable section
open MeasureTheory Real Set Finset
namespace Ginibre

theorem normalizer_gamma (k : ℕ) :
    normalizer k = 2 ^ (((k : ℝ)+1)/2) * (1/2) * Gamma (((k : ℝ)+1)/2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
    (show (-1 : ℝ) < k by linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num : (0 : ℝ) < 1/2)
  rw [neg_div, rpow_neg (by norm_num), ← inv_rpow (by norm_num : (0 : ℝ) ≤ 1/2),
    inv_div, div_one] at h
  simpa only [normalizer, radial, rpow_natCast, rpow_two] using h

theorem normalizer_pos (k : ℕ) : 0 < normalizer k := by
  rw [normalizer_gamma]
  have := Gamma_pos_of_pos (by positivity : 0 < ((k : ℝ)+1)/2)
  positivity

theorem normalizer_product (k : ℕ) :
    normalizer k * normalizer (k+1) = √(2*π) / 2 * k.factorial := by
  let a := ((k:ℝ)+1)/2
  rw [normalizer_gamma, normalizer_gamma, Nat.cast_succ,
    show ((k:ℝ)+1+1)/2 = a + 1/2 by unfold a; ring]
  change 2^a * _ * Gamma a * _ = _
  have h := Gamma_mul_Gamma_add_half a
  rw [show 2*a = (k:ℝ)+1 by unfold a; ring, Gamma_nat_eq_factorial] at h
  rw [show (2:ℝ)^a * (1/2) * Gamma a * (2^(a+1/2) * (1/2) * Gamma (a+1/2)) =
      2^a * 2^(a+1/2) * (Gamma a * Gamma (a+1/2)) / 4 by ring, h,
      ← rpow_add (by norm_num : (0:ℝ) < 2), mul_comm (k.factorial : ℝ),
      ← mul_assoc, ← mul_assoc, ← rpow_add (by norm_num : (0:ℝ) < 2),
      show a+(a+1/2)+(1-((k:ℝ)+1)) = 1+1/2 by unfold a; ring, rpow_add (by norm_num),
      rpow_one, ← sqrt_eq_rpow, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem trunc_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (truncExp (k+1)) (truncExp k t) t := by
  induction k with
  | zero =>
    rw [show truncExp 1 = fun _ => 1 by funext z; simp [truncExp]]
    simpa [truncExp] using (hasDerivAt_const t (1:ℝ))
  | succ k ih =>
    have he (j : ℕ) : truncExp (j+1) = fun x => truncExp j x + x^j/j.factorial := by
      funext x
      exact sum_range_succ _ _
    rw [he (k+1)]
    have hd := ih.add ((hasDerivAt_pow (k+1) t).div_const ((k+1).factorial : ℝ))
    convert! hd using 1
    rw [he k, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    have : (0:ℝ) < k+1 := by positivity
    field_simp

def tailKernel (k : ℕ) (x y : ℝ) :=
  exp (-(1/2)*y^2) * truncExp (k+1) (x*y)

def correction (k : ℕ) (x y : ℝ) := (y-x) * tailKernel k x y

theorem tail_deriv (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => -tailKernel k x t)
      (correction k x y + x^(k+1)/k.factorial * radial k y) y := by
  have he := (((hasDerivAt_id' y).pow 2).const_mul (-(1/2):ℝ)).exp
  have ht := (trunc_deriv k (x*y)).comp y ((hasDerivAt_id' y).const_mul x)
  convert! (he.mul ht).neg using 1
  simp only [correction, tailKernel, radial, truncExp, sum_range_succ, pow_succ, mul_pow,
    Nat.cast_ofNat, Nat.reduceSub, Function.comp_apply, Pi.pow_apply]
  ring

theorem kernel_integrable (k : ℕ) (x : ℝ) :
    Integrable (tailKernel k x) ∧ Integrable (correction k x) := by
  have h (d : ℕ) : Integrable (fun y => y^d * tailKernel k x y) := by
    have he : (fun y => y^d * tailKernel k x y) = fun y =>
        ∑ j ∈ range (k+1), (x^j/j.factorial) * radial (d+j) y := by
      funext y
      simp only [tailKernel, truncExp, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [radial, mul_pow, pow_add]
      ring
    rw [he]
    exact integrable_finsetSum _ fun j _ => (radial_integrable (d+j)).const_mul _
  have h0 : Integrable (tailKernel k x) := by simpa using h 0
  refine ⟨h0, ?_⟩
  change Integrable (fun y => (y-x)*tailKernel k x y)
  simpa only [sub_mul, pow_one, Pi.sub_def] using (h 1).sub (h0.const_mul x)

theorem correction_integral (k : ℕ) (x : ℝ) :
    (∫ y in Ioi x, correction k x y) =
    tailKernel k x x - x^(k+1)/k.factorial * (∫ y in Ioi x, radial k y) := by
  obtain ⟨hf,hg⟩ := kernel_integrable k x
  have hr := (radial_integrable k).const_mul (x^(k+1)/k.factorial)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := x) (fun y _ => tail_deriv k x y) (hg.add hr).integrableOn hf.neg.integrableOn
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
    (fun y _ => tail_deriv k x y) (hg.add hr).integrableOn ht
  rw [integral_add hg.integrableOn hr.integrableOn, integral_const_mul, zero_sub,
    neg_neg] at hi
  exact eq_sub_of_add_eq hi

end Ginibre
end

/-! Simplify the two real Schur terms at the positive threshold. -/
noncomputable section
open MeasureTheory Real Set
namespace Ginibre

theorem radial_complement (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioi x, radial k y) = normalizer k - (∫ y in Ioc 0 x, radial k y) := by
  rw [normalizer, ← Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (radial_integrable k).integrableOn (radial_integrable k).integrableOn]
  ring

theorem signed_density_eval (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    exp (-(1/2)*x^2) / normalizer (k+1) *
      (x^(k+1) + k.factorial / normalizer k * (∫ y in Ioi x, correction k x y)) =
    bothSigns (k+1) x := by
  have h := normalizer_pos k
  have h' := normalizer_pos (k+1)
  have hf : (0:ℝ) < k.factorial := by positivity
  have hg : (k.factorial:ℝ) / (normalizer k * normalizer (k+1)) = 2 / √(2*π) := by
    rw [normalizer_product]
    field_simp
  have he : exp (-(1/2)*x^2) * tailKernel k x x = mass (k+1) x := by
    rw [tailKernel, mass, ← mul_assoc, ← exp_add, ← sq]
    congr 2
    ring
  rw [correction_integral, radial_complement k hx, bothSigns, radialCDF,
    Nat.add_sub_cancel, radial, ← he]
  linear_combination (norm := (field_simp; ring)) (exp (-(1/2)*x^2) * tailKernel k x x) * hg

end Ginibre
end

/-! Sum the surviving permutation terms by their marked fixed points. -/
noncomputable section
open Finset Equiv
namespace Ginibre

variable {n : ℕ}

theorem fixing_card (s : Finset (Fin n)) :
    #(univ.filter fun σ : Perm (Fin n) => ∀ j ∈ s, σ j = j) = (n-s.card).factorial := by
  have hc : #(univ : Finset (Perm ↥(sᶜ : Finset (Fin n)))) = (n-s.card).factorial := by
    simp [Fintype.card_perm]
  rw [← hc]
  symm
  refine card_bij (fun σ _ => Perm.ofSubtype (p := (· ∈ sᶜ)) σ) ?_ ?_ ?_
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    exact Perm.ofSubtype_apply_of_not_mem _ (by simpa using hj)
  · exact fun _ _ _ _ h => Perm.ofSubtype_injective h
  · intro σ hσ
    have hs : σ.support ⊆ sᶜ := by
      intro j hj
      exact mem_compl.mpr fun h => (Perm.mem_support.mp hj) ((mem_filter.mp hσ).2 j h)
    let h := Perm.isInvariant_of_support_le hs
    exact ⟨σ.subtypePerm h,mem_univ _,(Perm.ofSubtype_eq_iff h).mpr ⟨hs,fun _ => rfl⟩⟩

theorem fixed_sum (s : Finset (Fin n)) (t : ℝ) :
    (∑ σ : Perm (Fin n), ∏ j ∈ s, if σ j = j then t else 0) =
      (n-s.card).factorial * t^s.card := by
  rw [← fixing_card s, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  split
  next h => rw [prod_ite_of_true h, prod_const]
  next h =>
    push Not at h
    obtain ⟨j,hj,h⟩ := h
    exact prod_eq_zero hj (if_neg h)

theorem fixed_moment (n : ℕ) (t : ℝ) :
    (∑ σ : Perm (Fin n), ∏ j, (1 + if σ j = j then t else 0)) =
      n.factorial * truncExp (n+1) t := by
  simp_rw [prod_one_add]
  rw [sum_comm]
  simp_rw [fixed_sum]
  rw [sum_powerset, card_univ, Fintype.card_fin, truncExp, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [sum_congr rfl (g := fun _ => ((n-j).factorial:ℝ)*t^j)
    (fun s hs => by rw [(mem_powersetCard.mp hs).2]),
    sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  have hc : (n.choose j:ℝ)*j.factorial*(n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  rw [← hc]
  have hn : (j.factorial:ℝ) ≠ 0 := by positivity
  field_simp

end Ginibre
end

/-! Real characteristic polynomial expectations under the product Gaussian law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Equiv Finset
namespace Ginibre

variable {n : ℕ}

theorem term_diagonal (x y : ℝ) (σ : Perm (Fin n)) :
    (∫ f, term x σ f * term y σ f ∂law n) =
      ∏ j, (1 + if σ j = j then x*y else 0) := by
  simp only [law, term, ← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun a t => factor x σ a t * factor y σ a t),
    Fintype.prod_prod_type_right]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_eq_single (σ j)]
  · by_cases h : σ j = j
    · simp only [factor, h, if_true]
      exact standard_cross x y
    · simp only [factor, h, if_true, if_false]
      simpa only [zero_mul, add_zero] using standard_cross 0 0
  · intro i _ hi
    simp [factor, Ne.symm hi]
  · simp

theorem term_off (x y : ℝ) {σ τ : Perm (Fin n)} (hne : σ ≠ τ) :
    (∫ f, term x σ f * term y τ f ∂law n) = 0 := by
  simp only [law, term, ← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun a t => factor x σ a t * factor y τ a t)]
  have : ∃ j, σ j ≠ τ j := by
    by_contra! h
    exact hne (Equiv.ext h)
  obtain ⟨j,hj⟩ := this
  by_cases hs : σ j = j
  · have ht : τ j ≠ j := fun h => hj (hs.trans h.symm)
    apply prod_eq_zero (mem_univ (τ j,j))
    simp only [factor, hj, ht, if_true, if_false, one_mul]
    exact standard_mean 0
  · apply prod_eq_zero (mem_univ (σ j,j))
    simp only [factor, Ne.symm hj, hs, if_true, if_false, mul_one]
    exact standard_mean 0

theorem realChar_int (n : ℕ) (x : ℝ) :
    Integrable (fun f => (realChar f).eval x) (law n) := by
  simp_rw [char_expansion]
  exact integrable_finsetSum _ fun σ _ => (term_int x σ).const_mul _

theorem realChar_mean (n : ℕ) (x : ℝ) :
    (∫ f, (realChar f).eval x ∂law n) = x^n := by
  simp_rw [char_expansion]
  rw [integral_finsetSum _ fun σ _ => (term_int x σ).const_mul (parity σ)]
  simp [integral_const_mul, term_mean, parity]

theorem parity_square (σ : Perm (Fin n)) : parity σ * parity σ = 1 := by
  unfold parity
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem realChar_cross (n : ℕ) (x y : ℝ) :
    (∫ f, (realChar f).eval x * (realChar f).eval y ∂law n) =
      n.factorial * truncExp (n+1) (x*y) := by
  simp_rw [char_expansion, sum_mul, mul_sum,
    mul_mul_mul_comm (parity _) (term _ _ _) (parity _) (term _ _ _)]
  rw [integral_finsetSum, ← fixed_moment]
  · refine sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum _ fun τ _ => (term_pair_int x y σ τ).const_mul (parity σ * parity τ),
      sum_eq_single σ]
    · rw [integral_const_mul, parity_square, one_mul, term_diagonal]
    · intro τ _ ht
      rw [integral_const_mul, term_off x y (Ne.symm ht), mul_zero]
    · simp
  · exact fun σ _ => integrable_finsetSum _ fun τ _ =>
      (term_pair_int x y σ τ).const_mul _

end Ginibre
end

/-! Two specializations of the real line change of variables suffice for the real identity. -/
noncomputable section
open MeasureTheory Polynomial Set Filter Real Topology OMA.S_mo_445195
namespace Ginibre

def absMean (k : ℕ) (x : ℝ) := ∫ f, |(realChar f).eval x| ∂law k

def signedTest (x : ℝ) {n : ℕ} (f : Sample n) :=
  (realChar f).eval x * crossings (realChar f) x

theorem signed_abs_ae (n : ℕ) (x : ℝ) :
    (fun f => signedTest x f) =ᵐ[law n]
      (fun f => ((realChar f).eval x - |(realChar f).eval x|)/2) := by
  filter_upwards [simple_spectrum n] with f hf
  unfold spectrumOf OMA.S_mo_445195.eigs at hf
  rw [Matrix.charpoly_map] at hf
  have hs : (realChar f).Separable := by
    rw [← separable_map (algebraMap ℝ ℂ)]
    apply (nodup_roots_iff_of_splits _ (IsAlgClosed.splits _)).mp hf
    exact Polynomial.map_ne_zero (Matrix.charpoly_monic _).ne_zero
  rw [signedTest, signed_abs (realChar f) (Matrix.charpoly_monic _) hs]
  ring

theorem signed_mean (n : ℕ) (x : ℝ) :
    (∫ f, signedTest x f ∂law n) = (x^n - absMean n x)/2 := by
  have hi := realChar_int n x
  rw [integral_congr_ae (signed_abs_ae n x), integral_div, integral_sub hi hi.abs,
    realChar_mean, absMean]

def UnsignedLine : Prop :=
  ∀ k : ℕ, ∀ M : ℝ, 1 ≤ M →
    meanCount (k+2) (realOut (k+2) M) =
      ∫ u in Ioi 0,
        let x := √(↑(k+2 : ℕ):ℝ)+M+u
        exp (-(1/2)*x^2) / normalizer (k+1) * absMean (k+1) x

def SignedLine : Prop :=
  ∀ k : ℕ, ∀ x : ℝ, 0 ≤ x →
    (∫ f, signedTest x f ∂law (k+1)) =
    (∫ y in Ioi x, (x-y) * exp (-(1/2)*y^2) *
      (∫ f, (realChar f).eval x * (realChar f).eval y ∂law k)) / (2*normalizer k)

theorem absMean_eval (h : SignedLine) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    absMean (k+1) x =
      x^(k+1) + k.factorial / normalizer k * (∫ y in Ioi x, correction k x y) := by
  have hs := h k x hx
  rw [signed_mean] at hs
  simp_rw [realChar_cross] at hs
  have he : (fun y => (x-y)*exp (-(1/2)*y^2) *
      (k.factorial * truncExp (k+1) (x*y))) =
      (fun y => -(k.factorial:ℝ) * correction k x y) := by
    funext y
    rw [correction, tailKernel]
    ring
  rw [he, integral_const_mul] at hs
  linear_combination (norm := (field_simp; ring)) -2 * hs

theorem real_identity_of_lines (hu : UnsignedLine) (hs : SignedLine) : RealIdentity := by
  intro n hn M hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hu k M hm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu'
  have : 0 < u := hu'
  have hx : 0 ≤ √(↑(k+2 : ℕ):ℝ)+M+u := by positivity
  dsimp only
  rw [absMean_eval hs k hx]
  exact signed_density_eval k hx

end Ginibre
end

/-! Product Gaussian density and the split into one column and all other entries. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Ginibre

variable {ι : Type} [Fintype ι]

def stdLaw (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

def stdDensity (v : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (v i))

theorem stdDensity_meas : Measurable (stdDensity (ι := ι)) :=
  (Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)).ennreal_ofReal

theorem stdDensity_pos (v : ι → ℝ) : 0 < stdDensity v :=
  ENNReal.ofReal_pos.mpr (Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem stdLaw_eq (ι : Type) [Fintype ι] :
    stdLaw ι = volume.withDensity stdDensity := by
  apply Measure.pi_eq
  intro s hs
  let μ := fun i => (volume : Measure ℝ).restrict (s i)
  have hi := Integrable.fintype_prod (μ := μ) (f := fun _ => gaussianPDFReal 0 1)
    (fun _ => (integrable_gaussianPDFReal _ _).restrict)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ v, stdDensity v ∂(Measure.pi (fun _ => (volume : Measure ℝ))).restrict
      (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  unfold stdDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (fun _ : ι => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

theorem stdLaw_dom (ι : Type) [Fintype ι] : volume ≪ stdLaw ι := by
  rw [stdLaw_eq]
  exact withDensity_absolutelyContinuous' stdDensity_meas.aemeasurable
    (ae_of_all _ fun v => (stdDensity_pos v).ne')

variable {κ τ : Type} [Fintype κ] [Fintype τ]

def mergeCoords (e : ι ⊕ κ ≃ τ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)

omit [Fintype ι] [Fintype κ] [Fintype τ] in
theorem mergeCoords_apply (e : ι ⊕ κ ≃ τ) (u : ι → ℝ) (v : κ → ℝ) (i : ι ⊕ κ) :
    mergeCoords e (u,v) (e i) = Sum.elim u v i := by
  simp only [mergeCoords, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  cases i <;> rfl

theorem mergeCoords_law (e : ι ⊕ κ ≃ τ) :
    MeasurePreserving (mergeCoords e) ((stdLaw ι).prod (stdLaw κ)) (stdLaw τ) :=
  (measurePreserving_piCongrLeft (fun _ : τ => gaussianReal 0 1) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ => gaussianReal 0 1))

theorem mergeCoords_slice (e : ι ⊕ κ ≃ τ) (F : (τ → ℝ) → ℝ≥0∞)
    (hF : AEMeasurable F (stdLaw τ)) :
    (∫⁻ f, F f ∂stdLaw τ) =
      ∫⁻ v, ∫⁻ u, stdDensity u * F (mergeCoords e (u,v)) ∂volume ∂stdLaw κ := by
  have : IsProbabilityMeasure (stdLaw κ) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw ι) := by unfold stdLaw; infer_instance
  have he := mergeCoords_law e
  rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod_symm (fun a => F (mergeCoords e a)) ((he.aemeasurable_comp_iff (MeasurableEquiv.measurableEmbedding _)).mpr hF)]
  apply lintegral_congr
  intro v
  rw [stdLaw_eq, lintegral_withDensity_eq_lintegral_mul_non_measurable _ stdDensity_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

end Ginibre
end

/-! The real marked-root integral before the orthogonal change of frame. -/
noncomputable section
open MeasureTheory Polynomial Matrix Filter
open scoped ENNReal
namespace Ginibre

abbrev Axis (k : ℕ) := LineIndex (Fin k)
abbrev Free (k : ℕ) := Axis k × Fin k

def lineIndexEquiv (k : ℕ) : Axis k ≃ Fin (k+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩|i) <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

def entryEquiv (k : ℕ) : Axis k ⊕ Free k ≃ Fin (k+1) × Fin (k+1) where
  toFun := Sum.elim (fun i => (lineIndexEquiv k i,0))
    (fun p => (lineIndexEquiv k p.1,p.2.succ))
  invFun p := Fin.cases (.inl ((lineIndexEquiv k).symm p.1))
    (fun j => .inr ((lineIndexEquiv k).symm p.1,j)) p.2
  left_inv := by rintro (i|⟨i,j⟩) <;> simp
  right_inv := by rintro ⟨i,j⟩; cases j using Fin.cases <;> simp

variable {k : ℕ}

def topRow (Y : Free k → ℝ) : Matrix Unit (Fin k) ℝ :=
  Matrix.of fun _ j => Y (.inl (),j)

def lowerSquare (Y : Free k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => Y (.inr i,j)

theorem merge_char (Y : Free k → ℝ) (c : Axis k → ℝ) :
    realChar (mergeCoords (entryEquiv k) (c,Y)) =
      (lineMatrix (topRow Y) (lowerSquare Y) c).charpoly := by
  unfold realChar
  rw [← charpoly_reindex (lineIndexEquiv k).symm]
  congr 1
  ext i j
  rcases j with ⟨⟩ | j
  · change mergeCoords (entryEquiv k) (c,Y) (entryEquiv k (.inl i)) = _
    rw [mergeCoords_apply]
    cases i <;> rfl
  · change mergeCoords (entryEquiv k) (c,Y) (entryEquiv k (.inr (i,j))) = _
    rw [mergeCoords_apply]
    cases i <;> rfl

theorem merge_regular (k : ℕ) :
    ∀ᵐ Y ∂stdLaw (Free k), ∀ᵐ c ∂volume,
      (lineMatrix (topRow Y) (lowerSquare Y) c).charpoly.Separable ∧
      IsCoprime (lineMatrix (topRow Y) (lowerSquare Y) c).charpoly
        (lowerSquare Y).charpoly := by
  have : IsProbabilityMeasure (stdLaw (Free k)) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (Axis k)) := by unfold stdLaw; infer_instance
  have he := (mergeCoords_law (entryEquiv k)).comp
    (Measure.measurePreserving_swap (μ := stdLaw (Free k)) (ν := stdLaw (Axis k)))
  have h := (simple_spectrum (k+1)).and (minor_coprime k)
  have hh := he.quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with Y hy
  apply Eventually.filter_mono (stdLaw_dom _).ae_le
  filter_upwards [hy] with c hc
  let f := mergeCoords (entryEquiv k) (c,Y)
  have hm : (fun ij : Fin k × Fin k => f (ij.1.succ,ij.2.succ)) =
      fun ij => Y (.inr ij.1,ij.2) := by
    funext ij
    exact mergeCoords_apply (entryEquiv k) c Y (.inr (.inr ij.1,ij.2))
  rw [← merge_char]
  obtain ⟨hs,hb⟩ := hc
  change (spectrumOf f).Nodup at hs
  change IsCoprime (realChar f) (realChar (n := k) (fun ij => f (ij.1.succ,ij.2.succ))) at hb
  rw [hm] at hb
  refine ⟨?_,hb⟩
  unfold spectrumOf OMA.S_mo_445195.eigs at hs
  rw [Matrix.charpoly_map] at hs
  rw [← separable_map (algebraMap ℝ ℂ)]
  apply (nodup_roots_iff_of_splits _ (IsAlgClosed.splits _)).mp hs
  exact Polynomial.map_ne_zero (Matrix.charpoly_monic _).ne_zero

def markedColumn (Y : Free k → ℝ) := graphColumn (topRow Y) (lowerSquare Y)

theorem gaussian_graph (g : Sample (k+1) → ℝ → ℝ≥0∞)
    (hg : Measurable (Function.uncurry g))
    (hs : AEMeasurable (fun f => ∑ x ∈ (realChar f).roots.toFinset, g f x) (law (k+1))) :
    (∫⁻ f, ∑ x ∈ (realChar f).roots.toFinset, g f x ∂law (k+1)) =
      ∫⁻ Y, ∫⁻ z, ENNReal.ofReal
        |(lowerSquare Y - graphV z * topRow Y).charpoly.eval (z (.inl ()))| *
        (stdDensity (markedColumn Y z) *
        g (mergeCoords (entryEquiv k) (markedColumn Y z,Y)) (z (.inl ()))) ∂volume
        ∂stdLaw (Free k) := by
  refine (mergeCoords_slice (entryEquiv k) (fun f => ∑ x ∈ (realChar f).roots.toFinset, g f x) hs).trans ?_
  apply lintegral_congr_ae
  filter_upwards [merge_regular k] with Y hY
  simp_rw [merge_char, Finset.mul_sum]
  apply column_area (topRow Y) (lowerSquare Y)
    (fun c x => stdDensity c * g (mergeCoords (entryEquiv k) (c,Y)) x) _ hY
  exact (stdDensity_meas.comp measurable_fst).mul (hg.comp
    (((mergeCoords (entryEquiv k)).measurable.comp
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))

end Ginibre
end

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
namespace Ginibre

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}

def Moments (μ : Measure Ω) (f : Ω → ℂ) := ∀ n : ℕ, MemLp f (2^n) μ

theorem Moments.int (h : Moments μ f) : Integrable f μ := by
  simpa [memLp_one_iff_integrable] using h 0

theorem Moments.const [IsFiniteMeasure μ] (x : ℂ) : Moments μ (fun _ => x) :=
  fun _ => memLp_const _

theorem Moments.add (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun x => f x + g x) := fun n => (hf n).add (hg n)

theorem Moments.sub (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun x => f x - g x) := fun n => (hf n).sub (hg n)

theorem Moments.mul (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun x => f x * g x) := by
  intro n
  have ht : ENNReal.HolderTriple (2^(n+1)) (2^(n+1)) (2^n) := by
    constructor
    rw [← two_mul, pow_succ', ENNReal.mul_inv (.inl (by norm_num)) (.inl (by simp)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  exact (hg (n+1)).mul (hf (n+1))

theorem Moments.sum {ι : Type} [Fintype ι] {F : Ω → ι → ℂ}
    (h : ∀ i, Moments μ (fun x => F x i)) : Moments μ (fun x => ∑ i, F x i) :=
  fun n => memLp_finsetSum _ (f := fun i x => F x i) fun i _ => h i n

theorem Moments.prod [IsFiniteMeasure μ] {ι : Type} {F : Ω → ι → ℂ}
    (s : Finset ι) (h : ∀ i, Moments μ (fun x => F x i)) :
    Moments μ (fun x => ∏ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Moments.const (μ := μ) 1)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem Moments.det [IsFiniteMeasure μ] {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Ω → Matrix ι ι ℂ} (h : ∀ i j, Moments μ (fun x => A x i j)) :
    Moments μ (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  apply Moments.sum
  intro σ
  apply (Moments.const _).mul
  apply Moments.prod
  exact fun _ => h _ _

theorem Moments.real : Moments standard (fun x => (x : ℂ)) := by
  intro n
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) (2^n) (by finiteness)).ofReal

theorem Moments.entry {ι : Type} [Fintype ι] (i : ι) :
    Moments (stdLaw ι) (fun x => (x i : ℂ)) := fun n =>
  (Moments.real n).comp_measurePreserving (measurePreserving_eval (fun _ : ι => standard) i)

end Ginibre
end

/-! Continue a bilinear moment from real arguments by finite interpolation. -/
noncomputable section
open MeasureTheory Polynomial Finset
namespace Ginibre

def cardinalValue (n j : ℕ) (z : ℂ) :=
  (Lagrange.basis (range (n+1)) (fun i : ℕ => (i:ℂ)) j).eval z

theorem interpolate_eval {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (z : ℂ) :
    (∑ j ∈ range (n+1), p.eval (j:ℂ) * cardinalValue n j z) = p.eval z := by
  have hd : p.degree < ↑(range (n+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hv : Set.InjOn (fun i : ℕ => (i:ℂ)) (range (n+1)) :=
    (Nat.cast_injective (R := ℂ)).injOn
  have he := congrArg (eval z) (Lagrange.eq_interpolate hv hd)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    cardinalValue] using he.symm

theorem interpolate_exp (n : ℕ) (z w : ℂ) :
    (∑ j ∈ range (n+1), cexpSum (n+1) (j*w) * cardinalValue n j z) =
      cexpSum (n+1) (z*w) := by
  simp only [cexpSum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hp := interpolate_eval (p := X^i) (n := n)
    (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hi)) z
  simp only [eval_pow, eval_X] at hp
  rw [mul_pow, ← hp, sum_mul, Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

theorem lift_moment {n : ℕ} (P : Sample n → ℂ[X]) (hd : ∀ f, (P f).natDegree ≤ n)
    (g : Sample n → ℂ) (w : ℂ)
    (h : ∀ j : ℕ, Integrable (fun f => (P f).eval (j:ℂ) * g f) (law n) ∧
      (∫ f, (P f).eval (j:ℂ) * g f ∂law n) = n.factorial * cexpSum (n+1) (j*w))
    (z : ℂ) :
    Integrable (fun f => (P f).eval z * g f) (law n) ∧
      (∫ f, (P f).eval z * g f ∂law n) = n.factorial * cexpSum (n+1) (z*w) := by
  have he : (fun f => (P f).eval z * g f) = fun f =>
      ∑ j ∈ range (n+1), ((P f).eval (j:ℂ) * g f) * cardinalValue n j z := by
    funext f
    rw [← interpolate_eval (hd f) z, sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [he]
  have hi := fun j (_ : j ∈ range (n+1)) => (h j).1.mul_const (cardinalValue n j z)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, ← interpolate_exp n z w, mul_sum]
  exact sum_congr rfl fun j _ => by rw [integral_mul_const, (h j).2, mul_assoc]

end Ginibre
end

/-! The transverse determinant averaged over a smaller Gaussian matrix. -/
noncomputable section
open MeasureTheory Polynomial ComplexConjugate Finset
namespace Ginibre

def complexChar {n : ℕ} (f : Sample n) := (realChar f).map (algebraMap ℝ ℂ)

theorem complexChar_deg {n : ℕ} (f : Sample n) : (complexChar f).natDegree ≤ n := by
  unfold complexChar
  exact natDegree_map_le.trans (by simp [realChar])

theorem complexChar_nat {n : ℕ} (f : Sample n) (i : ℕ) :
    (complexChar f).eval (i:ℂ) = (((realChar f).eval (i:ℝ) : ℝ) : ℂ) := by
  simpa only [map_natCast] using!
    (eval_map_apply (p := realChar f) (f := algebraMap ℝ ℂ) (i:ℝ))

theorem realChar_cross_int (n : ℕ) (x y : ℝ) :
    Integrable (fun f => (realChar f).eval x * (realChar f).eval y) (law n) := by
  simp_rw [char_expansion, sum_mul, mul_sum,
    mul_mul_mul_comm (parity _) (term _ _ _) (parity _) (term _ _ _)]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    (term_pair_int x y σ τ).const_mul _

theorem complexChar_cross (n : ℕ) (z w : ℂ) :
    (∫ f, (complexChar f).eval z * (complexChar f).eval w ∂law n) =
      n.factorial * cexpSum (n+1) (z*w) := by
  refine (lift_moment complexChar complexChar_deg (fun f => (complexChar f).eval w) w ?_ z).2
  intro i
  simp_rw [mul_comm ((complexChar _).eval (i:ℂ)), mul_comm (i:ℂ) w]
  refine lift_moment complexChar complexChar_deg (fun f => (complexChar f).eval (i:ℂ)) i ?_ w
  intro j
  simp_rw [complexChar_nat, ← Complex.ofReal_mul]
  refine ⟨(realChar_cross_int n j i).ofReal, ?_⟩
  rw [integral_complex_ofReal, realChar_cross]
  simp [truncExp, cexpSum]

theorem plane_moment (n : ℕ) (z : ℂ) :
    (∫ f, ‖(complexChar f).eval z‖^2 ∂law n) =
      n.factorial * truncExp (n+1) (‖z‖^2) := by
  have hc (f : Sample n) :
      (complexChar f).eval (conj z) = conj ((complexChar f).eval z) := by
    have h : (complexChar f).map (starRingEnd ℂ) = complexChar f := by
      rw [complexChar, Polynomial.map_map]
      congr 1
      ext
      simp
    rw [← eval_map_apply, h]
  have he := complexChar_cross n z (conj z)
  simp_rw [hc, Complex.mul_conj, ← Complex.sq_norm, cexpSum_real] at he
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact he

end Ginibre
end

/-! An alternative to a full joint density. Only one and two marked planes are needed. -/
noncomputable section
open MeasureTheory Filter Real Topology ComplexConjugate OMA.S_mo_445195
namespace Ginibre

def planeWeight (z : ℂ) := weight z.im * exp (-(‖z‖^2))

def OnePlane : Prop :=
  ∀ k : ℕ, ∀ M : ℝ, 1 ≤ M →
    meanCount (k+2) (window (k+2) M) =
      ∫ z in window (k+2) M, planeWeight z / k.factorial *
        (∫ f, ‖(complexChar f).eval z‖^2 ∂law k)

theorem first_of_plane (h : OnePlane) : FirstIdentity := by
  intro n hn M hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [h k M hm]
  apply setIntegral_congr_fun (window_compact _ _).measurableSet
  intro z _
  dsimp only
  rw [plane_moment, planeWeight, rho, mass, show k+2-1 = k+1 by omega]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

def mixedMoment (k : ℕ) (z w : ℂ) :=
  (‖z-w‖^2 * ‖z-conj w‖^2) *
    (∫ f, ‖(complexChar f).eval z * (complexChar f).eval w‖^2 ∂law k) /
      ((k.factorial:ℝ)*(k+2).factorial)

def TwoPlanes : Prop :=
  ∀ k : ℕ, ∀ M : ℝ, 1 ≤ M →
    (∫ f, (count (window (k+4) M) f)^2 ∂law (k+4)) - meanCount (k+4) (window (k+4) M) =
      ∫ p : ℂ × ℂ in window (k+4) M ×ˢ window (k+4) M,
        planeWeight p.1 * planeWeight p.2 * mixedMoment k p.1 p.2

def FourthMoment : Prop :=
  ∀ k : ℕ, ∀ z w : ℂ, 0 < z.im → 0 < w.im →
    pfFour (preKernel (k+3)) z (conj z) w (conj w) =
      (conj z - z) * (conj w - w) * (mixedMoment k z w : ℂ)

theorem remove_pair_weight {z : ℂ} (hz : 0 < z.im) :
    pairWeight z * (conj z - z) = (planeWeight z : ℂ) := by
  have hn : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [pairWeight, ← neg_sub z, Complex.sub_conj, planeWeight]
  push_cast
  field_simp
  linear_combination -(weight z.im : ℂ) * Complex.I_sq

theorem mixed_density (h : FourthMoment) (k : ℕ) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) :
    planeWeight z * planeWeight w * mixedMoment k z w = rhoPair (k+3) z w := by
  apply Complex.ofReal_injective
  rw [← pair_two _ hz hw, h k z w hz hw, Complex.ofReal_mul, Complex.ofReal_mul,
    ← remove_pair_weight hz, ← remove_pair_weight hw]
  ring

theorem hit_of_planes (h : OnePlane) (h2 : TwoPlanes) (hf : FourthMoment) :
    ComplexAnnulusHit := by
  intro M hm
  have ht : Tendsto (fun n : ℕ => √(√n)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := ENNReal.tendsto_ofReal
    (tendsto_const_nhds (x := 2 / floorDensity M + 1) |>.div_atTop ht)
  rw [ENNReal.ofReal_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn' : 2 ≤ n := by omega
  have hc := window_compact n M
  apply window_bound hn' hm
  refine ⟨count_square n hc.isClosed, ?_, ?_, first_of_plane h n hn' M hm, ?_⟩
  · exact ContinuousOn.integrableOn_compact hc fun _ hz =>
      (rho_cont _ (window_im hm hz)).continuousWithinAt
  · exact ContinuousOn.integrableOn_compact (hc.prod hc) fun p hp =>
      (rhoPair_cont _ (p := p) (window_im hm hp.1) (window_im hm hp.2)).continuousWithinAt
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [h2 k M hm, show k+4-1 = k+3 by omega]
    apply setIntegral_congr_fun (hc.prod hc).measurableSet
    exact fun p hp => mixed_density hf k (window_im hm hp.1) (window_im hm hp.2)

theorem of_marked_blocks (hu : UnsignedLine) (hs : SignedLine)
    (h : OnePlane) (h2 : TwoPlanes) (hf : FourthMoment) : Tendsto p atTop (𝓝 0) := by
  apply of_real_tail_and_complex_hit _ (hit_of_planes h h2 hf)
  apply real_edge_tail
  apply real_density_bound
  intro n hn M hm
  have := law_prob n
  exact ⟨(count_square n (realOut_closed n M)).integrable (by norm_num),
    real_identity_of_lines hu hs n hn M hm⟩

end Ginibre
end

/-! Mark a plane using the count and one characteristic value as observables. -/
noncomputable section
open MeasureTheory Filter Topology ComplexConjugate OMA.S_mo_445195
namespace Ginibre

def PlaneTransfer : Prop :=
  ∀ (k n : ℕ) (M : ℝ), 1 ≤ M → ∀ (t : ℂ) (a b d : ℝ),
    (∫ f, count (window n M) f *
      (a + b * count (window n M) f + d * ‖(complexChar f).eval t‖^2) ∂law (k+2)) =
    ∫ z in window n M, planeWeight z / k.factorial *
      (∫ f, ‖(complexChar f).eval z‖^2 *
        (a + b * (1 + count (window n M) f) +
         d * ‖(t-z)*(t-conj z)*(complexChar f).eval t‖^2) ∂law k)

theorem one_plane_transfer (h : PlaneTransfer) : OnePlane := by
  intro k M hm
  simpa [meanCount] using h k (k+2) M hm 0 1 0 0

theorem residual_transfer (h : PlaneTransfer) (k n : ℕ) {M : ℝ} (hm : 1 ≤ M) (z : ℂ) :
    planeWeight z / (k+2).factorial *
      (∫ f, ‖(complexChar f).eval z‖^2 * count (window n M) f ∂law (k+2)) =
      ∫ w in window n M, planeWeight z * planeWeight w * mixedMoment k z w := by
  have ht := h k n M hm z 0 0 1
  simp only [zero_mul, add_zero, zero_add, one_mul] at ht
  simp_rw [mul_comm (‖(complexChar _).eval z‖^2) (count _ _)]
  rw [ht, ← integral_const_mul]
  apply setIntegral_congr_fun (window_compact _ _).measurableSet
  intro w _
  have he (f : Sample k) :
      ‖(complexChar f).eval w‖^2 * ‖(z-w)*(z-conj w)*(complexChar f).eval z‖^2 =
        (‖z-w‖^2 * ‖z-conj w‖^2) * ‖(complexChar f).eval z * (complexChar f).eval w‖^2 := by
    simp only [norm_mul, mul_pow]
    ring
  simp_rw [he]
  rw [integral_const_mul, mixedMoment]
  ring

theorem two_plane_transfer (h : PlaneTransfer) (hf : FourthMoment) : TwoPlanes := by
  intro k M hm
  let S := window (k+4) M
  have hc : IsCompact S := window_compact _ _
  let G := fun p : ℂ × ℂ => planeWeight p.1 * planeWeight p.2 * mixedMoment k p.1 p.2
  have hi : Integrable G ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (hc.prod hc)
    apply ContinuousOn.congr (f := fun p : ℂ × ℂ => rhoPair (k+3) p.1 p.2)
    · exact fun p hp => (rhoPair_cont _ (p := p) (window_im hm hp.1)
        (window_im hm hp.2)).continuousWithinAt
    · exact fun _ hp => mixed_density hf k (window_im hm hp.1) (window_im hm hp.2)
  have ht := h (k+2) (k+4) M hm 0 (-1) 1 0
  simp only [zero_mul, one_mul, add_zero, neg_add_cancel_left] at ht
  have he (x : ℝ) : x * (-1 + x) = x^2 - x := by ring
  simp_rw [he, residual_transfer h k (k+4) hm] at ht
  have := law_prob (k+4)
  have hl := count_square (k+4) hc.isClosed
  rw [integral_sub hl.integrable_sq (hl.integrable (by norm_num))] at ht
  change _ = ∫ p in S ×ˢ S, G p
  have heq := integral_prod G hi
  rw [Measure.prod_restrict] at heq
  exact ht.trans heq.symm

theorem of_plane_transfer (hu : UnsignedLine) (hs : SignedLine) (h : PlaneTransfer)
    (hf : FourthMoment) : Tendsto p atTop (𝓝 0) :=
  of_marked_blocks hu hs (one_plane_transfer h) (two_plane_transfer h hf) hf

end Ginibre
end

/-! An explicit solution of the symmetric four determinant recurrence. -/
noncomputable section
open Finset
namespace Ginibre.Four

def g (r : ℂ) (n : ℕ) := r^n / n.factorial

theorem gs (r : ℂ) (n : ℕ) : ((n:ℂ)+1) * g r (n+1) = r * g r n := by
  rw [g, g, pow_succ, Nat.factorial_succ]
  push_cast
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

def D (r t : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => t+r
  | n+2 => t * D r t (n+1) - r * D r t n + g r (n+2) - (n+1:ℂ)*g r (n+1)

def B (r t : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (n+1:ℂ)*B r t n + D r t (n+1)

def edge (p q : ℂ) (n : ℕ) :=
  p^n * cexpSum (n+1) q + q^n * cexpSum n p

theorem edge_succ (p q : ℂ) (n : ℕ) :
    edge p q (n+1) = p * (p^n * cexpSum (n+1) q) +
      q * (q^n * cexpSum n p) + g (p*q) (n+1) + q*g (p*q) n := by
  simp only [edge, g, cexpSum, mul_pow]
  rw [sum_range_succ _ (n+1), sum_range_succ (fun j => p^j / (j.factorial : ℂ)) n]
  rw [pow_succ, pow_succ]
  ring

theorem D_eq (p q : ℂ) (n : ℕ) : D (p*q) (p+q) n = edge p q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [D,edge,cexpSum]
  | one => norm_num [D,edge,cexpSum,sum_range_succ]; ring
  | more n ha hb =>
    rw [D, ha, hb, edge_succ p q (n+1), edge_succ p q n, gs, edge]
    simp only [cexpSum, g, mul_pow]
    rw [sum_range_succ _ (n+1), sum_range_succ (fun j => p^j / (j.factorial : ℂ)) n,
      pow_succ p n, pow_succ q n]
    ring

theorem B_eq (p q : ℂ) (n : ℕ) :
    B (p*q) (p+q) n = n.factorial * cexpSum (n+1) p * cexpSum (n+1) q := by
  induction n with
  | zero => simp [B, cexpSum]
  | succ n ih =>
    rw [B, ih, D_eq, edge, Nat.factorial_succ]
    simp only [cexpSum, Nat.cast_mul, Nat.cast_succ]
    rw [sum_range_succ _ (n+1), sum_range_succ (fun j => p^j / (j.factorial : ℂ)) (n+1)]
    rw [Nat.factorial_succ]
    push_cast
    have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring

def alt (t u v : ℂ) (P : ℂ → ℂ) :=
  (u-v)*P t + (v-t)*P u + (t-u)*P v

def row (t u v : ℂ) (P : ℂ → ℂ) :=
  (u-v)*P t + (v-t)*(P u-P t)/(u-t) + (t-u)*(P v-P t)/(v-t)

structure Apart (t u v : ℂ) : Prop where
  tu : t ≠ u
  uv : u ≠ v
  vt : v ≠ t

variable {t u v : ℂ}

theorem Apart.rot (a : Apart t u v) : Apart u v t := ⟨a.uv,a.vt,a.tu⟩

theorem alt_rot (P : ℂ → ℂ) : alt u v t P = alt t u v P := by unfold alt; ring

theorem row_sum (a : Apart t u v) (P : ℂ → ℂ) :
    row t u v P + row u v t P + row v t u P = alt t u v P := by
  have h := sub_ne_zero.mpr a.tu
  have j := sub_ne_zero.mpr a.uv
  have k := sub_ne_zero.mpr a.vt
  unfold row alt
  rw [← neg_sub t u, ← neg_sub u v, ← neg_sub v t]
  field_simp
  ring

theorem row_weight (a : Apart t u v) (P : ℂ → ℂ) :
    row t u v (fun x => x*P x) = t*row t u v P + alt t u v P - (u-v)*P t := by
  have h := sub_ne_zero.mpr a.tu.symm
  have j := sub_ne_zero.mpr a.vt
  unfold row alt
  field_simp
  ring

theorem row_affine (P Q : ℂ → ℂ) (b c : ℂ) :
    row t u v (fun x => P x + b*Q x + c) =
    row t u v P + b*row t u v Q + (u-v)*c := by
  unfold row
  ring

def bp (r : ℂ) (n : ℕ) (x : ℂ) := B r x (n+2)
def dp (r : ℂ) (n : ℕ) (x : ℂ) := D r x (n+2)

theorem bp_succ (r : ℂ) (n : ℕ) :
    bp r (n+1) = fun x => dp r (n+1) x + (n+3:ℂ)*bp r n x + 0 := by
  funext x
  unfold bp dp
  rw [B]
  push_cast
  ring

theorem dp_succ (r : ℂ) (n : ℕ) :
    dp r (n+2) = fun x => x * dp r (n+1) x + (-r)*dp r n x +
      (g r (n+4) - (n+3:ℂ)*g r (n+3)) := by
  funext x
  unfold dp
  rw [D]
  push_cast
  ring

structure Cell where
  w : ℂ
  k : ℂ
  h : ℂ

def Cell.shift (q : Cell) (r s m f : ℂ) : Cell :=
  ⟨s*f+(s*(q.w+q.h)-r*q.k), 2*f+(q.w+2*q.h), f+(q.w+(m+2)*q.h)⟩

def Cell.scale (q : Cell) (a : ℂ) : Cell := ⟨a*q.w,a*q.k,a*q.h⟩

def cert (r s m f x y z d l e : ℂ) : Cell :=
  ⟨(m*s-2*r)*x+s*y-s*l+r*d+m*e, (2*m-s)*x+2*y-l-e,
   (m*(m+1-s)+r)*x-m*f+(m+1)*y-r*z-l-m*e⟩

set_option maxHeartbeats 800000 in
theorem cert_step (r s m f x y z d l e L h : ℂ) (hh : (m+1)*h = r*e) :
    (cert r s m f x y z d l e).shift r s m (m*f+L) =
      cert r s (m+1) (m*f+L) (y+m*x)
        (s*y+L-l-r*z+(h-m*e)) y l (s*l-r*d+(h-m*e)) h := by
  simp only [cert,Cell.shift, Cell.mk.injEq]
  constructor
  · linear_combination -hh
  constructor
  · ring
  · ring

def value (r t u v : ℂ) (n : ℕ) := alt t u v (bp r n)

def cell (r t u v : ℂ) (n : ℕ) :=
  cert r t (n+3) (value r t u v n) (row t u v (bp r n))
    (row t u v (dp r (n+1))) (row t u v (dp r n))
    ((u-v)*dp r n t) ((u-v)*dp r (n+1) t) ((u-v)*g r (n+3))

theorem value_step (r t u v : ℂ) (n : ℕ) :
    value r t u v (n+1) = (n+3:ℂ)*value r t u v n + alt t u v (dp r (n+1)) := by
  unfold value
  rw [bp_succ]
  unfold alt
  ring

theorem cell_step (a : Apart t u v) (r : ℂ) (n : ℕ) :
    (cell r t u v n).shift r t (n+3) (value r t u v (n+1)) = cell r t u v (n+1) := by
  have hh : ((n:ℂ)+3+1)*((u-v)*g r (n+4)) = r*((u-v)*g r (n+3)) := by
    have h := gs r (n+3)
    push_cast at h
    linear_combination (u-v)*h
  unfold cell
  rw [value_step, cert_step _ _ _ _ _ _ _ _ _ _ _ _ hh, bp_succ, dp_succ, row_affine,
    row_affine (fun x => x * dp r (n+1) x), row_weight a]
  push_cast
  congr 1 <;> ring

end Ginibre.Four
end

noncomputable section
namespace Ginibre.Four

variable {t u v : ℂ}

def vand (t u v : ℂ) := (t-u)*(t-v)*(u-v)

theorem row_poly (a : Apart t u v) (A B C E : ℂ) :
    row t u v (fun x => A*x^3+B*x^2+C*x+E) =
    (u-v)*(A*t^3+B*t^2+C*t+E-(3*A*t^2+2*B*t+C))+A*vand t u v := by
  have h := sub_ne_zero.mpr a.tu.symm
  have j := sub_ne_zero.mpr a.vt
  unfold row vand
  field_simp
  ring

theorem bp_zero (r : ℂ) :
    bp r 0 = fun x => 0*x^3+1*x^2+(r+2)*x+(2+r^2/2) := by
  funext x
  norm_num [bp,B,D,g,Nat.factorial]
  ring

theorem dp_zero (r : ℂ) :
    dp r 0 = fun x => 0*x^3+1*x^2+r*x+(-2*r+r^2/2) := by
  funext x
  norm_num [dp,D,g,Nat.factorial]
  ring

theorem dp_one (r : ℂ) :
    dp r 1 = fun x => 1*x^3+r*x^2+(-3*r+r^2/2)*x+(-2*r^2+r^3/6) := by
  funext x
  norm_num [dp,D,g,Nat.factorial]
  ring

theorem value_zero (r t u v : ℂ) : value r t u v 0 = vand t u v := by
  rw [value, bp_zero]
  unfold alt vand
  ring

def seed (s : ℂ) : Cell := ⟨s,2,1⟩

set_option maxHeartbeats 800000 in
theorem cell_zero (a : Apart t u v) (r : ℂ) :
    cell r t u v 0 = (seed t).scale (vand t u v) := by
  rw [cell,value_zero,bp_zero,dp_zero,show 0+1 = 1 by rfl,dp_one,
    row_poly a, row_poly a, row_poly a]
  norm_num [cert,seed,Cell.scale, g,Nat.factorial]
  constructor
  · ring
  constructor <;> ring

def Cell.total (q : Cell) := q.w + q.h

theorem weighted_sum (a : Apart t u v) (P : ℂ → ℂ) :
    t*row t u v P + u*row u v t P + v*row v t u P =
      alt t u v (fun x => x*P x) - 2*alt t u v P := by
  have h := row_sum a (fun x => x*P x)
  rw [row_weight a,row_weight a.rot,row_weight a.rot.rot] at h
  unfold alt at *
  linear_combination h

set_option maxHeartbeats 1200000 in
theorem value_rec (a : Apart t u v) (r : ℂ) (n : ℕ) :
    (n+1:ℂ)*value r t u v (n+1) = r*value r t u v n +
      (cell r t u v n).total + (cell r u v t n).total + (cell r v t u n).total := by
  rw [value_step]
  simp only [Cell.total,cell,cert,value]
  have h := row_sum a (bp r n)
  have j := row_sum a (dp r n)
  have k := row_sum a (dp r (n+1))
  have l := weighted_sum a (dp r (n+1))
  unfold alt at *
  linear_combination (r-((n:ℂ)+3)*((n:ℂ)+4))*h + r*j - ((n:ℂ)+4)*k - l

end Ginibre.Four
end

noncomputable section
namespace Ginibre.Four

def Advances (r t : ℂ) (f : ℕ → ℂ) (q : ℕ → Cell) : Prop :=
  q 0 = seed t ∧ ∀ n : ℕ, q (n+1) =
    ((q n).scale (n+1)).shift r t (n+3) (f (n+1))

def System (r t u v : ℂ) (f : ℕ → ℂ) : Prop :=
  f 0 = 1 ∧ ∃ A B C : ℕ → Cell, Advances r t f A ∧ Advances r u f B ∧ Advances r v f C ∧
    ∀ n : ℕ, f (n+1) = r*f n + (A n).total + (B n).total + (C n).total

variable {r t u v : ℂ} {f : ℕ → ℂ} {A : ℕ → Cell}

theorem vand_rot (t u v : ℂ) : vand u v t = vand t u v := by unfold vand; ring

theorem value_rot (r t u v : ℂ) (n : ℕ) :
    value r u v t n = value r t u v n := alt_rot _

theorem Advances.base (a : Apart t u v) (h : Advances r t f A) :
    (A 0).scale (vand t u v) = (cell r t u v 0).scale (Nat.factorial 0) := by
  rw [h.1,cell_zero a]
  simp [Cell.scale]

theorem Advances.next (a : Apart t u v) (h : Advances r t f A) (n : ℕ)
    (ha : (A n).scale (vand t u v) = (cell r t u v n).scale n.factorial)
    (hf : vand t u v*f (n+1) = (n+1).factorial*value r t u v (n+1)) :
    (A (n+1)).scale (vand t u v) = (cell r t u v (n+1)).scale (n+1).factorial := by
  rw [h.2, ← cell_step a]
  simp only [Cell.scale, Cell.shift, Cell.mk.injEq,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ha hf ⊢
  obtain ⟨hw,hk,hh⟩ := ha
  constructor
  · linear_combination t*hf + ((n:ℂ)+1)*(t*hw+t*hh-r*hk)
  constructor
  · linear_combination 2*hf + ((n:ℂ)+1)*(hw+2*hh)
  · linear_combination hf + ((n:ℂ)+1)*(hw+((n:ℂ)+5)*hh)

theorem total_eq {a b : Cell} {x y : ℂ} (h : a.scale x = b.scale y) :
    x*a.total = y*b.total := by simpa [Cell.total,Cell.scale,mul_add] using congrArg Cell.total h

theorem System.solve (h : System r t u v f) (n : ℕ) :
    vand t u v*f n = n.factorial*value r t u v n := by
  by_cases a : Apart t u v
  · obtain ⟨hf,A,B,C,ha,hb,hc,hs⟩ := h
    suffices vand t u v*f n = n.factorial*value r t u v n ∧
        (A n).scale (vand t u v) = (cell r t u v n).scale n.factorial ∧
        (B n).scale (vand u v t) = (cell r u v t n).scale n.factorial ∧
        (C n).scale (vand v t u) = (cell r v t u n).scale n.factorial from this.1
    induction n with
    | zero =>
      exact ⟨by simp [hf,value_zero],ha.base a,hb.base a.rot,hc.base a.rot.rot⟩
    | succ n ih =>
      obtain ⟨hi,h1,h2,h3⟩ := ih
      have hn : vand t u v*f (n+1) = (n+1).factorial*value r t u v (n+1) := by
        have h2' := total_eq h2
        have h3' := total_eq h3
        rw [vand_rot] at h2'
        rw [vand_rot,vand_rot] at h3'
        rw [hs,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        linear_combination r*hi + total_eq h1 + h2' + h3' - (n.factorial:ℂ)*value_rec a r n
      exact ⟨hn,ha.next a n h1 hn,hb.next a.rot n h2 (by rw [vand_rot,value_rot]; exact hn),
        hc.next a.rot.rot n h3 (by rw [vand_rot,vand_rot,value_rot,value_rot]; exact hn)⟩
  · have : t = u ∨ u = v ∨ v = t := by
      by_contra! hn
      exact a ⟨hn.1,hn.2.1,hn.2.2⟩
    rcases this with h|h|h <;> rw [h] <;> unfold vand value alt <;> ring

def products (a b c d : ℂ) (f : ℕ → ℂ) :=
  System (a*b*(c*d)) (a*b+c*d) (a*c+b*d) (a*d+b*c) f

theorem products.pf {a b c d : ℂ} (h : products a b c d f) (n : ℕ) :
    (b-a)*(d-c)*((a-c)*(b-d))*((a-d)*(b-c))*f n =
      (n.factorial:ℂ)*(n+2).factorial * pfFour (preKernel (n+3)) a b c d := by
  have he := System.solve h n
  have hB (x y : ℂ) (hx : a*b*(c*d) = x*y) :
      bp (a*b*(c*d)) n (x+y) =
        (n+2).factorial * cexpSum (n+3) x * cexpSum (n+3) y := by
    rw [bp,hx,B_eq]
  rw [value,alt,hB (a*b) (c*d) rfl,hB (a*c) (b*d) (by ring),
    hB (a*d) (b*c) (by ring)] at he
  unfold vand at he
  unfold pfFour preKernel
  linear_combination he

end Ginibre.Four
end

/-! The volume factor for a single real graph chart by Gaussian slicing. -/
noncomputable section
open MeasureTheory Real Set
namespace Ginibre

variable {k : ℕ}

def graphRadius (v : Fin k → ℝ) := √(1 + ∑ i, (v i)^2)

def graphSlice (t : ℝ) (v : Fin k → ℝ) :=
  t^k * exp (-(1/2)*(graphRadius v*t)^2)

theorem graphRadius_pos (v : Fin k → ℝ) : 0 < graphRadius v := by
  unfold graphRadius
  positivity

theorem graphSlice_vertical (v : Fin k → ℝ) :
    (∫ t in Ioi 0, graphSlice t v) = normalizer k / graphRadius v ^ (k+1) := by
  have hr := graphRadius_pos v
  have he : (fun t => graphSlice t v) = fun t =>
      radial k (graphRadius v*t) / (graphRadius v)^k := by
    funext t
    rw [graphSlice, radial, mul_pow]
    field_simp
    rw [mul_pow, mul_comm]
  rw [he, integral_div, integral_comp_mul_left_Ioi _ _ hr, mul_zero,
    smul_eq_mul, normalizer, pow_succ]
  field_simp

theorem graphSlice_horizontal (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ v : Fin k → ℝ, graphSlice t v) = radial 0 t * √(2*π)^k := by
  have he : (graphSlice t : (Fin k → ℝ) → ℝ) = fun v =>
      t^k * exp (-(1/2)*t^2) * ∏ i, exp (-(1/2)*(t*v i)^2) := by
    funext v
    rw [graphSlice, graphRadius, mul_pow, sq_sqrt (by positivity), ← Real.exp_sum,
      mul_assoc (t^k), ← exp_add]
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring_nf
  have hi := Measure.integral_comp_mul_left (fun x : ℝ => exp (-(1/2)*x^2)) t
  rw [integral_gaussian, show π / (1/2) = 2*π by ring, abs_of_pos (by positivity),
    smul_eq_mul] at hi
  rw [he, integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun _ : Fin k => fun x : ℝ => exp (-(1/2)*(t*x)^2))]
  simp only [hi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, radial, pow_zero]
  field_simp
  rw [← mul_pow, mul_div_cancel₀ _ ht.ne']

theorem graph_volume (k : ℕ) :
    (∫ v : Fin k → ℝ, 1 / graphRadius v ^ (k+1)) =
      normalizer 0 * √(2*π)^k / normalizer k := by
  have hi : Integrable (Function.uncurry (graphSlice (k := k)))
      ((volume.restrict (Ioi 0)).prod volume) := by
    apply (integrable_prod_iff (by
      apply Continuous.aestronglyMeasurable
      unfold Function.uncurry graphSlice graphRadius
      fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      by_contra hn
      have h := integral_undef hn
      change (∫ v : Fin k → ℝ, graphSlice t v) = 0 at h
      rw [graphSlice_horizontal k ht, radial] at h
      exact (by positivity : 0 < t^0 * exp (-(1/2)*t^2) * √(2*π)^k).ne' h
    · refine (((radial_integrable 0).mul_const (√(2*π)^k)).integrableOn).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      rw [← graphSlice_horizontal k ht]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => (Real.norm_of_nonneg
        (show 0 ≤ graphSlice t v by have : 0 < t := ht; unfold graphSlice; positivity)).symm
  have eq := integral_integral_swap hi
  simp_rw [graphSlice_vertical] at eq
  have he : (∫ t in Ioi 0, ∫ v : Fin k → ℝ, graphSlice t v) =
      normalizer 0 * √(2*π)^k := by
    rw [normalizer, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => graphSlice_horizontal k ht
  rw [he] at eq
  apply (eq_div_iff (normalizer_pos k).ne').mpr
  rw [eq, ← integral_mul_const]
  simp_rw [one_div, inv_mul_eq_div]

end Ginibre
end

/-! A reflection adapted to a line graph and the affine Jacobian on free entries. -/
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal Kronecker
namespace Ginibre

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem rank_one_det (v : ι → ℝ) (a : ℝ) :
    (1 - a • vecMulVec v v).det = 1 - a * (v ⬝ᵥ v) := by
  have he : a • vecMulVec v v = replicateCol Unit (a • v) * replicateRow Unit v := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec, mul_assoc]
  rw [he, det_one_sub_mul_comm, det_unique]
  simp [replicateRow_mul_replicateCol_apply]

theorem reflection_sq (u : ι → ℝ) (a : ℝ) (ha : a * (u ⬝ᵥ u) = 2) :
    let Q := 1 - a • vecMulVec u u
    Qᵀ * Q = 1 := by
  dsimp only
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    smul_smul a (u ⬝ᵥ u), ha, two_smul, smul_add]
  abel

theorem ortho_abs_det (Q : Matrix ι ι ℝ) (hq : Qᵀ * Q = 1) : |Q.det| = 1 := by
  have h := congrArg Matrix.det hq
  rw [det_mul, det_transpose, det_one, ← sq] at h
  rcases sq_eq_one_iff.mp h with h|h <;> simp [h]

variable {k : ℕ}

def frameVector (v : Fin k → ℝ) : LineIndex (Fin k) → ℝ :=
  Sum.elim (fun _ => 1 + graphRadius v) v

def lineFrame (v : Fin k → ℝ) :=
  1 - (graphRadius v * (graphRadius v + 1))⁻¹ • vecMulVec (frameVector v) (frameVector v)

theorem graph_sq (v : Fin k → ℝ) : graphRadius v ^ 2 = 1 + v ⬝ᵥ v := by
  rw [graphRadius, Real.sq_sqrt (by positivity)]
  simp [dotProduct, sq]

theorem lineFrame_ortho (v : Fin k → ℝ) : (lineFrame v)ᵀ * lineFrame v = 1 := by
  apply reflection_sq
  have hr := graphRadius_pos v
  have he : frameVector v ⬝ᵥ frameVector v = (1 + graphRadius v)^2 + v ⬝ᵥ v := by
    simp [frameVector, dotProduct, Fintype.sum_sum_type, sq]
  rw [he]
  field_simp
  nlinarith [graph_sq v]

theorem lineFrame_first (v : Fin k → ℝ) :
    (fun i => lineFrame v i (.inl ())) =
      fun i => - (graphRadius v)⁻¹ * Sum.elim (fun _ : Unit => 1) v i := by
  have hr := graphRadius_pos v
  funext i
  rcases i with ⟨⟩|i <;>
    simp [lineFrame, frameVector, vecMulVec] <;> field_simp <;> ring

theorem lineFrame_minor (v : Fin k → ℝ) :
    (lineFrame v).toBlocks₂₂.det = (graphRadius v)⁻¹ := by
  have he : (lineFrame v).toBlocks₂₂ =
      1 - (graphRadius v * (graphRadius v + 1))⁻¹ • vecMulVec v v := by
    ext i j
    simp [toBlocks₂₂, lineFrame, frameVector, Matrix.one_apply, vecMulVec]
  have hr := graphRadius_pos v
  rw [he, rank_one_det]
  field_simp
  nlinarith [graph_sq v]

theorem affine_area (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) (b : ι → ℝ)
    (g : (ι → ℝ) → ℝ≥0∞) :
    (∫⁻ y, g y) = ∫⁻ x, ENNReal.ofReal |A.det| * g (A *ᵥ x + b) := by
  let L := A.toLin'.toContinuousLinearMap
  let f := fun x => L x + b
  have hu := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha)
  have hi : Function.Injective f := fun _ _ h =>
    Matrix.mulVec_injective_iff_isUnit.mpr hu (add_right_cancel h)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (y-b)
    exact ⟨x, (eq_sub_iff_add_eq.mp hx)⟩
  have hd : ∀ x ∈ Set.univ, HasFDerivWithinAt f L Set.univ x :=
    fun x _ => ((L.hasFDerivAt (x := x)).add_const b).hasFDerivWithinAt
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    MeasurableSet.univ hd hi.injOn g
  rw [Set.image_univ, hs.range_eq, Measure.restrict_univ] at he
  have hdet : L.det = A.det := LinearMap.det_toLin' A
  simp only [hdet] at he
  exact he

theorem free_area (Q : Matrix ι ι ℝ) (D : Matrix κ κ ℝ)
    (hq : Qᵀ * Q = 1) (hd : D.det ≠ 0) (b : ι × κ → ℝ)
    (g : (ι × κ → ℝ) → ℝ≥0∞) :
    (∫⁻ y, g y) = ∫⁻ x, ENNReal.ofReal (|D.det| ^ Fintype.card ι) *
      g ((Q ⊗ₖ D) *ᵥ x + b) := by
  have he : |(Q ⊗ₖ D).det| = |D.det| ^ Fintype.card ι := by
    rw [det_kronecker, abs_mul, abs_pow, abs_pow, ortho_abs_det Q hq, one_pow, one_mul]
  have hn : (Q ⊗ₖ D).det ≠ 0 := abs_ne_zero.mp (he.symm ▸ pow_ne_zero _ (abs_ne_zero.mpr hd))
  rw [affine_area _ hn b g, he]

theorem frame_jacobian (v : Fin k → ℝ) (b : LineIndex (Fin k) × Fin k → ℝ)
    (g : (LineIndex (Fin k) × Fin k → ℝ) → ℝ≥0∞) :
    (∫⁻ y, g y) = ∫⁻ x, ENNReal.ofReal (1 / graphRadius v ^ (k+1)) *
      g ((lineFrame v ⊗ₖ (lineFrame v).toBlocks₂₂) *ᵥ x + b) := by
  have hr := graphRadius_pos v
  rw [free_area _ _ (lineFrame_ortho v) (by rw [lineFrame_minor]; positivity :
    (lineFrame v).toBlocks₂₂.det ≠ 0) b g]
  simp [lineFrame_minor, LineIndex, abs_of_pos hr, one_div, Nat.add_comm]

end Ginibre
end

/-! Orthogonal conjugation of the block triangular matrix into the graph chart. -/
noncomputable section
open MeasureTheory Matrix Real ProbabilityTheory
open scoped Kronecker ENNReal
namespace Ginibre

variable {k : ℕ}

def axisVector (x : ℝ) (v : Fin k → ℝ) : Axis k → ℝ := Sum.elim (fun _ => x) v

def triangular (x : ℝ) (H : Free k → ℝ) :=
  fromBlocks (scalar Unit x) (topRow H) 0 (lowerSquare H)

def center (x : ℝ) (v : Fin k → ℝ) : Free k → ℝ :=
  fun p => lineFrame v p.1 (.inl ()) * x * lineFrame v (.inr p.2) (.inl ())

def rotateFree (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) :=
  (lineFrame v ⊗ₖ (lineFrame v).toBlocks₂₂) *ᵥ H + center x v

def rotated (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) :=
  lineFrame v * triangular x H * (lineFrame v)ᵀ

theorem triangular_free (x : ℝ) (H : Free k → ℝ) (i : Axis k) (j : Fin k) :
    triangular x H i (.inr j) = H (i,j) := by cases i <;> rfl

theorem triangular_first (x : ℝ) (H : Free k → ℝ) (i : Axis k) :
    (triangular x H) i (.inl ()) = x * axisVector 1 (0 : Fin k → ℝ) i := by
  cases i <;> simp [triangular, axisVector, scalar_apply]

theorem rotated_free (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) (i : Axis k) (j : Fin k) :
    rotated x v H i (.inr j) = rotateFree x v H (i,j) := by
  let Q := lineFrame v
  have h0 : (Q * triangular x H) i (.inl ()) = Q i (.inl ()) * x := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, triangular, scalar_apply]
  rw [rotated, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, h0, add_comm]
  simp only [rotateFree, center, Pi.add_apply, transpose_apply]
  congr 1
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, toBlocks₂₂, Matrix.of_apply,
    Matrix.mul_apply, triangular_free, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rotated_first (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) (i : Axis k) :
    rotated x v H i (.inl ()) = axisVector 1 v i * x -
      ∑ j, rotateFree x v H (i,j) * v j := by
  have he := congrArg (fun A : Matrix (Axis k) (Axis k) ℝ => A i (.inl ()))
    (show rotated x v H * lineFrame v = lineFrame v * triangular x H by
      rw [rotated, Matrix.mul_assoc, lineFrame_ortho, Matrix.mul_one])
  have hf (j : Axis k) : lineFrame v j (.inl ()) =
      -(graphRadius v)⁻¹ * axisVector 1 v j := congrFun (lineFrame_first v) j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    triangular, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, scalar_apply, diagonal_apply_eq, rotated_free, hf] at he
  simp only [axisVector, Sum.elim_inl, Sum.elim_inr, mul_one] at he
  have hr := graphRadius_pos v
  apply mul_left_cancel₀ (show -(graphRadius v)⁻¹ ≠ 0 by exact neg_ne_zero.mpr (by positivity))
  simp_rw [mul_left_comm (rotateFree x v H (i,_)) (-(graphRadius v)⁻¹), ← Finset.mul_sum] at he
  unfold axisVector
  linarith

theorem rotated_line (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) :
    let Y := rotateFree x v H
    lineMatrix (topRow Y) (lowerSquare Y) (markedColumn Y (axisVector x v)) = rotated x v H := by
  dsimp only [markedColumn]
  rw [lineMatrix_column]
  ext i j
  rcases j with ⟨⟩|j
  · rw [rotated_first]
    cases i <;> simp [graphBlock, graphV, axisVector, topRow, lowerSquare, scalar_apply,
      Matrix.mul_apply]
  · rw [rotated_free]
    cases i <;> rfl

theorem rotated_char (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) :
    (rotated x v H).charpoly = (Polynomial.X - Polynomial.C x) * (lowerSquare H).charpoly := by
  rw [rotated, charpoly_mul_comm, ← Matrix.mul_assoc, lineFrame_ortho, Matrix.one_mul,
    triangular, charpoly_fromBlocks_zero₂₁]
  simp [scalar_apply, charpoly_diagonal]

theorem rotated_residual (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) :
    let Y := rotateFree x v H
    (lowerSquare Y - graphV (axisVector x v) * topRow Y).charpoly =
      (lowerSquare H).charpoly := by
  have he := rotated_char x v H
  rw [← rotated_line, markedColumn, lineMatrix_column, graph_charpoly] at he
  simp only [axisVector, Sum.elim_inl, scalar_apply, charpoly_diagonal,
    Fintype.prod_unique] at he
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero x) he

theorem rotated_energy (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) :
    ∑ i, ∑ j, (rotated x v H i j)^2 = ∑ i, ∑ j, (triangular x H i j)^2 := by
  have he (A : Matrix (Axis k) (Axis k) ℝ) :
      ∑ i, ∑ j, (A i j)^2 = (A*Aᵀ).trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  rw [he, he, rotated, transpose_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lineFrame v)ᵀ (lineFrame v), lineFrame_ortho, Matrix.one_mul]
  rw [← Matrix.mul_assoc (triangular x H), ← Matrix.mul_assoc, trace_mul_cycle,
    lineFrame_ortho, Matrix.one_mul]


theorem stdDensity_formula {ι : Type} [Fintype ι] (u : ι → ℝ) :
    stdDensity u = ENNReal.ofReal ((√(2*π))⁻¹ ^ Fintype.card ι *
      exp (-(∑ i, (u i)^2)/2)) := by
  simp [stdDensity, gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]

theorem density_rotate (x : ℝ) (v : Fin k → ℝ) (H : Free k → ℝ) :
    let Y := rotateFree x v H
    stdDensity Y * stdDensity (markedColumn Y (axisVector x v)) =
      stdDensity H * stdDensity (axisVector x (0 : Fin k → ℝ)) := by
  let Y := rotateFree x v H
  let c := markedColumn Y (axisVector x v)
  have h : ∑ i, (Y i)^2 + ∑ i, (c i)^2 =
      ∑ i, (H i)^2 + ∑ i, (axisVector x (0 : Fin k → ℝ) i)^2 := by
    have he := rotated_energy x v H
    have hc (i : Axis k) : rotated x v H i (.inl ()) = c i := by
      rw [← rotated_line]
      cases i <;> rfl
    have ht (i : Axis k) : triangular x H i (.inl ()) =
        axisVector x (0 : Fin k → ℝ) i := by
      cases i <;> simp [triangular, scalar_apply, axisVector]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, hc, rotated_free,
      ht, triangular_free, Finset.sum_add_distrib] at he
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, add_comm, add_comm (∑ i, ∑ j, (H (i,j))^2)]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    exact he
  change stdDensity Y * stdDensity c = _
  simp only [stdDensity_formula]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    mul_mul_mul_comm, mul_mul_mul_comm _ (exp (-(∑ i, (H i)^2)/2)),
    ← exp_add, ← exp_add, ← add_div, ← add_div, ← neg_add, ← neg_add, h]

theorem stdLaw_integral {ι : Type} [Fintype ι] (g : (ι → ℝ) → ℝ≥0∞) :
    (∫⁻ x, g x ∂stdLaw ι) = ∫⁻ x, stdDensity x * g x := by
  rw [stdLaw_eq]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ stdDensity_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g

theorem free_integral (x : ℝ) (v : Fin k → ℝ) (g : Polynomial ℝ → ℝ≥0∞) :
    (∫⁻ Y, stdDensity (markedColumn Y (axisVector x v)) *
        g (lowerSquare Y - graphV (axisVector x v) * topRow Y).charpoly ∂stdLaw (Free k)) =
      ENNReal.ofReal (1 / graphRadius v ^ (k+1)) *
      (stdDensity (axisVector x (0 : Fin k → ℝ)) *
        ∫⁻ H, g (lowerSquare H).charpoly ∂stdLaw (Free k)) := by
  rw [stdLaw_integral, frame_jacobian v (center x v), stdLaw_integral,
    ← lintegral_const_mul' (stdDensity (axisVector x (0 : Fin k → ℝ))) _ (by
      exact ENNReal.ofReal_ne_top), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro H
  change ENNReal.ofReal (1 / graphRadius v ^ (k+1)) * (stdDensity (rotateFree x v H) *
    (stdDensity (markedColumn (rotateFree x v H) (axisVector x v)) *
    g (lowerSquare (rotateFree x v H) - graphV (axisVector x v) * topRow (rotateFree x v H)).charpoly)) = _
  rw [← mul_assoc (stdDensity _), density_rotate x v H, rotated_residual x v H,
    mul_comm (stdDensity H), mul_assoc (stdDensity _)]

end Ginibre
end

/-! Normalized nonnegative integral for a single marked real root. -/
noncomputable section
open Matrix MeasureTheory Polynomial Real
open scoped ENNReal
namespace Ginibre

variable {k : ℕ}

def freeEquiv (k : ℕ) : Fin k ⊕ (Fin k × Fin k) ≃ Free k where
  toFun := Sum.elim (fun j => (.inl (),j)) (fun p => (.inr p.1,p.2))
  invFun p := Sum.elim (fun _ => .inl p.2) (fun i => .inr (i,p.2)) p.1
  left_inv := by rintro (j|⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨⟨⟩|i,j⟩ <;> rfl

theorem lower_integral (g : ℝ[X] → ℝ≥0∞) (hg : Measurable (fun f : Sample k => g (realChar f))) :
    (∫⁻ H, g (lowerSquare H).charpoly ∂stdLaw (Free k)) =
      ∫⁻ f, g (realChar f) ∂law k := by
  have : IsProbabilityMeasure (stdLaw (Fin k)) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (Fin k × Fin k)) := law_prob k
  have he (p : (Fin k → ℝ) × Sample k) :
      lowerSquare (mergeCoords (freeEquiv k) p) = Matrix.of fun i j => p.2 (i,j) := by
    ext i j
    exact mergeCoords_apply (freeEquiv k) p.1 p.2 (.inr (i,j))
  rw [(mergeCoords_law (freeEquiv k)).lintegral_map_equiv]
  simp_rw [he]
  change (∫⁻ p, g (realChar p.2) ∂(stdLaw (Fin k)).prod (stdLaw (Fin k × Fin k))) = _
  rw [lintegral_prod _ (show Measurable (fun p : (Fin k → ℝ) × Sample k =>
    g (realChar p.2)) from hg.comp measurable_snd).aemeasurable]
  change (∫⁻ _ : Fin k → ℝ, (∫⁻ f, g (realChar f) ∂law k) ∂stdLaw (Fin k)) = _
  simp

theorem axis_integral (f : (Axis k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ x, ∫⁻ v, f (axisVector x v) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis k => ℝ)).symm
  have he : MeasurePreserving e
      ((volume : Measure (Unit → ℝ)).prod (volume : Measure (Fin k → ℝ))) volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  rw [he.lintegral_map_equiv, lintegral_prod (fun p => f (e p))
      (hf.comp e.measurable).aemeasurable,
      ((volume_preserving_funUnique Unit ℝ).symm _).lintegral_map_equiv]
  rfl

theorem graph_constant (k : ℕ) (x : ℝ) :
    (∫⁻ v : Fin k → ℝ, ENNReal.ofReal (1 / graphRadius v ^ (k+1))) *
      stdDensity (axisVector x (0 : Fin k → ℝ)) =
      ENNReal.ofReal (exp (-(1/2)*x^2) / (2*normalizer k)) := by
  have hn := normalizer_pos k
  have h0 : normalizer 0 = √(2*π)/2 := by
    have h := normalizer_product 0
    have h1 : normalizer 1 = 1 := by
      rw [normalizer_gamma]
      norm_num
    simpa [h1] using h
  have hi : Integrable (fun v : Fin k → ℝ => 1 / graphRadius v ^ (k+1)) := by
    by_contra h
    have he := graph_volume k
    rw [integral_undef h, h0] at he
    exact (by positivity : 0 < √(2*π)/2 * √(2*π)^k / normalizer k).ne he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v => by
    have := graphRadius_pos v
    positivity), graph_volume, h0, stdDensity_formula, ← ENNReal.ofReal_mul (by positivity)]
  simp only [axisVector, Axis, LineIndex, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin]
  congr 1
  rw [show -x^2/2 = -(1/2)*x^2 by ring, pow_add, pow_one, inv_pow]
  field_simp

def residualSample (Y : Free k → ℝ) (z : Axis k → ℝ) : Sample k :=
  fun ij => (lowerSquare Y - graphV z * topRow Y) ij.1 ij.2

def tilted (g : ℝ → ℝ[X] → ℝ≥0∞) (x : ℝ) (P : ℝ[X]) :=
  ENNReal.ofReal |P.eval x| * g x ((X - C x) * P)

def graphTest (g : ℝ → ℝ[X] → ℝ≥0∞) (Y : Free k → ℝ) (z : Axis k → ℝ) :=
  stdDensity (markedColumn Y z) *
    tilted g (z (.inl ())) (realChar (residualSample Y z))

theorem graphTest_meas (g : ℝ → ℝ[X] → ℝ≥0∞)
    (hg : Measurable (fun p : ℝ × Sample k => tilted g p.1 (realChar p.2))) :
    Measurable (Function.uncurry (graphTest (k := k) g)) := by
  have hc : Measurable (fun p : (Free k → ℝ) × (Axis k → ℝ) => markedColumn p.1 p.2) := by
    apply measurable_pi_lambda
    intro i
    simp_rw [markedColumn, graphColumn_eq]
    cases i <;> simp [graphBlock, graphV, scalar_apply, Matrix.mul_apply, topRow, lowerSquare] <;>
      fun_prop
  have hr : Measurable (Function.uncurry (residualSample (k := k))) := by
    apply measurable_pi_lambda
    intro ij
    simp [Function.uncurry, residualSample, lowerSquare, graphV, topRow, Matrix.mul_apply]
    fun_prop
  exact (stdDensity_meas.comp hc).mul (hg.comp
    (((measurable_pi_apply (Sum.inl () : Axis k)).comp measurable_snd).prodMk hr))

theorem real_transfer (g : ℝ → ℝ[X] → ℝ≥0∞)
    (hg : Measurable (fun p : Sample (k+1) × ℝ => g p.2 (realChar p.1)))
    (ht : Measurable (fun p : ℝ × Sample k => tilted g p.1 (realChar p.2)))
    (hs : AEMeasurable (fun f => ∑ x ∈ (realChar f).roots.toFinset, g x (realChar f))
      (law (k+1))) :
    (∫⁻ f, ∑ x ∈ (realChar f).roots.toFinset, g x (realChar f) ∂law (k+1)) =
      ∫⁻ x, ENNReal.ofReal (exp (-(1/2)*x^2) / (2*normalizer k)) *
        (∫⁻ f, tilted g x (realChar f) ∂law k) := by
  have : IsProbabilityMeasure (stdLaw (Free k)) := by unfold stdLaw; infer_instance
  have hm := graphTest_meas g ht
  have he : (∫⁻ f, ∑ x ∈ (realChar f).roots.toFinset, g x (realChar f) ∂law (k+1)) =
      ∫⁻ Y, ∫⁻ z, graphTest g Y z ∂volume ∂stdLaw (Free k) := by
    rw [gaussian_graph (fun f x => g x (realChar f)) hg hs]
    apply lintegral_congr
    intro Y
    apply lintegral_congr
    intro z
    rw [merge_char, markedColumn, lineMatrix_column, graph_charpoly]
    simp only [scalar_apply, charpoly_diagonal, Fintype.prod_unique]
    exact mul_left_comm _ _ _
  rw [he, lintegral_lintegral_swap hm.aemeasurable,
    axis_integral _ (Measurable.lintegral_prod_left hm)]
  apply lintegral_congr
  intro x
  have ht' : Measurable (fun f : Sample k => tilted g x (realChar f)) :=
    ht.comp (measurable_const.prodMk measurable_id)
  have hmeas : Measurable (fun v : Fin k → ℝ => ENNReal.ofReal (1 / graphRadius v ^ (k+1))) := by
    unfold graphRadius
    fun_prop
  rw [← graph_constant, mul_assoc, ← lintegral_mul_const _ hmeas]
  apply lintegral_congr
  intro v
  rw [← lower_integral _ ht']
  exact free_integral x v (tilted g x)

end Ginibre
end

/-! The unsigned tail counts real roots on both sides of the origin. -/
noncomputable section
open MeasureTheory ProbabilityTheory Polynomial Real Set
open scoped ENNReal
namespace Ginibre

theorem real_root_iff {n : ℕ} (f : Sample n) (x : ℝ) :
    (x : ℂ) ∈ spectrumOf f ↔ x ∈ (realChar f).roots := by
  unfold spectrumOf OMA.S_mo_445195.eigs realChar
  rw [mem_roots (Matrix.charpoly_monic _).ne_zero, Matrix.charpoly_map,
    mem_roots (Matrix.charpoly_monic _).ne_zero, IsRoot.def, IsRoot.def]
  change Polynomial.eval (algebraMap ℝ ℂ x) _ = _ ↔ _
  rw [eval_map_apply]
  simp

def outerTest (t : ℝ) (x : ℝ) (_ : ℝ[X]) : ℝ≥0∞ :=
  {x : ℝ | t ≤ |x|}.indicator (fun _ => 1) x

theorem outer_root_sum {n : ℕ} (M : ℝ) (f : Sample n) (hf : (spectrumOf f).Nodup) :
    (∑ x ∈ (realChar f).roots.toFinset, outerTest (threshold n M) x (realChar f)) =
      ENNReal.ofReal (count (realOut n M) f) := by
  classical
  let U := (realChar f).roots.toFinset.filter (fun x => threshold n M ≤ |x|)
  let V := (spectrumOf f).filter (· ∈ realOut n M)
  have hc : U.card = V.toFinset.card := by
    apply Finset.card_bij (fun (x : ℝ) _ => (x : ℂ))
    · intro x hx
      obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hx
      rw [Multiset.mem_toFinset, Multiset.mem_filter, real_root_iff]
      exact ⟨Multiset.mem_toFinset.mp hr,by simp [realOut,ht]⟩
    · exact fun _ _ _ _ he => Complex.ofReal_injective he
    · intro z hz
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at hz
      have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [hz.2.1])
      refine ⟨z.re,Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, hz.2.2⟩,he⟩
      rw [← real_root_iff, he]
      exact hz.1
  rw [Multiset.toFinset_card_of_nodup (hf.filter _)] at hc
  have ht (x : ℝ) : outerTest (threshold n M) x (realChar f) =
      if threshold n M ≤ |x| then (1 : ℝ≥0∞) else 0 := by
    simp [outerTest, Set.indicator]
  simp_rw [ht, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (U.card : ℝ≥0∞) = ENNReal.ofReal (V.card : ℝ)
  rw [hc, ENNReal.ofReal_natCast]

theorem law_neg (n : ℕ) : MeasurePreserving (fun f : Sample n => -f) (law n) (law n) := by
  refine ⟨measurable_neg, ?_⟩
  let g := fun _ : Fin n × Fin n => fun t : ℝ => -t
  have hm : ∀ i, AEMeasurable (g i) (gaussianReal 0 1) := fun _ => measurable_neg.aemeasurable
  unfold law
  exact (Measure.pi_map_pi (μ := fun _ => gaussianReal 0 1) hm).trans (by
    simp [g, gaussianReal_map_neg])

theorem absMean_neg (n : ℕ) (x : ℝ) : absMean n (-x) = absMean n x := by
  unfold absMean
  rw [← (law_neg n).integral_comp (Homeomorph.neg (Sample n)).measurableEmbedding
    (fun f => |(realChar f).eval (-x)|)]
  apply integral_congr_ae
  apply ae_of_all
  intro f
  let A := Matrix.of fun i j => f (i,j)
  change |(-A).charpoly.eval (-x)| = |A.charpoly.eval x|
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, map_neg, neg_sub_neg, ← neg_sub (Matrix.scalar _ x) A,
    Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem char_eval_cont (n : ℕ) :
    Continuous (fun p : ℝ × Sample n => (realChar p.2).eval p.1) := by
  simp only [realChar, Matrix.eval_charpoly]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h] <;> fun_prop

def lineDensity (k : ℕ) (x : ℝ) :=
  exp (-(1/2)*x^2) / (2*normalizer k) * absMean k x

theorem outer_density (k : ℕ) (M : ℝ) :
    meanCount (k+1) (realOut (k+1) M) =
      ∫ x, {u : ℝ | threshold (k+1) M ≤ |u|}.indicator (lineDensity k) x := by
  have := law_prob (k+1)
  have := law_prob k
  let t := threshold (k+1) M
  let S := {x : ℝ | t ≤ |x|}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  have hi := (count_square (k+1) (realOut_closed (k+1) M)).integrable (by norm_num)
  have he : (fun f => ∑ x ∈ (realChar f).roots.toFinset, outerTest t x (realChar f))
      =ᵐ[law (k+1)] fun f => ENNReal.ofReal (count (realOut (k+1) M) f) := by
    filter_upwards [simple_spectrum (k+1)] with f hf
    exact outer_root_sum M f hf
  have hg : Measurable (fun x : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) x) :=
    measurable_const.indicator hS
  have hr := real_transfer (k := k) (outerTest t) (hg.comp measurable_snd)
    (((char_eval_cont k).abs.measurable.ennreal_ofReal).mul (hg.comp measurable_fst))
    ((hi.aemeasurable.ennreal_ofReal).congr he.symm)
  rw [lintegral_congr_ae he] at hr
  have hm : StronglyMeasurable (absMean k) :=
    StronglyMeasurable.integral_prod_right' (char_eval_cont k).abs.stronglyMeasurable
  have hn := normalizer_pos k
  have hd : Measurable (lineDensity k) := by
    unfold lineDensity
    exact Measurable.mul (by fun_prop) hm.measurable
  have hp (x : ℝ) : 0 ≤ lineDensity k x := by
    have ha : 0 ≤ absMean k x := integral_nonneg fun _ => abs_nonneg _
    unfold lineDensity
    positivity
  rw [meanCount, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (count_nonneg _))
    hi.aestronglyMeasurable, hr,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (indicator_nonneg (fun x _ => hp x)))
      (hd.indicator hS).aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, lineDensity, ENNReal.ofReal_mul (by positivity), absMean,
      ofReal_integral_eq_lintegral_ofReal (realChar_int k x).abs
        (ae_of_all _ fun _ => abs_nonneg _)]
    change x ∈ {x : ℝ | t ≤ |x|} at hx
    simp only [tilted, outerTest, indicator_of_mem hx, mul_one]
  · rw [indicator_of_notMem hx]
    change x ∉ {x : ℝ | t ≤ |x|} at hx
    simp only [tilted, outerTest, indicator_of_notMem hx, mul_zero, lintegral_zero,
      ENNReal.ofReal_zero]

theorem unsigned_transfer : UnsignedLine := by
  intro k M hM
  let t := threshold (k+2) M
  have ht : 0 < t := by unfold t threshold; positivity
  let F := (Ici t).indicator (lineDensity (k+1))
  have h (x : ℝ) : {u : ℝ | t ≤ |u|}.indicator (lineDensity (k+1)) x = F |x| := by
    have he : lineDensity (k+1) |x| = lineDensity (k+1) x := by
      rcases le_total 0 x with hx|hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, lineDensity, lineDensity, absMean_neg, neg_sq]
    simp [F, Set.indicator, he]
  rw [outer_density]
  change (∫ x, {u : ℝ | t ≤ |u|}.indicator (lineDensity (k+1)) x) = _
  simp_rw [h]
  rw [integral_comp_abs]
  have he : (∫ x in Ioi 0, F x) = ∫ x in Ioi t, lineDensity (k+1) x := by
    unfold F
    rw [setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (Ici_subset_Ioi.mpr ht), integral_Ici_eq_integral_Ioi]
  rw [he]
  have ht' := (measurePreserving_add_left (volume : Measure ℝ) t).setIntegral_preimage_emb
    (Homeomorph.addLeft t).measurableEmbedding (lineDensity (k+1)) (Ioi t)
  have hset : (fun u => t + u) ⁻¹' Ioi t = Ioi 0 := by ext; simp
  rw [hset] at ht'
  rw [← ht', ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only [lineDensity, t, threshold]
  ring

end Ginibre
end

/-! Cancel the absolute Jacobian by subtracting two nonnegative marked integrals. -/
noncomputable section
open MeasureTheory Polynomial Real Set Filter Topology OMA.S_mo_445195
open scoped ENNReal
namespace Ginibre

variable {n : ℕ}

def signMark (s x y : ℝ) (P : ℝ[X]) :=
  |P.eval x| + s * P.eval x * (if x < y then Real.sign (P.derivative.eval y) else 0)

def signWeight (s x y : ℝ) (P : ℝ[X]) := ENNReal.ofReal (signMark s x y P)

def shiftedTest (s x : ℝ) (f : Sample n) :=
  count (realOut n (-√n)) f * |(realChar f).eval x| + s * signedTest x f

theorem signMark_nn {s : ℝ} (hs : s = 0 ∨ s = 1) (x y : ℝ) (P : ℝ[X]) :
    0 ≤ signMark s x y P := by
  unfold signMark
  rcases hs with rfl|rfl
  · simp
  split
  · rcases Real.sign_apply_eq (P.derivative.eval y) with h|h|h <;>
      rw [h] <;> linarith [le_abs_self (P.eval x), neg_le_abs (P.eval x)]
  · simp

theorem shifted_eq (s x : ℝ) (f : Sample n) (hf : (spectrumOf f).Nodup) :
    shiftedTest s x f = ∑ y ∈ (realChar f).roots.toFinset, signMark s x y (realChar f) := by
  have he := outer_root_sum (-√n) f hf
  have ht : threshold n (-√n) = 0 := by simp [threshold]
  have ho (y : ℝ) : outerTest (threshold n (-√n)) y (realChar f) = 1 :=
    indicator_of_mem (show y ∈ {u : ℝ | threshold n (-√n) ≤ |u|} by rw [ht]; exact abs_nonneg y) _
  simp_rw [ho, Finset.sum_const, nsmul_eq_mul, mul_one] at he
  have hh := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (count_nonneg _ _)] at hh
  simp only [shiftedTest, ← hh, signMark, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, signedTest, crossings, above, Finset.sum_filter, mul_assoc]

theorem shifted_int (n : ℕ) (s x : ℝ) : Integrable (shiftedTest s x) (law n) := by
  classical
  have hi := realChar_int n x
  have ht : Integrable (signedTest x) (law n) :=
    ((hi.sub hi.abs).div_const 2).congr (signed_abs_ae n x).symm
  refine Integrable.add (hi.abs.bdd_mul (c := n)
    (measurable_count n (realOut_closed n (-√n))).aestronglyMeasurable ?_) (ht.const_mul s)
  apply ae_of_all
  intro f
  rw [Real.norm_eq_abs, abs_of_nonneg (count_nonneg _ _)]
  unfold count
  exact Nat.cast_le.mpr ((Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (spectrum_card f))

theorem signWeight_meas (n : ℕ) (s x : ℝ) :
    Measurable (fun p : Sample n × ℝ => signWeight s x p.2 (realChar p.1)) := by
  have hd : Measurable (fun p : Sample n × ℝ => (realChar p.1).derivative.eval p.2) := by
    have h := measurable_deriv_with_param (f := fun f : Sample n => fun y => (realChar f).eval y)
      ((char_eval_cont n).comp continuous_swap)
    simpa only [Polynomial.deriv] using h
  have hp : Measurable (fun p : Sample n × ℝ => (realChar p.1).eval x) :=
    (char_eval_cont n).measurable.comp (measurable_const.prodMk measurable_fst)
  have hsign : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  exact (hp.abs.add ((measurable_const.mul hp).mul (Measurable.ite
    (measurableSet_lt measurable_const measurable_snd) (hsign.comp hd)
    measurable_const))).ennreal_ofReal

def pairValue (x y : ℝ) (f : Sample n) :=
  (x-y) * ((realChar f).eval x * (realChar f).eval y)

def signPair (s x y : ℝ) (f : Sample n) :=
  |pairValue x y f| + (if x < y then s else 0) * pairValue x y f

theorem signPair_nn {s : ℝ} (hs : s = 0 ∨ s = 1) (x y : ℝ) (f : Sample n) :
    0 ≤ signPair s x y f := by
  unfold signPair
  split <;> rcases hs with rfl|rfl <;> linarith [neg_le_abs (pairValue x y f), abs_nonneg (pairValue x y f)]

theorem signPair_int (n : ℕ) (s x y : ℝ) : Integrable (signPair s x y) (law n) := by
  have hi : Integrable (pairValue x y) (law n) := (realChar_cross_int n x y).const_mul _
  exact hi.abs.add (hi.const_mul _)

theorem signPair_meas (n : ℕ) (s x : ℝ) :
    Measurable (fun p : ℝ × Sample n => signPair s x p.1 p.2) := by
  have hm : Measurable (fun p : ℝ × Sample n => pairValue x p.1 p.2) :=
    (measurable_const.sub measurable_fst).mul
      (((char_eval_cont n).measurable.comp (measurable_const.prodMk measurable_snd)).mul
        (char_eval_cont n).measurable)
  exact hm.abs.add ((Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    measurable_const measurable_const).mul hm)

theorem sign_tilt (s x y : ℝ) (f : Sample n) :
    tilted (signWeight s x) y (realChar f) = ENNReal.ofReal (signPair s x y f) := by
  have h (u : ℝ) : |u| * Real.sign u = u := by
    rcases lt_trichotomy u 0 with h|h|h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h, mul_one]
  rw [tilted, signWeight, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  simp only [signMark, signPair, pairValue, eval_mul, eval_sub, eval_X, eval_C, derivative_mul,
    derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, sub_self,
    zero_mul, add_zero, abs_mul]
  split
  · linear_combination s * (x-y) * (realChar f).eval x * h ((realChar f).eval y)
  · ring

def signDensity (k : ℕ) (s x y : ℝ) :=
  exp (-(1/2)*y^2) / (2*normalizer k) * (∫ f, signPair s x y f ∂law k)

theorem shift_transfer (k : ℕ) {s : ℝ} (hs : s = 0 ∨ s = 1) (x : ℝ) :
    Integrable (signDensity k s x) ∧
    (∫ f, shiftedTest s x f ∂law (k+1)) = ∫ y, signDensity k s x y := by
  have := law_prob k
  have hi := shifted_int (k+1) s x
  have he : (fun f => ∑ y ∈ (realChar f).roots.toFinset, signWeight s x y (realChar f))
      =ᵐ[law (k+1)] fun f => ENNReal.ofReal (shiftedTest s x f) := by
    filter_upwards [simple_spectrum (k+1)] with f hf
    rw [shifted_eq s x f hf, ENNReal.ofReal_sum_of_nonneg (fun y _ => signMark_nn hs x y _)]
    rfl
  have hpos : 0 ≤ᵐ[law (k+1)] shiftedTest s x := by
    filter_upwards [simple_spectrum (k+1)] with f hf
    rw [shifted_eq s x f hf]
    exact Finset.sum_nonneg fun y _ => signMark_nn hs x y _
  have ht : Measurable (fun p : ℝ × Sample k => tilted (signWeight s x) p.1 (realChar p.2)) := by
    simp_rw [sign_tilt]
    exact (signPair_meas k s x).ennreal_ofReal
  have hr := real_transfer (signWeight s x) (signWeight_meas _ s x) ht
    (hi.aemeasurable.ennreal_ofReal.congr he.symm)
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal hi hpos] at hr
  have hn := normalizer_pos k
  have hd : 0 ≤ᵐ[volume] signDensity k s x := ae_of_all _ fun y =>
    mul_nonneg (by positivity) (integral_nonneg (signPair_nn hs x y))
  have hm : Measurable (signDensity k s x) := Measurable.mul (by fun_prop)
    (StronglyMeasurable.integral_prod_right' (signPair_meas k s x).stronglyMeasurable).measurable
  have hh : ENNReal.ofReal (∫ f, shiftedTest s x f ∂law (k+1)) =
      ∫⁻ y, ENNReal.ofReal (signDensity k s x y) := by
    rw [hr]
    apply lintegral_congr
    intro y
    rw [signDensity, ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal (signPair_int k s x y)
        (ae_of_all _ (signPair_nn hs x y))]
    simp_rw [sign_tilt]
  have hi' : Integrable (signDensity k s x) := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hd).mpr (by rw [← hh]; exact ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hd] at hh
  exact ⟨hi',(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hpos)
    (integral_nonneg_of_ae hd)).mp hh⟩

theorem signed_transfer : SignedLine := by
  intro k x _
  obtain ⟨h1,e1⟩ := shift_transfer k (s := 1) (Or.inr rfl) x
  obtain ⟨h0,e0⟩ := shift_transfer k (s := 0) (Or.inl rfl) x
  have ht := congrArg₂ (· - ·) e1 e0
  rw [← integral_sub (shifted_int _ _ _) (shifted_int _ _ _), ← integral_sub h1 h0] at ht
  simp only [shiftedTest, one_mul, zero_mul, add_zero, add_sub_cancel_left] at ht
  rw [ht, ← integral_div, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [signDensity]
  rw [← mul_sub, ← integral_sub (signPair_int _ _ _ _) (signPair_int _ _ _ _)]
  by_cases hy : x < y
  · rw [indicator_of_mem (show y ∈ Ioi x from hy)]
    simp only [signPair, if_pos hy, one_mul, zero_mul, add_zero, add_sub_cancel_left,
      pairValue, integral_const_mul]
    ring
  · simp [signPair, hy]

theorem of_complex_transfer (h : PlaneTransfer) (hf : FourthMoment) :
    Tendsto p atTop (𝓝 0) :=
  of_plane_transfer unsigned_transfer signed_transfer h hf

end Ginibre
end

/-! Specialize the four-variable recurrence to conjugate pairs. -/
noncomputable section
open MeasureTheory ComplexConjugate
namespace Ginibre

def prodMean (a b c d : ℂ) (n : ℕ) :=
  ∫ f, (complexChar f).eval a * (complexChar f).eval b *
    (complexChar f).eval c * (complexChar f).eval d ∂law n

def CofactorSystem : Prop := ∀ a b c d : ℂ,
  Four.products a b c d (prodMean a b c d)

theorem prodMean_conj (z w : ℂ) (n : ℕ) :
    prodMean z (conj z) w (conj w) n =
      ((∫ f, ‖(complexChar f).eval z * (complexChar f).eval w‖^2 ∂law n : ℝ) : ℂ) := by
  have hc (f : Sample n) (x : ℂ) :
      (complexChar f).eval (conj x) = conj ((complexChar f).eval x) := by
    have h : (complexChar f).map (starRingEnd ℂ) = complexChar f := by
      rw [complexChar, Polynomial.map_map]
      congr 1
      ext
      simp
    rw [← Polynomial.eval_map_apply, h]
  rw [prodMean, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  dsimp only
  rw [hc, hc, Complex.sq_norm, ← Complex.mul_conj, map_mul]
  ring

theorem fourth_of_system (h : CofactorSystem) : FourthMoment := by
  intro n z w hz hw
  have he := (h z (conj z) w (conj w)).pf n
  rw [prodMean_conj, ← map_sub, Complex.mul_conj, ← Complex.sq_norm,
    show conj z - w = conj (z-conj w) by simp, Complex.mul_conj, ← Complex.sq_norm] at he
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hg : ((n+2).factorial:ℂ) ≠ 0 := by exact_mod_cast (n+2).factorial_ne_zero
  unfold mixedMoment
  push_cast at he ⊢
  field_simp
  linear_combination -he

theorem of_cofactor_system (hp : PlaneTransfer) (h : CofactorSystem) :
    Filter.Tendsto OMA.S_mo_445195.p Filter.atTop (nhds 0) :=
  of_complex_transfer hp (fourth_of_system h)

end Ginibre
end

/-! First row cofactor moments and their reduction to the symmetric recurrence. -/
noncomputable section
open MeasureTheory Matrix
namespace Ginibre

variable {n : ℕ}

def subSample (f : Sample (n+1)) : Sample n := fun ij => f (ij.1.succ,ij.2.succ)

def cofactorCol (f : Sample (n+1)) (a : ℂ) (j : Fin (n+1)) : ℂ :=
  (scalar (Fin (n+1)) a - Matrix.of fun i j => (f (i,j) : ℂ)).adjugate j 0

def cofPair (f : Sample (n+1)) (a b : ℂ) :=
  cofactorCol f a ⬝ᵥ cofactorCol f b

def mixedCof (n : ℕ) (a b c d : ℂ) :=
  ∫ f, cofPair f a b * (complexChar (subSample f)).eval c *
    (complexChar (subSample f)).eval d ∂law (n+1)

def doubleCof (n : ℕ) (a b c d : ℂ) :=
  ∫ f, cofPair f a b * cofPair f c d ∂law (n+1)

def lowerCof (n : ℕ) (a b c d : ℂ) :=
  c*d*mixedCof n a b c d + doubleCof n a b c d

def cofCell (a b c d : ℂ) (n : ℕ) : Four.Cell :=
  ⟨c*d*mixedCof n a b c d + a*b*mixedCof n c d a b,
    mixedCof n a b c d + mixedCof n c d a b, doubleCof n a b c d⟩

theorem char_empty (f : Sample 0) (a : ℂ) : (complexChar f).eval a = 1 := by
  simp [complexChar,realChar,Matrix.charpoly]

theorem prodMean_zero (a b c d : ℂ) : prodMean a b c d 0 = 1 := by
  have := law_prob 0
  simp [prodMean,char_empty]

theorem cofPair_one (f : Sample 1) (a b : ℂ) : cofPair f a b = 1 := by
  simp [cofPair,dotProduct,cofactorCol]

theorem cofCell_zero (a b c d : ℂ) : cofCell a b c d 0 = Four.seed (a*b+c*d) := by
  have := law_prob 1
  simp [cofCell,Four.seed,mixedCof,doubleCof,cofPair_one,char_empty]
  constructor <;> ring

theorem double_swap (n : ℕ) (a b c d : ℂ) :
    doubleCof n c d a b = doubleCof n a b c d := by
  unfold doubleCof
  simp_rw [mul_comm (cofPair _ c d)]

theorem prod_perm (a b c d : ℂ) (n : ℕ) :
    prodMean a b c d n = prodMean c d a b n ∧
    prodMean a b c d n = prodMean a c b d n ∧
    prodMean a b c d n = prodMean a d b c n := by
  unfold prodMean
  refine ⟨integral_congr_ae (ae_of_all _ fun f => ?_),
    integral_congr_ae (ae_of_all _ fun f => ?_),integral_congr_ae (ae_of_all _ fun f => ?_)⟩
    <;> dsimp only <;> ring

def RowStep : Prop := ∀ (n : ℕ) (a b c d : ℂ),
  prodMean a b c d (n+1) = a*b*(c*d)*prodMean a b c d n +
    (cofCell a b c d n).total + (cofCell a c b d n).total + (cofCell a d b c n).total

def MixedStep : Prop := ∀ (n : ℕ) (a b c d : ℂ),
  mixedCof (n+1) a b c d = prodMean a b c d (n+1) + (n+1:ℂ)*lowerCof n a b c d

def DoubleStep : Prop := ∀ (n : ℕ) (a b c d : ℂ),
  doubleCof (n+1) a b c d = prodMean a b c d (n+1) +
    (n+1:ℂ)*(lowerCof n a b c d + lowerCof n c d a b) +
    (n+1:ℂ)*(n+3:ℂ)*doubleCof n a b c d

theorem cofactor_advances (hm : MixedStep) (hd : DoubleStep) (a b c d : ℂ) :
    Four.Advances (a*b*(c*d)) (a*b+c*d) (prodMean a b c d) (cofCell a b c d) := by
  refine ⟨cofCell_zero a b c d,fun n => ?_⟩
  simp only [cofCell,Four.Cell.scale,Four.Cell.shift,Four.Cell.mk.injEq]
  rw [hm,hm,hd,← (prod_perm a b c d (n+1)).1, lowerCof,lowerCof,double_swap n a b c d]
  constructor
  · ring
  constructor <;> ring

theorem system_of_cofactors (hr : RowStep) (hm : MixedStep) (hd : DoubleStep) :
    CofactorSystem := by
  intro a b c d
  refine ⟨prodMean_zero a b c d,cofCell a b c d,cofCell a c b d,cofCell a d b c,
    cofactor_advances hm hd a b c d,?_,?_,fun n => hr n a b c d⟩
  · rw [show a*b*(c*d) = a*c*(b*d) by ring,
      show prodMean a b c d = prodMean a c b d from funext fun n => (prod_perm a b c d n).2.1]
    exact cofactor_advances hm hd a c b d
  · rw [show a*b*(c*d) = a*d*(b*c) by ring,
      show prodMean a b c d = prodMean a d b c from funext fun n => (prod_perm a b c d n).2.2]
    exact cofactor_advances hm hd a d b c

theorem fourth_of_cofactors (hr : RowStep) (hm : MixedStep) (hd : DoubleStep) :
    FourthMoment := fourth_of_system (system_of_cofactors hr hm hd)

end Ginibre
end

/-! Expansion first in the top row and then in the first column. -/
noncomputable section
open Matrix
namespace Ginibre

variable {n : ℕ}

def charMatrix4 (f : Sample n) (a : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  scalar (Fin n) a - Matrix.of fun i j => (f (i,j) : ℂ)

theorem charMatrix4_det (f : Sample n) (a : ℂ) :
    (charMatrix4 f a).det = (complexChar f).eval a := by
  rw [complexChar,realChar,← Matrix.charpoly_map,Matrix.eval_charpoly]
  rfl

theorem charMatrix4_sub (f : Sample (n+1)) (a : ℂ) :
    (charMatrix4 f a).submatrix Fin.succ Fin.succ = charMatrix4 (subSample f) a := by
  ext i j
  simp [charMatrix4,subSample,scalar_apply,diagonal_apply]

theorem cofactor_zero (f : Sample (n+1)) (a : ℂ) :
    cofactorCol f a 0 = (complexChar (subSample f)).eval a := by
  change (charMatrix4 f a).adjugate 0 0 = _
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp [charMatrix4_sub,charMatrix4_det]

theorem cofactor_lower (f : Sample (n+1)) (a : ℂ) (j : Fin n) :
    cofactorCol f a j.succ =
      ((charMatrix4 (subSample f) a).adjugate *ᵥ fun i => (f (i.succ,0) : ℂ)) j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    change (charMatrix4 f a).adjugate j.succ 0 = _
    rw [adjugate_fin_succ_eq_det_submatrix, det_succ_column_zero,
      Finset.mul_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjugate_fin_succ_eq_det_submatrix]
    have he : ((charMatrix4 f a).submatrix (0 : Fin (n+2)).succAbove j.succ.succAbove).submatrix
        i.succAbove Fin.succ = (charMatrix4 (subSample f) a).submatrix i.succAbove j.succAbove := by
      rw [← charMatrix4_sub]
      ext l m
      simp
    rw [he]
    simp [charMatrix4, scalar_apply,pow_succ,pow_add]
    ring

theorem char_row (f : Sample (n+1)) (a : ℂ) :
    (complexChar f).eval a = a * (complexChar (subSample f)).eval a -
      ∑ j, (f (0,j) : ℂ) * cofactorCol f a j := by
  have h := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => M 0 0)
    (mul_adjugate (charMatrix4 f a))
  rw [← cofactor_zero]
  simp only [Matrix.mul_apply,charMatrix4_det,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at h
  rw [← h]
  change (∑ j, charMatrix4 f a 0 j * cofactorCol f a j) = _
  simp [charMatrix4,scalar_apply,diagonal_apply, sub_mul, Finset.sum_sub_distrib,ite_mul]

theorem cofactor_same (f g : Sample (n+1))
    (h : ∀ i : Fin n, ∀ j, f (i.succ,j) = g (i.succ,j)) (a : ℂ) :
    cofactorCol f a = cofactorCol g a := by
  funext j
  unfold cofactorCol
  rw [adjugate_fin_succ_eq_det_submatrix,adjugate_fin_succ_eq_det_submatrix]
  congr 2
  ext i l
  simp [h]

theorem cofPair_axis (f : Sample (n+2)) (a b : ℂ) (r : ℝ)
    (hr : ∀ i : Fin (n+1), f (i.succ,0) = if i = 0 then r else 0) :
    cofPair f a b = (complexChar (subSample f)).eval a * (complexChar (subSample f)).eval b +
      (r:ℂ)^2 * cofPair (subSample f) a b := by
  have hc (x : ℂ) (j : Fin (n+1)) :
      cofactorCol f x j.succ = cofactorCol (subSample f) x j * r := by
    rw [cofactor_lower]
    simp [mulVec,dotProduct,hr,apply_ite Complex.ofReal,mul_ite,charMatrix4,cofactorCol]
  rw [cofPair,dotProduct,Fin.sum_univ_succ,cofactor_zero,cofactor_zero,
    cofPair,dotProduct,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hc,hc]; ring

end Ginibre
end

noncomputable section
open MeasureTheory Matrix
namespace Ginibre

variable {n : ℕ}

theorem char_mom (a : ℂ) :
    Moments (law n) (fun f => (complexChar f).eval a) := by
  have := law_prob n
  simp_rw [← charMatrix4_det]
  apply Moments.det
  exact fun i j => (Moments.const _).sub (Moments.entry (i,j))

theorem sub_mom (a : ℂ) :
    Moments (law (n+1)) (fun f => (complexChar (subSample f)).eval a) := by
  have := law_prob (n+1)
  simp_rw [← charMatrix4_det]
  apply Moments.det
  exact fun i j => (Moments.const _).sub (Moments.entry (i.succ,j.succ))

theorem col_mom (a : ℂ) (i : Fin (n+1)) :
    Moments (law (n+1)) (fun f => cofactorCol f a i) := by
  have := law_prob (n+1)
  simp only [cofactorCol, adjugate_fin_succ_eq_det_submatrix]
  apply (Moments.const _).mul
  apply Moments.det
  intro j k
  simp only [submatrix_apply,Matrix.sub_apply,Matrix.of_apply]
  exact (Moments.const _).sub (Moments.entry _)

theorem pair_mom (a b : ℂ) : Moments (law (n+1)) (fun f => cofPair f a b) := by
  unfold cofPair dotProduct
  apply Moments.sum
  exact fun i => (col_mom a i).mul (col_mom b i)

def fourVal (a b c d : ℂ) (f : Sample n) :=
  (complexChar f).eval a * (complexChar f).eval b *
    (complexChar f).eval c * (complexChar f).eval d

theorem fourVal_int (a b c d : ℂ) : Integrable (fourVal a b c d) (law n) :=
  ((((char_mom a).mul (char_mom b)).mul (char_mom c)).mul (char_mom d)).int

def cellVal (a b c d : ℂ) (f : Sample (n+1)) :=
  c*d*(cofPair f a b*(complexChar (subSample f)).eval c*(complexChar (subSample f)).eval d) +
  a*b*(cofPair f c d*(complexChar (subSample f)).eval a*(complexChar (subSample f)).eval b) +
  cofPair f a b*cofPair f c d

theorem cellVal_int (a b c d : ℂ) : Integrable (cellVal a b c d) (law (n+1)) ∧
    (∫ f, cellVal a b c d f ∂law (n+1)) = (cofCell a b c d n).total := by
  have h1 := (((pair_mom (n := n) a b).mul (sub_mom c)).mul (sub_mom d)).int.const_mul (c*d)
  have h2 := (((pair_mom (n := n) c d).mul (sub_mom a)).mul (sub_mom b)).int.const_mul (a*b)
  have h3 := ((pair_mom (n := n) a b).mul (pair_mom c d)).int
  refine ⟨(h1.fun_add h2).fun_add h3,?_⟩
  unfold cellVal
  rw [integral_add (h1.fun_add h2) h3, integral_add h1 h2,integral_const_mul,integral_const_mul]
  rfl

def rowValue (a b c d : ℂ) (f : Sample (n+1)) :=
  a*b*(c*d)*fourVal a b c d (subSample f) +
    cellVal a b c d f + cellVal a c b d f + cellVal a d b c f

theorem rowValue_int (a b c d : ℂ) :
    Integrable (rowValue a b c d) (law (n+1)) ∧
    (∫ f, rowValue a b c d f ∂law (n+1)) =
      a*b*(c*d)*(∫ f, fourVal a b c d (subSample f) ∂law (n+1)) +
        (cofCell a b c d n).total + (cofCell a c b d n).total + (cofCell a d b c n).total := by
  have h0 := ((((sub_mom (n := n) a).mul (sub_mom b)).mul (sub_mom c)).mul (sub_mom d)).int
  have h : Integrable (fun f => a*b*(c*d)*fourVal a b c d (subSample f)) (law (n+1)) :=
    h0.const_mul _
  obtain ⟨h1,e1⟩ := cellVal_int (n := n) a b c d
  obtain ⟨h2,e2⟩ := cellVal_int (n := n) a c b d
  obtain ⟨h3,e3⟩ := cellVal_int (n := n) a d b c
  refine ⟨((h.fun_add h1).fun_add h2).fun_add h3,?_⟩
  unfold rowValue
  rw [integral_add ((h.fun_add h1).fun_add h2) h3,integral_add (h.fun_add h1) h2,
    integral_add h h1,integral_const_mul,e1,e2,e3]

end Ginibre
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace Ginibre

theorem std_pow (n : ℕ) :
    (∫ x, x^n ∂standard) = (√(2*π))⁻¹ * (1+(-1)^n) * normalizer n := by
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x • x^n) =
      fun x => (√(2*π))⁻¹ * radial n x := by
    funext x
    simp [gaussianPDFReal,radial]
    ring_nf
  have ha := integral_comp_neg_Ioi 0 (radial n)
  have hn (x : ℝ) : radial n (-x) = (-1)^n * radial n x := by
    rw [radial,radial,neg_sq,neg_eq_neg_one_mul x, mul_pow,mul_assoc]
  simp_rw [hn] at ha
  rw [integral_const_mul,neg_zero] at ha
  rw [standard, integral_gaussianReal_eq_integral_smul one_ne_zero, he, integral_const_mul,
    ← integral_add_compl measurableSet_Ioi (radial_integrable n),compl_Ioi,← ha,normalizer]
  ring

theorem std_pow_four :
    (∫ x, x^4 ∂standard) = 3 := by
  have hh (k : ℕ) : normalizer (k+2) = (k+1:ℝ)*normalizer k := by
    apply mul_left_cancel₀ (normalizer_pos (k+1)).ne'
    rw [normalizer_product (k+1), mul_left_comm, mul_comm (normalizer (k+1)),normalizer_product,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring
  have h0 := std_pow 0
  simp [standard] at h0
  rw [std_pow 4, hh 2, hh 0]
  norm_num
  linear_combination -3*h0

theorem std_pow_two : (∫ x, x^2 ∂standard) = 1 := by
  simpa [sq] using standard_cross 0 0

theorem std_pow_three : (∫ x, x^3 ∂standard) = 0 := by
  rw [std_pow]
  norm_num

theorem std_quartic (a b c d e : ℂ) :
    (∫ t, a + b*(t:ℂ) + c*(t:ℂ)^2 + d*(t:ℂ)^3 + e*(t:ℂ)^4 ∂standard) = a+c+3*e := by
  have hm (n : ℕ) : Moments standard (fun t => (t:ℂ)^n) := by
    induction n with
    | zero => simpa using (Moments.const (μ := standard) 1)
    | succ n ih => simp_rw [pow_succ]; exact ih.mul Moments.real
  have h1 := (integrable_const (μ := standard) a).fun_add (Moments.real.int.const_mul b)
  have h2 := h1.fun_add ((hm 2).int.const_mul c)
  have h3 := h2.fun_add ((hm 3).int.const_mul d)
  rw [integral_add h3 ((hm 4).int.const_mul e),
    integral_add h2 ((hm 3).int.const_mul d),integral_add h1 ((hm 2).int.const_mul c),
    integral_add (integrable_const _) (Moments.real.int.const_mul b)]
  have he (n : ℕ) : (∫ t, (t:ℂ)^n ∂standard) = ((∫ t, t^n ∂standard : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp
  simp_rw [integral_const_mul]
  rw [he 4,he 3,he 2,std_pow_four,std_pow_three,std_pow_two]
  have h : (∫ t : ℝ, (t:ℂ) ∂standard) = 0 := by
    simpa [standard] using (integral_complex_ofReal (μ := standard) (f := fun x => x))
  rw [h]
  simp [standard]
  ring

end Ginibre
end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Ginibre

def wick (a b c d p q r s t u : ℂ) :=
  a*b*c*d+p*c*d+q*b*d+r*b*c+s*a*d+t*a*c+u*a*b+p*u+q*t+r*s

theorem wick_scalar (a b c d x y z w p q r s t u : ℂ) :
    (∫ l, wick (a-l*x) (b-l*y) (c-l*z) (d-l*w) p q r s t u ∂standard) =
      wick a b c d (x*y+p) (x*z+q) (x*w+r) (y*z+s) (y*w+t) (z*w+u) := by
  let B := -(x*b*c*d+a*y*c*d+a*b*z*d+a*b*c*w+p*(z*d+c*w)+q*(y*d+b*w)+
    r*(y*c+b*z)+s*(x*d+a*w)+t*(x*c+a*z)+u*(x*b+a*y))
  let C := x*y*c*d+x*z*b*d+x*w*b*c+y*z*a*d+y*w*a*c+z*w*a*b+
    p*z*w+q*y*w+r*y*z+s*x*w+t*x*z+u*x*y
  let D := -(x*y*z*d+x*y*c*w+x*b*z*w+a*y*z*w)
  have he := std_quartic (wick a b c d p q r s t u) B C D (x*y*z*w)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun l => ?_
    dsimp [wick,B,C,D]
    ring
  · unfold wick C
    ring

variable {n : ℕ}

def rowForm (a : ℂ) (x : Fin n → ℂ) (f : Fin n → ℝ) :=
  a - ∑ i, (f i:ℂ)*x i

theorem rowForm_moments (a : ℂ) (x : Fin n → ℂ) :
    Moments (stdLaw (Fin n)) (rowForm a x) := by
  have : IsProbabilityMeasure (stdLaw (Fin n)) := by unfold stdLaw; infer_instance
  unfold rowForm
  apply (Moments.const a).sub
  apply Moments.sum
  exact fun i => (Moments.entry i).mul (Moments.const _)

theorem wick_row (a b c d : ℂ) (x y z w : Fin n → ℂ) :
    (∫ f, rowForm a x f * rowForm b y f * rowForm c z f * rowForm d w f
      ∂stdLaw (Fin n)) =
      wick a b c d (x ⬝ᵥ y) (x ⬝ᵥ z) (x ⬝ᵥ w) (y ⬝ᵥ z) (y ⬝ᵥ w) (z ⬝ᵥ w) := by
  induction n generalizing a b c d with
  | zero =>
    have : IsProbabilityMeasure (stdLaw (Fin 0)) := by unfold stdLaw; infer_instance
    simp [rowForm,wick,dotProduct]
  | succ n ih =>
    have hi := ((((rowForm_moments a x).mul (rowForm_moments b y)).mul
      (rowForm_moments c z)).mul (rowForm_moments d w)).int
    have e : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
        (standard.prod (stdLaw (Fin n))) (stdLaw (Fin (n+1))) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => standard) 0).symm
    rw [← e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at hi
    have : IsProbabilityMeasure (stdLaw (Fin n)) := by unfold stdLaw; infer_instance
    simp only [Function.comp_def] at hi
    rw [← e.integral_comp', integral_prod _ hi]
    have hf (s : ℂ) (p : Fin (n+1) → ℂ) (l : ℝ) (f : Fin n → ℝ) :
        rowForm s p ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm (l,f)) =
          rowForm (s-l*p 0) (fun i => p i.succ) f := by
      simp [rowForm,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.sum_univ_succ,sub_add_eq_sub_sub]
    simp_rw [hf,ih]
    unfold dotProduct
    simp only [Fin.sum_univ_succ]
    exact wick_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Ginibre
end

noncomputable section
open Matrix MeasureTheory
namespace Ginibre

variable {n : ℕ}

abbrev Below (n : ℕ) := Fin n × Fin (n+1)

def rowEquiv (n : ℕ) : Fin (n+1) ⊕ Below n ≃ Fin (n+1) × Fin (n+1) where
  toFun := Sum.elim (fun j => (0,j)) (fun p => (p.1.succ,p.2))
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (i,p.2)) p.1
  left_inv := by rintro (j|⟨i,j⟩) <;> simp
  right_inv := by rintro ⟨i,j⟩; cases i using Fin.cases <;> simp

def lowEquiv (n : ℕ) : Fin n ⊕ (Fin n × Fin n) ≃ Below n where
  toFun := Sum.elim (fun i => (i,0)) (fun p => (p.1,p.2.succ))
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1,j)) p.2
  left_inv := by rintro (i|⟨i,j⟩) <;> simp
  right_inv := by rintro ⟨i,j⟩; cases j using Fin.cases <;> simp

def attachRow (y : Below n → ℝ) (x : Fin (n+1) → ℝ) :=
  mergeCoords (rowEquiv n) (x,y)

theorem attach_top (y : Below n → ℝ) (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    attachRow y x (0,j) = x j := mergeCoords_apply (rowEquiv n) x y (.inl j)

theorem attach_low (y : Below n → ℝ) (x : Fin (n+1) → ℝ) (i : Fin n) (j : Fin (n+1)) :
    attachRow y x (i.succ,j) = y (i,j) := mergeCoords_apply (rowEquiv n) x y (.inr (i,j))

theorem attach_sub (y : Below n → ℝ) (x : Fin (n+1) → ℝ) :
    subSample (attachRow y x) = subSample (attachRow y 0) := by
  funext p
  simp [subSample,attach_low]

theorem attach_cof (y : Below n → ℝ) (x : Fin (n+1) → ℝ) (a : ℂ) :
    cofactorCol (attachRow y x) a = cofactorCol (attachRow y 0) a := by
  apply cofactor_same
  intros
  simp [attach_low]

theorem row_slice (g : Sample (n+1) → ℂ) (hg : Integrable g (law (n+1))) :
    (∫ f, g f ∂law (n+1)) =
      ∫ y, ∫ x, g (attachRow y x) ∂stdLaw (Fin (n+1)) ∂stdLaw (Below n) := by
  have : IsProbabilityMeasure (stdLaw (Fin (n+1))) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (Below n)) := by unfold stdLaw; infer_instance
  have h : MeasurePreserving (mergeCoords (rowEquiv n))
      ((stdLaw (Fin (n+1))).prod (stdLaw (Below n))) (law (n+1)) :=
    mergeCoords_law (rowEquiv n)
  have hi := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
  simp only [Function.comp_def] at hi
  rw [← h.integral_comp', integral_prod_symm _ hi]
  rfl

theorem sub_slice (g : Sample n → ℂ) (hg : Integrable g (law n)) :
    (∫ f, g (subSample f) ∂law (n+1)) = ∫ f, g f ∂law n := by
  have : IsProbabilityMeasure (stdLaw (Fin (n+1))) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (Fin n)) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (Below n)) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (law n) := law_prob n
  have h : MeasurePreserving (mergeCoords (rowEquiv n))
      ((stdLaw (Fin (n+1))).prod (stdLaw (Below n))) (law (n+1)) :=
    mergeCoords_law (rowEquiv n)
  have l : MeasurePreserving (mergeCoords (lowEquiv n))
      ((stdLaw (Fin n)).prod (law n)) (stdLaw (Below n)) := mergeCoords_law (lowEquiv n)
  have he (y : Below n → ℝ) :
      subSample (attachRow y 0) = ((mergeCoords (lowEquiv n)).symm y).2 := by
    obtain ⟨⟨v,f⟩,rfl⟩ := (mergeCoords (lowEquiv n)).surjective y
    rw [MeasurableEquiv.symm_apply_apply]
    funext p
    rw [subSample,attach_low]
    exact mergeCoords_apply (lowEquiv n) v f (.inr p)
  have hi : Integrable (fun y => g ((mergeCoords (lowEquiv n)).symm y).2) (stdLaw (Below n)) :=
    (l.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      (hg.comp_snd (μ := stdLaw (Fin n)))
  rw [← h.integral_comp']
  have he' : (fun p => g (subSample (mergeCoords (rowEquiv n) p))) =
      fun p => g ((mergeCoords (lowEquiv n)).symm p.2).2 := by
    funext p
    exact congrArg g ((attach_sub p.2 p.1).trans (he p.2))
  simp only [he']
  rw [integral_prod _ (hi.comp_snd (μ := stdLaw (Fin (n+1))))]
  simp only [integral_const,probReal_univ,one_smul]
  rw [← l.integral_comp']
  simp only [MeasurableEquiv.symm_apply_apply]
  rw [integral_prod _ (hg.comp_snd (μ := stdLaw (Fin n)))]
  simp

end Ginibre
end

noncomputable section
open MeasureTheory
namespace Ginibre

variable {n : ℕ}

theorem attach_form (y : Below n → ℝ) (x : Fin (n+1) → ℝ) (a : ℂ) :
    (complexChar (attachRow y x)).eval a =
      rowForm (a*(complexChar (subSample (attachRow y 0))).eval a)
        (cofactorCol (attachRow y 0) a) x := by
  rw [char_row,attach_sub,attach_cof]
  simp only [rowForm,attach_top]

theorem row_average (y : Below n → ℝ) (a b c d : ℂ) :
    (∫ x, fourVal a b c d (attachRow y x) ∂stdLaw (Fin (n+1))) =
      ∫ x, rowValue a b c d (attachRow y x) ∂stdLaw (Fin (n+1)) := by
  have : IsProbabilityMeasure (stdLaw (Fin (n+1))) := by unfold stdLaw; infer_instance
  have he (x : Fin (n+1) → ℝ) : rowValue a b c d (attachRow y x) =
      rowValue a b c d (attachRow y 0) := by
    unfold rowValue cellVal cofPair
    simp only [attach_sub y x,attach_cof y x]
  simp_rw [he,integral_const,probReal_univ,one_smul,fourVal,attach_form,wick_row]
  unfold rowValue fourVal cellVal wick cofPair
  ring

theorem row_step : RowStep := by
  intro n a b c d
  obtain ⟨hi,he⟩ := rowValue_int (n := n) a b c d
  rw [sub_slice _ (fourVal_int a b c d)] at he
  refine Eq.trans ?_ he
  change (∫ f, fourVal a b c d f ∂law (n+1)) = _
  rw [row_slice _ (fourVal_int a b c d),row_slice _ hi]
  exact integral_congr_ae (ae_of_all _ fun y => row_average y a b c d)

theorem of_column_steps (hp : PlaneTransfer) (hm : MixedStep) (hd : DoubleStep) :
    Filter.Tendsto OMA.S_mo_445195.p Filter.atTop (nhds 0) :=
  of_complex_transfer hp (fourth_of_cofactors row_step hm hd)

end Ginibre
end

noncomputable section
open MeasureTheory
namespace Ginibre

variable {n : ℕ}

def cofTimes (a b c d : ℂ) (f : Sample (n+1)) :=
  cofPair f a b * (complexChar f).eval c * (complexChar f).eval d

def lowerValue (a b c d : ℂ) (f : Sample (n+1)) :=
  c*d*(cofPair f a b*(complexChar (subSample f)).eval c*(complexChar (subSample f)).eval d) +
    cofPair f a b*cofPair f c d

theorem wick_two (a b : ℂ) (x y : Fin n → ℂ) :
    (∫ f, rowForm a x f * rowForm b y f ∂stdLaw (Fin n)) = a*b + x ⬝ᵥ y := by
  have he := wick_row a b 1 1 x y 0 0
  have hu (f : Fin n → ℝ) : rowForm 1 0 f = 1 := by simp [rowForm]
  simpa [hu,wick] using he

theorem cofTimes_int (a b c d : ℂ) : Integrable (cofTimes a b c d) (law (n+1)) :=
  (((pair_mom a b).mul (char_mom c)).mul (char_mom d)).int

theorem lower_average (y : Below n → ℝ) (a b c d : ℂ) :
    (∫ x, cofTimes a b c d (attachRow y x) ∂stdLaw (Fin (n+1))) =
      ∫ x, lowerValue a b c d (attachRow y x) ∂stdLaw (Fin (n+1)) := by
  have : IsProbabilityMeasure (stdLaw (Fin (n+1))) := by unfold stdLaw; infer_instance
  have he (x : Fin (n+1) → ℝ) : lowerValue a b c d (attachRow y x) =
      lowerValue a b c d (attachRow y 0) := by
    unfold lowerValue cofPair
    simp only [attach_sub y x,attach_cof y x]
  have h (x : Fin (n+1) → ℝ) : cofPair (attachRow y x) a b =
      cofPair (attachRow y 0) a b := by
    simp only [cofPair,attach_cof y x]
  simp_rw [he,integral_const,probReal_univ,one_smul,cofTimes,h,attach_form,mul_assoc]
  rw [integral_const_mul,wick_two]
  unfold lowerValue cofPair
  ring

theorem lower_step (n : ℕ) (a b c d : ℂ) :
    (∫ f, cofTimes a b c d f ∂law (n+1)) = lowerCof n a b c d := by
  have h1 := (((pair_mom (n := n) a b).mul (sub_mom c)).mul (sub_mom d)).int.const_mul (c*d)
  have h2 := ((pair_mom (n := n) a b).mul (pair_mom c d)).int
  have hi : Integrable (lowerValue a b c d) (law (n+1)) := h1.fun_add h2
  have he : (∫ f, lowerValue a b c d f ∂law (n+1)) = lowerCof n a b c d := by
    unfold lowerValue
    rw [integral_add h1 h2,integral_const_mul]
    rfl
  rw [← he,row_slice _ (cofTimes_int a b c d), row_slice _ hi]
  exact integral_congr_ae (ae_of_all _ fun y => lower_average y a b c d)

end Ginibre
end

noncomputable section
open MeasureTheory
namespace Ginibre

variable {n : ℕ}

def colSq (v : Fin n → ℝ) : ℂ := ∑ i, (v i:ℂ)^2

theorem colSq_mom : Moments (stdLaw (Fin n)) colSq := by
  unfold colSq
  apply Moments.sum
  intro i
  simp only [sq]
  exact (Moments.entry i).mul (Moments.entry i)

theorem colSq_mean (n : ℕ) : (∫ v : Fin n → ℝ, colSq v ∂stdLaw (Fin n)) = n := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun v => (v i:ℂ)^2) (stdLaw (Fin n)) := by
    simp only [sq]
    exact ((Moments.entry i).mul (Moments.entry i)).int
  unfold colSq
  rw [integral_finsetSum _ hi]
  have he (i : Fin n) : (∫ v, (v i:ℂ)^2 ∂stdLaw (Fin n)) = 1 := by
    simpa [rowForm, dotProduct,Pi.single_apply,mul_ite,ite_mul,sq] using
      wick_two 0 0 (Pi.single i 1) (Pi.single i 1)
  simp [he]

theorem colSq_second (n : ℕ) :
    (∫ v : Fin n → ℝ, colSq v * colSq v ∂stdLaw (Fin n)) = (n:ℂ)*(n+2) := by
  have hi (i j : Fin n) : Integrable (fun v => (v i:ℂ)^2*(v j:ℂ)^2) (stdLaw (Fin n)) := by
    simp only [sq]
    exact (((Moments.entry i).mul (Moments.entry i)).mul
      ((Moments.entry j).mul (Moments.entry j))).int
  have he (i j : Fin n) :
      (∫ v, (v i:ℂ)^2*(v j:ℂ)^2 ∂stdLaw (Fin n)) = 1 + if i=j then 2 else 0 := by
    have h := wick_row 0 0 0 0 (Pi.single i 1) (Pi.single i 1) (Pi.single j 1) (Pi.single j 1)
    by_cases hij : i=j
    · subst j
      simpa [wick,rowForm,dotProduct,Pi.single_apply,mul_ite,ite_mul,sq,mul_assoc,
        show (2:ℂ)+1=1+2 by ring, show (1:ℂ)+1=2 by norm_num] using h
    · simpa [wick,rowForm,dotProduct,Pi.single_apply,mul_ite,ite_mul,hij,Ne.symm hij,sq,
        mul_assoc] using h
  simp only [colSq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi j i)]
  simp_rw [fun i => integral_finsetSum Finset.univ (fun j _ => hi j i),he]
  simp [Finset.sum_add_distrib]
  ring

end Ginibre
end

noncomputable section
open Matrix
namespace Ginibre

variable {n : ℕ}

def pairMinor (v : Fin n → ℂ) (f : Sample n) (a b : ℂ) :=
  (complexChar f).eval a * (complexChar f).eval b +
    ((charMatrix4 f a).adjugate *ᵥ v) ⬝ᵥ ((charMatrix4 f b).adjugate *ᵥ v)

theorem cofPair_minor (f : Sample (n+1)) (a b : ℂ) :
    cofPair f a b = pairMinor (fun i => (f (i.succ,0):ℂ)) (subSample f) a b := by
  rw [cofPair,dotProduct,Fin.sum_univ_succ,cofactor_zero,cofactor_zero]
  simp only [cofactor_lower,pairMinor,dotProduct]

theorem pairMinor_axis (f : Sample (n+1)) (r a b : ℂ) :
    pairMinor (Pi.single 0 r) f a b =
      (complexChar f).eval a * (complexChar f).eval b + r^2 * cofPair f a b := by
  simp only [pairMinor,mulVec,dotProduct,Pi.single_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,cofPair,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold cofactorCol charMatrix4; ring

theorem adj_rotate (A Q : Matrix (Fin n) (Fin n) ℂ) (hq : Qᵀ*Q = 1) :
    (Q*A*Qᵀ).adjugate * Q = Q * A.adjugate := by
  have h : Q*Qᵀ = 1 := mul_eq_one_comm.mp hq
  have had : Qᵀ.adjugate = Q.det • Q := by
    calc
      _ = Q*(Qᵀ*Qᵀ.adjugate) := by rw [← Matrix.mul_assoc,h,Matrix.one_mul]
      _ = _ := by rw [mul_adjugate,det_transpose,Matrix.mul_smul,Matrix.mul_one]
  have hd := congrArg Matrix.det hq
  rw [det_mul,det_transpose,det_one] at hd
  rw [adjugate_mul_distrib,adjugate_mul_distrib,had,Matrix.mul_assoc,
    Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,hd,one_smul]

theorem pairMinor_rotate (f g : Sample n) (v : Fin n → ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hq : Qᵀ*Q = 1) (hg : ∀ a, charMatrix4 g a = Q * charMatrix4 f a * Qᵀ) (a b : ℂ) :
    pairMinor (Q *ᵥ v) g a b = pairMinor v f a b := by
  have hc (x : ℂ) : (complexChar g).eval x = (complexChar f).eval x := by
    rw [← charMatrix4_det,← charMatrix4_det,hg,det_mul,det_mul,det_transpose]
    have hd := congrArg Matrix.det hq
    rw [det_mul,det_transpose,det_one] at hd
    rw [mul_right_comm,hd,one_mul]
  have ha (x : ℂ) : (charMatrix4 g x).adjugate *ᵥ Q *ᵥ v =
      Q *ᵥ (charMatrix4 f x).adjugate *ᵥ v := by
    rw [hg,mulVec_mulVec,mulVec_mulVec,adj_rotate _ _ hq]
  rw [pairMinor,hc,hc,ha,ha,dotProduct_mulVec,vecMul_mulVec,hq,vecMul_one]
  rfl

end Ginibre
end

noncomputable section
open Matrix MeasureTheory
open scoped Kronecker ENNReal
namespace Ginibre

variable {n : ℕ}

theorem match_vector {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℝ)
    (hw : v ⬝ᵥ v = w ⬝ᵥ w) :
    ∃ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 ∧ Q *ᵥ v = w := by
  by_cases h : v = w
  · exact ⟨1,by simp,by simp [h]⟩
  let u := v - w
  have hn : u ⬝ᵥ u ≠ 0 := mt (dotProduct_self_eq_zero.mp) (sub_ne_zero.mpr h)
  have he : u ⬝ᵥ u = 2 * (u ⬝ᵥ v) := by
    unfold u
    rw [sub_dotProduct, dotProduct_sub,dotProduct_sub,sub_dotProduct,dotProduct_comm v w,hw]
    ring
  let c := 2/(u ⬝ᵥ u)
  have hc : c * (u ⬝ᵥ u) = 2 := div_mul_cancel₀ _ hn
  have hc' : c * (u ⬝ᵥ v) = 1 := by rw [he] at hc; linarith
  refine ⟨_, reflection_sq u c hc,?_⟩
  rw [sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  have hu : MulOpposite.op (u ⬝ᵥ v) • u = (u ⬝ᵥ v) • u := by
    funext i
    exact mul_comm (u i) (u ⬝ᵥ v)
  rw [hu]
  rw [smul_smul,hc',one_smul]
  exact sub_sub_cancel _ _

theorem rotate_std {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (ha : Aᵀ*A = 1) (g : (ι → ℝ) → ℂ) :
    (∫ f, g (A *ᵥ f) ∂stdLaw ι) = ∫ f, g f ∂stdLaw ι := by
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
    { toFun := fun x => A *ᵥ x
      invFun := fun x => Aᵀ *ᵥ x
      left_inv := fun x => by dsimp only; rw [mulVec_mulVec,ha,one_mulVec]
      right_inv := fun x => by dsimp only; rw [mulVec_mulVec,mul_eq_one_comm.mp ha,one_mulVec]
      measurable_toFun := A.toLin'.toContinuousLinearMap.continuous.measurable
      measurable_invFun := Aᵀ.toLin'.toContinuousLinearMap.continuous.measurable }
  have hd (x : ι → ℝ) : stdDensity (A *ᵥ x) = stdDensity x := by
    have h : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x := by
      rw [dotProduct_mulVec,vecMul_mulVec,ha,vecMul_one]
    simp only [stdDensity_formula,sq]
    rw [show ∑ i, (A *ᵥ x) i * (A *ᵥ x) i = ∑ i, x i*x i from h]
  have he : MeasurePreserving e (stdLaw ι) (stdLaw ι) := by
    refine ⟨e.measurable,Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply e.measurable hs,stdLaw_eq,withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs,← lintegral_indicator (e.measurable hs),← lintegral_indicator hs]
    have hn := abs_ne_zero.mp ((ortho_abs_det A ha).symm ▸ one_ne_zero : |A.det| ≠ 0)
    conv_rhs => rw [affine_area _ hn 0]
    refine lintegral_congr fun x => ?_
    simp only [ortho_abs_det A ha,ENNReal.ofReal_one,one_mul,add_zero]
    by_cases h : e x ∈ s
    · rw [Set.indicator_of_mem (show x ∈ e ⁻¹' s from h),
        Set.indicator_of_mem (show A *ᵥ x ∈ s from h),hd]
    · rw [Set.indicator_of_notMem (show x ∉ e ⁻¹' s from h),
        Set.indicator_of_notMem (show A *ᵥ x ∉ s from h)]
  exact he.integral_comp' g

def spin (Q : Matrix (Fin n) (Fin n) ℝ) (f : Sample n) : Sample n :=
  (Q ⊗ₖ Q) *ᵥ f

theorem spin_law (Q : Matrix (Fin n) (Fin n) ℝ) (hq : Qᵀ*Q = 1) (g : Sample n → ℂ) :
    (∫ f, g (spin Q f) ∂law n) = ∫ f, g f ∂law n := by
  apply rotate_std (Q ⊗ₖ Q) _ g
  rw [show (Q ⊗ₖ Q)ᵀ = Qᵀ ⊗ₖ Qᵀ by rfl,← mul_kronecker_mul,hq,one_kronecker_one]

theorem spin_matrix (Q : Matrix (Fin n) (Fin n) ℝ) (f : Sample n) :
    (Matrix.of fun i j => spin Q f (i,j)) = Q*(Matrix.of fun i j => f (i,j))*Qᵀ := by
  let A := Matrix.of fun i j => f (i,j)
  have h := kronecker_mulVec_vec Q Aᵀ Q
  have he : (Q*Aᵀ*Qᵀ) = (Q*A*Qᵀ)ᵀ := by
    rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [he] at h
  ext i j
  exact congrFun h (i,j)

def spinC (Q : Matrix (Fin n) (Fin n) ℝ) := Q.map (algebraMap ℝ ℂ)

theorem spinC_orth (Q : Matrix (Fin n) (Fin n) ℝ) (hq : Qᵀ*Q = 1) :
    (spinC Q)ᵀ * spinC Q = 1 := by
  have h := congrArg (algebraMap ℝ ℂ).mapMatrix hq
  rw [map_mul,map_one] at h
  exact h

theorem spin_charMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (hq : Qᵀ*Q = 1)
    (f : Sample n) (a : ℂ) :
    charMatrix4 (spin Q f) a = spinC Q * charMatrix4 f a * (spinC Q)ᵀ := by
  have hm := congrArg (algebraMap ℝ ℂ).mapMatrix (spin_matrix Q f)
  rw [map_mul,map_mul] at hm
  have he : (Matrix.of fun i j => (spin Q f (i,j):ℂ)) =
      spinC Q * (Matrix.of fun i j => (f (i,j):ℂ)) * (spinC Q)ᵀ := hm
  rw [charMatrix4,charMatrix4,he, Matrix.mul_sub,Matrix.sub_mul,
    ← (scalar_commute a (fun _ => Commute.all _ _) (spinC Q)).eq,Matrix.mul_assoc (scalar _ a),
    mul_eq_one_comm.mp (spinC_orth Q hq),Matrix.mul_one]

theorem spin_char (Q : Matrix (Fin n) (Fin n) ℝ) (hq : Qᵀ*Q = 1)
    (f : Sample n) (a : ℂ) :
    (complexChar (spin Q f)).eval a = (complexChar f).eval a := by
  rw [complexChar,complexChar,realChar,realChar,spin_matrix,charpoly_mul_comm,
    ← Matrix.mul_assoc,hq,Matrix.one_mul]

theorem spin_pair (Q : Matrix (Fin n) (Fin n) ℝ) (hq : Qᵀ*Q = 1)
    (v : Fin n → ℝ) (f : Sample n) (a b : ℂ) :
    pairMinor (fun i => ((Q *ᵥ v) i:ℂ)) (spin Q f) a b =
    pairMinor (fun i => (v i:ℂ)) f a b := by
  have he : (fun i => ((Q *ᵥ v) i:ℂ)) = spinC Q *ᵥ (fun i => (v i:ℂ)) :=
    funext fun i => RingHom.map_mulVec (algebraMap ℝ ℂ) Q v i
  rw [he,pairMinor_rotate _ _ _ _ (spinC_orth Q hq) (spin_charMatrix Q hq f)]

def reducedPair (v : Fin (n+1) → ℝ) (f : Sample (n+1)) (a b : ℂ) :=
  (complexChar f).eval a * (complexChar f).eval b + colSq v * cofPair f a b

theorem rotate_inner (v : Fin (n+1) → ℝ)
    (g : (ℂ → ℂ) → (ℂ → ℂ → ℂ) → ℂ) :
    (∫ f, g (fun a => (complexChar f).eval a) (pairMinor (fun i => (v i:ℂ)) f) ∂law (n+1)) =
      ∫ f, g (fun a => (complexChar f).eval a) (reducedPair v f) ∂law (n+1) := by
  let r := Real.sqrt (v ⬝ᵥ v)
  have hr : r^2 = v ⬝ᵥ v := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
  have hc : (r:ℂ)^2 = colSq v := by
    rw [← Complex.ofReal_pow,hr]
    simp [colSq,dotProduct,sq]
  have hd : v ⬝ᵥ v = (Pi.single 0 r : Fin (n+1) → ℝ) ⬝ᵥ Pi.single 0 r := by
    rw [← hr]
    simp [dotProduct,Pi.single_apply,mul_ite,ite_mul,sq]
  obtain ⟨Q,hq,hv⟩ := match_vector _ _ hd
  have he : (fun i => ((Q *ᵥ v) i:ℂ)) = Pi.single 0 (r:ℂ) := by
    funext i
    rw [hv]
    simp [Pi.single_apply,apply_ite Complex.ofReal]
  conv_rhs => rw [← spin_law Q hq]
  apply integral_congr_ae
  refine ae_of_all _ fun f => ?_
  dsimp only
  have hp : reducedPair v (spin Q f) = pairMinor (fun i => (v i:ℂ)) f := by
    funext a b
    rw [← spin_pair Q hq,he,pairMinor_axis,hc]
    rfl
  simp only [hp,spin_char Q hq]

theorem column_slice (g : (ℂ → ℂ) → (ℂ → ℂ → ℂ) → ℂ)
    (hi : Integrable (fun f => g (fun a => (complexChar (subSample f)).eval a)
      (cofPair f)) (law (n+2))) :
    (∫ f, g (fun a => (complexChar (subSample f)).eval a) (cofPair f) ∂law (n+2)) =
      ∫ v, ∫ f, g (fun a => (complexChar f).eval a) (reducedPair v f)
        ∂law (n+1) ∂stdLaw (Fin (n+1)) := by
  have : IsProbabilityMeasure (stdLaw (Fin (n+2))) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (Fin (n+1))) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (Below (n+1))) := by unfold stdLaw; infer_instance
  have := law_prob (n+1)
  let G (y : Below (n+1) → ℝ) := g (fun a => (complexChar (subSample (attachRow y 0))).eval a)
    (cofPair (attachRow y 0))
  have he (y : Below (n+1) → ℝ) (x : Fin (n+2) → ℝ) :
      g (fun a => (complexChar (subSample (attachRow y x))).eval a) (cofPair (attachRow y x)) =
      G y := by
    have hp : cofPair (attachRow y x) = cofPair (attachRow y 0) := by
      funext a b
      simp only [cofPair,attach_cof y x]
    simp only [G,attach_sub y x,hp]
  have hg : Integrable G (stdLaw (Below (n+1))) := by
    apply (Integrable.comp_snd_iff (μ := stdLaw (Fin (n+2))) (by exact NeZero.ne _)).mp
    have h := mergeCoords_law (rowEquiv (n+1))
    have hj := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
    exact hj.congr (ae_of_all _ fun p => he p.2 p.1)
  rw [row_slice _ hi]
  simp_rw [he,integral_const,probReal_univ,one_smul]
  have l : MeasurePreserving (mergeCoords (lowEquiv (n+1)))
      ((stdLaw (Fin (n+1))).prod (law (n+1))) (stdLaw (Below (n+1))) :=
    mergeCoords_law (lowEquiv (n+1))
  have hl := (l.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
  simp only [Function.comp_def] at hl
  rw [← l.integral_comp',integral_prod _ hl]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  refine Eq.trans ?_ (rotate_inner v g)
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  let y := mergeCoords (lowEquiv (n+1)) (v,f)
  have hs : subSample (attachRow y 0) = f := by
    funext p
    rw [subSample,attach_low]
    exact mergeCoords_apply (lowEquiv (n+1)) v f (.inr p)
  have hv : (fun i => (attachRow y 0 (i.succ,0):ℂ)) = fun i => (v i:ℂ) := by
    funext i
    rw [attach_low]
    exact congrArg Complex.ofReal (mergeCoords_apply (lowEquiv (n+1)) v f (.inl i))
  change G y = _
  have hp : cofPair (attachRow y 0) = pairMinor (fun i => (v i:ℂ)) f := by
    funext a b
    rw [cofPair_minor,hv,hs]
  unfold G
  rw [hp,hs]

theorem mixed_inner (v : Fin (n+1) → ℝ) (a b c d : ℂ) :
    (∫ f, reducedPair v f a b * (complexChar f).eval c * (complexChar f).eval d ∂law (n+1)) =
      prodMean a b c d (n+1) + colSq v * lowerCof n a b c d := by
  have he (f : Sample (n+1)) : reducedPair v f a b * (complexChar f).eval c *
      (complexChar f).eval d = fourVal a b c d f + colSq v * cofTimes a b c d f := by
    unfold reducedPair fourVal cofTimes
    ring
  simp_rw [he]
  rw [integral_add (fourVal_int _ _ _ _) ((cofTimes_int _ _ _ _).const_mul _),
    integral_const_mul,lower_step]
  rfl

theorem mixed_step : MixedStep := by
  intro n a b c d
  have : IsProbabilityMeasure (stdLaw (Fin (n+1))) := by unfold stdLaw; infer_instance
  have h := column_slice (n := n) (fun P T => T a b * P c * P d)
    (((pair_mom a b).mul (sub_mom c)).mul (sub_mom d)).int
  refine h.trans ?_
  simp_rw [mixed_inner]
  rw [integral_add (integrable_const _) (colSq_mom.int.mul_const _),
    integral_mul_const,colSq_mean,integral_const,probReal_univ,one_smul,Nat.cast_succ]

theorem double_inner (v : Fin (n+1) → ℝ) (a b c d : ℂ) :
    (∫ f, reducedPair v f a b * reducedPair v f c d ∂law (n+1)) =
      prodMean a b c d (n+1) + colSq v * (lowerCof n a b c d + lowerCof n c d a b) +
        colSq v * colSq v * doubleCof n a b c d := by
  have he (f : Sample (n+1)) : reducedPair v f a b * reducedPair v f c d =
      fourVal a b c d f + colSq v * (cofTimes a b c d f + cofTimes c d a b f) +
        colSq v * colSq v * (cofPair f a b * cofPair f c d) := by
    unfold reducedPair fourVal cofTimes
    ring
  have h := ((cofTimes_int (n := n) a b c d).fun_add (cofTimes_int c d a b)).const_mul (colSq v)
  have h' := ((pair_mom (n := n) a b).mul (pair_mom c d)).int.const_mul (colSq v * colSq v)
  simp_rw [he]
  rw [integral_add ((fourVal_int _ _ _ _).fun_add h) h',integral_add (fourVal_int _ _ _ _) h,
    integral_const_mul,integral_const_mul,integral_add (cofTimes_int _ _ _ _) (cofTimes_int _ _ _ _),
    lower_step,lower_step]
  rfl

theorem double_step : DoubleStep := by
  intro n a b c d
  have : IsProbabilityMeasure (stdLaw (Fin (n+1))) := by unfold stdLaw; infer_instance
  have h := column_slice (n := n) (fun _ T => T a b * T c d)
    ((pair_mom a b).mul (pair_mom c d)).int
  refine h.trans ?_
  simp_rw [double_inner]
  have hi := (colSq_mom (n := n+1)).int.mul_const (lowerCof n a b c d + lowerCof n c d a b)
  rw [integral_add ((integrable_const _).fun_add hi) ((colSq_mom.mul colSq_mom).int.mul_const _),
    integral_add (integrable_const _) hi, integral_mul_const,integral_mul_const,colSq_mean,
    colSq_second,integral_const,probReal_univ,one_smul,Nat.cast_succ]
  ring

theorem fourth_moment : FourthMoment := fourth_of_cofactors row_step mixed_step double_step

theorem of_single_transfer (hp : PlaneTransfer) :
    Filter.Tendsto OMA.S_mo_445195.p Filter.atTop (nhds 0) :=
  of_complex_transfer hp fourth_moment

end Ginibre
end

/-! A fixed real row separating all the marked nonreal eigenvectors almost surely. -/
noncomputable section
open MeasureTheory Polynomial Matrix ComplexConjugate Set
namespace Ginibre

variable {n : ℕ}

def planeCross (f : Sample (n+1)) (z : ℂ) (i : Fin (n+1)) :=
  (cofactorCol f z i * conj (cofactorCol f z 0)).im

def projects (S : Set ℂ) (f : Sample (n+1)) (g : Sample (n+1)) : Prop :=
  ∀ z ∈ S, (complexChar f).eval z = 0 → ∑ i, g (0,i) * planeCross f z i ≠ 0

theorem projects_measurable {S : Set ℂ} (hS : IsCompact S) :
    MeasurableSet {p : Sample (n+1) × Sample (n+1) | projects S p.1 p.2} := by
  let := isCompact_iff_compactSpace.mp hS
  let E := (Sample (n+1) × Sample (n+1)) × S
  let A := fun p : E => charMatrix4 p.1.1 p.2
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    simp only [A,charMatrix4,Matrix.sub_apply,scalar_apply,diagonal_apply,Matrix.of_apply]
    split <;> unfold E <;> fun_prop
  have hc (i : Fin (n+1)) : Continuous (fun p : E => cofactorCol p.1.1 p.2 i) :=
    (ha.matrix_adjugate.matrix_elem i 0)
  have hh : Continuous (fun p : E => ∑ i, p.1.2 (0,i) * planeCross p.1.1 p.2 i) := by
    apply continuous_finsetSum
    intro i _
    exact (by fun_prop : Continuous (fun p : E => p.1.2 (0,i))).mul
      (Complex.continuous_im.comp ((hc i).mul (hc 0).star))
  have h := (isClosedMap_fst_of_compactSpace _ ((isClosed_eq ha.matrix_det
    (continuous_const (y := 0))).inter (isClosed_eq hh (continuous_const (y := 0))))).isOpen_compl
  convert h.measurableSet using 1
  ext p
  simp [projects, A, E,Set.mem_image, charMatrix4_det, Prod.exists,Subtype.exists]
  exact ⟨fun h x he hx => h x hx he,fun h x hx he => h x he hx⟩

theorem cross_witness (f : Sample (n+1))
    (h : IsCoprime (realChar f) (realChar (subSample f))) (z : ℂ)
    (hz : 0 < z.im) (he : (complexChar f).eval z = 0) :
    ∑ i, f (0,i) * planeCross f z i ≠ 0 := by
  have hn : cofactorCol f z 0 ≠ 0 := by
    rw [cofactor_zero]
    have hh : IsCoprime (complexChar f) (complexChar (subSample f)) :=
      h.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
    obtain ⟨a,b,hb⟩ := hh
    intro h0
    have := congrArg (eval z) hb
    simp [he,h0] at this
  rw [char_row,← cofactor_zero,sub_eq_zero] at he
  have hh := congrArg (fun x => (x * conj (cofactorCol f z 0)).im) he.symm
  rw [mul_assoc z,Complex.mul_conj,Finset.sum_mul,Complex.im_sum] at hh
  simp only [mul_assoc,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,zero_mul,add_zero] at hh
  simp only [planeCross,Complex.mul_im]
  rw [hh]
  exact mul_ne_zero hz.ne' (by rw [← Complex.sq_norm]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn))

theorem row_avoid (v : Fin (n+1) → ℝ) (f : Sample (n+1))
    (hf : ∑ i, f (0,i) * v i ≠ 0) :
    ∀ᵐ g ∂law (n+1), ∑ i, g (0,i) * v i ≠ 0 := by
  refine ae_from_slices (fun g => ∑ i, g (0,i)*v i) (by fun_prop) ?_ f hf
  intro x i
  refine ⟨∑ j, Function.update (C ∘ x) i X (0,j) * C (v j),fun t => ?_⟩
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (0,j) = i
  · simp [hj]; ring
  · simp [Function.update_of_ne hj]

theorem exists_direction (n : ℕ) {S : Set ℂ} (hS : IsCompact S)
    (hi : ∀ z ∈ S, 0 < z.im) :
    ∃ g : Sample (n+1), ∀ᵐ f ∂law (n+1), projects S f g := by
  have := law_prob (n+1)
  suffices ∀ᵐ f ∂law (n+1), ∀ᵐ g ∂law (n+1), projects S f g from
    ((Measure.ae_ae_comm (p := projects S) (projects_measurable hS)).mp this).exists
  filter_upwards [minor_coprime n] with f hf
  let s := (complexChar f).roots.toFinset
  have hh : ∀ᵐ g ∂law (n+1), ∀ z ∈ s, z ∈ S → (complexChar f).eval z = 0 →
      ∑ i, g (0,i)*planeCross f z i ≠ 0 := by
    apply (ae_ball_iff s.countable_toSet).mpr
    intro z _
    by_cases h : z ∈ S ∧ (complexChar f).eval z = 0
    · filter_upwards [row_avoid _ _ (cross_witness f hf z (hi z h.1) h.2)] with g hg
      exact fun _ _ => hg
    · exact ae_of_all _ fun _ hz he => (h ⟨hz,he⟩).elim
  filter_upwards [hh] with g hg
  intro z hz he
  exact hg z (Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero
    (Matrix.charpoly_monic _).ne_zero)).mpr he)) hz he

end Ginibre
end

noncomputable section
open MeasureTheory Matrix Real
open scoped Kronecker ENNReal
namespace Ginibre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gaussian_ortho (Q : Matrix ι ι ℝ) (hq : Qᵀ * Q = 1) :
    MeasurePreserving (fun f => Q *ᵥ f) (stdLaw ι) (stdLaw ι) := by
  have hm : Measurable (fun f => Q *ᵥ f) := Q.toLin'.toContinuousLinearMap.continuous.measurable
  have hd := ortho_abs_det Q hq
  have he (f : ι → ℝ) : stdDensity (Q *ᵥ f) = stdDensity f := by
    have h : (Q *ᵥ f) ⬝ᵥ (Q *ᵥ f) = f ⬝ᵥ f := by
      rw [dotProduct_mulVec,vecMul_mulVec,hq,vecMul_one]
    simp only [dotProduct,← sq] at h
    rw [stdDensity_formula,stdDensity_formula,h]
  refine ⟨hm,?_⟩
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hm,stdLaw_integral,stdLaw_integral]
  conv_rhs => rw [affine_area Q (abs_ne_zero.mp (hd.symm ▸ one_ne_zero)) 0]
  simp only [hd,ENNReal.ofReal_one,one_mul,add_zero,he]

theorem align_axis {v w : ι → ℝ} (o : ι) (ho : v o = w o) (h : v ⬝ᵥ v = w ⬝ᵥ w) :
    ∃ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 ∧ Q *ᵥ v = w ∧ ∀ i, Q i o = if i=o then 1 else 0 := by
  by_cases he : v = w
  · exact ⟨1, by simp, by simp [he],by simp [Matrix.one_apply]⟩
  let u := v-w
  have hn : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr he)
  have hh : u ⬝ᵥ u = 2*(u ⬝ᵥ v) := by
    unfold u
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,sub_dotProduct,dotProduct_comm v w,h]
    ring
  let a := 2/(u ⬝ᵥ u)
  have ha : a * (u ⬝ᵥ u) = 2 := div_mul_cancel₀ _ hn
  have hb : a * (u ⬝ᵥ v) = 1 := by rw [hh] at ha; linarith
  refine ⟨_,reflection_sq u a ha,?_,by simp [u,vecMulVec,ho,Matrix.one_apply]⟩
  rw [sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  funext i
  change v i - a * (u i * (u ⬝ᵥ v)) = w i
  rw [mul_left_comm,hb,mul_one]
  exact sub_sub_cancel _ _

variable {n : ℕ}

theorem conj_law (Q : Matrix (Fin n) (Fin n) ℝ) (hq : Qᵀ * Q = 1) :
    MeasurePreserving (spin Q) (law n) (law n) := by
  apply gaussian_ortho (Q ⊗ₖ Q)
  rw [show (Q ⊗ₖ Q)ᵀ = Qᵀ ⊗ₖ Qᵀ from rfl, ← mul_kronecker_mul,hq,one_kronecker_one]

theorem spin_cofactor (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hq : Qᵀ * Q = 1)
    (ho : ∀ i, Q i 0 = if i=0 then 1 else 0) (f : Sample (n+1)) (z : ℂ) :
    cofactorCol (spin Q f) z = spinC Q *ᵥ cofactorCol f z := by
  have h := adj_rotate (charMatrix4 f z) (spinC Q) (spinC_orth Q hq)
  rw [← spin_charMatrix Q hq] at h
  funext i
  have hc := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => A i 0) h
  change (charMatrix4 (spin Q f) z).adjugate i 0 =
    (spinC Q * (charMatrix4 f z).adjugate) i 0
  rw [← hc]
  simp [Matrix.mul_apply,spinC,ho,apply_ite Complex.ofReal,mul_ite]

theorem spin_cross (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hq : Qᵀ * Q = 1)
    (ho : ∀ i, Q i 0 = if i=0 then 1 else 0) (f : Sample (n+1)) (z : ℂ) :
    planeCross (spin Q f) z = Q *ᵥ planeCross f z := by
  have hr (j : Fin (n+1)) : Q 0 j = if j=0 then 1 else 0 := by
    have hh := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => A j 0) hq
    simpa [Matrix.mul_apply,ho,mul_ite,Matrix.one_apply] using hh
  have hc : cofactorCol (spin Q f) z 0 = cofactorCol f z 0 := by
    rw [spin_cofactor Q hq ho]
    simp [mulVec,dotProduct,spinC,hr,apply_ite Complex.ofReal,ite_mul]
  funext i
  rw [planeCross,hc,spin_cofactor Q hq ho]
  simp [planeCross,mulVec,dotProduct,spinC,Finset.sum_mul,Complex.im_sum,mul_assoc]

theorem plane_generic (k : ℕ) {S : Set ℂ} (hS : IsCompact S) (hi : ∀ z ∈ S, 0 < z.im) :
    ∀ᵐ f ∂law (k+2), ∀ z ∈ S, (complexChar f).eval z = 0 →
      planeCross f z (Fin.succ 0) ≠ 0 := by
  obtain ⟨g,hg⟩ := exists_direction (k+1) hS hi
  let v := fun i => if i=0 then 0 else g (0,i)
  let r := √(v ⬝ᵥ v)
  let w : Fin (k+2) → ℝ := Pi.single (Fin.succ 0) r
  have hw : w ⬝ᵥ w = v ⬝ᵥ v := by
    rw [show w ⬝ᵥ w = r^2 by simp [w,sq]]
    exact sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  obtain ⟨Q,hq,hv,ho⟩ := align_axis 0 (by simp [w,v]) hw
  filter_upwards [(conj_law Q hq).quasiMeasurePreserving.ae hg] with f hf
  intro z hz he
  have h := hf z hz (by rw [spin_char Q hq,he])
  have heq : ∑ i, g (0,i) * planeCross (spin Q f) z i =
      v ⬝ᵥ planeCross (spin Q f) z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : i = 0
    · simp [h0,v,planeCross,Complex.mul_conj]
    · simp [v,h0]
  rw [heq,spin_cross Q hq ho,← hv,dotProduct_mulVec,vecMul_mulVec,hq,vecMul_one,
    show w = Pi.single (Fin.succ 0) r from rfl,single_dotProduct] at h
  exact right_ne_zero_of_mul h

end Ginibre
end

/-! Graph coordinates for a marked plane with arbitrary top action. -/
noncomputable section
open Matrix ComplexConjugate MeasureTheory
open scoped ENNReal
namespace Ginibre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sylvester {K : Type} [CommRing K] (D : Matrix (Fin 2) (Fin 2) K) (B : Matrix ι ι K) :=
  fromBlocks (scalar ι (D 0 0) - B) (scalar ι (D 1 0))
    (scalar ι (D 0 1)) (scalar ι (D 1 1) - B)

theorem sylvester_diagonal (D : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix ι ι ℂ)
    (z w : ℂ) (h : D 1 0 ≠ 0) (hz : D.charpoly.eval z = 0)
    (hw : D 0 0+D 1 1 = z+w) :
    (sylvester D B).det = B.charpoly.eval z * B.charpoly.eval w := by
  rw [Matrix.eval_charpoly,det_fin_two] at hz
  simp [scalar_apply] at hz
  let r := (z-D 0 0)/D 1 0
  have hr : D 1 0*r = z-D 0 0 := mul_div_cancel₀ _ h
  have hr' : D 0 1 = (z-D 1 1)*r := by
    unfold r
    field_simp
    linear_combination -hz
  let T := fromBlocks (1 : Matrix ι ι ℂ) 0 (scalar ι r) (1 : Matrix ι ι ℂ)
  have ht : T.det = 1 := by simp [T]
  have he : sylvester D B * T = T * fromBlocks
      (scalar ι z - B) (scalar ι (D 1 0)) 0 (scalar ι w - B) := by
    unfold T sylvester
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.sub_mul, Matrix.mul_sub, ← map_mul]
    rw [hr,hr', (scalar_commute r (fun _ => Commute.all _ _) B).eq,
      mul_comm r (D 1 0),hr, mul_comm r z, sub_mul, map_sub]
    congr 1
    · abel
    · simp
    · rw [map_sub]; abel
    · rw [show w = D 0 0 + D 1 1 - z by linear_combination -hw, map_sub, map_add]
      abel
  have hh := congrArg Matrix.det he
  rw [det_mul,det_mul,ht,mul_one,one_mul,det_fromBlocks_zero₂₁] at hh
  rw [hh, Matrix.eval_charpoly, Matrix.eval_charpoly]

theorem sylvester_factor (D : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix ι ι ℝ)
    (z : ℂ) (hi : 0 < z.im) (hz : (D.map (algebraMap ℝ ℂ)).charpoly.eval z = 0) :
    (sylvester D B).det = ‖(B.map (algebraMap ℝ ℂ)).charpoly.eval z‖^2 := by
  have h := hz
  rw [Matrix.eval_charpoly,det_fin_two] at h
  simp [scalar_apply] at h
  have hn : (D.map (algebraMap ℝ ℂ)) 1 0 ≠ 0 := by
    intro hh
    simp at hh
    simp [hh] at h
    rcases h with h|h <;> have he := congrArg Complex.im h <;> simp at he <;> linarith
  have ht : D.map (algebraMap ℝ ℂ) 0 0+D.map (algebraMap ℝ ℂ) 1 1 = z+conj z := by
    have hr := congrArg Complex.im h
    simp at hr
    apply Complex.ext
    · simp
      apply mul_right_cancel₀ hi.ne'
      linear_combination -hr
    · simp
  have hc : (B.map (algebraMap ℝ ℂ)).charpoly.eval (conj z) =
      conj ((B.map (algebraMap ℝ ℂ)).charpoly.eval z) := by
    rw [← Polynomial.eval_map_apply, Matrix.charpoly_map, Polynomial.map_map]
    congr 2
    ext
    simp
  apply Complex.ofReal_injective
  change algebraMap ℝ ℂ (sylvester D B).det = _
  rw [RingHom.map_det]
  have hm : (sylvester D B).map (algebraMap ℝ ℂ) =
      sylvester (D.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) := by
    ext i j
    cases i <;> cases j <;> simp [sylvester,scalar_apply,diagonal_apply,apply_ite] <;> split <;> grind
  change ((sylvester D B).map (algebraMap ℝ ℂ)).det = _
  rw [hm,sylvester_diagonal _ _ z (conj z) hn hz ht,hc,Complex.mul_conj,Complex.sq_norm]

abbrev PairIndex (ι : Type) := (Fin 2 ⊕ Fin 2) ⊕ (ι ⊕ ι)

def twice {κ : Type} (A : Matrix ι κ ℝ) := fromBlocks A 0 0 A

def planeJac (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix ι (Fin 2) ℝ) :=
  fromBlocks (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (-(twice W)) (twice V) (sylvester D B)

theorem planeJac_det (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix ι (Fin 2) ℝ) :
    (planeJac W B D V).det = (sylvester D (B-V*W)).det := by
  rw [planeJac,det_fromBlocks_one₁₁, Matrix.mul_neg, sub_neg_eq_add]
  congr 1
  unfold twice sylvester
  rw [fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;> simp <;> ring

end Ginibre
end

noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace Ginibre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def planeD (z : PairIndex ι → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => z (.inl (if j=0 then .inl i else .inr i))

def planeV (z : PairIndex ι → ℝ) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i j => z (.inr (if j=0 then .inl i else .inr i))

def packPlane (D : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix ι (Fin 2) ℝ) : PairIndex ι → ℝ :=
  Sum.elim (Sum.elim (fun i => D i 0) (fun i => D i 1))
    (Sum.elim (fun i => V i 0) (fun i => V i 1))

def planeColumn (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ) (z : PairIndex ι → ℝ) :=
  packPlane (planeD z - W * planeV z) (planeV z * planeD z - B * planeV z)

omit [DecidableEq ι] in
theorem planeColumn_smooth (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ) :
    ContDiff ℝ 1 (planeColumn W B) := by
  apply contDiff_pi.mpr
  rintro ((i|i)|(i|i)) <;>
    simp [planeColumn,packPlane,Matrix.mul_apply,planeD,planeV] <;> fun_prop

theorem planeJac_apply (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix ι (Fin 2) ℝ) (z : PairIndex ι → ℝ) :
    planeJac W B D V *ᵥ z =
      packPlane (planeD z - W * planeV z) (V * planeD z + planeV z * D - B * planeV z) := by
  funext i
  rcases i with ((i|i)|(i|i)) <;>
    simp [planeJac, packPlane, twice, sylvester, planeD, planeV,
      Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply, scalar_apply,diagonal_apply,ite_mul,sub_mul,Finset.sum_sub_distrib] <;> ring

theorem planeColumn_deriv (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)
    (z : PairIndex ι → ℝ) :
    HasFDerivAt (planeColumn W B)
      (planeJac W B (planeD z) (planeV z)).toLin'.toContinuousLinearMap z := by
  have top (i j : Fin 2) := (hasFDerivAt_apply (𝕜 := ℝ)
    (Sum.inl (if j=0 then Sum.inl i else Sum.inr i) : PairIndex ι) z).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ =>
       (hasFDerivAt_apply (𝕜 := ℝ) (.inr (if j=0 then .inl l else .inr l) : PairIndex ι)
        z).const_mul (W i l))
  have bot (i : ι) (j : Fin 2) := (HasFDerivAt.fun_sum (u := Finset.univ) fun l : Fin 2 =>
    fun _ => (hasFDerivAt_apply (𝕜 := ℝ)
      (Sum.inr (if l=0 then Sum.inl i else Sum.inr i) : PairIndex ι) z).mul
        (hasFDerivAt_apply (𝕜 := ℝ)
          (.inl (if j=0 then .inl l else .inr l) : PairIndex ι) z)).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ =>
       (hasFDerivAt_apply (𝕜 := ℝ) (.inr (if j=0 then .inl l else .inr l) : PairIndex ι)
        z).const_mul (B i l))
  apply hasFDerivAt_pi''
  rintro ((i|i)|(i|i))
  · convert! top i 0 using 1
    ext w
    simp [planeJac_apply, packPlane, planeD, planeV, Matrix.mul_apply]
  · convert! top i 1 using 1
    ext w
    simp [planeJac_apply, packPlane, planeD, planeV, Matrix.mul_apply]
  · convert! bot i 0 using 1
    ext w
    simp [planeJac_apply, packPlane, planeD, planeV, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · convert! bot i 1 using 1
    ext w
    simp [planeJac_apply, packPlane, planeD, planeV, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem planeColumn_det (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)
    (z : PairIndex ι → ℝ) (x : ℂ) (hi : 0 < x.im)
    (hx : ((planeD z).map (algebraMap ℝ ℂ)).charpoly.eval x = 0) :
    (fderiv ℝ (planeColumn W B) z).det =
      ‖((B-planeV z*W).map (algebraMap ℝ ℂ)).charpoly.eval x‖^2 := by
  rw [(planeColumn_deriv W B z).fderiv, ContinuousLinearMap.det]
  change LinearMap.det (planeJac W B (planeD z) (planeV z)).toLin' = _
  rw [LinearMap.det_toLin',planeJac_det,sylvester_factor _ _ x hi hx]

theorem planeColumn_area (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)
    (x : (PairIndex ι → ℝ) → ℂ) {g : (PairIndex ι → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (hx : ∀ z, g z ≠ 0 → 0 < (x z).im ∧
      ((planeD z).map (algebraMap ℝ ℂ)).charpoly.eval (x z) = 0) :
    (∫⁻ y, fiberMass (planeColumn W B) g (regularSet (planeColumn W B)) y) =
      ∫⁻ z, ENNReal.ofReal (‖((B-planeV z*W).map (algebraMap ℝ ℂ)).charpoly.eval (x z)‖^2) *
        g z := by
  rw [regular_area volume (planeColumn_smooth W B) hg]
  refine lintegral_congr fun z => ?_
  by_cases h : g z = 0
  · simp [h]
  · rw [planeColumn_det W B z (x z) (hx z h).1 (hx z h).2,abs_of_nonneg (sq_nonneg _)]

end Ginibre
end

/-! For simple spectrum, a prescribed upper half-plane root occurs at most once in the chart. -/
noncomputable section
open Matrix Polynomial MeasureTheory Set
open scoped ENNReal
namespace Ginibre

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem unpack_D (D : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix ι (Fin 2) ℝ) :
    planeD (packPlane D V) = D := by
  ext i j
  fin_cases j <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem unpack_V (D : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix ι (Fin 2) ℝ) :
    planeV (packPlane D V) = V := by
  ext i j
  fin_cases j <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem repack_plane (z : PairIndex ι → ℝ) : packPlane (planeD z) (planeV z) = z := by
  funext i
  rcases i with ((i|i)|(i|i)) <;> rfl

def planeMatrix (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ) (c : PairIndex ι → ℝ) :=
  fromBlocks (planeD c) W (planeV c) B

def charC {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) :=
  (A.map (algebraMap ℝ ℂ)).charpoly

variable (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)

omit [DecidableEq ι] in
theorem plane_matrix_column (z : PairIndex ι → ℝ) :
    planeMatrix W B (planeColumn W B z) = graphBlock (planeD z) (planeV z) W B := by
  rw [planeMatrix,planeColumn,unpack_D,unpack_V]
  rfl

theorem plane_factorization (z : PairIndex ι → ℝ) :
    charC (planeMatrix W B (planeColumn W B z)) =
      charC (planeD z) * charC (B-planeV z*W) := by
  simp only [plane_matrix_column,charC,Matrix.charpoly_map,graph_charpoly,Polynomial.map_mul]

theorem residual_nonzero {z : PairIndex ι → ℝ} {x : ℂ}
    (hs : (charC (planeMatrix W B (planeColumn W B z))).Separable)
    (hz : (charC (planeD z)).eval x = 0) :
    (charC (B-planeV z*W)).eval x ≠ 0 := by
  rw [plane_factorization] at hs
  intro h
  obtain ⟨a,b,he⟩ := hs
  have := congrArg (eval x) he
  simp [derivative_mul,hz,h] at this

theorem plane_is_regular {z : PairIndex ι → ℝ} {x : ℂ} (hi : 0 < x.im)
    (hs : (charC (planeMatrix W B (planeColumn W B z))).Separable)
    (hz : (charC (planeD z)).eval x = 0) :
    z ∈ regularSet (planeColumn W B) := by
  change (fderiv ℝ (planeColumn W B) z).det ≠ 0
  rw [planeColumn_det W B z x hi hz]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (residual_nonzero W B hs hz))

theorem plane_unique {z y : PairIndex ι → ℝ} {x : ℂ} (hi : 0 < x.im)
    (hs : (charC (planeMatrix W B (planeColumn W B z))).Separable)
    (hz : (charC (planeD z)).eval x = 0) (hy : (charC (planeD y)).eval x = 0)
    (he : planeColumn W B y = planeColumn W B z) : y = z := by
  have hd : (planeJac W B (planeD y) (planeV z)).det ≠ 0 := by
    rw [planeJac_det,sylvester_factor _ _ x hi hy]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (residual_nonzero W B hs hz))
  have hj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have ht := congrArg planeD he
  have hb := congrArg planeV he
  simp only [planeColumn,unpack_D,unpack_V] at ht hb
  let u := packPlane (planeD y-planeD z) (planeV y-planeV z)
  have hu : u = 0 := by
    apply hj
    rw [planeJac_apply,mulVec_zero]
    unfold u
    rw [unpack_D,unpack_V,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub]
    have h1 : planeD y - planeD z - (W*planeV y - W*planeV z) = 0 := by
      linear_combination (norm := abel) ht
    have h2 : planeV z*planeD y - planeV z*planeD z +
        (planeV y*planeD y-planeV z*planeD y) - (B*planeV y-B*planeV z) = 0 := by
      linear_combination (norm := abel) hb
    rw [h1,h2]
    funext i
    rcases i with ((i|i)|(i|i)) <;> rfl
  have h1 := congrArg planeD hu
  have h2 := congrArg planeV hu
  rw [show planeD (0 : PairIndex ι → ℝ) = 0 from rfl] at h1
  rw [show planeV (0 : PairIndex ι → ℝ) = 0 from rfl] at h2
  simp only [u,unpack_D,unpack_V,sub_eq_zero] at h1 h2
  rw [← repack_plane y,h1,h2,repack_plane]

end Ginibre
end

noncomputable section
open Matrix Polynomial
namespace Ginibre

variable {k : ℕ}

def planeIndex (k : ℕ) : Fin 2 ⊕ Fin k ≃ Fin (k+2) where
  toFun := Sum.elim (Fin.cases 0 (fun _ => Fin.succ 0)) (fun i => i.succ.succ)
  invFun := Fin.cases (.inl 0) (Fin.cases (.inl 1) Sum.inr)
  left_inv := by
    rintro (i|i)
    · fin_cases i <;> rfl
    · simp
  right_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl

def realPair {ι : Type} (u : ι → ℂ) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i j => if j=0 then (u i).re else (u i).im

def realAction (z : ℂ) := !![z.re,z.im;-z.im,z.re]

theorem realAction_root (z : ℂ) : (charC (realAction z)).eval z = 0 := by
  rw [charC,Matrix.eval_charpoly,det_fin_two]
  simp [realAction,scalar_apply]
  apply Complex.ext <;> simp

theorem cofactor_frame {n : ℕ} (f : Sample (n+1)) (z : ℂ) (hz : (complexChar f).eval z = 0) :
    (Matrix.of fun i j => f (i,j)) * realPair (cofactorCol f z) =
      realPair (cofactorCol f z) * realAction z := by
  ext i j
  have hh := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => M i 0)
    (mul_adjugate (charMatrix4 f z))
  rw [charMatrix4_det,hz,zero_smul] at hh
  have h : ∑ l, (f (i,l):ℂ) * cofactorCol f z l = z * cofactorCol f z i := by
    simp only [charMatrix4,Matrix.mul_apply,Matrix.sub_apply,scalar_apply,diagonal_apply,
      Matrix.of_apply,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Matrix.zero_apply,sub_eq_zero] at hh
    exact hh.symm
  fin_cases j
  · simpa [Matrix.mul_apply,realPair,realAction,Fin.sum_univ_two,Complex.re_sum,
      sub_eq_add_neg,mul_comm] using congrArg Complex.re h
  · simpa [Matrix.mul_apply,realPair,realAction,Fin.sum_univ_two,Complex.im_sum,
      mul_comm,add_comm] using congrArg Complex.im h

theorem frame_to_graph {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ) (c : PairIndex ι → ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix ι (Fin 2) ℝ) (z : ℂ)
    (hp : P.det ≠ 0)
    (ht : planeD c * P + W * L = P * realAction z)
    (hb : planeV c * P + B * L = L * realAction z) :
    ∃ u, planeColumn W B u = c ∧ (charC (planeD u)).eval z = 0 := by
  let _ := Matrix.invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hp)
  let D := P * realAction z * ⅟P
  let V := L * ⅟P
  have hD : D - W * V = planeD c := by
    unfold D V
    rw [← ht,Matrix.add_mul,Matrix.mul_invOf_cancel_right,Matrix.mul_assoc,add_sub_cancel_right]
  have hV : V * D - B * V = planeV c := by
    unfold D V
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.invOf_mul_cancel_right,
      ← hb,Matrix.add_mul,Matrix.mul_invOf_cancel_right,Matrix.mul_assoc,add_sub_cancel_right]
  refine ⟨packPlane D V,?_,?_⟩
  · rw [planeColumn,unpack_D,unpack_V,hD,hV,repack_plane]
  · rw [unpack_D,charC,Matrix.charpoly_map]
    unfold D
    rw [charpoly_mul_comm,← Matrix.mul_assoc,invOf_mul_self,Matrix.one_mul,← Matrix.charpoly_map]
    exact realAction_root z

theorem plane_exists (W : Matrix (Fin 2) (Fin k) ℝ) (B : Matrix (Fin k) (Fin k) ℝ)
    (c : PairIndex (Fin k) → ℝ) (f : Sample (k+2))
    (ha : ∀ i j, f (planeIndex k i,planeIndex k j) = planeMatrix W B c i j)
    (z : ℂ) (hz : (complexChar f).eval z = 0) (hc : planeCross f z (Fin.succ 0) ≠ 0) :
    ∃ u, planeColumn W B u = c ∧ (charC (planeD u)).eval z = 0 := by
  let R := realPair (cofactorCol f z)
  let P := Matrix.of fun i j => R (planeIndex k (.inl i)) j
  let L := Matrix.of fun i j => R (planeIndex k (.inr i)) j
  have hp : P.det ≠ 0 := by
    rw [det_fin_two]
    change (cofactorCol f z 0).re * (cofactorCol f z (Fin.succ 0)).im -
      (cofactorCol f z 0).im * (cofactorCol f z (Fin.succ 0)).re ≠ 0
    simp only [Fin.succ_zero_eq_one]
    simp [planeCross] at hc
    convert hc using 2
    ring
  have h (i : Fin 2 ⊕ Fin k) (j : Fin 2) :=
    congrArg (fun A : Matrix (Fin (k+2)) (Fin 2) ℝ => A (planeIndex k i) j) (cofactor_frame f z hz)
  have h' (i : Fin 2 ⊕ Fin k) (j : Fin 2) :
      ∑ l, f (planeIndex k i,planeIndex k l) * R (planeIndex k l) j =
        (R * realAction z) (planeIndex k i) j := by
    rw [Equiv.sum_comp (planeIndex k) (fun l => f (planeIndex k i,l) * R l j)]
    exact h i j
  apply frame_to_graph W B c P L z hp
  · ext i j
    simpa only [Fintype.sum_sum_type,ha,planeMatrix,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      Matrix.add_apply,Matrix.mul_apply,P,L,R,Matrix.of_apply] using h' (.inl i) j
  · ext i j
    simpa only [Fintype.sum_sum_type,ha,planeMatrix,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.add_apply,Matrix.mul_apply,P,L,R,Matrix.of_apply] using h' (.inr i) j

end Ginibre
end

noncomputable section
open Matrix Polynomial MeasureTheory Set Real
open scoped ENNReal
namespace Ginibre

def planePoint (D : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ⟨D.trace/2,√(D.det-(D.trace/2)^2)⟩

theorem planePoint_cont : Continuous planePoint :=
  by
    have he (D : Matrix (Fin 2) (Fin 2) ℝ) : planePoint D =
        (D.trace/2:ℝ) + (√(D.det-(D.trace/2)^2):ℝ)*Complex.I := (Complex.re_add_im (planePoint D)).symm
    rw [show planePoint = _ from funext he]
    fun_prop

theorem planePoint_spec (D : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) (hi : 0 < z.im) :
    (charC D).eval z = 0 ↔ planePoint D = z := by
  rw [charC,Matrix.eval_charpoly,det_fin_two]
  simp only [Complex.ext_iff]
  simp [scalar_apply,planePoint,Matrix.trace,Matrix.diag,Fin.sum_univ_two,det_fin_two]
  constructor
  · rintro ⟨hr,hm⟩
    have ht : (D 0 0+D 1 1)/2 = z.re := by
      apply mul_right_cancel₀ hi.ne'
      linear_combination -hm/2
    refine ⟨ht,?_⟩
    rw [ht,← sqrt_sq hi.le]
    congr 1
    linear_combination hr + 2*z.re*ht
  · rintro ⟨ht,hy⟩
    rw [ht] at hy
    have hn : 0 ≤ D 0 0 * D 1 1 - D 0 1 * D 1 0 - z.re^2 := (sqrt_pos.mp (hy.symm ▸ hi)).le
    have hh := sq_sqrt hn
    rw [hy] at hh
    constructor
    · linear_combination -hh - 2*z.re*ht
    · linear_combination -2*z.im*ht

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)
variable (S : Set ℂ) (hi : ∀ z ∈ S, 0 < z.im)
include hi

theorem plane_fiber_sum (c : PairIndex ι → ℝ)
    (hs : (charC (planeMatrix W B c)).Separable)
    (hx : ∀ z ∈ S, (charC (planeMatrix W B c)).eval z = 0 →
      ∃ u, planeColumn W B u = c ∧ (charC (planeD u)).eval z = 0)
    (g : (PairIndex ι → ℝ) → ℂ → ℝ≥0∞) :
    fiberMass (planeColumn W B)
        (fun u => S.indicator (g (planeColumn W B u)) (planePoint (planeD u)))
        (regularSet (planeColumn W B)) c =
      ∑ z ∈ (charC (planeMatrix W B c)).roots.toFinset, S.indicator (g c) z := by
  classical
  have hn : charC (planeMatrix W B c) ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  let T := regularSet (planeColumn W B) ∩ planeColumn W B ⁻¹' {c}
  let F := fun u : PairIndex ι → ℝ => planePoint (planeD u)
  unfold fiberMass
  rw [← ENNReal.tsum_fiberwise _ F]
  rw [tsum_eq_sum (s := (charC (planeMatrix W B c)).roots.toFinset)]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def] at hz
    by_cases h : z ∈ S
    · obtain ⟨u,hu,hr⟩ := hx z h hz
      have he : F u = z := (planePoint_spec _ z (hi _ h)).mp hr
      have hs' : (charC (planeMatrix W B (planeColumn W B u))).Separable := by rw [hu]; exact hs
      have ht : u ∈ T := ⟨plane_is_regular W B (hi _ h) hs' hr,hu⟩
      rw [tsum_eq_single (⟨u,he⟩ : ↥(F ⁻¹' {z}))]
      · rw [indicator_of_mem ht]
        change S.indicator (g (planeColumn W B u)) (F u) = _
        rw [hu,he]
      · intro y hy
        apply indicator_of_notMem
        intro hT
        exact hy (Subtype.ext (plane_unique W B (hi _ h) hs' hr
          ((planePoint_spec _ z (hi _ h)).mpr y.property)
          ((show planeColumn W B y = c from hT.2).trans hu.symm)))
    · rw [indicator_of_notMem h]
      refine ENNReal.tsum_eq_zero.mpr fun y => ?_
      by_cases ht : y.val ∈ T
      · rw [indicator_of_mem ht]
        exact indicator_of_notMem (show F y ∉ S by rw [show F y = z from y.property]; exact h) _
      · exact indicator_of_notMem ht _
  · intro z hz
    refine ENNReal.tsum_eq_zero.mpr fun y => ?_
    by_cases ht : y.val ∈ T
    · rw [indicator_of_mem ht]
      apply indicator_of_notMem
      intro h
      have he : F y = z := y.property
      change F y ∈ S at h
      rw [he] at h
      apply hz
      rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def,
        ← (show planeColumn W B y = c from ht.2),plane_factorization,eval_mul,
        (planePoint_spec _ z (hi _ h)).mpr he,zero_mul]
    · exact indicator_of_notMem ht _

end Ginibre
end

/-! Gaussian disintegration over the two marked columns. -/
noncomputable section
open Matrix MeasureTheory Filter Set Polynomial
open scoped ENNReal
namespace Ginibre

abbrev PlaneFree (k : ℕ) := (Fin 2 ⊕ Fin k) × Fin k

def twoCols (ι : Type) : ι ⊕ ι ≃ ι × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun p := if p.2=0 then .inl p.1 else .inr p.1
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl

def planeEntry (k : ℕ) : PairIndex (Fin k) ⊕ PlaneFree k ≃ Fin (k+2) × Fin (k+2) :=
  let e := (Equiv.sumCongr (twoCols (Fin 2)) (twoCols (Fin k))).trans
    (Equiv.sumProdDistrib _ _ _).symm
  ((Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodCongr (planeIndex k) (planeIndex k))

variable {k : ℕ}

def planeW (Y : PlaneFree k → ℝ) := Matrix.of fun i j => Y (.inl i,j)
def planeB (Y : PlaneFree k → ℝ) := Matrix.of fun i j => Y (.inr i,j)

theorem plane_entry_apply (c : PairIndex (Fin k) → ℝ) (Y : PlaneFree k → ℝ)
    (i j : Fin 2 ⊕ Fin k) :
    mergeCoords (planeEntry k) (c,Y) (planeIndex k i,planeIndex k j) =
      planeMatrix (planeW Y) (planeB Y) c i j := by
  rcases j with j|j
  · rcases i with i|i
    · fin_cases j
      · exact mergeCoords_apply (planeEntry k) c Y (.inl (.inl (.inl i)))
      · exact mergeCoords_apply (planeEntry k) c Y (.inl (.inl (.inr i)))
    · fin_cases j
      · exact mergeCoords_apply (planeEntry k) c Y (.inl (.inr (.inl i)))
      · exact mergeCoords_apply (planeEntry k) c Y (.inl (.inr (.inr i)))
  · cases i <;> exact mergeCoords_apply (planeEntry k) c Y (.inr (_,j))

theorem plane_entry_char (c : PairIndex (Fin k) → ℝ) (Y : PlaneFree k → ℝ) :
    complexChar (mergeCoords (planeEntry k) (c,Y)) =
      charC (planeMatrix (planeW Y) (planeB Y) c) := by
  rw [complexChar,realChar,charC,Matrix.charpoly_map,← charpoly_reindex (planeIndex k).symm]
  congr 2
  ext i j
  exact plane_entry_apply c Y i j

theorem plane_entry_regular (k : ℕ) {S : Set ℂ} (hS : IsCompact S)
    (hi : ∀ z ∈ S, 0 < z.im) :
    ∀ᵐ Y ∂stdLaw (PlaneFree k), ∀ᵐ c ∂volume,
      let p := charC (planeMatrix (planeW Y) (planeB Y) c)
      p.Separable ∧ ∀ z ∈ S, p.eval z = 0 →
        ∃ u, planeColumn (planeW Y) (planeB Y) u = c ∧ (charC (planeD u)).eval z = 0 := by
  have : IsProbabilityMeasure (stdLaw (PlaneFree k)) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (PairIndex (Fin k))) := by unfold stdLaw; infer_instance
  have he := (mergeCoords_law (planeEntry k)).comp
    (Measure.measurePreserving_swap (μ := stdLaw (PlaneFree k)) (ν := stdLaw (PairIndex (Fin k))))
  have hh := he.quasiMeasurePreserving.ae ((simple_spectrum (k+2)).and (plane_generic k hS hi))
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with Y hY
  apply Eventually.filter_mono (stdLaw_dom _).ae_le
  filter_upwards [hY] with c hc
  obtain ⟨hs,hg⟩ := hc
  dsimp only
  constructor
  · change (spectrumOf (mergeCoords (planeEntry k) (c,Y))).Nodup at hs
    unfold spectrumOf OMA.S_mo_445195.eigs at hs
    rw [Matrix.charpoly_map] at hs
    change (complexChar (mergeCoords (planeEntry k) (c,Y))).roots.Nodup at hs
    rw [plane_entry_char] at hs
    exact (nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero (IsAlgClosed.splits _)).mp hs
  · intro z hz hz'
    rw [← plane_entry_char] at hz'
    exact plane_exists _ _ _ _ (plane_entry_apply c Y) z hz' (hg z hz hz')

def planeMark (u : PairIndex (Fin k) → ℝ) := planePoint (planeD u)

theorem planeMark_meas : Measurable (planeMark (k := k)) := by
  have hd : Continuous (planeD (ι := Fin k)) := continuous_matrix fun _ _ => continuous_apply _
  exact (planePoint_cont.comp hd).measurable

theorem gaussian_plane {S : Set ℂ} (hS : IsCompact S) (hi : ∀ z ∈ S, 0 < z.im)
    (g : Sample (k+2) → ℂ → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (hm : AEMeasurable (fun f => ∑ z ∈ (complexChar f).roots.toFinset, S.indicator (g f) z)
      (law (k+2))) :
    (∫⁻ f, ∑ z ∈ (complexChar f).roots.toFinset, S.indicator (g f) z ∂law (k+2)) =
      ∫⁻ Y, ∫⁻ u, ENNReal.ofReal (‖(charC (planeB Y - planeV u * planeW Y)).eval
        (planeMark u)‖^2) * (stdDensity (planeColumn (planeW Y) (planeB Y) u) *
          S.indicator (g (mergeCoords (planeEntry k)
            (planeColumn (planeW Y) (planeB Y) u,Y))) (planeMark u)) ∂volume ∂stdLaw (PlaneFree k) := by
  refine (mergeCoords_slice (planeEntry k) _ hm).trans ?_
  apply lintegral_congr_ae
  filter_upwards [plane_entry_regular k hS hi] with Y hY
  let L := planeColumn (planeW Y) (planeB Y)
  let H := fun u => stdDensity (L u) *
    S.indicator (g (mergeCoords (planeEntry k) (L u,Y))) (planeMark u)
  have hL : Measurable L := (planeColumn_smooth _ _).continuous.measurable
  have hH : Measurable H := by
    apply (stdDensity_meas.comp hL).mul
    have ha := hg.comp (((mergeCoords (planeEntry k)).measurable.comp
      (hL.prodMk (measurable_const (a := Y)))).prodMk planeMark_meas)
    convert ha.indicator (planeMark_meas (k := k) hS.measurableSet) using 1
    funext u
    by_cases hu : planeMark u ∈ S
    · rw [indicator_of_mem hu,indicator_of_mem (show u ∈ planeMark ⁻¹' S from hu)]
      rfl
    · rw [indicator_of_notMem hu,indicator_of_notMem (show u ∉ planeMark ⁻¹' S from hu)]
  refine Eq.trans ?_ (planeColumn_area (planeW Y) (planeB Y) planeMark hH ?_)
  · apply lintegral_congr_ae
    filter_upwards [hY] with c hc
    rw [plane_entry_char,Finset.mul_sum]
    have he := plane_fiber_sum _ _ S hi c hc.1 hc.2 (fun v z =>
      stdDensity v * g (mergeCoords (planeEntry k) (v,Y)) z)
    have hmul (a : ℝ≥0∞) (b : ℂ → ℝ≥0∞) (z : ℂ) :
        a * S.indicator b z = S.indicator (fun x => a * b x) z := by
      by_cases hz : z ∈ S <;> simp [hz]
    simp_rw [hmul]
    exact he.symm
  · intro u hu
    have hz : planeMark u ∈ S := by
      by_contra hn
      exact hu (by simp [hn])
    exact ⟨hi _ hz,(planePoint_spec _ _ (hi _ hz)).mpr rfl⟩

end Ginibre
end

/-! Two successive Gaussian slices for the volume of a plane graph. -/
noncomputable section
open MeasureTheory Real Set Matrix
open scoped ENNReal
namespace Ginibre

variable {k : ℕ}

def extraSlice (t : ℝ) (v : Fin k → ℝ) := t * graphSlice t v

theorem extra_vertical (v : Fin k → ℝ) :
    (∫ t in Ioi 0, extraSlice t v) = normalizer (k+1) / graphRadius v ^ (k+2) := by
  have hr := graphRadius_pos v
  have he : (fun t => extraSlice t v) = fun t =>
      radial (k+1) (graphRadius v*t) / (graphRadius v)^(k+1) := by
    funext t
    rw [extraSlice, graphSlice, radial, mul_pow]
    field_simp
    rw [pow_succ]
    ring
  rw [he, integral_div, integral_comp_mul_left_Ioi _ _ hr, mul_zero,
    smul_eq_mul, normalizer, pow_succ _ (k+1)]
  field_simp

theorem extra_horizontal (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ v : Fin k → ℝ, extraSlice t v) = radial 1 t * √(2*π)^k := by
  unfold extraSlice
  rw [integral_const_mul,graphSlice_horizontal k ht]
  simp [radial,mul_assoc]

theorem extra_volume (k : ℕ) :
    (∫ v : Fin k → ℝ, 1 / graphRadius v ^ (k+2)) =
      normalizer 1 * √(2*π)^k / normalizer (k+1) := by
  have hi : Integrable (Function.uncurry (extraSlice (k := k)))
      ((volume.restrict (Ioi 0)).prod volume) := by
    apply (integrable_prod_iff (by
      apply Continuous.aestronglyMeasurable
      unfold Function.uncurry extraSlice graphSlice graphRadius
      fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      by_contra hn
      have h := integral_undef hn
      change (∫ v : Fin k → ℝ, extraSlice t v) = 0 at h
      rw [extra_horizontal k ht, radial] at h
      exact (by have : 0 < t := ht; positivity :
        0 < t^1 * exp (-(1/2)*t^2) * √(2*π)^k).ne' h
    · refine (((radial_integrable 1).mul_const (√(2*π)^k)).integrableOn).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      rw [← extra_horizontal k ht]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => (Real.norm_of_nonneg
        (show 0 ≤ extraSlice t v by have : 0 < t := ht; unfold extraSlice graphSlice; positivity)).symm
  have eq := integral_integral_swap hi
  simp_rw [extra_vertical] at eq
  have he : (∫ t in Ioi 0, ∫ v : Fin k → ℝ, extraSlice t v) =
      normalizer 1 * √(2*π)^k := by
    rw [normalizer, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => extra_horizontal k ht
  rw [he] at eq
  apply (eq_div_iff (normalizer_pos (k+1)).ne').mpr
  rw [eq, ← integral_mul_const]
  simp_rw [one_div, inv_mul_eq_div]

theorem radial_graph_mass (k j : ℕ) (hj : j = 0 ∨ j = 1) :
    (∫⁻ v : Fin k → ℝ, ENNReal.ofReal (1 / graphRadius v ^ (k+j+1))) =
      ENNReal.ofReal (normalizer j * √(2*π)^k / normalizer (k+j)) := by
  have he : (∫ v : Fin k → ℝ, 1 / graphRadius v ^ (k+j+1)) =
      normalizer j * √(2*π)^k / normalizer (k+j) := by
    rcases hj with rfl|rfl
    · exact graph_volume k
    · exact extra_volume k
  have hi : Integrable (fun v : Fin k → ℝ => 1 / graphRadius v ^ (k+j+1)) := by
    by_contra h
    rw [integral_undef h] at he
    have := normalizer_pos j
    have := normalizer_pos (k+j)
    exact (by positivity : 0 < normalizer j * √(2*π)^k / normalizer (k+j)).ne he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v => by
    have := graphRadius_pos v
    positivity), he]

def planeRadius (v w : Fin k → ℝ) :=
  graphRadius v * graphRadius ((lineFrame v).toBlocks₂₂ *ᵥ w)

theorem plane_graph_inner (v : Fin k → ℝ) :
    (∫⁻ w : Fin k → ℝ, ENNReal.ofReal (1 / planeRadius v w ^ (k+2))) =
      ENNReal.ofReal (1 / graphRadius v ^ (k+1)) *
      ENNReal.ofReal (normalizer 1 * √(2*π)^k / normalizer (k+1)) := by
  have hr := graphRadius_pos v
  have hn : (lineFrame v).toBlocks₂₂.det ≠ 0 := by rw [lineFrame_minor]; positivity
  rw [← radial_graph_mass k 1 (.inr rfl)]
  conv_rhs => rw [affine_area _ hn 0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  rw [lineFrame_minor, abs_of_pos (by positivity), add_zero,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    planeRadius, mul_pow, pow_succ _ (k+1)]
  congr 1
  simp only [one_div, _root_.mul_inv_rev]
  ring

theorem plane_volume (k : ℕ) :
    (∫⁻ v : Fin k → ℝ, ∫⁻ w : Fin k → ℝ, ENNReal.ofReal (1 / planeRadius v w ^ (k+2))) =
      ENNReal.ofReal ((2*π)^k / k.factorial) := by
  simp_rw [plane_graph_inner]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, radial_graph_mass k 0 (.inl rfl),
    ← ENNReal.ofReal_mul (by have := normalizer_pos 0; have := normalizer_pos (k+0); positivity)]
  congr 1
  rw [div_mul_div_comm, Nat.add_zero, normalizer_product,
    mul_mul_mul_comm, normalizer_product, ← mul_pow, ← sq, sq_sqrt (by positivity)]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  field_simp

end Ginibre
end

noncomputable section
open Matrix MeasureTheory Real
open scoped ENNReal
namespace Ginibre

variable {k : ℕ}

theorem planeRadius_sq (v w : Fin k → ℝ) :
    planeRadius v w ^ 2 = (1+v ⬝ᵥ v)*(1+w ⬝ᵥ w) - (v ⬝ᵥ w)^2 := by
  let Q := lineFrame v
  let x := Sum.elim (fun _ : Unit => (0:ℝ)) w
  have h : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec,vecMul_mulVec,lineFrame_ortho,vecMul_one]
    simp [x,dotProduct,Fintype.sum_sum_type]
  have he (i : Fin k) : (Q *ᵥ x) (.inr i) = (Q.toBlocks₂₂ *ᵥ w) i := by
    simp [x,mulVec,dotProduct,Fintype.sum_sum_type,toBlocks₂₂]
  have hs : Qᵀ = Q := by
    simp [Q,lineFrame]
  have hf : (Q *ᵥ x) (.inl ()) = -(graphRadius v)⁻¹ * (v ⬝ᵥ w) := by
    have ht (i : Fin k) : Q (.inl ()) (.inr i) = -(graphRadius v)⁻¹ * v i := by
      change Qᵀ (.inr i) (.inl ()) = _
      rw [hs]
      exact congrFun (lineFrame_first v) (.inr i)
    simp [x,mulVec,dotProduct,Fintype.sum_sum_type,ht,Finset.mul_sum,mul_assoc]
  have hh : (-(graphRadius v)⁻¹ * (v ⬝ᵥ w))^2 +
      (Q.toBlocks₂₂ *ᵥ w) ⬝ᵥ (Q.toBlocks₂₂ *ᵥ w) = w ⬝ᵥ w := by
    simpa only [dotProduct,Fintype.sum_sum_type,Fintype.sum_unique,hf,he,sq] using h
  have hr := graphRadius_pos v
  rw [planeRadius,mul_pow,graph_sq ((lineFrame v).toBlocks₂₂ *ᵥ w),
    ← graph_sq v,← hh]
  unfold Q
  field_simp
  ring

def planeGram (v w : Fin k → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + v ⬝ᵥ v, v ⬝ᵥ w; w ⬝ᵥ v, 1 + w ⬝ᵥ w]

theorem planeGram_radius (v w : Fin k → ℝ) :
    √(planeGram v w).det = planeRadius v w := by
  have hp : 0 < planeRadius v w := mul_pos (graphRadius_pos _) (graphRadius_pos _)
  rw [planeGram,det_fin_two]
  change √((1+v ⬝ᵥ v)*(1+w ⬝ᵥ w)-(v ⬝ᵥ w)*(w ⬝ᵥ v)) = _
  rw [dotProduct_comm w v,← sq,← planeRadius_sq,sqrt_sq hp.le]

end Ginibre
end

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Ginibre

theorem polar_square (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p : ℝ × ℝ, g (p.1^2+p.2^2)) =
      ENNReal.ofReal π * ∫⁻ t in Ioi (0:ℝ), g t := by
  have hi : InjOn (fun t : ℝ => t^2) (Ioi 0) :=
    fun x hx y hy he => (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp he
  have he : (fun t : ℝ => t^2) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact pow_pos (show 0 < y from hy) 2
    · intro hx
      exact ⟨√x, sqrt_pos.mpr hx,sq_sqrt (le_of_lt hx)⟩
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t : ℝ => t^2) (2*x) (Ioi 0) x := by
    simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Ioi 0)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi g
  rw [he] at h
  have hp (p : ℝ × ℝ) : (polarCoord.symm p).1^2 + (polarCoord.symm p).2^2 = p.1^2 := by
    change (p.1*cos p.2)^2+(p.1*sin p.2)^2 = _
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  rw [← lintegral_comp_polarCoord_symm,h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [hp, smul_eq_mul]
  rw [show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π by rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (show Measurable
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (p.1^2)) by fun_prop).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  dsimp only
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,
    abs_of_pos (by positivity)]
  rw [mul_right_comm, ← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

def halfCone (e : ℝ) := {p : ℝ × ℝ | 0 < e*p.1 ∧ 0 < p.2 ∧ p.2 < p.1^2}

def offPair (e : ℝ) (p : ℝ × ℝ) :=
  (e*((p.1+p.2)/2),((p.1-p.2)/2)^2)

theorem offPair_image {e : ℝ} (he : e^2 = 1) :
    offPair e '' sector = halfCone e := by
  ext ⟨r,s⟩
  constructor
  · rintro ⟨⟨b,c⟩,⟨hc,hb⟩,hx⟩
    dsimp [offPair] at hx hc hb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    change 0 < e*(e*((b+c)/2)) ∧ 0 < ((b-c)/2)^2 ∧ ((b-c)/2)^2 < (e*((b+c)/2))^2
    rw [← mul_assoc,← sq,he,mul_pow e,he]
    refine ⟨by linarith,by exact sq_pos_of_pos (by linarith),?_⟩
    nlinarith
  · rintro ⟨hr,hs,ht⟩
    dsimp only at hr hs ht
    have hh : √s < e*r := by
      have h : (e*r)^2 = r^2 := by rw [mul_pow,he,one_mul]
      nlinarith [sq_sqrt hs.le]
    refine ⟨(e*r+√s,e*r-√s),⟨sub_pos.mpr hh,?_⟩,?_⟩
    · dsimp
      linarith [sqrt_pos.mpr hs]
    · simp only [offPair,Prod.mk.injEq]
      constructor
      · linear_combination r*he
      · linear_combination sq_sqrt hs.le

theorem offPair_inj {e : ℝ} (he : e^2 = 1) : InjOn (offPair e) sector := by
  intro p hp q hq h
  have hn : e ≠ 0 := by intro h; simp [h] at he
  obtain ⟨hs,hd⟩ := Prod.mk.inj h
  have ha := mul_left_cancel₀ hn hs
  have hb := (sq_eq_sq₀ (by linarith [hp.2] : 0 ≤ (p.1-p.2)/2)
    (by linarith [hq.2] : 0 ≤ (q.1-q.2)/2)).mp hd
  exact Prod.ext (by linarith) (by linarith)

theorem offPair_deriv (e : ℝ) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (offPair e) p ∧ (fderiv ℝ (offPair e) p).det = e*(p.2-p.1)/2 := by
  have hf : HasFDerivAt Prod.fst _ p := hasFDerivAt_fst (𝕜 := ℝ)
  have hs : HasFDerivAt Prod.snd _ p := hasFDerivAt_snd (𝕜 := ℝ)
  have h1 := ((hf.add hs).mul_const (2:ℝ)⁻¹).const_mul e
  have h2 := (hf.sub hs).mul_const (2:ℝ)⁻¹
  unfold offPair
  simp only [div_eq_mul_inv,sq]
  have h := h1.prodMk (h2.mul h2)
  refine ⟨h.differentiableAt,?_⟩
  have he := h.fderiv
  simp only [Pi.mul_def,Pi.add_def,Pi.sub_def] at he
  rw [he]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]
  ring

def coneWeight (x : ℝ) (F : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  ENNReal.ofReal (exp (-x^2-p.1^2-p.2)) * F (√(p.1^2-p.2))

def yuWeight (x : ℝ) (F : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  ENNReal.ofReal (exp (-x^2-p.1^2) * weightIntegrand p.1 p.2) * F p.1

theorem halfCone_int {e : ℝ} (he : e^2 = 1) (x : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ p in halfCone e, coneWeight x F p) =
      ENNReal.ofReal (1/2) * ∫⁻ p in Ioi 0 ×ˢ Ioi 0, yuWeight x F p := by
  have hm : MeasurableSet sector := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).measurableSet
  rw [← offPair_image he,← coord_image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
      (fun p _ => (offPair_deriv e p).1.hasFDerivAt.hasFDerivWithinAt) (offPair_inj he),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
      (fun _ hp => (coord_deriv hp).1.hasFDerivAt.hasFDerivWithinAt) coord_inj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hm fun p hp => ?_
  have ha : |e| = 1 := by rcases sq_eq_one_iff.mp he with h|h <;> simp [h]
  dsimp only [coneWeight,yuWeight]
  rw [(offPair_deriv e p).2,(coord_deriv hp).2,plane_gaussian hp,abs_div,abs_mul,ha,
    one_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc (ENNReal.ofReal (1/2)),
    ← ENNReal.ofReal_mul (by norm_num),one_div,inv_mul_eq_div]
  simp only [offPair,mul_pow e,he,one_mul,show (coordinates p).1 = planeY p by rfl,planeY]
  rw [show ((p.1+p.2)/2)^2-((p.1-p.2)/2)^2 = p.1*p.2 by ring,
    show -x^2-((p.1+p.2)/2)^2-((p.1-p.2)/2)^2 = -x^2-(p.1^2+p.2^2)/2 by ring]

def fullCone := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1^2}

theorem cone_int (x : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ p in fullCone, coneWeight x F p) =
      ∫⁻ p in Ioi 0 ×ˢ Ioi 0, yuWeight x F p := by
  have he : fullCone = halfCone 1 ∪ halfCone (-1) := by
    ext p
    simp only [halfCone,fullCone,mem_ofPred_eq,mem_union,one_mul,neg_one_mul]
    rcases lt_trichotomy 0 p.1 with h|h|h
    · simp [h,not_lt_of_ge h.le]
    · simp [← h]; intro hp; exact hp.le
    · simp [h,not_lt_of_ge h.le]
  have hd : Disjoint (halfCone 1) (halfCone (-1)) := by
    refine disjoint_left.mpr fun p h j => ?_
    linarith [h.1,j.1]
  have hm : MeasurableSet (halfCone (-1)) := by
    unfold halfCone
    exact (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).measurableSet.inter
      ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd (continuous_fst.pow 2)).measurableSet)
  rw [he,lintegral_union hm hd,halfCone_int (by norm_num : (1:ℝ)^2 = 1),
    halfCone_int (by norm_num : (-1:ℝ)^2 = 1),← add_mul,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1:ℝ)/2+1/2 = 1 by norm_num,
    ENNReal.ofReal_one,one_mul]

theorem yu_int (x : ℝ) (F : ℝ → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ p in Ioi 0 ×ˢ Ioi 0, yuWeight x F p) =
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (exp (-x^2-y^2) * (π * weight y)) * F y := by
  have hm : Measurable (yuWeight x F) := by unfold yuWeight weightIntegrand; fun_prop
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod _ hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have h : 0 < y := hy
  have hi : IntegrableOn (weightIntegrand y) (Ioi 0) := by
    refine integrableOn_exp_neg_Ioi 0 |>.mono' ?_ (ae_of_all _ fun u => ?_)
    · unfold weightIntegrand
      exact (by fun_prop : Continuous (fun u : ℝ => exp (-u - u^2 / (8*y^2)))).aestronglyMeasurable
    · simp only [weightIntegrand, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (sub_le_self _ (by positivity))
  simp only [yuWeight,ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_mul_const _ (by unfold weightIntegrand; fun_prop),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u => (exp_pos _).le),
    weight,mul_div_cancel₀ _ pi_pos.ne']

theorem fullCone_meas : MeasurableSet fullCone :=
  (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    (isOpen_lt continuous_snd (continuous_fst.pow 2)).measurableSet

theorem angular_slice (x : ℝ) (F : ℝ → ℝ≥0∞) (hf : Measurable F) :
    (∫⁻ r : ℝ, ∫⁻ p : ℝ × ℝ, if p.1^2+p.2^2 < r^2 then
      coneWeight x F (r,p.1^2+p.2^2) else 0) =
    ENNReal.ofReal π * ∫⁻ y in Ioi (0:ℝ),
      ENNReal.ofReal (exp (-x^2-y^2) * (π * weight y)) * F y := by
  have hm : Measurable (coneWeight x F) := by unfold coneWeight; fun_prop
  have hi (r : ℝ) : Measurable (fun t : ℝ => if t < r^2 then coneWeight x F (r,t) else 0) :=
    Measurable.ite measurableSet_Iio (hm.comp (measurable_const.prodMk measurable_id)) measurable_const
  rw [← yu_int x F hf,← cone_int,Measure.volume_eq_prod,← lintegral_indicator fullCone_meas,
    lintegral_prod _ (hm.indicator fullCone_meas).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun r => ?_
  rw [← Measure.volume_eq_prod,polar_square _ (hi r),← lintegral_indicator measurableSet_Ioi]
  congr 1
  refine lintegral_congr fun s => ?_
  by_cases h : 0 < s <;> by_cases j : s < r^2 <;> simp [indicator,fullCone,h,j]

end Ginibre
end

noncomputable section
open MeasureTheory Real Matrix Set
open scoped ENNReal
namespace Ginibre

abbrev TopPair := Fin 2 ⊕ Fin 2

def encodeTop (x r p q : ℝ) : TopPair → ℝ :=
  Sum.elim ![x+p,r+q] ![q-r,x-p]

def angleMatrix : Matrix TopPair TopPair ℝ :=
  fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 !![0,-1;1,0] !![0,1;-1,0]

theorem angle_det : angleMatrix.det = 4 := by
  rw [angleMatrix,det_fromBlocks_one₁₁,Matrix.mul_one,det_fin_two]
  norm_num

theorem angle_mul (x r p q : ℝ) :
    angleMatrix *ᵥ Sum.elim ![x,r] ![p,q] = encodeTop x r p q := by
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [angleMatrix,mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,encodeTop] <;> ring

theorem angle_integral (g : (TopPair → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ c, g c) = ENNReal.ofReal 4 *
      ∫⁻ x : ℝ, ∫⁻ r : ℝ, ∫⁻ p : ℝ × ℝ, g (encodeTop x r p.1 p.2) := by
  have hn : angleMatrix.det ≠ 0 := by rw [angle_det]; norm_num
  rw [affine_area _ hn 0,angle_det,abs_of_pos (by norm_num : (0:ℝ) < 4),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  let e := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have he : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have h := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : TopPair => ℝ)).comp
    (he.prod he)
  rw [← h.lintegral_comp_emb (
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : TopPair => ℝ)).symm.measurableEmbedding.comp
      (e.prodCongr e).measurableEmbedding)]
  let G := fun p : (ℝ × ℝ) × (ℝ × ℝ) => g (encodeTop p.1.1 p.1.2 p.2.1 p.2.2)
  have hG : Measurable G := by
    apply hg.comp
    apply measurable_pi_lambda
    rintro (i|i) <;> fin_cases i <;> simp [encodeTop] <;> fun_prop
  have heq (p : (ℝ × ℝ) × (ℝ × ℝ)) :
      g (angleMatrix *ᵥ ((MeasurableEquiv.sumPiEquivProdPi (fun _ : TopPair => ℝ)).symm ∘
        Prod.map e e) p + 0) = G p := by
    rw [add_zero]
    change g (angleMatrix *ᵥ Sum.elim ![p.1.1,p.1.2] ![p.2.1,p.2.2]) = _
    rw [angle_mul]
  simp_rw [heq]
  rw [lintegral_prod _ hG.aemeasurable,Measure.volume_eq_prod,
    lintegral_prod _ (Measurable.lintegral_prod_right hG).aemeasurable]

def topBlock (c : TopPair → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c (.inl 0), c (.inr 0); c (.inl 1), c (.inr 1)]

def topMean (c : TopPair → ℝ) := (topBlock c).trace/2
def topDisc (c : TopPair → ℝ) := (topBlock c).det - topMean c ^ 2
def topCost (c : TopPair → ℝ) := (∑ i, (c i)^2) / 2

theorem encode_mean (x r p q : ℝ) : topMean (encodeTop x r p q) = x := by
  simp [topMean,topBlock,encodeTop,trace,diag,Fin.sum_univ_two]

theorem encode_disc (x r p q : ℝ) :
    topDisc (encodeTop x r p q) = r^2-(p^2+q^2) := by
  rw [topDisc,encode_mean,det_fin_two]
  simp [topBlock,encodeTop]
  ring

theorem encode_cost (x r p q : ℝ) :
    topCost (encodeTop x r p q) = x^2+r^2+(p^2+q^2) := by
  simp [topCost,encodeTop,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

def topTest (F : ℝ → ℝ → ℝ≥0∞) (c : TopPair → ℝ) :=
  if 0 < topDisc c then ENNReal.ofReal (exp (-topCost c)) *
    F (topMean c) (√(topDisc c)) else 0

theorem topBlock_integral (F : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry F)) :
    (∫⁻ c, topTest F c) =
      ENNReal.ofReal 4 * (ENNReal.ofReal π * ∫⁻ x : ℝ, ∫⁻ y in Ioi (0:ℝ),
        ENNReal.ofReal (exp (-x^2-y^2) * (π * weight y)) * F x y) := by
  have hm : Measurable topMean := by
    unfold topMean
    simp [topBlock,trace,diag,Fin.sum_univ_two]
    fun_prop
  have hd : Measurable topDisc := by
    unfold topDisc
    simp_rw [det_fin_two]
    unfold topBlock
    simp
    fun_prop
  have hg : Measurable (topTest F) := by
    apply Measurable.ite (measurableSet_lt measurable_const hd) _ measurable_const
    apply Measurable.mul
    · unfold topCost
      fun_prop
    · exact hf.comp (hm.prodMk hd.sqrt)
  rw [angle_integral _ hg]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← angular_slice x (F x) (hf.comp (measurable_const.prodMk measurable_id))]
  refine lintegral_congr fun r => lintegral_congr fun p => ?_
  rw [topTest,encode_disc,encode_mean,encode_cost]
  simp only [sub_pos,coneWeight]
  rw [show -(x^2+r^2+(p.1^2+p.2^2)) = -x^2-r^2-(p.1^2+p.2^2) by ring]

end Ginibre
end

noncomputable section
open Matrix
namespace Ginibre

variable {k : ℕ}

abbrev PlaneIndex (k : ℕ) := Fin 2 ⊕ Fin k

def padVector (i : Fin 2) (v : Fin k → ℝ) : PlaneIndex k → ℝ :=
  Sum.elim (Pi.single i (1 + graphRadius v)) v

def padFrame (i : Fin 2) (v : Fin k → ℝ) :=
  1 - (graphRadius v * (graphRadius v + 1))⁻¹ • vecMulVec (padVector i v) (padVector i v)

theorem pad_orth (i : Fin 2) (v : Fin k → ℝ) :
    (padFrame i v)ᵀ * padFrame i v = 1 := by
  apply reflection_sq
  have hr := graphRadius_pos v
  have hh : padVector i v ⬝ᵥ padVector i v = (1 + graphRadius v)^2 + v ⬝ᵥ v := by
    simp [padVector,dotProduct,Fintype.sum_sum_type,sq,Pi.single_apply,ite_mul,mul_ite]
  rw [hh]
  field_simp
  nlinarith [graph_sq v]

theorem pad_zero (i : Fin 2) (v : Fin k → ℝ) (j : Fin k) :
    padFrame i v (.inr j) (.inl i) = -(graphRadius v)⁻¹ * v j := by
  have hr := graphRadius_pos v
  simp [padFrame,padVector,vecMulVec]
  field_simp
  ring

theorem pad_other (i l : Fin 2) (h : l ≠ i) (v : Fin k → ℝ) (j : Fin k) :
    padFrame i v (.inr j) (.inl l) = 0 := by
  simp [padFrame,padVector,vecMulVec,h]

theorem pad_minor (i : Fin 2) (v : Fin k → ℝ) (j l : Fin k) :
    padFrame i v (.inr j) (.inr l) = (lineFrame v).toBlocks₂₂ j l := by
  simp [padFrame,padVector,lineFrame,frameVector,toBlocks₂₂,vecMulVec,Matrix.one_apply]

theorem line_contract (v : Fin k → ℝ) :
    (lineFrame v).toBlocks₂₂ *ᵥ v = (graphRadius v)⁻¹ • v := by
  have he : (lineFrame v).toBlocks₂₂ =
      1 - (graphRadius v * (graphRadius v + 1))⁻¹ • vecMulVec v v := by
    ext i j
    simp [toBlocks₂₂,lineFrame,frameVector,Matrix.one_apply,vecMulVec]
  rw [he,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  funext i
  change v i - _ * (v i * (v ⬝ᵥ v)) = _ * v i
  have hr := graphRadius_pos v
  field_simp
  linear_combination v i * graph_sq v

def planeFrame (v w : Fin k → ℝ) :=
  padFrame 0 v * padFrame 1 ((lineFrame v).toBlocks₂₂ *ᵥ w)

theorem planeFrame_orth (v w : Fin k → ℝ) :
    (planeFrame v w)ᵀ * planeFrame v w = 1 := by
  rw [planeFrame,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (padFrame 0 v)ᵀ,
    pad_orth,Matrix.one_mul,pad_orth]

theorem planeFrame_minor (v w : Fin k → ℝ) :
    (planeFrame v w).toBlocks₂₂.det = (planeRadius v w)⁻¹ := by
  let u := (lineFrame v).toBlocks₂₂ *ᵥ w
  have h : (planeFrame v w).toBlocks₂₂ =
      (lineFrame v).toBlocks₂₂ * (lineFrame u).toBlocks₂₂ := by
    ext i j
    change (padFrame 0 v * padFrame 1 u) (.inr i) (.inr j) = _
    have hh : padFrame 1 u (.inl 0) (.inr j) = 0 := by
      simp [padFrame,padVector,vecMulVec]
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,hh,
      pad_other 0 1 (by decide),pad_minor,mul_zero,zero_mul,add_zero,zero_add]
  rw [h,det_mul,lineFrame_minor,lineFrame_minor,planeRadius,mul_inv]

def planeGraphMatrix (v w : Fin k → ℝ) : Matrix (PlaneIndex k) (Fin 2) ℝ :=
  Matrix.of fun i j => Sum.elim (fun l => if l=j then (1:ℝ) else 0)
    (if j=0 then v else w) i

theorem pad_lower_graph (v w : Fin k → ℝ) (i : Fin k) (j : Fin 2) :
    (padFrame 0 v * planeGraphMatrix v w) (.inr i) j =
      if j=0 then 0 else ((lineFrame v).toBlocks₂₂ *ᵥ w) i := by
  have h : ∑ l, (lineFrame v).toBlocks₂₂ i l * v l = (graphRadius v)⁻¹ * v i :=
    congrFun (line_contract v) i
  fin_cases j <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,planeGraphMatrix,
    pad_zero,pad_other 0 1 (by decide),pad_minor,h,mulVec,dotProduct]

theorem planeFrame_lower (v w : Fin k → ℝ) (i : Fin k) (j : Fin 2) :
    ((planeFrame v w)ᵀ * planeGraphMatrix v w) (.inr i) j = 0 := by
  have hs (l : Fin 2) (a : Fin k → ℝ) : (padFrame l a)ᵀ = padFrame l a := by simp [padFrame]
  let u := (lineFrame v).toBlocks₂₂ *ᵥ w
  have ht (j : Fin 2) : (padFrame 0 v * planeGraphMatrix v w) (.inl 1) j =
      if j=0 then 0 else 1 := by
    fin_cases j <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,planeGraphMatrix,
      padFrame,padVector,vecMulVec]
  have h : ∑ l, (lineFrame u).toBlocks₂₂ i l * u l = (graphRadius u)⁻¹ * u i :=
    congrFun (line_contract u) i
  rw [planeFrame,transpose_mul,hs,hs,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_sum_type,
    Fin.sum_univ_two,pad_other 1 0 (by decide),pad_zero,ht]
  fin_cases j <;> simp [pad_minor,pad_lower_graph]
  exact neg_add_eq_zero.mpr h.symm

theorem planeFrame_graph (v w : Fin k → ℝ) :
    let Q := planeFrame v w
    let V := Matrix.of (fun i j => (if j=(0:Fin 2) then v else w) i)
    Q.toBlocks₂₁ = V * Q.toBlocks₁₁ ∧ IsUnit Q.toBlocks₁₁ := by
  let Q := planeFrame v w
  let V : Matrix (Fin k) (Fin 2) ℝ := Matrix.of (fun i j => (if j=0 then v else w) i)
  let L := Qᵀ * planeGraphMatrix v w
  let S := Matrix.of fun i j => L (.inl i) j
  have he (i : PlaneIndex k) (j : Fin 2) :
      ∑ l, Q i (.inl l)*S l j = planeGraphMatrix v w i j := by
    have h : Q * L = planeGraphMatrix v w := by
      rw [show L = Qᵀ * planeGraphMatrix v w by rfl,← Matrix.mul_assoc,
        mul_eq_one_comm.mp (planeFrame_orth v w), Matrix.one_mul]
    have hh := congrArg (fun A : Matrix (PlaneIndex k) (Fin 2) ℝ => A i j) h
    have hz (l : Fin k) : L (.inr l) j = 0 := planeFrame_lower v w l j
    simpa [Matrix.mul_apply,Fintype.sum_sum_type,hz,S] using hh
  have ht : Q.toBlocks₁₁ * S = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact he (.inl i) j
  have hb : Q.toBlocks₂₁ * S = V := by
    ext i j
    rw [Matrix.mul_apply]
    exact he (.inr i) j
  refine ⟨?_,⟨⟨Q.toBlocks₁₁,S,ht,mul_eq_one_comm.mp ht⟩,rfl⟩⟩
  change Q.toBlocks₂₁ = V * Q.toBlocks₁₁
  rw [← hb,Matrix.mul_assoc,mul_eq_one_comm.mp ht,Matrix.mul_one]

open MeasureTheory
open scoped Kronecker ENNReal

abbrev PlaneFree4 (k : ℕ) := PlaneIndex k × Fin k

theorem plane_frame_area (v w : Fin k → ℝ)
    (b : PlaneFree4 k → ℝ) (g : (PlaneFree4 k → ℝ) → ℝ≥0∞) :
    let Q := planeFrame v w
    (∫⁻ y, g y) = ∫⁻ x, ENNReal.ofReal (1 / planeRadius v w ^ (k+2)) *
      g ((Q ⊗ₖ Q.toBlocks₂₂) *ᵥ x + b) := by
  have hp : 0 < planeRadius v w := mul_pos (graphRadius_pos _) (graphRadius_pos _)
  have hn : (planeFrame v w).toBlocks₂₂.det ≠ 0 := by rw [planeFrame_minor]; positivity
  dsimp only
  rw [free_area _ _ (planeFrame_orth v w) hn b g]
  simp [planeFrame_minor,PlaneIndex,abs_of_pos hp,one_div,Nat.add_comm]

theorem frame_conjugate {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ)
    (V : Matrix ι (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (W : Matrix (Fin 2) ι ℝ) (B : Matrix ι ι ℝ)
    (hq : Qᵀ*Q = 1) (hv : Q.toBlocks₂₁ = V*Q.toBlocks₁₁)
    (hs : IsUnit Q.toBlocks₁₁) (ha : A = Q * fromBlocks C W 0 B * Qᵀ) :
    let S := Q.toBlocks₁₁
    let D := S * C * S⁻¹
    A = graphBlock D V A.toBlocks₁₂ A.toBlocks₂₂ ∧ D.charpoly = C.charpoly ∧
      (A.toBlocks₂₂ - V*A.toBlocks₁₂).charpoly = B.charpoly := by
  have h : A * Q = Q * fromBlocks C W 0 B := by
    rw [ha,Matrix.mul_assoc,hq,Matrix.mul_one]
  have hu : Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₁ = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hs)
  have hu' := mul_eq_one_comm.mp hu
  rw [← fromBlocks_toBlocks A,← fromBlocks_toBlocks Q,fromBlocks_multiply,
    fromBlocks_multiply] at h
  have ht := congrArg Matrix.toBlocks₁₁ h
  have hb := congrArg Matrix.toBlocks₂₁ h
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₁,Matrix.mul_zero,add_zero,hv] at ht hb
  let D := Q.toBlocks₁₁ * C * Q.toBlocks₁₁⁻¹
  have he : A = graphBlock D V A.toBlocks₁₂ A.toBlocks₂₂ := by
    have h1 : D - A.toBlocks₁₂ * V = A.toBlocks₁₁ := by
      unfold D
      rw [← ht,Matrix.add_mul,Matrix.mul_assoc,hu',Matrix.mul_one,
        Matrix.mul_assoc,Matrix.mul_assoc V,hu',Matrix.mul_one,add_sub_cancel_right]
    have h2 : V * D - A.toBlocks₂₂ * V = A.toBlocks₂₁ := by
      unfold D
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hb,Matrix.add_mul,Matrix.mul_assoc,
        hu',Matrix.mul_one,Matrix.mul_assoc,Matrix.mul_assoc V,hu',Matrix.mul_one,
        add_sub_cancel_right]
    rw [graphBlock, h1, h2, fromBlocks_toBlocks]
  have hc : D.charpoly = C.charpoly := by
    unfold D
    rw [charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  refine ⟨he,hc,?_⟩
  have he' := congrArg Matrix.charpoly he
  rw [graph_charpoly,hc,ha,charpoly_mul_comm,← Matrix.mul_assoc,hq,
    Matrix.one_mul,charpoly_fromBlocks_zero₂₁] at he'
  rw [ha]
  exact mul_left_cancel₀ (Matrix.charpoly_monic C).ne_zero he'.symm

end Ginibre
end

noncomputable section
open Matrix MeasureTheory Real
open scoped Kronecker ENNReal
namespace Ginibre

variable {k : ℕ}

def wing4 (H : PlaneFree4 k → ℝ) := Matrix.of fun i j => H (.inl i,j)
def base4 (H : PlaneFree4 k → ℝ) := Matrix.of fun i j => H (.inr i,j)
def tri4 (C : Matrix (Fin 2) (Fin 2) ℝ) (H : PlaneFree4 k → ℝ) :=
  fromBlocks C (wing4 H) 0 (base4 H)
def move4 (Q : Matrix (PlaneIndex k) (PlaneIndex k) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (H : PlaneFree4 k → ℝ) := Q * tri4 C H * Qᵀ
def shift4 (Q : Matrix (PlaneIndex k) (PlaneIndex k) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (p : PlaneFree4 k) :=
  ∑ j : Fin 2, (∑ l : Fin 2, Q p.1 (.inl l) * C l j) * Q (.inr p.2) (.inl j)
def free4 (Q : Matrix (PlaneIndex k) (PlaneIndex k) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (H : PlaneFree4 k → ℝ) :=
  (Q ⊗ₖ Q.toBlocks₂₂) *ᵥ H + shift4 Q C

theorem move4_free (Q : Matrix (PlaneIndex k) (PlaneIndex k) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (H : PlaneFree4 k → ℝ) (i : PlaneIndex k) (j : Fin k) :
    move4 Q C H i (.inr j) = free4 Q C H (i,j) := by
  have ht (l : PlaneIndex k) (m : Fin k) : tri4 C H l (.inr m) = H (l,m) := by cases l <;> rfl
  have he (l : Fin 2) : (Q * tri4 C H) i (.inl l) = ∑ m : Fin 2, Q i (.inl m) * C m l := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type,tri4]
  rw [move4,Matrix.mul_apply,Fintype.sum_sum_type,add_comm]
  simp only [he,transpose_apply,free4,Pi.add_apply,shift4]
  congr 1
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,toBlocks₂₂,Matrix.of_apply,
    Matrix.mul_apply,ht,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem move4_graph (Q : Matrix (PlaneIndex k) (PlaneIndex k) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (H : PlaneFree4 k → ℝ)
    (V : Matrix (Fin k) (Fin 2) ℝ)
    (hq : Qᵀ*Q = 1) (hv : Q.toBlocks₂₁ = V*Q.toBlocks₁₁)
    (hs : IsUnit Q.toBlocks₁₁) :
    let D := Q.toBlocks₁₁*C*Q.toBlocks₁₁⁻¹
    let Y := free4 Q C H
    move4 Q C H = graphBlock D V (wing4 Y) (base4 Y) ∧ D.charpoly = C.charpoly ∧
      (base4 Y - V*wing4 Y).charpoly = (base4 H).charpoly := by
  have hw : (move4 Q C H).toBlocks₁₂ = wing4 (free4 Q C H) := by
    ext i j
    exact move4_free Q C H (.inl i) j
  have hb : (move4 Q C H).toBlocks₂₂ = base4 (free4 Q C H) := by
    ext i j
    exact move4_free Q C H (.inr i) j
  have h := frame_conjugate Q (move4 Q C H) V C (wing4 H) (base4 H) hq hv hs rfl
  rw [hw,hb] at h
  exact h

theorem total_energy4 (D : Matrix (Fin 2) (Fin 2) ℝ)
    (V : Matrix (Fin k) (Fin 2) ℝ) (Y : PlaneFree4 k → ℝ) :
    (∑ i, (Y i)^2) + (∑ i, (packPlane D V i)^2) =
    ∑ i, ∑ j, (fromBlocks D (wing4 Y) V (base4 Y) i j)^2 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib,
    packPlane,Sum.elim_inl, Sum.elim_inr,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,wing4,base4,Matrix.of_apply]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  ring

theorem move4_energy (Q : Matrix (PlaneIndex k) (PlaneIndex k) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (H : PlaneFree4 k → ℝ) (hq : Qᵀ*Q = 1) :
    ∑ i, ∑ j, (move4 Q C H i j)^2 = ∑ i, ∑ j, (tri4 C H i j)^2 := by
  have he (A : Matrix (PlaneIndex k) (PlaneIndex k) ℝ) :
      ∑ i, ∑ j, (A i j)^2 = (A*Aᵀ).trace := by
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,sq]
  rw [he,he,move4,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q,hq,Matrix.one_mul]
  rw [← Matrix.mul_assoc (tri4 C H),← Matrix.mul_assoc,trace_mul_cycle,hq,Matrix.one_mul]

def image4 (V : Matrix (Fin k) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (Y : PlaneFree4 k → ℝ) :=
  packPlane (D - wing4 Y * V) (V*D - base4 Y*V)

theorem move4_density (Q : Matrix (PlaneIndex k) (PlaneIndex k) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (H : PlaneFree4 k → ℝ)
    (V : Matrix (Fin k) (Fin 2) ℝ)
    (hq : Qᵀ*Q = 1) (hv : Q.toBlocks₂₁ = V*Q.toBlocks₁₁)
    (hs : IsUnit Q.toBlocks₁₁) :
    let D := Q.toBlocks₁₁*C*Q.toBlocks₁₁⁻¹
    let Y := free4 Q C H
    stdDensity Y * stdDensity (image4 V D Y) =
      stdDensity H * stdDensity (packPlane C (0 : Matrix (Fin k) (Fin 2) ℝ)) := by
  let D := Q.toBlocks₁₁*C*Q.toBlocks₁₁⁻¹
  let Y := free4 Q C H
  have he : (∑ i, (Y i)^2) + (∑ i, (image4 V D Y i)^2) =
      (∑ i, (H i)^2) + (∑ i, (packPlane C (0 : Matrix (Fin k) (Fin 2) ℝ) i)^2) := by
    rw [image4,total_energy4,total_energy4]
    have h := move4_energy Q C H hq
    rw [(move4_graph Q C H V hq hv hs).1] at h
    exact h
  change stdDensity Y * stdDensity (image4 V D Y) = _
  simp only [stdDensity_formula]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    mul_mul_mul_comm,mul_mul_mul_comm (_ ^ Fintype.card (PlaneFree4 k)) (exp _) _ _,
    ← exp_add,← exp_add]
  congr 3
  linear_combination -he/2

def fixedGraph4 (V : Matrix (Fin k) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Polynomial ℝ → Polynomial ℝ → ℝ≥0∞) :=
  ∫⁻ Y, stdDensity Y * stdDensity (image4 V D Y) *
    g D.charpoly (base4 Y - V*wing4 Y).charpoly

theorem fixed_free4 (v w : Fin k → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Polynomial ℝ → Polynomial ℝ → ℝ≥0∞) :
    let Q := planeFrame v w
    let V := Matrix.of (fun i j => (if j=(0:Fin 2) then v else w) i)
    fixedGraph4 V (Q.toBlocks₁₁*C*Q.toBlocks₁₁⁻¹) g =
      ENNReal.ofReal (1 / planeRadius v w ^ (k+2)) *
        (stdDensity (packPlane C (0 : Matrix (Fin k) (Fin 2) ℝ)) *
          ∫⁻ H : PlaneFree4 k → ℝ, stdDensity H * g C.charpoly (base4 H).charpoly) := by
  let Q := planeFrame v w
  let V := Matrix.of (fun i j => (if j=(0:Fin 2) then v else w) i)
  obtain ⟨hv,hs⟩ := planeFrame_graph v w
  have hn : stdDensity (packPlane C (0 : Matrix (Fin k) (Fin 2) ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  dsimp only
  rw [fixedGraph4,plane_frame_area v w (shift4 Q C),← lintegral_const_mul' _ _ hn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun H => ?_
  obtain ⟨_,hc,hr⟩ := move4_graph Q C H V (planeFrame_orth v w) hv hs
  let D := Q.toBlocks₁₁*C*Q.toBlocks₁₁⁻¹
  let Y := free4 Q C H
  change ENNReal.ofReal _ * (stdDensity Y * stdDensity (image4 V D Y) *
    g D.charpoly (base4 Y - V * wing4 Y).charpoly) = _
  rw [move4_density Q C H V (planeFrame_orth v w) hv hs,hc,hr]
  ac_rfl

end Ginibre
end

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace Ginibre

def topVec (C : Matrix (Fin 2) (Fin 2) ℝ) : TopPair → ℝ :=
  Sum.elim (fun i => C i 0) (fun i => C i 1)

theorem topVec_block (c : TopPair → ℝ) : topVec (topBlock c) = c := by
  funext i
  rcases i with i|i <;> fin_cases i <;> rfl

theorem topBlock_vec (C : Matrix (Fin 2) (Fin 2) ℝ) : topBlock (topVec C) = C := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem top_transpose_area (g : Matrix (Fin 2) (Fin 2) ℝ → ℝ≥0∞) :
    (∫⁻ c, g (topBlock c)) = ∫⁻ c, g (topBlock c)ᵀ := by
  let e : Equiv.Perm TopPair := Equiv.swap (.inl 1) (.inr 0)
  have he := volume_measurePreserving_piCongrLeft (fun _ : TopPair => ℝ) e
  rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun c => ?_
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [topBlock,e,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,Equiv.swap_apply_def]

theorem top_left_area (S : Matrix (Fin 2) (Fin 2) ℝ) (hs : S.det ≠ 0)
    (g : Matrix (Fin 2) (Fin 2) ℝ → ℝ≥0∞) :
    (∫⁻ c, g (topBlock c)) =
      ENNReal.ofReal |S.det*S.det| * ∫⁻ c, g (S * topBlock c) := by
  have hn : (twice S).det ≠ 0 := by rw [twice,det_fromBlocks_zero₂₁]; exact mul_ne_zero hs hs
  rw [affine_area _ hn 0,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (twice S).det = S.det*S.det by rw [twice,det_fromBlocks_zero₂₁]]
  congr 1
  refine lintegral_congr fun c => ?_
  rw [add_zero]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twice,topBlock,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.mul_apply,Fin.sum_univ_two]

theorem top_conjugation (S : Matrix (Fin 2) (Fin 2) ℝ) (hs : IsUnit S)
    (g : Matrix (Fin 2) (Fin 2) ℝ → ℝ≥0∞) :
    (∫⁻ c, g (topBlock c)) = ∫⁻ c, g (S * topBlock c * S⁻¹) := by
  have hn := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hs)
  have ht : (S⁻¹)ᵀ.det ≠ 0 := by rw [det_transpose,det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hn
  rw [top_left_area S hn,top_transpose_area (fun C => g (S*C)),
    top_left_area (S⁻¹)ᵀ ht (fun C => g (S*Cᵀ)),← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _),← abs_mul, det_transpose, det_nonsing_inv,Ring.inverse_eq_inv,
    show S.det*S.det*(S.det⁻¹*S.det⁻¹) = 1 by field_simp,
    abs_one,ENNReal.ofReal_one,one_mul]
  conv_rhs => rw [top_transpose_area (fun C => g (S*C*S⁻¹))]
  simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]

end Ginibre
end

noncomputable section
open MeasureTheory Matrix Polynomial Real
open scoped ENNReal
namespace Ginibre

variable {k : ℕ}

def graphCols4 (v w : Fin k → ℝ) := Matrix.of fun i j => (if j=(0:Fin 2) then v else w) i

theorem splitGraph4 (f : (PairIndex (Fin k) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f u) = ∫⁻ v, ∫⁻ w, ∫⁻ c, f (packPlane (topBlock c) (graphCols4 (k := k) v w)) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : PairIndex (Fin k) => ℝ)).symm
  let d := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => ℝ)).symm
  have he : MeasurePreserving e
      ((volume : Measure (TopPair → ℝ)).prod (volume : Measure (Fin k ⊕ Fin k → ℝ))) volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have hd : MeasurePreserving d
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin k → ℝ))) volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have h : Measurable (Function.uncurry (fun c u => f (e (c,u)))) := hf.comp e.measurable
  have hh : Measurable (fun a => ∫⁻ x, f (e (x,d a))) :=
    (Measurable.lintegral_prod_left h).comp d.measurable
  rw [he.lintegral_map_equiv, lintegral_prod_symm (fun p => f (e p)) h.aemeasurable,
    hd.lintegral_map_equiv,lintegral_prod _ hh.aemeasurable]
  refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun c => ?_
  congr 1
  funext i
  rcases i with ((i|i)|(i|i))
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rfl
  · rfl

theorem topSlice4 (v w : Fin k → ℝ) (g : ℝ[X] → ℝ[X] → ℝ≥0∞) :
    (∫⁻ c, fixedGraph4 (graphCols4 v w) (topBlock c) g) =
      ENNReal.ofReal (1 / planeRadius v w ^ (k+2)) *
        ∫⁻ c, stdDensity (packPlane (topBlock c) (0 : Matrix (Fin k) (Fin 2) ℝ)) *
          ∫⁻ H : PlaneFree4 k → ℝ, stdDensity H * g (topBlock c).charpoly (base4 H).charpoly := by
  unfold graphCols4
  refine (top_conjugation (planeFrame v w).toBlocks₁₁ (planeFrame_graph v w).2
    (fun C => fixedGraph4 (Matrix.of fun i j => (if j=(0:Fin 2) then v else w) i) C g)).trans ?_
  refine Eq.trans ?_ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  refine lintegral_congr fun c => ?_
  exact fixed_free4 v w (topBlock c) g

theorem radialAverage4 (a : ℝ≥0∞) :
    (∫⁻ v : Fin k → ℝ, ∫⁻ w, ENNReal.ofReal (1 / planeRadius v w ^ (k+2)) * a) =
      ENNReal.ofReal ((2*π)^k / k.factorial) * a := by
  have hv : Measurable (fun v : Fin k → ℝ =>
      ∫⁻ w, ENNReal.ofReal (1 / planeRadius v w ^ (k+2))) := by
    simp_rw [plane_graph_inner]
    unfold graphRadius
    fun_prop
  rw [← plane_volume,← lintegral_mul_const a hv]
  refine lintegral_congr fun v => ?_
  apply lintegral_mul_const
  let Q := (lineFrame v).toBlocks₂₂
  change Measurable (fun w => ENNReal.ofReal (1 / (graphRadius v * graphRadius (Q *ᵥ w)) ^ (k+2)))
  unfold graphRadius Matrix.mulVec dotProduct
  fun_prop

theorem graphAverage4 (g : ℝ[X] → ℝ[X] → ℝ≥0∞)
    (hm : Measurable (fun u : PairIndex (Fin k) → ℝ => fixedGraph4 (planeV u) (planeD u) g)) :
    (∫⁻ u : PairIndex (Fin k) → ℝ, fixedGraph4 (planeV u) (planeD u) g) =
      ENNReal.ofReal ((2*π)^k / k.factorial) *
        ∫⁻ c, stdDensity (packPlane (topBlock c) (0 : Matrix (Fin k) (Fin 2) ℝ)) *
          ∫⁻ H : PlaneFree4 k → ℝ, stdDensity H * g (topBlock c).charpoly (base4 H).charpoly := by
  refine (splitGraph4 _ hm).trans ?_
  refine Eq.trans ?_ (radialAverage4 (k := k) _)
  refine lintegral_congr fun v => lintegral_congr fun w => ?_
  simp only [unpack_V,unpack_D]
  exact topSlice4 v w g

def freeEquiv4 (k : ℕ) : (Fin 2 × Fin k) ⊕ (Fin k × Fin k) ≃ PlaneFree4 k :=
  (Equiv.sumProdDistrib _ _ _).symm

theorem lower_integral4 (g : ℝ[X] → ℝ≥0∞) (hg : Measurable (fun f : Sample k => g (realChar f))) :
    (∫⁻ H : PlaneFree4 k → ℝ, stdDensity H * g (base4 H).charpoly) =
      ∫⁻ f, g (realChar f) ∂law k := by
  have : IsProbabilityMeasure (stdLaw (Fin 2 × Fin k)) := by unfold stdLaw; infer_instance
  have : IsProbabilityMeasure (stdLaw (Fin k × Fin k)) := law_prob k
  have he (p : (Fin 2 × Fin k → ℝ) × Sample k) :
      base4 (mergeCoords (freeEquiv4 k) p) = Matrix.of fun i j => p.2 (i,j) := by
    ext i j
    exact mergeCoords_apply (freeEquiv4 k) p.1 p.2 (.inr (i,j))
  rw [← stdLaw_integral (fun H : PlaneFree4 k → ℝ => g (base4 H).charpoly),
    (mergeCoords_law (freeEquiv4 k)).lintegral_map_equiv]
  simp_rw [he]
  change (∫⁻ p, g (realChar p.2) ∂(stdLaw (Fin 2 × Fin k)).prod (stdLaw (Fin k × Fin k))) = _
  rw [lintegral_prod _ (show Measurable (fun p : (Fin 2 × Fin k → ℝ) × Sample k =>
    g (realChar p.2)) from hg.comp measurable_snd).aemeasurable]
  change (∫⁻ _ : Fin 2 × Fin k → ℝ, (∫⁻ f, g (realChar f) ∂law k) ∂stdLaw (Fin 2 × Fin k)) = _
  simp

theorem graph_law4 (g : ℝ[X] → ℝ[X] → ℝ≥0∞)
    (hm : Measurable (fun u : PairIndex (Fin k) → ℝ => fixedGraph4 (planeV u) (planeD u) g))
    (hg : ∀ C : Matrix (Fin 2) (Fin 2) ℝ, Measurable (fun f : Sample k => g C.charpoly (realChar f))) :
    (∫⁻ u : PairIndex (Fin k) → ℝ, fixedGraph4 (planeV u) (planeD u) g) =
      ENNReal.ofReal ((2*π)^k / k.factorial) *
        ∫⁻ c, stdDensity (packPlane (topBlock c) (0 : Matrix (Fin k) (Fin 2) ℝ)) *
          ∫⁻ f, g (topBlock c).charpoly (realChar f) ∂law k := by
  rw [graphAverage4 g hm]
  congr 1
  exact lintegral_congr fun c => congrArg (_ * ·) (lower_integral4 _ (hg (topBlock c)))

end Ginibre
end

/-! Recover the signed test from two finite nonnegative integrals. -/
noncomputable section
open MeasureTheory Real ComplexConjugate
open scoped ENNReal
namespace Ginibre

variable {n : ℕ}

def markedTest (S : Set ℂ) (t : ℂ) (a b d : ℝ) (f : Sample n) :=
  a + b * count S f + d * ‖(complexChar f).eval t‖^2

def innerTest (S : Set ℂ) (t : ℂ) (a b d : ℝ) (z : ℂ) (f : Sample n) :=
  ‖(complexChar f).eval z‖^2 * (a + b * (1 + count S f) +
    d * ‖(t-z)*(t-conj z)*(complexChar f).eval t‖^2)

def PlaneNN : Prop :=
  ∀ (k n : ℕ) (M : ℝ), 1 ≤ M → ∀ (t : ℂ) (a b d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ d →
    (∫⁻ f, ENNReal.ofReal (count (window n M) f) *
      ENNReal.ofReal (markedTest (window n M) t a b d f) ∂law (k+2)) =
    ∫⁻ z in window n M, ENNReal.ofReal (planeWeight z / k.factorial) *
      (∫⁻ f, ENNReal.ofReal (innerTest (window n M) t a b d z f) ∂law k)

theorem count_bound_ae (n : ℕ) (S : Set ℂ) :
    ∀ᵐ f ∂law n, ‖count S f‖ ≤ (n:ℝ) := by
  classical
  refine ae_of_all _ fun f => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (count_nonneg _ _)]
  exact Nat.cast_le.mpr ((Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (spectrum_card f))

theorem marked_int (n : ℕ) {S : Set ℂ} (hS : IsClosed S) (t : ℂ) (a b d : ℝ) :
    Integrable (fun f => count S f * markedTest S t a b d f) (law n) := by
  have := law_prob n
  have h : Integrable (fun f => ‖(complexChar f).eval t‖^2) (law n) := by
    simpa only [norm_mul,sq] using ((char_mom (n := n) t).mul (char_mom t)).int.norm
  have hc := (count_square n hS).integrable (by norm_num)
  exact (((integrable_const a).fun_add (hc.const_mul b)).fun_add
    (h.const_mul d)).bdd_mul hc.aestronglyMeasurable (count_bound_ae n S)

theorem inner_int (n : ℕ) {S : Set ℂ} (hS : IsClosed S) (t : ℂ) (a b d : ℝ) (z : ℂ) :
    Integrable (innerTest S t a b d z) (law n) := by
  have h : Integrable (fun f => ‖(complexChar f).eval z‖^2) (law n) := by
    simpa only [norm_mul,sq] using ((char_mom (n := n) z).mul (char_mom z)).int.norm
  have hh : Integrable (fun f => ‖(complexChar f).eval z‖^2 * ‖(complexChar f).eval t‖^2)
      (law n) := by
    simpa only [fourVal,norm_mul,sq,mul_assoc] using (fourVal_int (n := n) z z t t).norm
  have hc := h.mul_bdd (measurable_count n hS).aestronglyMeasurable (count_bound_ae n S)
  refine (((h.const_mul (a+b)).fun_add (hc.const_mul b)).fun_add
    (hh.const_mul (d * ‖(t-z)*(t-conj z)‖^2))).congr (ae_of_all _ fun f => ?_)
  simp only [innerTest,norm_mul]
  ring

theorem charC_eval_cont (n : ℕ) :
    Continuous (fun p : ℂ × Sample n => (complexChar p.2).eval p.1) := by
  simp_rw [← charMatrix4_det]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [charMatrix4,Matrix.sub_apply,Matrix.of_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
  split <;> fun_prop

theorem inner_meas (n : ℕ) {S : Set ℂ} (hS : IsClosed S) (t : ℂ) (a b d : ℝ) :
    Measurable (fun p : ℂ × Sample n => innerTest S t a b d p.1 p.2) := by
  have hm := (charC_eval_cont n).measurable
  have ht : Measurable (fun p : ℂ × Sample n => (complexChar p.2).eval t) :=
    hm.comp (measurable_const.prodMk measurable_snd)
  have hc : Measurable (fun p : ℂ × Sample n => count S p.2) :=
    (measurable_count n hS).comp measurable_snd
  unfold innerTest
  fun_prop

theorem planeWeight_nn (z : ℂ) : 0 ≤ planeWeight z := by
  unfold planeWeight weight
  exact mul_nonneg (div_nonneg (integral_nonneg fun _ => (exp_pos _).le) pi_pos.le) (exp_pos _).le

theorem planeWeight_meas : Measurable planeWeight := by
  have h : Measurable (fun p : ℂ × ℝ => weightIntegrand p.1.im p.2) := by
    unfold weightIntegrand
    fun_prop
  exact ((StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))
    h.stronglyMeasurable).measurable.div_const _).mul (by fun_prop)

def planeDensity (n : ℕ) (S : Set ℂ) (t : ℂ) (a b d : ℝ) (z : ℂ) :=
  planeWeight z / n.factorial * ∫ f, innerTest S t a b d z f ∂law n

theorem positive_plane (hp : PlaneNN) (k n : ℕ) {M : ℝ} (hm : 1 ≤ M) (t : ℂ)
    {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    let S := window n M
    IntegrableOn (planeDensity k S t a b d) S ∧
      (∫ f, count S f * markedTest S t a b d f ∂law (k+2)) =
        ∫ z in S, planeDensity k S t a b d z := by
  let S := window n M
  have hS : IsClosed S := (window_compact n M).isClosed
  have := law_prob k
  have hi := marked_int (k+2) hS t a b d
  have hn (f : Sample (k+2)) : 0 ≤ count S f * markedTest S t a b d f := by
    have := count_nonneg S f
    unfold markedTest
    positivity
  have hn' (z : ℂ) (f : Sample k) : 0 ≤ innerTest S t a b d z f := by
    have := count_nonneg S f
    unfold innerTest
    positivity
  have hw (z : ℂ) : 0 ≤ planeWeight z / k.factorial := div_nonneg (planeWeight_nn z) (by positivity)
  have hc : Measurable (planeDensity k S t a b d) := (planeWeight_meas.div_const _).mul
    (StronglyMeasurable.integral_prod_right' (inner_meas k hS t a b d).stronglyMeasurable).measurable
  have hpos : 0 ≤ᵐ[volume.restrict S] planeDensity k S t a b d :=
    ae_of_all _ fun z => mul_nonneg (hw z) (integral_nonneg (hn' z))
  have he : ENNReal.ofReal (∫ f, count S f * markedTest S t a b d f ∂law (k+2)) =
      ∫⁻ z in S, ENNReal.ofReal (planeDensity k S t a b d z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    simp_rw [ENNReal.ofReal_mul (count_nonneg S _)]
    refine (hp k n M hm t a b d ha hb hd).trans (lintegral_congr fun z => ?_)
    rw [planeDensity,ENNReal.ofReal_mul (hw z),
      ofReal_integral_eq_lintegral_ofReal (inner_int k hS t a b d z) (ae_of_all _ (hn' z))]
  have hj : IntegrableOn (planeDensity k S t a b d) S := ⟨hc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hpos).mpr (by rw [← he]; exact ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hj hpos] at he
  exact ⟨hj,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) (integral_nonneg_of_ae hpos)).mp he⟩

theorem plane_of_nn (hp : PlaneNN) : PlaneTransfer := by
  intro k n M hm t a b d
  have hS := (window_compact n M).isClosed
  obtain ⟨h1,e1⟩ := positive_plane hp k n hm t (show 0 ≤ a + |a| by linarith [neg_le_abs a])
    (show 0 ≤ b + |b| by linarith [neg_le_abs b]) (show 0 ≤ d + |d| by linarith [neg_le_abs d])
  obtain ⟨h0,e0⟩ := positive_plane hp k n hm t (abs_nonneg a) (abs_nonneg b) (abs_nonneg d)
  have he := congrArg₂ (· - ·) e1 e0
  rw [← integral_sub (marked_int _ hS _ _ _ _) (marked_int _ hS _ _ _ _),← integral_sub h1 h0] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun f => ?_)
    dsimp [markedTest]
    ring
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [planeDensity]
    rw [← mul_sub,← integral_sub (inner_int _ hS _ _ _ _ _) (inner_int _ hS _ _ _ _ _)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    dsimp [innerTest]
    ring

theorem of_nn (hp : PlaneNN) :
    Filter.Tendsto OMA.S_mo_445195.p Filter.atTop (nhds 0) :=
  of_complex_transfer (plane_of_nn hp) fourth_moment

end Ginibre
end

noncomputable section
open MeasureTheory Matrix Polynomial Set ComplexConjugate
open scoped ENNReal
namespace Ginibre

variable {k : ℕ}

theorem marked_sum (S : Set ℂ) (f : Sample k) (hf : (spectrumOf f).Nodup)
    (r : ℝ≥0∞) :
    (∑ z ∈ (complexChar f).roots.toFinset, S.indicator (fun _ => r) z) =
      ENNReal.ofReal (count S f) * r := by
  classical
  have he : (complexChar f).roots = spectrumOf f := by
    rw [complexChar,realChar,← Matrix.charpoly_map]
    rfl
  unfold Set.indicator
  rw [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp [count,Finset.card,Finset.filter,Multiset.dedup_eq_self.mpr hf]

theorem charC_plane (D : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) (hi : 0 < z.im)
    (hz : planePoint D = z) : charC D = (X-C z)*(X-C (conj z)) := by
  have h := (planePoint_spec D z hi).mpr hz
  rw [charC,Matrix.charpoly_map,Matrix.charpoly_fin_two,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,map_C] at h ⊢
  rw [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_C] at h
  have ht : algebraMap ℝ ℂ D.trace = z + conj z := by
    have ht := congrArg Complex.re hz
    simp [planePoint] at ht
    apply Complex.ext <;> simp
    linarith
  have hd : algebraMap ℝ ℂ D.det = z * conj z := by
    rw [ht] at h
    linear_combination h
  rw [ht,hd,map_add,map_mul]
  ring

theorem remove_mark {S : Set ℂ} (hi : ∀ z ∈ S, 0 < z.im) (t : ℂ) (a b d : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (f : Sample (k+2)) (u : Sample k)
    (he : complexChar f = charC D * complexChar u) (z : ℂ) (hz : z ∈ S)
    (hp : planePoint D = z) :
    ‖(complexChar u).eval z‖^2 * markedTest S t a b d f = innerTest S t a b d z u := by
  classical
  rw [charC_plane D z (hi z hz) hp] at he
  have hc : count S f = 1 + count S u := by
    have h0 {n : ℕ} (v : Sample n) : spectrumOf v = (complexChar v).roots := by
      rw [complexChar,realChar,← Matrix.charpoly_map]
      rfl
    have hn : conj z ∉ S := by
      intro h
      have := hi _ h
      simp at this
      linarith [hi z hz]
    have hu : complexChar u ≠ 0 := Polynomial.map_ne_zero (Matrix.charpoly_monic _).ne_zero
    rw [count,count,h0,h0,he,roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hu),
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),roots_X_sub_C,roots_X_sub_C]
    simp [Multiset.filter_add,hz,hn,add_comm]
  simp only [markedTest,he,hc,innerTest,eval_mul,eval_sub,eval_X,eval_C]

end Ginibre
end

noncomputable section
open MeasureTheory Matrix Polynomial Set ComplexConjugate Real
open scoped ENNReal
namespace Ginibre

variable {k : ℕ}

def pointOf (P : ℝ[X]) : ℂ := ⟨-P.coeff 1/2, √(P.coeff 0 - (-P.coeff 1/2)^2)⟩

theorem pointOf_char (D : Matrix (Fin 2) (Fin 2) ℝ) : pointOf D.charpoly = planePoint D := by
  simp [pointOf,Matrix.charpoly_fin_two,coeff_X_pow,planePoint]

open scoped Classical in
def observed (S : Set ℂ) (t : ℂ) (a b d : ℝ) (P R : ℝ[X]) :=
  let p := R.map (algebraMap ℝ ℂ)
  S.indicator (fun z => ENNReal.ofReal (‖p.eval z‖^2 *
    (a + b * (1 + ((p.roots.filter (· ∈ S)).card:ℝ)) +
      d * ‖(t-z)*(t-conj z)*p.eval t‖^2))) (pointOf P)

theorem observed_eq (S : Set ℂ) (t : ℂ) (a b d : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (f : Sample k) : observed S t a b d D.charpoly (realChar f) =
      S.indicator (fun z => ENNReal.ofReal (innerTest S t a b d z f)) (planePoint D) := by
  rw [observed,pointOf_char]
  simp only [innerTest,count,spectrumOf,OMA.S_mo_445195.eigs,Matrix.charpoly_map,complexChar,realChar]

def planeResidual (Y : PlaneFree k → ℝ) (u : PairIndex (Fin k) → ℝ) : Sample k :=
  fun p => (planeB Y - planeV u * planeW Y) p.1 p.2

def planeIntegrand (S : Set ℂ) (t : ℂ) (a b d : ℝ) (Y : PlaneFree k → ℝ)
    (u : PairIndex (Fin k) → ℝ) :=
  stdDensity Y * stdDensity (planeColumn (planeW Y) (planeB Y) u) *
    observed S t a b d (planeD u).charpoly (realChar (planeResidual Y u))

theorem planeIntegrand_meas {S : Set ℂ} (hS : IsClosed S) (t : ℂ) (a b d : ℝ) :
    Measurable (Function.uncurry (planeIntegrand (k := k) S t a b d)) := by
  have hm : Measurable (fun p : (PlaneFree k → ℝ) × (PairIndex (Fin k) → ℝ) =>
      planeColumn (planeW p.1) (planeB p.1) p.2) := by
    apply measurable_pi_lambda
    rintro ((i|i)|(i|i)) <;>
      simp [planeColumn,packPlane,planeD,planeV,planeW,planeB,Matrix.mul_apply] <;> fun_prop
  have hr : Measurable (Function.uncurry (planeResidual (k := k))) := by
    apply measurable_pi_lambda
    intro i
    simp [Function.uncurry,planeResidual,planeB,planeW,planeV,Matrix.mul_apply]
    fun_prop
  have hp := planeMark_meas (k := k)
  have hx : Measurable (fun p : (PlaneFree k → ℝ) × (PairIndex (Fin k) → ℝ) =>
      planeMark p.2) := hp.comp measurable_snd
  change Measurable (fun p : (PlaneFree k → ℝ) × (PairIndex (Fin k) → ℝ) => planeIntegrand S t a b d p.1 p.2)
  simp only [planeIntegrand,observed_eq]
  apply ((stdDensity_meas.comp measurable_fst).mul (stdDensity_meas.comp hm)).mul
  have hg := ((inner_meas k hS t a b d).comp (hx.prodMk hr)).ennreal_ofReal
  convert hg.indicator (hx hS.measurableSet) using 1
  funext p
  by_cases h : planePoint (planeD p.2) ∈ S
  · rw [indicator_of_mem h, indicator_of_mem (show p ∈ (fun p => planeMark p.2) ⁻¹' S from h)]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ (fun p => planeMark p.2) ⁻¹' S from h)]

theorem marked_graph {S : Set ℂ} (hS : IsCompact S) (hi : ∀ z ∈ S, 0 < z.im)
    (t : ℂ) (a b d : ℝ) :
    (∫⁻ f, ENNReal.ofReal (count S f) * ENNReal.ofReal (markedTest S t a b d f) ∂law (k+2)) =
      ∫⁻ u : PairIndex (Fin k) → ℝ, fixedGraph4 (planeV u) (planeD u) (observed S t a b d) := by
  let g := fun f : Sample (k+2) => ENNReal.ofReal (markedTest S t a b d f)
  have hc := measurable_count (k+2) hS.isClosed
  have hg : Measurable g := by
    have ht : Measurable (fun f : Sample (k+2) => (complexChar f).eval t) :=
      (charC_eval_cont _).measurable.comp (measurable_const.prodMk measurable_id)
    unfold g markedTest
    fun_prop
  have he : (fun f => ∑ z ∈ (complexChar f).roots.toFinset, S.indicator (fun _ => g f) z)
      =ᵐ[law (k+2)] (fun f => ENNReal.ofReal (count S f)*g f) := by
    filter_upwards [simple_spectrum (k+2)] with f hf
    exact marked_sum S f hf _
  have hh := gaussian_plane hS hi (fun f _ => g f) (hg.comp measurable_fst)
    ((hc.ennreal_ofReal.mul hg).aemeasurable.congr he.symm)
  rw [lintegral_congr_ae he] at hh
  refine hh.trans ?_
  have swap := lintegral_lintegral_swap (μ := volume) (ν := volume) (planeIntegrand_meas (k := k) hS.isClosed t a b d).aemeasurable
  refine Eq.trans ?_ swap
  rw [stdLaw_integral]
  refine lintegral_congr fun Y => ?_
  rw [← lintegral_const_mul' _ _ (show stdDensity Y ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun u => ?_
  let f := mergeCoords (planeEntry k) (planeColumn (planeW Y) (planeB Y) u,Y)
  let r := planeResidual Y u
  have hf : complexChar f = charC (planeD u) * complexChar r := by
    unfold f
    rw [plane_entry_char,plane_factorization,complexChar,realChar,← Matrix.charpoly_map]
    rfl
  have hr : charC (planeB Y - planeV u * planeW Y) = complexChar r := by
    rw [complexChar,realChar,← Matrix.charpoly_map]
    rfl
  rw [planeIntegrand,observed_eq,hr,← show planeMark u = planePoint (planeD u) from rfl]
  by_cases hz : planeMark u ∈ S
  · rw [indicator_of_mem hz, indicator_of_mem hz,← remove_mark hi t a b d _ f r hf _ hz rfl,
      ENNReal.ofReal_mul (sq_nonneg _)]
    unfold g f r
    ac_rfl
  · rw [indicator_of_notMem hz,indicator_of_notMem hz]
    simp

end Ginibre
end

noncomputable section
open MeasureTheory Real Matrix Set
open scoped ENNReal
namespace Ginibre

theorem upper_integral {S : Set ℂ} (hs : MeasurableSet S) (hi : ∀ z ∈ S, 0 < z.im)
    (G : ℂ → ℝ≥0∞) (hg : Measurable G) :
    (∫⁻ z in S, G z) = ∫⁻ x : ℝ, ∫⁻ y in Ioi (0:ℝ), S.indicator G ⟨x,y⟩ := by
  rw [← lintegral_indicator hs,← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding,Measure.volume_eq_prod,
    lintegral_prod (fun p => S.indicator G (Complex.measurableEquivRealProd.symm p)) ((hg.indicator hs).comp
      Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y => ?_
  change S.indicator G ⟨x,y⟩ = _
  by_cases h : 0 < y
  · rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from h)]
  · rw [indicator_of_notMem (show (⟨x,y⟩ : ℂ) ∉ S from fun hz => h (hi _ hz)),
      indicator_of_notMem (show y ∉ Ioi (0:ℝ) from h)]

def topScale (k : ℕ) := ((√(2*π))⁻¹)^(2*k+4)

theorem top_density (k : ℕ) (c : TopPair → ℝ) :
    stdDensity (packPlane (topBlock c) (0 : Matrix (Fin k) (Fin 2) ℝ)) =
      ENNReal.ofReal (topScale k) * ENNReal.ofReal (exp (-topCost c)) := by
  have he : packPlane (topBlock c) (0 : Matrix (Fin k) (Fin 2) ℝ) =
      Sum.elim c (0 : Fin k ⊕ Fin k → ℝ) := by
    funext i
    rcases i with i|i
    · exact congrFun (topVec_block c) i
    · cases i <;> rfl
  rw [stdDensity_formula,he,← ENNReal.ofReal_mul (by unfold topScale; positivity)]
  simp [PairIndex,topScale,topCost,Fintype.sum_sum_type,
    show 2+2+(k+k) = 2*k+4 by omega]
  ring_nf

theorem norm_factor (k : ℕ) (x y : ℝ) :
    (2*π)^k / k.factorial * topScale k * (4*π) *
      (exp (-x^2-y^2) * (π * weight y)) = planeWeight ⟨x,y⟩ / k.factorial := by
  have he : ‖(⟨x,y⟩ : ℂ)‖^2 = x^2+y^2 := by rw [Complex.sq_norm]; simp [Complex.normSq_apply,sq]
  rw [planeWeight,he,neg_add,← sub_eq_add_neg,topScale,inv_pow,show 2*k+4 = 2*(k+2) by omega,
    pow_mul,sq_sqrt (by positivity),pow_add]
  change _ = weight y * _ / _
  field_simp
  ring

theorem top_normalized (k : ℕ) {S : Set ℂ} (hs : MeasurableSet S) (hi : ∀ z ∈ S, 0 < z.im)
    (G : ℂ → ℝ≥0∞) (hg : Measurable G) :
    ENNReal.ofReal ((2*π)^k / k.factorial) *
      (∫⁻ c, stdDensity (packPlane (topBlock c) (0 : Matrix (Fin k) (Fin 2) ℝ)) *
        S.indicator G (planePoint (topBlock c))) =
      ∫⁻ z in S, ENNReal.ofReal (planeWeight z / k.factorial) * G z := by
  let F := fun x y : ℝ => S.indicator G ⟨x,y⟩
  have hm : Measurable (Function.uncurry F) :=
    (hg.indicator hs).comp Complex.measurableEquivRealProd.symm.measurable
  have he (c : TopPair → ℝ) : stdDensity (packPlane (topBlock c) (0 : Matrix (Fin k) (Fin 2) ℝ)) *
      S.indicator G (planePoint (topBlock c)) = ENNReal.ofReal (topScale k) * topTest F c := by
    rw [top_density,mul_assoc,topTest]
    split
    · rfl
    · rename_i h
      have hn : planePoint (topBlock c) ∉ S :=
        fun hc => h (sqrt_pos.mp (hi _ hc))
      rw [indicator_of_notMem hn,mul_zero]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,topBlock_integral F hm,
    upper_integral hs hi (fun z => ENNReal.ofReal (planeWeight z / k.factorial) * G z) ((planeWeight_meas.div_const _).ennreal_ofReal.mul hg)]
  simp only [← mul_assoc]
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_congr fun y => ?_
  by_cases hz : (⟨x,y⟩ : ℂ) ∈ S
  · simp only [F,indicator_of_mem hz,← mul_assoc]
    conv_rhs =>
      rw [← norm_factor k x y,ENNReal.ofReal_mul (by unfold topScale; positivity),
        ENNReal.ofReal_mul (by unfold topScale; positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4)]
    ac_rfl
  · simp [F,hz]

theorem observed_normalized (k : ℕ) {S : Set ℂ} (hS : IsCompact S)
    (hi : ∀ z ∈ S, 0 < z.im) (t : ℂ) (a b d : ℝ) :
    ENNReal.ofReal ((2*π)^k / k.factorial) *
      (∫⁻ c, stdDensity (packPlane (topBlock c) (0 : Matrix (Fin k) (Fin 2) ℝ)) *
        ∫⁻ f, observed S t a b d (topBlock c).charpoly (realChar f) ∂law k) =
      ∫⁻ z in S, ENNReal.ofReal (planeWeight z / k.factorial) *
        (∫⁻ f, ENNReal.ofReal (innerTest S t a b d z f) ∂law k) := by
  have := law_prob k
  let G := fun z => ∫⁻ f, ENNReal.ofReal (innerTest S t a b d z f) ∂law k
  have hg : Measurable G := Measurable.lintegral_prod_right
    (inner_meas k hS.isClosed t a b d).ennreal_ofReal
  refine Eq.trans ?_ (top_normalized k hS.measurableSet hi G hg)
  congr 1
  refine lintegral_congr fun c => ?_
  simp_rw [observed_eq]
  by_cases hz : planePoint (topBlock c) ∈ S
  · simp only [indicator_of_mem hz,G]
  · simp [hz]

end Ginibre
end

noncomputable section
open MeasureTheory Matrix Set
open scoped ENNReal
namespace Ginibre

theorem plane_nn4 : PlaneNN := by
  intro k n M hM t a b d _ _ _
  let S := window n M
  have hs : IsCompact S := window_compact n M
  have hi : ∀ z ∈ S, 0 < z.im := fun _ hz => window_im hM hz
  have hm : Measurable (fun u : PairIndex (Fin k) → ℝ =>
      fixedGraph4 (planeV u) (planeD u) (observed S t a b d)) :=
    Measurable.lintegral_prod_left (μ := volume)
      (planeIntegrand_meas (k := k) hs.isClosed t a b d)
  have hg (C : Matrix (Fin 2) (Fin 2) ℝ) :
      Measurable (fun f : Sample k => observed S t a b d C.charpoly (realChar f)) := by
    simp only [observed_eq]
    by_cases h : planePoint C ∈ S
    · simp only [indicator_of_mem h]
      exact ((inner_meas k hs.isClosed t a b d).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    · simp only [indicator_of_notMem h]
      exact measurable_const
  exact (marked_graph (k := k) hs hi t a b d).trans
    ((graph_law4 _ hm hg).trans (observed_normalized k hs hi t a b d))

theorem plane_transfer4 : PlaneTransfer := plane_of_nn plane_nn4

end Ginibre
end

theorem OMA.solution : type_of% @OMA.S_mo_445195.main :=
  Ginibre.of_complex_transfer Ginibre.plane_transfer4 Ginibre.fourth_moment
