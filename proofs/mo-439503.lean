import OMAStatements.S_mo_439503

open MeasureTheory
open OMA.S_mo_439503

namespace OMA.MO439503

def u : ZPoint := (1, 0)
def v : ZPoint := (0, 1)

theorem quadrant : cone u v = {x | 0 ≤ x 0} ∩ {x | 0 ≤ x 1} := by
  ext x
  simp [cone, u, v]

theorem loc_coord (z : ZPoint) :
    loc z 0 = (z.1 : ℝ) ∧ loc z 1 = (z.2 : ℝ) := by
  constructor <;> rfl

theorem shell_mem {m : ℕ} {z : ZPoint} (hx : 0 ≤ z.1) (hy : 0 ≤ z.2)
    (h : z.1 ^ 2 + z.2 ^ 2 = (m : ℤ)) : z ∈ shell u v m := by
  have hx' : z.1 ≤ z.1 ^ 2 := by
    by_cases h0 : z.1 = 0
    · simp [h0]
    · nlinarith [mul_nonneg hx (show 0 ≤ z.1 - 1 by omega)]
  have hy' : z.2 ≤ z.2 ^ 2 := by
    by_cases h0 : z.2 = 0
    · simp [h0]
    · nlinarith [mul_nonneg hy (show 0 ≤ z.2 - 1 by omega)]
  have hm : (0 : ℤ) ≤ (m : ℤ) := by positivity
  unfold shell
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨by linarith, by linarith [sq_nonneg z.2]⟩,
    ⟨by linarith, by linarith [sq_nonneg z.1]⟩⟩, h,
    by simpa [quadrant, (loc_coord z).1, (loc_coord z).2] using And.intro hx hy⟩

def gp : GaussianInt := ⟨2, 1⟩
def gm : GaussianInt := ⟨2, -1⟩
-- Reduce modulo 5 with the imaginary unit sent to 2.
def red : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨2, by decide +kernel⟩

theorem red_gp : red gp = 4 := by decide +kernel
theorem red_gm : red gm = 0 := by decide +kernel
theorem gp_nz : gp ≠ 0 := by decide +kernel
theorem gm_nz : gm ≠ 0 := by decide +kernel

def candidate (k j : ℕ) : GaussianInt := gp ^ j * gm ^ (k - j)

theorem candidate_ne {k i j : ℕ} (hi : i < j) (hj : j ≤ k) :
    candidate k i ≠ candidate k j := by
  intro h
  let d := j - i
  have hd : d ≠ 0 := by dsimp [d]; omega
  have h₁ : j = i + d := by dsimp [d]; omega
  have h₂ : k - i = (k - j) + d := by dsimp [d]; omega
  -- Cancel the common powers and compare the remaining powers modulo 5.
  have h' : (gp ^ i * gm ^ (k - j)) * gm ^ d =
      (gp ^ i * gm ^ (k - j)) * gp ^ d := calc
    _ = candidate k i := by rw [candidate, h₂, pow_add, mul_assoc]
    _ = candidate k j := h
    _ = _ := by
      unfold candidate
      conv_lhs => lhs; rw [h₁, pow_add]
      ac_rfl
  have hc := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ gp_nz) (pow_ne_zero _ gm_nz)) h'
  have hr := congrArg red hc
  rw [map_pow, map_pow, red_gm, red_gp, zero_pow hd] at hr
  have h4 : (4 : ZMod 5) ≠ 0 := by decide +kernel
  have : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  exact (pow_ne_zero d h4) hr.symm

theorem candidate_inj (k : ℕ) : Function.Injective (fun j : Fin (k + 1) => candidate k j) := by
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact False.elim (candidate_ne hij (by omega : j.val ≤ k) h)
  · exact hij
  · exact False.elim (candidate_ne hij (by omega : i.val ≤ k) h.symm)

theorem candidate_norm (k j : ℕ) (hj : j ≤ k) :
    (candidate k j).re ^ 2 + (candidate k j).im ^ 2 = ((5 ^ k : ℕ) : ℤ) := by
  have hn (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
    rw [Zsqrtd.norm_def]
    ring
  have hp : Zsqrtd.norm gp = 5 := by decide +kernel
  have hm : Zsqrtd.norm gm = 5 := by decide +kernel
  have he : j + (k-j) = k := by omega
  rw [← hn]
  change Zsqrtd.normMonoidHom (candidate k j) = _
  rw [candidate, map_mul, map_pow, map_pow]
  change Zsqrtd.norm gp ^ j * Zsqrtd.norm gm ^ (k-j) = _
  rw [hp, hm, ← pow_add, he]
  norm_cast

def signedCode (z : GaussianInt) : Bool × Bool := (decide (0 ≤ z.re), decide (0 ≤ z.im))

theorem eq_of_abs_sign {x y : ℤ} (ha : |x| = |y|)
    (hs : decide (0 ≤ x) = decide (0 ≤ y)) : x = y := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := by simpa [hx, eq_comm] using hs
    simpa [abs_of_nonneg hx, abs_of_nonneg hy] using ha
  · have hy : ¬ 0 ≤ y := by simpa [hx, eq_comm] using hs
    simpa [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)] using ha

theorem shell_card (k : ℕ) : k + 1 ≤ 4 * (shell u v (5 ^ k)).card := by
  classical
  -- The absolute coordinates and the two signs recover the signed point.
  let f (j : Fin (k + 1)) : (shell u v (5 ^ k)) × (Bool × Bool) :=
    let z := candidate k j
    (⟨(|z.re|, |z.im|), shell_mem (abs_nonneg _) (abs_nonneg _) (by
      rw [sq_abs, sq_abs]
      exact candidate_norm k j (by omega : j.val ≤ k))⟩, signedCode z)
  have hf : Function.Injective f := by
    intro i j h
    apply candidate_inj k
    have ha := congrArg (fun p => (p.1.val : ZPoint)) h
    have hs := congrArg Prod.snd h
    apply Zsqrtd.ext
    · exact eq_of_abs_sign (congrArg Prod.fst ha) (congrArg Prod.fst hs)
    · exact eq_of_abs_sign (congrArg Prod.snd ha) (congrArg Prod.snd hs)
  simpa [Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    Fintype.card_le_of_injective f hf

theorem phase_odd {m : ℕ} (hm : Odd (m : ℤ)) {z : ZPoint}
    (hz : z.1 ^ 2 + z.2 ^ 2 = (m : ℤ)) : phase (1/2) (1/2) (loc z) = -1 := by
  have ho : Odd (z.1 + z.2) := by
    rw [← hz, Int.odd_add, ← Int.not_odd_iff_even, Int.odd_pow, Int.odd_pow] at hm
    simpa [Int.odd_add, ← Int.not_odd_iff_even] using hm
  unfold phase
  rw [(loc_coord z).1, (loc_coord z).2]
  have he : 2 * (Real.pi : ℂ) * Complex.I *
      (((1 / 2 : ℝ) : ℂ) * ((z.1 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * ((z.2 : ℝ) : ℂ)) =
      ((z.1 + z.2 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul, Complex.exp_pi_mul_I, ho.neg_one_zpow]

theorem norm_shellSum (k : ℕ) :
    ‖shellSum u v (1/2) (1/2) (5 ^ k)‖ = ((shell u v (5 ^ k)).card : ℝ) := by
  classical
  have hodd : Odd ((5 ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show Odd (5 : ℤ) from ⟨2, by norm_num⟩).pow
  unfold shellSum
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℂ))]
  · simp
  · intro z hz
    apply phase_odd hodd
    unfold shell at hz
    exact (Finset.mem_filter.mp hz).2.1

theorem phase_continuous (a b : ℝ) : Continuous (phase a b) := by
  have h₀ : Continuous (fun x : E => x 0) := PiLp.continuous_apply _ _ _
  have h₁ : Continuous (fun x : E => x 1) := PiLp.continuous_apply _ _ _
  unfold phase
  fun_prop

theorem phase_norm (a b : ℝ) (x : E) : ‖phase a b x‖ = 1 := by
  norm_num [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem integral_bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖regionIntegral u v (1/2) (1/2) t - regionIntegral u v (1/2) (1/2) s‖ ≤
      Real.pi * (t - s) := by
  let ball (r : ℝ) := Metric.closedBall (0 : E) (Real.sqrt r)
  let region (r : ℝ) := cone u v ∩ ball r
  have hball : ball s ⊆ ball t := Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt hst)
  have hreg : region s ⊆ region t := Set.inter_subset_inter_right _ hball
  have hclosed : IsClosed (cone u v) := by
    rw [quadrant]
    exact (isClosed_le continuous_const (PiLp.continuous_apply _ _ _)).inter
      (isClosed_le continuous_const (PiLp.continuous_apply _ _ _))
  have hmeas : MeasurableSet (region s) := hclosed.measurableSet.inter measurableSet_closedBall
  have hint : IntegrableOn (phase (1/2) (1/2)) (region t) volume :=
    ((phase_continuous _ _).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) (Real.sqrt t))).mono_set Set.inter_subset_right
  -- The difference of the cone regions lies in the full annulus.
  have hsub : region t \ region s ⊆ ball t \ ball s := by
    rintro x ⟨⟨hc, ht⟩, hn⟩
    exact ⟨ht, fun hx => hn ⟨hc, hx⟩⟩
  have hfin (r : ℝ) : volume (ball r) < ⊤ :=
    (isCompact_closedBall (0 : E) (Real.sqrt r)).measure_lt_top
  have hann : volume (ball t \ ball s) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt (hfin t)
  change ‖(∫ x in region t, phase (1/2) (1/2) x) -
      (∫ x in region s, phase (1/2) (1/2) x)‖ ≤ _
  rw [← setIntegral_sdiff hmeas hint hreg]
  calc
    _ ≤ volume.real (region t \ region s) := by
      simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
        ((measure_mono hsub).trans_lt hann) (fun x _ => (phase_norm _ _ x).le)
    _ ≤ volume.real (ball t \ ball s) := ENNReal.toReal_mono hann.ne (measure_mono hsub)
    _ = _ := by
      have hv (r : ℝ) (hr : 0 ≤ r) : volume.real (ball r) = r * Real.pi := by
        simp only [ball, Measure.real, EuclideanSpace.volume_closedBall_fin_two,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
          ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt hr]
      have hd : volume.real (ball t \ ball s) = volume.real (ball t) - volume.real (ball s) := by
        simp only [Measure.real, measure_sdiff hball measurableSet_closedBall.nullMeasurableSet
          (hfin s).ne, ENNReal.toReal_sub_of_le (measure_mono hball) (hfin t).ne]
      rw [hd, hv s hs, hv t (hs.trans hst)]
      ring

theorem half_nonint (z : ℤ) : (1/2 : ℝ) ≠ (z : ℝ) := by
  intro h
  have hh : ((2 * z : ℤ) : ℝ) = 1 := by push_cast; linarith
  have hh' : 2 * z = 1 := by exact_mod_cast hh
  omega

theorem floor_before {m : ℕ} (hm : 0 < m) : ⌊(m : ℝ) - 1/2⌋₊ + 1 = m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hh : (0 : ℝ) ≤ (n.succ : ℝ) - 1/2 := by
    rw [Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf : ⌊(n.succ : ℝ) - 1/2⌋₊ = n := by
    apply (Nat.floor_eq_iff hh).mpr
    rw [Nat.cast_succ]
    constructor <;> linarith
  rw [hf]

end OMA.MO439503

open OMA.MO439503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439503.main) := by
  intro h
  obtain ⟨K, hK⟩ := h u v (by norm_num [u, v]) (1/2) (1/2) half_nonint half_nonint
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (2 * K + Real.pi / 2))
  let m : ℕ := 5 ^ k
  have hm : 0 < m := by dsimp [m]; positivity
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hs : (0 : ℝ) ≤ (m : ℝ) - 1/2 := by linarith
  let P := ∑ n ∈ Finset.range m, shellSum u v (1/2) (1/2) n
  let A := shellSum u v (1/2) (1/2) m
  let Q := regionIntegral u v (1/2) (1/2) (m : ℝ)
  let R := regionIntegral u v (1/2) (1/2) ((m : ℝ) - 1/2)
  have hQ : ‖P + A - Q‖ ≤ K := by
    simpa only [Nat.floor_natCast, Finset.sum_range_succ, P, A, Q] using
      hK (m : ℝ) (Nat.cast_nonneg m)
  have hR : ‖P - R‖ ≤ K := by
    simpa only [floor_before hm, P, R] using hK ((m : ℝ) - 1/2) hs
  have hI : ‖Q - R‖ ≤ Real.pi / 2 := by
    have hd := integral_bound hs (show (m : ℝ) - 1/2 ≤ (m : ℝ) by linarith)
    change ‖Q - R‖ ≤ _ at hd
    convert hd using 1
    ring
  have hA : ‖A‖ ≤ 2 * K + Real.pi / 2 := calc
    ‖A‖ = ‖((P + A - Q) - (P - R)) + (Q - R)‖ := by congr 1; abel
    _ ≤ ‖(P + A - Q) - (P - R)‖ + ‖Q - R‖ := norm_add_le _ _
    _ ≤ (‖P + A - Q‖ + ‖P - R‖) + ‖Q - R‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 2 * K + Real.pi / 2 := by linarith
  change ‖shellSum u v (1/2) (1/2) (5 ^ k)‖ ≤ _ at hA
  rw [norm_shellSum] at hA
  have hc : (k : ℝ) + 1 ≤ 4 * ((shell u v (5 ^ k)).card : ℝ) := by
    exact_mod_cast shell_card k
  linarith
