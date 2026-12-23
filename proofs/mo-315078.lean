import OMAStatements.S_mo_315078
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The point `1 / 4` obstructs weak self-similarity. Its small patches become
arbitrarily dense at the scale of their radius, yet have a missing midpoint
well inside the patch. Pulling these patches back to balls of uniformly
positive radius would put those missing points in the interior of the set.
-/

open Function Set Metric Filter
open scoped Topology ComplexConjugate

namespace MO315078Disproof

open OMA.S_mo_315078

private noncomputable def orbit (c : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => orbit c n ^ 2 + c

private theorem orbit_iterate (c : ℂ) (n : ℕ) :
    orbit c n = (fun z : ℂ => z ^ 2 + c)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, iterate_succ_apply', ← ih]

private theorem mem_iff_bounded (c : ℂ) :
    c ∈ mandelbrotSet ↔ ∃ C : ℝ, ∀ n : ℕ, ‖orbit c n‖ ≤ C := by
  change Bornology.IsBounded
    (range fun n : ℕ => (fun z : ℂ => z ^ 2 + c)^[n] 0) ↔ _
  rw [isBounded_iff_forall_norm_le]
  simp only [forall_mem_range, orbit_iterate]

private theorem orbit_escape {c : ℂ} {n : ℕ}
    (h₂ : 2 < ‖orbit c n‖) (hc : ‖c‖ ≤ ‖orbit c n‖) : c ∉ mandelbrotSet := by
  let R := ‖orbit c n‖
  let δ := R * (R - 2)
  have hR : 2 < R := h₂
  have hδ : 0 < δ := mul_pos (by linarith) (by linarith)
  have grow : ∀ k : ℕ, R + (k : ℝ) * δ ≤ ‖orbit c (n + k)‖ := by
    intro k
    induction k with
    | zero => simp [R]
    | succ k ih =>
      have hRn : R ≤ ‖orbit c (n + k)‖ :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)).trans ih
      have hstep : ‖orbit c (n + k)‖ ^ 2 - ‖c‖ ≤ ‖orbit c (n + k + 1)‖ := by
        rw [orbit]
        have h := norm_sub_norm_le (orbit c (n + k) ^ (2 : ℕ)) (-c)
        rwa [norm_pow, norm_neg, sub_neg_eq_add] at h
      have hmul := mul_nonneg (show 0 ≤ ‖orbit c (n + k)‖ - R by linarith)
        (show 0 ≤ ‖orbit c (n + k)‖ + R - 1 by linarith)
      change ‖c‖ ≤ R at hc
      have hinc : ‖orbit c (n + k)‖ + δ ≤ ‖orbit c (n + k + 1)‖ := by
        dsimp [δ]
        nlinarith only [hstep, hmul, hc]
      calc
        _ = (R + (k : ℝ) * δ) + δ := by rw [Nat.cast_succ]; ring
        _ ≤ ‖orbit c (n + k)‖ + δ := add_le_add ih le_rfl
        _ ≤ _ := hinc
  intro h
  obtain ⟨C, hC⟩ := (mem_iff_bounded c).mp h
  obtain ⟨k, hk⟩ := exists_nat_gt ((C - R) / δ)
  have hgt := (div_lt_iff₀ hδ).mp hk
  linarith only [grow k, hC (n + k), hgt]

private theorem mem_iff_orbit_le_two (c : ℂ) :
    c ∈ mandelbrotSet ↔ ∀ n : ℕ, ‖orbit c n‖ ≤ 2 := by
  constructor
  · intro h n
    have hc : ‖c‖ ≤ 2 := by
      by_contra! hn
      have h₁ : orbit c 1 = c := by simp [orbit]
      exact orbit_escape (c := c) (n := 1) (by rwa [h₁]) (by rw [h₁]) h
    by_contra! hn
    exact orbit_escape hn (hc.trans hn.le) h
  · intro h
    exact (mem_iff_bounded c).mpr ⟨2, h⟩

private theorem continuous_orbit (n : ℕ) : Continuous fun c => orbit c n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih.pow 2).add continuous_id

private theorem closed_mandelbrot : IsClosed mandelbrotSet := by
  have h : mandelbrotSet = ⋂ n : ℕ, {c : ℂ | ‖orbit c n‖ ≤ 2} := by
    ext c
    simpa only [mem_iInter, mem_ofPred_eq] using mem_iff_orbit_le_two c
  rw [h]
  exact isClosed_iInter fun n => isClosed_le (continuous_orbit n).norm continuous_const

private theorem norm_mandelbrot {c : ℂ} (hc : c ∈ mandelbrotSet) : ‖c‖ ≤ 2 := by
  simpa [orbit] using (mem_iff_orbit_le_two c).mp hc 1

private theorem disk_subset_mandelbrot {c : ℂ} (hc : ‖c‖ ≤ 1 / 4) : c ∈ mandelbrotSet := by
  have stay : ∀ n, ‖orbit c n‖ ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => norm_num [orbit]
    | succ n ih =>
      rw [orbit]
      have hsq : ‖orbit c n‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 ih
      have h := norm_add_le (orbit c n ^ 2) c
      rw [norm_pow] at h
      linarith
  exact (mem_iff_orbit_le_two c).mpr fun n => (stay n).trans (by norm_num)

private noncomputable def cusp : ℂ := (1 / 4 : ℝ)

private theorem cusp_mem : cusp ∈ mandelbrotSet :=
  disk_subset_mandelbrot (by norm_num [cusp, Complex.norm_real])

private theorem right_of_cusp_not_mem {r : ℝ} (hr : 0 < r) :
    cusp + (r : ℂ) ∉ mandelbrotSet := by
  let c := cusp + (r : ℂ)
  have hcr : c.re = 1 / 4 + r := by simp [c, cusp]
  have him : ∀ n, (orbit c n).im = 0 := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      have hci : c.im = 0 := by simp [c, cusp]
      simp [orbit, pow_two, Complex.mul_im, ih, hci]
  have hstep (n : ℕ) : (orbit c (n + 1)).re = (orbit c n).re ^ 2 + 1 / 4 + r := by
    simp only [orbit, Complex.add_re, pow_two, Complex.mul_re, him, mul_zero, sub_zero, hcr]
    ring
  have hlower : ∀ n : ℕ, (n : ℝ) * r ≤ (orbit c n).re := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      rw [Nat.cast_succ, hstep]
      nlinarith only [ih, sq_nonneg ((orbit c n).re - 1 / 2)]
  intro hc
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  have h := (div_lt_iff₀ hr).mp hn
  exact (not_lt_of_ge ((Complex.re_le_norm _).trans ((mem_iff_orbit_le_two c).mp hc n)))
    (h.trans_le (hlower n))

/-! The conjugated quadratic map has fixed points `±u/2`. An Apollonius
disk about the attracting one traps the critical orbit. -/

private noncomputable def shift (u : ℂ) (n : ℕ) : ℂ :=
  (1 / 2 : ℂ) - orbit (cusp - u ^ 2 / 4) n

private theorem shift_step (u : ℂ) (n : ℕ) :
    shift u (n + 1) = shift u n - shift u n ^ 2 + u ^ 2 / 4 := by
  simp only [shift, orbit, cusp]
  push_cast
  ring

private theorem continuous_shift (n : ℕ) : Continuous fun u => shift u n := by
  exact continuous_const.sub ((continuous_orbit n).comp
    (continuous_const.sub ((continuous_id.pow 2).div_const 4)))

private noncomputable def cuspOrbit : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => cuspOrbit n - cuspOrbit n ^ 2

private theorem shift_zero (n : ℕ) : shift 0 n = (cuspOrbit n : ℂ) := by
  induction n with
  | zero => norm_num [shift, orbit, cuspOrbit]
  | succ n ih => simp [shift_step, ih, cuspOrbit]

private theorem cuspOrbit_bounds (n : ℕ) : 0 < cuspOrbit n ∧ cuspOrbit n ≤ 1 / 2 := by
  induction n with
  | zero => norm_num [cuspOrbit]
  | succ n ih =>
    rw [cuspOrbit]
    refine ⟨?_, by linarith only [ih.2, sq_nonneg (cuspOrbit n)]⟩
    have hp := mul_pos ih.1 (show 0 < 1 - cuspOrbit n by linarith [ih.2])
    nlinarith only [hp]

private theorem cuspOrbit_small {b : ℝ} (hb : 0 < b) : ∃ n : ℕ, cuspOrbit n < b := by
  by_contra! h
  have bounds : ∀ n : ℕ, (n : ℝ) * b ^ 2 + cuspOrbit n ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => norm_num [cuspOrbit]
    | succ n ih =>
      rw [Nat.cast_succ, cuspOrbit]
      have hs := (sq_le_sq₀ hb.le (cuspOrbit_bounds n).1.le).mpr (h n)
      nlinarith only [ih, hs]
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / 2 : ℝ) / b ^ 2)
  have hgt := (div_lt_iff₀ (sq_pos_of_pos hb)).mp hn
  linarith only [hgt, bounds n, (cuspOrbit_bounds n).1]

private theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem norm_sq_gap (z u : ℂ) :
    ‖z + u / 2‖ ^ 2 - ‖z - u / 2‖ ^ 2 = 2 * (z * conj u).re := by
  simp only [norm_sq, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem re_mul_conj_lower (z u : ℂ) :
    -(‖z‖ * ‖u‖) ≤ (z * conj u).re := by
  simpa only [norm_mul, Complex.norm_conj] using
    (neg_le_neg (Complex.abs_re_le_norm (z * conj u))).trans (neg_abs_le _)

private noncomputable def aperture (s : ℝ) (u : ℂ) : ℝ := 1 - 2 * ‖u‖ / s

private theorem aperture_bounds {s : ℝ} {u : ℂ} (hs : 0 < s)
    (hu : 0 < ‖u‖) (hus : ‖u‖ < s / 4) :
    0 < aperture s u ∧ aperture s u < 1 := by
  have hlt : 2 * ‖u‖ / s < 1 :=
    (div_lt_iff₀ hs).2 (by linarith)
  have hpos : 0 < 2 * ‖u‖ / s := by positivity
  unfold aperture
  constructor <;> linarith

private theorem norm_half (u : ℂ) : ‖u / 2‖ = ‖u‖ / 2 := by
  rw [norm_div, Complex.norm_two]

private theorem apollonius_bound {s : ℝ} {u z : ℂ} (hs : 0 < s)
    (hu : 0 < ‖u‖) (hus : ‖u‖ < s / 4)
    (hz : ‖z - u / 2‖ ≤ aperture s u * ‖z + u / 2‖) : ‖z‖ < s / 2 := by
  let R := aperture s u
  obtain ⟨hR, hR₁⟩ := aperture_bounds hs hu hus
  have h₁ : ‖z‖ ≤ ‖z - u / 2‖ + ‖u‖ / 2 := by
    simpa only [sub_add_cancel, norm_half] using norm_add_le (z - u / 2) (u / 2)
  have h₂ : ‖z + u / 2‖ ≤ ‖z‖ + ‖u‖ / 2 := by
    simpa only [norm_half] using norm_add_le z (u / 2)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hR.le
  have h₄ := mul_lt_mul_of_pos_right hR₁ hu
  have h₅ : (1 - R) * ‖z‖ < (1 - R) * (s / 2) := by
    have he : (1 - R) * (s / 2) = ‖u‖ := by
      dsimp [R, aperture]
      field_simp
      ring
    rw [he]
    change ‖z - u / 2‖ ≤ R * ‖z + u / 2‖ at hz
    change R * ‖z + u / 2‖ ≤ R * (‖z‖ + ‖u‖ / 2) at h₃
    change R * ‖u‖ < 1 * ‖u‖ at h₄
    nlinarith only [h₁, hz, h₃, h₄]
  exact lt_of_mul_lt_mul_left h₅ (sub_nonneg.mpr hR₁.le)

private theorem apollonius_step {s : ℝ} {u z : ℂ} (hs : 0 < s)
    (hu : 0 < ‖u‖) (hus : ‖u‖ < s / 4) (hangle : s * ‖u‖ ≤ u.re)
    (hz : ‖z - u / 2‖ ≤ aperture s u * ‖z + u / 2‖) :
    ‖(z - z ^ 2 + u ^ 2 / 4) - u / 2‖ ≤
      aperture s u * ‖(z - z ^ 2 + u ^ 2 / 4) + u / 2‖ := by
  have hb := apollonius_bound hs hu hus hz
  have hgap := norm_sq_gap (1 - z) u
  have hinner : 0 ≤ ((1 - z) * conj u).re := by
    rw [sub_mul, one_mul, Complex.sub_re, Complex.conj_re]
    have hle := Complex.re_le_norm (z * conj u)
    rw [norm_mul, Complex.norm_conj] at hle
    have hlt := mul_lt_mul_of_pos_right hb hu
    linarith only [hangle, hle, hlt, mul_pos hs hu]
  have hnorm : ‖(1 - z) - u / 2‖ ≤ ‖(1 - z) + u / 2‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hgap, hinner])
  have hminus : (z - z ^ 2 + u ^ 2 / 4) - u / 2 = (z - u / 2) * ((1 - z) - u / 2) := by
    ring
  have hplus : (z - z ^ 2 + u ^ 2 / 4) + u / 2 = (z + u / 2) * ((1 - z) + u / 2) := by
    ring
  rw [hminus, hplus, norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul hz hnorm (norm_nonneg _)
    (mul_nonneg (aperture_bounds hs hu hus).1.le (norm_nonneg _))

private theorem apollonius_entry {s x : ℝ} {u z : ℂ} (hs : 0 < s) (hs₁ : s < 1)
    (hx : 0 < x) (hxsmall : x < s ^ 2 / 64)
    (hu : 0 < ‖u‖) (hus : ‖u‖ < s / 4) (hux : ‖u‖ < x)
    (hangle : s * ‖u‖ ≤ u.re) (hz : ‖z - (x : ℂ)‖ < s * x / 2) :
    ‖z - u / 2‖ ≤ aperture s u * ‖z + u / 2‖ := by
  let R := aperture s u
  obtain ⟨hR, hR₁⟩ := aperture_bounds hs hu hus
  change 0 < R at hR
  change R < 1 at hR₁
  have hinner := re_mul_conj_lower (z - (x : ℂ)) u
  rw [sub_mul, Complex.sub_re] at hinner
  have hxru : ((x : ℂ) * conj u).re = x * u.re := by simp [Complex.mul_re]
  rw [hxru] at hinner
  have hclose := mul_lt_mul_of_pos_right hz hu
  have hdir := mul_le_mul_of_nonneg_left hangle hx.le
  have hgap : s * x * ‖u‖ ≤ ‖z + u / 2‖ ^ 2 - ‖z - u / 2‖ ^ 2 := by
    rw [norm_sq_gap]
    nlinarith only [hinner, hclose, hdir]
  have hzn : ‖z‖ ≤ 2 * x := by
    have h := norm_add_le (z - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_of_nonneg hx.le] at h
    nlinarith only [h, hz, mul_pos (sub_pos.mpr hs₁) hx, hx]
  have hB : ‖z + u / 2‖ ≤ 3 * x := by
    have h := norm_add_le z (u / 2)
    rw [norm_half] at h
    linarith only [h, hzn, hux, hx]
  have hBsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3 * x)).mpr hB
  have hRloss : 1 - R ^ 2 ≤ 4 * ‖u‖ / s := by
    have he : 2 * (1 - R) = 4 * ‖u‖ / s := by
      dsimp [R, aperture]
      ring
    rw [← he]
    nlinarith only [sq_nonneg (1 - R)]
  have hcost : (1 - R ^ 2) * ‖z + u / 2‖ ^ 2 ≤ s * x * ‖u‖ := by
    calc
      _ ≤ (4 * ‖u‖ / s) * (3 * x) ^ 2 :=
        mul_le_mul hRloss hBsq (sq_nonneg _) (by positivity)
      _ = (36 * x) * (x * ‖u‖) / s := by ring
      _ ≤ s ^ 2 * (x * ‖u‖) / s :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hxsmall, hx]) (by positivity)) hs.le
      _ = _ := by field_simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR.le (norm_nonneg _))).mp
  change ‖z - u / 2‖ ^ 2 ≤ (R * ‖z + u / 2‖) ^ 2
  rw [mul_pow]
  nlinarith only [hgap, hcost]

private theorem cusp_parameters {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    ∃ η > (0 : ℝ), ∀ u : ℂ, 0 < ‖u‖ → ‖u‖ < η → s * ‖u‖ ≤ u.re →
      cusp - u ^ 2 / 4 ∈ mandelbrotSet := by
  obtain ⟨N, hsmall⟩ := cuspOrbit_small (b := s ^ 2 / 64) (by positivity)
  let x := cuspOrbit N
  have hx : 0 < x := (cuspOrbit_bounds N).1
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff (a := (0 : ℂ))).mp
    (continuous_shift N).continuousAt (s * x / 2) (by positivity)
  refine ⟨min δ (min (s / 4) x), by positivity, ?_⟩
  intro u hu hη hdir
  have hδu := hη.trans_le (min_le_left _ _)
  have hbound := hη.trans_le (min_le_right _ _)
  have hus := hbound.trans_le (min_le_left _ _)
  have hux := hbound.trans_le (min_le_right _ _)
  have hclose' : ‖shift u N - (x : ℂ)‖ < s * x / 2 := by
    simpa only [dist_zero_right, dist_eq_norm, shift_zero] using
      hclose (x := u) (by simpa only [dist_zero_right] using hδu)
  have stay : ∀ k : ℕ, ‖shift u (N + k) - u / 2‖ ≤
      aperture s u * ‖shift u (N + k) + u / 2‖ := by
    intro k
    induction k with
    | zero => exact apollonius_entry hs hs₁ hx hsmall hu hus hux hdir hclose'
    | succ k ih =>
      rw [Nat.add_succ, shift_step]
      exact apollonius_step hs hu hus hdir ih
  let c := cusp - u ^ 2 / 4
  have hfin := ((Set.finite_lt_nat N).image (orbit c)).isBounded
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hfin
  apply (mem_iff_bounded c).mpr
  refine ⟨max B 1, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB _ ⟨n, hn, rfl⟩).trans (le_max_left _ _)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hb := apollonius_bound hs hu hus (stay k)
    have h : orbit c (N + k) = (1 / 2 : ℂ) - shift u (N + k) := by
      simp [shift, c]
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
    have := norm_sub_le (1 / 2 : ℂ) (shift u (N + k))
    rw [← h, hnorm] at this
    exact (show ‖orbit c (N + k)‖ ≤ 1 by linarith).trans (le_max_right _ _)

/-- Every fixed sector that stays away from the positive real ray is eventually in `M`. -/
private theorem cusp_sector {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ d > (0 : ℝ), ∀ w : ℂ, ‖w‖ < d → α * ‖w‖ ≤ |w.im| → cusp + w ∈ mandelbrotSet := by
  let s := α / 2
  have hs : 0 < s := by positivity
  have hs₁ : s < 1 := by dsimp [s]; linarith
  obtain ⟨η, hη, hparam⟩ := cusp_parameters hs hs₁
  refine ⟨η ^ 2 / 4, by positivity, fun w hw hangle => ?_⟩
  by_cases hw₀ : w = 0
  · simpa [hw₀] using cusp_mem
  let v := (-4 * w) ^ ((2 : ℂ)⁻¹)
  have hv : v ^ 2 = -4 * w := by
    exact Complex.cpow_nat_inv_pow (-4 * w) (n := 2) (by decide)
  obtain ⟨u, hu, hur⟩ : ∃ u : ℂ, u ^ 2 = -4 * w ∧ 0 ≤ u.re := by
    by_cases hv₀ : 0 ≤ v.re
    · exact ⟨v, hv, hv₀⟩
    · exact ⟨-v, by simpa only [neg_sq] using hv, by simpa using (not_le.mp hv₀).le⟩
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
  have hnorm : ‖u‖ ^ 2 = 4 * ‖w‖ := by
    simpa only [norm_pow, norm_mul, norm_neg, Complex.norm_ofNat] using congrArg norm hu
  have hun : 0 < ‖u‖ := by
    by_contra! h
    have he : ‖u‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [he] at hnorm
    nlinarith only [hnorm, hwn]
  have hηu : ‖u‖ < η :=
    (sq_lt_sq₀ hun.le hη.le).mp (by linarith only [hnorm, hw])
  have hreal : u.re ^ 2 = 2 * (‖w‖ - w.re) := by
    have hre := congrArg Complex.re hu
    simp only [pow_two, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, neg_zero, zero_mul, sub_zero] at hre
    nlinarith only [hre, hnorm, norm_sq u]
  have ha := (sq_le_sq₀ (mul_nonneg hα.le hwn.le) (abs_nonneg _)).mpr hangle
  rw [sq_abs] at ha
  have hcross : w.im ^ 2 ≤ 2 * ‖w‖ * (‖w‖ - w.re) := by
    nlinarith only [norm_sq w, sq_nonneg (‖w‖ - w.re)]
  have hcancel : α ^ 2 * ‖w‖ ≤ u.re ^ 2 := by
    apply le_of_mul_le_mul_right _ hwn
    rw [hreal]
    nlinarith only [ha, hcross]
  have huangle : s * ‖u‖ ≤ u.re := by
    apply (sq_le_sq₀ (mul_nonneg hs.le hun.le) hur).mp
    rw [mul_pow, hnorm]
    dsimp [s]
    nlinarith only [hcancel]
  have h := hparam u hun hηu huangle
  rwa [hu, show cusp - (-4 * w) / 4 = cusp + w by ring] at h

private theorem cusp_patch_dense {α r d : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 100)
    (hr : 0 < r) (hrd : r < d)
    (sector : ∀ w : ℂ, ‖w‖ < d → α * ‖w‖ ≤ |w.im| → cusp + w ∈ mandelbrotSet)
    {p : ℂ} (hp : p ∈ ball cusp r) :
    ∃ m ∈ mandelbrotSet ∩ ball cusp r, dist p m ≤ 3 * α * r := by
  let w := p - cusp
  let a := 1 - 2 * α
  let v : ℂ := ⟨0, if 0 ≤ w.im then α * r else -(α * r)⟩
  let w' := (a : ℂ) * w + v
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hw : ‖w‖ < r := by simpa only [mem_ball, dist_eq_norm] using hp
  have hiv : |v.im| = α * r := by
    change |if 0 ≤ w.im then α * r else -(α * r)| = _
    split <;> simp [abs_of_pos (mul_pos hα hr)]
  have hv : ‖v‖ = α * r := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sq, ← sq_abs v.im, hiv]
    simp [v]
  have hw' : ‖w'‖ < r := by
    have h := norm_add_le ((a : ℂ) * w) v
    rw [norm_mul, Complex.norm_of_nonneg ha, hv] at h
    have hle := mul_le_mul_of_nonneg_left hw.le ha
    dsimp [a] at h hle
    change ‖w'‖ ≤ _ at h
    nlinarith only [h, hle, mul_pos hα hr]
  have hangle : α * ‖w'‖ ≤ |w'.im| := by
    have he : w'.im = a * w.im + v.im := by simp [w', Complex.mul_im]
    have hi : α * r ≤ |w'.im| := by
      rw [he]
      change α * r ≤ |a * w.im + (if 0 ≤ w.im then α * r else -(α * r))|
      split
      · rename_i h
        rw [abs_of_nonneg (add_nonneg (mul_nonneg ha h) (by positivity))]
        linarith only [mul_nonneg ha h]
      · rename_i h
        have hn := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge h)
        rw [abs_of_nonpos (add_nonpos hn (neg_nonpos.mpr (by positivity)))]
        linarith only [hn]
    exact (mul_le_mul_of_nonneg_left hw'.le hα.le).trans hi
  refine ⟨cusp + w', ⟨sector w' (hw'.trans hrd) hangle, ?_⟩, ?_⟩
  · simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using hw'
  · have he : p - (cusp + w') = ((2 * α : ℝ) : ℂ) * w - v := by
      dsimp [w', a, w]
      push_cast
      ring
    rw [dist_eq_norm, he]
    have h := norm_sub_le (((2 * α : ℝ) : ℂ) * w) v
    rw [norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * α), hv] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hw.le (by positivity : 0 ≤ 2 * α)]

private theorem cusp_patch_not_closed {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1 / 8) :
    ¬ IsClosed (mandelbrotSet ∩ ball cusp r) := by
  intro hc
  let f : ℝ → ℂ := fun t => cusp - (t : ℂ)
  have hf : Continuous f := continuous_const.sub Complex.continuous_ofReal
  have hdist (t : ℝ) (ht : 0 ≤ t) : dist (f t) cusp = t := by
    rw [dist_eq_norm, show f t - cusp = -(t : ℂ) by dsimp [f]; ring,
      norm_neg, Complex.norm_of_nonneg ht]
  have hsub : Ioo 0 r ⊆ f ⁻¹' (mandelbrotSet ∩ ball cusp r) := by
    intro t ht
    refine ⟨disk_subset_mandelbrot ?_, ?_⟩
    · have hreal : f t = ((1 / 4 - t : ℝ) : ℂ) := by simp [f, cusp]
      rw [hreal, Complex.norm_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
    · exact (hdist t ht.1.le).trans_lt ht.2
  have hlim : r ∈ closure (Ioo (0 : ℝ) r) := by
    rw [closure_Ioo hr.ne]
    exact ⟨hr.le, le_rfl⟩
  have hmem := closure_minimal hsub (hc.preimage hf) hlim
  have hb : dist (f r) cusp < r := hmem.2
  rw [hdist r hr.le] at hb
  exact (lt_irrefl r) hb

private theorem midpoint_of_distances {a b q : ℂ}
    (ha : dist a q = dist a b / 2) (hb : dist b q = dist a b / 2) :
    q = (a + b) / 2 := by
  have h : ‖a + b - 2 * q‖ ^ 2 =
      2 * ‖a - q‖ ^ 2 + 2 * ‖b - q‖ ^ 2 - ‖a - b‖ ^ 2 := by
    simp only [norm_sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    ring
  rw [← dist_eq_norm a q, ← dist_eq_norm b q, ← dist_eq_norm a b, ha, hb] at h
  have hn : ‖a + b - 2 * q‖ ^ 2 = 0 := by nlinarith only [h]
  have hz := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  rw [mul_comm, ← hz]

/-- The inverse image of the cusp patch provides a hole with a uniformly
large neighborhood in which the Mandelbrot set is nearly dense. -/
private theorem pullback_cusp_patch {α r d η R : ℝ} {y : ℂ} {s : ℂ ≃ᵈ ℂ}
    (hα : 0 < α) (hα₁ : α ≤ 1 / 100) (hr : 0 < r) (hr₁ : r ≤ 1 / 8)
    (hrd : r < d) (hη : 0 < η) (hR : η ≤ R) (hy : y ∈ mandelbrotSet)
    (sector : ∀ w : ℂ, ‖w‖ < d → α * ‖w‖ ≤ |w.im| → cusp + w ∈ mandelbrotSet)
    (heq : s '' (mandelbrotSet ∩ ball y R) = mandelbrotSet ∩ ball cusp r) :
    ∃ q : ℂ, q ∉ mandelbrotSet ∧ ‖q‖ ≤ 7 ∧
      ∀ w ∈ ball q (η / 4), ∃ m ∈ mandelbrotSet, dist w m ≤ 30 * α := by
  let e := s.symm
  let k : ℝ := Dilation.ratio e
  let z := e cusp
  let ρ := k * r
  have hk : 0 < k := Dilation.ratio_pos e
  have hρ : 0 < ρ := mul_pos hk hr
  have hd (p t : ℂ) : dist (e p) (e t) = k * dist p t := Dilation.dist_eq e p t
  have hpatch (p : ℂ) : e p ∈ mandelbrotSet ∩ ball y R ↔ p ∈ mandelbrotSet ∩ ball cusp r := by
    rw [← heq]
    constructor
    · intro hp
      exact ⟨e p, hp, s.apply_symm_apply p⟩
    · rintro ⟨t, ht, rfl⟩
      simpa only [e, DilationEquiv.symm_apply_apply] using ht
  have hopen (p : ℂ) : e p ∈ ball z ρ ↔ p ∈ ball cusp r := by
    simp only [mem_ball, z, ρ, hd, mul_lt_mul_iff_right₀ hk]
  have hzm : z ∈ mandelbrotSet := ((hpatch cusp).mpr ⟨cusp_mem, mem_ball_self hr⟩).1
  have hyz : dist y z < ρ := by
    have hy' : s y ∈ mandelbrotSet ∩ ball cusp r := by
      rw [← heq]
      exact ⟨y, ⟨hy, mem_ball_self (hη.trans_le hR)⟩, rfl⟩
    have := (hopen (s y)).mpr hy'.2
    simpa only [e, DilationEquiv.symm_apply_apply, mem_ball] using this
  have hρmin : η / 2 < ρ := by
    by_contra! hle
    have incl : closedBall z ρ ⊆ ball y R := by
      intro t ht
      have htz : dist t z ≤ ρ := ht
      have h := dist_triangle t z y
      rw [dist_comm z y] at h
      exact show dist t y < R by linarith only [h, htz, hyz, hle, hR]
    apply cusp_patch_not_closed hr hr₁
    have hset : mandelbrotSet ∩ ball cusp r = e ⁻¹' (mandelbrotSet ∩ closedBall z ρ) := by
      ext p
      constructor
      · intro hp
        exact ⟨((hpatch p).mpr hp).1, ball_subset_closedBall ((hopen p).mpr hp.2)⟩
      · intro hp
        exact (hpatch p).mp ⟨hp.1, incl hp.2⟩
    rw [hset]
    exact (closed_mandelbrot.inter isClosed_closedBall).preimage e.toHomeomorph.continuous
  have dense : ∀ w ∈ ball z ρ, ∃ m ∈ mandelbrotSet, dist w m ≤ 3 * α * ρ := by
    intro w hw
    obtain ⟨p, rfl⟩ := e.surjective w
    obtain ⟨m, hm, hpm⟩ := cusp_patch_dense hα hα₁ hr hrd sector ((hopen p).mp hw)
    refine ⟨e m, ((hpatch m).mpr hm).1, ?_⟩
    rw [hd]
    have h := mul_le_mul_of_nonneg_left hpm hk.le
    dsimp [ρ]
    nlinarith only [h]
  have hρmax : ρ ≤ 10 := by
    let w := z + (ρ / 2 : ℝ)
    have hdist : dist w z = ρ / 2 := by
      simp only [w, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg (half_pos hρ).le]
    obtain ⟨m, hm, hwm⟩ := dense w (show dist w z < ρ by rw [hdist]; linarith)
    have hz := norm_mandelbrot hzm
    have hmn := norm_mandelbrot hm
    have hmz : dist m z ≤ 4 := by
      rw [dist_eq_norm]
      linarith only [norm_sub_le m z, hz, hmn]
    have h := dist_triangle w m z
    rw [hdist] at h
    have hb := mul_le_mul_of_nonneg_right hα₁ hρ.le
    linarith only [h, hmz, hwm, hb]
  let p := cusp + (r / 2 : ℝ)
  let v := ((r / 2 : ℝ) : ℂ) * Complex.I
  let a := e (p + v)
  let b := e (p - v)
  let q := e p
  have diagonals (t : ℝ) (ht : |t| = r / 2) :
      cusp + (⟨r / 2, t⟩ : ℂ) ∈ mandelbrotSet ∩ ball cusp r := by
    let w : ℂ := ⟨r / 2, t⟩
    have hn : ‖w‖ < r := by
      apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
      rw [norm_sq]
      change (r / 2) ^ 2 + t ^ 2 < r ^ 2
      rw [← sq_abs t, ht]
      nlinarith only [sq_pos_of_pos hr]
    refine ⟨sector w (hn.trans hrd) ?_, ?_⟩
    · change α * ‖w‖ ≤ |t|
      rw [ht]
      have h₁ := mul_le_mul_of_nonneg_left hn.le hα.le
      have h₂ := mul_le_mul_of_nonneg_right hα₁ hr.le
      linarith only [h₁, h₂, hr]
    · simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using hn
  have hap : p + v ∈ mandelbrotSet ∩ ball cusp r := by
    convert diagonals (r / 2) (abs_of_pos (half_pos hr)) using 1
    apply Complex.ext <;> simp [p, v, Complex.mul_re, Complex.mul_im]
  have hbp : p - v ∈ mandelbrotSet ∩ ball cusp r := by
    convert diagonals (-(r / 2)) (by simp [abs_of_pos (half_pos hr)]) using 1
    apply Complex.ext <;> simp [p, v, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  have ha := ((hpatch (p + v)).mpr hap).2
  have hb := ((hpatch (p - v)).mpr hbp).2
  have hab : dist a b = k * (2 * ‖v‖) := by
    rw [show dist a b = _ from hd (p + v) (p - v), dist_eq_norm,
      show p + v - (p - v) = 2 * v by ring, norm_mul, Complex.norm_two]
  have haq : dist a q = k * ‖v‖ := by
    rw [show dist a q = _ from hd (p + v) p, dist_eq_norm, add_sub_cancel_left]
  have hbq : dist b q = k * ‖v‖ := by
    rw [show dist b q = _ from hd (p - v) p, dist_eq_norm,
      show p - v - p = -v by ring, norm_neg]
  have hmid : q = (a + b) / 2 := midpoint_of_distances
    (by rw [haq, hab]; ring) (by rw [hbq, hab]; ring)
  have hqy : q ∈ ball y R := by
    have h₁ : dist a y < R := ha
    have h₂ : dist b y < R := hb
    have hsum := norm_add_le (a - y) (b - y)
    rw [← dist_eq_norm, ← dist_eq_norm] at hsum
    change dist q y < R
    rw [dist_eq_norm, hmid, show (a + b) / 2 - y = ((a - y) + (b - y)) / 2 by ring,
      norm_half]
    linarith only [hsum, h₁, h₂]
  have hqm : q ∉ mandelbrotSet := fun hm =>
    right_of_cusp_not_mem (half_pos hr) ((hpatch p).mp ⟨hm, hqy⟩).1
  have hqz : dist q z = ρ / 2 := by
    rw [show dist q z = _ from hd p cusp, dist_eq_norm]
    simp only [p, add_sub_cancel_left, Complex.norm_of_nonneg (half_pos hr).le, ρ]
    ring
  have hqn : ‖q‖ ≤ 7 := by
    have h := norm_add_le (q - z) z
    rw [sub_add_cancel, ← dist_eq_norm, hqz] at h
    linarith only [h, norm_mandelbrot hzm, hρmax]
  refine ⟨q, hqm, hqn, fun w hw => ?_⟩
  have hwq : dist w q < η / 4 := hw
  have hwz : w ∈ ball z ρ := show dist w z < ρ by
    linarith only [dist_triangle w q z, hwq, hqz, hρmin]
  obtain ⟨m, hm, hwm⟩ := dense w hwz
  have herror := mul_le_mul_of_nonneg_left hρmax (show 0 ≤ 3 * α by positivity)
  exact ⟨m, hm, by nlinarith only [hwm, herror]⟩

theorem not_weaklySelfSimilar : ¬ WeaklySelfSimilar mandelbrotSet := by
  intro h
  obtain ⟨η, hη, patches⟩ := h cusp cusp_mem
  let α : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 100)
  have holes : ∀ n : ℕ, ∃ q : ℂ, q ∉ mandelbrotSet ∧ ‖q‖ ≤ 7 ∧
      ∀ w ∈ ball q (η / 4), ∃ m ∈ mandelbrotSet, dist w m ≤ 30 * α n := by
    intro n
    have ha : 0 < α n := by dsimp [α]; positivity
    have hb : α n ≤ 1 / 100 := by
      dsimp [α]
      exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))
    obtain ⟨d, hd, sector⟩ := cusp_sector ha (hb.trans_lt (by norm_num))
    let r := min η (min (d / 2) (1 / 8))
    have hr : 0 < r := by dsimp [r]; positivity
    have hre : r ≤ η := min_le_left _ _
    have hrd : r < d :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hd)
    have hr₁ : r ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨y, hy, R, hR, s, heq⟩ := patches r ⟨hr, hre⟩
    exact pullback_cusp_patch ha hb hr hr₁ hrd hη hR hy sector heq
  choose q hqm hqn hdense using holes
  have hqball (n : ℕ) : q n ∈ closedBall (0 : ℂ) 7 := by
    simpa only [mem_closedBall, dist_zero_right] using hqn n
  obtain ⟨p, _, φ, hφ, hp⟩ := (isCompact_closedBall (0 : ℂ) 7).tendsto_subseq hqball
  have hαlim : Tendsto α atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => n + 99) atTop atTop := by
      apply Filter.tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop b] with n hn using (by omega)
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht using 1
    funext n
    simp only [α, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hlim : Tendsto (fun n : ℕ => 30 * α (φ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := (30 : ℝ))).mul (hαlim.comp hφ.tendsto_atTop)
  have hinside : ball p (η / 8) ⊆ mandelbrotSet := by
    intro w hw
    have hw' : dist w p < η / 8 := hw
    rw [← closed_mandelbrot.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hnear := (Metric.tendsto_atTop.mp hp) (η / 8) (by positivity)
    have herror := (Metric.tendsto_atTop.mp hlim) ε hε
    obtain ⟨N₁, hN₁⟩ := hnear
    obtain ⟨N₂, hN₂⟩ := herror
    let n := max N₁ N₂
    have hn₁ := hN₁ n (le_max_left _ _)
    have hn₂ := hN₂ n (le_max_right _ _)
    have hwq : w ∈ ball (q (φ n)) (η / 4) := by
      change dist w (q (φ n)) < η / 4
      have htri := dist_triangle w p (q (φ n))
      rw [dist_comm p (q (φ n))] at htri
      change dist (q (φ n)) p < η / 8 at hn₁
      linarith only [htri, hw', hn₁]
    obtain ⟨m, hm, hwm⟩ := hdense (φ n) w hwq
    refine ⟨m, hm, hwm.trans_lt ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [α]; positivity)] at hn₂
    exact hn₂
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp) (η / 8) (by positivity)
  exact hqm (φ N) (hinside (hN N le_rfl))

end MO315078Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315078.main) :=
  MO315078Disproof.not_weaklySelfSimilar
