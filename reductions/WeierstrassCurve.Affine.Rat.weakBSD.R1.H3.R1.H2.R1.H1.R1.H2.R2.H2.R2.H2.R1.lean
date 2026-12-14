import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Reduction of non-CM rational cusp decay to zero-cusp character twists
The Fourier decomposition splits the integers according to gcd with the cusp
width. Local Euler recursions remove every resulting dilation of the
coefficient sequence, so only twists of the original sequence at zero remain.
-/

open Complex Filter Set Asymptotics
open scoped Topology Real

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1

/-- Absolute convergence of the positive-height series. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦
    ‖(E.LFunction n : ℂ) * (Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℂ)‖

/-- A prime step for the degree at most two local Euler factors. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∀ p : ℕ, p.Prime → ∃ C D : ℂ, ∀ n : ℕ,
    (E.LFunction (p * n) : ℂ) = C * (E.LFunction n : ℂ) +
      D * (if p ∣ n then (E.LFunction (n / p) : ℂ) else 0)

/-- Only the zero cusp and ordinary character-twisted coefficients. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  E.j ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
  ∀ (q : ℕ), 0 < q → ∀ χ : DirichletCharacter ℂ q, ∀ N : ℕ,
    (fun y : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * χ (n : ZMod q) *
      (Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℂ)) =O[𝓝[>] (0 : ℝ)]
        fun y : ℝ ↦ y ^ (N : ℝ)

set_option maxHeartbeats 800000 in
lemma cusp_from_twists (a : ℕ → ℂ) (r : ℚ) (p : ℝ)
    (hs : ∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦
      ‖a n * (Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℂ)‖)
    (hrec : ∀ p : ℕ, p.Prime → ∃ C D : ℂ, ∀ n : ℕ,
      a (p*n) = C * a n + D * (if p ∣ n then a (n/p) else 0))
    (hχ : ∀ (q : ℕ), 0 < q → ∀ χ : DirichletCharacter ℂ q,
      (fun y : ℝ ↦ ∑' n : ℕ, a n * χ (n : ZMod q) *
        (Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℂ)) =O[𝓝[>] (0 : ℝ)]
          fun y : ℝ ↦ y ^ p) :
    (fun y : ℝ ↦ ∑' n : ℕ, a n * Complex.exp (2 * Real.pi * Complex.I * n *
      (((r : ℝ) : ℂ) + Complex.I * y))) =O[𝓝[>] (0 : ℝ)] fun y : ℝ ↦ y ^ p := by
  classical
  let kernel := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose
  let baseTerm (a : ℕ → ℂ) (y : ℝ) (n : ℕ) :=
    a n * (Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℂ)
  let ker (a : ℕ → ℂ) (y : ℝ) := ∑' n, baseTerm a y n
  have kernel_eq (a : ℕ → ℂ) (x y : ℝ) :
      kernel a x y = ∑' n : ℕ, a n * (Complex.exp (2 * Real.pi * Complex.I * n * x) *
        (Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℂ)) :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose_spec _ _ _
  have kernel_zero (a : ℕ → ℂ) (y : ℝ) : kernel a 0 y = ∑' n, baseTerm a y n := by
    simp [kernel_eq, baseTerm]

  have expand_units (q : ℕ) [NeZero q] (W : ZMod q → ℂ)
      (hW : ∀ x, ¬ IsUnit x → W x = 0) :
      ∃ c : DirichletCharacter ℂ q → ℂ, ∀ x, W x = ∑ χ, c χ * χ x := by
    classical
    let c (χ : DirichletCharacter ℂ q) :=
      ∑ u : (ZMod q)ˣ, W (u : ZMod q) / (q.totient : ℂ) * χ ((u : ZMod q)⁻¹)
    refine ⟨c, fun x => ?_⟩
    by_cases hx : IsUnit x
    · symm
      calc
        _ = ∑ u : (ZMod q)ˣ, (W (u : ZMod q) / (q.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ q, χ ((u : ZMod q)⁻¹) * χ x := by
          simp only [c, Finset.sum_mul, mul_assoc, Finset.mul_sum]
          exact Finset.sum_comm
        _ = W x := by
          simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _)]
          rw [Finset.sum_eq_single_of_mem hx.unit (Finset.mem_univ _)]
          · rw [hx.unit_spec, if_pos rfl, div_mul_cancel₀ _ (NeZero.ne (q.totient : ℂ))]
          · intro u _ hu
            rw [if_neg (fun h => hu (Units.ext (h.trans hx.unit_spec.symm))), mul_zero]
    · simp [hW x hx, MulChar.map_nonunit _ hx]

  have phase (q : ℕ) [NeZero q] (k : ℤ) (n : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * n * ((k : ℝ) / q : ℝ)) =
        ZMod.stdAddChar ((k : ZMod q) * (n : ZMod q)) := by
    have e : ((k : ZMod q) * (n : ZMod q)) = ((k * (n : ℤ) : ℤ) : ZMod q) := by
      rw [Int.cast_mul, Int.cast_natCast]
    rw [e, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring

  let gcdWeight (q d : ℕ) (χ : DirichletCharacter ℂ (q / d)) (n : ℕ) : ℂ :=
    if d ∣ n then χ ((n / d : ℕ) : ZMod (q / d)) else 0

  have gcdWeight_norm (q d : ℕ) (χ : DirichletCharacter ℂ (q / d)) (n : ℕ) :
      ‖gcdWeight q d χ n‖ ≤ 1 := by
    by_cases h : d ∣ n
    · simpa [gcdWeight, h] using χ.norm_le_one ((n / d : ℕ) : ZMod (q / d))
    · simp [gcdWeight, h]

  have gcdWeight_off {q d n : ℕ} (hd : d ∣ q) (hne : d ≠ n.gcd q)
      (χ : DirichletCharacter ℂ (q / d)) : gcdWeight q d χ n = 0 := by
    by_cases hn : d ∣ n
    · simp only [gcdWeight, if_pos hn]
      apply χ.map_nonunit
      intro hu
      have hc := (ZMod.isUnit_iff_coprime (n / d) (q / d)).mp hu
      apply hne
      calc
        d = d * (n / d).gcd (q / d) := by rw [Nat.Coprime.gcd_eq_one hc, mul_one]
        _ = (d * (n / d)).gcd (d * (q / d)) := (Nat.gcd_mul_left _ _ _).symm
        _ = n.gcd q := by rw [Nat.mul_div_cancel' hn, Nat.mul_div_cancel' hd]
    · simp [gcdWeight, hn]

  have modulus_pos {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) : 0 < q / d :=
    Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.pos_of_dvd_of_pos hd hq)

  have gcd_phase (q : ℕ) [NeZero q] (k : ℤ) :
      ∃ c : (d : ℕ) → DirichletCharacter ℂ (q / d) → ℂ, ∀ n : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * n * ((k : ℝ) / q : ℝ)) =
          ∑ d ∈ q.divisors, ∑ χ, c d χ * gcdWeight q d χ n := by
    classical
    have hq : 0 < q := NeZero.pos q
    have hex (d : ℕ) (hd : d ∈ q.divisors) :
        letI : NeZero (q / d) := ⟨(modulus_pos hq (Nat.dvd_of_mem_divisors hd)).ne'⟩
        ∃ c : DirichletCharacter ℂ (q / d) → ℂ, ∀ x : ZMod (q / d),
          (if IsUnit x then ZMod.stdAddChar ((k : ZMod (q / d)) * x) else 0) = ∑ χ, c χ * χ x := by
      let : NeZero (q / d) := ⟨(modulus_pos hq (Nat.dvd_of_mem_divisors hd)).ne'⟩
      exact expand_units (q / d) _ (fun x hx => if_neg hx)
    choose! c hc using hex
    refine ⟨c, fun n => ?_⟩
    let d := n.gcd q
    have hdq : d ∣ q := Nat.gcd_dvd_right _ _
    have hdn : d ∣ n := Nat.gcd_dvd_left _ _
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
    have hd : d ∈ q.divisors := Nat.mem_divisors.mpr ⟨hdq, hq.ne'⟩
    rw [Finset.sum_eq_single_of_mem d hd]
    · let : NeZero (q / d) := ⟨(modulus_pos hq hdq).ne'⟩
      have hu : IsUnit ((n / d : ℕ) : ZMod (q / d)) :=
        (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_div_gcd hd0)
      simp only [gcdWeight, if_pos hdn]
      rw [← hc d hd, if_pos hu, ← phase]
      congr 1
      have hN : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdn).symm
      have hQ : (q : ℂ) = (d : ℂ) * ((q / d : ℕ) : ℂ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdq).symm
      push_cast
      rw [hN, hQ]
      have hD : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
      have hQd : ((q / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_pos hq hdq).ne'
      field_simp
    · intro e he hne
      have hdv := Nat.dvd_of_mem_divisors he
      simp [gcdWeight_off hdv hne]

  have kernel_multiples (q d : ℕ) (hd : 0 < d) (a : ℕ → ℂ)
      (χ : DirichletCharacter ℂ (q / d)) (y : ℝ) :
      kernel (fun n => a n * gcdWeight q d χ n) 0 y =
        kernel (fun n => a (d * n) * χ (n : ZMod (q / d))) 0 ((d : ℝ) * y) := by
    rw [kernel_zero, kernel_zero]
    let f := baseTerm (fun n => a n * gcdWeight q d χ n) y
    let g := baseTerm (fun n => a (d * n) * χ (n : ZMod (q / d))) ((d : ℝ) * y)
    have he (n : ℕ) : f (d * n) = g n := by
      simp only [f, g, baseTerm, gcdWeight, if_pos (dvd_mul_right d n), Nat.mul_div_cancel_left _ hd,
        Nat.cast_mul]
      rw [show -(2 * Real.pi * ((d : ℝ) * n) * y) = -(2 * Real.pi * n * ((d : ℝ) * y)) by ring]
    refine tsum_eq_tsum_of_ne_zero_bij (f := f) (g := g) (fun x => d * x.1) ?_ ?_ (fun x => he x.1)
    · intro x z h
      exact Subtype.ext (Nat.mul_left_cancel hd h)
    · intro x hx
      have hdx : d ∣ x := by
        by_contra h
        exact hx (by simp [f, baseTerm, gcdWeight, h])
      obtain ⟨n, rfl⟩ := hdx
      exact ⟨⟨n, fun hn => hx ((he n).trans hn)⟩, rfl⟩

  have rational_kernel (q : ℕ) [NeZero q] (k : ℤ) (a : ℕ → ℂ) :
      ∃ c : (d : ℕ) → DirichletCharacter ℂ (q / d) → ℂ,
        ∀ y : ℝ, Summable (fun n => ‖baseTerm a y n‖) →
          kernel a ((k : ℝ) / q) y = ∑ d ∈ q.divisors, ∑ χ,
            c d χ * kernel (fun n => a (d * n) * χ (n : ZMod (q / d))) 0 ((d : ℝ) * y) := by
    classical
    obtain ⟨c, hc⟩ := gcd_phase q k
    refine ⟨c, fun y hs => ?_⟩
    let t (d : ℕ) (χ : DirichletCharacter ℂ (q / d)) (n : ℕ) := baseTerm a y n * gcdWeight q d χ n
    have hχ (d : ℕ) (χ : DirichletCharacter ℂ (q / d)) : Summable (t d χ) :=
      hs.of_norm_bounded fun n => by
        rw [show ‖t d χ n‖ = _ from norm_mul _ _]
        exact mul_le_of_le_one_right (norm_nonneg _) (gcdWeight_norm q d χ n)
    have hFin (d : ℕ) (χ : DirichletCharacter ℂ (q / d)) (_ : χ ∈ Finset.univ) :
        Summable (fun n => c d χ * t d χ n) := (hχ d χ).mul_left _
    have he (n : ℕ) : a n * (Complex.exp (2 * Real.pi * Complex.I * n * ((k : ℝ) / q : ℝ)) *
        (Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℂ)) =
          ∑ d ∈ q.divisors, ∑ χ, c d χ * t d χ n := by
      rw [hc]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun χ _ => ?_))
      unfold t baseTerm
      ring
    rw [show kernel a ((k : ℝ) / q) y = _ from kernel_eq a ((k : ℝ) / q) y,
      tsum_congr he, Summable.tsum_finsetSum (fun d (_ : d ∈ q.divisors) => summable_sum (hFin d))]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Summable.tsum_finsetSum (hFin d)]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (NeZero.pos q)
    rw [(hχ d χ).tsum_mul_left, ← kernel_multiples q d hd0 a χ y, kernel_zero]
    congr 1
    apply tsum_congr
    intro n
    unfold t baseTerm
    ring

  have bigO_rescale {K : ℝ → ℂ} {p : ℝ}
      (h : K =O[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ p) {d : ℝ} (hd : 0 < d) :
      (fun y : ℝ => K (d * y)) =O[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ p := by
    have ht : Tendsto (fun y : ℝ => d * y) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousWithinAt (fun y : ℝ => d * y) (Ioi 0) 0 := by fun_prop
        simpa only [ContinuousWithinAt, mul_zero] using hc
      · apply eventually_nhdsWithin_of_forall
        intro y (hy : 0 < y)
        exact mul_pos hd hy
    apply (h.comp_tendsto ht).trans
    have h0 : (fun y : ℝ => d ^ p * y ^ p) =O[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ p :=
      (isBigO_refl _ _).const_mul_left (d ^ p)
    refine h0.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => ?_) EventuallyEq.rfl
    exact (Real.mul_rpow hd.le hy.le).symm

  have ker_eq (a : ℕ → ℂ) (y : ℝ) : ker a y = ∑' n, baseTerm a y n := rfl

  have shift_summable {a : ℕ → ℂ}
      (hs : ∀ y : ℝ, 0 < y → Summable fun n ↦ ‖baseTerm a y n‖)
      {d q : ℕ} (hd : 0 < d) (χ : DirichletCharacter ℂ q) {y : ℝ} (hy : 0 < y) :
      Summable (baseTerm (fun n ↦ a (d*n) * χ (n : ZMod q)) y) := by
    have h0 := (hs (y / d) (div_pos hy (by exact_mod_cast hd))).comp_injective
      (fun _ _ h ↦ Nat.mul_left_cancel hd h : Function.Injective (fun n : ℕ ↦ d*n))
    refine h0.of_norm_bounded fun n ↦ ?_
    change ‖baseTerm (fun n ↦ a (d*n) * χ (n : ZMod q)) y n‖ ≤ ‖baseTerm a (y/d) (d*n)‖
    have he : -(2 * Real.pi * ((d*n : ℕ) : ℝ) * (y/d)) = -(2 * Real.pi * (n : ℝ) * y) := by
      push_cast
      field_simp
    simp only [baseTerm, he, norm_mul]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

  have reindex_divisible (f : ℕ → ℂ) {p : ℕ} (hp : 0 < p) (y : ℝ) :
      ker (fun n ↦ if p ∣ n then f (n/p) else 0) y = ker f ((p : ℝ) * y) := by
    classical
    rw [ker_eq, ker_eq]
    let F := baseTerm (fun n ↦ if p ∣ n then f (n/p) else 0) y
    let G := baseTerm f ((p : ℝ) * y)
    have h (n : ℕ) : F (p*n) = G n := by
      simp only [F, G, baseTerm, if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left _ hp, Nat.cast_mul]
      ring_nf
    refine tsum_eq_tsum_of_ne_zero_bij (f := F) (g := G) (fun x ↦ p*x.1) ?_ ?_ (fun n ↦ h n.1)
    · intro x z hz
      exact Subtype.ext (Nat.mul_left_cancel hp hz)
    · intro x hx
      have hpx : p ∣ x := by
        by_contra hpx
        exact hx (by simp [F, baseTerm, hpx])
      obtain ⟨n, rfl⟩ := hpx
      exact ⟨⟨n, fun hn ↦ hx ((h n).trans hn)⟩, rfl⟩

  have ker_smul_add {f g : ℕ → ℂ} {y : ℝ}
      (hf : Summable (baseTerm f y)) (hg : Summable (baseTerm g y)) (c e : ℂ) :
      ker (fun n ↦ c * f n + e * g n) y = c * ker f y + e * ker g y := by
    change (∑' n, baseTerm (fun n ↦ c*f n + e*g n) y n) = _
    rw [tsum_congr (show ∀ n, baseTerm (fun n ↦ c*f n + e*g n) y n =
        c * baseTerm f y n + e * baseTerm g y n from fun n ↦ by simp [baseTerm, add_mul, mul_assoc])]
    rw [(hf.mul_left c).tsum_add (hg.mul_left e), hf.tsum_mul_left, hg.tsum_mul_left]

  have shifted_decay {a : ℕ → ℂ} {q : ℕ} {r : ℝ} (χ : DirichletCharacter ℂ q)
      (hs : ∀ y : ℝ, 0 < y → Summable fun n ↦ ‖baseTerm a y n‖)
      (hrec : ∀ p : ℕ, p.Prime → ∃ C D : ℂ, ∀ n : ℕ,
        a (p*n) = C * a n + D * (if p ∣ n then a (n/p) else 0))
      (hχ : ker (fun n ↦ a n * χ (n : ZMod q)) =O[𝓝[>] (0 : ℝ)] fun y : ℝ ↦ y ^ r) :
      ∀ d > 0, ker (fun n ↦ a (d*n) * χ (n : ZMod q)) =O[𝓝[>] (0 : ℝ)] fun y : ℝ ↦ y ^ r := by
    classical
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hm1 : m = 1
      · simpa [hm1] using hχ
      obtain ⟨p, hp, d, rfl⟩ := Nat.exists_prime_and_dvd hm1
      have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
      have hdm : d < p*d := by nlinarith [hp.two_le]
      obtain ⟨C, D, hD⟩ := hrec p hp
      let f (k n : ℕ) := a (k*n) * χ (n : ZMod q)
      change ker (f (p*d)) =O[𝓝[>] (0 : ℝ)] _
      have hs' {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) : Summable (baseTerm (f k) y) :=
        shift_summable hs hk χ hy
      by_cases hpd : p ∣ d
      · have hpos : 0 < d/p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
        have hlt : d/p < p*d := (Nat.div_le_self _ _).trans_lt hdm
        have heq (n : ℕ) : f (p*d) n = C * f d n + D * f (d/p) n := by
          simp only [f, mul_assoc p d n, hD, if_pos (dvd_mul_of_dvd_left hpd n)]
          rw [mul_comm d n, Nat.mul_div_assoc n hpd, mul_comm n (d/p), mul_comm n d]
          ring
        have hbig := ((ih d hdm hd).const_mul_left C).add ((ih (d/p) hlt hpos).const_mul_left D)
        refine hbig.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) EventuallyEq.rfl
        rw [show f (p*d) = fun n ↦ C * f d n + D * f (d/p) n from funext heq,
          ker_smul_add (hs' hd hy) (hs' hpos hy)]
      · let g (n : ℕ) := if p ∣ n then f d (n/p) else 0
        have hsol (y : ℝ) : ker g y = ker (f d) ((p : ℝ)*y) := reindex_divisible (f d) hp.pos y
        have hg {y : ℝ} (hy : 0 < y) : Summable (baseTerm g y) := by
          have hi : Function.Injective (fun n : ℕ ↦ p*n) := fun _ _ h ↦ Nat.mul_left_cancel hp.pos h
          apply (hi.summable_iff (f := baseTerm g y) (fun n hn ↦ by
            have hnd : ¬ p ∣ n := fun ⟨e, he⟩ ↦ hn ⟨e, he.symm⟩
            simp [baseTerm, g, hnd])).mp
          refine (hs' hd (mul_pos (show (0 : ℝ) < p by exact_mod_cast hp.pos) hy)).congr fun n ↦ ?_
          simp only [Function.comp_apply, baseTerm, g, if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left _ hp.pos, Nat.cast_mul]
          ring_nf
        have heq (n : ℕ) : f (p*d) n = C * f d n + (D * χ (p : ZMod q)) * g n := by
          by_cases hpn : p ∣ n
          · have he : χ (n : ZMod q) = χ (p : ZMod q) * χ ((n/p : ℕ) : ZMod q) := by
              rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hpn]
            simp only [f, mul_assoc p d n, hD, if_pos (dvd_mul_of_dvd_right hpn d),
              g, if_pos hpn, Nat.mul_div_assoc d hpn]
            rw [he]
            ring
          · have hpn' : ¬ p ∣ d*n := fun h ↦ (hp.dvd_mul.mp h).elim hpd hpn
            simp [f, mul_assoc p d n, hD, hpn', g, hpn, mul_assoc]
        have hbig := ((ih d hdm hd).const_mul_left C).add
          ((bigO_rescale (ih d hdm hd) (show (0 : ℝ) < p by exact_mod_cast hp.pos)).const_mul_left (D * χ (p : ZMod q)))
        refine hbig.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) EventuallyEq.rfl
        rw [show f (p*d) = fun n ↦ C * f d n + (D * χ (p : ZMod q)) * g n from funext heq,
          ker_smul_add (hs' hd hy) (hg hy), hsol]

  let : NeZero r.den := ⟨r.den_nz⟩
  obtain ⟨c, hc⟩ := rational_kernel r.den r.num a
  have hSum : (fun y => ∑ d ∈ r.den.divisors, ∑ χ,
      c d χ * kernel (fun n => a (d * n) * χ (n : ZMod (r.den / d))) 0 ((d : ℝ) * y))
      =O[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ p := by
    refine IsBigO.fun_sum fun d hd => IsBigO.fun_sum fun χ _ => ?_
    have hdv := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_dvd_of_pos hdv r.den_pos
    have h := shifted_decay χ hs hrec (hχ _ (modulus_pos r.den_pos hdv) χ) d hd0
    have hh : kernel (fun n => a (d * n) * χ (n : ZMod (r.den / d))) 0
        =O[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ p := by
      exact h.congr' (Eventually.of_forall fun y => (kernel_zero _ y).symm) EventuallyEq.rfl
    exact (bigO_rescale hh (Nat.cast_pos.mpr hd0)).const_mul_left (c d χ)
  have hFinal : kernel a (r : ℝ) =O[𝓝[>] (0 : ℝ)] fun y : ℝ => y ^ p := by
    rw [Rat.cast_def]
    refine hSum.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) => ?_) EventuallyEq.rfl
    exact (hc y (hs y hy)).symm
  refine hFinal.congr' (Eventually.of_forall fun y => ?_) EventuallyEq.rfl
  rw [kernel_eq]
  apply tsum_congr
  intro n
  have hE : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (Complex.I * y) =
      ((-(2 * Real.pi * (n : ℝ) * y) : ℝ) : ℂ) := by
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ)) * Complex.I_sq
  rw [mul_add, Complex.exp_add, hE, ← Complex.ofReal_exp]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2.H2 := by
  intro hs hrec hχ E _ hj r _ _ N
  exact cusp_from_twists (fun n ↦ (E.LFunction n : ℂ)) r (N : ℝ)
    (hs E) (hrec E) (fun q hq χ ↦ hχ E hj q hq χ N)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1
