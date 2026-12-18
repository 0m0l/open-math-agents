import OMAStatements.S_mo_164284
import Mathlib

namespace OMA.Aux164284

open Filter Topology MeasureTheory OMA.S_mo_164284

noncomputable def K (n : ℕ) (x y : Torus) : ℂ := fourier (n : ℤ) x * fourier (-(n : ℤ)) y

noncomputable def P (n : ℕ) (a : ℤ → ℂ) : ℤ → ℂ :=
  fun k => a n * (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k

theorem fexp (m : ℤ) (x : ℝ) :
    fourier m (x : Torus) = Complex.exp ((2 * Real.pi * Complex.I * m) * x) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem smooth (n : ℕ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => K n (z.1 : Torus) (z.2 : Torus)) := by
  have h1 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have e : (fun z : ℝ × ℝ => K n (z.1 : Torus) (z.2 : Torus)) = fun z : ℝ × ℝ =>
      Complex.exp ((2 * Real.pi * Complex.I * ((n : ℤ) : ℂ)) * (z.1 : ℂ)) *
        Complex.exp ((2 * Real.pi * Complex.I * ((-(n : ℤ) : ℤ) : ℂ)) * (z.2 : ℂ)) := by
    funext z
    unfold K
    rw [fexp, fexp]
  rw [e]
  exact (Complex.contDiff_exp.comp (contDiff_const.mul h1)).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul h2))

theorem kop (n : ℕ) (u : Torus → ℂ) :
    kernelOp (K n) u = fun x => fourierCoeff u n * fourier (n : ℤ) x := by
  funext x
  show (∫ y, fourier (n : ℤ) x * fourier (-(n : ℤ)) y * u y ∂AddCircle.haarAddCircle) =
    (∫ t, fourier (-(n : ℤ)) t • u t ∂AddCircle.haarAddCircle) * fourier (n : ℤ) x
  simp only [smul_eq_mul, mul_assoc]
  rw [integral_const_mul, mul_comm]

theorem part2 (n : ℕ) (u : Torus → ℂ) :
    fourierCoeff (kernelOp (K n) u) = P n (fourierCoeff u) := by
  rw [kop]
  funext k
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  rfl

theorem energyP (n : ℕ) (s : ℝ) (a : ℤ → ℂ) :
    energy s (P n a) = Pi.single (n : ℤ) (energy s a n) := by
  funext k
  unfold energy P
  by_cases hk : k = (n : ℤ)
  · subst hk
    simp
  · simp [Pi.single_eq_of_ne hk]

theorem energy_nonneg (s : ℝ) (a : ℤ → ℂ) (k : ℤ) : 0 ≤ energy s a k := by
  unfold energy
  exact mul_nonneg (Real.rpow_nonneg (by positivity) s) (by positivity)

end OMA.Aux164284

open Filter Topology MeasureTheory OMA.S_mo_164284 OMA.Aux164284 in
theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  refine ⟨K, P, smooth, part2, ?_, ?_, ?_⟩
  · intro n s a hs
    refine ⟨?_, ?_⟩
    · show Summable (energy s (P n a))
      rw [energyP]
      exact (hasSum_pi_single (n : ℤ) (energy s a n)).summable
    · show (∑' k, energy s (P n a) k) ≤ ∑' k, energy s a k
      rw [energyP, tsum_pi_single]
      exact hs.le_tsum (n : ℤ) (fun j _ => energy_nonneg s a j)
  · intro s a hs
    have e : (fun n : ℕ => normSq s (P n a)) = fun n : ℕ => energy s a (n : ℤ) := by
      funext n
      show (∑' k, energy s (P n a) k) = _
      rw [energyP, tsum_pi_single]
    rw [e]
    have h1 : Tendsto (energy s a) cofinite (𝓝 0) := hs.tendsto_cofinite_zero
    have h2 := h1.comp (Nat.cast_injective (R := ℤ)).tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h2
    exact h2
  · intro h
    have e : (fun n : ℕ => K n (0 : Torus) 0) = fun _ => (1 : ℂ) := by
      funext n
      unfold K
      simp
    rw [e] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
