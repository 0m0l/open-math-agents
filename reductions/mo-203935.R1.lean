import OMAStatements.S_mo_203935

/-!
# From the complex product integral to a four-dimensional Fourier profile

Source: https://mathoverflow.net/questions/203935
Credit: @seionwon

At a single site the Laplace multiplier is the ordinary power series of
the characteristic function of a uniform direction in four dimensions.
Gaussian Fourier inversion identifies the observable with the density
of the corresponding random flight. The two frequency estimates below
are independent of the regulator c and the time horizon T.
-/

namespace OMA.R_mo_203935_R1
open MeasureTheory Filter Complex
open OMA.S_mo_203935
open scoped Topology BigOperators Real

/-- Exact normalized Fourier formula in dimension four, together with
absolute convergence and the single-site normalization. -/
def H1 : Prop :=
  let b (v : ℂ) := ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))
  let p (N : ℕ) (a : ℝ) : ℂ := (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, Complex.exp (Complex.I*(2*(a : ℂ))*(t 0 : ℂ)) *
      b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N : ℂ))^N
  ∀ T c : ℝ, 0<T → 0<c →
    (∀ N : ℕ, 0<N →
      mass (T/(N : ℝ)) c = -2*(Real.pi : ℂ)*((T/(N : ℝ) : ℝ) : ℂ) ∧
      meanTime N T c = (T : ℂ)^2/(2*(N : ℂ))) ∧
    (∀ N : ℕ, 5≤N → ∀ R : ℝ, Integrable (integrand N T c R)) ∧
    ∀ N : ℕ, 5≤N → ∀ R : ℝ,
      normalized N T c R = (4*(N : ℂ)^2/(T : ℂ)^4)*p N (Real.sqrt N*R/T)

/-- The central Fourier local limit, with its first correction at the origin. -/
def H2 : Prop :=
  let b (v : ℂ) := ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))
  let p (N : ℕ) (a : ℝ) : ℂ := (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, Complex.exp (Complex.I*(2*(a : ℂ))*(t 0 : ℂ)) *
      b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N : ℂ))^N
  (∀ a : ℝ, Tendsto (fun N : ℕ => p N a) atTop (𝓝 ((Real.exp (-2*a^2) : ℝ) : ℂ))) ∧
  Tendsto (fun N : ℕ => (N : ℂ)*(p N 0-1)) atTop (𝓝 (-1))

/-- Strict improvement over the Gaussian exponential rate away from the
origin. Exponential tilting of the positive spherical convolution
gives this bound, including displacements outside its compact support. -/
def H3 : Prop :=
  let b (v : ℂ) := ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))
  let p (N : ℕ) (a : ℝ) : ℂ := (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, Complex.exp (Complex.I*(2*(a : ℂ))*(t 0 : ℂ)) *
      b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N : ℂ))^N
  ∀ ρ : ℝ, ρ≠0 → ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧ ∀ᶠ N : ℕ in atTop,
    ‖p N (Real.sqrt N*ρ)‖ ≤ C*(N : ℝ)^2*Real.exp (-(2*ρ^2+δ)*(N : ℝ))

private theorem phi_exact {T : ℝ} (hT : 0<T) {N : ℕ} (hN : 0<N) (R : ℝ) :
    phi R ((T : ℂ)^2/(2*(N : ℂ))) =
      (4*(N : ℂ)^2/(T : ℂ)^4)*((Real.exp (-2*(Real.sqrt N*R/T)^2) : ℝ) : ℂ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hs : ((Real.sqrt (N : ℝ) : ℝ) : ℂ)^2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have he : -((R : ℂ)^2) / ((T : ℂ)^2/(2*(N : ℂ))) =
      ((-2*(Real.sqrt N*R/T)^2 : ℝ) : ℂ) := by
    push_cast; rw [div_pow,mul_pow,hs]; field_simp [hn,ht] <;> ring
  rw [phi, he, ← Complex.ofReal_exp]
  field_simp [hn,ht] <;> ring

private theorem ratio_exact {p : ℕ → ℝ → ℂ} {T c : ℝ} (hT : 0<T) {N : ℕ} (hN : 0<N)
    (hm : meanTime N T c = (T : ℂ)^2/(2*(N : ℂ))) (R : ℝ)
    (hn : normalized N T c R = (4*(N : ℂ)^2/(T : ℂ)^4) * p N (Real.sqrt N*R/T)) :
    ratio N T c R = p N (Real.sqrt N*R/T) /
      ((Real.exp (-2*(Real.sqrt N*R/T)^2) : ℝ) : ℂ) := by
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [ratio, hm, hn, phi_exact hT hN]
  exact mul_div_mul_left _ _ (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn')) (pow_ne_zero _ ht))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_203935.main := by
  intro exactFormula center tail T c hT hc
  let b (v : ℂ) := ∑' k : ℕ, v^k / ((k.factorial : ℂ)*((k+1).factorial : ℂ))
  let p (N : ℕ) (a : ℝ) : ℂ := (4*(Real.pi : ℂ)^2)⁻¹ *
    ∫ t : Fin 4 → ℝ, Complex.exp (Complex.I*(2*(a : ℂ))*(t 0 : ℂ)) *
      b (-((∑ j, (t j)^2 : ℝ) : ℂ)/(N : ℂ))^N
  change (∀ a : ℝ, Tendsto (fun N : ℕ => p N a) atTop (𝓝 ((Real.exp (-2*a^2) : ℝ) : ℂ))) ∧
    Tendsto (fun N : ℕ => (N : ℂ)*(p N 0-1)) atTop (𝓝 (-1)) at center
  obtain ⟨finite,hi,hp⟩ := exactFormula T c hT hc
  change ∀ N : ℕ, 5≤N → ∀ R : ℝ,
    normalized N T c R = (4*(N : ℂ)^2/(T : ℂ)^4)*p N (Real.sqrt N*R/T) at hp
  have hr {N : ℕ} (hN : 5≤N) (R : ℝ) := ratio_exact hT (by omega : 0<N)
    (finite N (by omega)).2 R (hp N hN R)
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  refine ⟨finite,hi,?_,?_,?_⟩
  · intro R hR
    let ρ := R/T
    have hnz : ρ≠0 := div_ne_zero hR hT.ne'
    obtain ⟨δ,C,hδ,hC,hb⟩ := tail ρ hnz
    change ∀ᶠ N : ℕ in atTop, ‖p N (Real.sqrt N*ρ)‖ ≤ C*(N : ℝ)^2*Real.exp (-(2*ρ^2+δ)*(N : ℝ)) at hb
    have cv := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 δ hδ).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have bound : Tendsto (fun N : ℕ => C*(N : ℝ)^2*Real.exp (-δ*N)) atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_assoc] using cv.const_mul C
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ bound
    filter_upwards [hb,eventually_ge_atTop 5] with N hn hN
    rw [hr hN,norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have a : Real.sqrt N*R/T = Real.sqrt N*ρ := by dsimp [ρ]; ring
    have e : -2*(Real.sqrt N*ρ)^2 = -2*ρ^2*(N : ℝ) := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    rw [a,e,div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ _ := hn
      _ = _ := by
        rw [show -(2*ρ^2+δ)*(N : ℝ) = (-δ*N)+(-2*ρ^2*N) by ring,Real.exp_add]; ring
  · intro r
    have hne : ((Real.exp (-2*r^2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have h := (center.1 r).div_const (((Real.exp (-2*r^2)) : ℝ) : ℂ)
    rw [div_self hne] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 5] with N hN
    have hs : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<N by omega))).ne'
    have e : Real.sqrt N*(T*r/Real.sqrt N)/T=r := by field_simp [hs,hT.ne']
    rw [hr hN,e]
  · have h := center.2.const_mul (4/(T : ℂ)^4)
    have el : 4/(T : ℂ)^4*(-1) = -4/(T : ℂ)^4 := by ring
    rw [el] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 5] with N hN
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
    rw [hp N hN, (finite N (by omega)).2, phi_exact hT (by omega)]
    simp only [mul_zero,zero_div,zero_pow (by decide : 2≠0),Real.exp_zero,Complex.ofReal_one,mul_one]
    field_simp [hn,ht] <;> ring

end OMA.R_mo_203935_R1
