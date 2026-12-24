-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_1802_04935_R1

namespace OMA_EkelandHofer_H1

open OMA.S_arxiv_1802_04935 OMA.R_arxiv_1802_04935_R1
open scoped Topology

section Helpers

/-- Standard symplectic 2-form on `V n = (Fin n → ℝ) × (Fin n → ℝ)`. -/
def sympForm {n : ℕ} (u v : V n) : ℝ :=
  ∑ i : Fin n, (u.1 i * v.2 i - u.2 i * v.1 i)

lemma v_decomp {n : ℕ} (v : V n) :
    v = ∑ i : Fin n,
      (v.1 i • ((Pi.single i (1 : ℝ), (0 : Fin n → ℝ)) : V n) +
       v.2 i • (((0 : Fin n → ℝ), Pi.single i (1 : ℝ)) : V n)) := by
  ext j
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

lemma sympForm_hamVF {n : ℕ} (H : V n → ℝ) (x v : V n) :
    sympForm (hamVF H x) v = fderiv ℝ H x v := by
  have h1 : fderiv ℝ H x v =
      ∑ i : Fin n,
        (v.1 i * fderiv ℝ H x (Pi.single i 1, 0) +
         v.2 i * fderiv ℝ H x (0, Pi.single i 1)) := by
    conv_lhs => rw [v_decomp v]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rw [h1, sympForm, hamVF]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma eq_of_sympForm_eq {n : ℕ} {u₁ u₂ : V n}
    (h : ∀ v : V n, sympForm u₁ v = sympForm u₂ v) : u₁ = u₂ := by
  ext i
  · have h1 := h (0, Pi.single i 1)
    simpa [sympForm, Pi.single_apply] using h1
  · have h2 := h (Pi.single i 1, 0)
    have h2' : -u₁.2 i = -u₂.2 i := by
      simpa [sympForm, Pi.single_apply] using h2
    linarith

lemma gauge_pos_of_compact_interior {n : ℕ} {K : Set (V n)}
    (hcomp : IsCompact K) (h0 : (0 : V n) ∈ interior K) {x : V n} (hx : x ≠ 0) :
    0 < gauge K x := by
  have hnhds : K ∈ 𝓝 (0 : V n) := mem_interior_iff_mem_nhds.mp h0
  have habs : Absorbent ℝ K := absorbent_nhds_zero hnhds
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : V n)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : K ⊆ Metric.closedBall (0 : V n) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hle : ‖x‖ / R' ≤ gauge K x := le_gauge_of_subset_closedBall habs hR'_pos.le hsub
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hx) hR'_pos) hle

lemma gauge_le_bound_of_interior {n : ℕ} {K : Set (V n)}
    (h0 : (0 : V n) ∈ interior K) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x : V n, r₀ * gauge K x ≤ ‖x‖ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  exact ⟨r₀, hr₀, fun x => mul_gauge_le_norm hball⟩

lemma gauge_sq_smul_of_nonneg {n : ℕ} {K : Set (V n)} {c : ℝ} (hc : 0 ≤ c) (x : V n) :
    gauge K (c • x) ^ 2 = c ^ 2 * gauge K x ^ 2 := by
  rw [gauge_smul_of_nonneg hc, smul_eq_mul, mul_pow]

lemma differentiableAt_of_contDiffOn_compl_zero {n : ℕ} {f : V n → ℝ}
    (hsmooth : ContDiffOn ℝ 2 f {0}ᶜ) {x : V n} (hx : x ≠ 0) :
    DifferentiableAt ℝ f x := by
  have hmem : ({0}ᶜ : Set (V n)) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
  exact ((hsmooth x hx).contDiffAt hmem).differentiableAt (by simp)

lemma euler_identity_gauge_sq {n : ℕ} {K : Set (V n)}
    (hsmooth : ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ) {x : V n} (hx : x ≠ 0) :
    fderiv ℝ (fun y => gauge K y ^ 2) x x = 2 * gauge K x ^ 2 := by
  let H : V n → ℝ := fun y => gauge K y ^ 2
  have hdiff : DifferentiableAt ℝ H x := differentiableAt_of_contDiffOn_compl_zero hsmooth hx
  have hsmul : HasDerivAt (fun s : ℝ => s • x) x (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun s : ℝ => H (s • x)) (fderiv ℝ H x x) (1 : ℝ) := by
    have hdiff' : HasFDerivAt H (fderiv ℝ H x) ((1 : ℝ) • x) := by
      simpa [one_smul] using hdiff.hasFDerivAt
    exact hdiff'.comp_hasDerivAt (1 : ℝ) hsmul
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * H x) (2 * H x) (1 : ℝ) := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (H x)
  have heq : (fun s : ℝ => H (s • x)) =ᶠ[𝓝 (1 : ℝ)] (fun s : ℝ => s ^ 2 * H x) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    exact gauge_sq_smul_of_nonneg (le_of_lt hs) x
  exact h1.unique (h2.congr_of_eventuallyEq heq)

end Helpers

section DimOne

lemma fderiv_V1_expand (H : V 1 → ℝ) (x v : V 1) :
    fderiv ℝ H x v =
      v.1 0 * fderiv ℝ H x (Pi.single 0 1, 0) +
      v.2 0 * fderiv ℝ H x (0, Pi.single 0 1) := by
  have h := sympForm_hamVF H x v
  rw [← h, sympForm, hamVF, Fin.sum_univ_one]
  ring

lemma exists_closedChar_dim1 (K : Set (V 1)) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : V 1) ∈ interior K) (hsmooth : ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ) :
    ∃ C : Set (V 1), IsClosedChar K C := by
  let H : V 1 → ℝ := fun y => gauge K y ^ 2
  have hnhds : K ∈ 𝓝 (0 : V 1) := mem_interior_iff_mem_nhds.mp h0
  let u : ℝ → V 1 := fun θ => (fun _ => Real.cos θ, fun _ => Real.sin θ)
  let u' : ℝ → V 1 := fun θ => (fun _ => -Real.sin θ, fun _ => Real.cos θ)
  have hu_ne : ∀ θ, u θ ≠ 0 := by
    intro θ h
    have hc : Real.cos θ = 0 := congrArg (fun v : V 1 => v.1 0) h
    have hs : Real.sin θ = 0 := congrArg (fun v : V 1 => v.2 0) h
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hc, hs] at h1
    norm_num at h1
  have hu_deriv : ∀ θ, HasDerivAt u (u' θ) θ := fun θ =>
    (hasDerivAt_pi.mpr fun _ => Real.hasDerivAt_cos θ).prodMk
      (hasDerivAt_pi.mpr fun _ => Real.hasDerivAt_sin θ)
  have hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ := by
    intro θ
    ext i <;> simp [u, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hu_norm_le : ∀ θ, ‖u θ‖ ≤ 1 := by
    intro θ
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro _
      exact Real.abs_cos_le_one θ
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro _
      exact Real.abs_sin_le_one θ
  have hgu_pos : ∀ θ, 0 < gauge K (u θ) := fun θ =>
    gauge_pos_of_compact_interior hcomp h0 (hu_ne θ)
  have hHu_pos : ∀ θ, 0 < H (u θ) := fun θ => sq_pos_of_pos (hgu_pos θ)
  let r : ℝ → ℝ := fun θ => (Real.sqrt (H (u θ)))⁻¹
  have hr_eq : ∀ θ, r θ = (gauge K (u θ))⁻¹ := by
    intro θ
    simp only [r, H, Real.sqrt_sq (gauge_nonneg _)]
  have hr_pos : ∀ θ, 0 < r θ := fun θ => inv_pos.mpr (Real.sqrt_pos.mpr (hHu_pos θ))
  have hr_per : ∀ θ, r (θ + 2 * Real.pi) = r θ := fun θ => by simp [r, hu_per]
  have hr_diff : ∀ θ, DifferentiableAt ℝ r θ := by
    intro θ
    have hH_diff : DifferentiableAt ℝ H (u θ) :=
      differentiableAt_of_contDiffOn_compl_zero hsmooth (hu_ne θ)
    have hHu_deriv : HasDerivAt (fun s => H (u s)) (fderiv ℝ H (u θ) (u' θ)) θ :=
      hH_diff.hasFDerivAt.comp_hasDerivAt θ (hu_deriv θ)
    have hsqrt : HasDerivAt (fun s => Real.sqrt (H (u s)))
        (fderiv ℝ H (u θ) (u' θ) / (2 * Real.sqrt (H (u θ)))) θ :=
      hHu_deriv.sqrt (hHu_pos θ).ne'
    exact (hsqrt.inv (Real.sqrt_pos.mpr (hHu_pos θ)).ne').differentiableAt
  have hr_cont : Continuous r := Differentiable.continuous hr_diff
  let γ : ℝ → V 1 := fun θ => r θ • u θ
  have hγ_gauge : ∀ θ, gauge K (γ θ) = 1 := by
    intro θ
    rw [gauge_smul_of_nonneg (hr_pos θ).le, smul_eq_mul, hr_eq, inv_mul_cancel₀ (hgu_pos θ).ne']
  have hγ_mem : ∀ θ, γ θ ∈ frontier K := fun θ =>
    (gauge_eq_one_iff_mem_frontier hconv hnhds).mp (hγ_gauge θ)
  have hγ_ne : ∀ θ, γ θ ≠ 0 := by
    intro θ h
    have h1 := hγ_gauge θ
    rw [h, gauge_zero] at h1
    norm_num at h1
  have hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := fun θ => by
    simp [γ, hr_per, hu_per]
  have hγ_deriv : ∀ θ, HasDerivAt γ (deriv r θ • u θ + r θ • u' θ) θ := fun θ => by
    have h := (hr_diff θ).hasDerivAt.smul (hu_deriv θ)
    rw [add_comm] at h
    exact h
  have hγ_ham : ∀ θ, hamVF H (γ θ) = (-2 / r θ ^ 2) • (deriv r θ • u θ + r θ • u' θ) := by
    intro θ
    let v : V 1 := deriv r θ • u θ + r θ • u' θ
    have hH_diff_γ : DifferentiableAt ℝ H (γ θ) :=
      differentiableAt_of_contDiffOn_compl_zero hsmooth (hγ_ne θ)
    have hconst : HasDerivAt (fun s => H (γ s)) 0 θ :=
      (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [H, hγ_gauge s])
    have hcomp_γ : HasDerivAt (fun s => H (γ s)) (fderiv ℝ H (γ θ) v) θ :=
      hH_diff_γ.hasFDerivAt.comp_hasDerivAt θ (hγ_deriv θ)
    have horth : fderiv ℝ H (γ θ) v = 0 := hcomp_γ.unique hconst
    have heuler : fderiv ℝ H (γ θ) (γ θ) = 2 := by
      have h := euler_identity_gauge_sq hsmooth (hγ_ne θ)
      rw [hγ_gauge θ] at h
      simpa [H] using h
    set hq : ℝ := fderiv ℝ H (γ θ) (Pi.single 0 1, 0)
    set hp : ℝ := fderiv ℝ H (γ θ) (0, Pi.single 0 1)
    have eq1 : (r θ * Real.cos θ) * hq + (r θ * Real.sin θ) * hp = 2 := by
      have h := fderiv_V1_expand H (γ θ) (γ θ)
      rw [heuler] at h
      have h1 : (γ θ).1 0 = r θ * Real.cos θ := rfl
      have h2 : (γ θ).2 0 = r θ * Real.sin θ := rfl
      rw [h1, h2] at h
      exact h.symm
    have eq2 : (deriv r θ * Real.cos θ - r θ * Real.sin θ) * hq +
        (deriv r θ * Real.sin θ + r θ * Real.cos θ) * hp = 0 := by
      have h := fderiv_V1_expand H (γ θ) v
      rw [horth] at h
      simpa [v, u, u', sub_eq_add_neg] using h.symm
    have hrne : r θ ≠ 0 := (hr_pos θ).ne'
    have hhp : hp = (-2 / r θ ^ 2) * (deriv r θ * Real.cos θ - r θ * Real.sin θ) := by
      field_simp [hrne]
      linear_combination
        (r θ * Real.cos θ) * eq2 -
        (deriv r θ * Real.cos θ - r θ * Real.sin θ) * eq1 -
        hp * r θ ^ 2 * Real.cos_sq_add_sin_sq θ
    have hhq : -hq = (-2 / r θ ^ 2) * (deriv r θ * Real.sin θ + r θ * Real.cos θ) := by
      field_simp [hrne]
      linear_combination
        (r θ * Real.sin θ) * eq2 -
        (deriv r θ * Real.sin θ + r θ * Real.cos θ) * eq1 +
        hq * r θ ^ 2 * Real.cos_sq_add_sin_sq θ
    ext i
    · fin_cases i
      change hp = (-2 / r θ ^ 2) * (deriv r θ * Real.cos θ + r θ * (-Real.sin θ))
      rw [hhp]
      ring
    · fin_cases i
      change -hq = (-2 / r θ ^ 2) * (deriv r θ * Real.sin θ + r θ * Real.cos θ)
      exact hhq
  let f : ℝ → ℝ := fun s => r (-s) ^ 2 / 2
  have hf_cont : Continuous f := by fun_prop
  have hf_per : ∀ s, f (s + 2 * Real.pi) = f s := by
    intro s
    have harg : -(s + 2 * Real.pi) + 2 * Real.pi = -s := by ring
    have hr' : r (-(s + 2 * Real.pi)) = r (-s) := by
      rw [← hr_per (-(s + 2 * Real.pi)), harg]
    change r (-(s + 2 * Real.pi)) ^ 2 / 2 = r (-s) ^ 2 / 2
    rw [hr']
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := gauge_le_bound_of_interior h0
  let c : ℝ := r₀ ^ 2 / 2
  have hc_pos : 0 < c := by positivity
  have hf_lb : ∀ s, c ≤ f s := by
    intro s
    have hmul : r₀ * gauge K (u (-s)) ≤ 1 := (hr₀ (u (-s))).trans (hu_norm_le (-s))
    have hr_ge : r₀ ≤ r (-s) := by
      rw [hr_eq (-s), ← one_div, le_div_iff₀ (hgu_pos (-s))]
      exact hmul
    have hsq : r₀ ^ 2 ≤ r (-s) ^ 2 := by nlinarith
    linarith [show c = r₀ ^ 2 / 2 from rfl, show f s = r (-s) ^ 2 / 2 from rfl]
  have hf_pos : ∀ s, 0 < f s := fun s => lt_of_lt_of_le hc_pos (hf_lb s)
  let τ : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..θ, f s
  have hτ_deriv : ∀ θ, HasDerivAt τ (f θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 θ)
      (hf_cont.stronglyMeasurableAtFilter _ _)
      hf_cont.continuousAt
  have hτ_strictMono : StrictMono τ :=
    strictMono_of_deriv_pos fun θ => by
      rw [(hτ_deriv θ).deriv]
      exact hf_pos θ
  have hτ_cont : Continuous τ :=
    Differentiable.continuous fun θ => (hτ_deriv θ).differentiableAt
  have hτ_ge : ∀ θ, 0 ≤ θ → c * θ ≤ τ θ := by
    intro θ hθ
    have hmono : (∫ _ in (0 : ℝ)..θ, c) ≤ ∫ s in (0 : ℝ)..θ, f s :=
      intervalIntegral.integral_mono_on hθ
        (continuous_const.intervalIntegrable 0 θ)
        (hf_cont.intervalIntegrable 0 θ)
        (fun s _ => hf_lb s)
    simpa [τ, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  have hτ_le : ∀ θ, θ ≤ 0 → τ θ ≤ c * θ := by
    intro θ hθ
    have hmono : (∫ _ in θ..(0 : ℝ), c) ≤ ∫ s in θ..(0 : ℝ), f s :=
      intervalIntegral.integral_mono_on hθ
        (continuous_const.intervalIntegrable θ 0)
        (hf_cont.intervalIntegrable θ 0)
        (fun s _ => hf_lb s)
    have hconst : (∫ _ in θ..(0 : ℝ), c) = -c * θ := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hsymm : τ θ = -(∫ s in θ..(0 : ℝ), f s) := by
      dsimp only [τ]
      rw [intervalIntegral.integral_symm]
    linarith
  have hτ_surj : Function.Surjective τ := by
    intro t
    let a : ℝ := min 0 (t / c)
    let b : ℝ := max 0 (t / c)
    have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
    have hτa : τ a ≤ t := by
      have ha0 : a ≤ 0 := min_le_left _ _
      have hat : a ≤ t / c := min_le_right _ _
      have h1 : τ a ≤ c * a := hτ_le a ha0
      have h2 : c * a ≤ c * (t / c) := mul_le_mul_of_nonneg_left hat hc_pos.le
      rw [mul_div_cancel₀ _ hc_pos.ne'] at h2
      exact h1.trans h2
    have hτb : t ≤ τ b := by
      have hb0 : 0 ≤ b := le_max_left _ _
      have hbt : t / c ≤ b := le_max_right _ _
      have h1 : c * b ≤ τ b := hτ_ge b hb0
      have h2 : c * (t / c) ≤ c * b := mul_le_mul_of_nonneg_left hbt hc_pos.le
      rw [mul_div_cancel₀ _ hc_pos.ne'] at h2
      exact h2.trans h1
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hab hτ_cont.continuousOn ⟨hτa, hτb⟩
    exact ⟨θ, hθ⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ hτ_strictMono hτ_surj
  let φ : ℝ → ℝ := e.symm
  have hτφ : ∀ t, τ (φ t) = t := e.apply_symm_apply
  have hφ_cont : Continuous φ := e.symm.continuous
  let T : ℝ := τ (2 * Real.pi)
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hT_pos : 0 < T := by
    rw [← hτ0]
    exact hτ_strictMono (by positivity)
  have hτ_shift : ∀ θ, τ (θ + 2 * Real.pi) = τ θ + T := by
    intro θ
    let g : ℝ → ℝ := fun s => τ (s + 2 * Real.pi) - τ s
    have hg_deriv : ∀ s, HasDerivAt g 0 s := by
      intro s
      have h1 : HasDerivAt (fun y => τ (y + 2 * Real.pi)) (f (s + 2 * Real.pi)) s := by
        simpa [Function.comp_def] using
          (hτ_deriv (s + 2 * Real.pi)).scomp s ((hasDerivAt_id s).add_const (2 * Real.pi))
      have h2 : HasDerivAt g (f (s + 2 * Real.pi) - f s) s := h1.sub (hτ_deriv s)
      rwa [hf_per s, sub_self] at h2
    have hconst := is_const_of_deriv_eq_zero
      (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) θ 0
    change τ (θ + 2 * Real.pi) - τ θ = τ (0 + 2 * Real.pi) - τ 0 at hconst
    rw [zero_add, hτ0, sub_zero] at hconst
    linarith
  have hφ_shift : ∀ t, φ (t + T) = φ t + 2 * Real.pi := by
    intro t
    apply hτ_strictMono.injective
    rw [hτφ, hτ_shift, hτφ]
  have hφ_deriv : ∀ t, HasDerivAt φ (f (φ t))⁻¹ t := fun t =>
    HasDerivAt.of_local_left_inverse
      hφ_cont.continuousAt
      (hτ_deriv (φ t))
      (hf_pos (φ t)).ne'
      (Filter.Eventually.of_forall hτφ)
  let x : ℝ → V 1 := fun t => γ (-φ t)
  refine ⟨Set.range x, x, T, hT_pos, ?_, ?_, ?_, rfl⟩
  · intro t
    change γ (-φ (t + T)) = γ (-φ t)
    rw [hφ_shift t]
    have harg : -(φ t + 2 * Real.pi) + 2 * Real.pi = -φ t := by ring
    rw [← hγ_per (-(φ t + 2 * Real.pi)), harg]
  · intro t
    exact hγ_mem (-φ t)
  · intro t
    have hneg : HasDerivAt (fun s => -φ s) (-(f (φ t))⁻¹) t := (hφ_deriv t).neg
    have hx : HasDerivAt x
        ((-(f (φ t))⁻¹) • (deriv r (-φ t) • u (-φ t) + r (-φ t) • u' (-φ t))) t :=
      (hγ_deriv (-φ t)).scomp t hneg
    have hcoeff : -(f (φ t))⁻¹ = -2 / r (-φ t) ^ 2 := by
      have hrne : r (-φ t) ≠ 0 := (hr_pos (-φ t)).ne'
      change -(r (-φ t) ^ 2 / 2)⁻¹ = -2 / r (-φ t) ^ 2
      field_simp [hrne]
    rw [hcoeff, ← hγ_ham (-φ t)] at hx
    exact hx

end DimOne

section ReflectionLifting

/-- Continuous linear embedding of the `i`-th symplectic coordinate 2-plane `V 1` into `V n`. -/
noncomputable def embedCLM (n : ℕ) (i : Fin n) : V 1 →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (Pi.single i (y.1 0), Pi.single i (y.2 0))
      map_add' := fun y₁ y₂ => by
        ext j <;> simp [Pi.single_add]
      map_smul' := fun c y => by
        ext j <;> by_cases hji : j = i <;> simp [hji] }

/-- Continuous linear reflection fixing the `i`-th symplectic 2-plane and negating all others. -/
noncomputable def reflCLM (n : ℕ) (i : Fin n) : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z =>
        (fun j => if j = i then z.1 j else -z.1 j,
         fun j => if j = i then z.2 j else -z.2 j)
      map_add' := fun z₁ z₂ => by
        ext j <;> dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> ring
      map_smul' := fun c z => by
        ext j <;>
          dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
          split_ifs <;> ring }

lemma embedCLM_fst {n : ℕ} (i : Fin n) (y : V 1) (j : Fin n) :
    (embedCLM n i y).1 j = Pi.single (M := fun _ : Fin n => ℝ) i (y.1 0) j := rfl

lemma embedCLM_snd {n : ℕ} (i : Fin n) (y : V 1) (j : Fin n) :
    (embedCLM n i y).2 j = Pi.single (M := fun _ : Fin n => ℝ) i (y.2 0) j := rfl

lemma reflCLM_fst {n : ℕ} (i : Fin n) (z : V n) (j : Fin n) :
    (reflCLM n i z).1 j = if j = i then z.1 j else -z.1 j := rfl

lemma reflCLM_snd {n : ℕ} (i : Fin n) (z : V n) (j : Fin n) :
    (reflCLM n i z).2 j = if j = i then z.2 j else -z.2 j := rfl

lemma embedCLM_norm {n : ℕ} (i : Fin n) (y : V 1) : ‖embedCLM n i y‖ = ‖y‖ := by
  have h1 : ‖Pi.single (M := fun _ : Fin n => ℝ) i (y.1 0)‖ = ‖y.1‖ := by
    rw [Pi.norm_single]
    have hy : ‖y.1‖ = ‖y.1 0‖ := by
      rw [Pi.norm_def]
      simp [Finset.univ_unique]
    exact hy.symm
  have h2 : ‖Pi.single (M := fun _ : Fin n => ℝ) i (y.2 0)‖ = ‖y.2‖ := by
    rw [Pi.norm_single]
    have hy : ‖y.2‖ = ‖y.2 0‖ := by
      rw [Pi.norm_def]
      simp [Finset.univ_unique]
    exact hy.symm
  change max ‖Pi.single (M := fun _ : Fin n => ℝ) i (y.1 0)‖
      ‖Pi.single (M := fun _ : Fin n => ℝ) i (y.2 0)‖ = max ‖y.1‖ ‖y.2‖
  rw [h1, h2]

lemma embedCLM_injective {n : ℕ} (i : Fin n) : Function.Injective (embedCLM n i) := by
  intro y₁ y₂ h
  have hnorm : ‖y₁ - y₂‖ = 0 := by
    rw [← embedCLM_norm i (y₁ - y₂), map_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma gauge_preimage_embedCLM {n : ℕ} (i : Fin n) (K : Set (V n)) (y : V 1) :
    gauge (embedCLM n i ⁻¹' K) y = gauge K (embedCLM n i y) := by
  simp only [gauge_def', Set.mem_preimage, map_smul]

lemma gauge_reflCLM {n : ℕ} (i : Fin n) (K : Set (V n))
    (hrefl : ∀ z : V n, z ∈ K ↔ reflCLM n i z ∈ K) (z : V n) :
    gauge K (reflCLM n i z) = gauge K z := by
  simp only [gauge_def']
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, ← map_smul, ← hrefl]

lemma reflCLM_embedCLM {n : ℕ} (i : Fin n) (y : V 1) :
    reflCLM n i (embedCLM n i y) = embedCLM n i y := by
  ext j
  · rw [reflCLM_fst, embedCLM_fst]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  · rw [reflCLM_snd, embedCLM_snd]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]

lemma reflCLM_single_left_of_ne {n : ℕ} {i j : Fin n} (hji : j ≠ i) :
    reflCLM n i (Pi.single j (1 : ℝ), (0 : Fin n → ℝ)) =
      -((Pi.single j (1 : ℝ), (0 : Fin n → ℝ)) : V n) := by
  ext k
  · rw [reflCLM_fst]
    by_cases hki : k = i
    · subst hki
      simp [Pi.single_eq_of_ne hji.symm]
    · simp [hki]
  · rw [reflCLM_snd]
    split_ifs <;> simp

lemma reflCLM_single_right_of_ne {n : ℕ} {i j : Fin n} (hji : j ≠ i) :
    reflCLM n i ((0 : Fin n → ℝ), Pi.single j (1 : ℝ)) =
      -(((0 : Fin n → ℝ), Pi.single j (1 : ℝ)) : V n) := by
  ext k
  · rw [reflCLM_fst]
    split_ifs <;> simp
  · rw [reflCLM_snd]
    by_cases hki : k = i
    · subst hki
      simp [Pi.single_eq_of_ne hji.symm]
    · simp [hki]

lemma embedCLM_single_left {n : ℕ} (i : Fin n) :
    embedCLM n i (Pi.single 0 (1 : ℝ), (0 : Fin 1 → ℝ)) =
      (Pi.single i (1 : ℝ), (0 : Fin n → ℝ)) := by
  ext j
  · rw [embedCLM_fst]
    simp [Pi.single_apply]
  · rw [embedCLM_snd]
    simp

lemma embedCLM_single_right {n : ℕ} (i : Fin n) :
    embedCLM n i ((0 : Fin 1 → ℝ), Pi.single 0 (1 : ℝ)) =
      ((0 : Fin n → ℝ), Pi.single i (1 : ℝ)) := by
  ext j
  · rw [embedCLM_fst]
    simp
  · rw [embedCLM_snd]
    simp [Pi.single_apply]

lemma hamVF_embedCLM_of_refl {n : ℕ} (i : Fin n) (K : Set (V n))
    (hsmooth : ContDiffOn ℝ 2 (fun z => gauge K z ^ 2) {0}ᶜ)
    (hrefl : ∀ z : V n, z ∈ K ↔ reflCLM n i z ∈ K)
    {y : V 1} (hy : y ≠ 0) :
    hamVF (fun z => gauge K z ^ 2) (embedCLM n i y) =
      embedCLM n i (hamVF (fun w => gauge (embedCLM n i ⁻¹' K) w ^ 2) y) := by
  let H : V n → ℝ := fun z => gauge K z ^ 2
  let Hi : V 1 → ℝ := fun w => gauge (embedCLM n i ⁻¹' K) w ^ 2
  have hz_ne : embedCLM n i y ≠ 0 := by
    intro h
    exact hy (embedCLM_injective i (by simpa using h))
  have hH_diff : DifferentiableAt ℝ H (embedCLM n i y) :=
    differentiableAt_of_contDiffOn_compl_zero hsmooth hz_ne
  have hcomp_refl : H ∘ reflCLM n i = H := by
    funext z
    simp only [Function.comp_apply, H, gauge_reflCLM i K hrefl z]
  have hfderiv_refl : ∀ v : V n, fderiv ℝ H (embedCLM n i y) (reflCLM n i v) =
      fderiv ℝ H (embedCLM n i y) v := by
    intro v
    have h1 : HasFDerivAt (H ∘ reflCLM n i)
        ((fderiv ℝ H (embedCLM n i y)).comp (reflCLM n i)) (embedCLM n i y) := by
      have h := hH_diff.hasFDerivAt
      rw [← reflCLM_embedCLM i y] at h
      have hcomp := h.comp (embedCLM n i y) (reflCLM n i).hasFDerivAt
      rwa [reflCLM_embedCLM i y] at hcomp
    rw [hcomp_refl] at h1
    have heq := h1.unique hH_diff.hasFDerivAt
    exact congrArg (fun L : V n →L[ℝ] ℝ => L v) heq
  have hcomp_emb : Hi = H ∘ embedCLM n i := by
    funext w
    simp only [Function.comp_apply, Hi, H, gauge_preimage_embedCLM]
  have hfderiv_emb : ∀ v : V 1, fderiv ℝ Hi y v =
      fderiv ℝ H (embedCLM n i y) (embedCLM n i v) := by
    intro v
    have h1 : HasFDerivAt Hi ((fderiv ℝ H (embedCLM n i y)).comp (embedCLM n i)) y := by
      rw [hcomp_emb]
      exact hH_diff.hasFDerivAt.comp y (embedCLM n i).hasFDerivAt
    rw [h1.fderiv]
    rfl
  ext j
  · rw [embedCLM_fst]
    by_cases hji : j = i
    · subst hji
      change fderiv ℝ H (embedCLM n j y) (0, Pi.single j 1) =
        Pi.single (M := fun _ : Fin n => ℝ) j (fderiv ℝ Hi y (0, Pi.single 0 1)) j
      rw [Pi.single_eq_same, hfderiv_emb, embedCLM_single_right]
    · change fderiv ℝ H (embedCLM n i y) (0, Pi.single j 1) =
        Pi.single (M := fun _ : Fin n => ℝ) i (fderiv ℝ Hi y (0, Pi.single 0 1)) j
      rw [Pi.single_eq_of_ne hji]
      have hneg := hfderiv_refl (0, Pi.single j 1)
      rw [reflCLM_single_right_of_ne hji, map_neg] at hneg
      linarith
  · rw [embedCLM_snd]
    by_cases hji : j = i
    · subst hji
      change -fderiv ℝ H (embedCLM n j y) (Pi.single j 1, 0) =
        Pi.single (M := fun _ : Fin n => ℝ) j (-fderiv ℝ Hi y (Pi.single 0 1, 0)) j
      rw [Pi.single_eq_same, hfderiv_emb, embedCLM_single_left]
    · change -fderiv ℝ H (embedCLM n i y) (Pi.single j 1, 0) =
        Pi.single (M := fun _ : Fin n => ℝ) i (-fderiv ℝ Hi y (Pi.single 0 1, 0)) j
      rw [Pi.single_eq_of_ne hji]
      have hneg := hfderiv_refl (Pi.single j 1, 0)
      rw [reflCLM_single_left_of_ne hji, map_neg] at hneg
      linarith

lemma exists_closedChars_of_refl {n : ℕ} (K : Set (V n))
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (h0 : (0 : V n) ∈ interior K)
    (hsmooth : ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ)
    (hrefl : ∀ i : Fin n, ∀ x : V n,
      x ∈ K ↔
        (fun j => if j = i then x.1 j else -x.1 j,
         fun j => if j = i then x.2 j else -x.2 j) ∈ K) :
    ∃ C : Fin n → Set (V n), Function.Injective C ∧ ∀ i, IsClosedChar K (C i) := by
  have hnhds : K ∈ 𝓝 (0 : V n) := mem_interior_iff_mem_nhds.mp h0
  have hper_i : ∀ i : Fin n,
      ∃ x : ℝ → V 1, ∃ T : ℝ, 0 < T ∧ Function.Periodic x T ∧
        (∀ t, x t ∈ frontier (embedCLM n i ⁻¹' K)) ∧
        (∀ t, HasDerivAt x (hamVF (fun w => gauge (embedCLM n i ⁻¹' K) w ^ 2) (x t)) t) := by
    intro i
    let Ki : Set (V 1) := embedCLM n i ⁻¹' K
    have hKi_closed : IsClosed Ki := hcomp.isClosed.preimage (embedCLM n i).continuous
    have hKi_comp : IsCompact Ki := by
      obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : V n)
      refine (isCompact_closedBall (0 : V 1) R).of_isClosed_subset hKi_closed ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, ← embedCLM_norm i y]
      have hy' := hR hy
      rwa [Metric.mem_closedBall, dist_zero_right] at hy'
    have hKi_conv : Convex ℝ Ki := hconv.linear_preimage (embedCLM n i).toLinearMap
    have hKi_0 : (0 : V 1) ∈ interior Ki :=
      preimage_interior_subset_interior_preimage (embedCLM n i).continuous (by simpa using h0)
    have hKi_smooth : ContDiffOn ℝ 2 (fun w => gauge Ki w ^ 2) {0}ᶜ := by
      have heq : (fun w => gauge Ki w ^ 2) = (fun z => gauge K z ^ 2) ∘ embedCLM n i := by
        funext w
        simp [Ki, gauge_preimage_embedCLM]
      rw [heq]
      refine hsmooth.comp (embedCLM n i).contDiff.contDiffOn ?_
      intro w hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
      intro h0'
      exact hw (embedCLM_injective i (by simpa using h0'))
    obtain ⟨_, x, T, hT, hper, hmem, hderiv, _⟩ :=
      exists_closedChar_dim1 Ki hKi_comp hKi_conv hKi_0 hKi_smooth
    exact ⟨x, T, hT, hper, hmem, hderiv⟩
  choose x T hT hper hmem hderiv using hper_i
  let X : Fin n → ℝ → V n := fun i t => embedCLM n i (x i t)
  let C : Fin n → Set (V n) := fun i => Set.range (X i)
  have hx_gauge : ∀ i t, gauge (embedCLM n i ⁻¹' K) (x i t) = 1 := by
    intro i t
    have hKi_conv : Convex ℝ (embedCLM n i ⁻¹' K) :=
      hconv.linear_preimage (embedCLM n i).toLinearMap
    have hKi_0 : (0 : V 1) ∈ interior (embedCLM n i ⁻¹' K) :=
      preimage_interior_subset_interior_preimage (embedCLM n i).continuous (by simpa using h0)
    exact (gauge_eq_one_iff_mem_frontier hKi_conv (mem_interior_iff_mem_nhds.mp hKi_0)).mpr
      (hmem i t)
  have hx_ne : ∀ i t, x i t ≠ 0 := by
    intro i t h
    have h1 := hx_gauge i t
    rw [h, gauge_zero] at h1
    norm_num at h1
  refine ⟨C, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hmem0 : X i 0 ∈ C j := hij ▸ Set.mem_range_self 0
    obtain ⟨t, ht⟩ := hmem0
    have hq : (x i 0).1 0 = 0 := by
      have h := congrArg (fun z : V n => z.1 i) ht
      rw [show (X j t).1 i = Pi.single (M := fun _ : Fin n => ℝ) j ((x j t).1 0) i from rfl,
          show (X i 0).1 i = Pi.single (M := fun _ : Fin n => ℝ) i ((x i 0).1 0) i from rfl,
          Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
      exact h.symm
    have hp : (x i 0).2 0 = 0 := by
      have h := congrArg (fun z : V n => z.2 i) ht
      rw [show (X j t).2 i = Pi.single (M := fun _ : Fin n => ℝ) j ((x j t).2 0) i from rfl,
          show (X i 0).2 i = Pi.single (M := fun _ : Fin n => ℝ) i ((x i 0).2 0) i from rfl,
          Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
      exact h.symm
    have hx0 : x i 0 = 0 := by
      ext k
      · fin_cases k; exact hq
      · fin_cases k; exact hp
    exact hx_ne i 0 hx0
  · intro i
    refine ⟨X i, T i, hT i, ?_, ?_, ?_, rfl⟩
    · intro t
      change embedCLM n i (x i (t + T i)) = embedCLM n i (x i t)
      rw [hper i t]
    · intro t
      rw [← gauge_eq_one_iff_mem_frontier hconv hnhds]
      change gauge K (embedCLM n i (x i t)) = 1
      rw [← gauge_preimage_embedCLM]
      exact hx_gauge i t
    · intro t
      have h1 : HasDerivAt (X i)
          (embedCLM n i (hamVF (fun w => gauge (embedCLM n i ⁻¹' K) w ^ 2) (x i t))) t :=
        (embedCLM n i).hasFDerivAt.comp_hasDerivAt t (hderiv i t)
      rw [← hamVF_embedCLM_of_refl i K hsmooth (hrefl i) (hx_ne i t)] at h1
      exact h1

end ReflectionLifting

section SymplecticEquivariance

lemma gauge_image_linearEquiv {n : ℕ} (Φ : V n ≃ₗ[ℝ] V n) (K : Set (V n)) (x : V n) :
    gauge (Φ '' K) (Φ x) = gauge K x := by
  simp only [gauge_def']
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, ← map_smul, Set.mem_image]
  constructor
  · rintro ⟨hr, z, hz, hEq⟩
    exact ⟨hr, Φ.injective hEq ▸ hz⟩
  · rintro ⟨hr, hx⟩
    exact ⟨hr, r⁻¹ • x, hx, rfl⟩

lemma symp_hamVF_equiv {n : ℕ} (Φe : V n ≃L[ℝ] V n) (K : Set (V n))
    (hsymp : ∀ u v : V n, sympForm (Φe u) (Φe v) = sympForm u v)
    (hsmooth : ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ)
    {y : V n} (hy : y ≠ 0) :
    Φe.symm (hamVF (fun z => gauge (Φe '' K) z ^ 2) y) =
      hamVF (fun x => gauge K x ^ 2) (Φe.symm y) := by
  let H : V n → ℝ := fun x => gauge K x ^ 2
  let H' : V n → ℝ := fun z => gauge (Φe '' K) z ^ 2
  have hcomp : H' = H ∘ Φe.symm := by
    funext z
    have h := gauge_image_linearEquiv Φe.toLinearEquiv K (Φe.symm z)
    simpa [H', H] using congrArg (fun t : ℝ => t ^ 2) h
  have hxy_ne : Φe.symm y ≠ 0 := by
    intro h
    exact hy (by simpa using congrArg Φe h)
  have hH_diff : DifferentiableAt ℝ H (Φe.symm y) :=
    differentiableAt_of_contDiffOn_compl_zero hsmooth hxy_ne
  have hfderiv : ∀ w : V n, fderiv ℝ H' y w = fderiv ℝ H (Φe.symm y) (Φe.symm w) := by
    intro w
    have h1 : HasFDerivAt H' ((fderiv ℝ H (Φe.symm y)).comp (Φe.symm : V n →L[ℝ] V n)) y := by
      rw [hcomp]
      exact hH_diff.hasFDerivAt.comp y Φe.symm.hasFDerivAt
    rw [h1.fderiv]
    rfl
  apply eq_of_sympForm_eq
  intro v
  rw [← hsymp (Φe.symm (hamVF H' y)) v, Φe.apply_symm_apply]
  rw [sympForm_hamVF, hfderiv, Φe.symm_apply_apply, sympForm_hamVF]

end SymplecticEquivariance

end OMA_EkelandHofer_H1

theorem OMA.solution : OMA.R_arxiv_1802_04935_R1.H1 := by
  intro n _ K hcomp hsconv h0 hsmooth ⟨Φ, hsymp, hrefl⟩
  let Φe : OMA.S_arxiv_1802_04935.V n ≃L[ℝ] OMA.S_arxiv_1802_04935.V n :=
    Φ.toContinuousLinearEquiv
  let K' : Set (OMA.S_arxiv_1802_04935.V n) := Φe '' K
  have hK'_eq : K' = Φ '' K := rfl
  have hK'_comp : IsCompact K' := hcomp.image Φe.continuous
  have hK'_conv : Convex ℝ K' := hsconv.convex.linear_image Φ.toLinearMap
  have hK'_0 : (0 : OMA.S_arxiv_1802_04935.V n) ∈ interior K' := by
    have hopen : IsOpen (Φe.symm ⁻¹' interior K) := isOpen_interior.preimage Φe.symm.continuous
    have hsub : Φe.symm ⁻¹' interior K ⊆ K' := by
      intro z hz
      exact ⟨Φe.symm z, interior_subset hz, Φe.apply_symm_apply z⟩
    exact interior_maximal hsub hopen (by simpa using h0)
  have hK'_smooth : ContDiffOn ℝ 2 (fun z => gauge K' z ^ 2) {0}ᶜ := by
    have heq : (fun z => gauge K' z ^ 2) =
        (fun x => gauge K x ^ 2) ∘ Φe.symm.toContinuousLinearMap := by
      funext z
      have h := OMA_EkelandHofer_H1.gauge_image_linearEquiv Φ K (Φe.symm z)
      simpa [K', Φe] using congrArg (fun t : ℝ => t ^ 2) h
    rw [heq]
    refine hsmooth.comp Φe.symm.toContinuousLinearMap.contDiff.contDiffOn ?_
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    intro h0'
    exact hz (by simpa using congrArg Φe h0')
  obtain ⟨C', hC'_inj, hC'_char⟩ :=
    OMA_EkelandHofer_H1.exists_closedChars_of_refl K' hK'_comp hK'_conv hK'_0 hK'_smooth
      (by simpa [hK'_eq] using hrefl)
  refine ⟨fun i => Φe.symm '' C' i, ?_, ?_⟩
  · intro i j hij
    exact hC'_inj (Set.image_injective.mpr Φe.symm.injective hij)
  · intro i
    obtain ⟨y, T, hT, hper, hmem, hderiv, hrange⟩ := hC'_char i
    have hnhds' : K' ∈ nhds (0 : OMA.S_arxiv_1802_04935.V n) :=
      mem_interior_iff_mem_nhds.mp hK'_0
    have hy_ne : ∀ t, y t ≠ 0 := by
      intro t h0'
      have h1 : gauge K' (y t) = 1 :=
        (gauge_eq_one_iff_mem_frontier hK'_conv hnhds').mpr (hmem t)
      rw [h0', gauge_zero] at h1
      norm_num at h1
    refine ⟨fun t => Φe.symm (y t), T, hT, ?_, ?_, ?_, ?_⟩
    · intro t
      simp [hper t]
    · intro t
      have hnhds : K ∈ nhds (0 : OMA.S_arxiv_1802_04935.V n) := mem_interior_iff_mem_nhds.mp h0
      rw [← gauge_eq_one_iff_mem_frontier hsconv.convex hnhds]
      have h1 : gauge K' (y t) = 1 :=
        (gauge_eq_one_iff_mem_frontier hK'_conv hnhds').mpr (hmem t)
      have h2 : gauge (Φ '' K) (Φ (Φe.symm (y t))) = gauge K (Φe.symm (y t)) :=
        OMA_EkelandHofer_H1.gauge_image_linearEquiv Φ K (Φe.symm (y t))
      have h3 : Φ (Φe.symm (y t)) = y t := Φe.apply_symm_apply (y t)
      rw [h3, ← hK'_eq, h1] at h2
      exact h2.symm
    · intro t
      have h1 : HasDerivAt (fun s => Φe.symm (y s))
          (Φe.symm (OMA.S_arxiv_1802_04935.hamVF (fun z => gauge K' z ^ 2) (y t))) t :=
        Φe.symm.hasFDerivAt.comp_hasDerivAt t (hderiv t)
      rw [OMA_EkelandHofer_H1.symp_hamVF_equiv Φe K hsymp hsmooth (hy_ne t)] at h1
      exact h1
    · dsimp only
      rw [← hrange, ← Set.range_comp]
      rfl
