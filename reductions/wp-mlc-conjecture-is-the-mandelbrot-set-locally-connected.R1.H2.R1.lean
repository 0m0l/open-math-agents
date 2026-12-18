import OMAReductions.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1

namespace OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1_H2_R1

open OMA.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected
open scoped Topology

private lemma quadratic_iter_conj (c : ℂ) (n : ℕ) :
    (quadratic (starRingEnd ℂ c))^[n] 0 = starRingEnd ℂ ((quadratic c)^[n] 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [quadratic]

private lemma conj_mem_mandelbrot {c : ℂ} (hc : c ∈ mandelbrot) :
    starRingEnd ℂ c ∈ mandelbrot := by
  obtain ⟨R, hR⟩ := hc
  refine ⟨R, fun n => ?_⟩
  rw [quadratic_iter_conj, Complex.norm_conj]
  exact hR n

private lemma conj_preimage_mandelbrot :
    (fun z : ℂ => starRingEnd ℂ z) ⁻¹' mandelbrot = mandelbrot := by
  ext c
  constructor
  · intro hc
    have h := conj_mem_mandelbrot hc
    simpa using h
  · exact conj_mem_mandelbrot

private lemma conj_mem_frontier_mandelbrot {c : ℂ} (hc : c ∈ frontier mandelbrot) :
    starRingEnd ℂ c ∈ frontier mandelbrot := by
  let e : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  have himg : e ⁻¹' mandelbrot = mandelbrot := conj_preimage_mandelbrot
  have hfr := e.preimage_frontier mandelbrot
  rw [himg] at hfr
  have : e.symm c ∈ e ⁻¹' frontier mandelbrot := by
    rw [Set.mem_preimage]
    simpa [e] using hc
  rw [hfr] at this
  exact this

private lemma conj_local_conn_transfer {x : ↥mandelbrot}
    (hconj : ∀ U ∈ 𝓝 (⟨starRingEnd ℂ x.1, conj_mem_mandelbrot x.2⟩ : ↥mandelbrot),
      ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧
        (⟨starRingEnd ℂ x.1, conj_mem_mandelbrot x.2⟩ : ↥mandelbrot) ∈ V ∧ IsConnected V) :
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := by
  let e : ↥mandelbrot ≃ₜ ↥mandelbrot :=
    { toFun := fun z => ⟨starRingEnd ℂ z.1, conj_mem_mandelbrot z.2⟩
      invFun := fun z => ⟨starRingEnd ℂ z.1, conj_mem_mandelbrot z.2⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp)
      continuous_toFun :=
        (Complex.conjCLE.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (Complex.conjCLE.continuous.comp continuous_subtype_val).subtype_mk _ }
  intro U hU
  have heU : e ⁻¹' U ∈ 𝓝 (e x) := by
    have hcont : ContinuousAt e (e x) := e.continuous.continuousAt
    have heex : e (e x) = x := e.left_inv x
    rw [← heex] at hU
    exact hcont hU
  obtain ⟨W, hWU, hWopen, hWx, hWconn⟩ := hconj (e ⁻¹' U) heU
  refine ⟨e '' W, ?_, e.isOpenMap W hWopen, ?_, hWconn.image e e.continuous.continuousOn⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := hWU hw
    exact h1
  · refine ⟨e x, hWx, e.left_inv x⟩

/-- Upper half-plane left sector (`0 < im`, `re ≤ 0`): local connectivity of the Mandelbrot set at
frontier parameters in the upper-left quadrant. -/
def H1 : Prop :=
  IsCompact mandelbrot →
  ∀ x : ↥mandelbrot, x.1 ∈ frontier mandelbrot →
    1 / 4 ≤ ‖x.1‖ → ‖x.1‖ ≤ 2 → 0 < (x.1).im → (x.1).re ≤ 0 →
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

/-- Upper half-plane right sector (`0 < im`, `0 < re`): local connectivity of the Mandelbrot set at
frontier parameters in the upper-right quadrant. -/
def H2 : Prop :=
  IsCompact mandelbrot →
  ∀ x : ↥mandelbrot, x.1 ∈ frontier mandelbrot →
    1 / 4 ≤ ‖x.1‖ → ‖x.1‖ ≤ 2 → 0 < (x.1).im → 0 < (x.1).re →
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

theorem main : H1 → H2 →
    OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1.H2 := by
  intro hLeft hRight hcomp x hfr hge hle him
  rcases lt_or_gt_of_ne him with hneg | hpos
  · apply conj_local_conn_transfer
    let y : ↥mandelbrot := ⟨starRingEnd ℂ x.1, conj_mem_mandelbrot x.2⟩
    have hyfr : y.1 ∈ frontier mandelbrot := conj_mem_frontier_mandelbrot hfr
    have hyge : 1 / 4 ≤ ‖y.1‖ := by simpa [y] using hge
    have hyle : ‖y.1‖ ≤ 2 := by simpa [y] using hle
    have hyim : 0 < y.1.im := by
      change 0 < (starRingEnd ℂ x.1).im
      rw [Complex.conj_im]
      linarith
    by_cases hre : y.1.re ≤ 0
    · exact hLeft hcomp y hyfr hyge hyle hyim hre
    · exact hRight hcomp y hyfr hyge hyle hyim (lt_of_not_ge hre)
  · by_cases hre : x.1.re ≤ 0
    · exact hLeft hcomp x hfr hge hle hpos hre
    · exact hRight hcomp x hfr hge hle hpos (lt_of_not_ge hre)

end OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1_H2_R1
