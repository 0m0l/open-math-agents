import OMAStatements.S_mo_224579
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open OMA.S_mo_224579
open scoped ContDiff

namespace OMA.Disproof_mo_224579

private def X (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1, x 0, 0]

private def Y (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 0 * x 2, -x 1 * x 2, x 0 ^ 2 + x 1 ^ 2]

private lemma X_contDiff : ContDiff ℝ ∞ X := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_const

private lemma Y_contDiff : ContDiff ℝ ∞ Y := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact ((contDiff_apply ℝ ℝ 0).neg).mul (contDiff_apply ℝ ℝ 2)
  · exact ((contDiff_apply ℝ ℝ 1).neg).mul (contDiff_apply ℝ ℝ 2)
  · exact ((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)

private lemma X_tangent : IsTangentToSphere X := by
  intro x _
  unfold dot3 X
  simp
  ring

private lemma Y_tangent : IsTangentToSphere Y := by
  intro x _
  unfold dot3 Y
  simp
  ring

private lemma X_zero_iff_Y_zero : ∀ x ∈ sphere2, X x = 0 ↔ Y x = 0 := by
  intro x _
  constructor
  · intro hX
    have h0 : -x 1 = 0 := by simpa [X] using congr_fun hX 0
    have h1 : x 0 = 0 := by simpa [X] using congr_fun hX 1
    have hx1 : x 1 = 0 := by linarith
    ext i
    fin_cases i <;> simp [Y, h1, hx1]
  · intro hY
    have h2 : x 0 ^ 2 + x 1 ^ 2 = 0 := by simpa [Y] using congr_fun hY 2
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [X, hx0, hx1]

private def p : Fin 3 → ℝ := ![0, 0, 1]

private lemma p_mem_sphere2 : p ∈ sphere2 := by
  unfold sphere2 dot3 p
  simp

private lemma X_p : X p = 0 := by
  ext i
  fin_cases i <;> simp [X, p]

private lemma Y_p : Y p = 0 := by
  ext i
  fin_cases i <;> simp [Y, p]

private def E1 : Fin 3 → ℝ := ![1, 0, 0]
private def E2 : Fin 3 → ℝ := ![0, 1, 0]

private def e1 : ℝ × ℝ := (1, 0)
private def e2 : ℝ × ℝ := (0, 1)

private noncomputable def φ (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![q.1, q.2, Real.sqrt (1 - q.1 ^ 2 - q.2 ^ 2)]

private def B : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}

private lemma B_isOpen : IsOpen B :=
  isOpen_lt (Continuous.add (continuous_fst.pow 2) (continuous_snd.pow 2)) continuous_const

private lemma zero_mem_B : (0, 0) ∈ B := by
  simp [B]

private lemma φ_mem_sphere2 {q : ℝ × ℝ} (hq : q ∈ B) : φ q ∈ sphere2 := by
  have hpos : 0 ≤ 1 - q.1 ^ 2 - q.2 ^ 2 := by
    change q.1 ^ 2 + q.2 ^ 2 < 1 at hq
    linarith
  unfold sphere2 dot3 φ
  simp [Real.mul_self_sqrt hpos]
  ring

private lemma φ_zero : φ (0, 0) = p := by
  ext i
  fin_cases i <;> simp [φ, p]

private lemma φ_contDiffAt {q : ℝ × ℝ} (hq : q ∈ B) : ContDiffAt ℝ ∞ φ q := by
  have hne : 1 - q.1 ^ 2 - q.2 ^ 2 ≠ 0 := by
    change q.1 ^ 2 + q.2 ^ 2 < 1 at hq
    linarith
  have h_inner : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - q.1 ^ 2 - q.2 ^ 2) q :=
    ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sub (contDiffAt_snd.pow 2))
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> dsimp
  · exact contDiffAt_fst
  · exact contDiffAt_snd
  · exact h_inner.sqrt hne

private lemma φ_hasFDerivAt_zero :
    HasFDerivAt φ
      (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,
        ContinuousLinearMap.snd ℝ ℝ ℝ, 0])
      (0, 0) := by
  have hc := hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) ((0 : ℝ), (0 : ℝ))
  have hf1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
  have hg1 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
  have h1 := (hc.sub (hf1.mul hf1)).sub (hg1.mul hg1)
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt 1))
      ((((fun _ : ℝ × ℝ => (1 : ℝ)) - (Prod.fst : ℝ × ℝ → ℝ) * Prod.fst) -
        (Prod.snd : ℝ × ℝ → ℝ) * Prod.snd : ℝ × ℝ → ℝ) ((0 : ℝ), (0 : ℝ))) := by
    simpa using Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)
  have hsqrt := hs.comp_hasFDerivAt ((0 : ℝ), (0 : ℝ)) h1
  refine hasFDerivAt_pi.mpr fun i => ?_
  fin_cases i <;> dsimp
  · simpa [φ] using hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
  · simpa [φ] using hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
  · rw [hasFDerivAt_iff_tendsto]
    simpa [φ, sq] using hasFDerivAt_iff_tendsto.mp hsqrt

private lemma fderiv_φ_zero_e1 : fderiv ℝ φ (0, 0) e1 = E1 := by
  rw [φ_hasFDerivAt_zero.fderiv]
  ext i
  fin_cases i <;> simp [e1, E1]

private lemma fderiv_φ_zero_e2 : fderiv ℝ φ (0, 0) e2 = E2 := by
  rw [φ_hasFDerivAt_zero.fderiv]
  ext i
  fin_cases i <;> simp [e2, E2]

private lemma fderiv_dot3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Fin 3 → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => dot3 (f y) (g y)) x v =
      dot3 (f x) (fderiv ℝ g x v) + dot3 (fderiv ℝ f x v) (g x) := by
  let pr (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun y => f y i * g y i)
        (f x i • ((pr i).comp (fderiv ℝ g x)) + g x i • ((pr i).comp (fderiv ℝ f x))) x := by
    intro i
    have hfi : HasFDerivAt (fun y => f y i) ((pr i).comp (fderiv ℝ f x)) x :=
      (pr i).hasFDerivAt.comp x hf.hasFDerivAt
    have hgi : HasFDerivAt (fun y => g y i) ((pr i).comp (fderiv ℝ g x)) x :=
      (pr i).hasFDerivAt.comp x hg.hasFDerivAt
    exact hfi.mul hgi
  have hdot : HasFDerivAt (fun y => dot3 (f y) (g y))
      ((f x 0 • ((pr 0).comp (fderiv ℝ g x)) + g x 0 • ((pr 0).comp (fderiv ℝ f x))) +
       (f x 1 • ((pr 1).comp (fderiv ℝ g x)) + g x 1 • ((pr 1).comp (fderiv ℝ f x))) +
       (f x 2 • ((pr 2).comp (fderiv ℝ g x)) + g x 2 • ((pr 2).comp (fderiv ℝ f x)))) x :=
    ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  rw [hdot.fderiv]
  unfold dot3
  simp [pr]
  ring

private lemma dot3_φ_fderiv {q : ℝ × ℝ} (hq : q ∈ B) (w : ℝ × ℝ) :
    dot3 (φ q) (fderiv ℝ φ q w) = 0 := by
  have hφ_diff : DifferentiableAt ℝ φ q :=
    (φ_contDiffAt hq).differentiableAt (by simp)
  have h_eq : (fun y : ℝ × ℝ => dot3 (φ y) (φ y)) =ᶠ[nhds q] fun _ => (1 : ℝ) := by
    filter_upwards [B_isOpen.mem_nhds hq] with y hy
    exact φ_mem_sphere2 hy
  have h_deriv_zero : fderiv ℝ (fun y : ℝ × ℝ => dot3 (φ y) (φ y)) q w = 0 := by
    rw [h_eq.fderiv_eq, (hasFDerivAt_const (1 : ℝ) q).fderiv]
    simp
  have h_deriv := fderiv_dot3 hφ_diff hφ_diff w
  rw [h_deriv_zero] at h_deriv
  have h_comm : dot3 (fderiv ℝ φ q w) (φ q) = dot3 (φ q) (fderiv ℝ φ q w) := by
    unfold dot3
    ring
  linarith

private lemma X_hasFDerivAt_p :
    HasFDerivAt X
      (ContinuousLinearMap.pi
        ![-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1),
           ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0,
           0]) p := by
  let pr (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  refine hasFDerivAt_pi.mpr fun i => ?_
  fin_cases i <;> dsimp
  · have hfun : (fun x : Fin 3 → ℝ => X x 0) = -⇑(pr 1) := by
      ext x
      simp [X, pr]
    rw [hfun]
    exact (pr 1).hasFDerivAt.neg (x := p)
  · have hfun : (fun x : Fin 3 → ℝ => X x 1) = ⇑(pr 0) := by
      ext x
      simp [X, pr]
    rw [hfun]
    exact (pr 0).hasFDerivAt (x := p)
  · have hfun : (fun x : Fin 3 → ℝ => X x 2) = fun _ => (0 : ℝ) := by
      ext x
      simp [X]
    rw [hfun]
    exact hasFDerivAt_const (0 : ℝ) p

private lemma X_fderiv_p_E1 : fderiv ℝ X p E1 = E2 := by
  rw [X_hasFDerivAt_p.fderiv]
  ext i
  fin_cases i <;> simp [E1, E2]

private lemma X_fderiv_p_E2 : fderiv ℝ X p E2 = -E1 := by
  rw [X_hasFDerivAt_p.fderiv]
  ext i
  fin_cases i <;> simp [E1, E2]

private lemma Y_hasFDerivAt_p :
    HasFDerivAt Y
      (ContinuousLinearMap.pi
        ![-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0),
          -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1),
           0]) p := by
  let pr (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  refine hasFDerivAt_pi.mpr fun i => ?_
  fin_cases i <;> dsimp
  · have h := ((pr 0).hasFDerivAt.neg).mul (pr 2).hasFDerivAt (x := p)
    have hfun : (fun x : Fin 3 → ℝ => Y x 0) = (-⇑(pr 0) * ⇑(pr 2)) := by
      ext x
      simp [Y, pr]
    have hL : (-pr 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) = ((-⇑(pr 0)) p • pr 2 + (pr 2) p • -pr 0) := by
      ext v
      simp [pr, p]
    rw [hfun, hL]
    exact h
  · have h := ((pr 1).hasFDerivAt.neg).mul (pr 2).hasFDerivAt (x := p)
    have hfun : (fun x : Fin 3 → ℝ => Y x 1) = (-⇑(pr 1) * ⇑(pr 2)) := by
      ext x
      simp [Y, pr]
    have hL : (-pr 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) = ((-⇑(pr 1)) p • pr 2 + (pr 2) p • -pr 1) := by
      ext v
      simp [pr, p]
    rw [hfun, hL]
    exact h
  · have h := ((pr 0).hasFDerivAt.pow 2).add ((pr 1).hasFDerivAt.pow 2) (x := p)
    have hfun : (fun x : Fin 3 → ℝ => Y x 2) =
        (fun x => (pr 0) x ^ 2) + fun x => (pr 1) x ^ 2 := by
      ext x
      simp [Y, pr]
    have hL : (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) =
        (2 • (pr 0) p ^ (2 - 1)) • pr 0 + (2 • (pr 1) p ^ (2 - 1)) • pr 1 := by
      ext v
      simp [pr, p]
    rw [hfun, hL]
    exact h

private lemma Y_fderiv_p_E1 : fderiv ℝ Y p E1 = -E1 := by
  rw [Y_hasFDerivAt_p.fderiv]
  ext i
  fin_cases i <;> simp [E1]

private lemma Y_fderiv_p_E2 : fderiv ℝ Y p E2 = -E2 := by
  rw [Y_hasFDerivAt_p.fderiv]
  ext i
  fin_cases i <;> simp [E2]

end OMA.Disproof_mo_224579

open OMA.Disproof_mo_224579

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224579.main) := by
  intro h
  rcases h X Y X_contDiff Y_contDiff X_tangent Y_tangent X_zero_iff_Y_zero with
    ⟨U, ψ, N, hEmb, hXY⟩
  rcases hEmb with ⟨hU_open, hS_sub_U, hψ_smooth, hN_smooth, _, hψ_imm, _, hN_orth⟩
  let g : ℝ × ℝ → Fin 3 → ℝ := ψ ∘ φ
  let n : ℝ × ℝ → Fin 3 → ℝ := N ∘ φ
  have hp_U : p ∈ U := hS_sub_U p_mem_sphere2
  have hψ_at : ContDiffAt ℝ ∞ ψ p := hψ_smooth.contDiffAt (hU_open.mem_nhds hp_U)
  have hN_at : ContDiffAt ℝ ∞ N p := hN_smooth.contDiffAt (hU_open.mem_nhds hp_U)
  have hφ_at : ContDiffAt ℝ ∞ φ (0, 0) := φ_contDiffAt zero_mem_B
  have hψ_at' : ContDiffAt ℝ ∞ ψ (φ (0, 0)) := by rwa [φ_zero]
  have hN_at' : ContDiffAt ℝ ∞ N (φ (0, 0)) := by rwa [φ_zero]
  have hg_at : ContDiffAt ℝ ∞ g (0, 0) := hψ_at'.comp (0, 0) hφ_at
  have hn_at : ContDiffAt ℝ ∞ n (0, 0) := hN_at'.comp (0, 0) hφ_at
  have hψ_diff_p : DifferentiableAt ℝ ψ p := hψ_at.differentiableAt (by simp)
  have hN_diff_p : DifferentiableAt ℝ N p := hN_at.differentiableAt (by simp)
  have hφ_diff_0 : DifferentiableAt ℝ φ (0, 0) := hφ_at.differentiableAt (by simp)
  have hg_orth_near : ∀ w : ℝ × ℝ,
      (fun q => dot3 (n q) (fderiv ℝ g q w)) =ᶠ[nhds (0, 0)] fun _ => (0 : ℝ) := by
    intro w
    have hV : B ∩ φ ⁻¹' U ∈ nhds (0, 0) :=
      Filter.inter_mem (B_isOpen.mem_nhds zero_mem_B)
        (hφ_at.continuousAt.preimage_mem_nhds (by simpa [φ_zero] using hU_open.mem_nhds hp_U))
    filter_upwards [hV] with q hq
    have hψ_q : DifferentiableAt ℝ ψ (φ q) :=
      (hψ_smooth.contDiffAt (hU_open.mem_nhds hq.2)).differentiableAt (by simp)
    have hφ_q : DifferentiableAt ℝ φ q := (φ_contDiffAt hq.1).differentiableAt (by simp)
    have hcomp : fderiv ℝ g q w = fderiv ℝ ψ (φ q) (fderiv ℝ φ q w) := by
      change fderiv ℝ (ψ ∘ φ) q w = _
      rw [fderiv_comp q hψ_q hφ_q]
      rfl
    rw [hcomp]
    exact hN_orth (φ q) (φ_mem_sphere2 hq.1) (fderiv ℝ φ q w) (dot3_φ_fderiv hq.1 w)
  have hg_fderiv_at : ContDiffAt ℝ 1 (fderiv ℝ g) (0, 0) :=
    hg_at.fderiv_right (by norm_cast)
  have hg_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) (0, 0) :=
    hg_fderiv_at.differentiableAt (by simp)
  have hn_diff : DifferentiableAt ℝ n (0, 0) := hn_at.differentiableAt (by simp)
  have h_weingarten_eq : ∀ v w : ℝ × ℝ,
      dot3 (n (0, 0)) (fderiv ℝ (fderiv ℝ g) (0, 0) v w) +
      dot3 (fderiv ℝ n (0, 0) v) (fderiv ℝ g (0, 0) w) = 0 := by
    intro v w
    have hgw : HasFDerivAt (fun q => fderiv ℝ g q w)
        ((fderiv ℝ (fderiv ℝ g) (0, 0)).flip w) (0, 0) := by
      have h := hg_fderiv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w (0, 0))
      simpa using h
    have h0 : fderiv ℝ (fun q => dot3 (n q) (fderiv ℝ g q w)) (0, 0) v = 0 := by
      rw [(hg_orth_near w).fderiv_eq, (hasFDerivAt_const (0 : ℝ) (0, 0)).fderiv]
      simp
    have h1 := fderiv_dot3 hn_diff hgw.differentiableAt v
    rw [hgw.fderiv] at h1
    simp only [ContinuousLinearMap.flip_apply] at h1
    linarith
  have h_symm : IsSymmSndFDerivAt ℝ g (0, 0) :=
    hg_at.isSymmSndFDerivAt (by simp; norm_cast)
  have h_weingarten :
      dot3 (fderiv ℝ n (0, 0) e1) (fderiv ℝ g (0, 0) e2) =
      dot3 (fderiv ℝ n (0, 0) e2) (fderiv ℝ g (0, 0) e1) := by
    have h12 := h_weingarten_eq e1 e2
    have h21 := h_weingarten_eq e2 e1
    rw [h_symm.eq e1 e2] at h12
    linarith
  have h_chain_n1 : fderiv ℝ n (0, 0) e1 = fderiv ℝ N p E1 := by
    change fderiv ℝ (N ∘ φ) (0, 0) e1 = _
    rw [fderiv_comp (0, 0) (by rwa [φ_zero]) hφ_diff_0]
    simp [φ_zero, fderiv_φ_zero_e1]
  have h_chain_n2 : fderiv ℝ n (0, 0) e2 = fderiv ℝ N p E2 := by
    change fderiv ℝ (N ∘ φ) (0, 0) e2 = _
    rw [fderiv_comp (0, 0) (by rwa [φ_zero]) hφ_diff_0]
    simp [φ_zero, fderiv_φ_zero_e2]
  have h_chain_g1 : fderiv ℝ g (0, 0) e1 = fderiv ℝ ψ p E1 := by
    change fderiv ℝ (ψ ∘ φ) (0, 0) e1 = _
    rw [fderiv_comp (0, 0) (by rwa [φ_zero]) hφ_diff_0]
    simp [φ_zero, fderiv_φ_zero_e1]
  have h_chain_g2 : fderiv ℝ g (0, 0) e2 = fderiv ℝ ψ p E2 := by
    change fderiv ℝ (ψ ∘ φ) (0, 0) e2 = _
    rw [fderiv_comp (0, 0) (by rwa [φ_zero]) hφ_diff_0]
    simp [φ_zero, fderiv_φ_zero_e2]
  rw [h_chain_n1, h_chain_n2, h_chain_g1, h_chain_g2] at h_weingarten
  have h_eq_near : (fun q => fderiv ℝ N (φ q) (X (φ q))) =ᶠ[nhds (0, 0)]
      fun q => fderiv ℝ ψ (φ q) (Y (φ q)) := by
    filter_upwards [B_isOpen.mem_nhds zero_mem_B] with q hq
    exact hXY (φ q) (φ_mem_sphere2 hq)
  have hN_fderiv_at : ContDiffAt ℝ 1 (fderiv ℝ N) (φ (0, 0)) :=
    hN_at'.fderiv_right (by norm_cast)
  have hψ_fderiv_at : ContDiffAt ℝ 1 (fderiv ℝ ψ) (φ (0, 0)) :=
    hψ_at'.fderiv_right (by norm_cast)
  have h_fderiv_N_diff : DifferentiableAt ℝ (fun q => fderiv ℝ N (φ q)) (0, 0) :=
    (hN_fderiv_at.differentiableAt (by simp)).comp (0, 0) hφ_diff_0
  have h_fderiv_ψ_diff : DifferentiableAt ℝ (fun q => fderiv ℝ ψ (φ q)) (0, 0) :=
    (hψ_fderiv_at.differentiableAt (by simp)).comp (0, 0) hφ_diff_0
  have hX_diff_p : DifferentiableAt ℝ X (φ (0, 0)) :=
    X_contDiff.contDiffAt.differentiableAt (by simp)
  have hY_diff_p : DifferentiableAt ℝ Y (φ (0, 0)) :=
    Y_contDiff.contDiffAt.differentiableAt (by simp)
  have hX_comp_diff : DifferentiableAt ℝ (X ∘ φ) (0, 0) :=
    hX_diff_p.comp (0, 0) hφ_diff_0
  have hY_comp_diff : DifferentiableAt ℝ (Y ∘ φ) (0, 0) :=
    hY_diff_p.comp (0, 0) hφ_diff_0
  have h_lhs : HasFDerivAt (fun q => fderiv ℝ N (φ q) (X (φ q)))
      ((fderiv ℝ N p).comp (fderiv ℝ (X ∘ φ) (0, 0))) (0, 0) := by
    have h := h_fderiv_N_diff.hasFDerivAt.clm_apply hX_comp_diff.hasFDerivAt
    simpa [φ_zero, X_p] using h
  have h_rhs : HasFDerivAt (fun q => fderiv ℝ ψ (φ q) (Y (φ q)))
      ((fderiv ℝ ψ p).comp (fderiv ℝ (Y ∘ φ) (0, 0))) (0, 0) := by
    have h := h_fderiv_ψ_diff.hasFDerivAt.clm_apply hY_comp_diff.hasFDerivAt
    simpa [φ_zero, Y_p] using h
  have h_lin : ∀ w : ℝ × ℝ,
      fderiv ℝ N p (fderiv ℝ (X ∘ φ) (0, 0) w) =
      fderiv ℝ ψ p (fderiv ℝ (Y ∘ φ) (0, 0) w) := by
    intro w
    have h_eq_fderiv :
        fderiv ℝ (fun q => fderiv ℝ N (φ q) (X (φ q))) (0, 0) =
        fderiv ℝ (fun q => fderiv ℝ ψ (φ q) (Y (φ q))) (0, 0) := h_eq_near.fderiv_eq
    rw [h_lhs.fderiv, h_rhs.fderiv] at h_eq_fderiv
    exact congr_arg (fun L => L w) h_eq_fderiv
  have h_Xφ_e1 : fderiv ℝ (X ∘ φ) (0, 0) e1 = E2 := by
    rw [fderiv_comp (0, 0) hX_diff_p hφ_diff_0]
    simp [φ_zero, fderiv_φ_zero_e1, X_fderiv_p_E1]
  have h_Xφ_e2 : fderiv ℝ (X ∘ φ) (0, 0) e2 = -E1 := by
    rw [fderiv_comp (0, 0) hX_diff_p hφ_diff_0]
    simp [φ_zero, fderiv_φ_zero_e2, X_fderiv_p_E2]
  have h_Yφ_e1 : fderiv ℝ (Y ∘ φ) (0, 0) e1 = -E1 := by
    rw [fderiv_comp (0, 0) hY_diff_p hφ_diff_0]
    simp [φ_zero, fderiv_φ_zero_e1, Y_fderiv_p_E1]
  have h_Yφ_e2 : fderiv ℝ (Y ∘ φ) (0, 0) e2 = -E2 := by
    rw [fderiv_comp (0, 0) hY_diff_p hφ_diff_0]
    simp [φ_zero, fderiv_φ_zero_e2, Y_fderiv_p_E2]
  have hN_E2 : fderiv ℝ N p E2 = -(fderiv ℝ ψ p E1) := by
    have h1 := h_lin e1
    rw [h_Xφ_e1, h_Yφ_e1, map_neg] at h1
    exact h1
  have hN_E1 : fderiv ℝ N p E1 = fderiv ℝ ψ p E2 := by
    have h2 := h_lin e2
    rw [h_Xφ_e2, h_Yφ_e2, map_neg, map_neg] at h2
    exact neg_inj.mp h2
  rw [hN_E1, hN_E2] at h_weingarten
  have h_sum_zero : dot3 (fderiv ℝ ψ p E2) (fderiv ℝ ψ p E2) +
      dot3 (fderiv ℝ ψ p E1) (fderiv ℝ ψ p E1) = 0 := by
    unfold dot3 at h_weingarten ⊢
    simp only [Pi.neg_apply] at h_weingarten
    linarith
  have h_ψE1_zero : fderiv ℝ ψ p E1 = 0 := by
    unfold dot3 at h_sum_zero
    ext i
    fin_cases i <;> simp <;> nlinarith
  have h_dot_p_E1 : dot3 p E1 = 0 := by
    unfold dot3 p E1
    simp
  have hE1_zero : E1 = 0 := hψ_imm p p_mem_sphere2 E1 h_dot_p_E1 h_ψE1_zero
  have h10 : E1 0 = 0 := congr_fun hE1_zero 0
  simp [E1] at h10
