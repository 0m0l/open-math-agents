import OMAStatements.S_mo_335504
import Mathlib

open scoped Manifold ContDiff InnerProductSpace
open OMA.S_mo_335504

namespace OMA_Helpers
universe u

noncomputable instance instCh : ChartedSpace (Euc 0) PUnit.{u+1} :=
  ChartedSpace.of_discreteTopology

noncomputable def A (s : ℝ) : PreFrame (0 + (1 + 1)) :=
  (0, fun i => if i = 0 then s • EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1)
noncomputable def B (s : ℝ) : PreFrame (0 + (1 + 1)) :=
  (0, fun i => if i = 0 then s • EuclideanSpace.single 1 1 else - EuclideanSpace.single 0 1)

noncomputable def g (s t : ℝ) : PreFrame (0 + (1 + 1)) := Real.cos t • A s + Real.sin t • B s

noncomputable def c (s t : ℝ) : PUnit.{u+1} × PreFrame (0 + (1 + 1)) := (PUnit.unit, g s t)

lemma g_smooth (s : ℝ) : ContDiff ℝ ∞ (g s) := by
  unfold g
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma g_deriv (s : ℝ) : HasDerivAt (g s) (B s) 0 := by
  have h : HasDerivAt (g s) (-Real.sin 0 • A s + Real.cos 0 • B s) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const (A s)).add
      ((Real.hasDerivAt_sin 0).smul_const (B s))
  have e : -Real.sin 0 • A s + Real.cos 0 • B s = B s := by simp
  rwa [e] at h

lemma c_smooth (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (modelB 0 1) ∞ (c.{u} s) :=
  contMDiff_const.prodMk (g_smooth s).contMDiff

lemma phi_smooth : ContMDiff (modelB 0 1) (modelB₁ 0 1) ∞
    (phi₁ : PUnit.{u+1} × PreFrame (0 + (1 + 1)) → _) := by
  have h : ContDiff ℝ ∞ (fun z : PreFrame (0 + (1 + 1)) => z.2 (Fin.natAdd 0 (Fin.last 1))) := by
    fun_prop
  exact contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd)

lemma phi_c (s : ℝ) : phi₁ ∘ c.{u} s = phi₁ ∘ c.{u} 1 := by
  funext t
  have h : (Fin.natAdd 0 (Fin.last 1) : Fin (0 + (1 + 1))) ≠ 0 := by decide
  simp [phi₁, c, g, A, B, h]

lemma c_mem (s : ℝ) (hs : s * s = 1) (t : ℝ) :
    c.{u} s t ∈ adaptedFrames (m := 0) (k := 1) (fun _ : PUnit.{u+1} => 0) := by
  refine ⟨?_, ?_, fun i => i.elim0, fun j => ?_⟩
  · have hcs := Real.sin_sq_add_cos_sq t
    have h2 : s ^ 2 = 1 := by rw [pow_two, hs]
    change Orthonormal ℝ (g s t).2
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply]
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;>
      simp [g, A, B, Fin.sum_univ_two] <;> grind
  · simp [c, g, A, B]
  · unfold normalPlane
    rw [Submodule.mem_orthogonal]
    rintro w ⟨v, hv⟩
    have h0 : v = 0 := Subsingleton.elim (α := Euc 0) _ _
    have hw : w = 0 := by
      rw [← hv, h0]
      exact map_zero _
    rw [hw, inner_zero_left]

noncomputable def X (s : ℝ) : TangentSpace (modelB 0 1) (c.{u} s 0) :=
  mfderiv 𝓘(ℝ, ℝ) (modelB 0 1) (c.{u} s) 0 (1 : ℝ)

lemma omega_c (s : ℝ) : omegaWedge (c.{u} s 0) (fun _ => X.{u} s) = s := by
  have h : mfderiv (modelB 0 1) 𝓘(ℝ, PreFrame (0 + (1 + 1)))
      (Prod.snd : PUnit.{u+1} × PreFrame (0 + (1 + 1)) → _) (c.{u} s 0) (X.{u} s) = B s := by
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := modelB 0 1)
      (I'' := 𝓘(ℝ, PreFrame (0 + (1 + 1)))) (f := c.{u} s) (g := Prod.snd) (0 : ℝ)
      mdifferentiableAt_snd ((c_smooth s).mdifferentiableAt (by simp)) (1 : ℝ)
    refine h1.symm.trans ?_
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, PreFrame (0 + (1 + 1))) (g s) 0 (1 : ℝ) = _
    rw [mfderiv_eq_fderiv]
    exact (g_deriv s).deriv
  refine (Matrix.det_fin_one _).trans ?_
  change inner ℝ ((g s 0).2 1) ((mfderiv (modelB 0 1) 𝓘(ℝ, PreFrame (0 + (1 + 1)))
      (Prod.snd : PUnit.{u+1} × PreFrame (0 + (1 + 1)) → _) (c.{u} s 0) (X.{u} s)).2 0) = s
  refine (congrArg (fun z : PreFrame (0 + (1 + 1)) => inner ℝ ((g s 0).2 1) (z.2 0)) h).trans ?_
  simp [g, A, B, PiLp.inner_apply, Fin.sum_univ_two]

lemma pull_c (σ : FormField (modelB₁ 0 1) (PUnit.{u+1} × Euc (0 + (1 + 1))) 1) (s : ℝ) :
    pullback (modelB 0 1) (modelB₁ 0 1) phi₁ σ (c.{u} s 0) (fun _ => X.{u} s) =
      σ ((phi₁ ∘ c.{u} s) 0)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (modelB₁ 0 1) (phi₁ ∘ c.{u} s) 0 (1 : ℝ)) := by
  have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := modelB 0 1)
      (I'' := modelB₁ 0 1) (f := c.{u} s) (g := phi₁) (0 : ℝ)
      (phi_smooth.mdifferentiableAt (by simp)) ((c_smooth s).mdifferentiableAt (by simp)) (1 : ℝ)
  exact (congrArg (fun z => σ ((phi₁ ∘ c.{u} s) 0) (fun _ => z)) h1).symm

end OMA_Helpers

open OMA_Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335504.main) := by
  intro H
  haveI : IsManifold (𝓡 0) ∞ PUnit := IsManifold.of_discreteTopology _
  obtain ⟨σ, -, -, h⟩ := H 0 1 PUnit (fun _ => 0) contMDiff_const
    (fun p a b _ => Subsingleton.elim (α := Euc 0) a b)
    (Topology.IsEmbedding.of_subsingleton _)
  have key : ∀ s : ℝ, s * s = 1 → s = σ ((phi₁ ∘ c 1) 0)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (modelB₁ 0 1) (phi₁ ∘ c 1) 0 (1 : ℝ)) := by
    intro s hs
    have h1 := h (c s 0) (c_mem s hs 0) (fun _ => X s)
      (fun _ => ⟨c s, c_smooth s, c_mem s hs, rfl⟩)
    rw [omega_c, pull_c, phi_c] at h1
    exact h1
  have a := key 1 (by norm_num)
  have b := key (-1) (by norm_num)
  linarith
