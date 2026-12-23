import OMAStatements.S_mo_278501
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OMA.Mo278501

open OMA.S_mo_278501

private lemma exp_mul_deriv (a t : ℝ) :
    HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  simpa [mul_comm] using h.exp

private lemma cohom_flow {C0 C1 C2 H1 : Type}
    [NormedAddCommGroup C0] [NormedSpace ℝ C0]
    [NormedAddCommGroup C1] [NormedSpace ℝ C1]
    [NormedAddCommGroup C2] [NormedSpace ℝ C2]
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    (D : DeRhamOneComplex C0 C1 C2 H1) (lam : ℝ) (α : ℝ → C1)
    (hMCF : IsKahlerEinsteinMCF D lam α) :
    (∀ t : ℝ, HasDerivAt (fun s => D.cohom (α s)) (lam • D.cohom (α t)) t) ∧
    (∀ t : ℝ, D.cohom (α t) = Real.exp (lam * t) • D.cohom (α 0)) ∧
    (IsHamiltonianFlow D α ↔ D.cohom (α 0) = 0) ∧
    (IsHamiltonianFlow D α ↔ IsExact D (α 0)) := by
  have hd0 (f : C0) : D.cohom (D.d0 f) = 0 :=
    (D.cohom_eq_zero_iff (D.d0 f) (D.d1_comp_d0 f)).2 ⟨f, rfl⟩
  have hu (t : ℝ) :
      HasDerivAt (fun s => D.cohom (α s)) (lam • D.cohom (α t)) t := by
    change HasDerivAt (D.cohom ∘ α) (lam • D.cohom (α t)) t
    simpa [hd0] using D.cohom.hasFDerivAt.comp_hasDerivAt t (hMCF.2 t)
  let v : ℝ → H1 := fun s => Real.exp (-lam * s) • D.cohom (α s)
  have hv (s : ℝ) : HasDerivAt v 0 s := by
    apply ((exp_mul_deriv (-lam) s).smul (hu s)).congr_deriv
    rw [smul_smul, ← add_smul]
    have h : Real.exp (-lam * s) * lam + -lam * Real.exp (-lam * s) = 0 := by
      ring
    rw [h, zero_smul]
  have hscale (t : ℝ) : D.cohom (α t) = Real.exp (lam * t) • D.cohom (α 0) := by
    have hc : v t = v 0 :=
      is_const_of_deriv_eq_zero
        (fun s => (hv s).differentiableAt) (fun s => (hv s).deriv) t 0
    have ht : Real.exp (-lam * t) • D.cohom (α t) = D.cohom (α 0) := by
      simpa [v] using hc
    calc
      D.cohom (α t) =
          (Real.exp (lam * t) * Real.exp (-lam * t)) • D.cohom (α t) := by
        rw [← Real.exp_add]
        simp
      _ = Real.exp (lam * t) • (Real.exp (-lam * t) • D.cohom (α t)) := by
        rw [smul_smul]
      _ = Real.exp (lam * t) • D.cohom (α 0) := by rw [ht]
  have hexact (t : ℝ) : D.cohom (α t) = 0 ↔ IsExact D (α t) :=
    D.cohom_eq_zero_iff (α t) (hMCF.1 t)
  have hham : IsHamiltonianFlow D α ↔ D.cohom (α 0) = 0 := by
    constructor
    · intro h
      exact (hexact 0).2 (h 0)
    · intro h t
      apply (hexact t).1
      rw [hscale t, h, smul_zero]
  exact ⟨hu, hscale, hham, hham.trans (hexact 0)⟩

private noncomputable def torusModel : DeRhamOneComplex ℝ (ℝ × ℝ × ℝ) ℝ (ℝ × ℝ) where
  d0 := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)
  d1 := 0
  dStar := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  d1_comp_d0 _ := rfl
  cohom := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  cohom_eq_zero_iff α _ := by
    rcases α with ⟨x, y, z⟩
    change (y, z) = 0 ↔ ∃ f : ℝ, (x, y, z) = (f, 0)
    constructor
    · intro h
      exact ⟨x, congrArg (Prod.mk x) h⟩
    · rintro ⟨f, hf⟩
      exact congrArg Prod.snd hf

end OMA.Mo278501

open OMA.S_mo_278501 in
theorem OMA.solution : type_of% @OMA.S_mo_278501.main := by
  open OMA.Mo278501 in
  refine ⟨fun D lam α hMCF => cohom_flow D lam α hMCF, torusModel, ?_⟩
  intro lam
  constructor
  · refine ⟨fun t => (Real.exp ((lam - 1) * t), 0, 0), ?_, ?_, ?_⟩
    · refine ⟨fun _ => rfl, fun t => ?_⟩
      have hzero := hasDerivAt_const t (0 : ℝ × ℝ)
      apply (HasDerivAt.prodMk (exp_mul_deriv (lam - 1) t) hzero).congr_deriv
      ext <;> simp [torusModel] <;> ring
    · intro t
      exact ⟨Real.exp ((lam - 1) * t), rfl⟩
    · simp
  · refine ⟨fun t => (0, Real.exp (lam * t), 0), ?_, ?_, ?_⟩
    · refine ⟨fun _ => rfl, fun t => ?_⟩
      have hzero := hasDerivAt_const t (0 : ℝ)
      apply (HasDerivAt.prodMk hzero (HasDerivAt.prodMk (exp_mul_deriv lam t) hzero)).congr_deriv
      ext <;> simp [torusModel]
    · simp [torusModel]
    · intro t ⟨f, hf⟩
      exact Real.exp_ne_zero (lam * t) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hf)
