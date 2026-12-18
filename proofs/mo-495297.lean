import OMAStatements.S_mo_495297
import Mathlib

open Polynomial Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297.main) := by
  intro H
  have hpc : OMA.S_mo_495297.pc (X ^ 2 : ℚ[X]) = X ^ 2 := by
    simp [OMA.S_mo_495297.pc]
  have hb : (1 : ℂ) ∉ OMA.S_mo_495297.critVal (X ^ 2 : ℚ[X]) := by
    rintro ⟨z, hz, hz1⟩
    rw [hpc] at hz hz1
    simp at hz hz1
    rw [hz] at hz1
    norm_num at hz1
  have hsq : ∀ w : ℂ, (OMA.S_mo_495297.pc (X ^ 2 : ℚ[X])).eval w = w ^ 2 := by
    intro w; rw [hpc]; simp
  obtain ⟨e⟩ := H (X ^ 2) (by simp) 1 hb
  have hmem : ∀ z : OMA.S_mo_495297.Fiber (X ^ 2 : ℚ[X]) 1,
      (OMA.S_mo_495297.pc (X ^ 2 : ℚ[X])).eval (-z.1) = 1 := by
    intro z
    have := z.2
    rw [hsq] at this ⊢
    simpa using this
  let σ : Equiv.Perm (OMA.S_mo_495297.Fiber (X ^ 2 : ℚ[X]) 1) :=
    { toFun := fun z => ⟨-z.1, hmem z⟩
      invFun := fun z => ⟨-z.1, hmem z⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have hσ : OMA.S_mo_495297.IsMonodromy (X ^ 2 : ℚ[X]) 1 σ := by
    let γ : Path (1 : ℂ) 1 :=
      { toFun := fun t => Complex.exp (2 * Real.pi * I * ((t : ℝ) : ℂ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [Complex.exp_two_pi_mul_I] }
    refine ⟨γ, ?_, ?_⟩
    · rintro t ⟨z, hz, hz1⟩
      rw [hpc] at hz hz1
      simp at hz
      rw [hz] at hz1
      simp at hz1
      exact Complex.exp_ne_zero (2 * Real.pi * I * ((t : ℝ) : ℂ)) hz1.symm
    · intro z
      refine ⟨{ toFun := fun t => z.1 * Complex.exp (Real.pi * I * ((t : ℝ) : ℂ))
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp [σ, Complex.exp_pi_mul_I] }, ?_⟩
      intro t
      have hz := z.2
      rw [hsq] at hz ⊢
      simp only [Path.coe_mk_mk, γ]
      rw [mul_pow, hz, one_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
  have hmono : σ ∈ OMA.S_mo_495297.monodromyGroup (X ^ 2 : ℚ[X]) 1 :=
    Subgroup.subset_closure hσ
  have h1 : (⟨σ, hmono⟩ : OMA.S_mo_495297.monodromyGroup (X ^ 2 : ℚ[X]) 1) = 1 :=
    e.injective (Subsingleton.elim _ _)
  let pt : OMA.S_mo_495297.Fiber (X ^ 2 : ℚ[X]) 1 := ⟨1, by rw [hsq]; norm_num⟩
  have h2 := congrArg (fun s : ↥(OMA.S_mo_495297.monodromyGroup (X ^ 2 : ℚ[X]) 1) =>
    ((s : Equiv.Perm (OMA.S_mo_495297.Fiber (X ^ 2 : ℚ[X]) 1)) pt).1) h1
  simp [σ, pt] at h2
  norm_num at h2
