import OMAStatements.S_mo_124897
import Mathlib

open Polynomial OMA.S_mo_124897

theorem OMA.aux124897_iter (n : ℕ) (p : ℂ[X]) :
    derivative^[n + 1] p = 0 ↔ p.natDegree ≤ n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, natDegree_derivative]
    omega

theorem OMA.aux124897_mem (p : ℂ[X]) (i : ℕ) :
    p ∈ filt (Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X]) i ↔ p.natDegree ≤ i := by
  rw [← OMA.aux124897_iter]
  simp only [filt, LinearMap.mem_ker, Module.End.pow_apply]
  have e : ⇑((Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X]) : ℂ[X] →ₗ[ℂ] ℂ[X])
      = (derivative : ℂ[X] → ℂ[X]) := by
    funext q; rfl
  rw [e]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := by
  intro hmain
  let D : Derivation ℂ ℂ[X] ℂ[X] := Polynomial.derivative'
  have hD : IsLocallyNilpotentDer D := by
    intro f
    refine ⟨f.natDegree + 1, ?_⟩
    exact (OMA.aux124897_iter f.natDegree f).2 le_rfl
  let S : ℕ → Submodule ℂ ℂ[X] := fun i => filt D (2 * (i / 2))
  have hS : IsGradedSubalgebra D S := by
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · cases i with
      | zero => exact bot_le
      | succ i =>
        intro p hp
        simp only [filtPrev] at hp
        show p ∈ filt D _
        rw [OMA.aux124897_mem] at hp ⊢
        omega
    · intro p hp
      rw [OMA.aux124897_mem] at hp ⊢
      omega
    · show (1 : ℂ[X]) ∈ filt D _
      rw [OMA.aux124897_mem]
      simp
    · intro i j a b ha hb
      show _ ∈ filt D _
      change a ∈ filt D _ at ha
      change b ∈ filt D _ at hb
      rw [OMA.aux124897_mem] at ha hb ⊢
      have := natDegree_mul_le (p := a) (q := b)
      omega
  obtain ⟨B, hBinv, hB⟩ := hmain ℂ[X] D hD S hS
  have hX : (X ^ 2 : ℂ[X]) ∈ S 2 := by
    show _ ∈ filt D _
    rw [OMA.aux124897_mem]
    simp
  rw [← hB 2] at hX
  obtain ⟨b, hb, q, hq, hbq⟩ := Submodule.mem_sup.1 hX
  obtain ⟨hbB, hb2⟩ := Submodule.mem_inf.1 hb
  change q ∈ filt D 1 at hq
  rw [OMA.aux124897_mem] at hb2 hq
  have hDb : D b ∈ S 1 := by
    rw [← hB 1]
    refine Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hBinv b hbB, ?_⟩)
    rw [OMA.aux124897_mem]
    have := natDegree_derivative_le b
    show (derivative b).natDegree ≤ 1
    omega
  change D b ∈ filt D 0 at hDb
  rw [OMA.aux124897_mem] at hDb
  have h1 : (D b).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hb' : b = X ^ 2 - q := by rw [← hbq]; ring
  have hq2 : q.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  change (derivative b).coeff 1 = 0 at h1
  rw [coeff_derivative, hb', coeff_sub, hq2, coeff_X_pow] at h1
  norm_num at h1
