import OMAStatements.S_mo_442121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442121.main := by
  intro K _ A _ _ _ _
  haveI : IsArtinianRing A := IsArtinianRing.of_finite K A
  haveI : Finite (PrimeSpectrum A) := inferInstance
  let F : (A →ₐ[K] A) → ∀ p : PrimeSpectrum A, (A →ₐ[K] A ⧸ p.asIdeal) :=
    fun φ p => (Ideal.Quotient.mkₐ K p.asIdeal).comp φ
  have hF : Function.Injective F := by
    intro φ ψ h
    ext x
    have hp : ∀ p : PrimeSpectrum A, φ x - ψ x ∈ p.asIdeal := by
      intro p
      have := congrArg (fun f : A →ₐ[K] A ⧸ p.asIdeal => f x) (congrFun h p)
      simp only [F, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
      exact Ideal.Quotient.eq.mp this
    have hn : IsNilpotent (φ x - ψ x) :=
      (nilpotent_iff_mem_prime).mpr (fun J hJ => hp ⟨J, hJ⟩)
    exact sub_eq_zero.mp (IsReduced.eq_zero _ hn)
  haveI : Finite (A →ₐ[K] A) := Finite.of_injective F hF
  infer_instance
