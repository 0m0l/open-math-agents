import OMAStatements.S_mo_176634
import Mathlib
-- Credit: @pankajarm

open MvPolynomial in
theorem OMA.S_mo_176634.dimAux {k : Type} [Field k] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin (n + 1)) k)) (hI : OMA.S_mo_176634.IsHomogIdeal I)
    (hJ : OMA.S_mo_176634.IsHomogIdeal J)
    (t : ℕ) :
    OMA.S_mo_176634.hilbertFn (I ⊓ J) t + OMA.S_mo_176634.hilbertFn (I ⊔ J) t =
      OMA.S_mo_176634.hilbertFn I t + OMA.S_mo_176634.hilbertFn J t := by
  unfold OMA.S_mo_176634.hilbertFn
  set V := homogeneousSubmodule (Fin (n + 1)) k t
  have : Module.Finite k V := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ t)
  set A := (I.restrictScalars k).comap V.subtype
  set B := (J.restrictScalars k).comap V.subtype
  have hinf : ((I ⊓ J).restrictScalars k).comap V.subtype = A ⊓ B := by
    ext x; simp [A, B]
  have hsup : ((I ⊔ J).restrictScalars k).comap V.subtype = A ⊔ B := by
    apply le_antisymm
    · intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.restrictScalars_mem] at hx
      obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 hx
      have hxV : (x : MvPolynomial (Fin (n + 1)) k) ∈ V := x.2
      have hx' : homogeneousComponent t (x : MvPolynomial (Fin (n + 1)) k) = x := by
        rw [homogeneousComponent_of_mem hxV]; simp
      have hiV : homogeneousComponent t i ∈ V := homogeneousComponent_mem t i
      have hjV : homogeneousComponent t j ∈ V := homogeneousComponent_mem t j
      have hsum : x = (⟨_, hiV⟩ : V) + ⟨_, hjV⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_add]
        rw [← map_add, hij, hx']
      rw [hsum]
      apply Submodule.add_mem_sup
      · show homogeneousComponent t i ∈ I
        exact hI i hi t
      · show homogeneousComponent t j ∈ J
        exact hJ j hj t
    · exact sup_le (Submodule.comap_mono (by
        intro x hx; exact Submodule.mem_sup_left hx))
        (Submodule.comap_mono (by intro x hx; exact Submodule.mem_sup_right hx))
  rw [hinf, hsup]
  have h1 := (A ⊓ B).finrank_quotient_add_finrank
  have h2 := (A ⊔ B).finrank_quotient_add_finrank
  have h3 := A.finrank_quotient_add_finrank
  have h4 := B.finrank_quotient_add_finrank
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

theorem OMA.solution : type_of% @OMA.S_mo_176634.main := by
  intro k _ n I J hI hJ
  refine ⟨OMA.S_mo_176634.dimAux I J hI hJ, ?_⟩
  intro P Q R S hP hQ hR hS
  have hev : ∀ᶠ t : ℕ in Filter.atTop, (P + Q).eval (t : ℚ) = (R + S).eval (t : ℚ) := by
    filter_upwards [hP, hQ, hR, hS] with t h1 h2 h3 h4
    simp only [Polynomial.eval_add, h1, h2, h3, h4]
    exact_mod_cast OMA.S_mo_176634.dimAux I J hI hJ t
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + N : ℕ) : ℚ))
  · intro a b h
    simp only [Nat.cast_inj] at h
    omega
  · intro m
    exact hN (m + N) (by omega)
