import OMAStatements.S_mo_180010
import Mathlib

open MvPolynomial OMA.S_mo_180010 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180010.main) := by
  intro H
  let f : Fin 1 → MvPolynomial (Fin 1) ℂ := fun _ => (X 0 - C 1) ^ 2
  let I : Ideal (MvPolynomial (Fin 1) ℂ) := Ideal.span (Set.range f)
  let pt : Fin 1 → ℂ := fun _ => 1
  have hZ : zeroLocus ℂ I = {pt} := by
    ext x
    simp only [I, zeroLocus_span, Set.mem_setOf_eq, Set.forall_mem_range, f,
      Set.mem_singleton_iff]
    constructor
    · intro hx
      have := hx 0
      simp only [map_pow, map_sub, aeval_X, map_one, aeval_C, algebraMap_eq,
        RingHom.id_apply] at this
      have h1 : x 0 = 1 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        exact sub_eq_zero.mp this
      funext j
      fin_cases j
      exact h1
    · rintro rfl _
      simp [pt]
  have hT : torusPart I = {pt} := by
    ext x
    simp only [torusPart, Set.mem_setOf_eq, hZ, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, fun _ => one_ne_zero⟩
  have hrad : I.radical.IsPrime := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hZ]
    infer_instance
  obtain ⟨p, hp, hdim⟩ := H 1 1 f I rfl hrad (by rw [hT]; exact Set.singleton_nonempty _)
  rw [hT] at hp hdim
  rw [Set.mem_singleton_iff] at hp
  subst hp
  have hJ : jacobian f pt = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [jacobian, f, pt]
  rw [hJ, Matrix.rank_zero] at hdim
  have hmax : (vanishingIdeal ℂ ({pt} : Set (Fin 1 → ℂ)) :
      Ideal (MvPolynomial (Fin 1) ℂ)).IsMaximal := inferInstance
  have h0 := ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax)
  rw [h0] at hdim
  norm_num at hdim
