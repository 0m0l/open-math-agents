import OMAStatements.S_mo_53534

open OMA.S_mo_53534

theorem OMA.solution : type_of% @OMA.S_mo_53534.main := by
  intro hall
  have hst : Stein 1 (Equiv.swap 0 1) := by
    intro A hA
    obtain ⟨g, h, N, h1, h2, h3, h4, _, h6⟩ := hA
    exact ⟨g, h, N, h1, h2, h3, h4, fun i j hij => h4 i j hij, h6⟩
  have hkl := (hall 1 (Equiv.swap 0 1)).mpr hst
  have hne : (Equiv.swap (0:Fin 2) 1) ≠ 1 := by decide
  have hC1 : C 1 = ((1 : R), (0 : R)) := by simp [C]
  have hCs : C (Equiv.swap 0 1) =
      ((AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) : R), (1 : R)) := by simp [C, hne]
  have hvv : (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) : R) *
      AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single]
    simp
  specialize hkl {Equiv.swap 0 1}
  simp only [Set.image_singleton] at hkl
  have key := hkl (by
    intro p hp
    rw [Submodule.mem_span_singleton] at hp ⊢
    obtain ⟨r, rfl⟩ := hp
    refine ⟨r * AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ), ?_⟩
    rw [hCs]
    simp only [Tmul, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · rw [mul_assoc, hvv]
    · ring) (Submodule.subset_span (Set.mem_singleton _))
  rw [hC1, hCs, Submodule.mem_span_singleton] at key
  obtain ⟨a, ha⟩ := key
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_one] at ha
  obtain ⟨h1, h2⟩ := ha
  subst h2
  simp at h1
