import OMAStatements.S_mo_393807

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_393807_R1

open OMA.S_mo_393807 (IsInput outputMat)
open scoped BigOperators

/-- The finite range has a uniform bound of eight generators. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 4 →
    ∃ M : Fin 8 → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, IsInput (M t)) ∧
      ∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M)

/-- The remaining asymptotic estimate, beyond the finite construction. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 5 ≤ n →
    ∃ k : ℕ, (k : ℝ) ≤ C * n * Real.log n ∧
      ∃ M : Fin k → Matrix (Fin n) (Fin n) ℝ,
        (∀ t, IsInput (M t)) ∧
        ∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M)

/-- The columns of the table are indexed by three-bit strings in lexicographic order.
Row 0 groups complementary strings; rows 1, 2, and 3 group strings differing in
one bit. The generator's sign in a row is the coefficient in the corresponding
sign vector. Each sign vector thus gives 2 on its own row and 0 on the others. -/
theorem eight_inputs : H1 := by
  intro n _ hn
  let e : Fin n → Fin 4 := Fin.castLE hn
  have he : Function.Injective e := Fin.castLE_injective hn
  let col : Fin 4 → Fin 8 → Fin 4 :=
    ![![0, 1, 2, 3, 3, 2, 1, 0],
      ![0, 1, 2, 3, 0, 1, 2, 3],
      ![0, 1, 0, 1, 2, 3, 2, 3],
      ![0, 0, 1, 1, 2, 2, 3, 3]]
  let a : Fin 4 → Fin 8 → ℤ :=
    ![![1, 1, 1, 1, 1, 1, 1, 1],
      ![1, 1, 1, 1, -1, -1, -1, -1],
      ![1, 1, -1, -1, 1, 1, -1, -1],
      ![1, -1, 1, -1, 1, -1, 1, -1]]
  have ha : ∀ r t, a r t = -1 ∨ a r t = 1 := by
    dsimp only [a]
    decide
  have htable : ∀ i r j : Fin 4,
      (∑ t : Fin 8, a i t * (if j = col r t then a r t else 0)) =
        (if r = i then 2 else 0) := by
    dsimp only [a, col]
    decide
  let M : Fin 8 → Matrix (Fin n) (Fin n) ℝ :=
    fun t => Matrix.of fun r j => if e j = col (e r) t then (a (e r) t : ℝ) else 0
  refine ⟨M, ?_, ?_⟩
  · intro t
    constructor
    · intro r j
      change (if e j = col (e r) t then (a (e r) t : ℝ) else 0) = -1 ∨ _
      by_cases h : e j = col (e r) t
      · rcases ha (e r) t with h' | h' <;> simp [M, h, h']
      · simp [M, h]
    · intro r j j' hj hj'
      have h : e j = col (e r) t := by
        by_contra h
        exact hj (by simp [M, h])
      have h' : e j' = col (e r) t := by
        by_contra h'
        exact hj' (by simp [M, h'])
      exact he (h.trans h'.symm)
  · intro i
    let S := Submodule.span ℝ (Set.range M)
    have hmem : (∑ t : Fin 8, (a (e i) t : ℝ) • M t) ∈ S :=
      S.sum_mem fun t _ => S.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
    have hcomb : (∑ t : Fin 8, (a (e i) t : ℝ) • M t) = (2 : ℝ) • outputMat i := by
      ext r j
      have h := congrArg (fun z : ℤ => (z : ℝ)) (htable (e i) (e r) (e j))
      push_cast at h
      simpa [M, outputMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, he.eq_iff] using h
    rw [hcomb] at hmem
    simpa [smul_smul] using S.smul_mem (2 : ℝ)⁻¹ hmem

theorem main : H1 → H2 → type_of% @OMA.S_mo_393807.main := by
  intro hsmall hlarge
  obtain ⟨C, hC⟩ := hlarge
  have hp : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let D : ℝ := 8 / (2 * Real.log 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max D C, ?_⟩
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hfactor : 2 * Real.log 2 ≤ (n : ℝ) * Real.log n :=
    mul_le_mul hn' hlog hp.le (by positivity)
  have hnonneg : 0 ≤ (n : ℝ) * Real.log n :=
    le_trans (by positivity) hfactor
  by_cases h : n ≤ 4
  · obtain ⟨M, hM, hout⟩ := hsmall n hn h
    refine ⟨8, ?_, M, hM, hout⟩
    push_cast
    calc
      (8 : ℝ) = D * (2 * Real.log 2) := by
        dsimp [D]
        exact (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ max D C * ((n : ℝ) * Real.log n) :=
        mul_le_mul (le_max_left _ _) hfactor (by positivity) (hD.trans (le_max_left _ _))
      _ = max D C * n * Real.log n := (mul_assoc _ _ _).symm
  · obtain ⟨k, hk, M, hM, hout⟩ := hC n (by omega)
    refine ⟨k, hk.trans ?_, M, hM, hout⟩
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right D C) hnonneg

end OMA.R_mo_393807_R1
