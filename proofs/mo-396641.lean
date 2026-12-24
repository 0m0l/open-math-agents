import OMAStatements.S_mo_396641

/-!
Proof. Over `K = ℚ`, `V = ℚ²`, let `m_4(x₁, x₂, x₃, x₄) = φ(x₁)φ(x₂)φ(x₃)φ(x₄) e₂` with `φ` the
first coordinate and `e₂ = (0, 1)`, and `m_n = 0` for `n ≠ 4`. Every output lies on the line
`ℚ e₂ = ker φ`, so in every Stasheff term the outer operation receives an input killed by `φ` and
vanishes; hence all Stasheff identities hold, while `m_4 ≠ 0`.
-/

namespace OMA.P_mo_396641

open OMA.S_mo_396641

noncomputable def M (n : ℕ) : MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) (ℚ × ℚ) :=
  (if n = 4 then (1 : ℚ) else 0) •
    (((MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ).compLinearMap
      (fun _ => LinearMap.fst ℚ ℚ ℚ)).smulRight ((0 : ℚ), (1 : ℚ)))

lemma M_apply (n : ℕ) (x : Fin n → ℚ × ℚ) :
    M n x = ((if n = 4 then (1 : ℚ) else 0) * ∏ i, (x i).1) • ((0 : ℚ), (1 : ℚ)) := by
  unfold M
  by_cases h : n = 4
  · simp only [h, if_true, one_smul, one_mul]
    rw [MultilinearMap.smulRight_apply]
    simp
  · simp [h]

lemma fst_M (n : ℕ) (x : Fin n → ℚ × ℚ) : (M n x).1 = 0 := by
  rw [M_apply, Prod.smul_fst, smul_eq_mul, mul_zero]

lemma M_ne (n : ℕ) (h : n ≠ 4) : M n = 0 := by
  exact MultilinearMap.ext fun x => by rw [M_apply]; simp [h]
  
end OMA.P_mo_396641

open OMA.S_mo_396641 OMA.P_mo_396641 in
theorem OMA.solution : type_of% @OMA.S_mo_396641.main := by
  refine ⟨ℚ, inferInstance, ℚ × ℚ, inferInstance, inferInstance, M, M_ne 0 (by norm_num),
    fun n hn => M_ne n (by rintro rfl; exact absurd hn (by decide)), ?_, 4, by norm_num, ?_⟩
  · intro n x
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro j _
    simp only
    rw [M_apply]
    have hz : ∏ i, (insertOperation M r.val (j.val + 1) (n - r.val - (j.val + 1))
        (fun i => x (Fin.cast (by omega) i)) i).1 = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨r.val, by omega⟩)
      unfold insertOperation
      simp only [lt_self_iff_false, dif_neg, not_false_eq_true, dite_true]
      exact fst_M _ _
    rw [hz]; simp
  · intro h
    have := congrArg (fun f => f (fun _ : Fin 4 => ((1 : ℚ), (0 : ℚ)))) h
    simp only [M_apply, zero_apply] at this
    simp at this
