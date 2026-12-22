import OMAStatements.S_arxiv_2303_06462

open CliffordAlgebra OMA.S_arxiv_2303_06462

section

variable {H : Type*} [AddCommGroup H]

private theorem contractLeft_right_wedge (e : Module.Dual ℤ H) (c : H)
    (x : ExteriorAlgebra ℤ H) :
    contractLeft e (x * ExteriorAlgebra.ι ℤ c) =
      contractLeft e x * ExteriorAlgebra.ι ℤ c + e c • involute x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [contractLeft_algebraMap_mul, contractLeft_ι, contractLeft_algebraMap, zero_mul,
      zero_add, AlgHom.commutes, Algebra.smul_def, Algebra.commutes]
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy, smul_add, add_add_add_comm]
  | ι_mul x v hx =>
    rw [mul_assoc, contractLeft_ι_mul, hx]
    simp only [contractLeft_ι_mul, map_mul, involute_ι, mul_add, add_mul, neg_mul,
      smul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, sub_eq_add_neg, neg_add,
      add_assoc]

private theorem contractLeft_involute_neg (e : Module.Dual ℤ H) (x : ExteriorAlgebra ℤ H) :
    contractLeft e (involute x) = -involute (contractLeft e x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [AlgHom.commutes, contractLeft_algebraMap, map_zero, neg_zero]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | ι_mul x v hx =>
    simp only [map_mul, involute_ι, neg_mul, map_neg, contractLeft_ι_mul, hx, map_sub,
      map_smul, mul_neg]

private theorem contractRight_involute_left (e : Module.Dual ℤ H) (x : ExteriorAlgebra ℤ H) :
    contractRight x e = involute (contractLeft e x) := by
  induction x using CliffordAlgebra.right_induction with
  | algebraMap r => simp only [contractRight_algebraMap, contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul_ι v x hx =>
    simp only [contractRight_mul_ι, contractLeft_right_wedge, map_add, map_mul, involute_ι,
      mul_neg, map_smul, involute_involute, hx, sub_eq_add_neg, add_comm]

private theorem contractRight_left_wedge (e : Module.Dual ℤ H) (c : H)
    (h : e c = 0) (x : ExteriorAlgebra ℤ H) :
    contractRight (ExteriorAlgebra.ι ℤ c * x) e = ExteriorAlgebra.ι ℤ c * contractRight x e := by
  rw [contractRight_eq, reverse.map_mul, reverse_ι, contractLeft_right_wedge,
    h, zero_smul, add_zero, reverse.map_mul, reverse_ι, ← contractRight_eq]

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_06462.main := by
  intro H _ a b
  constructor
  · intro x
    cases a with
    | inl e => exact ⟨contractLeft_contractLeft e x, contractRight_contractRight e x⟩
    | inr c =>
      simp only [outgoing, incoming, ← mul_assoc (ExteriorAlgebra.ι ℤ c),
        mul_assoc x, ExteriorAlgebra.ι_sq_zero, zero_mul, mul_zero, and_self]
  · intro h x
    rcases a with e | c <;> rcases b with f | d
    · refine ⟨contractLeft_comm e f x, contractRight_comm f e x, ?_⟩
      simp only [outgoing, incoming, contractRight_involute_left,
        contractLeft_involute_neg, contractLeft_comm f e x, map_neg]
    · change e d = 0 at h
      simp only [outgoing, incoming]
      refine ⟨?_, ?_, ?_⟩
      · rw [contractLeft_ι_mul, h, zero_smul, zero_sub]
      · rw [contractRight_mul_ι, h, zero_smul, zero_sub]
      · rw [contractLeft_right_wedge, h, zero_smul, add_zero]
    · change f c = 0 at h
      simp only [outgoing, incoming]
      refine ⟨?_, ?_, (contractRight_left_wedge f c h x).symm⟩
      · rw [contractLeft_ι_mul, h, zero_smul, zero_sub, neg_neg]
      · rw [contractRight_mul_ι, h, zero_smul, zero_sub, neg_neg]
    · have hcd : ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ d =
          -(ExteriorAlgebra.ι ℤ d * ExteriorAlgebra.ι ℤ c) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c d)
      simp only [outgoing, incoming]
      refine ⟨?_, ?_, (mul_assoc _ _ _).symm⟩
      · rw [← mul_assoc, hcd, neg_mul, mul_assoc]
      · rw [mul_assoc, mul_assoc, hcd, mul_neg, neg_neg]
