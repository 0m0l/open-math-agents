import OMAStatements.S_mo_146145

/-!
Source: https://mathoverflow.net/questions/146145
Credit: @Kay0k1

Flat cotangent coordinates in dimension three. The standard complex rotation squares to minus identity, preserves the canonical symplectic form and induces a positive metric. Only linear compatibility is formalized, not global Ricci flatness or obstructions.
-/

open OMA.S_mo_146145

theorem OMA.solution : type_of% @OMA.S_mo_146145.main := by
  try dsimp only
  intro x y
  
  refine ⟨by ext <;> simp, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    simp
    <;> ring
  · intro h
    by_contra! hn
    apply h
    have z : ∀ i, x.1 i = 0 ∧ x.2 i = 0 := by
      intro i
      simp only [Pi.neg_apply, mul_neg, sub_neg_eq_add] at hn
      have hi := Finset.single_le_sum (f := fun j => x.1 j * x.1 j + x.2 j * x.2 j)
        (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ i)
      constructor <;> nlinarith [sq_nonneg (x.1 i), sq_nonneg (x.2 i)]
    exact Prod.ext (funext fun i => (z i).1) (funext fun i => (z i).2)
