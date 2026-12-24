import OMAStatements.S_mo_263439

/-!
# Proof for MathOverflow 263439

Any compact submonoid `S` of a normed ring `A` is bounded in norm. Since `S` is closed under
natural-number powers, every `x ^ n` (`x ∈ S`, `n : ℕ`) lies in `S` and therefore has norm
uniformly bounded above.
-/

/-- Proof of `OMA.S_mo_263439.main`: powers of elements in a compact submonoid of a normed ring
are uniformly norm-bounded. -/
theorem OMA.solution : type_of% @OMA.S_mo_263439.main := by
  intro A _ S hS
  obtain ⟨C, hC⟩ := (hS.image continuous_norm).bddAbove
  refine ⟨C, fun x hx n => hC ?_⟩
  exact ⟨x ^ n, pow_mem hx n, rfl⟩
