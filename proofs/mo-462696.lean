import OMAStatements.S_mo_462696
/-!
Source: https://mathoverflow.net/questions/462696
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Poincaré construction for a scalar automorphy factor on any domain, including Hermitian domains. Assume a coset reindexing equivalence, the transformed summand law and pointwise summability. The sum transforms with the prescribed weight and is nonzero under a strict tail bound at one point. No convergence or cuspidality theorem is claimed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462696.main := by
  intro X G I act J σ a x₀ i₀ hs law small P
  constructor
  · intro g x
    unfold P
    simp_rw [law g x]
    rw [tsum_mul_left, (σ g).tsum_eq (fun i => a i x)]
  · intro hz
    unfold P at hz
    rw [hz, zero_sub, norm_neg] at small
    exact (lt_irrefl _) small
