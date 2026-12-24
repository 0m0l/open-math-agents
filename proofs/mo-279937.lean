import OMAStatements.S_mo_279937

/-!
Source: https://mathoverflow.net/questions/279937
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)

Two-direction algebraic Clifford construction in a unital star ring. Commuting self-adjoint momenta commuting with the Clifford generators give a self-adjoint Dirac element squaring to the Laplacian. This covers bounded algebraic models only, without analytic domain or Bott assertions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279937.main := by
  intro A _ _ e f p q he hf hp hq ee ff fe pe pf qe qf qp
  dsimp only
  constructor
  · rw [star_add, star_mul, star_mul, he, hf, hp, hq, pe, qf]
  · have aux (a b x y : A) (h : x*b = b*x) :
        a*x*(b*y) = a*b*(x*y) := by
      rw [← mul_assoc, mul_assoc a x, h, ← mul_assoc, mul_assoc]
    rw [sq, add_mul, mul_add, mul_add, aux e e p p pe, aux e f p q pf,
      aux f e q p qe, aux f f q q qf, ee, ff, fe, qp, neg_mul, one_mul, one_mul,
      sq, sq]
    abel
