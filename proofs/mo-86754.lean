import OMAStatements.S_mo_86754

/-!
Source: https://mathoverflow.net/questions/86754
Credit: @Kay0k1

Real diagonal operators on a countable basis: finite-coordinate perturbations of arbitrary eigenvalue sequences give finite-support differences of bounded transforms, and the transforms have norm pointwise at most one. No classification of KK relations.
-/

open OMA.S_mo_86754

theorem OMA.solution : type_of% @OMA.S_mo_86754.main := by
  intro a b N h F
  constructor
  · intro x
    dsimp [F]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_iff₀ (by positivity : 0 < Real.sqrt (1+x^2)), one_mul]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity), sq_abs x, Real.sqrt_nonneg (1+x^2)]
  · apply (Set.finite_Iio N).subset
    intro n hn
    change n < N
    by_contra! e
    exact hn (by rw [h n e, sub_self])
