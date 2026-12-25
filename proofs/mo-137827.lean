import OMAStatements.S_mo_137827

/-!
Source: https://mathoverflow.net/questions/137827
Credit: @Kay0k1

Geometric point criterion for products of elliptic reductions: trivial p-torsion is equivalent to trivial p-torsion on every factor. Abstract group model; not a criterion for arbitrary abelian varieties.
-/

theorem OMA.solution : type_of% @OMA.S_mo_137827.main := by
  intro ι E _ p
  classical
  constructor
  · intro h i x hx
    let y : (j : ι) → E j := fun j => if e : i = j then e ▸ x else 0
    have hy : p • y = 0 := by
      funext j
      by_cases e : i = j
      · subst j
        simpa [y] using hx
      · simp [y, e]
    simpa [y] using congrFun (h y hy) i
  · intro h x hx
    funext i
    exact h i (x i) (congrFun hx i)
