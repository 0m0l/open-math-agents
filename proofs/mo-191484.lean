import OMAStatements.S_mo_191484

open OMA.S_mo_191484


theorem OMA.solution : type_of% @OMA.S_mo_191484.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d P Q h
    apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => (n : ℚ)))
    · intro i
      exact Set.infinite_range_of_injective Nat.cast_injective
    · intro x hx
      choose m hm using fun i => hx i (Set.mem_univ i)
      have he : (fun i => (m i : ℚ)) = x := funext hm
      simpa only [he] using h m
  · intro c1 c0 m
    unfold diff1
    ring
  · intro a b c l1 l2 c0 m1 m2
    unfold diff2 surfRR
    ring
  · intro f m1 m2
    unfold diff2
    ring
  · intro b b' a1 a2 c l1 l1' l2 c0 m1 m2
    unfold diff2 surfRR
    ring
  · intro g m1 m2
    constructor <;> unfold diff2 <;> ring
  · intro K _ h
    letI := h
    letI : Finite ℕ := Module.Finite.finite_basis (Polynomial.basisMonomials K)
    exact not_finite ℕ
