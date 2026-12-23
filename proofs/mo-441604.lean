import OMAStatements.S_mo_441604
/-- Direct field computations: commutator identity, solving a linear equation with nonzero coefficient a²-1, and cancellation of nonzero factors. -/
theorem OMA.solution : type_of% @OMA.S_mo_441604.main := by
  intro K _ a ha ha1 h2
  unfold OMA.S_mo_441604.ab OMA.S_mo_441604.act
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro b x y z
    grind
  · intro b c d x z w
    refine ⟨-((1 - b*b)*x + ((1 - d*d)*z + (c*c-1)*w)) / (a*a-1), ?_, ?_⟩
    · grind
    · intro r hr
      grind
  · intro t u v ht
    constructor
    · intro h
      grind
    · intro h; grind
  · grind
  · grind
  · intro h e f he hf hh
    refine ⟨?_, ?_, ?_⟩
    · grind
    · grind
    · grind
