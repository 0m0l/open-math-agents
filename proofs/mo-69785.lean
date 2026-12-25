import OMAStatements.S_mo_69785

/-!
Source: https://mathoverflow.net/questions/69785
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the exactly solvable model case of the moving saturated front. A point source of constant rate Q in a homogeneous planar medium fills a disc whose area equals the injected volume, so the front radius is r(t) = sqrt(Q t / pi). Proved: r satisfies the mass-balance front law 2 pi r r' = Q (written as r' = Q / (2 pi r)) for every t > 0, the front stays strictly inside distance d from the source exactly while t < pi d^2 / Q, and it reaches distance d exactly at the contact time t = pi d^2 / Q. This describes the free boundary up to the first contact with the boundary of D only; it says nothing about the evolution after contact, general sources, or general domains.
-/

theorem OMA.solution : type_of% @OMA.S_mo_69785.main := by
  intro Q d hQ hd
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h1 : HasDerivAt (fun s : ℝ => Q * s / Real.pi) (Q / Real.pi) t := by
      simpa using ((hasDerivAt_id t).const_mul Q).div_const Real.pi
    have hpos : 0 < Q * t / Real.pi := by positivity
    have h2 := h1.sqrt hpos.ne'
    have hs : 0 < Real.sqrt (Q * t / Real.pi) := Real.sqrt_pos.mpr hpos
    convert h2 using 1
    field_simp
  · intro t ht
    rw [Real.sqrt_lt' hd, div_lt_iff₀ hpi, lt_div_iff₀ hQ]
    constructor <;> intro h <;> nlinarith
  · have : Q * (Real.pi * d ^ 2 / Q) / Real.pi = d ^ 2 := by
      field_simp
    rw [this, Real.sqrt_sq hd.le]
