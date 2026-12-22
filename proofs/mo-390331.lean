import OMAStatements.S_mo_390331
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_390331.main := by
  classical
  intro X Y hX hY
  rcases hX with ⟨gx, hx, hgx, hhx, hXval⟩
  rcases hY with ⟨gy, hy, hgy, hhy, hYval⟩
  rcases hgx with ⟨Sgx, -, hgx⟩
  rcases hhx with ⟨Shx, -, hhx⟩
  rcases hgy with ⟨Sgy, -, hgy⟩
  rcases hhy with ⟨Shy, -, hhy⟩
  let aff (l : OMA.S_mo_390331.TropicalAffine) (p : ℝ × ℝ) : ℝ :=
    (l.i : ℝ) * p.1 + (l.j : ℝ) * p.2 + l.c
  let L1 (q r s t : OMA.S_mo_390331.TropicalAffine) :
      OMA.S_mo_390331.TropicalAffine :=
    { i := 1 + 2 * (q.i - r.i) - 2 * (s.i - t.i)
      j := 2 * (q.j - r.j) - 1 - 2 * (s.j - t.j)
      c := 2 * (q.c - r.c) - 2 * (s.c - t.c) }
  let L2 (q r : OMA.S_mo_390331.TropicalAffine) :
      OMA.S_mo_390331.TropicalAffine :=
    { i := 1 + 2 * (q.i - r.i)
      j := 2 * (q.j - r.j)
      c := 2 * (q.c - r.c) }
  let L3 (s t : OMA.S_mo_390331.TropicalAffine) :
      OMA.S_mo_390331.TropicalAffine :=
    { i := 2 * (s.i - t.i)
      j := 1 + 2 * (s.j - t.j)
      c := 2 * (s.c - t.c) }
  let T : Finset OMA.S_mo_390331.TropicalAffine :=
    Sgx.biUnion fun q =>
      Shx.biUnion fun r =>
        Sgy.biUnion fun s =>
          Shy.biUnion fun t =>
            {L1 q r s t, L2 q r, L3 s t}
  have line_closed (l : OMA.S_mo_390331.TropicalAffine) :
      IsClosed {p : ℝ × ℝ | aff l p = 0} := by
    apply isClosed_eq
    · dsimp [aff]
      fun_prop
    · fun_prop
  have line_interior (l : OMA.S_mo_390331.TropicalAffine)
      (hl : l.i ≠ 0 ∨ l.j ≠ 0) :
      interior {p : ℝ × ℝ | aff l p = 0} = ∅ := by
    ext p
    constructor
    · intro hp
      exfalso
      have hopen : IsOpen (interior {p : ℝ × ℝ | aff l p = 0}) :=
        isOpen_interior
      rcases Metric.isOpen_iff.1 hopen p hp with ⟨ε, hε, hεball⟩
      have hpeq : p ∈ {p : ℝ × ℝ | aff l p = 0} := interior_subset hp
      rcases hl with hi | hj
      · let q : ℝ × ℝ := (p.1 + ε / 2, p.2)
        have hq1 : dist q.1 p.1 = ε / 2 := by
          change dist (p.1 + ε / 2) p.1 = ε / 2
          rw [Real.dist_eq, add_sub_cancel_left,
            abs_of_nonneg (show 0 ≤ ε / 2 by positivity)]
        have hq2 : dist q.2 p.2 = 0 := by
          change dist p.2 p.2 = 0
          exact dist_self p.2
        have hqdist : dist q p < ε := by
          rw [Prod.dist_eq, hq1, hq2,
            max_eq_left (show (0 : ℝ) ≤ ε / 2 by positivity)]
          linarith
        have hqmem : q ∈ {p : ℝ × ℝ | aff l p = 0} :=
          interior_subset (hεball (Metric.mem_ball.2 hqdist))
        have hqeq : aff l q = 0 := hqmem
        have hzero : (l.i : ℝ) * (ε / 2) = 0 := by
          dsimp [aff, q] at hqeq
          dsimp [aff] at hpeq
          linear_combination hqeq - hpeq
        rcases mul_eq_zero.1 hzero with hli | hεzero
        · apply hi
          exact_mod_cast hli
        · linarith
      · let q : ℝ × ℝ := (p.1, p.2 + ε / 2)
        have hq1 : dist q.1 p.1 = 0 := by
          change dist p.1 p.1 = 0
          exact dist_self p.1
        have hq2 : dist q.2 p.2 = ε / 2 := by
          change dist (p.2 + ε / 2) p.2 = ε / 2
          rw [Real.dist_eq, add_sub_cancel_left,
            abs_of_nonneg (show 0 ≤ ε / 2 by positivity)]
        have hqdist : dist q p < ε := by
          rw [Prod.dist_eq, hq1, hq2,
            max_eq_right (show (0 : ℝ) ≤ ε / 2 by positivity)]
          linarith
        have hqmem : q ∈ {p : ℝ × ℝ | aff l p = 0} :=
          interior_subset (hεball (Metric.mem_ball.2 hqdist))
        have hqeq : aff l q = 0 := hqmem
        have hzero : (l.j : ℝ) * (ε / 2) = 0 := by
          dsimp [aff, q] at hqeq
          dsimp [aff] at hpeq
          linear_combination hqeq - hpeq
        rcases mul_eq_zero.1 hzero with hlj | hεzero
        · apply hj
          exact_mod_cast hlj
        · linarith
    · intro hp
      have hfalse : False := by simpa using hp
      exact False.elim hfalse
  have union_interior_empty (A B : Set (ℝ × ℝ))
      (hA : IsClosed A) (hAi : interior A = ∅) (hBi : interior B = ∅) :
      interior (A ∪ B) = ∅ := by
    ext p
    constructor
    · intro hp
      exfalso
      let U := interior (A ∪ B)
      have hUopen : IsOpen U := isOpen_interior
      have hUA : U ⊆ A ∪ B := interior_subset
      have hns : ¬U ⊆ A := by
        intro hsub
        have hsub' := interior_maximal hsub hUopen
        rw [hAi] at hsub'
        exact hsub' hp
      rcases Set.not_subset.1 hns with ⟨x, hxU, hxA⟩
      have hVB : U \ A ⊆ B := by
        intro y hy
        rcases hUA hy.1 with hyA | hyB
        · exact (hy.2 hyA).elim
        · exact hyB
      have hsub' := interior_maximal hVB (hUopen.sdiff hA)
      rw [hBi] at hsub'
      exact hsub' ⟨hxU, hxA⟩
    · intro hp
      have hfalse : False := by simpa using hp
      exact False.elim hfalse
  have finite_union_interior_empty :
      ∀ R : Finset OMA.S_mo_390331.TropicalAffine,
        (∀ l ∈ R, l.i ≠ 0 ∨ l.j ≠ 0) →
          interior {p : ℝ × ℝ | ∃ l ∈ R, aff l p = 0} = ∅ := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert a R _ha ih =>
        intro hR
        have hset :
            {p : ℝ × ℝ | ∃ l ∈ insert a R, aff l p = 0} =
              {p : ℝ × ℝ | aff a p = 0} ∪
                {p : ℝ × ℝ | ∃ l ∈ R, aff l p = 0} := by
          ext p
          simp
        rw [hset]
        apply union_interior_empty
        · exact line_closed a
        · exact line_interior a (hR a (Finset.mem_insert_self a R))
        · apply ih
          intro l hl
          exact hR l (Finset.mem_insert_of_mem hl)
  have hmem (q r s t : OMA.S_mo_390331.TropicalAffine)
      (hq : q ∈ Sgx) (hr : r ∈ Shx) (hs : s ∈ Sgy) (ht : t ∈ Shy) :
      L1 q r s t ∈ T ∧ L2 q r ∈ T ∧ L3 s t ∈ T := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [T, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨q, hq, r, hr, s, hs, t, ht, Or.inl rfl⟩
    · simp only [T, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨q, hq, r, hr, s, hs, t, ht, Or.inr (Or.inl rfl)⟩
    · simp only [T, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨q, hq, r, hr, s, hs, t, ht, Or.inr (Or.inr rfl)⟩
  have hT : ∀ l ∈ T, l.i ≠ 0 ∨ l.j ≠ 0 := by
    intro l hl
    simp only [T, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with ⟨q, -, r, -, s, -, t, -, hl | hl | hl⟩
    · subst l
      left
      dsimp [L1]
      omega
    · subst l
      left
      dsimp [L2]
      omega
    · subst l
      right
      dsimp [L3]
      omega
  have hgraph : OMA.S_mo_390331.sectionGraph X Y ⊆
      {p : ℝ × ℝ | ∃ l ∈ T, aff l p = 0} := by
    intro p hp
    have hp' :
        (p.1 + 2 * X p = p.2 + 2 * Y p ∧ p.1 + 2 * X p ≤ 0) ∨
          (p.1 + 2 * X p = 0 ∧ 0 ≤ p.2 + 2 * Y p) ∨
            (p.2 + 2 * Y p = 0 ∧ 0 ≤ p.1 + 2 * X p) := by
      simpa [OMA.S_mo_390331.sectionGraph, OMA.S_mo_390331.TropConic] using hp
    rcases (hgx p).2 with ⟨q, hq, hqval⟩
    rcases (hhx p).2 with ⟨r, hr, hrval⟩
    rcases (hgy p).2 with ⟨s, hs, hsval⟩
    rcases (hhy p).2 with ⟨t, ht, htval⟩
    rcases hp' with hcase | hcase | hcase
    · have heq := hcase.1
      rw [hXval p, hYval p, hqval, hrval, hsval, htval] at heq
      refine ⟨L1 q r s t, (hmem q r s t hq hr hs ht).1, ?_⟩
      dsimp [aff, L1]
      push_cast
      linear_combination heq
    · have heq := hcase.1
      rw [hXval p, hqval, hrval] at heq
      refine ⟨L2 q r, (hmem q r s t hq hr hs ht).2.1, ?_⟩
      dsimp [aff, L2]
      push_cast
      linear_combination heq
    · have heq := hcase.1
      rw [hYval p, hsval, htval] at heq
      refine ⟨L3 s t, (hmem q r s t hq hr hs ht).2.2, ?_⟩
      dsimp [aff, L3]
      push_cast
      linear_combination heq
  have hUnion : interior {p : ℝ × ℝ | ∃ l ∈ T, aff l p = 0} = ∅ :=
    finite_union_interior_empty T hT
  ext p
  constructor
  · intro hp
    have hp' := interior_mono hgraph hp
    rw [hUnion] at hp'
    exact hp'
  · intro hp
    have hfalse : False := by simpa using hp
    exact False.elim hfalse
