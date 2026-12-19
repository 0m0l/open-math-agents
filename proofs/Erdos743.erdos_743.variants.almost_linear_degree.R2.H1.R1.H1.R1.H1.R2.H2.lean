import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
Random orientations via independent cylinder events and Hoeffding bounds.
-/

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal ENNReal Classical

namespace OMA.RandomOrientation743

private noncomputable def fair : Measure Bool :=
  (PMF.bernoulli (1 / 2) (by norm_num)).toMeasure

private theorem fair_prob : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

private lemma fair_singleton (b : Bool) :
    fair {b} = (1 / 2 : ℝ≥0∞) := by
  unfold fair
  rw [PMF.toMeasure_apply_singleton _ _
    (MeasurableSet.singleton _)]
  rw [PMF.bernoulli_apply]
  cases b <;> norm_num

private noncomputable def cube (β : Type) [Fintype β] :
    Measure (β → Bool) :=
  Measure.pi (fun _ : β => fair)

private theorem cube_prob (β : Type) [Fintype β] :
    IsProbabilityMeasure (cube β) := by
  letI : IsProbabilityMeasure fair := fair_prob
  unfold cube
  infer_instance

private def cyl {β : Type}
    (A : Finset β) (r : β → Bool) : Set (β → Bool) :=
  {ω | ∀ e ∈ A, ω e = r e}

private lemma cyl_prob {β : Type} [Fintype β]
    (A : Finset β) (r : β → Bool) :
    cube β (cyl A r) = (1 / 2 : ℝ≥0∞) ^ A.card := by
  classical
  letI : IsProbabilityMeasure fair := fair_prob
  have he :
      cyl A r = (↑A : Set β).pi (fun e => {r e}) := by
    ext ω
    simp [cyl, Set.mem_pi]
  rw [he, cube, Measure.pi_pi_finset]
  simp [fair_singleton, Finset.prod_const]

set_option maxHeartbeats 1000000 in
private lemma cyl_indep {α β : Type} [Fintype β]
    (A : α → Finset β) (r : α → β → Bool)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    iIndepSet (fun i => cyl (A i) (r i)) (cube β) := by
  classical
  letI : IsProbabilityMeasure (cube β) := cube_prob β
  have hm (i : α) : MeasurableSet (cyl (A i) (r i)) :=
    (Set.toFinite _).measurableSet
  apply (iIndepSet_iff_meas_biInter hm).2
  intro U
  let r' (e : β) : Bool :=
    if h : ∃ i ∈ U, e ∈ A i then
      r (Classical.choose h) e
    else false
  have hagree (i : α) (hi : i ∈ U)
      (e : β) (he : e ∈ A i) : r' e = r i e := by
    have hex : ∃ j ∈ U, e ∈ A j := ⟨i, hi, he⟩
    have hs := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hd hne) hs.2 he
    simp [r', hex, heq]
  have hinter :
      (⋂ i ∈ U, cyl (A i) (r i)) =
        cyl (U.biUnion A) r' := by
    ext ω
    simp only [Set.mem_iInter, cyl, Set.mem_setOf_eq]
    constructor
    · intro h e he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      exact (h i hi e hei).trans (hagree i hi e hei).symm
    · intro h i hi e he
      exact
        (h e (Finset.mem_biUnion.mpr ⟨i, hi, he⟩)).trans
          (hagree i hi e he)
  have hpd : (↑U : Set α).PairwiseDisjoint A := by
    intro i hi j hj hij
    exact hd hij
  calc
    cube β (⋂ i ∈ U, cyl (A i) (r i)) =
        cube β (cyl (U.biUnion A) r') := by rw [hinter]
    _ = ∏ e ∈ U.biUnion A, (1 / 2 : ℝ≥0∞) := by
      rw [cyl_prob]
      simp [Finset.prod_const]
    _ = ∏ i ∈ U, ∏ e ∈ A i, (1 / 2 : ℝ≥0∞) :=
      Finset.prod_biUnion hpd
    _ = ∏ i ∈ U, cube β (cyl (A i) (r i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [cyl_prob]
      simp [Finset.prod_const]

private noncomputable def cylCount
    {α β : Type} (s : Finset α)
    (A : α → Finset β) (r : α → β → Bool)
    (ω : β → Bool) : Finset α :=
  s.filter (fun i => ω ∈ cyl (A i) (r i))

private lemma mem_cylCount
    {α β : Type} (s : Finset α)
    (A : α → Finset β) (r : α → β → Bool)
    (ω : β → Bool) (i : α) :
    i ∈ cylCount s A r ω ↔
      i ∈ s ∧ ω ∈ cyl (A i) (r i) := by
  classical
  unfold cylCount
  exact Finset.mem_filter

set_option maxHeartbeats 3000000 in
private lemma cyl_tail {n : ℕ} {β : Type} [Fintype β]
    (s : Finset (Fin n))
    (A : Fin n → Finset β) (r : Fin n → β → Bool)
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hc : ∀ i ∈ s, (A i).card = k)
    (he : ∀ i ∉ s, A i = ∅) :
    (cube β).real
      {ω | t ≤
        |((cylCount s A r ω).card : ℝ) -
          (s.card : ℝ) * (1 / 2 : ℝ) ^ k|} ≤
      2 * Real.exp (-t ^ 2 / ((n : ℝ) / 2)) := by
  classical
  letI : IsProbabilityMeasure (cube β) := cube_prob β
  let E (i : Fin n) := cyl (A i) (r i)
  let X (i : Fin n) : (β → Bool) → ℝ :=
    (E i).indicator (fun _ => 1)
  let m (i : Fin n) : ℝ :=
    (1 / 2 : ℝ) ^ (A i).card
  let Y (i : Fin n) (ω : β → Bool) : ℝ :=
    X i ω - m i
  have hEm (i : Fin n) : MeasurableSet (E i) :=
    (Set.toFinite _).measurableSet
  have hXm (i : Fin n) : Measurable (X i) :=
    measurable_of_finite _
  have hXi : iIndepFun X (cube β) :=
    (cyl_indep A r hd).iIndepFun_indicator
  have hYi : iIndepFun Y (cube β) := by
    exact hXi.comp
      (fun i (x : ℝ) => x - m i)
      (fun i => measurable_id.sub measurable_const)
  have hhalf :
      (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    norm_num
  have hmean (i : Fin n) :
      (∫ ω, X i ω ∂(cube β)) = m i := by
    change
      (∫ ω, (E i).indicator (fun _ => (1 : ℝ)) ω
        ∂(cube β)) = m i
    rw [integral_indicator_const _ (hEm i)]
    change (cube β (E i)).toReal * 1 = m i
    rw [mul_one]
    change
      (cube β (cyl (A i) (r i))).toReal =
        (1 / 2 : ℝ) ^ (A i).card
    rw [cyl_prob, ENNReal.toReal_pow, hhalf]
  have hsub (i : Fin n) :
      HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0)
        (cube β) := by
    have hb :
        ∀ᵐ ω ∂(cube β), X i ω ∈ Set.Icc (0 : ℝ) 1 := by
      apply Filter.Eventually.of_forall
      intro ω
      by_cases hw : ω ∈ E i <;> simp [X, hw]
    have h :=
      hasSubgaussianMGF_of_mem_Icc
        (hXm i).aemeasurable hb
    have hparam :
        (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 =
          (1 / 4 : ℝ≥0) := by norm_num
    rw [hmean i, hparam] at h
    exact h
  have hzero (ω : β → Bool) (i : Fin n)
      (hi : i ∉ s) : Y i ω = 0 := by
    have hA := he i hi
    have hw : ω ∈ E i := by
      simp [E, cyl, hA]
    simp [Y, X, m, hA, hw]
  have hactive (ω : β → Bool) (i : Fin n)
      (hi : i ∈ s) :
      Y i ω =
        (if ω ∈ E i then (1 : ℝ) else 0) -
          (1 / 2 : ℝ) ^ k := by
    by_cases hw : ω ∈ E i <;>
      simp [Y, X, m, hw, hc i hi]
  have hfilter (ω : β → Bool) :
      (s.filter fun i => ω ∈ E i) =
        cylCount s A r ω := by
    ext i
    rw [Finset.mem_filter, mem_cylCount]
  have hsum (ω : β → Bool) :
      (∑ i : Fin n, Y i ω) =
        ((cylCount s A r ω).card : ℝ) -
          (s.card : ℝ) * (1 / 2 : ℝ) ^ k := by
    calc
      (∑ i : Fin n, Y i ω) =
          ∑ i ∈ s, Y i ω := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro i hi hni
        exact hzero ω i hni
      _ = ∑ i ∈ s,
          ((if ω ∈ E i then (1 : ℝ) else 0) -
            (1 / 2 : ℝ) ^ k) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hactive ω i hi
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_boole, hfilter]
        simp [nsmul_eq_mul]
  have hS :=
    HasSubgaussianMGF.sum_of_iIndepFun
      (s := (Finset.univ : Finset (Fin n)))
      (c := fun _ => (1 / 4 : ℝ≥0))
      hYi (fun i _ => hsub i)
  have hpos := hS.measure_ge_le ht
  have hneg := hS.neg.measure_ge_le ht
  change
    (cube β).real
      {ω | t ≤ -(∑ i : Fin n, Y i ω)} ≤ _ at hneg
  have hden :
      (2 : ℝ) *
        ((↑(∑ i : Fin n, (1 / 4 : ℝ≥0))) : ℝ) =
          (n : ℝ) / 2 := by
    push_cast
    simp [nsmul_eq_mul] <;> ring
  rw [hden] at hpos hneg
  have hbad :
      {ω : β → Bool | t ≤
        |((cylCount s A r ω).card : ℝ) -
          (s.card : ℝ) * (1 / 2 : ℝ) ^ k|} =
        {ω | t ≤ ∑ i : Fin n, Y i ω} ∪
          {ω | t ≤ -(∑ i : Fin n, Y i ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
    rw [← hsum ω]
    by_cases hs : 0 ≤ ∑ i : Fin n, Y i ω
    · rw [abs_of_nonneg hs]
      constructor
      · exact Or.inl
      · intro h
        rcases h with h | h
        · exact h
        · linarith
    · have hs' : ∑ i : Fin n, Y i ω ≤ 0 := by
        linarith
      rw [abs_of_nonpos hs']
      constructor
      · exact Or.inr
      · intro h
        rcases h with h | h
        · linarith
        · exact h
  rw [hbad]
  calc
    _ ≤
        (cube β).real {ω | t ≤ ∑ i : Fin n, Y i ω} +
        (cube β).real {ω | t ≤ -(∑ i : Fin n, Y i ω)} :=
      measureReal_union_le _ _
    _ ≤ _ := by linarith only [hpos, hneg]

private def edgeKey {n : ℕ} (u v : Fin n) :
    Fin n × Fin n :=
  (min u v, max u v)

private lemma key_comm {n : ℕ} (u v : Fin n) :
    edgeKey u v = edgeKey v u := by
  simp [edgeKey, min_comm, max_comm]

private lemma key_cases {n : ℕ} {a b c d : Fin n}
    (h : edgeKey a b = edgeKey c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hab
  · rcases le_total c d with hcd | hcd
    · left
      simpa [edgeKey, min_eq_left hab, max_eq_right hab,
        min_eq_left hcd, max_eq_right hcd] using h
    · right
      simpa [edgeKey, min_eq_left hab, max_eq_right hab,
        min_eq_right hcd, max_eq_left hcd] using h
  · rcases le_total c d with hcd | hcd
    · right
      have h' : b = c ∧ a = d := by
        simpa [edgeKey, min_eq_right hab, max_eq_left hab,
          min_eq_left hcd, max_eq_right hcd] using h
      exact ⟨h'.2, h'.1⟩
    · left
      have h' : b = d ∧ a = c := by
        simpa [edgeKey, min_eq_right hab, max_eq_left hab,
          min_eq_right hcd, max_eq_left hcd] using h
      exact ⟨h'.2, h'.1⟩

private lemma key_left {n : ℕ} {u a b : Fin n}
    (h : edgeKey u a = edgeKey u b) : a = b := by
  rcases key_cases h with h | h
  · exact h.2
  · exact h.2.trans h.1

private lemma bit_ne {n : ℕ} {u v : Fin n}
    (h : u ≠ v) :
    decide (u < v) ≠ decide (v < u) := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · simp [hlt, not_lt_of_ge hlt.le]
  · simp [hlt, not_lt_of_ge hlt.le]

end OMA.RandomOrientation743

open OMA.RandomOrientation743

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R2.H2 := by
  classical
  intro n I inst G L t ht budget
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => ∅, ?_, ?_, ?_, ?_⟩ <;>
      intro u <;> exact Fin.elim0 u
  let β := Fin n × Fin n
  letI : IsProbabilityMeasure (cube β) := cube_prob β
  let D (ω : β → Bool) (u : Fin n) : Finset (Fin n) :=
    univ.filter fun v =>
      G.Adj u v ∧ ω (edgeKey u v) = decide (u < v)
  have hD (ω : β → Bool) (u v : Fin n) :
      v ∈ D ω u ↔
        G.Adj u v ∧ ω (edgeKey u v) = decide (u < v) := by
    simp [D]
  have adj_ne {u v : Fin n} (h : G.Adj u v) : u ≠ v :=
    G.ne_of_adj h
  have asym (ω : β → Bool) :
      ∀ u v, v ∈ D ω u → u ∉ D ω v := by
    intro u v huv hvu
    obtain ⟨ha, hb⟩ := (hD ω u v).1 huv
    have hb' := ((hD ω v u).1 hvu).2
    rw [key_comm v u] at hb'
    exact bit_ne (adj_ne ha) (hb.symm.trans hb')
  have cover (ω : β → Bool) :
      ∀ u v, (v ∈ D ω u ∨ u ∈ D ω v) ↔ G.Adj u v := by
    intro u v
    constructor
    · intro h
      rcases h with h | h
      · exact ((hD ω u v).1 h).1
      · exact G.adj_symm ((hD ω v u).1 h).1
    · intro h
      by_cases hb : ω (edgeKey u v) = decide (u < v)
      · exact Or.inl ((hD ω u v).2 ⟨h, hb⟩)
      · right
        apply (hD ω v u).2
        refine ⟨G.adj_symm h, ?_⟩
        rw [key_comm v u]
        have hne := bit_ne (adj_ne h)
        cases h0 : ω (edgeKey u v) <;>
          cases h1 : decide (u < v) <;>
          cases h2 : decide (v < u) <;>
          simp_all
  let δ := 2 * Real.exp (-t ^ 2 / ((n : ℝ) / 2))
  let BL (a : Fin n × I) : Set (β → Bool) :=
    {ω | t ≤
      |((D ω a.1 ∩ L a.2).card : ℝ) -
        ((G.neighborFinset a.1 ∩ L a.2).card : ℝ) / 2|}
  let BP (a : Fin n × Fin n) : Set (β → Bool) :=
    {ω | a.1 ≠ a.2 ∧ t ≤
      |((univ.filter fun z =>
        z ∈ D ω a.1 ∧ a.2 ∈ D ω z).card : ℝ) -
        ((G.neighborFinset a.1 ∩
          G.neighborFinset a.2).card : ℝ) / 4|}
  have hLocal (a : Fin n × I) :
      (cube β).real (BL a) ≤ δ := by
    rcases a with ⟨u, i⟩
    let s := G.neighborFinset u ∩ L i
    let A (z : Fin n) : Finset β :=
      if z ∈ s then {edgeKey u z} else ∅
    let r (z : Fin n) (_ : β) : Bool := decide (u < z)
    have hd : Pairwise fun a b => Disjoint (A a) (A b) := by
      intro a b hab
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
      · apply Finset.disjoint_left.mpr
        intro e hea heb
        have h1 : e = edgeKey u a := by
          simpa [A, ha] using hea
        have h2 : e = edgeKey u b := by
          simpa [A, hb] using heb
        exact hab (key_left (h1.symm.trans h2))
      · simp [A, ha, hb]
      · simp [A, ha, hb]
      · simp [A, ha, hb]
    have hc (z : Fin n) (hz : z ∈ s) :
        (A z).card = 1 := by simp [A, hz]
    have he (z : Fin n) (hz : z ∉ s) :
        A z = ∅ := by simp [A, hz]
    have hEvent (ω : β → Bool) (z : Fin n) (hz : z ∈ s) :
        ω ∈ cyl (A z) (r z) ↔
          ω (edgeKey u z) = decide (u < z) := by
      simp [cyl, A, r, hz]
    have hcount (ω : β → Bool) :
        cylCount s A r ω =
          D ω u ∩ L i := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        obtain ⟨hs, hze⟩ :=
          (mem_cylCount s A r ω z).mp hz
        have hs' : G.Adj u z ∧ z ∈ L i := by
          simpa [s] using hs
        have hbit := (hEvent ω z hs).mp hze
        have hdmem : z ∈ D ω u :=
          (hD ω u z).mpr ⟨hs'.1, hbit⟩
        exact Finset.mem_inter.mpr ⟨hdmem, hs'.2⟩
      · intro hz
        obtain ⟨hdmem, hi⟩ := Finset.mem_inter.mp hz
        obtain ⟨ha, hbit⟩ := (hD ω u z).mp hdmem
        have hs : z ∈ s := by
          simp [s, ha, hi]
        exact (mem_cylCount s A r ω z).mpr
          ⟨hs, (hEvent ω z hs).mpr hbit⟩
    have hmul (x : ℝ) :
        x * (1 / 2 : ℝ) ^ 1 = x / 2 := by ring
    have hset :
        {ω : β → Bool | t ≤
          |((cylCount s A r ω).card : ℝ) -
            (s.card : ℝ) * (1 / 2 : ℝ) ^ 1|} =
          BL (u, i) := by
      ext ω
      change
        (t ≤ |((cylCount s A r ω).card : ℝ) -
          (s.card : ℝ) * (1 / 2 : ℝ) ^ 1|) ↔
        (t ≤ |((D ω u ∩ L i).card : ℝ) -
          (s.card : ℝ) / 2|)
      rw [hcount ω, hmul]
    rw [← hset]
    exact cyl_tail s A r 1 t ht hd hc he
  have hPath (a : Fin n × Fin n) :
      (cube β).real (BP a) ≤ δ := by
    rcases a with ⟨x, y⟩
    by_cases hxy : x = y
    · have he : BP (x, y) = ∅ := by
        ext ω
        simp [BP, hxy]
      rw [he]
      simp [δ, Real.exp_nonneg]
    · let s := G.neighborFinset x ∩ G.neighborFinset y
      let A (z : Fin n) : Finset β :=
        if z ∈ s then {edgeKey x z, edgeKey z y} else ∅
      let r (z : Fin n) (e : β) : Bool :=
        if e = edgeKey x z then decide (x < z)
        else decide (z < y)
      have hEnds (z : Fin n) (hz : z ∈ s) :
          z ≠ x ∧ z ≠ y := by
        have hz' : G.Adj x z ∧ G.Adj y z := by
          simpa [s] using hz
        exact ⟨(adj_ne hz'.1).symm, (adj_ne hz'.2).symm⟩
      have hkeys (z : Fin n) (hz : z ∈ s) :
          edgeKey x z ≠ edgeKey z y := by
        intro he
        rcases key_cases he with h | h
        · exact (hEnds z hz).1 h.1.symm
        · exact hxy h.1
      have hd : Pairwise fun a b => Disjoint (A a) (A b) := by
        intro a b hab
        by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
        · apply Finset.disjoint_left.mpr
          intro e hea heb
          have hna := hEnds a ha
          have hnb := hEnds b hb
          have h1 : e = edgeKey x a ∨ e = edgeKey a y := by
            simpa [A, ha] using hea
          have h2 : e = edgeKey x b ∨ e = edgeKey b y := by
            simpa [A, hb] using heb
          rcases h1 with h1 | h1
          · rcases h2 with h2 | h2
            · exact hab (key_left (h1.symm.trans h2))
            · rcases key_cases (h1.symm.trans h2) with h | h
              · exact hnb.1 h.1.symm
              · exact hxy h.1
          · rcases h2 with h2 | h2
            · rcases key_cases (h1.symm.trans h2) with h | h
              · exact hna.1 h.1
              · exact hxy h.2.symm
            · rcases key_cases (h1.symm.trans h2) with h | h
              · exact hab h.1
              · exact hna.2 h.1
        · simp [A, ha, hb]
        · simp [A, ha, hb]
        · simp [A, ha, hb]
      have hc (z : Fin n) (hz : z ∈ s) :
          (A z).card = 2 := by
        simp [A, hz, hkeys z hz]
      have he (z : Fin n) (hz : z ∉ s) :
          A z = ∅ := by simp [A, hz]
      have hEvent (ω : β → Bool) (z : Fin n)
          (hz : z ∈ s) :
          ω ∈ cyl (A z) (r z) ↔
            ω (edgeKey x z) = decide (x < z) ∧
            ω (edgeKey z y) = decide (z < y) := by
        change
          (∀ e ∈ A z, ω e = r z e) ↔ _
        constructor
        · intro h
          constructor
          · have h1 := h (edgeKey x z) (by simp [A, hz])
            simpa [r] using h1
          · have h2 := h (edgeKey z y) (by simp [A, hz])
            simpa [r, (hkeys z hz).symm] using h2
        · rintro ⟨h1, h2⟩ e h
          have hh : e = edgeKey x z ∨ e = edgeKey z y := by
            simpa [A, hz] using h
          rcases hh with rfl | rfl
          · simpa [r] using h1
          · simpa [r, (hkeys z hz).symm] using h2
      have hcount (ω : β → Bool) :
          cylCount s A r ω =
            univ.filter (fun z =>
              z ∈ D ω x ∧ y ∈ D ω z) := by
        ext z
        rw [mem_cylCount, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hD]
        constructor
        · rintro ⟨hz, hze⟩
          have hz' : G.Adj x z ∧ G.Adj y z := by
            simpa [s] using hz
          obtain ⟨h1, h2⟩ := (hEvent ω z hz).1 hze
          exact ⟨⟨hz'.1, h1⟩, ⟨G.adj_symm hz'.2, h2⟩⟩
        · rintro ⟨⟨h1, hb1⟩, ⟨h2, hb2⟩⟩
          have h2' : G.Adj y z := G.adj_symm h2
          have hz : z ∈ s := by simp [s, h1, h2']
          exact ⟨hz, (hEvent ω z hz).2 ⟨hb1, hb2⟩⟩
      have hmul (z : ℝ) :
          z * (1 / 2 : ℝ) ^ 2 = z / 4 := by ring
      have hset :
          {ω : β → Bool | t ≤
            |((cylCount s A r ω).card : ℝ) -
              (s.card : ℝ) * (1 / 2 : ℝ) ^ 2|} =
            BP (x, y) := by
        ext ω
        change
          (t ≤ |((cylCount s A r ω).card : ℝ) -
            (s.card : ℝ) * (1 / 2 : ℝ) ^ 2|) ↔
          (x ≠ y ∧ t ≤
            |((univ.filter fun z =>
              z ∈ D ω x ∧ y ∈ D ω z).card : ℝ) -
              (s.card : ℝ) / 4|)
        rw [hcount ω, hmul]
        exact ⟨fun h => ⟨hxy, h⟩, fun h => h.2⟩
      rw [← hset]
      exact cyl_tail s A r 2 t ht hd hc he
  let bad : Set (β → Bool) :=
    (⋃ a : Fin n × I, BL a) ∪
      (⋃ a : Fin n × Fin n, BP a)
  have hbad :
      (cube β).real bad ≤
        ((n * Fintype.card I + n * n : ℕ) : ℝ) * δ := by
    calc
      (cube β).real bad ≤
          (cube β).real (⋃ a, BL a) +
          (cube β).real (⋃ a, BP a) :=
        measureReal_union_le _ _
      _ ≤
          (∑ a, (cube β).real (BL a)) +
          (∑ a, (cube β).real (BP a)) :=
        add_le_add
          (measureReal_iUnion_fintype_le BL)
          (measureReal_iUnion_fintype_le BP)
      _ ≤
          (∑ _a : Fin n × I, δ) +
          (∑ _a : Fin n × Fin n, δ) := by
        exact add_le_add
          (Finset.sum_le_sum fun a _ => hLocal a)
          (Finset.sum_le_sum fun a _ => hPath a)
      _ = _ := by
        simp [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul] <;>
          ring
  have hbudget :
      ((n * Fintype.card I + n * n : ℕ) : ℝ) * δ < 1 := by
    simpa [δ, mul_assoc] using budget
  have hne : bad ≠ Set.univ := by
    intro he
    rw [he] at hbad
    have hu : (cube β).real Set.univ = 1 := by
      simp [measureReal_def]
    rw [hu] at hbad
    linarith only [hbad, hbudget]
  obtain ⟨ω, hω⟩ : ∃ ω : β → Bool, ω ∉ bad := by
    by_contra h
    apply hne
    ext ω
    constructor
    · intro _
      exact Set.mem_univ ω
    · intro _
      by_contra hw
      exact h ⟨ω, hw⟩
  refine ⟨D ω, asym ω, cover ω, ?_, ?_⟩
  · intro u i
    apply lt_of_not_ge
    intro h
    apply hω
    change
      ω ∈ (⋃ a : Fin n × I, BL a) ∨
        ω ∈ (⋃ a : Fin n × Fin n, BP a)
    exact Or.inl
      (Set.mem_iUnion.mpr ⟨(u, i), h⟩)
  · intro x y hxy
    apply lt_of_not_ge
    intro h
    apply hω
    change
      ω ∈ (⋃ a : Fin n × I, BL a) ∨
        ω ∈ (⋃ a : Fin n × Fin n, BP a)
    exact Or.inr
      (Set.mem_iUnion.mpr ⟨(x, y), ⟨hxy, h⟩⟩)
