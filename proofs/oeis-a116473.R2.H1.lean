import OMAReductions.R_oeis_a116473_R2

namespace OMA.Aux116473

def subsLE : List ℕ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | w :: l, j => [] :: (List.range (min j w)).flatMap (fun i => (subsLE l (i+1)).map (List.cons (i+1)))

lemma take_map_range_sum (f : ℕ → ℕ) (w j : ℕ) :
    (((List.range (w+1)).map f).take (j+1)).sum
      = f 0 + ((List.range (min j w)).map (fun i => f (i+1))).sum := by
  have e : ((List.range (w+1)).map f).take (j+1) = (List.range (min j w + 1)).map f := by
    rw [show min j w + 1 = min (j+1) (w+1) by omega, ← List.take_range]
    first
      | rw [List.map_take]
      | rw [List.take_map]
      | simp
  rw [e, List.range_succ_eq_map]
  simp [Function.comp_def]

lemma pcount (p : List ℕ → List ℕ) (p0 : p [] = [1])
    (ps : ∀ w l, p (w :: l) = (List.range (w+1)).map fun j => ((p l).take (j+1)).sum) :
    ∀ l j, ((p l).take (j+1)).sum = (subsLE l j).length := by
  intro l
  induction l with
  | nil => intro j; simp [p0, subsLE]
  | cons w l ih =>
    intro j
    have h0 : (subsLE l 0).length = 1 := by cases l <;> simp [subsLE]
    rw [ps, take_map_range_sum]
    simp only [ih, h0, subsLE, List.length_cons, List.length_flatMap, List.length_map]
    omega

lemma mem_subsLE : ∀ (l : List ℕ) (j : ℕ) (t : List ℕ), t ∈ subsLE l j ↔
    (t.Pairwise (· ≥ ·) ∧ (∀ x ∈ t, 0 < x) ∧ (∀ i, t.getD i 0 ≤ l.getD i 0) ∧ ∀ x ∈ t, x ≤ j) := by
  intro l
  induction l with
  | nil =>
    intro j t
    simp only [subsLE, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨-, hp, hd, -⟩
      cases t with
      | nil => rfl
      | cons a t =>
        have h1 := hd 0
        have h2 := hp a (by simp)
        simp only [List.getD_cons_zero, List.getD_nil] at h1
        omega
  | cons w l ih =>
    intro j t
    cases t with
    | nil => simp [subsLE]
    | cons a t =>
      simp only [subsLE, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
        reduceCtorEq, List.cons_ne_nil, false_or]
      constructor
      · rintro ⟨i, hi, b, hb, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        obtain ⟨hpw, hpos, hdom, hle⟩ := (ih _ _).mp hb
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => hle x hx, hpw⟩, ?_, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | hx
          · omega
          · exact hpos x hx
        · intro k
          cases k with
          | zero => simp only [List.getD_cons_zero]; omega
          | succ k => simp only [List.getD_cons_succ]; exact hdom k
        · intro x hx
          rcases hx with rfl | hx
          · omega
          · have := hle x hx; omega
      · rintro ⟨hpw, hpos, hdom, hle⟩
        have ha : 0 < a := hpos a (by simp)
        have haj : a ≤ j := hle a (by simp)
        have hpc := List.pairwise_cons.mp hpw
        obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
        have haw := hdom 0
        simp only [List.getD_cons_zero] at haw
        refine ⟨i, by omega, t, ?_, rfl⟩
        rw [ih]
        refine ⟨hpc.2, fun x hx => hpos x (Or.inr hx), fun k => ?_, fun x hx => hpc.1 x hx⟩
        have h := hdom (k+1)
        simp only [List.getD_cons_succ] at h
        exact h

lemma nodup_subsLE : ∀ (l : List ℕ) (j : ℕ), (subsLE l j).Nodup := by
  intro l
  induction l with
  | nil => intro j; simp [subsLE]
  | cons w l ih =>
    intro j
    simp only [subsLE]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp [List.mem_flatMap]
    · refine List.nodup_flatMap.mpr ⟨fun i _ => List.Nodup.map List.cons_injective (ih (i+1)), ?_⟩
      refine List.Nodup.pairwise_of_forall_ne List.nodup_range ?_
      intro a _ b _ hab x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨u, -, rfl⟩ := hx
      obtain ⟨v, -, hv⟩ := hy
      exact hab (by have := (List.cons.inj hv).1; omega)

lemma le_head (t l : List ℕ) (hpw : t.Pairwise (· ≥ ·)) (hd : ∀ i, t.getD i 0 ≤ l.getD i 0) :
    ∀ x ∈ t, x ≤ l.headD 0 := by
  intro x hx
  cases t with
  | nil => simp at hx
  | cons a t =>
    have h0 := hd 0
    have hl : l.getD 0 0 = l.headD 0 := by cases l <;> first | rfl | simp
    simp only [List.getD_cons_zero] at h0
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := (List.pairwise_cons.mp hpw).1 x hx
      omega

lemma le_iff_rowLen (ν μ : YoungDiagram) : ν ≤ μ ↔ ∀ i, ν.rowLen i ≤ μ.rowLen i := by
  constructor
  · intro h i
    rcases Nat.lt_or_ge (μ.rowLen i) (ν.rowLen i) with hc | hc
    · have h1 : (i, μ.rowLen i) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hc
      have h2 : (i, μ.rowLen i) ∈ μ := by
        first | exact h h1 | exact YoungDiagram.cells_subset_iff.mpr h h1
      exact absurd (YoungDiagram.mem_iff_lt_rowLen.mp h2) (lt_irrefl _)
    · exact hc
  · intro h
    rintro ⟨i, k⟩ hc
    exact YoungDiagram.mem_iff_lt_rowLen.mpr
      ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (h i))

lemma rowLen_eq_getD (μ : YoungDiagram) (i : ℕ) : μ.rowLen i = μ.rowLens.getD i 0 := by
  by_cases hi : i < μ.colLen 0
  · first
      | simp [YoungDiagram.rowLens, hi]
      | (rw [List.getD_eq_getElem _ _ (by simpa [YoungDiagram.rowLens] using hi)]
         simp [YoungDiagram.rowLens])
  · have h0 : μ.rowLen i = 0 := by
      by_contra hc
      exact hi (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hc)))
    simp [YoungDiagram.rowLens, hi, h0]

theorem h1_proof : OMA.R_oeis_a116473_R2.H1 := by
  intro p p0 ps μ
  have key := pcount p p0 ps μ.rowLens (μ.rowLens.headD 0)
  have hlen : (p μ.rowLens).length = μ.rowLens.headD 0 + 1 := by
    generalize μ.rowLens = r
    cases r <;> simp [ps, p0]
  rw [List.take_of_length_le (le_of_eq hlen)] at key
  rw [key]
  have hinj : Function.Injective YoungDiagram.rowLens := fun a b h =>
    YoungDiagram.equivListRowLens.injective (Subtype.ext h)
  have hset : YoungDiagram.rowLens '' {ν : YoungDiagram | ν ≤ μ}
      = ((subsLE μ.rowLens (μ.rowLens.headD 0)).toFinset : Set (List ℕ)) := by
    ext t
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    rw [mem_subsLE]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      have hs : ν.rowLens.SortedGE := by
        first | exact YoungDiagram.rowLens_sorted ν | exact (YoungDiagram.equivListRowLens ν).2.1
      have hp : ∀ x ∈ ν.rowLens, 0 < x := by
        first | exact YoungDiagram.pos_of_mem_rowLens ν | exact (YoungDiagram.equivListRowLens ν).2.2
      have hd : ∀ i, ν.rowLens.getD i 0 ≤ μ.rowLens.getD i 0 := by
        intro i
        rw [← rowLen_eq_getD ν i, ← rowLen_eq_getD μ i]
        exact (le_iff_rowLen ν μ).mp hν i
      exact ⟨hs.pairwise, hp, hd, le_head _ _ hs.pairwise hd⟩
    · rintro ⟨hpw, hp, hd, -⟩
      obtain ⟨ν, hν⟩ : ∃ ν : YoungDiagram, ν.rowLens = t :=
        ⟨YoungDiagram.ofRowLens t hpw.sortedGE, YoungDiagram.rowLens_ofRowLens_eq_self hp⟩
      refine ⟨ν, ?_, hν⟩
      rw [le_iff_rowLen]
      intro i
      rw [rowLen_eq_getD ν i, rowLen_eq_getD μ i, hν]
      exact hd i
  show Set.ncard {ν : YoungDiagram | ν ≤ μ} = _
  rw [← Set.ncard_image_of_injective _ hinj, hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (nodup_subsLE _ _)]

end OMA.Aux116473

theorem OMA.solution : OMA.R_oeis_a116473_R2.H1 := by
  exact OMA.Aux116473.h1_proof
