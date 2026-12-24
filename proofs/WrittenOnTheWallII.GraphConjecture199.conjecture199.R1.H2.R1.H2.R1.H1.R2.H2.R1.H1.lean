import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @zepedroc
-- H1 := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]     (color : V → Fin 5) (m : ℕ), 0 < m →     (∀ i : Fin 5, (univ.filter fun x => color x = i).card = m) →     (∀ a, m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color b = color a + 1).card ∧       m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color a = color b + 1).card) →     ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-
Proof outline. The Hall marriage theorem gives an injective successor map f along the
forward arcs (a to b with G.Adj a b and color b = color a + 1), so the
vertices split into m rows x, f x, ..., f^[4] x with x of colour 0. The rows
form a digraph (row x to row y when f^[4] x is adjacent to y) in which every
row has more than m / 2 out-neighbours and in-neighbours, and such a digraph
has a spanning directed path by a longest-path counting argument.
Concatenating the rows in that order gives the Hamiltonian path.
-/

/- A directed path of length k inside S, given as a sequence. -/
private def PnIsDP {α : Type} (S : Finset α) (E : α → α → Prop) (g : ℕ → α) (k : ℕ) : Prop :=
  (∀ i, i < k → g i ∈ S) ∧ (∀ i, i < k → ∀ j, j < k → g i = g j → i = j) ∧
    ∀ i, i + 1 < k → E (g i) (g (i + 1))

/- Entry points A and exit points B of a longest path: every entry point is
followed by a window of l positions without exit points. -/
private theorem pn_window_count (A B : Finset ℕ) (k l : ℕ) (hl : 1 ≤ l)
    (hA : ∀ a ∈ A, a ≤ k) (hB : ∀ b ∈ B, b ≤ k) (hk : k ∈ B) (hne : A.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b → a + l ≤ b) :
    A.card + B.card + l ≤ k + 2 := by
  obtain ⟨p, hpA, hpmax⟩ := A.exists_max_image id hne
  have hpl : p + l ≤ k := h p hpA k hk (hA p hpA)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have := h a ha a hb le_rfl
    omega
  have hW : Disjoint (A ∪ B) (Finset.Ioo p (p + l)) := by
    rw [Finset.disjoint_left]
    intro x hx hw
    rw [Finset.mem_Ioo] at hw
    rcases Finset.mem_union.mp hx with ha | hb
    · have := hpmax x ha
      simp only [id] at this
      omega
    · have := h p hpA x hb (by omega)
      omega
  have hsub : A ∪ B ∪ Finset.Ioo p (p + l) ⊆ Finset.range (k + 1) := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with ha | hb
      · have := hA x ha
        omega
      · have := hB x hb
        omega
    · rw [Finset.mem_Ioo] at hx
      omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hW, Finset.card_union_of_disjoint hAB, Finset.card_range,
    Nat.card_Ioo] at hc
  omega

private theorem pn_card_image {α : Type} [DecidableEq α] (g : ℕ → α) (k : ℕ)
    (h : ∀ i, i < k → ∀ j, j < k → g i = g j → i = j) :
    ((Finset.range k).image g).card = k := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact h i (Finset.mem_range.mp (Finset.mem_coe.mp hi)) j
    (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hij

/- A digraph on S in which every vertex has more than half of S as
out-neighbours and as in-neighbours (loops allowed) has a spanning path.
Take a longest path P and a longest path Q avoiding P; the in-neighbours of
the head of Q and the out-neighbours of its tail are counted along P. -/
private theorem pn_dirac_path {α : Type} [DecidableEq α] (S : Finset α) (E : α → α → Prop)
    (Nout Nin : α → Finset α) (a₀ : α)
    (hNout : ∀ a ∈ S, ∀ b ∈ Nout a, b ∈ S ∧ E a b)
    (hNin : ∀ a ∈ S, ∀ b ∈ Nin a, b ∈ S ∧ E b a)
    (hout : ∀ a ∈ S, S.card < 2 * (Nout a).card)
    (hin : ∀ a ∈ S, S.card < 2 * (Nin a).card) :
    ∃ g : ℕ → α, PnIsDP S E g S.card := by
  classical
  have bound : ∀ g k, PnIsDP S E g k → k ≤ S.card := by
    intro g k hg
    rw [← pn_card_image g k hg.2.1]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hg.1 i (Finset.mem_range.mp hi)
  obtain ⟨k, ⟨f, hf⟩, hmax⟩ :
      ∃ k, (∃ f, PnIsDP S E f k) ∧ ∀ k', (∃ f, PnIsDP S E f k') → k' ≤ k := by
    have h0 : ∃ f, PnIsDP S E f 0 :=
      ⟨fun _ => a₀, by intro i hi; omega, by intro i hi; omega, by intro i hi; omega⟩
    refine ⟨Nat.findGreatest (fun k => ∃ f, PnIsDP S E f k) S.card,
      Nat.findGreatest_spec (P := fun k => ∃ f, PnIsDP S E f k) (Nat.zero_le _) h0, ?_⟩
    rintro k' ⟨f', hf'⟩
    exact Nat.le_findGreatest (bound f' k' hf') ⟨f', hf'⟩
  by_cases hk : k = S.card
  · exact ⟨f, hk ▸ hf⟩
  exfalso
  have hklt : k < S.card := lt_of_le_of_ne (bound f k hf) hk
  obtain ⟨a, haS, haP⟩ : ∃ a ∈ S, a ∉ (Finset.range k).image f := by
    by_contra hcon
    have hsub : S ⊆ (Finset.range k).image f := fun x hx => by
      by_contra hx'
      exact hcon ⟨x, hx, hx'⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Finset.range k) (f := f)
    rw [Finset.card_range] at h2
    omega
  obtain ⟨l, ⟨hl1, q, hq, hdisj⟩, hlmax⟩ :
      ∃ l, (1 ≤ l ∧ ∃ q, PnIsDP S E q l ∧ ∀ i, i < l → ∀ j, j < k → q i ≠ f j) ∧
        ∀ l', (1 ≤ l' ∧ ∃ q, PnIsDP S E q l' ∧ ∀ i, i < l' → ∀ j, j < k → q i ≠ f j) →
          l' ≤ l := by
    have h1 : 1 ≤ 1 ∧ ∃ q, PnIsDP S E q 1 ∧ ∀ i, i < 1 → ∀ j, j < k → q i ≠ f j := by
      refine ⟨le_rfl, fun _ => a, ⟨fun _ _ => haS, by intro i hi j hj _; omega,
        by intro i hi; omega⟩, ?_⟩
      intro i _ j hj e
      exact haP (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, e.symm⟩)
    refine ⟨Nat.findGreatest
      (fun l => 1 ≤ l ∧ ∃ q, PnIsDP S E q l ∧ ∀ i, i < l → ∀ j, j < k → q i ≠ f j) S.card,
      Nat.findGreatest_spec
        (P := fun l => 1 ≤ l ∧ ∃ q, PnIsDP S E q l ∧ ∀ i, i < l → ∀ j, j < k → q i ≠ f j)
        (by omega) h1, ?_⟩
    rintro l' ⟨hl', q', hq', hd'⟩
    exact Nat.le_findGreatest (bound q' l' hq') ⟨hl', q', hq', hd'⟩
  -- replacing a segment of P by Q never gives a longer path
  have key : ∀ i j, i ≤ j → j ≤ k → (i = 0 ∨ E (f (i - 1)) (q 0)) →
      (j = k ∨ E (q (l - 1)) (f j)) → i + l ≤ j := by
    intro i j hij hjk hi hj
    by_contra hlt
    let g : ℕ → α := fun n =>
      if n < i then f n else if n < i + l then q (n - i) else f (n - (i + l) + j)
    have hg1 : ∀ n, n < i → g n = f n := fun n hn => if_pos hn
    have hg2 : ∀ n, i ≤ n → n < i + l → g n = q (n - i) := fun n h1 h2 => by
      simp only [g]
      rw [if_neg (by omega), if_pos h2]
    have hg3 : ∀ n, i + l ≤ n → g n = f (n - (i + l) + j) := fun n h1 => by
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega)]
    have hg : PnIsDP S E g (i + l + (k - j)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro n hn
        rcases lt_or_ge n i with h1 | h1
        · rw [hg1 n h1]
          exact hf.1 n (by omega)
        rcases lt_or_ge n (i + l) with h2 | h2
        · rw [hg2 n h1 h2]
          exact hq.1 _ (by omega)
        · rw [hg3 n h2]
          exact hf.1 _ (by omega)
      · intro n hn n' hn' he
        rcases lt_or_ge n i with h1 | h1
        · rw [hg1 n h1] at he
          rcases lt_or_ge n' i with h1' | h1'
          · rw [hg1 n' h1'] at he
            exact hf.2.1 n (by omega) n' (by omega) he
          rcases lt_or_ge n' (i + l) with h2' | h2'
          · rw [hg2 n' h1' h2'] at he
            exact absurd he.symm (hdisj _ (by omega) _ (by omega))
          · rw [hg3 n' h2'] at he
            have := hf.2.1 n (by omega) _ (by omega) he
            omega
        rcases lt_or_ge n (i + l) with h2 | h2
        · rw [hg2 n h1 h2] at he
          rcases lt_or_ge n' i with h1' | h1'
          · rw [hg1 n' h1'] at he
            exact absurd he (hdisj _ (by omega) _ (by omega))
          rcases lt_or_ge n' (i + l) with h2' | h2'
          · rw [hg2 n' h1' h2'] at he
            have := hq.2.1 _ (by omega) _ (by omega) he
            omega
          · rw [hg3 n' h2'] at he
            exact absurd he (hdisj _ (by omega) _ (by omega))
        · rw [hg3 n h2] at he
          rcases lt_or_ge n' i with h1' | h1'
          · rw [hg1 n' h1'] at he
            have := hf.2.1 _ (by omega) n' (by omega) he
            omega
          rcases lt_or_ge n' (i + l) with h2' | h2'
          · rw [hg2 n' h1' h2'] at he
            exact absurd he.symm (hdisj _ (by omega) _ (by omega))
          · rw [hg3 n' h2'] at he
            have := hf.2.1 _ (by omega) _ (by omega) he
            omega
      · intro n hn
        rcases lt_or_ge (n + 1) i with h1 | h1
        · rw [hg1 n (by omega), hg1 (n + 1) h1]
          exact hf.2.2 n (by omega)
        rcases eq_or_lt_of_le h1 with h1e | h1l
        · rw [hg1 n (by omega), hg2 (n + 1) (by omega) (by omega)]
          rcases hi with hi | hi
          · omega
          · have e1 : i - 1 = n := by omega
            have e2 : n + 1 - i = 0 := by omega
            rw [e1] at hi
            rw [e2]
            exact hi
        rcases lt_or_ge (n + 1) (i + l) with h2 | h2
        · rw [hg2 n (by omega) (by omega), hg2 (n + 1) (by omega) h2]
          have e : n + 1 - i = n - i + 1 := by omega
          rw [e]
          exact hq.2.2 (n - i) (by omega)
        rcases eq_or_lt_of_le h2 with h2e | h2l
        · rw [hg2 n (by omega) (by omega), hg3 (n + 1) (by omega)]
          rcases hj with hj | hj
          · omega
          · have e1 : n - i = l - 1 := by omega
            have e2 : n + 1 - (i + l) + j = j := by omega
            rw [e1, e2]
            exact hj
        · rw [hg3 n (by omega), hg3 (n + 1) (by omega)]
          have e : n + 1 - (i + l) + j = n - (i + l) + j + 1 := by omega
          rw [e]
          exact hf.2.2 _ (by omega)
    have := hmax _ ⟨g, hg⟩
    omega
  have hq0S : q 0 ∈ S := hq.1 0 (by omega)
  have hqlS : q (l - 1) ∈ S := hq.1 (l - 1) (by omega)
  let I := (Finset.range k).filter fun n => f n ∈ Nin (q 0)
  let O := (Finset.range k).filter fun n => f n ∈ Nout (q (l - 1))
  have hinb : Nin (q 0) ⊆ (Finset.range l).image q ∪ I.image f := by
    intro u hu
    obtain ⟨huS, huE⟩ := hNin _ hq0S u hu
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    obtain ⟨hnq, hnf⟩ := hnot
    have hq' : ∀ n, n < l → q n ≠ u := fun n hn e =>
      hnq (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, e⟩)
    have hf' : ∀ n, n < k → f n ≠ u := fun n hn e =>
      hnf (Finset.mem_image.mpr
        ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, e ▸ hu⟩, e⟩)
    have hlong := hlmax (l + 1) ⟨by omega, fun n => if n = 0 then u else q (n - 1),
      ⟨?_, ?_, ?_⟩, ?_⟩
    · omega
    · intro n hn
      by_cases h0 : n = 0
      · simp only [h0, if_true]
        exact huS
      · simp only [h0, if_false]
        exact hq.1 _ (by omega)
    · intro n hn n' hn' he
      by_cases h0 : n = 0 <;> by_cases h0' : n' = 0
      · omega
      · simp only [h0, h0', if_true, if_false] at he
        exact absurd he.symm (hq' _ (by omega))
      · simp only [h0, h0', if_true, if_false] at he
        exact absurd he (hq' _ (by omega))
      · simp only [h0, h0', if_false] at he
        have := hq.2.1 _ (by omega) _ (by omega) he
        omega
    · intro n hn
      by_cases h0 : n = 0
      · subst h0
        simpa using huE
      · have h1 : n + 1 ≠ 0 := by omega
        simp only [h0, h1, if_false]
        have e : n + 1 - 1 = n - 1 + 1 := by omega
        rw [e]
        exact hq.2.2 (n - 1) (by omega)
    · intro n hn j hj
      by_cases h0 : n = 0
      · simp only [h0, if_true]
        exact fun e => hf' j hj e.symm
      · simp only [h0, if_false]
        exact hdisj _ (by omega) j hj
  have houtb : Nout (q (l - 1)) ⊆ (Finset.range l).image q ∪ O.image f := by
    intro u hu
    obtain ⟨huS, huE⟩ := hNout _ hqlS u hu
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    obtain ⟨hnq, hnf⟩ := hnot
    have hq' : ∀ n, n < l → q n ≠ u := fun n hn e =>
      hnq (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, e⟩)
    have hf' : ∀ n, n < k → f n ≠ u := fun n hn e =>
      hnf (Finset.mem_image.mpr
        ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, e ▸ hu⟩, e⟩)
    have hlong := hlmax (l + 1) ⟨by omega, fun n => if n < l then q n else u,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · omega
    · intro n hn
      by_cases h0 : n < l
      · simp only [h0, if_true]
        exact hq.1 _ h0
      · simp only [h0, if_false]
        exact huS
    · intro n hn n' hn' he
      by_cases h0 : n < l <;> by_cases h0' : n' < l
      · simp only [h0, h0', if_true] at he
        exact hq.2.1 _ h0 _ h0' he
      · simp only [h0, h0', if_true, if_false] at he
        exact absurd he (hq' _ h0)
      · simp only [h0, h0', if_true, if_false] at he
        exact absurd he.symm (hq' _ h0')
      · omega
    · intro n hn
      by_cases h1 : n + 1 < l
      · have h0 : n < l := by omega
        simp only [h0, h1, if_true]
        exact hq.2.2 n h1
      · have h0 : n < l := by omega
        simp only [h0, h1, if_true, if_false]
        have e : n = l - 1 := by omega
        rw [e]
        exact huE
    · intro n hn j hj
      by_cases h0 : n < l
      · simp only [h0, if_true]
        exact hdisj _ h0 j hj
      · simp only [h0, if_false]
        exact fun e => hf' j hj e.symm
  have hIc : (Nin (q 0)).card ≤ l + I.card := by
    have h1 := Finset.card_le_card hinb
    have h2 := Finset.card_union_le ((Finset.range l).image q) (I.image f)
    have h3 := Finset.card_image_le (s := Finset.range l) (f := q)
    have h4 := Finset.card_image_le (s := I) (f := f)
    rw [Finset.card_range] at h3
    omega
  have hOc : (Nout (q (l - 1))).card ≤ l + O.card := by
    have h1 := Finset.card_le_card houtb
    have h2 := Finset.card_union_le ((Finset.range l).image q) (O.image f)
    have h3 := Finset.card_image_le (s := Finset.range l) (f := q)
    have h4 := Finset.card_image_le (s := O) (f := f)
    rw [Finset.card_range] at h3
    omega
  let A := insert 0 (I.image fun n => n + 1)
  let B := insert k O
  have hAc : A.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (add_left_injective 1)]
    simp
  have hBc : B.card = O.card + 1 := by
    rw [Finset.card_insert_of_notMem]
    simp [O]
  have hwin : A.card + B.card + l ≤ k + 2 := by
    apply pn_window_count A B k l hl1
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        omega
    · exact Finset.mem_insert_self _ _
    · exact ⟨0, Finset.mem_insert_self _ _⟩
    · intro x hx y hy hxy
      have hyk : y ≤ k := by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact le_rfl
        · have := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
          omega
      refine key x y hxy hyk ?_ ?_
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
          right
          rw [Nat.add_sub_cancel]
          exact (hNin _ hq0S _ (Finset.mem_filter.mp hn).2).2
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (hNout _ hqlS _ (Finset.mem_filter.mp hy).2).2
  have hkl : k + l ≤ S.card := by
    have hd : Disjoint ((Finset.range k).image f) ((Finset.range l).image q) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hy
      exact hdisj j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi) hji
    have hsub : (Finset.range k).image f ∪ (Finset.range l).image q ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hf.1 i (Finset.mem_range.mp hi)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hq.1 i (Finset.mem_range.mp hi)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, pn_card_image f k hf.2.1,
      pn_card_image q l hq.2.1] at hc
    exact hc
  have h1 := hin (q 0) hq0S
  have h2 := hout (q (l - 1)) hqlS
  omega

/- A sequence of vertices with consecutive terms adjacent is the support of a walk. -/
private theorem pn_walk_of_seq {V : Type} (G : SimpleGraph V) (w : ℕ → V) :
    ∀ k, (∀ n, n < k → G.Adj (w n) (w (n + 1))) →
      ∃ p : G.Walk (w 0) (w k), p.support = (List.range (k + 1)).map w := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ k ih =>
    intro h
    obtain ⟨p, hp⟩ := ih (fun n hn => h n (by omega))
    refine ⟨p.concat (h k (by omega)), ?_⟩
    rw [SimpleGraph.Walk.support_concat, hp, List.range_succ (n := k + 1), List.map_append]
    simp

private theorem pn_pentagon {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (color : V → Fin 5) (m : ℕ) (R L : V → Finset V) (C : Fin 5 → Finset V)
    (hC : ∀ i x, x ∈ C i ↔ color x = i)
    (hR : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (hL : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hm : 0 < m) (hcard : ∀ i, (C i).card = m)
    (hdR : ∀ a, m + 2 ≤ 2 * (R a).card) (hdL : ∀ a, m + 2 ≤ 2 * (L a).card) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  -- Hall: a system of distinct successors along forward arcs
  have hall : ∀ s : Finset V, s.card ≤ (s.biUnion R).card := by
    intro s
    have key : ∀ i : Fin 5, (s.filter fun x => color x = i).card ≤
        ((s.biUnion R).filter fun x => color x = i + 1).card := by
      intro i
      rcases Finset.eq_empty_or_nonempty (s.filter fun x => color x = i) with he | ⟨a, ha⟩
      · rw [he]
        simp
      obtain ⟨has, hai⟩ := Finset.mem_filter.mp ha
      have hRa : R a ⊆ (s.biUnion R).filter fun x => color x = i + 1 := by
        intro b hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, has, hb⟩, ?_⟩
        rw [((hR a b).mp hb).2, hai]
      have h1 := Finset.card_le_card hRa
      by_cases hle : (s.filter fun x => color x = i).card ≤ (R a).card
      · exact hle.trans h1
      have hle' := Nat.lt_of_not_le hle
      have hsub : (s.filter fun x => color x = i) ⊆ C i := fun x hx =>
        (hC i x).mpr (Finset.mem_filter.mp hx).2
      have hfull : C (i + 1) ⊆ (s.biUnion R).filter fun x => color x = i + 1 := by
        intro b hb
        have hbc := (hC _ b).mp hb
        have hLb : L b ⊆ C i := by
          intro x hx
          have hx2 := ((hL b x).mp hx).2
          rw [hbc] at hx2
          exact (hC i x).mpr (add_right_cancel hx2).symm
        have hcu := Finset.card_le_card (Finset.union_subset hLb hsub)
        have hci := Finset.card_inter_add_card_union (L b) (s.filter fun x => color x = i)
        have hb1 := hdL b
        have ha1 := hdR a
        rw [hcard] at hcu
        have hpos : 0 < (L b ∩ s.filter fun x => color x = i).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        obtain ⟨hxL, hxs⟩ := Finset.mem_inter.mp hx
        obtain ⟨hadj, hcx⟩ := (hL b x).mp hxL
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨x, (Finset.mem_filter.mp hxs).1, (hR x b).mpr ⟨hadj.symm, hcx⟩⟩, hbc⟩
      have h2 := Finset.card_le_card hfull
      have h3 := Finset.card_le_card hsub
      rw [hcard] at h2 h3
      exact h3.trans h2
    calc s.card = ∑ i : Fin 5, (s.filter fun x => color x = i).card :=
          Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
      _ ≤ ∑ i : Fin 5, ((s.biUnion R).filter fun x => color x = i + 1).card :=
          Finset.sum_le_sum fun i _ => key i
      _ = ∑ j : Fin 5, ((s.biUnion R).filter fun x => color x = j).card :=
          Equiv.sum_comp (Equiv.addRight (1 : Fin 5))
            (fun j => ((s.biUnion R).filter fun x => color x = j).card)
      _ = (s.biUnion R).card :=
          (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)).symm
  obtain ⟨f, hfinj, hfR⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective R).mp hall
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  have hfadj : ∀ x, G.Adj x (f x) := fun x => ((hR x (f x)).mp (hfR x)).1
  have hfcol : ∀ x, color (f x) = color x + 1 := fun x => ((hR x (f x)).mp (hfR x)).2
  have hstep : ∀ r : ℕ, (⟨r % 5, Nat.mod_lt r (by norm_num)⟩ : Fin 5) + 1 =
      ⟨(r + 1) % 5, Nat.mod_lt (r + 1) (by norm_num)⟩ := by
    intro r
    apply Fin.ext
    rw [Fin.val_add]
    simp only [Fin.val_one]
    omega
  have hcol : ∀ r x, color (f^[r] x) =
      color x + (⟨r % 5, Nat.mod_lt r (by norm_num)⟩ : Fin 5) := by
    intro r
    induction r with
    | zero =>
      intro x
      have hz : (⟨0 % 5, Nat.mod_lt 0 (by norm_num)⟩ : Fin 5) = 0 := by decide
      rw [hz, add_zero]
      rfl
    | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply', hfcol, ih, add_assoc, hstep]
  have h4 : ∀ x ∈ C 0, color (f^[4] x) = 4 := by
    intro x hx
    rw [hcol, (hC 0 x).mp hx]
    decide
  obtain ⟨a₀, ha₀⟩ : (C 0).Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hm)
  -- order the m rows x, f x, ..., f^[4] x
  obtain ⟨g, hgS, hginj, hgE⟩ := pn_dirac_path (C 0) (fun x y => G.Adj (f^[4] x) y)
    (fun x => R (f^[4] x)) (fun y => (C 0).filter fun x => f^[4] x ∈ L y) a₀
    (by
      intro a ha b hb
      obtain ⟨hadj, hc⟩ := (hR _ _).mp hb
      refine ⟨(hC 0 b).mpr ?_, hadj⟩
      rw [hc, h4 a ha]
      decide)
    (by
      intro a ha b hb
      obtain ⟨hbS, hbL⟩ := Finset.mem_filter.mp hb
      exact ⟨hbS, ((hL _ _).mp hbL).1.symm⟩)
    (by
      intro a ha
      have := hdR (f^[4] a)
      rw [hcard]
      omega)
    (by
      intro a ha
      have hsub : L a ⊆ ((C 0).filter fun x => f^[4] x ∈ L a).image f^[4] := by
        intro z hz
        obtain ⟨x, rfl⟩ := (hfsurj.iterate 4) z
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨(hC 0 x).mpr ?_, hz⟩, rfl⟩
        have hc := ((hL _ _).mp hz).2
        rw [(hC 0 a).mp ha, hcol] at hc
        revert hc
        generalize color x = c
        revert c
        decide
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_image_le (s := (C 0).filter fun x => f^[4] x ∈ L a) (f := f^[4])
      have h3 := hdL a
      rw [hcard]
      omega)
  rw [hcard] at hgS hginj hgE
  let w : ℕ → V := fun n => f^[n % 5] (g (n / 5))
  have hwcol : ∀ n, n < 5 * m →
      color (w n) = (⟨n % 5 % 5, Nat.mod_lt (n % 5) (by norm_num)⟩ : Fin 5) := by
    intro n hn
    simp only [w]
    rw [hcol, (hC 0 _).mp (hgS (n / 5) (by omega)), zero_add]
  have hwadj : ∀ n, n < 5 * m - 1 → G.Adj (w n) (w (n + 1)) := by
    intro n hn
    by_cases h5 : n % 5 = 4
    · have e1 : (n + 1) % 5 = 0 := by omega
      have e2 : (n + 1) / 5 = n / 5 + 1 := by omega
      simp only [w]
      rw [e1, e2, h5]
      exact hgE (n / 5) (by omega)
    · have e1 : (n + 1) % 5 = n % 5 + 1 := by omega
      have e2 : (n + 1) / 5 = n / 5 := by omega
      simp only [w]
      rw [e1, e2, Function.iterate_succ_apply']
      exact hfadj _
  have hwinj : ∀ n, n < 5 * m → ∀ n', n' < 5 * m → w n = w n' → n = n' := by
    intro n hn n' hn' he
    have hc := congrArg color he
    rw [hwcol n hn, hwcol n' hn'] at hc
    have hmod : n % 5 = n' % 5 := by
      have := congrArg Fin.val hc
      simp only at this
      omega
    simp only [w] at he
    rw [hmod] at he
    have := hginj _ (by omega) _ (by omega) ((hfinj.iterate _) he)
    omega
  have hVcard : Fintype.card V = 5 * m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (Fin 5))) (f := color) (fun x _ => Finset.mem_univ _)
    have h2 : ∀ i : Fin 5, ((Finset.univ : Finset V).filter fun x => color x = i).card = m := by
      intro i
      rw [← hcard i]
      congr 1
      ext x
      simp [hC]
    rw [Finset.sum_congr rfl (fun i _ => h2 i)] at h1
    simpa using h1
  obtain ⟨p, hp⟩ := pn_walk_of_seq G w (5 * m - 1) hwadj
  have hlen : 5 * m - 1 + 1 = 5 * m := by omega
  rw [hlen] at hp
  refine ⟨_, _, p, ?_⟩
  intro v
  rw [hp]
  apply List.count_eq_one_of_mem
  · exact List.Nodup.map_on (fun x hx y hy h =>
      hwinj x (List.mem_range.mp hx) y (List.mem_range.mp hy) h) List.nodup_range
  · have himg : (Finset.range (5 * m)).image w = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [pn_card_image w (5 * m) hwinj, hVcard]
    have hv : v ∈ (Finset.range (5 * m)).image w := by
      rw [himg]
      exact Finset.mem_univ v
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    exact List.mem_map.mpr ⟨n, List.mem_range.mpr (Finset.mem_range.mp hn), rfl⟩

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro V _ _ G _ color m hm hcard hdeg
  exact pn_pentagon G color m
    (fun a => Finset.univ.filter fun b => G.Adj a b ∧ color b = color a + 1)
    (fun a => Finset.univ.filter fun b => G.Adj a b ∧ color a = color b + 1)
    (fun i => Finset.univ.filter fun x => color x = i)
    (fun i x => by simp) (fun a b => by simp) (fun a b => by simp) hm hcard
    (fun a => (hdeg a).1) (fun a => (hdeg a).2)
