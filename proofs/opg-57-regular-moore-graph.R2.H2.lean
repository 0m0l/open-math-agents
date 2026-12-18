import OMAReductions.R_opg_57_regular_moore_graph_R2
import Mathlib

-- Step opg-57-regular-moore-graph.R2.H2: Count the walks of length two from a vertex: there are d(d-1) of them ending away from the start, and they must cover the d(d-1) vertices that are neither the start nor its neighbours, so each is reached exactly once. Hence no triangle and no four-cycle; a five-cycle is built directly, and a non-adjacent pair gives diameter two.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_opg_57_regular_moore_graph_R2.H2 := by
  show ∀ (d : ℕ), 2 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = d ^ 2 + 1 → G.IsRegularOfDegree d → G.ediam ≤ 2 → G.ediam = 2 ∧ G.egirth = 5
  intro d hd V _ G _ hcard hreg hdiam
  classical
  have hdeg : ∀ v, (G.neighborFinset v).card = d := fun v => hreg.degree_eq v
  -- two different non-adjacent vertices have a common neighbour
  have two : ∀ x y : V, x ≠ y → ¬ G.Adj x y → ∃ m, G.Adj x m ∧ G.Adj m y := by
    intro x y hxy hadj
    have hle : G.edist x y ≤ 2 := le_trans SimpleGraph.edist_le_ediam hdiam
    have hne : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ 2 := by
      have h2 : (p.length : ℕ∞) ≤ 2 := hp ▸ hle
      exact_mod_cast h2
    clear hp
    cases p with
    | nil => exact absurd rfl hxy
    | cons h q =>
      cases q with
      | nil => exact absurd h hadj
      | cons h' r =>
        cases r with
        | nil => exact ⟨_, h, h'⟩
        | cons h'' s =>
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
  have harith : d * (d - 1) + (d + 1) = d ^ 2 + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  -- the counting step: the walks of length two from v reach each remaining vertex exactly once
  have key : ∀ v : V, (∀ u x, G.Adj v u → G.Adj u x → x ≠ v → ¬ G.Adj v x) ∧
      (∀ u u' x, G.Adj v u → G.Adj v u' → G.Adj u x → G.Adj u' x → x ≠ v → u = u') := by
    intro v
    obtain ⟨P, hPdef⟩ : ∃ P : Finset (Σ _ : V, V),
        P = (G.neighborFinset v).sigma (fun u => (G.neighborFinset u).erase v) := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R : Finset V, R = Finset.univ \ insert v (G.neighborFinset v) :=
      ⟨_, rfl⟩
    have hPmem : ∀ u x : V, (⟨u, x⟩ : Σ _ : V, V) ∈ P ↔ G.Adj v u ∧ x ≠ v ∧ G.Adj u x := by
      intro u x
      rw [hPdef, Finset.mem_sigma, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
    have hRmem : ∀ x : V, x ∈ R ↔ x ≠ v ∧ ¬ G.Adj v x := by
      intro x
      rw [hRdef, Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
      simp
    have hP : P.card = d * (d - 1) := by
      rw [hPdef, Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => d - 1), Finset.sum_const,
        hdeg v, smul_eq_mul]
      intro u hu
      rw [Finset.card_erase_of_mem, hdeg u]
      exact (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
    have hR : R.card = d * (d - 1) := by
      rw [hRdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), hdeg v, ← harith]
      exact Nat.add_sub_cancel _ _
    have himg : R ⊆ P.image (fun p => p.2) := by
      intro x hx
      obtain ⟨hxv, hnadj⟩ := (hRmem x).mp hx
      obtain ⟨m, hm1, hm2⟩ := two v x (Ne.symm hxv) hnadj
      exact Finset.mem_image.mpr ⟨⟨m, x⟩, (hPmem m x).mpr ⟨hm1, hxv, hm2⟩, rfl⟩
    have hcardimg : (P.image (fun p => p.2)).card = P.card := by
      apply le_antisymm Finset.card_image_le
      calc P.card = R.card := by rw [hP, hR]
        _ ≤ _ := Finset.card_le_card himg
    have hinj : Set.InjOn (fun p : Σ _ : V, V => p.2) (P : Set (Σ _ : V, V)) :=
      Finset.card_image_iff.mp hcardimg
    have himgeq : R = P.image (fun p => p.2) :=
      Finset.eq_of_subset_of_card_le himg (by rw [hcardimg, hP, hR])
    constructor
    · intro u x hvu hux hxv hvx
      have hmem : x ∈ P.image (fun p => p.2) :=
        Finset.mem_image.mpr ⟨⟨u, x⟩, (hPmem u x).mpr ⟨hvu, hxv, hux⟩, rfl⟩
      rw [← himgeq] at hmem
      exact ((hRmem x).mp hmem).2 hvx
    · intro u u' x hvu hvu' hux hu'x hxv
      have h1 := (hPmem u x).mpr ⟨hvu, hxv, hux⟩
      have h2 := (hPmem u' x).mpr ⟨hvu', hxv, hu'x⟩
      have h3 := hinj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) rfl
      exact congrArg Sigma.fst h3
  -- a five-cycle
  have hpos : 0 < Fintype.card V := by rw [hcard]; positivity
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨u1, hu1, u2, hu2, hne12⟩ :=
    Finset.one_lt_card.mp (by rw [hdeg v]; omega : 1 < (G.neighborFinset v).card)
  rw [SimpleGraph.mem_neighborFinset] at hu1 hu2
  obtain ⟨x, hx, hxv⟩ :=
    Finset.exists_mem_ne (by rw [hdeg u1]; omega : 1 < (G.neighborFinset u1).card) v
  rw [SimpleGraph.mem_neighborFinset] at hx
  have hvx : ¬ G.Adj v x := (key v).1 u1 x hu1 hx hxv
  have hxu2 : x ≠ u2 := by
    rintro rfl
    exact hvx hu2
  have hnxu2 : ¬ G.Adj x u2 := fun h => hne12 ((key v).2 u1 u2 x hu1 hu2 hx h.symm hxv)
  obtain ⟨y, hxy, hyu2⟩ := two x u2 hxu2 hnxu2
  have hyv : y ≠ v := by
    rintro rfl
    exact hvx hxy.symm
  have hu12 : ¬ G.Adj u1 u2 := fun h => (key v).1 u1 u2 hu1 h hu2.ne' hu2
  have hyu1 : y ≠ u1 := by
    rintro rfl
    exact hu12 hyu2
  have e1 := hu1.ne
  have e1' := hu1.ne'
  have e2 := hu2.ne
  have e2' := hu2.ne'
  have e3 := hx.ne
  have e4 := hxy.ne
  have e5 := hyu2.ne
  have e6 := hxv.symm
  have e7 := hyv.symm
  have e8 := hyu1.symm
  have hcyc : (SimpleGraph.Walk.cons hu1 (SimpleGraph.Walk.cons hx (SimpleGraph.Walk.cons hxy
      (SimpleGraph.Walk.cons hyu2 (SimpleGraph.Walk.cons hu2.symm
        SimpleGraph.Walk.nil))))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · rw [SimpleGraph.Walk.isPath_def]
      simp [e1', e2', e3, e4, e5, e8, hxv, hyv, hxu2, hne12]
    · simp [e1, e1', e2, e3, e6, e7, e8, hne12]
  have hg5 : G.egirth ≤ 5 := by
    have h := SimpleGraph.egirth_le_length hcyc
    simpa using h
  -- no shorter cycle
  have hg5' : (5 : ℕ∞) ≤ G.egirth := by
    rw [SimpleGraph.le_egirth]
    intro a w hw
    by_contra hlt
    have hlen : w.length < 5 := by
      have h5 : ¬ ((5 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞) := hlt
      rw [Nat.cast_le] at h5
      omega
    have h3 := hw.three_le_length
    have hnd := hw.support_nodup
    cases w with
    | nil => simp at h3
    | cons h1 p =>
      cases p with
      | nil => simp at h3
      | cons h2 q =>
        cases q with
        | nil => simp at h3
        | cons h3' r =>
          cases r with
          | nil =>
            -- a triangle a, b, c
            exact (key a).1 _ _ h1 h2 h3'.ne h3'.symm
          | cons h4 s =>
            cases s with
            | nil =>
              -- a four-cycle a, b, c, e
              rename_i b c e
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons] at hnd
              have hbe : b ≠ e := by
                rintro rfl
                simp at hnd
              have hca : c ≠ a := by
                rintro rfl
                simp at hnd
              exact hbe ((key a).2 b e c h1 h4.symm h2 h3'.symm hca)
            | cons h5 t =>
              simp only [SimpleGraph.Walk.length_cons] at hlen
              omega
  refine ⟨le_antisymm hdiam ?_, le_antisymm hg5 hg5'⟩
  -- the diameter is at least two: v and x are different and not adjacent
  have hle : G.edist v x ≤ G.ediam := SimpleGraph.edist_le_ediam
  refine le_trans ?_ hle
  by_contra hlt
  have hlt' : G.edist v x < 2 := not_le.mp hlt
  have hne : G.edist v x ≠ ⊤ := ne_top_of_lt hlt'
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hlen : p.length < 2 := by
    have h2 : (p.length : ℕ∞) < 2 := hp ▸ hlt'
    exact_mod_cast h2
  clear hp
  cases p with
  | nil => exact hxv rfl
  | cons h q =>
    cases q with
    | nil => exact hvx h
    | cons h' r =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
