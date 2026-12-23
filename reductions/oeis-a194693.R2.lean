import OMAStatements.S_oeis_a194693

-- Reduction oeis-a194693.R2 of A194693: Number of toothpicks or D-toothpicks added at n-th stage to the D-toothpick "corner" structure of A194692.
-- Credit: @nanami233333
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a194693_R2

open OMA.S_oeis_a194693

private lemma ptLe_comm_of_ne {u v : Point} (hne : u ≠ v) (h : ptLe u v = true) :
    ptLe v u = false := by
  simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [ptLe, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq, not_lt, not_le]
  rcases h with hlt | ⟨heq, hle⟩
  · refine ⟨by omega, Or.inl (by omega)⟩
  · refine ⟨by omega, Or.inr (lt_of_le_of_ne hle ?_)⟩
    intro h2
    exact hne (Prod.ext heq h2)

private lemma ptLe_of_false {u v : Point} (h : ptLe u v = false) : ptLe v u = true := by
  simp only [ptLe, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq, not_lt, not_le] at h
  simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases h with ⟨hle, hne | hlt⟩
  · exact Or.inl (lt_of_le_of_ne hle (Ne.symm hne))
  · by_cases h1 : v.1 = u.1
    · exact Or.inr ⟨h1, le_of_lt hlt⟩
    · exact Or.inl (lt_of_le_of_ne hle h1)

private lemma mkEdge_comm (u v : Point) : mkEdge u v = mkEdge v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [mkEdge]
    cases h : ptLe u v
    · simp [ptLe_of_false h]
    · simp [ptLe_comm_of_ne huv h]

private lemma mkEdge_eq_of_fst_lt {u v : Point} (h : u.1 < v.1) : mkEdge u v = (u, v) := by
  simp only [mkEdge, ptLe, h, decide_true, Bool.true_or, ↓reduceIte]

private lemma mkEdge_eq_of_fst_eq_le {u v : Point} (h1 : u.1 = v.1) (h2 : u.2 ≤ v.2) :
    mkEdge u v = (u, v) := by
  simp only [mkEdge, ptLe, h1, h2, decide_true, beq_self_eq_true, Bool.and_self, Bool.or_true,
    ↓reduceIte]

private lemma mkEdge_ptLe (u v : Point) : ptLe (mkEdge u v).1 (mkEdge u v).2 = true := by
  simp only [mkEdge]
  cases h : ptLe u v
  · simp [ptLe_of_false h]
  · simp [h]

private lemma mkEdge_fst_fst (u v : Point) : (mkEdge u v).1.1 = min u.1 v.1 := by
  simp only [mkEdge]
  split_ifs with h
  · simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with hlt | ⟨heq, _⟩
    · exact (min_eq_left hlt.le).symm
    · exact (min_eq_left heq.le).symm
  · simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      not_or, not_lt, not_and, not_le] at h
    exact (min_eq_right h.1).symm

private lemma mkEdge_snd_fst (u v : Point) : (mkEdge u v).2.1 = max u.1 v.1 := by
  simp only [mkEdge]
  split_ifs with h
  · simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with hlt | ⟨heq, _⟩
    · exact (max_eq_right hlt.le).symm
    · exact (max_eq_right heq.le).symm
  · simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      not_or, not_lt, not_and, not_le] at h
    exact (max_eq_left h.1).symm

private lemma ptLe_imp_fst_le {e : Edge} (h : ptLe e.1 e.2 = true) : e.1.1 ≤ e.2.1 := by
  simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

private lemma ptLe_mkEdge_eq {e : Edge} (hp : ptLe e.1 e.2 = true) : mkEdge e.1 e.2 = e := by
  simp only [mkEdge, hp, ↓reduceIte]

private lemma isDiag_mkEdge (u v : Point) :
    isDiag (mkEdge u v) = (u.1 != v.1 && u.2 != v.2) := by
  simp only [mkEdge, isDiag]
  split_ifs <;> simp [bne_comm]

private lemma oppDiag_mkEdge (u v : Point) :
    oppDiag (mkEdge u v) = mkEdge (u.1, v.2) (v.1, u.2) := by
  simp only [oppDiag]
  by_cases h : ptLe u v = true
  · simp [mkEdge, h]
  · have h2 : ptLe v u = true := ptLe_of_false (Bool.eq_false_iff.mpr h)
    simp only [mkEdge, h, ↓reduceIte, Bool.false_eq_true]
    exact mkEdge_comm (v.1, u.2) (u.1, v.2)

private lemma oppDiag_fst_fst {e : Edge} (hp : ptLe e.1 e.2 = true) :
    (oppDiag e).1.1 = e.1.1 := by
  rw [oppDiag, mkEdge_fst_fst]
  exact min_eq_left (ptLe_imp_fst_le hp)

private lemma structureAt_succ_eq (m : ℕ) (hm : 1 ≤ m) :
    structureAt (m + 1) = step (structureAt m) := by
  cases m with
  | zero => omega
  | succ k => rfl

private lemma branchDirs_bound (d : ℤ × ℤ) (h1 : |d.1| ≤ 1) (h2 : |d.2| ≤ 1)
    (_hne : d ≠ (0, 0)) :
    ∀ nd ∈ branchDirs d, |nd.1| ≤ 1 ∧ |nd.2| ≤ 1 ∧ nd ≠ (0, 0) := by
  intro nd hnd
  dsimp [branchDirs] at hnd
  split_ifs at hnd with hd1 hd2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl
    · refine ⟨by norm_num, h2, by intro h; simp_all⟩
    · refine ⟨by norm_num, h2, by intro h; simp_all⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl
    · refine ⟨h1, by norm_num, by intro h; simp_all⟩
    · refine ⟨h1, by norm_num, by intro h; simp_all⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl
    · refine ⟨h1, by norm_num, fun h => hd1 (congrArg Prod.fst h)⟩
    · refine ⟨by norm_num, h2, fun h => hd2 (congrArg Prod.snd h)⟩

private lemma step_canon {S : Finset Edge}
    (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ |e.1.1 - e.2.1| ≤ 1 ∧ |e.1.2 - e.2.2| ≤ 1 ∧ e.1 ≠ e.2)
    {e : Edge} (he : e ∈ addedEdges S) :
    ptLe e.1 e.2 = true ∧ |e.1.1 - e.2.1| ≤ 1 ∧ |e.1.2 - e.2.2| ≤ 1 ∧ e.1 ≠ e.2 := by
  have hraw : e ∈ rawCandidates S :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  simp only [rawCandidates, Finset.mem_biUnion] at hraw
  rcases hraw with ⟨v, _, hv⟩
  split_ifs at hv with hcond
  · simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hv
    rcases hv with ⟨u, hu, nd, hnd, rfl⟩
    simp only [neighbors, Finset.mem_image, Finset.mem_filter] at hu
    rcases hu with ⟨e0, ⟨he0S, he0v⟩, rfl⟩
    obtain ⟨_, hx, hy, hne0⟩ := hS e0 he0S
    have hbd : |v.1 - (if e0.1 = v then e0.2 else e0.1).1| ≤ 1 ∧
        |v.2 - (if e0.1 = v then e0.2 else e0.1).2| ≤ 1 ∧
        (v.1 - (if e0.1 = v then e0.2 else e0.1).1,
          v.2 - (if e0.1 = v then e0.2 else e0.1).2) ≠ (0, 0) := by
      rcases he0v with rfl | rfl
      · simp only [↓reduceIte]
        refine ⟨hx, hy, fun h => hne0 ?_⟩
        exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h)) (sub_eq_zero.mp (congrArg Prod.snd h))
      · split_ifs with hif
        · exact absurd hif hne0
        · refine ⟨by rw [abs_sub_comm]; exact hx, by rw [abs_sub_comm]; exact hy, fun h => hne0 ?_⟩
          exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h)).symm
            (sub_eq_zero.mp (congrArg Prod.snd h)).symm
    obtain ⟨hnd1, hnd2, hnd0⟩ := branchDirs_bound _ hbd.1 hbd.2.1 hbd.2.2 nd hnd
    refine ⟨mkEdge_ptLe _ _, ?_, ?_, ?_⟩
    · simp only [mkEdge]
      split_ifs <;> simp <;> omega
    · simp only [mkEdge]
      split_ifs <;> simp <;> omega
    · simp only [mkEdge]
      split_ifs <;> intro h <;> apply hnd0 <;>
        exact Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])
  · simp at hv

private lemma structureAt_canon (n : ℕ) :
    ∀ e ∈ structureAt n,
      ptLe e.1 e.2 = true ∧ |e.1.1 - e.2.1| ≤ 1 ∧ |e.1.2 - e.2.2| ≤ 1 ∧ e.1 ≠ e.2 := by
  induction n with
  | zero => intro e he; simp [structureAt] at he
  | succ n ih =>
    cases n with
    | zero =>
      intro e he
      simp [structureAt, seed] at he
      subst he
      decide
    | succ m =>
      rw [structureAt_succ_eq (m + 1) (by omega)]
      intro e he
      rcases Finset.mem_union.mp he with hS | hA
      · exact ih e hS
      · exact step_canon ih hA

private lemma mem_neighbors_iff {S : Finset Edge}
    (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2) (v u : Point) :
    u ∈ neighbors S v ↔ mkEdge v u ∈ S := by
  constructor
  · intro hu
    simp only [neighbors, Finset.mem_image, Finset.mem_filter] at hu
    rcases hu with ⟨e, ⟨heS, hev⟩, rfl⟩
    obtain ⟨hp, hne⟩ := hS e heS
    rcases hev with hev1 | hev2
    · have hm : mkEdge v e.2 = e := by rw [← hev1]; exact ptLe_mkEdge_eq hp
      simp only [hev1, ↓reduceIte, hm, heS]
    · split_ifs with hif
      · exact absurd (hif.trans hev2.symm) hne
      · have hm : mkEdge v e.1 = e := by rw [mkEdge_comm, ← hev2]; exact ptLe_mkEdge_eq hp
        rw [hm]; exact heS
  · intro hmk
    have hp := (hS _ hmk).1
    have hne := (hS _ hmk).2
    have hvu : v ≠ u := by
      intro h; subst h; apply hne; simp [mkEdge]
    simp only [neighbors, Finset.mem_image, Finset.mem_filter]
    refine ⟨mkEdge v u, ⟨hmk, ?_⟩, ?_⟩
    · by_cases hpt : ptLe v u = true
      · simp [mkEdge, hpt]
      · simp [mkEdge, hpt]
    · by_cases hpt : ptLe v u = true
      · simp [mkEdge, hpt]
      · simp [mkEdge, hpt, hvu.symm]

private lemma neighbors_mono {S S' : Finset Edge} (hsub : S ⊆ S') (v : Point) :
    neighbors S v ⊆ neighbors S' v := by
  intro u hu
  simp only [neighbors, Finset.mem_image, Finset.mem_filter] at hu ⊢
  rcases hu with ⟨e, ⟨heS, hev⟩, rfl⟩
  exact ⟨e, ⟨hsub heS, hev⟩, rfl⟩

private lemma neighbors_union {S E : Finset Edge}
    (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hE : ∀ e ∈ E, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2) (v : Point) :
    neighbors (S ∪ E) v = neighbors S v ∪ neighbors E v := by
  ext u
  have hSE : ∀ e ∈ S ∪ E, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hS e h
    · exact hE e h
  simp only [Finset.mem_union, mem_neighbors_iff hSE, mem_neighbors_iff hS, mem_neighbors_iff hE]

private lemma mem_vertices_iff_neighbors_nonempty {S : Finset Edge}
    (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2) (v : Point) :
    v ∈ vertices S ↔ (neighbors S v).Nonempty := by
  constructor
  · intro hv
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with ⟨e, heS, rfl | rfl⟩
    · exact ⟨e.2, (mem_neighbors_iff hS e.1 e.2).mpr (by rw [ptLe_mkEdge_eq (hS e heS).1]; exact heS)⟩
    · exact ⟨e.1, (mem_neighbors_iff hS e.2 e.1).mpr
        (by rw [mkEdge_comm, ptLe_mkEdge_eq (hS e heS).1]; exact heS)⟩
  · intro ⟨u, hu⟩
    rw [mem_neighbors_iff hS] at hu
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨mkEdge v u, hu, ?_⟩
    simp only [mkEdge]
    split_ifs <;> simp

private lemma branchDirs_flip (d nd : ℤ × ℤ) :
    nd ∈ branchDirs d ↔ (-nd.1, nd.2) ∈ branchDirs (-d.1, d.2) := by
  dsimp [branchDirs]
  by_cases hd1 : d.1 = 0
  · simp only [hd1, neg_zero, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> rintro (h | h) <;>
      have hf := congrArg Prod.fst h <;> have hs := congrArg Prod.snd h <;> dsimp at hf hs
    · right; exact Prod.ext (by omega) (by omega)
    · left; exact Prod.ext (by omega) (by omega)
    · right; exact Prod.ext (by omega) (by omega)
    · left; exact Prod.ext (by omega) (by omega)
  · have hnd1 : (-d.1 : ℤ) ≠ 0 := by omega
    simp only [hd1, hnd1, ↓reduceIte]
    by_cases hd2 : d.2 = 0
    · simp only [hd2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> rintro (h | h) <;>
        have hf := congrArg Prod.fst h <;> have hs := congrArg Prod.snd h <;> dsimp at hf hs
      · left; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
      · left; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
    · simp only [hd2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> rintro (h | h) <;>
        have hf := congrArg Prod.fst h <;> have hs := congrArg Prod.snd h <;> dsimp at hf hs
      · left; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)
      · left; exact Prod.ext (by omega) (by omega)
      · right; exact Prod.ext (by omega) (by omega)

private lemma flipE_eq (u v : Point) :
    mkEdge (-(mkEdge u v).1.1, (mkEdge u v).1.2) (-(mkEdge u v).2.1, (mkEdge u v).2.2) =
      mkEdge (-u.1, u.2) (-v.1, v.2) := by
  by_cases h : ptLe u v = true
  · simp [mkEdge, h]
  · simp only [mkEdge, h]
    exact mkEdge_comm (-v.1, v.2) (-u.1, u.2)

private lemma flipE_invol {e : Edge} (hp : ptLe e.1 e.2 = true) :
    mkEdge (-(mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2)).1.1,
        (mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2)).1.2)
      (-(mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2)).2.1,
        (mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2)).2.2) = e := by
  rw [flipE_eq (-e.1.1, e.1.2) (-e.2.1, e.2.2)]
  simp only [neg_neg, Prod.mk.eta, ptLe_mkEdge_eq hp]

private lemma flipE_oppDiag (u v : Point) :
    mkEdge (-(oppDiag (mkEdge u v)).1.1, (oppDiag (mkEdge u v)).1.2)
        (-(oppDiag (mkEdge u v)).2.1, (oppDiag (mkEdge u v)).2.2) =
      oppDiag (mkEdge (-u.1, u.2) (-v.1, v.2)) := by
  rw [oppDiag_mkEdge, oppDiag_mkEdge, flipE_eq]

private lemma flipE_oppDiag_of_canon {e : Edge} (hp : ptLe e.1 e.2 = true) :
    mkEdge (-(oppDiag e).1.1, (oppDiag e).1.2) (-(oppDiag e).2.1, (oppDiag e).2.2) =
      oppDiag (mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2)) := by
  conv_lhs => rw [← ptLe_mkEdge_eq hp]
  rw [flipE_oppDiag e.1 e.2]

private lemma isDiag_flipE (e : Edge) :
    isDiag (mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2)) = isDiag e := by
  rw [isDiag_mkEdge, isDiag]
  by_cases h1 : e.1.1 = e.2.1 <;> by_cases h2 : e.1.2 = e.2.2
  · simp [h1]
  · simp [h1]
  · simp [h2]
  · have hne1 : (-e.1.1 != -e.2.1) = true := bne_iff_ne.mpr (fun h => h1 (neg_inj.mp h))
    have hne1' : (e.1.1 != e.2.1) = true := bne_iff_ne.mpr h1
    have hne2' : (e.1.2 != e.2.2) = true := bne_iff_ne.mpr h2
    simp [hne1, hne1', hne2']

private lemma rawCandidates_ptLe (S : Finset Edge) {e : Edge} (he : e ∈ rawCandidates S) :
    ptLe e.1 e.2 = true := by
  simp only [rawCandidates, Finset.mem_biUnion] at he
  rcases he with ⟨v, _, hv⟩
  split_ifs at hv with hc
  · simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hv
    rcases hv with ⟨_, _, _, _, rfl⟩
    exact mkEdge_ptLe _ _
  · simp at hv

private lemma flip_inv_structureAt (n : ℕ) :
    ∀ e ∈ structureAt n, mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2) ∈ structureAt n := by
  induction n with
  | zero => intro e he; simp [structureAt] at he
  | succ n ih =>
    cases n with
    | zero =>
      intro e he
      simp [structureAt, seed] at he
      subst he
      decide
    | succ m =>
      rw [structureAt_succ_eq (m + 1) (by omega)]
      let S := structureAt (m + 1)
      have hSc : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
        fun e he => ⟨(structureAt_canon (m + 1) e he).1, (structureAt_canon (m + 1) e he).2.2.2⟩
      have hflip_nbr (v u : Point) :
          u ∈ neighbors S v ↔ (-u.1, u.2) ∈ neighbors S (-v.1, v.2) := by
        rw [mem_neighbors_iff hSc, mem_neighbors_iff hSc]
        constructor
        · intro h
          have hi := ih _ h
          rw [flipE_eq] at hi
          exact hi
        · intro h
          have hi := ih _ h
          rw [flipE_eq] at hi
          simpa using hi
      have hflip_raw (e : Edge) (he : e ∈ rawCandidates S) :
          mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2) ∈ rawCandidates S := by
        simp only [rawCandidates, Finset.mem_biUnion] at he ⊢
        rcases he with ⟨v, hv, hbody⟩
        split_ifs at hbody with hc
        · simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hbody
          rcases hbody with ⟨u, hu, nd, hnd, rfl⟩
          have hfv : (-v.1, v.2) ∈ vertices S := by
            rw [mem_vertices_iff_neighbors_nonempty hSc]
            exact ⟨(-u.1, u.2), (hflip_nbr v u).mp hu⟩
          refine ⟨(-v.1, v.2), hfv, ?_⟩
          have hcard : (neighbors S (-v.1, v.2)).card = 1 := by
            have heqn : neighbors S (-v.1, v.2) = (neighbors S v).image (fun p => (-p.1, p.2)) := by
              ext q
              simp only [Finset.mem_image]
              constructor
              · intro hq
                refine ⟨(-q.1, q.2), (hflip_nbr v (-q.1, q.2)).mpr (by simpa using hq), by simp⟩
              · rintro ⟨p, hp, rfl⟩
                exact (hflip_nbr v p).mp hp
            rw [heqn, Finset.card_image_of_injective _ (fun a b hab => by
              ext <;> simp at hab <;> omega), hc.1]
          have hne0 : (-v.1, v.2) ≠ (0, 0) := by
            intro h; apply hc.2.1; ext <;> simp at h <;> omega
          have hwedge : 2 * |(-v.1 : ℤ)| ≤ v.2 := by simpa [abs_neg] using hc.2.2
          rw [if_pos ⟨hcard, hne0, hwedge⟩]
          simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
          refine ⟨(-u.1, u.2), (hflip_nbr v u).mp hu, (-nd.1, nd.2), ?_, ?_⟩
          · have hsub : (-v.1 - (-u.1, u.2).1, v.2 - (-u.1, u.2).2) = (-(v.1 - u.1), v.2 - u.2) :=
              Prod.ext (by ring) rfl
            rw [hsub]
            exact (branchDirs_flip (v.1 - u.1, v.2 - u.2) nd).mp hnd
          · rw [flipE_eq]
            simp only [neg_add_rev, add_comm (-v.1) (-nd.1)]
        · simp at hbody
      have hflip_free (e : Edge) (he : e ∈ freeCandidates S) :
          mkEdge (-e.1.1, e.1.2) (-e.2.1, e.2.2) ∈ freeCandidates S := by
        simp only [freeCandidates, Finset.mem_filter] at he ⊢
        have hpe : ptLe e.1 e.2 = true := rawCandidates_ptLe S he.1
        refine ⟨hflip_raw e he.1, ?_, ?_⟩
        · intro hmem
          have hback := ih _ hmem
          rw [flipE_invol hpe] at hback
          exact he.2.1 hback
        · rintro ⟨hd, hopp⟩
          have hback := ih _ hopp
          have hopp_pt : ptLe (oppDiag e).1 (oppDiag e).2 = true := by
            rw [oppDiag]; exact mkEdge_ptLe _ _
          simp_rw [← flipE_oppDiag_of_canon hpe] at hback
          rw [flipE_invol hopp_pt] at hback
          rw [isDiag_flipE] at hd
          exact he.2.2 ⟨hd, hback⟩
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact Finset.mem_union_left _ (ih e h1)
      · apply Finset.mem_union_right
        simp only [addedEdges, Finset.mem_filter] at h2 ⊢
        refine ⟨hflip_free e h2.1, ?_⟩
        rintro ⟨hd, hopp⟩
        have hpe : ptLe e.1 e.2 = true := rawCandidates_ptLe S (Finset.mem_filter.mp h2.1).1
        have hback := hflip_free _ hopp
        have hopp_pt : ptLe (oppDiag e).1 (oppDiag e).2 = true := by
          rw [oppDiag]; exact mkEdge_ptLe _ _
        simp_rw [← flipE_oppDiag_of_canon hpe] at hback
        rw [flipE_invol hopp_pt] at hback
        rw [isDiag_flipE] at hd
        exact h2.2 ⟨hd, hback⟩

private lemma no_axis_vertical (n : ℕ) :
    ∀ e ∈ structureAt n, e.1.1 = 0 → e.2.1 = 0 → e = mkEdge (0, 0) (0, 1) := by
  induction n with
  | zero => intro e he; simp [structureAt] at he
  | succ n ih =>
    cases n with
    | zero =>
      intro e he _ _
      simp [structureAt, seed] at he
      exact he
    | succ m =>
      rw [structureAt_succ_eq (m + 1) (by omega)]
      let S := structureAt (m + 1)
      have hSc : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
        fun e he => ⟨(structureAt_canon (m + 1) e he).1, (structureAt_canon (m + 1) e he).2.2.2⟩
      intro e he h1 h2
      rcases Finset.mem_union.mp he with hS | hA
      · exact ih e hS h1 h2
      · exfalso
        have hraw : e ∈ rawCandidates S :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
        simp only [rawCandidates, Finset.mem_biUnion] at hraw
        rcases hraw with ⟨v, _, hbody⟩
        split_ifs at hbody with hc
        · simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hbody
          rcases hbody with ⟨u, hu, nd, hnd, rfl⟩
          have hv0 : v.1 = 0 := by
            have hfst := mkEdge_fst_fst v (v.1 + nd.1, v.2 + nd.2)
            have hsnd := mkEdge_snd_fst v (v.1 + nd.1, v.2 + nd.2)
            rw [hfst] at h1
            rw [hsnd] at h2
            omega
          have hnd0 : nd.1 = 0 := by
            have hfst := mkEdge_fst_fst v (v.1 + nd.1, v.2 + nd.2)
            have hsnd := mkEdge_snd_fst v (v.1 + nd.1, v.2 + nd.2)
            omega
          have hu1 : u.1 ≠ 0 := by
            intro hu0
            dsimp [branchDirs] at hnd
            split_ifs at hnd with hd1 hd2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
              rcases hnd with rfl | rfl <;> simp at hnd0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
              rcases hnd with rfl | rfl <;> exact hd1 hnd0
            · exact hd1 (by omega)
          have hfu : (-u.1, u.2) ∈ neighbors S v := by
            rw [mem_neighbors_iff hSc] at hu ⊢
            have hinv := flip_inv_structureAt (m + 1) _ hu
            rw [flipE_eq] at hinv
            have hv_eq : v = (0, v.2) := Prod.ext hv0 rfl
            rw [hv_eq] at hinv ⊢
            simpa using hinv
          have hne : (-u.1, u.2) ≠ u := by
            intro h; exact hu1 (by linarith [congrArg Prod.fst h])
          have h2le : 2 ≤ (neighbors S v).card := by
            have hsub : {u, (-u.1, u.2)} ⊆ neighbors S v := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> assumption
            calc 2 = ({u, (-u.1, u.2)} : Finset Point).card := (Finset.card_pair hne.symm).symm
              _ ≤ (neighbors S v).card := Finset.card_le_card hsub
          omega
        · simp at hbody

private lemma structureAt_mono {m n : ℕ} (h : m ≤ n) : structureAt m ⊆ structureAt n := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih =>
    intro e he
    have hk := ih he
    cases k with
    | zero => exact absurd hk (by simp [structureAt])
    | succ k =>
      rw [structureAt_succ_eq (k + 1) (by omega)]
      exact Finset.mem_union_left _ hk

private lemma axis_inactive (n : ℕ) (hn : 2 ≤ n) (y : ℤ) :
    ¬ ((neighbors (structureAt n) (0, y)).card = 1 ∧ (0, y) ≠ (0, 0) ∧ 2 * |(0 : ℤ)| ≤ y) := by
  rintro ⟨hcard, hne, _⟩
  let S := structureAt n
  have hSc : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(structureAt_canon n e he).1, (structureAt_canon n e he).2.2.2⟩
  by_cases hy1 : y = 1
  · subst hy1
    have hsub : neighbors (structureAt 2) (0, 1) ⊆ neighbors S (0, 1) :=
      neighbors_mono (structureAt_mono hn) (0, 1)
    have hc3 : (neighbors (structureAt 2) (0, 1)).card = 3 := by decide
    have hcard' : (neighbors S (0, 1)).card = 1 := hcard
    have := Finset.card_le_card hsub
    omega
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have huS : u ∈ neighbors S (0, y) := by rw [hu, Finset.mem_singleton]
    have hu_edge : mkEdge (0, y) u ∈ S := (mem_neighbors_iff hSc _ _).mp huS
    have hu1 : u.1 ≠ 0 := by
      intro hu0
      have heq := no_axis_vertical n _ hu_edge (by rw [mkEdge_fst_fst]; simp [hu0])
        (by rw [mkEdge_snd_fst]; simp [hu0])
      have hmem : (0, y) = (0, 0) ∨ (0, y) = (0, 1) := by
        have hv : (0, y) ∈ ({(mkEdge (0, y) u).1, (mkEdge (0, y) u).2} : Finset Point) := by
          simp only [mkEdge]; split_ifs <;> simp
        rw [heq] at hv
        have : mkEdge (0, 0) (0, 1) = ((0, 0), (0, 1)) := by decide
        rw [this] at hv
        simpa using hv
      rcases hmem with h0 | h1
      · exact hne h0
      · exact hy1 (congrArg Prod.snd h1)
    have hfu : (-u.1, u.2) ∈ neighbors S (0, y) := by
      rw [mem_neighbors_iff hSc]
      have hinv := flip_inv_structureAt n _ hu_edge
      rw [flipE_eq] at hinv
      simpa using hinv
    rw [hu, Finset.mem_singleton] at hfu
    exact hu1 (by linarith [congrArg Prod.fst hfu])

private lemma rawCandidates_pos_source (S : Finset Edge)
    (_hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ |e.1.1 - e.2.1| ≤ 1 ∧ |e.1.2 - e.2.2| ≤ 1 ∧ e.1 ≠ e.2)
    {e : Edge} (he : e ∈ rawCandidates S) (hpos : 0 < e.1.1) :
    ∃ v ∈ vertices S, 0 < v.1 ∧ (neighbors S v).card = 1 ∧ v ≠ (0, 0) ∧ 2 * |v.1| ≤ v.2 ∧
      ∃ u ∈ neighbors S v, ∃ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        e = mkEdge v (v.1 + nd.1, v.2 + nd.2) := by
  simp only [rawCandidates, Finset.mem_biUnion] at he
  rcases he with ⟨v, hv, hbody⟩
  split_ifs at hbody with hc
  · simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hbody
    rcases hbody with ⟨u, hu, nd, hnd, rfl⟩
    refine ⟨v, hv, ?_, hc.1, hc.2.1, hc.2.2, u, hu, nd, hnd, rfl⟩
    have hfst := mkEdge_fst_fst v (v.1 + nd.1, v.2 + nd.2)
    omega
  · simp at hbody

private lemma rawCandidates_cross_axis {t : ℕ} (ht : 2 ≤ t)
    {e : Edge} (he : e ∈ rawCandidates (structureAt t))
    (hle : ¬ 0 < e.1.1) (htouch : 0 < e.1.1 ∨ 0 < e.2.1) :
    e.1.1 = 0 ∧ e.2.1 = 1 ∧
      ∃ v ∈ vertices (structureAt t), v = e.2 ∧ v.1 = 1 ∧
        (neighbors (structureAt t) v).card = 1 ∧ v ≠ (0, 0) ∧ 2 * |v.1| ≤ v.2 ∧
        ∃ u ∈ neighbors (structureAt t) v, ∃ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
          e = mkEdge v (v.1 + nd.1, v.2 + nd.2) := by
  let S := structureAt t
  have hSc : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ |e.1.1 - e.2.1| ≤ 1 ∧ |e.1.2 - e.2.2| ≤ 1 ∧ e.1 ≠ e.2 :=
    structureAt_canon t
  have hSc0 : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 := fun e he => ⟨(hSc e he).1, (hSc e he).2.2.2⟩
  simp only [rawCandidates, Finset.mem_biUnion] at he
  rcases he with ⟨v, hv, hbody⟩
  split_ifs at hbody with hc
  · simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hbody
    rcases hbody with ⟨u, hu, nd, hnd, rfl⟩
    have hu_edge : mkEdge v u ∈ S := (mem_neighbors_iff hSc0 v u).mp hu
    obtain ⟨_, hx, hy, hne⟩ := hSc _ hu_edge
    have hbd_u : |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 ∧ (v.1 - u.1, v.2 - u.2) ≠ (0, 0) := by
      have hf := mkEdge_fst_fst v u
      have hs := mkEdge_snd_fst v u
      have hneq : v ≠ u := fun h => by subst h; simp [mkEdge] at hne
      refine ⟨?_, ?_, fun h => hneq (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
        (sub_eq_zero.mp (congrArg Prod.snd h)))⟩
      · simp only [mkEdge] at hx; split_ifs at hx; exact hx; rw [abs_sub_comm]; exact hx
      · simp only [mkEdge] at hy; split_ifs at hy; exact hy; rw [abs_sub_comm]; exact hy
    obtain ⟨hnd1, _, _⟩ := branchDirs_bound _ hbd_u.1 hbd_u.2.1 hbd_u.2.2 nd hnd
    have hfst := mkEdge_fst_fst v (v.1 + nd.1, v.2 + nd.2)
    have hsnd := mkEdge_snd_fst v (v.1 + nd.1, v.2 + nd.2)
    rw [hfst] at hle
    rw [hfst, hsnd] at htouch
    have hnd1' : -1 ≤ nd.1 ∧ nd.1 ≤ 1 := abs_le.mp hnd1
    have hv1 : v.1 = 1 := by
      by_contra h
      have hv_cases : v.1 = 0 ∨ v.1 ≤ -1 ∨ 2 ≤ v.1 := by omega
      rcases hv_cases with hv0 | hneg | hge2
      · have hv_eq : v = (0, v.2) := Prod.ext hv0 rfl
        rw [hv_eq] at hc
        exact axis_inactive t ht v.2 (by simpa using hc)
      · omega
      · omega
    have he1 : (mkEdge v (v.1 + nd.1, v.2 + nd.2)).1.1 = 0 := by omega
    have he2 : (mkEdge v (v.1 + nd.1, v.2 + nd.2)).2.1 = 1 := by omega
    have hve2 : v = (mkEdge v (v.1 + nd.1, v.2 + nd.2)).2 := by
      simp only [mkEdge]
      split_ifs with h
      · have : (mkEdge v (v.1 + nd.1, v.2 + nd.2)).1.1 = v.1 := by simp [mkEdge, h]
        omega
      · rfl
    exact ⟨he1, he2, v, hv, hve2, hv1, hc.1, hc.2.1, hc.2.2, u, hu, nd, hnd, rfl⟩
  · simp at hbody

private lemma inactive_preserved {S S' : Finset Edge} (hsub : S ⊆ S')
    (hSc : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (_hS'c : ∀ e ∈ S', ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    {v : Point} (hv : v ∈ vertices S)
    (hblock : (neighbors S v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors S v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        e ∈ S ∨ (isDiag e = true ∧ oppDiag e ∈ S)) :
    ¬ ((neighbors S' v).card = 1 ∧ v ≠ (0, 0) ∧ 2 * |v.1| ≤ v.2 ∧
        ∃ u ∈ neighbors S' v, ∃ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
          let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
          e ∉ S' ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S')) := by
  rintro ⟨hc', h0, hw, u, hu', nd, hnd, hn1, hn2⟩
  have hne : (neighbors S v).Nonempty := (mem_vertices_iff_neighbors_nonempty hSc v).mp hv
  have hsub_n : neighbors S v ⊆ neighbors S' v := neighbors_mono hsub v
  have hc1 : (neighbors S v).card = 1 := by
    have := hne.card_pos
    have := Finset.card_le_card hsub_n
    omega
  have heq_n : neighbors S v = neighbors S' v :=
    Finset.eq_of_subset_of_card_le hsub_n (by omega)
  rw [← heq_n] at hu'
  rcases hblock hc1 h0 hw u hu' nd hnd with hmem | ⟨hd, hopp⟩
  · exact hn1 (hsub hmem)
  · exact hn2 ⟨hd, hsub hopp⟩

private lemma mem_rawCandidates_of {S : Finset Edge} (hSc : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    {v u : Point} (hnu : neighbors S v = {u}) (h0 : v ≠ (0, 0)) (hw : 2 * |v.1| ≤ v.2)
    {nd : ℤ × ℤ} (hnd : nd ∈ branchDirs (v.1 - u.1, v.2 - u.2)) :
    mkEdge v (v.1 + nd.1, v.2 + nd.2) ∈ rawCandidates S := by
  have hv : v ∈ vertices S := by
    rw [mem_vertices_iff_neighbors_nonempty hSc, hnu]
    exact ⟨u, Finset.mem_singleton_self u⟩
  simp only [rawCandidates, Finset.mem_biUnion]
  refine ⟨v, hv, ?_⟩
  have hcard : (neighbors S v).card = 1 := by rw [hnu, Finset.card_singleton]
  rw [if_pos ⟨hcard, h0, hw⟩]
  simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
  exact ⟨u, by rw [hnu]; exact Finset.mem_singleton_self u, nd, hnd, rfl⟩

private lemma addedEdges_filter_pos_eq {t : ℕ}
    (T : Finset Point) (E : Finset Edge)
    (hE : ∀ e ∈ E, e ∈ rawCandidates (structureAt t) ∧ 0 < e.1.1 ∧
      e ∉ structureAt t ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ structureAt t))
    (hE_self : ∀ e ∈ E, ¬ (isDiag e = true ∧ oppDiag e ∈ E))
    (hother : ∀ v ∈ vertices (structureAt t), 0 < v.1 → v ∉ T →
      (neighbors (structureAt t) v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors (structureAt t) v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        e ∈ structureAt t ∨ (isDiag e = true ∧ oppDiag e ∈ structureAt t))
    (hT : ∀ v ∈ T,
      (neighbors (structureAt t) v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors (structureAt t) v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        (e ∈ structureAt t ∨ (isDiag e = true ∧ oppDiag e ∈ structureAt t)) ∨ e ∈ E) :
    (addedEdges (structureAt t)).filter (fun e => 0 < e.1.1) = E := by
  let S := structureAt t
  have hfree : (freeCandidates S).filter (fun e => 0 < e.1.1) = E := by
    ext e
    simp only [Finset.mem_filter, freeCandidates]
    constructor
    · rintro ⟨⟨hraw, hnS, hnopp⟩, hpos⟩
      obtain ⟨v, hv, hvpos, hc1, h0, hw, u, hu, nd, hnd, rfl⟩ :=
        rawCandidates_pos_source S (structureAt_canon t) hraw hpos
      by_cases hvT : v ∈ T
      · rcases hT v hvT hc1 h0 hw u hu nd hnd with hblk | hmem
        · rcases hblk with h1 | h2
          · exact absurd h1 hnS
          · exact absurd h2 hnopp
        · exact hmem
      · rcases hother v hv hvpos hvT hc1 h0 hw u hu nd hnd with h1 | h2
        · exact absurd h1 hnS
        · exact absurd h2 hnopp
    · intro he
      obtain ⟨hraw, hpos, hnS, hnopp⟩ := hE e he
      exact ⟨⟨hraw, hnS, hnopp⟩, hpos⟩
  ext e
  simp only [addedEdges, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hf, hns⟩, hpos⟩
    have hmem : e ∈ (freeCandidates S).filter (fun e => 0 < e.1.1) := Finset.mem_filter.mpr ⟨hf, hpos⟩
    rw [hfree] at hmem
    exact hmem
  · intro he
    have hmem : e ∈ (freeCandidates S).filter (fun e => 0 < e.1.1) := by rw [hfree]; exact he
    obtain ⟨hf, hpos⟩ := Finset.mem_filter.mp hmem
    refine ⟨⟨hf, ?_⟩, hpos⟩
    rintro ⟨hd, hopp⟩
    have hpe : ptLe e.1 e.2 = true := rawCandidates_ptLe S (Finset.mem_filter.mp hf).1
    have hpos_opp : 0 < (oppDiag e).1.1 := by rw [oppDiag_fst_fst hpe]; exact hpos
    have hoppE : oppDiag e ∈ E := by
      rw [← hfree]
      exact Finset.mem_filter.mpr ⟨hopp, hpos_opp⟩
    exact hE_self e he ⟨hd, hoppE⟩

private lemma step_pos_neighbors {t : ℕ} (ht : 2 ≤ t)
    (E : Finset Edge) (hE_eq : (addedEdges (structureAt t)).filter (fun e => 0 < e.1.1) = E)
    (hE_canon : ∀ e ∈ E, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hno_x1 : ∀ v ∈ vertices (structureAt t), v.1 = 1 →
      (neighbors (structureAt t) v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors (structureAt t) v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        e ∈ structureAt t ∨ (isDiag e = true ∧ oppDiag e ∈ structureAt t))
    {v : Point} (hvpos : 0 < v.1) :
    neighbors (step (structureAt t)) v = neighbors (structureAt t) v ∪ neighbors E v := by
  let S := structureAt t
  have hSc : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(structureAt_canon t e he).1, (structureAt_canon t e he).2.2.2⟩
  have hAc : ∀ e ∈ addedEdges S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(step_canon (structureAt_canon t) he).1, (step_canon (structureAt_canon t) he).2.2.2⟩
  change neighbors (S ∪ addedEdges S) v = neighbors S v ∪ neighbors E v
  rw [neighbors_union hSc hAc v]
  congr 1
  ext u
  rw [mem_neighbors_iff hAc, mem_neighbors_iff hE_canon, ← hE_eq, Finset.mem_filter]
  constructor
  · intro heA
    refine ⟨heA, ?_⟩
    by_contra hle
    have hraw : mkEdge v u ∈ rawCandidates S :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp heA).1).1
    have htouch : 0 < (mkEdge v u).1.1 ∨ 0 < (mkEdge v u).2.1 := by
      have hsnd := mkEdge_snd_fst v u
      omega
    obtain ⟨_, _, w, hwv, _, hw1, hc1, h0, hw, u0, hu0, nd, hnd, heq⟩ :=
      rawCandidates_cross_axis ht hraw hle htouch
    rcases hno_x1 w hwv hw1 hc1 h0 hw u0 hu0 nd hnd with hmem | ⟨hd, hopp⟩
    · have hf := (Finset.mem_filter.mp heA).1
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hf).2.1 hmem
    · have hf := (Finset.mem_filter.mp heA).1
      rw [← heq] at hd hopp
      exact (Finset.mem_filter.mp hf).2.2 ⟨hd, hopp⟩
  · rintro ⟨heA, _⟩
    exact heA

private lemma card_E0 (k K : ℕ) (hk : 2 ≤ k) (_hK : 2 ^ k + 2 ≤ K)
    (heq :
      let X : ℤ := (2 ^ (K - 1) : ℕ)
      let Y : ℤ := (2 ^ K : ℕ)
      let M : ℤ := (2 ^ k : ℕ)
      let h : ℤ := (2 ^ (k - 1) : ℕ)
      let q : ℕ := 2 ^ (k - 2)
      ((addedEdges (structureAt (2 ^ K + 2 ^ k - 1))).filter fun e => 0 < e.1.1) =
        ((Finset.range (2 ^ (k - 1))).biUnion fun j =>
          { mkEdge (X - h + 2 * (j : ℤ), Y + M) (X - h + 2 * (j : ℤ) + 1, Y + M - 1),
            mkEdge (X - h + 2 * (j : ℤ) + 1, Y + M - 1) (X - h + 2 * (j : ℤ) + 2, Y + M) }) ∪
        ((Finset.range (q - 1)).biUnion fun j =>
          let u := X - h - 2 * (j : ℤ)
          let v := Y + M - 2 * (j : ℤ) - 2
          { mkEdge (u - 1, v + 1) (u, v), mkEdge (u - 1, v - 1) (u, v),
            mkEdge (u - 2, v) (u - 1, v - 1) }) ∪
        { mkEdge (X - M + 1, Y + h + 1) (X - M + 2, Y + h),
          mkEdge (X - M + 1, Y + h - 1) (X - M + 2, Y + h) }) :
    (((addedEdges (structureAt (2 ^ K + 2 ^ k - 1))).filter fun e => 0 < e.1.1).card : ℤ) =
      7 * 2 ^ (k - 2) - 1 := by
  dsimp only at heq
  rw [heq]
  set X : ℤ := ((2 ^ (K - 1) : ℕ) : ℤ)
  set Y : ℤ := ((2 ^ K : ℕ) : ℤ)
  set M : ℤ := ((2 ^ k : ℕ) : ℤ)
  set h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
  set q : ℕ := 2 ^ (k - 2)
  have hM4 : M = 4 * (q : ℤ) := by
    have hk2 : k = (k - 2) + 2 := by omega
    dsimp [M, q]
    rw [hk2, pow_add]
    push_cast
    ring
  have hh2 : h = 2 * (q : ℤ) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    dsimp [h, q]
    rw [hk1, pow_succ]
    ring
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
  let A : Finset Edge := (Finset.range (2 ^ (k - 1))).biUnion fun j =>
    { mkEdge (X - h + 2 * (j : ℤ), Y + M) (X - h + 2 * (j : ℤ) + 1, Y + M - 1),
      mkEdge (X - h + 2 * (j : ℤ) + 1, Y + M - 1) (X - h + 2 * (j : ℤ) + 2, Y + M) }
  let B : Finset Edge := (Finset.range (q - 1)).biUnion fun j =>
    let u := X - h - 2 * (j : ℤ)
    let v := Y + M - 2 * (j : ℤ) - 2
    { mkEdge (u - 1, v + 1) (u, v), mkEdge (u - 1, v - 1) (u, v),
      mkEdge (u - 2, v) (u - 1, v - 1) }
  let C : Finset Edge :=
    { mkEdge (X - M + 1, Y + h + 1) (X - M + 2, Y + h),
      mkEdge (X - M + 1, Y + h - 1) (X - M + 2, Y + h) }
  have hA_mem (e : Edge) (he : e ∈ A) :
      ∃ j : ℕ, j < 2 ^ (k - 1) ∧
        (e = ((X - h + 2 * (j : ℤ), Y + M), (X - h + 2 * (j : ℤ) + 1, Y + M - 1)) ∨
         e = ((X - h + 2 * (j : ℤ) + 1, Y + M - 1), (X - h + 2 * (j : ℤ) + 2, Y + M))) := by
    simp only [A, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨j, hj, rfl | rfl⟩
    · refine ⟨j, hj, Or.inl ?_⟩
      exact mkEdge_eq_of_fst_lt (by dsimp; omega)
    · refine ⟨j, hj, Or.inr ?_⟩
      exact mkEdge_eq_of_fst_lt (by dsimp; omega)
  have hB_mem (e : Edge) (he : e ∈ B) :
      ∃ j : ℕ, j < q - 1 ∧
        let u := X - h - 2 * (j : ℤ)
        let v := Y + M - 2 * (j : ℤ) - 2
        e = ((u - 1, v + 1), (u, v)) ∨
        e = ((u - 1, v - 1), (u, v)) ∨
        e = ((u - 2, v), (u - 1, v - 1)) := by
    simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨j, hj, rfl | rfl | rfl⟩
    · exact ⟨j, hj, Or.inl (mkEdge_eq_of_fst_lt (by dsimp; omega))⟩
    · exact ⟨j, hj, Or.inr (Or.inl (mkEdge_eq_of_fst_lt (by dsimp; omega)))⟩
    · exact ⟨j, hj, Or.inr (Or.inr (mkEdge_eq_of_fst_lt (by dsimp; omega)))⟩
  have hC_eq : C = {((X - M + 1, Y + h + 1), (X - M + 2, Y + h)),
      ((X - M + 1, Y + h - 1), (X - M + 2, Y + h))} := by
    dsimp [C]
    rw [mkEdge_eq_of_fst_lt (by omega), mkEdge_eq_of_fst_lt (by omega)]
  have hcardA : A.card = 2 * 2 ^ (k - 1) := by
    dsimp [A]
    rw [Finset.card_biUnion]
    · have hpair : ∀ j ∈ Finset.range (2 ^ (k - 1)),
          ({ mkEdge (X - h + 2 * (j : ℤ), Y + M) (X - h + 2 * (j : ℤ) + 1, Y + M - 1),
             mkEdge (X - h + 2 * (j : ℤ) + 1, Y + M - 1) (X - h + 2 * (j : ℤ) + 2, Y + M) } : Finset Edge).card = 2 := by
        intro j _
        rw [mkEdge_eq_of_fst_lt (by dsimp; omega), mkEdge_eq_of_fst_lt (by dsimp; omega),
          Finset.card_pair]
        intro heq_p
        have hf := congrArg (fun p : Edge => p.1.1) heq_p
        dsimp at hf
        omega
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rw [mkEdge_eq_of_fst_lt (by dsimp; omega), mkEdge_eq_of_fst_lt (by dsimp; omega)] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
        have hf := congrArg (fun p : Edge => p.1.1) h <;> dsimp at hf <;> omega
  have hcardB : B.card = 3 * (q - 1) := by
    dsimp [B]
    rw [Finset.card_biUnion]
    · have htri : ∀ j ∈ Finset.range (q - 1),
          (let u := X - h - 2 * (j : ℤ); let v := Y + M - 2 * (j : ℤ) - 2
           ({ mkEdge (u - 1, v + 1) (u, v), mkEdge (u - 1, v - 1) (u, v),
              mkEdge (u - 2, v) (u - 1, v - 1) } : Finset Edge)).card = 3 := by
        intro j _
        dsimp only
        rw [mkEdge_eq_of_fst_lt (by omega), mkEdge_eq_of_fst_lt (by omega),
          mkEdge_eq_of_fst_lt (by omega)]
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro heq1; have h1 := congrArg (fun p : Edge => p.1.2) heq1; dsimp at h1; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · have h1 := congrArg (fun p : Edge => p.1.2) h; dsimp at h1; omega
          · have h1 := congrArg (fun p : Edge => p.1.1) h; dsimp at h1; omega
      rw [Finset.sum_congr rfl htri, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rw [mkEdge_eq_of_fst_lt (by omega), mkEdge_eq_of_fst_lt (by omega),
        mkEdge_eq_of_fst_lt (by omega)] at he1 he2
      rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h | h <;>
        have hf := congrArg (fun p : Edge => p.1.1) h <;> dsimp at hf <;> omega
  have hcardC : C.card = 2 := by
    rw [hC_eq, Finset.card_pair]
    intro heq1
    have h1 := congrArg (fun p : Edge => p.1.2) heq1
    dsimp at h1
    omega
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨j1, _, h1⟩ := hA_mem e heA
    obtain ⟨j2, _, h2⟩ := hB_mem e heB
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;>
      have hf := congrArg (fun p : Edge => p.1.1) h <;> dsimp at hf <;> omega
  have hdisjAB_C : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro e heAB heC
    rw [hC_eq, Finset.mem_insert, Finset.mem_singleton] at heC
    rcases Finset.mem_union.mp heAB with heA | heB
    · obtain ⟨j1, _, h1⟩ := hA_mem e heA
      rcases h1 with rfl | rfl <;> rcases heC with h | h <;>
        have hf := congrArg (fun p : Edge => p.1.1) h <;> dsimp at hf <;> omega
    · obtain ⟨j2, hj2, h2⟩ := hB_mem e heB
      rcases h2 with rfl | rfl | rfl <;> rcases heC with h | h <;>
        have hf := congrArg (fun p : Edge => p.1.1) h <;> dsimp at hf <;> omega
  change ((A ∪ B ∪ C).card : ℤ) = 7 * 2 ^ (k - 2) - 1
  rw [Finset.card_union_of_disjoint hdisjAB_C, Finset.card_union_of_disjoint hdisjAB,
    hcardA, hcardB, hcardC]
  have hpow1 : (2 ^ (k - 1) : ℤ) = 2 * (q : ℤ) := hh2
  have hq1_z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
  have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  push_cast
  rw [hpow1, this]
  have hq_pow : (q : ℤ) = 2 ^ (k - 2) := by simp [q]
  rw [← hq_pow]
  ring

private lemma mkEdge_eq_iff (v u : Point) (e : Edge) :
    mkEdge v u = e → (v = e.1 ∧ u = e.2) ∨ (v = e.2 ∧ u = e.1) := by
  simp only [mkEdge]
  split_ifs <;> rintro rfl <;> simp

private lemma mkEdge_eq_of_eq_le (x y₁ y₂ : ℤ) (h : y₁ ≤ y₂) :
    mkEdge (x, y₁) (x, y₂) = ((x, y₁), (x, y₂)) :=
  mkEdge_eq_of_fst_eq_le rfl h

private lemma corner_geom (k K : ℕ) (hk : 2 ≤ k) (hK : 2 ^ k + 2 ≤ K) :
    let X : ℤ := ((2 ^ (K - 1) : ℕ) : ℤ)
    let Y : ℤ := ((2 ^ K : ℕ) : ℤ)
    let M : ℤ := ((2 ^ k : ℕ) : ℤ)
    let h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
    M = 2 * h ∧ Y = 2 * X ∧ 4 * M ≤ X ∧ 2 ≤ h ∧ (3 ≤ k → 4 ≤ h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1]
    push_cast
    ring
  · have h4k : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at this; exact this
    have hK1 : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hK1]
    push_cast
    ring
  · have hk2 : k + 2 ≤ K - 1 := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    have hpow : 2 ^ (k + 2) ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) hk2
    have hpowz : ((2 ^ (k + 2) : ℕ) : ℤ) ≤ ((2 ^ (K - 1) : ℕ) : ℤ) := by exact_mod_cast hpow
    have h4 : ((2 ^ (k + 2) : ℕ) : ℤ) = 4 * ((2 ^ k : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  · have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  · intro hk3
    have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this

private lemma step_E1_spec (t hn : ℕ) (ht : 2 ≤ t) (X Y M h : ℤ)
    (hh_eq : (hn : ℤ) = h) (hM : M = 2 * h) (hY : Y = 2 * X) (hXM : 4 * M ≤ X) (hh2 : 2 ≤ h)
    (h2 :
      let S₀ := structureAt t
      neighbors S₀ (X + h, Y + M) = {(X + h - 1, Y + M - 1)} ∧
      neighbors S₀ (X - M + 1, Y + h - 1) = {(X - M + 2, Y + h)} ∧
      (∀ i : ℕ, i < hn →
        neighbors S₀ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) =
          {(X - M + 2 + (i : ℤ), Y + h + (i : ℤ))}) ∧
      (∀ v ∈ vertices S₀, 0 < v.1 →
        v ≠ (X + h, Y + M) → v ≠ (X - M + 1, Y + h - 1) →
        (∀ i : ℕ, i < hn → v ≠ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))) →
        (neighbors S₀ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
        ∀ u ∈ neighbors S₀ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
          let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
          e ∈ S₀ ∨ (isDiag e = true ∧ oppDiag e ∈ S₀))) :
    let S₀ := structureAt t
    let E1 : Finset Edge :=
      { mkEdge (X + h, Y + M) (X + h, Y + M + 1),
        mkEdge (X + h, Y + M) (X + h + 1, Y + M),
        mkEdge (X - M, Y + h - 1) (X - M + 1, Y + h - 1),
        mkEdge (X - M + 1, Y + h - 2) (X - M + 1, Y + h - 1),
        mkEdge (X - M, Y + h + 1) (X - M + 1, Y + h + 1) } ∪
      ((Finset.range hn).biUnion fun i =>
        { mkEdge (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))
                 (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) }) ∪
      ((Finset.range (hn - 1)).biUnion fun i =>
        { mkEdge (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ))
                 (X - M + 2 + (i : ℤ), Y + h + 2 + (i : ℤ)) })
    (addedEdges S₀).filter (fun e => 0 < e.1.1) = E1 ∧ E1.card = 2 * hn + 4 ∧
      (∀ e ∈ E1, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 ∧ isDiag e = false ∧ 0 < e.1.1) ∧
      ∀ v : Point, 0 < v.1 → neighbors (step S₀) v = neighbors S₀ v ∪ neighbors E1 v := by
  dsimp only at h2 ⊢
  obtain ⟨hR, hL0, hSt, hother⟩ := h2
  have hS0c : ∀ e ∈ structureAt t, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(structureAt_canon t e he).1, (structureAt_canon t e he).2.2.2⟩
  let E1a : Finset Edge :=
    { mkEdge (X + h, Y + M) (X + h, Y + M + 1),
      mkEdge (X + h, Y + M) (X + h + 1, Y + M),
      mkEdge (X - M, Y + h - 1) (X - M + 1, Y + h - 1),
      mkEdge (X - M + 1, Y + h - 2) (X - M + 1, Y + h - 1),
      mkEdge (X - M, Y + h + 1) (X - M + 1, Y + h + 1) }
  let E1v : Finset Edge :=
    (Finset.range hn).biUnion fun i =>
      { mkEdge (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))
               (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) }
  let E1h : Finset Edge :=
    (Finset.range (hn - 1)).biUnion fun i =>
      { mkEdge (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ))
               (X - M + 2 + (i : ℤ), Y + h + 2 + (i : ℤ)) }
  let E1 := E1a ∪ E1v ∪ E1h
  have hE1_props : ∀ e ∈ E1, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 ∧ isDiag e = false ∧ 0 < e.1.1 := by
    intro e he
    simp only [E1, Finset.mem_union, E1a, E1v, E1h, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_range] at he
    rcases he with ((rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)]
      exact ⟨by simp [ptLe], by intro q; have := congrArg Prod.snd q; dsimp at this; omega,
        by simp [isDiag], by dsimp; omega⟩
    · rw [mkEdge_eq_of_fst_lt (by omega)]
      exact ⟨by simp [ptLe], by intro q; have := congrArg Prod.fst q; dsimp at this; omega,
        by simp [isDiag], by dsimp; omega⟩
    · rw [mkEdge_eq_of_fst_lt (by omega)]
      exact ⟨by simp [ptLe], by intro q; have := congrArg Prod.fst q; dsimp at this; omega,
        by simp [isDiag], by dsimp; omega⟩
    · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)]
      exact ⟨by simp [ptLe], by intro q; have := congrArg Prod.snd q; dsimp at this; omega,
        by simp [isDiag], by dsimp; omega⟩
    · rw [mkEdge_eq_of_fst_lt (by omega)]
      exact ⟨by simp [ptLe], by intro q; have := congrArg Prod.fst q; dsimp at this; omega,
        by simp [isDiag], by dsimp; omega⟩
    · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)]
      exact ⟨by simp [ptLe], by intro q; have := congrArg Prod.snd q; dsimp at this; omega,
        by simp [isDiag], by dsimp; omega⟩
    · rw [mkEdge_eq_of_fst_lt (by omega)]
      exact ⟨by simp [ptLe], by intro q; have := congrArg Prod.fst q; dsimp at this; omega,
        by simp [isDiag], by dsimp; omega⟩
  let T : Finset Point :=
    {(X + h, Y + M), (X - M + 1, Y + h - 1)} ∪
    (Finset.range hn).image (fun i : ℕ => (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)))
  have hE1_mem_raw : ∀ e ∈ E1, e ∈ rawCandidates (structureAt t) ∧ e ∉ structureAt t := by
    intro e he
    simp only [E1, Finset.mem_union, E1a, E1v, E1h, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_range] at he
    rcases he with ((rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · refine ⟨?_, ?_⟩
      · have hm := mem_rawCandidates_of hS0c hR (by intro q; have := congrArg Prod.fst q; omega)
          (by rw [abs_of_pos (by omega)]; omega) (nd := (0, 1)) (by dsimp [branchDirs]; simp)
        convert hm using 2; ext <;> dsimp <;> ring
      · intro hmem; have hnb := (mem_neighbors_iff hS0c _ _).mpr hmem; rw [hR, Finset.mem_singleton] at hnb
        have := congrArg Prod.snd hnb; omega
    · refine ⟨?_, ?_⟩
      · have hm := mem_rawCandidates_of hS0c hR (by intro q; have := congrArg Prod.fst q; omega)
          (by rw [abs_of_pos (by omega)]; omega) (nd := (1, 0)) (by dsimp [branchDirs]; simp)
        convert hm using 2; ext <;> dsimp <;> ring
      · intro hmem; have hnb := (mem_neighbors_iff hS0c _ _).mpr hmem; rw [hR, Finset.mem_singleton] at hnb
        have := congrArg Prod.fst hnb; omega
    · refine ⟨?_, ?_⟩
      · have hm := mem_rawCandidates_of hS0c hL0 (by intro q; have := congrArg Prod.fst q; omega)
          (by rw [abs_of_pos (by omega)]; omega) (nd := (-1, 0)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; ext <;> dsimp <;> ring
      · intro hmem
        rw [mkEdge_comm] at hmem
        have hnb := (mem_neighbors_iff hS0c _ _).mpr hmem; rw [hL0, Finset.mem_singleton] at hnb
        have := congrArg Prod.fst hnb; omega
    · refine ⟨?_, ?_⟩
      · have hm := mem_rawCandidates_of hS0c hL0 (by intro q; have := congrArg Prod.fst q; omega)
          (by rw [abs_of_pos (by omega)]; omega) (nd := (0, -1)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; ext <;> dsimp <;> ring
      · intro hmem
        rw [mkEdge_comm] at hmem
        have hnb := (mem_neighbors_iff hS0c _ _).mpr hmem; rw [hL0, Finset.mem_singleton] at hnb
        have := congrArg Prod.snd hnb; omega
    · have hi0 := hSt 0 (by omega)
      simp only [Nat.cast_zero, add_zero] at hi0
      refine ⟨?_, ?_⟩
      · have hm := mem_rawCandidates_of hS0c hi0 (by intro q; have := congrArg Prod.fst q; omega)
          (by rw [abs_of_pos (by omega)]; omega) (nd := (-1, 0)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; ext <;> dsimp <;> ring
      · intro hmem
        rw [mkEdge_comm] at hmem
        have hnb := (mem_neighbors_iff hS0c _ _).mpr hmem; rw [hi0, Finset.mem_singleton] at hnb
        have := congrArg Prod.fst hnb; omega
    · have hsi := hSt i hi
      refine ⟨?_, ?_⟩
      · have hm := mem_rawCandidates_of hS0c hsi (by intro q; have := congrArg Prod.fst q; omega)
          (by rw [abs_of_pos (by omega)]; omega) (nd := (0, 1)) (by dsimp [branchDirs]; simp)
        convert hm using 2; ext <;> dsimp <;> ring
      · intro hmem; have hnb := (mem_neighbors_iff hS0c _ _).mpr hmem; rw [hsi, Finset.mem_singleton] at hnb
        have := congrArg Prod.snd hnb; omega
    · have hsi := hSt (i + 1) (by omega)
      have hp1 : (X - M + 1 + ((i + 1 : ℕ) : ℤ) + (-1 : ℤ),
          Y + h + 1 + ((i + 1 : ℕ) : ℤ) + (0 : ℤ)) =
          (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) := by
        ext <;> dsimp <;> push_cast <;> ring
      have hp2 : (X - M + 1 + ((i + 1 : ℕ) : ℤ), Y + h + 1 + ((i + 1 : ℕ) : ℤ)) =
          (X - M + 2 + (i : ℤ), Y + h + 2 + (i : ℤ)) := by
        ext <;> dsimp <;> push_cast <;> ring
      refine ⟨?_, ?_⟩
      · have hm := mem_rawCandidates_of hS0c hsi (by intro q; have := congrArg Prod.fst q; omega)
          (by rw [abs_of_pos (by omega)]; omega) (nd := (-1, 0)) (by dsimp [branchDirs]; simp)
        rw [hp1, hp2, mkEdge_comm] at hm
        exact hm
      · intro hmem
        have hm2 : mkEdge (X - M + 1 + ((i + 1 : ℕ) : ℤ), Y + h + 1 + ((i + 1 : ℕ) : ℤ))
            (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) ∈ structureAt t := by
          rw [mkEdge_comm, hp2]
          exact hmem
        have hnb := (mem_neighbors_iff hS0c _ _).mpr hm2
        rw [hsi, Finset.mem_singleton] at hnb
        have := congrArg Prod.fst hnb; push_cast at this; omega
  have hE1_eq : (addedEdges (structureAt t)).filter (fun e => 0 < e.1.1) = E1 := by
    apply addedEdges_filter_pos_eq T E1
    · intro e he
      obtain ⟨hraw, hnS⟩ := hE1_mem_raw e he
      have hd := (hE1_props e he).2.2.1
      have hpos := (hE1_props e he).2.2.2
      exact ⟨hraw, hpos, hnS, fun ⟨hdt, _⟩ => by simp [hd] at hdt⟩
    · intro e he ⟨hdt, _⟩
      have hd := (hE1_props e he).2.2.1
      simp [hd] at hdt
    · intro v hv hvpos hvT hc1 h0 hw u hu nd hnd
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range, not_or, not_exists, not_and] at hvT
      exact hother v hv hvpos hvT.1.1 hvT.1.2 (fun i hi => fun heq => hvT.2 i hi heq.symm)
        hc1 h0 hw u hu nd hnd
    · intro v hvT _ _ _ u hu nd hnd
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range] at hvT
      rcases hvT with (rfl | rfl) | ⟨i, hi, rfl⟩
      · rw [hR, Finset.mem_singleton] at hu; subst hu
        have hdeq : ((X + h) - (X + h - 1), (Y + M) - (Y + M - 1)) = (1, 1) := by ext <;> dsimp <;> ring
        rw [hdeq] at hnd; dsimp [branchDirs] at hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
        right; simp only [E1, E1a, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases hnd with rfl | rfl
        · left; left; right; left
          exact congrArg (mkEdge _) (Prod.ext (by ring) (by ring))
        · left; left; left
          exact congrArg (mkEdge _) (Prod.ext (by ring) (by ring))
      · rw [hL0, Finset.mem_singleton] at hu; subst hu
        have hdeq : ((X - M + 1) - (X - M + 2), (Y + h - 1) - (Y + h)) = (-1, -1) := by ext <;> dsimp <;> ring
        rw [hdeq] at hnd; dsimp [branchDirs] at hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
        right; simp only [E1, E1a, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases hnd with rfl | rfl
        · left; left; right; right; left; rw [mkEdge_comm]
          exact congrArg (mkEdge · _) (Prod.ext (by dsimp; ring) (by dsimp; ring))
        · left; left; right; right; right; left; rw [mkEdge_comm]
          exact congrArg (mkEdge · _) (Prod.ext (by dsimp; ring) (by dsimp; ring))
      · rw [hSt i hi, Finset.mem_singleton] at hu; subst hu
        have hdeq : ((X - M + 1 + (i : ℤ)) - (X - M + 2 + (i : ℤ)),
            (Y + h + 1 + (i : ℤ)) - (Y + h + (i : ℤ))) = (-1, 1) := by ext <;> dsimp <;> ring
        rw [hdeq] at hnd; dsimp [branchDirs] at hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
        right; simp only [E1, E1a, E1v, E1h, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_range]
        rcases hnd with rfl | rfl
        · cases i with
          | zero =>
            left; left; right; right; right; right; rw [mkEdge_comm]
            congr 1 <;> exact Prod.ext (by ring) (by ring)
          | succ j =>
            right; refine ⟨j, by omega, ?_⟩
            rw [mkEdge_comm]
            have hp1 : (X - M + 1 + ((j + 1 : ℕ) : ℤ) + (-1 : ℤ),
                Y + h + 1 + ((j + 1 : ℕ) : ℤ) + (0 : ℤ)) =
                (X - M + 1 + (j : ℤ), Y + h + 2 + (j : ℤ)) := by
              ext <;> dsimp <;> push_cast <;> ring
            have hp2 : (X - M + 1 + ((j + 1 : ℕ) : ℤ), Y + h + 1 + ((j + 1 : ℕ) : ℤ)) =
                (X - M + 2 + (j : ℤ), Y + h + 2 + (j : ℤ)) := by
              ext <;> dsimp <;> push_cast <;> ring
            rw [hp1, hp2]
        · left; right; refine ⟨i, hi, ?_⟩
          exact congrArg (mkEdge _) (Prod.ext (by dsimp; ring) (by dsimp; ring))
  have hE1_card : E1.card = 2 * hn + 4 := by
    have hE1a_c : E1a.card = 5 := by
      dsimp [E1a]
      rw [mkEdge_eq_of_eq_le _ _ _ (by omega), mkEdge_eq_of_fst_lt (by omega),
        mkEdge_eq_of_fst_lt (by omega), mkEdge_eq_of_eq_le _ _ _ (by omega),
        mkEdge_eq_of_fst_lt (by omega)]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have h1 := congrArg (fun p : Edge => p.1.2) h; dsimp at h1; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> have h1 := congrArg (fun p : Edge => p.1.1) h <;>
          have h2 := congrArg (fun p : Edge => p.1.2) h <;> dsimp at h1 h2 <;> omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> have h1 := congrArg (fun p : Edge => p.1.1) h <;>
          have h2 := congrArg (fun p : Edge => p.2.1) h <;> dsimp at h1 h2 <;> omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h) <;> have h1 := congrArg (fun p : Edge => p.1.1) h <;>
          have h2 := congrArg (fun p : Edge => p.2.2) h <;> dsimp at h1 h2 <;> omega
    have hE1v_c : E1v.card = hn := by
      dsimp [E1v]
      rw [Finset.card_biUnion]
      · simp
      · intro i1 _ i2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_singleton]
        intro q
        have h1 := congrArg (fun p : Edge => p.1.1) q
        rw [mkEdge_eq_of_eq_le _ _ _ (by omega), mkEdge_eq_of_eq_le _ _ _ (by omega)] at h1
        dsimp at h1; omega
    have hE1h_c : E1h.card = hn - 1 := by
      dsimp [E1h]
      rw [Finset.card_biUnion]
      · simp
      · intro i1 _ i2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_singleton]
        intro q
        have h1 := congrArg (fun p : Edge => p.1.1) q
        rw [mkEdge_eq_of_fst_lt (by omega), mkEdge_eq_of_fst_lt (by omega)] at h1
        dsimp at h1; omega
    have hdisj_av : Disjoint E1a E1v := by
      rw [Finset.disjoint_left]
      intro e hea hev
      simp only [E1a, Finset.mem_insert, Finset.mem_singleton] at hea
      simp only [E1v, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton] at hev
      rcases hev with ⟨i, hi, rfl⟩
      rw [mkEdge_eq_of_eq_le _ _ _ (by omega)] at hea
      rcases hea with h | h | h | h | h
      · have := congrArg (fun p : Edge => p.1.1) h; rw [mkEdge_eq_of_eq_le _ _ _ (by omega)] at this; dsimp at this; omega
      · have := congrArg (fun p : Edge => p.2.1) h; rw [mkEdge_eq_of_fst_lt (by omega)] at this; dsimp at this; omega
      · have := congrArg (fun p : Edge => p.2.2) h; rw [mkEdge_eq_of_fst_lt (by omega)] at this; dsimp at this; omega
      · have := congrArg (fun p : Edge => p.1.2) h; rw [mkEdge_eq_of_eq_le _ _ _ (by omega)] at this; dsimp at this; omega
      · have := congrArg (fun p : Edge => p.2.2) h; rw [mkEdge_eq_of_fst_lt (by omega)] at this; dsimp at this; omega
    have hdisj_avh : Disjoint (E1a ∪ E1v) E1h := by
      rw [Finset.disjoint_left]
      intro e he1 heh
      simp only [E1h, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton] at heh
      rcases heh with ⟨i, hi, rfl⟩
      rw [Finset.mem_union] at he1
      rcases he1 with hea | hev
      · simp only [E1a, Finset.mem_insert, Finset.mem_singleton] at hea
        rw [mkEdge_eq_of_fst_lt (by omega)] at hea
        rcases hea with h | h | h | h | h
        · have := congrArg (fun p : Edge => p.2.1) h; rw [mkEdge_eq_of_eq_le _ _ _ (by omega)] at this; dsimp at this; omega
        · have := congrArg (fun p : Edge => p.1.1) h; rw [mkEdge_eq_of_fst_lt (by omega)] at this; dsimp at this; omega
        · have := congrArg (fun p : Edge => p.1.2) h; rw [mkEdge_eq_of_fst_lt (by omega)] at this; dsimp at this; omega
        · have := congrArg (fun p : Edge => p.2.1) h; rw [mkEdge_eq_of_eq_le _ _ _ (by omega)] at this; dsimp at this; omega
        · have := congrArg (fun p : Edge => p.1.2) h; rw [mkEdge_eq_of_fst_lt (by omega)] at this; dsimp at this; omega
      · simp only [E1v, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton] at hev
        rcases hev with ⟨j, hj, h⟩
        have h1 := congrArg (fun p : Edge => p.1.1) h
        have h2 := congrArg (fun p : Edge => p.2.1) h
        rw [mkEdge_eq_of_eq_le _ _ _ (by omega), mkEdge_eq_of_fst_lt (by omega)] at h1 h2
        dsimp at h1 h2; omega
    change (E1a ∪ E1v ∪ E1h).card = 2 * hn + 4
    rw [Finset.card_union_of_disjoint hdisj_avh, Finset.card_union_of_disjoint hdisj_av,
      hE1a_c, hE1v_c, hE1h_c]
    omega
  refine ⟨hE1_eq, hE1_card, hE1_props, ?_⟩
  intro v hvpos
  refine step_pos_neighbors ht E1 hE1_eq (fun e he => ⟨(hE1_props e he).1, (hE1_props e he).2.1⟩)
    (fun w hw hw1 hc1 h0 hw2 u hu nd hnd => ?_) hvpos
  have hw_not_T : w ∉ T := by
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨⟨fun q => by have := congrArg Prod.fst q; omega,
             fun q => by have := congrArg Prod.fst q; omega⟩,
            fun i _ q => by have := congrArg Prod.fst q; dsimp at this; omega⟩
  simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range, not_or, not_exists, not_and] at hw_not_T
  exact hother w hw (by omega) hw_not_T.1.1 hw_not_T.1.2 (fun i hi h => hw_not_T.2 i hi h.symm)
    hc1 h0 hw2 u hu nd hnd

private lemma mkEdge_eq_mkEdge_iff {v w a b : Point}
    (hab : a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))
    (h : mkEdge v w = mkEdge a b) : (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  have hpt : ptLe a b = true := by
    simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact hab
  simp only [mkEdge, hpt, ↓reduceIte] at h
  exact mkEdge_eq_iff v w (a, b) h

private lemma e1_tip_nbrs (hn : ℕ) (X Y M h : ℤ)
    (hh_eq : (hn : ℤ) = h) (hM : M = 2 * h) (_hXM : 4 * M ≤ X) (hh4 : 4 ≤ h) :
    let E1a : Finset Edge :=
      { mkEdge (X + h, Y + M) (X + h, Y + M + 1),
        mkEdge (X + h, Y + M) (X + h + 1, Y + M),
        mkEdge (X - M, Y + h - 1) (X - M + 1, Y + h - 1),
        mkEdge (X - M + 1, Y + h - 2) (X - M + 1, Y + h - 1),
        mkEdge (X - M, Y + h + 1) (X - M + 1, Y + h + 1) }
    let E1v : Finset Edge :=
      (Finset.range hn).biUnion fun i =>
        { mkEdge (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))
                 (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) }
    let E1h : Finset Edge :=
      (Finset.range (hn - 1)).biUnion fun i =>
        { mkEdge (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ))
                 (X - M + 2 + (i : ℤ), Y + h + 2 + (i : ℤ)) }
    let E1 := E1a ∪ E1v ∪ E1h
    (∀ e ∈ E1, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2) →
    (∀ e ∈ E1, X - M ≤ e.1.1 ∧ e.1.1 ≤ e.2.1 ∧ e.2.1 ≤ X + h + 1 ∧
      Y + h - 2 ≤ e.1.2 ∧ e.1.2 ≤ Y + M + 1 ∧ Y + h - 1 ≤ e.2.2 ∧ e.2.2 ≤ Y + M + 1) ∧
    neighbors E1 (X + h, Y + M + 1) = {(X + h, Y + M)} ∧
    neighbors E1 (X - h, Y + M + 1) = {(X - h, Y + M)} ∧
    neighbors E1 (X - M, Y + h + 1) = {(X - M + 1, Y + h + 1)} ∧
    neighbors E1 (X - M, Y + h - 1) = {(X - M + 1, Y + h - 1)} ∧
    neighbors E1 (X - M + 1, Y + h - 2) = {(X - M + 1, Y + h - 1)} := by
  intro E1a E1v E1h E1 hE1c
  have hE1_bounds : ∀ e ∈ E1, X - M ≤ e.1.1 ∧ e.1.1 ≤ e.2.1 ∧ e.2.1 ≤ X + h + 1 ∧
      Y + h - 2 ≤ e.1.2 ∧ e.1.2 ≤ Y + M + 1 ∧ Y + h - 1 ≤ e.2.2 ∧ e.2.2 ≤ Y + M + 1 := by
    intro e he
    simp only [E1, E1a, E1v, E1h, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_range] at he
    rcases he with ((rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)]; dsimp; omega
    · rw [mkEdge_eq_of_fst_lt (by omega)]; dsimp; omega
    · rw [mkEdge_eq_of_fst_lt (by omega)]; dsimp; omega
    · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)]; dsimp; omega
    · rw [mkEdge_eq_of_fst_lt (by omega)]; dsimp; omega
    · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)]; dsimp; omega
    · rw [mkEdge_eq_of_fst_lt (by omega)]; dsimp; omega
  have hE1_n1 : neighbors E1 (X + h, Y + M + 1) = {(X + h, Y + M)} := by
    ext w; rw [mem_neighbors_iff hE1c, Finset.mem_singleton]; constructor
    · intro hm
      simp only [E1, E1a, E1v, E1h, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_range] at hm
      rcases hm with ((h | h | h | h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩ <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;>
        first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp only [E1, E1a, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      left; left; left; exact mkEdge_comm _ _
  have hE1_n2 : neighbors E1 (X - h, Y + M + 1) = {(X - h, Y + M)} := by
    ext w; rw [mem_neighbors_iff hE1c, Finset.mem_singleton]; constructor
    · intro hm
      simp only [E1, E1a, E1v, E1h, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_range] at hm
      rcases hm with ((h | h | h | h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩ <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;>
        first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp only [E1, E1v, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton]
      left; right; refine ⟨hn - 1, by omega, ?_⟩
      rw [mkEdge_comm]
      have hc : ((hn - 1 : ℕ) : ℤ) = h - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; omega
      congr 1 <;> exact Prod.ext (by rw [hc]; omega) (by rw [hc]; omega)
  have hE1_n3 : neighbors E1 (X - M, Y + h + 1) = {(X - M + 1, Y + h + 1)} := by
    ext w; rw [mem_neighbors_iff hE1c, Finset.mem_singleton]; constructor
    · intro hm
      simp only [E1, E1a, E1v, E1h, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_range] at hm
      rcases hm with ((h | h | h | h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩ <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;>
        first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp [E1, E1a]
  have hE1_n4 : neighbors E1 (X - M, Y + h - 1) = {(X - M + 1, Y + h - 1)} := by
    ext w; rw [mem_neighbors_iff hE1c, Finset.mem_singleton]; constructor
    · intro hm
      simp only [E1, E1a, E1v, E1h, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_range] at hm
      rcases hm with ((h | h | h | h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩ <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;>
        first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp [E1, E1a]
  have hE1_n5 : neighbors E1 (X - M + 1, Y + h - 2) = {(X - M + 1, Y + h - 1)} := by
    ext w; rw [mem_neighbors_iff hE1c, Finset.mem_singleton]; constructor
    · intro hm
      simp only [E1, E1a, E1v, E1h, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_range] at hm
      rcases hm with ((h | h | h | h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩ <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;>
        first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp [E1, E1a]
  exact ⟨hE1_bounds, hE1_n1, hE1_n2, hE1_n3, hE1_n4, hE1_n5⟩

private lemma e2_props_lemma (X Y M h : ℤ)
    (hM : M = 2 * h) (_hY : Y = 2 * X) (hXM : 4 * M ≤ X) (hh4 : 4 ≤ h) :
    let E2 : Finset Edge :=
      { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
        mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
        mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
        mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
        mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
        mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
    ∀ e ∈ E2, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 ∧ isDiag e = true ∧ 0 < e.1.1 := by
  intro E2 e he
  simp only [E2, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [mkEdge_eq_of_fst_lt (by omega)] <;>
    dsimp only <;>
    refine ⟨by simp [ptLe], by intro q; have := congrArg Prod.fst q; omega, ?_, by omega⟩ <;>
    · simp only [isDiag, bne_iff_ne, Bool.and_eq_true]; constructor <;> omega

private lemma e2_self_lemma (X Y M h : ℤ)
    (hM : M = 2 * h) (hh4 : 4 ≤ h) :
    let E2 : Finset Edge :=
      { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
        mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
        mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
        mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
        mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
        mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
    ∀ e ∈ E2, ¬ (isDiag e = true ∧ oppDiag e ∈ E2) := by
  intro E2 e he ⟨_, hopp⟩
  have hcheck : ∀ p q c d : Point, c.1 < d.1 →
      (p.1 ≠ c.1 ∨ p.2 ≠ c.2 ∨ q.1 ≠ d.1 ∨ q.2 ≠ d.2) →
      (p, q) ≠ mkEdge c d := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩ hcd hne hq
    rw [mkEdge_eq_of_fst_lt hcd] at hq
    simp only [Prod.mk.injEq] at hq hne ⊢
    omega
  simp only [E2, Finset.mem_insert, Finset.mem_singleton] at he hopp
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [oppDiag_mkEdge, mkEdge_eq_of_fst_lt (by omega)] at hopp
    dsimp only at hopp
    rcases hopp with h | h | h | h | h | h | h | h | h | h <;>
      exact absurd h (hcheck _ _ _ _ (by omega) (by omega))

private lemma e2_card_lemma (X Y M h : ℤ)
    (hM : M = 2 * h) (hh4 : 4 ≤ h) :
    ({ mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
       mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
       mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
       mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
       mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
       mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
       mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
       mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
       mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
       mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) } : Finset Edge).card = 10 := by
  repeat rw [mkEdge_eq_of_fst_lt (by omega)]
  repeat (
    rw [Finset.card_insert_of_notMem]; swap
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega)
  rw [Finset.card_singleton]

private lemma e2_T2_step (S₁ : Finset Edge) (X Y M h : ℤ)
    (hS1_n1 : neighbors S₁ (X + h, Y + M + 1) = {(X + h, Y + M)})
    (hS1_n2 : neighbors S₁ (X - h, Y + M + 1) = {(X - h, Y + M)})
    (hS1_n3 : neighbors S₁ (X - M, Y + h + 1) = {(X - M + 1, Y + h + 1)})
    (hS1_n4 : neighbors S₁ (X - M, Y + h - 1) = {(X - M + 1, Y + h - 1)})
    (hS1_n5 : neighbors S₁ (X - M + 1, Y + h - 2) = {(X - M + 1, Y + h - 1)}) :
    let T2 : Finset Point :=
      {(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
       (X - M, Y + h - 1), (X - M + 1, Y + h - 2)}
    let E2 : Finset Edge :=
      { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
        mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
        mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
        mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
        mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
        mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
    ∀ v ∈ T2,
      (neighbors S₁ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors S₁ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        (e ∈ S₁ ∨ (isDiag e = true ∧ oppDiag e ∈ S₁)) ∨ e ∈ E2 := by
  intro T2 E2 v hv _ _ _ u hu nd hnd
  right
  simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [hS1_n1, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X + h, Y + M + 1).1 - (X + h, Y + M).1, (X + h, Y + M + 1).2 - (X + h, Y + M).2) = [(1, 1), (-1, 1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X + h, Y + M + 1).1 + (1 : ℤ), (X + h, Y + M + 1).2 + (1 : ℤ)) = (X + h + 1, Y + M + 2) :=
        Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
    · have heq : ((X + h, Y + M + 1).1 + (-1 : ℤ), (X + h, Y + M + 1).2 + (1 : ℤ)) = (X + h - 1, Y + M + 2) :=
        Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
  · rw [hS1_n2, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - h, Y + M + 1).1 - (X - h, Y + M).1, (X - h, Y + M + 1).2 - (X - h, Y + M).2) = [(1, 1), (-1, 1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - h, Y + M + 1).1 + (1 : ℤ), (X - h, Y + M + 1).2 + (1 : ℤ)) = (X - h + 1, Y + M + 2) :=
        Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
    · have heq : ((X - h, Y + M + 1).1 + (-1 : ℤ), (X - h, Y + M + 1).2 + (1 : ℤ)) = (X - h - 1, Y + M + 2) :=
        Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
  · rw [hS1_n3, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - M, Y + h + 1).1 - (X - M + 1, Y + h + 1).1, (X - M, Y + h + 1).2 - (X - M + 1, Y + h + 1).2) = [(-1, 1), (-1, -1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - M, Y + h + 1).1 + (-1 : ℤ), (X - M, Y + h + 1).2 + (1 : ℤ)) = (X - M - 1, Y + h + 2) :=
        Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
    · have heq : ((X - M, Y + h + 1).1 + (-1 : ℤ), (X - M, Y + h + 1).2 + (-1 : ℤ)) = (X - M - 1, Y + h) :=
        Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
  · rw [hS1_n4, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - M, Y + h - 1).1 - (X - M + 1, Y + h - 1).1, (X - M, Y + h - 1).2 - (X - M + 1, Y + h - 1).2) = [(-1, 1), (-1, -1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - M, Y + h - 1).1 + (-1 : ℤ), (X - M, Y + h - 1).2 + (1 : ℤ)) = (X - M - 1, Y + h) :=
        Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
    · have heq : ((X - M, Y + h - 1).1 + (-1 : ℤ), (X - M, Y + h - 1).2 + (-1 : ℤ)) = (X - M - 1, Y + h - 2) :=
        Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
  · rw [hS1_n5, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - M + 1, Y + h - 2).1 - (X - M + 1, Y + h - 1).1, (X - M + 1, Y + h - 2).2 - (X - M + 1, Y + h - 1).2) = [(1, -1), (-1, -1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - M + 1, Y + h - 2).1 + (1 : ℤ), (X - M + 1, Y + h - 2).2 + (-1 : ℤ)) = (X - M + 2, Y + h - 3) :=
        Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]
    · have heq : ((X - M + 1, Y + h - 2).1 + (-1 : ℤ), (X - M + 1, Y + h - 2).2 + (-1 : ℤ)) = (X - M, Y + h - 3) :=
        Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, eq_self_iff_true, true_or, or_true]

private lemma step_E2_spec (t hn : ℕ) (ht : 2 ≤ t) (X Y M h : ℤ)
    (hh_eq : (hn : ℤ) = h) (hM : M = 2 * h) (hY : Y = 2 * X) (hXM : 4 * M ≤ X) (hh4 : 4 ≤ h)
    (h2 :
      let S₀ := structureAt t
      neighbors S₀ (X + h, Y + M) = {(X + h - 1, Y + M - 1)} ∧
      neighbors S₀ (X - M + 1, Y + h - 1) = {(X - M + 2, Y + h)} ∧
      (∀ i : ℕ, i < hn →
        neighbors S₀ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) =
          {(X - M + 2 + (i : ℤ), Y + h + (i : ℤ))}) ∧
      (∀ v ∈ vertices S₀, 0 < v.1 →
        v ≠ (X + h, Y + M) → v ≠ (X - M + 1, Y + h - 1) →
        (∀ i : ℕ, i < hn → v ≠ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))) →
        (neighbors S₀ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
        ∀ u ∈ neighbors S₀ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
          let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
          e ∈ S₀ ∨ (isDiag e = true ∧ oppDiag e ∈ S₀)) ∧
      (∀ v ∈ vertices S₀, 0 < v.1 → Y < v.2 →
        v.2 ≤ Y + M ∧ v.2 - v.1 ≤ Y - X + 3 * h ∧ X - M + 1 ≤ v.1 ∧
        (v.1 = X - M + 1 → Y + h - 1 ≤ v.2) ∧
        (v.1 = X - M + 2 → Y + h ≤ v.2))) :
    let S₁ := step (structureAt t)
    let E2 : Finset Edge :=
      { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
        mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
        mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
        mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
        mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
        mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
    (addedEdges S₁).filter (fun e => 0 < e.1.1) = E2 ∧ E2.card = 10 ∧
      (∀ e ∈ E2, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 ∧ isDiag e = true ∧ 0 < e.1.1) ∧
      (∀ v : Point, 0 < v.1 → neighbors (step S₁) v = neighbors S₁ v ∪ neighbors E2 v) ∧
      neighbors S₁ (X + h, Y + M + 1) = {(X + h, Y + M)} ∧
      neighbors S₁ (X - h, Y + M + 1) = {(X - h, Y + M)} ∧
      neighbors S₁ (X - M, Y + h + 1) = {(X - M + 1, Y + h + 1)} ∧
      neighbors S₁ (X - M, Y + h - 1) = {(X - M + 1, Y + h - 1)} ∧
      neighbors S₁ (X - M + 1, Y + h - 2) = {(X - M + 1, Y + h - 1)} ∧
      (∀ v ∈ vertices S₁, 0 < v.1 →
        v ≠ (X + h, Y + M + 1) → v ≠ (X - h, Y + M + 1) →
        v ≠ (X - M, Y + h + 1) → v ≠ (X - M, Y + h - 1) → v ≠ (X - M + 1, Y + h - 2) →
        (neighbors S₁ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
        ∀ u ∈ neighbors S₁ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
          let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
          e ∈ S₁ ∨ (isDiag e = true ∧ oppDiag e ∈ S₁)) ∧
      (∀ v : Point,
        v ∈ ({(X + h - 1, Y + M + 2), (X + h + 1, Y + M + 2),
              (X - h - 1, Y + M + 2), (X - h + 1, Y + M + 2),
              (X - M - 1, Y + h + 2), (X - M - 1, Y + h), (X - M - 1, Y + h - 2),
              (X - M, Y + h - 3), (X - M + 2, Y + h - 3)} : Finset Point) →
        v ∉ vertices S₁) := by
  dsimp only at h2 ⊢
  obtain ⟨hR, hL0, hSt, hother, hExt⟩ := h2
  obtain ⟨hE1_eq, _, hE1_props, hS1_nbr⟩ :=
    step_E1_spec t hn ht X Y M h hh_eq hM hY hXM (by omega) ⟨hR, hL0, hSt, hother⟩
  let S₀ := structureAt t
  let S₁ := step S₀
  let E1a : Finset Edge :=
    { mkEdge (X + h, Y + M) (X + h, Y + M + 1),
      mkEdge (X + h, Y + M) (X + h + 1, Y + M),
      mkEdge (X - M, Y + h - 1) (X - M + 1, Y + h - 1),
      mkEdge (X - M + 1, Y + h - 2) (X - M + 1, Y + h - 1),
      mkEdge (X - M, Y + h + 1) (X - M + 1, Y + h + 1) }
  let E1v : Finset Edge :=
    (Finset.range hn).biUnion fun i =>
      { mkEdge (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))
               (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) }
  let E1h : Finset Edge :=
    (Finset.range (hn - 1)).biUnion fun i =>
      { mkEdge (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ))
               (X - M + 2 + (i : ℤ), Y + h + 2 + (i : ℤ)) }
  let E1 := E1a ∪ E1v ∪ E1h
  have hS0c : ∀ e ∈ S₀, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(structureAt_canon t e he).1, (structureAt_canon t e he).2.2.2⟩
  have hE1c : ∀ e ∈ E1, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hE1_props e he).1, (hE1_props e he).2.1⟩
  have hS1c : ∀ e ∈ S₁, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(structureAt_canon (t + 1) e (by rw [structureAt_succ_eq t (by omega)]; exact he)).1,
      (structureAt_canon (t + 1) e (by rw [structureAt_succ_eq t (by omega)]; exact he)).2.2.2⟩
  have hS0_sub : S₀ ⊆ S₁ := Finset.subset_union_left
  have hS1_v_pos : ∀ {v : Point}, 0 < v.1 → v ∈ vertices S₁ → v ∈ vertices S₀ ∨ v ∈ vertices E1 := by
    intro v hvpos hv1
    rw [mem_vertices_iff_neighbors_nonempty hS1c, hS1_nbr v hvpos, Finset.union_nonempty,
      ← mem_vertices_iff_neighbors_nonempty hS0c, ← mem_vertices_iff_neighbors_nonempty hE1c] at hv1
    exact hv1
  obtain ⟨hE1_bounds, hE1_n1, hE1_n2, hE1_n3, hE1_n4, hE1_n5⟩ :=
    e1_tip_nbrs hn X Y M h hh_eq hM hXM hh4 hE1c
  have hnotE1_of : ∀ p : Point,
      (p.1 < X - M ∨ X + h + 1 < p.1 ∨ p.2 < Y + h - 2 ∨ Y + M + 1 < p.2) →
      p ∉ vertices E1 := by
    intro p hp hv
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with ⟨e, he, rfl | rfl⟩ <;> have hb := hE1_bounds e he <;> omega
  have hnotS0_of : ∀ p : Point, 0 < p.1 → Y < p.2 →
      ¬ (p.2 ≤ Y + M ∧ p.2 - p.1 ≤ Y - X + 3 * h ∧ X - M + 1 ≤ p.1 ∧
         (p.1 = X - M + 1 → Y + h - 1 ≤ p.2) ∧ (p.1 = X - M + 2 → Y + h ≤ p.2)) →
      p ∉ vertices S₀ := by
    intro p hp1 hp2 hbad hv
    exact hbad (hExt p hv hp1 hp2)
  have hnotS1_pos : ∀ p : Point, 0 < p.1 → p ∉ vertices S₀ → p ∉ vertices E1 → p ∉ vertices S₁ := by
    intro p hp1 hns0 hne1 hv1
    rcases hS1_v_pos hp1 hv1 with h | h <;> contradiction
  let E2 : Finset Edge :=
    { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
      mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
      mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
      mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
      mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
      mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
      mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
      mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
      mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
      mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
  have hE2_props := e2_props_lemma X Y M h hM hY hXM hh4
  have hE2_self := e2_self_lemma X Y M h hM hh4
  have hE2_card := e2_card_lemma X Y M h hM hh4
  have hT2_nS0 :
      (X + h, Y + M + 1) ∉ vertices S₀ ∧ (X - h, Y + M + 1) ∉ vertices S₀ ∧
      (X - M, Y + h + 1) ∉ vertices S₀ ∧ (X - M, Y + h - 1) ∉ vertices S₀ ∧
      (X - M + 1, Y + h - 2) ∉ vertices S₀ := by
    refine ⟨hnotS0_of _ (by omega) (by omega) (by omega), hnotS0_of _ (by omega) (by omega) (by omega),
      hnotS0_of _ (by omega) (by omega) (by omega), hnotS0_of _ (by omega) (by omega) (by omega),
      hnotS0_of _ (by omega) (by omega) (fun ⟨_, _, _, q, _⟩ => by have := q rfl; omega)⟩
  have hS1_n1 : neighbors S₁ (X + h, Y + M + 1) = {(X + h, Y + M)} := by
    rw [hS1_nbr _ (by omega),
      Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
        hT2_nS0.1 ((mem_vertices_iff_neighbors_nonempty hS0c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE1_n1]
  have hS1_n2 : neighbors S₁ (X - h, Y + M + 1) = {(X - h, Y + M)} := by
    rw [hS1_nbr _ (by omega),
      Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
        hT2_nS0.2.1 ((mem_vertices_iff_neighbors_nonempty hS0c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE1_n2]
  have hS1_n3 : neighbors S₁ (X - M, Y + h + 1) = {(X - M + 1, Y + h + 1)} := by
    rw [hS1_nbr _ (by omega),
      Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
        hT2_nS0.2.2.1 ((mem_vertices_iff_neighbors_nonempty hS0c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE1_n3]
  have hS1_n4 : neighbors S₁ (X - M, Y + h - 1) = {(X - M + 1, Y + h - 1)} := by
    rw [hS1_nbr _ (by omega),
      Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
        hT2_nS0.2.2.2.1 ((mem_vertices_iff_neighbors_nonempty hS0c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE1_n4]
  have hS1_n5 : neighbors S₁ (X - M + 1, Y + h - 2) = {(X - M + 1, Y + h - 1)} := by
    rw [hS1_nbr _ (by omega),
      Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
        hT2_nS0.2.2.2.2 ((mem_vertices_iff_neighbors_nonempty hS0c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE1_n5]
  let T2 : Finset Point :=
    {(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
     (X - M, Y + h - 1), (X - M + 1, Y + h - 2)}
  have hother_S1 : ∀ v ∈ vertices S₁, 0 < v.1 → v ∉ T2 →
      (neighbors S₁ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors S₁ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        e ∈ S₁ ∨ (isDiag e = true ∧ oppDiag e ∈ S₁) := by
    intro v hv1 hvpos hvT2 hc1 h0 hw u hu nd hnd
    rcases hS1_v_pos hvpos hv1 with hv0 | hvE1
    · by_cases hvR : v = (X + h, Y + M)
      · subst hvR
        have hn1 : (X + h - 1, Y + M - 1) ∈ neighbors S₁ (X + h, Y + M) := by
          rw [hS1_nbr _ hvpos]; apply Finset.mem_union_left; rw [hR]; simp
        have hn2 : (X + h, Y + M + 1) ∈ neighbors S₁ (X + h, Y + M) := by
          rw [hS1_nbr _ hvpos]; apply Finset.mem_union_right
          rw [mem_neighbors_iff hE1c]; simp [E1, E1a]
        have h2le : 2 ≤ (neighbors S₁ (X + h, Y + M)).card := by
          have : {(X + h - 1, Y + M - 1), (X + h, Y + M + 1)} ⊆ neighbors S₁ (X + h, Y + M) := by
            intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption
          calc 2 = ({(X + h - 1, Y + M - 1), (X + h, Y + M + 1)} : Finset Point).card :=
                (Finset.card_pair (by intro q; have := congrArg Prod.fst q; omega)).symm
            _ ≤ _ := Finset.card_le_card this
        omega
      · by_cases hvL0 : v = (X - M + 1, Y + h - 1)
        · subst hvL0
          have hn1 : (X - M + 2, Y + h) ∈ neighbors S₁ (X - M + 1, Y + h - 1) := by
            rw [hS1_nbr _ hvpos]; apply Finset.mem_union_left; rw [hL0]; simp
          have hn2 : (X - M, Y + h - 1) ∈ neighbors S₁ (X - M + 1, Y + h - 1) := by
            rw [hS1_nbr _ hvpos]; apply Finset.mem_union_right
            rw [mem_neighbors_iff hE1c]; rw [mkEdge_comm]; simp [E1, E1a]
          have h2le : 2 ≤ (neighbors S₁ (X - M + 1, Y + h - 1)).card := by
            have : {(X - M + 2, Y + h), (X - M, Y + h - 1)} ⊆ neighbors S₁ (X - M + 1, Y + h - 1) := by
              intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption
            calc 2 = ({(X - M + 2, Y + h), (X - M, Y + h - 1)} : Finset Point).card :=
                  (Finset.card_pair (by intro q; have := congrArg Prod.fst q; omega)).symm
              _ ≤ _ := Finset.card_le_card this
          omega
        · by_cases hvSt : ∃ i < hn, v = (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))
          · rcases hvSt with ⟨i, hi, rfl⟩
            have hn1 : (X - M + 2 + (i : ℤ), Y + h + (i : ℤ)) ∈
                neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) := by
              rw [hS1_nbr _ hvpos]; apply Finset.mem_union_left; rw [hSt i hi]; simp
            have hn2 : (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) ∈
                neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) := by
              rw [hS1_nbr _ hvpos]; apply Finset.mem_union_right
              rw [mem_neighbors_iff hE1c]; simp only [E1, E1v, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton]
              left; right; exact ⟨i, hi, rfl⟩
            have h2le : 2 ≤ (neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))).card := by
              have : {(X - M + 2 + (i : ℤ), Y + h + (i : ℤ)), (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ))} ⊆
                  neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) := by
                intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption
              calc 2 = ({(X - M + 2 + (i : ℤ), Y + h + (i : ℤ)), (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ))} : Finset Point).card :=
                    (Finset.card_pair (by intro q; have := congrArg Prod.fst q; omega)).symm
                _ ≤ _ := Finset.card_le_card this
            omega
          · push_neg at hvSt
            have hblk := inactive_preserved hS0_sub hS0c hS1c hv0 (hother v hv0 hvpos hvR hvL0 hvSt)
            by_contra hnot
            exact hblk ⟨hc1, h0, hw, u, hu, nd, hnd, fun hm => hnot (Or.inl hm), fun hm => hnot (Or.inr hm)⟩
    · -- v ∈ vertices E1
      exfalso
      simp only [vertices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hvE1
      rcases hvE1 with ⟨e, he, hv_end⟩
      simp only [E1, E1a, E1v, E1h, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_range] at he
      have hbadR : v ≠ (X + h + 1, Y + M) := by
        rintro rfl; rw [abs_of_pos (by omega)] at hw; omega
      have hbadS : ∀ i < hn - 1, v ≠ (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) := by
        intro i hi rfl
        have hn1 : (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) ∈
            neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) := by
          rw [hS1_nbr _ hvpos]; apply Finset.mem_union_right
          rw [mem_neighbors_iff hE1c]; simp only [E1, E1v, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton]
          left; right; refine ⟨i, by omega, mkEdge_comm _ _⟩
        have hn2 : (X - M + 2 + (i : ℤ), Y + h + 2 + (i : ℤ)) ∈
            neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) := by
          rw [hS1_nbr _ hvpos]; apply Finset.mem_union_right
          rw [mem_neighbors_iff hE1c]; simp only [E1, E1h, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton]
          right; exact ⟨i, hi, rfl⟩
        have h2le : 2 ≤ (neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ))).card := by
          have : {(X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)), (X - M + 2 + (i : ℤ), Y + h + 2 + (i : ℤ))} ⊆
              neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ)) := by
            intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption
          calc 2 = ({(X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)), (X - M + 2 + (i : ℤ), Y + h + 2 + (i : ℤ))} : Finset Point).card :=
                (Finset.card_pair (by intro q; have := congrArg Prod.fst q; omega)).symm
            _ ≤ _ := Finset.card_le_card this
        omega
      have hv_not_S0_tip : v ≠ (X + h, Y + M) ∧ v ≠ (X - M + 1, Y + h - 1) ∧
          ∀ i < hn, v ≠ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) := by
        refine ⟨?_, ?_, fun i hi hveq => ?_⟩
        · intro hveq; rw [hveq] at hc1
          have : {(X + h - 1, Y + M - 1), (X + h, Y + M + 1)} ⊆ neighbors S₁ (X + h, Y + M) := by
            intro q hq; rw [hS1_nbr _ (by omega)]; simp at hq; rcases hq with rfl | rfl
            · apply Finset.mem_union_left; rw [hR]; simp
            · apply Finset.mem_union_right; rw [mem_neighbors_iff hE1c]; simp [E1, E1a]
          have := Finset.card_le_card this
          rw [Finset.card_pair (by intro q; have := congrArg Prod.fst q; omega)] at this; omega
        · intro hveq; rw [hveq] at hc1
          have : {(X - M + 2, Y + h), (X - M, Y + h - 1)} ⊆ neighbors S₁ (X - M + 1, Y + h - 1) := by
            intro q hq; rw [hS1_nbr _ (by omega)]; simp at hq; rcases hq with rfl | rfl
            · apply Finset.mem_union_left; rw [hL0]; simp
            · apply Finset.mem_union_right; rw [mem_neighbors_iff hE1c]
              rw [mkEdge_comm]; simp [E1, E1a]
          have := Finset.card_le_card this
          rw [Finset.card_pair (by intro q; have := congrArg Prod.fst q; omega)] at this; omega
        · rw [hveq] at hc1
          have : {(X - M + 2 + (i : ℤ), Y + h + (i : ℤ)), (X - M + 1 + (i : ℤ), Y + h + 2 + (i : ℤ))} ⊆
              neighbors S₁ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) := by
            intro q hq; rw [hS1_nbr _ (by omega)]; simp at hq; rcases hq with rfl | rfl
            · apply Finset.mem_union_left; rw [hSt i hi]; simp
            · apply Finset.mem_union_right; rw [mem_neighbors_iff hE1c]
              simp only [E1, E1v, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton]
              left; right; exact ⟨i, hi, rfl⟩
          have := Finset.card_le_card this
          rw [Finset.card_pair (by intro q; have := congrArg Prod.fst q; omega)] at this; omega
      simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or] at hvT2
      rcases he with ((rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
      · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)] at hv_end; rcases hv_end with rfl | rfl
        · exact hv_not_S0_tip.1 rfl
        · exact hvT2.1 rfl
      · rw [mkEdge_eq_of_fst_lt (by omega)] at hv_end; rcases hv_end with rfl | rfl
        · exact hv_not_S0_tip.1 rfl
        · exact hbadR rfl
      · rw [mkEdge_eq_of_fst_lt (by omega)] at hv_end; rcases hv_end with rfl | rfl
        · exact hvT2.2.2.2.1 rfl
        · exact hv_not_S0_tip.2.1 rfl
      · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)] at hv_end; rcases hv_end with rfl | rfl
        · exact hvT2.2.2.2.2 rfl
        · exact hv_not_S0_tip.2.1 rfl
      · rw [mkEdge_eq_of_fst_lt (by omega)] at hv_end; rcases hv_end with rfl | rfl
        · exact hvT2.2.2.1 rfl
        · exact hv_not_S0_tip.2.2 0 (by omega) (by simp)
      · rw [mkEdge_eq_of_eq_le _ _ _ (by omega)] at hv_end; rcases hv_end with rfl | rfl
        · exact hv_not_S0_tip.2.2 i hi rfl
        · by_cases hil : i = hn - 1
          · subst hil; apply hvT2.2.1; ext <;> dsimp <;> omega
          · exact hbadS i (by omega) rfl
      · rw [mkEdge_eq_of_fst_lt (by omega)] at hv_end; rcases hv_end with rfl | rfl
        · exact hbadS i hi rfl
        · exact hv_not_S0_tip.2.2 (i + 1) (by omega) (by ext <;> dsimp <;> push_cast <;> ring)
  -- Wait: hother_S1 requires `S₁` edges at `v ∉ T2` blocked, and `step S₀` is `structureAt (t+1)`
  have hS1_eq_at : S₁ = structureAt (t + 1) := (structureAt_succ_eq t (by omega)).symm
  have hT3_nS1 : ∀ v : Point,
      v ∈ ({(X + h - 1, Y + M + 2), (X + h + 1, Y + M + 2),
            (X - h - 1, Y + M + 2), (X - h + 1, Y + M + 2),
            (X - M - 1, Y + h + 2), (X - M - 1, Y + h), (X - M - 1, Y + h - 2),
            (X - M, Y + h - 3), (X - M + 2, Y + h - 3)} : Finset Point) →
      v ∉ vertices S₁ := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega)
        (hnotS0_of _ (by omega) (by omega) (fun ⟨_, _, _, _, q⟩ => by have := q rfl; omega))
        (hnotE1_of _ (by omega))
  have hOpp_nS1 :
      (X + h, Y + M + 2) ∉ vertices S₁ ∧
      (X - h, Y + M + 2) ∉ vertices S₁ ∧
      (X - M - 1, Y + h + 1) ∉ vertices S₁ ∧
      (X - M - 1, Y + h - 1) ∉ vertices S₁ ∧
      (X - M + 1, Y + h - 3) ∉ vertices S₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega) (hnotS0_of _ (by omega) (by omega) (by omega)) (hnotE1_of _ (by omega))
    · exact hnotS1_pos _ (by omega)
        (hnotS0_of _ (by omega) (by omega) (fun ⟨_, _, _, q, _⟩ => by have := q rfl; omega))
        (hnotE1_of _ (by omega))
  have hnotS1_edge_l (a b : Point) (ha : a ∉ vertices S₁) : mkEdge a b ∉ S₁ := by
    intro hm
    apply ha
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨mkEdge a b, hm, ?_⟩
    simp only [mkEdge]; split_ifs <;> simp
  have hnotS1_edge_r (a b : Point) (hb : b ∉ vertices S₁) : mkEdge a b ∉ S₁ := by
    rw [mkEdge_comm]
    exact hnotS1_edge_l b a hb
  have hE2_mem_raw : ∀ e ∈ E2, e ∈ rawCandidates S₁ ∧ 0 < e.1.1 ∧
      e ∉ S₁ ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S₁) := by
    intro e he
    have hpos_e : 0 < e.1.1 := (hE2_props e he).2.2.2
    simp only [E2, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, hpos_e, hnotS1_edge_l _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n1 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 1)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_r _ _ hOpp_nS1.1 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_r _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n1 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (1, 1)) (by dsimp [branchDirs]; simp)
        convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_l _ _ hOpp_nS1.1 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_l _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n2 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 1)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_r _ _ hOpp_nS1.2.1 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_r _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n2 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (1, 1)) (by dsimp [branchDirs]; simp)
        convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_l _ _ hOpp_nS1.2.1 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_l _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n3 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 1)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_l _ _ hOpp_nS1.2.2.1 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_l _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n3 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, -1)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_l _ _ hOpp_nS1.2.2.1 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_l _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n4 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 1)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_l _ _ hOpp_nS1.2.2.2.1 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_l _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n4 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, -1)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_l _ _ hOpp_nS1.2.2.2.1 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_l _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n5 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, -1)) (by dsimp [branchDirs]; simp)
        rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_r _ _ hOpp_nS1.2.2.2.2 hm
    · refine ⟨?_, hpos_e, hnotS1_edge_r _ _ (hT3_nS1 _ (by simp)), fun ⟨_, hm⟩ => ?_⟩
      · have hm := mem_rawCandidates_of hS1c hS1_n5 (by intro q; have := congrArg Prod.fst q; omega)
          (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (1, -1)) (by dsimp [branchDirs]; simp)
        convert hm using 2; exact Prod.ext (by ring) (by ring)
      · rw [oppDiag_mkEdge] at hm; dsimp only at hm
        exact hnotS1_edge_l _ _ hOpp_nS1.2.2.2.2 hm
  have hT2_step := e2_T2_step S₁ X Y M h hS1_n1 hS1_n2 hS1_n3 hS1_n4 hS1_n5
  have hE2_eq : (addedEdges S₁).filter (fun e => 0 < e.1.1) = E2 := by
    rw [hS1_eq_at]
    refine addedEdges_filter_pos_eq T2 E2
      (by rw [← hS1_eq_at]; exact hE2_mem_raw)
      hE2_self
      (by rw [← hS1_eq_at]; exact hother_S1)
      (by rw [← hS1_eq_at]; exact hT2_step)
  have hS2_nbr : ∀ v : Point, 0 < v.1 → neighbors (step S₁) v = neighbors S₁ v ∪ neighbors E2 v := by
    intro v hvpos
    rw [hS1_eq_at]
    refine step_pos_neighbors (show 2 ≤ t + 1 by omega) E2 (by rw [← hS1_eq_at]; exact hE2_eq)
      (fun e he => ⟨(hE2_props e he).1, (hE2_props e he).2.1⟩) (fun w hw hw1 hc1 h0 hw2 u hu nd hnd => ?_) hvpos
    rw [← hS1_eq_at] at hw hc1 hu
    have hv'notT2 : w ∉ T2 := by
      simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro q <;> have := congrArg Prod.fst q <;> omega
    have hres := hother_S1 w hw (by omega) hv'notT2 hc1 h0 hw2 u hu nd hnd
    rw [← hS1_eq_at]
    exact hres
  refine ⟨hE2_eq, hE2_card, hE2_props, hS2_nbr, hS1_n1, hS1_n2, hS1_n3, hS1_n4, hS1_n5, ?_, hT3_nS1⟩
  intro v hv hvpos h1 h2 h3 h4 h5
  refine hother_S1 v hv hvpos ?_
  simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma mkEdge_eq_pair {a b : Point} (hab : a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) :
    mkEdge a b = (a, b) := by
  have hpt : ptLe a b = true := by
    simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact hab
  simp [mkEdge, hpt]

private lemma e2_tip_nbrs_a (X Y M h : ℤ) (hM : M = 2 * h) (hh4 : 4 ≤ h) :
    let E2 : Finset Edge :=
      { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
        mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
        mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
        mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
        mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
        mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
    (∀ e ∈ E2, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2) →
    neighbors E2 (X + h - 1, Y + M + 2) = {(X + h, Y + M + 1)} ∧
    neighbors E2 (X + h + 1, Y + M + 2) = {(X + h, Y + M + 1)} ∧
    neighbors E2 (X - h - 1, Y + M + 2) = {(X - h, Y + M + 1)} ∧
    neighbors E2 (X - h + 1, Y + M + 2) = {(X - h, Y + M + 1)} := by
  intro E2 hE2c
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w; rw [mem_neighbors_iff hE2c, Finset.mem_singleton]; constructor
    · intro hm; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;> first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · ext w; rw [mem_neighbors_iff hE2c, Finset.mem_singleton]; constructor
    · intro hm; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;> first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · ext w; rw [mem_neighbors_iff hE2c, Finset.mem_singleton]; constructor
    · intro hm; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;> first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · ext w; rw [mem_neighbors_iff hE2c, Finset.mem_singleton]; constructor
    · intro hm; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;> first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma e2_tip_nbrs_b (X Y M h : ℤ) (hM : M = 2 * h) (hh4 : 4 ≤ h) :
    let E2 : Finset Edge :=
      { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
        mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
        mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
        mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
        mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
        mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
        mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
    (∀ e ∈ E2, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2) →
    neighbors E2 (X - M - 1, Y + h + 2) = {(X - M, Y + h + 1)} ∧
    neighbors E2 (X - M - 1, Y + h - 2) = {(X - M, Y + h - 1)} ∧
    neighbors E2 (X - M, Y + h - 3) = {(X - M + 1, Y + h - 2)} ∧
    neighbors E2 (X - M + 2, Y + h - 3) = {(X - M + 1, Y + h - 2)} := by
  intro E2 hE2c
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w; rw [mem_neighbors_iff hE2c, Finset.mem_singleton]; constructor
    · intro hm; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;> first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · ext w; rw [mem_neighbors_iff hE2c, Finset.mem_singleton]; constructor
    · intro hm; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;> first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · ext w; rw [mem_neighbors_iff hE2c, Finset.mem_singleton]; constructor
    · intro hm; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;> first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · ext w; rw [mem_neighbors_iff hE2c, Finset.mem_singleton]; constructor
    · intro hm; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;>
        rcases mkEdge_eq_mkEdge_iff (by omega) h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp only [Prod.mk.injEq] at h1 <;> first | omega | (ext <;> dsimp <;> omega)
    · rintro rfl; rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma e3_props_and_card (X Y M h : ℤ)
    (hM : M = 2 * h) (hXM : 4 * M ≤ X) (hh4 : 4 ≤ h) :
    let E3 : Finset Edge :=
      { mkEdge (X + h - 2, Y + M + 2) (X + h - 1, Y + M + 2),
        mkEdge (X + h - 1, Y + M + 2) (X + h - 1, Y + M + 3),
        mkEdge (X + h + 1, Y + M + 2) (X + h + 2, Y + M + 2),
        mkEdge (X + h + 1, Y + M + 2) (X + h + 1, Y + M + 3),
        mkEdge (X - h - 2, Y + M + 2) (X - h - 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h - 1, Y + M + 3),
        mkEdge (X - h + 1, Y + M + 2) (X - h + 2, Y + M + 2),
        mkEdge (X - h + 1, Y + M + 2) (X - h + 1, Y + M + 3),
        mkEdge (X - M - 2, Y + h + 2) (X - M - 1, Y + h + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M - 1, Y + h + 3),
        mkEdge (X - M - 2, Y + h - 2) (X - M - 1, Y + h - 2),
        mkEdge (X - M - 1, Y + h - 3) (X - M - 1, Y + h - 2),
        mkEdge (X - M - 1, Y + h - 3) (X - M, Y + h - 3),
        mkEdge (X - M, Y + h - 4) (X - M, Y + h - 3),
        mkEdge (X - M + 2, Y + h - 3) (X - M + 3, Y + h - 3),
        mkEdge (X - M + 2, Y + h - 4) (X - M + 2, Y + h - 3) }
    (∀ e ∈ E3, isDiag e = false ∧ 0 < e.1.1) ∧ E3.card = 16 := by
  intro E3
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [mkEdge_eq_pair (by omega)] <;> dsimp only <;>
      exact ⟨by simp [isDiag], by omega⟩
  · dsimp only [E3]
    repeat rw [mkEdge_eq_pair (by omega)]
    repeat (
      rw [Finset.card_insert_of_notMem]; swap
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega)
    rw [Finset.card_singleton]

private lemma e3_T3_step (S₂ : Finset Edge) (X Y M h : ℤ)
    (hn1 : neighbors S₂ (X + h - 1, Y + M + 2) = {(X + h, Y + M + 1)})
    (hn2 : neighbors S₂ (X + h + 1, Y + M + 2) = {(X + h, Y + M + 1)})
    (hn3 : neighbors S₂ (X - h - 1, Y + M + 2) = {(X - h, Y + M + 1)})
    (hn4 : neighbors S₂ (X - h + 1, Y + M + 2) = {(X - h, Y + M + 1)})
    (hn5 : neighbors S₂ (X - M - 1, Y + h + 2) = {(X - M, Y + h + 1)})
    (hn6 : neighbors S₂ (X - M - 1, Y + h - 2) = {(X - M, Y + h - 1)})
    (hn7 : neighbors S₂ (X - M, Y + h - 3) = {(X - M + 1, Y + h - 2)})
    (hn8 : neighbors S₂ (X - M + 2, Y + h - 3) = {(X - M + 1, Y + h - 2)}) :
    let T3 : Finset Point :=
      {(X + h - 1, Y + M + 2), (X + h + 1, Y + M + 2),
       (X - h - 1, Y + M + 2), (X - h + 1, Y + M + 2),
       (X - M - 1, Y + h + 2), (X - M - 1, Y + h - 2),
       (X - M, Y + h - 3), (X - M + 2, Y + h - 3)}
    let E3 : Finset Edge :=
      { mkEdge (X + h - 2, Y + M + 2) (X + h - 1, Y + M + 2),
        mkEdge (X + h - 1, Y + M + 2) (X + h - 1, Y + M + 3),
        mkEdge (X + h + 1, Y + M + 2) (X + h + 2, Y + M + 2),
        mkEdge (X + h + 1, Y + M + 2) (X + h + 1, Y + M + 3),
        mkEdge (X - h - 2, Y + M + 2) (X - h - 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h - 1, Y + M + 3),
        mkEdge (X - h + 1, Y + M + 2) (X - h + 2, Y + M + 2),
        mkEdge (X - h + 1, Y + M + 2) (X - h + 1, Y + M + 3),
        mkEdge (X - M - 2, Y + h + 2) (X - M - 1, Y + h + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M - 1, Y + h + 3),
        mkEdge (X - M - 2, Y + h - 2) (X - M - 1, Y + h - 2),
        mkEdge (X - M - 1, Y + h - 3) (X - M - 1, Y + h - 2),
        mkEdge (X - M - 1, Y + h - 3) (X - M, Y + h - 3),
        mkEdge (X - M, Y + h - 4) (X - M, Y + h - 3),
        mkEdge (X - M + 2, Y + h - 3) (X - M + 3, Y + h - 3),
        mkEdge (X - M + 2, Y + h - 4) (X - M + 2, Y + h - 3) }
    ∀ v ∈ T3,
      (neighbors S₂ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors S₂ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        (e ∈ S₂ ∨ (isDiag e = true ∧ oppDiag e ∈ S₂)) ∨ e ∈ E3 := by
  intro T3 E3 v hv _ _ _ u hu nd hnd
  right
  simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hn1, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X + h - 1, Y + M + 2).1 - (X + h, Y + M + 1).1, (X + h - 1, Y + M + 2).2 - (X + h, Y + M + 1).2) = [(-1, 0), (0, 1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X + h - 1, Y + M + 2).1 + (-1 : ℤ), (X + h - 1, Y + M + 2).2 + (0 : ℤ)) = (X + h - 2, Y + M + 2) := Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · have heq : ((X + h - 1, Y + M + 2).1 + (0 : ℤ), (X + h - 1, Y + M + 2).2 + (1 : ℤ)) = (X + h - 1, Y + M + 3) := Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · rw [hn2, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X + h + 1, Y + M + 2).1 - (X + h, Y + M + 1).1, (X + h + 1, Y + M + 2).2 - (X + h, Y + M + 1).2) = [(1, 0), (0, 1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X + h + 1, Y + M + 2).1 + (1 : ℤ), (X + h + 1, Y + M + 2).2 + (0 : ℤ)) = (X + h + 2, Y + M + 2) := Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · have heq : ((X + h + 1, Y + M + 2).1 + (0 : ℤ), (X + h + 1, Y + M + 2).2 + (1 : ℤ)) = (X + h + 1, Y + M + 3) := Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · rw [hn3, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - h - 1, Y + M + 2).1 - (X - h, Y + M + 1).1, (X - h - 1, Y + M + 2).2 - (X - h, Y + M + 1).2) = [(-1, 0), (0, 1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - h - 1, Y + M + 2).1 + (-1 : ℤ), (X - h - 1, Y + M + 2).2 + (0 : ℤ)) = (X - h - 2, Y + M + 2) := Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · have heq : ((X - h - 1, Y + M + 2).1 + (0 : ℤ), (X - h - 1, Y + M + 2).2 + (1 : ℤ)) = (X - h - 1, Y + M + 3) := Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · rw [hn4, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - h + 1, Y + M + 2).1 - (X - h, Y + M + 1).1, (X - h + 1, Y + M + 2).2 - (X - h, Y + M + 1).2) = [(1, 0), (0, 1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - h + 1, Y + M + 2).1 + (1 : ℤ), (X - h + 1, Y + M + 2).2 + (0 : ℤ)) = (X - h + 2, Y + M + 2) := Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · have heq : ((X - h + 1, Y + M + 2).1 + (0 : ℤ), (X - h + 1, Y + M + 2).2 + (1 : ℤ)) = (X - h + 1, Y + M + 3) := Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · rw [hn5, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - M - 1, Y + h + 2).1 - (X - M, Y + h + 1).1, (X - M - 1, Y + h + 2).2 - (X - M, Y + h + 1).2) = [(-1, 0), (0, 1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - M - 1, Y + h + 2).1 + (-1 : ℤ), (X - M - 1, Y + h + 2).2 + (0 : ℤ)) = (X - M - 2, Y + h + 2) := Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · have heq : ((X - M - 1, Y + h + 2).1 + (0 : ℤ), (X - M - 1, Y + h + 2).2 + (1 : ℤ)) = (X - M - 1, Y + h + 3) := Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · rw [hn6, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - M - 1, Y + h - 2).1 - (X - M, Y + h - 1).1, (X - M - 1, Y + h - 2).2 - (X - M, Y + h - 1).2) = [(-1, 0), (0, -1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - M - 1, Y + h - 2).1 + (-1 : ℤ), (X - M - 1, Y + h - 2).2 + (0 : ℤ)) = (X - M - 2, Y + h - 2) := Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · have heq : ((X - M - 1, Y + h - 2).1 + (0 : ℤ), (X - M - 1, Y + h - 2).2 + (-1 : ℤ)) = (X - M - 1, Y + h - 3) := Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · rw [hn7, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - M, Y + h - 3).1 - (X - M + 1, Y + h - 2).1, (X - M, Y + h - 3).2 - (X - M + 1, Y + h - 2).2) = [(-1, 0), (0, -1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - M, Y + h - 3).1 + (-1 : ℤ), (X - M, Y + h - 3).2 + (0 : ℤ)) = (X - M - 1, Y + h - 3) := Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · have heq : ((X - M, Y + h - 3).1 + (0 : ℤ), (X - M, Y + h - 3).2 + (-1 : ℤ)) = (X - M, Y + h - 4) := Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · rw [hn8, Finset.mem_singleton] at hu; subst hu
    have hb : branchDirs ((X - M + 2, Y + h - 3).1 - (X - M + 1, Y + h - 2).1, (X - M + 2, Y + h - 3).2 - (X - M + 1, Y + h - 2).2) = [(1, 0), (0, -1)] := by
      dsimp [branchDirs]; simp
    rw [hb] at hnd; simp at hnd; rcases hnd with rfl | rfl
    · have heq : ((X - M + 2, Y + h - 3).1 + (1 : ℤ), (X - M + 2, Y + h - 3).2 + (0 : ℤ)) = (X - M + 3, Y + h - 3) := Prod.ext (by ring) (by ring)
      rw [heq]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · have heq : ((X - M + 2, Y + h - 3).1 + (0 : ℤ), (X - M + 2, Y + h - 3).2 + (-1 : ℤ)) = (X - M + 2, Y + h - 4) := Prod.ext (by ring) (by ring)
      rw [heq, mkEdge_comm]; simp only [E3, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma e3_mem_raw_lemma (S₂ : Finset Edge) (X Y M h : ℤ)
    (hM : M = 2 * h) (hY : Y = 2 * X) (hXM : 4 * M ≤ X) (hh4 : 4 ≤ h)
    (hS2c : ∀ e ∈ S₂, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hn1 : neighbors S₂ (X + h - 1, Y + M + 2) = {(X + h, Y + M + 1)})
    (hn2 : neighbors S₂ (X + h + 1, Y + M + 2) = {(X + h, Y + M + 1)})
    (hn3 : neighbors S₂ (X - h - 1, Y + M + 2) = {(X - h, Y + M + 1)})
    (hn4 : neighbors S₂ (X - h + 1, Y + M + 2) = {(X - h, Y + M + 1)})
    (hn5 : neighbors S₂ (X - M - 1, Y + h + 2) = {(X - M, Y + h + 1)})
    (hn6 : neighbors S₂ (X - M - 1, Y + h - 2) = {(X - M, Y + h - 1)})
    (hn7 : neighbors S₂ (X - M, Y + h - 3) = {(X - M + 1, Y + h - 2)})
    (hn8 : neighbors S₂ (X - M + 2, Y + h - 3) = {(X - M + 1, Y + h - 2)}) :
    let E3 : Finset Edge :=
      { mkEdge (X + h - 2, Y + M + 2) (X + h - 1, Y + M + 2),
        mkEdge (X + h - 1, Y + M + 2) (X + h - 1, Y + M + 3),
        mkEdge (X + h + 1, Y + M + 2) (X + h + 2, Y + M + 2),
        mkEdge (X + h + 1, Y + M + 2) (X + h + 1, Y + M + 3),
        mkEdge (X - h - 2, Y + M + 2) (X - h - 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h - 1, Y + M + 3),
        mkEdge (X - h + 1, Y + M + 2) (X - h + 2, Y + M + 2),
        mkEdge (X - h + 1, Y + M + 2) (X - h + 1, Y + M + 3),
        mkEdge (X - M - 2, Y + h + 2) (X - M - 1, Y + h + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M - 1, Y + h + 3),
        mkEdge (X - M - 2, Y + h - 2) (X - M - 1, Y + h - 2),
        mkEdge (X - M - 1, Y + h - 3) (X - M - 1, Y + h - 2),
        mkEdge (X - M - 1, Y + h - 3) (X - M, Y + h - 3),
        mkEdge (X - M, Y + h - 4) (X - M, Y + h - 3),
        mkEdge (X - M + 2, Y + h - 3) (X - M + 3, Y + h - 3),
        mkEdge (X - M + 2, Y + h - 4) (X - M + 2, Y + h - 3) }
    ∀ e ∈ E3, e ∈ rawCandidates S₂ := by
  intro E3 e he
  simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hm := mem_rawCandidates_of hS2c hn1 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 0)) (by dsimp [branchDirs]; simp)
    rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn1 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (0, 1)) (by dsimp [branchDirs]; simp)
    convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn2 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (1, 0)) (by dsimp [branchDirs]; simp)
    convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn2 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (0, 1)) (by dsimp [branchDirs]; simp)
    convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn3 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 0)) (by dsimp [branchDirs]; simp)
    rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn3 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (0, 1)) (by dsimp [branchDirs]; simp)
    convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn4 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (1, 0)) (by dsimp [branchDirs]; simp)
    convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn4 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (0, 1)) (by dsimp [branchDirs]; simp)
    convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn5 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 0)) (by dsimp [branchDirs]; simp)
    rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn5 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (0, 1)) (by dsimp [branchDirs]; simp)
    convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn6 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 0)) (by dsimp [branchDirs]; simp)
    rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn6 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (0, -1)) (by dsimp [branchDirs]; simp)
    rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn7 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (-1, 0)) (by dsimp [branchDirs]; simp)
    rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn7 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (0, -1)) (by dsimp [branchDirs]; simp)
    rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn8 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (1, 0)) (by dsimp [branchDirs]; simp)
    convert hm using 2; exact Prod.ext (by ring) (by ring)
  · have hm := mem_rawCandidates_of hS2c hn8 (by intro q; have := congrArg Prod.fst q; omega)
      (by dsimp only; rw [abs_of_pos (by omega)]; omega) (nd := (0, -1)) (by dsimp [branchDirs]; simp)
    rw [mkEdge_comm]; convert hm using 2; exact Prod.ext (by ring) (by ring)

private lemma e2_deg2_in_S2 (S₁ S₂ : Finset Edge) (X Y M h : ℤ)
    (hM : M = 2 * h) (hXM : 4 * M ≤ X) (hh4 : 4 ≤ h)
    (hS2_nbr : ∀ v : Point, 0 < v.1 →
      neighbors S₂ v = neighbors S₁ v ∪ neighbors
        { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
          mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
          mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
          mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
          mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
          mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
          mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
          mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
          mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
          mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) } v)
    (hE2c : ∀ e ∈
      ({ mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
         mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
         mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
         mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
         mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
         mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
         mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
         mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
         mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
         mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) } : Finset Edge),
      ptLe e.1 e.2 = true ∧ e.1 ≠ e.2) :
    ∀ v : Point,
      v ∈ ({(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
            (X - M, Y + h - 1), (X - M + 1, Y + h - 2), (X - M - 1, Y + h)} : Finset Point) →
      2 ≤ (neighbors S₂ v).card := by
  let E2 : Finset Edge :=
    { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
      mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
      mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
      mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
      mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
      mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
      mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
      mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
      mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
      mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
  have hpair : ∀ v u₁ u₂ : Point, 0 < v.1 → u₁ ≠ u₂ →
      mkEdge v u₁ ∈ E2 → mkEdge v u₂ ∈ E2 → 2 ≤ (neighbors S₂ v).card := by
    intro v u₁ u₂ hvpos hne hm1 hm2
    have hsub : {u₁, u₂} ⊆ neighbors S₂ v := by
      intro q hq; rw [hS2_nbr v hvpos]; apply Finset.mem_union_right
      rw [mem_neighbors_iff hE2c]; simp at hq; rcases hq with rfl | rfl <;> assumption
    calc 2 = ({u₁, u₂} : Finset Point).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · refine hpair _ (X + h - 1, Y + M + 2) (X + h + 1, Y + M + 2) (by omega)
      (by intro q; have := congrArg Prod.fst q; omega) ?_ ?_
    · rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · refine hpair _ (X - h - 1, Y + M + 2) (X - h + 1, Y + M + 2) (by omega)
      (by intro q; have := congrArg Prod.fst q; omega) ?_ ?_
    · rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · refine hpair _ (X - M - 1, Y + h + 2) (X - M - 1, Y + h) (by omega)
      (by intro q; have := congrArg Prod.snd q; omega) ?_ ?_
    · rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · refine hpair _ (X - M - 1, Y + h) (X - M - 1, Y + h - 2) (by omega)
      (by intro q; have := congrArg Prod.snd q; omega) ?_ ?_
    · rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · refine hpair _ (X - M, Y + h - 3) (X - M + 2, Y + h - 3) (by omega)
      (by intro q; have := congrArg Prod.fst q; omega) ?_ ?_
    · rw [mkEdge_comm]; simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · refine hpair _ (X - M, Y + h + 1) (X - M, Y + h - 1) (by omega)
      (by intro q; have := congrArg Prod.snd q; omega) ?_ ?_
    · simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · simp only [E2, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma e3_not_S1_lemma (S₁ : Finset Edge) (X Y M h : ℤ)
    (hT3_nS1 : ∀ v : Point,
      v ∈ ({(X + h - 1, Y + M + 2), (X + h + 1, Y + M + 2),
            (X - h - 1, Y + M + 2), (X - h + 1, Y + M + 2),
            (X - M - 1, Y + h + 2), (X - M - 1, Y + h), (X - M - 1, Y + h - 2),
            (X - M, Y + h - 3), (X - M + 2, Y + h - 3)} : Finset Point) →
      v ∉ vertices S₁) :
    let E3 : Finset Edge :=
      { mkEdge (X + h - 2, Y + M + 2) (X + h - 1, Y + M + 2),
        mkEdge (X + h - 1, Y + M + 2) (X + h - 1, Y + M + 3),
        mkEdge (X + h + 1, Y + M + 2) (X + h + 2, Y + M + 2),
        mkEdge (X + h + 1, Y + M + 2) (X + h + 1, Y + M + 3),
        mkEdge (X - h - 2, Y + M + 2) (X - h - 1, Y + M + 2),
        mkEdge (X - h - 1, Y + M + 2) (X - h - 1, Y + M + 3),
        mkEdge (X - h + 1, Y + M + 2) (X - h + 2, Y + M + 2),
        mkEdge (X - h + 1, Y + M + 2) (X - h + 1, Y + M + 3),
        mkEdge (X - M - 2, Y + h + 2) (X - M - 1, Y + h + 2),
        mkEdge (X - M - 1, Y + h + 2) (X - M - 1, Y + h + 3),
        mkEdge (X - M - 2, Y + h - 2) (X - M - 1, Y + h - 2),
        mkEdge (X - M - 1, Y + h - 3) (X - M - 1, Y + h - 2),
        mkEdge (X - M - 1, Y + h - 3) (X - M, Y + h - 3),
        mkEdge (X - M, Y + h - 4) (X - M, Y + h - 3),
        mkEdge (X - M + 2, Y + h - 3) (X - M + 3, Y + h - 3),
        mkEdge (X - M + 2, Y + h - 4) (X - M + 2, Y + h - 3) }
    ∀ e ∈ E3, e ∉ S₁ := by
  intro E3 e he
  have hnotS1_edge_l (a b : Point) (ha : a ∉ vertices S₁) : mkEdge a b ∉ S₁ := by
    intro hm; apply ha
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨mkEdge a b, hm, ?_⟩; simp only [mkEdge]; split_ifs <;> simp
  have hnotS1_edge_r (a b : Point) (hb : b ∉ vertices S₁) : mkEdge a b ∉ S₁ := by
    rw [mkEdge_comm]; exact hnotS1_edge_l b a hb
  simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnotS1_edge_r _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_l _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_l _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_l _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_r _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_l _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_l _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_l _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_r _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_l _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_r _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_r _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_r _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_r _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_l _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
  · exact hnotS1_edge_r _ _ (hT3_nS1 _ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))

private lemma mem_mkEdge_endpoints_imp {a b v : Point} {L R : Finset Point} (hab : a.1 < b.1)
    (ha : a ∈ L ∨ a ∈ R) (hb : b ∈ L ∨ b ∈ R)
    (hv : v = (mkEdge a b).1 ∨ v = (mkEdge a b).2) :
    v ∈ L ∨ v ∈ R := by
  rw [mkEdge_eq_of_fst_lt hab] at hv
  rcases hv with rfl | rfl
  · exact ha
  · exact hb

private lemma e2_vertices_split_1 (X Y M h : ℤ) {v : Point} {e : Edge}
    (he : e = mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1) ∨
          e = mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2) ∨
          e = mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1) ∨
          e = mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2) ∨
          e = mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1))
    (hv : v = e.1 ∨ v = e.2) :
      v ∈ ({(X + h - 1, Y + M + 2), (X + h + 1, Y + M + 2),
            (X - h - 1, Y + M + 2), (X - h + 1, Y + M + 2),
            (X - M - 1, Y + h + 2), (X - M - 1, Y + h - 2),
            (X - M, Y + h - 3), (X - M + 2, Y + h - 3)} : Finset Point) ∨
      v ∈ ({(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
            (X - M, Y + h - 1), (X - M + 1, Y + h - 2), (X - M - 1, Y + h)} : Finset Point) := by
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or]))
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or])) hv
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or]))
      (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hv
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hv
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hv
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hv

private lemma e2_vertices_split_2 (X Y M h : ℤ) {v : Point} {e : Edge}
    (he : e = mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1) ∨
          e = mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1) ∨
          e = mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1) ∨
          e = mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2) ∨
          e = mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3))
    (hv : v = e.1 ∨ v = e.2) :
      v ∈ ({(X + h - 1, Y + M + 2), (X + h + 1, Y + M + 2),
            (X - h - 1, Y + M + 2), (X - h + 1, Y + M + 2),
            (X - M - 1, Y + h + 2), (X - M - 1, Y + h - 2),
            (X - M, Y + h - 3), (X - M + 2, Y + h - 3)} : Finset Point) ∨
      v ∈ ({(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
            (X - M, Y + h - 1), (X - M + 1, Y + h - 2), (X - M - 1, Y + h)} : Finset Point) := by
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]))
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hv
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]))
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hv
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hv
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hv
  · exact mem_mkEdge_endpoints_imp (by omega)
      (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])) hv

private lemma e2_vertices_split (X Y M h : ℤ) (E2 : Finset Edge)
    (hE2 : ∀ e ∈ E2,
      e = mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1) ∨
      e = mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2) ∨
      e = mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1) ∨
      e = mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2) ∨
      e = mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1) ∨
      e = mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1) ∨
      e = mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1) ∨
      e = mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1) ∨
      e = mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2) ∨
      e = mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3)) :
    ∀ v ∈ vertices E2,
      v ∈ ({(X + h - 1, Y + M + 2), (X + h + 1, Y + M + 2),
            (X - h - 1, Y + M + 2), (X - h + 1, Y + M + 2),
            (X - M - 1, Y + h + 2), (X - M - 1, Y + h - 2),
            (X - M, Y + h - 3), (X - M + 2, Y + h - 3)} : Finset Point) ∨
      v ∈ ({(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
            (X - M, Y + h - 1), (X - M + 1, Y + h - 2), (X - M - 1, Y + h)} : Finset Point) := by
  intro v hvE2
  simp only [vertices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hvE2
  rcases hvE2 with ⟨e, he, hv_end⟩
  rcases hE2 e he with h1 | h2 | h3 | h4 | h5 | h6
  · exact e2_vertices_split_1 X Y M h (Or.inl h1) hv_end
  · exact e2_vertices_split_1 X Y M h (Or.inr (Or.inl h2)) hv_end
  · exact e2_vertices_split_1 X Y M h (Or.inr (Or.inr (Or.inl h3))) hv_end
  · exact e2_vertices_split_1 X Y M h (Or.inr (Or.inr (Or.inr (Or.inl h4)))) hv_end
  · exact e2_vertices_split_1 X Y M h (Or.inr (Or.inr (Or.inr (Or.inr h5)))) hv_end
  · exact e2_vertices_split_2 X Y M h h6 hv_end

private lemma e2_other_S2 (S₁ S₂ E2 : Finset Edge) (T3 : Finset Point) (X Y M h : ℤ)
    (hS1_sub : S₁ ⊆ S₂)
    (hS1c : ∀ e ∈ S₁, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hS2c : ∀ e ∈ S₂, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hE2c : ∀ e ∈ E2, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hS2_nbr : ∀ v : Point, 0 < v.1 → neighbors S₂ v = neighbors S₁ v ∪ neighbors E2 v)
    (hdeg2 : ∀ v : Point,
      v ∈ ({(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
            (X - M, Y + h - 1), (X - M + 1, Y + h - 2), (X - M - 1, Y + h)} : Finset Point) →
      2 ≤ (neighbors S₂ v).card)
    (hE2_split : ∀ v ∈ vertices E2, v ∈ T3 ∨
      v ∈ ({(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
            (X - M, Y + h - 1), (X - M + 1, Y + h - 2), (X - M - 1, Y + h)} : Finset Point))
    (hother_S1 : ∀ v ∈ vertices S₁, 0 < v.1 →
      v ≠ (X + h, Y + M + 1) → v ≠ (X - h, Y + M + 1) →
      v ≠ (X - M, Y + h + 1) → v ≠ (X - M, Y + h - 1) → v ≠ (X - M + 1, Y + h - 2) →
      (neighbors S₁ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors S₁ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        e ∈ S₁ ∨ (isDiag e = true ∧ oppDiag e ∈ S₁)) :
    ∀ v ∈ vertices S₂, 0 < v.1 → v ∉ T3 →
      (neighbors S₂ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors S₂ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        e ∈ S₂ ∨ (isDiag e = true ∧ oppDiag e ∈ S₂) := by
  have hS2_v_pos : ∀ {v : Point}, 0 < v.1 → v ∈ vertices S₂ → v ∈ vertices S₁ ∨ v ∈ vertices E2 := by
    intro v hvpos hv2
    rw [mem_vertices_iff_neighbors_nonempty hS2c, hS2_nbr v hvpos, Finset.union_nonempty,
      ← mem_vertices_iff_neighbors_nonempty hS1c, ← mem_vertices_iff_neighbors_nonempty hE2c] at hv2
    exact hv2
  intro v hv2 hvpos hvT3 hc1 h0 hw u hu nd hnd
  rcases hS2_v_pos hvpos hv2 with hv1 | hvE2
  · by_cases hvT2 : v ∈ ({(X + h, Y + M + 1), (X - h, Y + M + 1), (X - M, Y + h + 1),
        (X - M, Y + h - 1), (X - M + 1, Y + h - 2)} : Finset Point)
    · exfalso
      have h2 := hdeg2 v (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT2 ⊢
        rcases hvT2 with rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true])
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvT2
      have hblk := inactive_preserved hS1_sub hS1c hS2c hv1
        (hother_S1 v hv1 hvpos hvT2.1 hvT2.2.1 hvT2.2.2.1 hvT2.2.2.2.1 hvT2.2.2.2.2)
      by_contra hnot
      exact hblk ⟨hc1, h0, hw, u, hu, nd, hnd, fun hm => hnot (Or.inl hm), fun hm => hnot (Or.inr hm)⟩
  · exfalso
    rcases hE2_split v hvE2 with h1 | h2
    · exact hvT3 h1
    · have := hdeg2 v h2; omega

private lemma step_E3_spec (t hn : ℕ) (ht : 2 ≤ t) (X Y M h : ℤ)
    (hh_eq : (hn : ℤ) = h) (hM : M = 2 * h) (hY : Y = 2 * X) (hXM : 4 * M ≤ X) (hh4 : 4 ≤ h)
    (h2 :
      let S₀ := structureAt t
      neighbors S₀ (X + h, Y + M) = {(X + h - 1, Y + M - 1)} ∧
      neighbors S₀ (X - M + 1, Y + h - 1) = {(X - M + 2, Y + h)} ∧
      (∀ i : ℕ, i < hn →
        neighbors S₀ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) =
          {(X - M + 2 + (i : ℤ), Y + h + (i : ℤ))}) ∧
      (∀ v ∈ vertices S₀, 0 < v.1 →
        v ≠ (X + h, Y + M) → v ≠ (X - M + 1, Y + h - 1) →
        (∀ i : ℕ, i < hn → v ≠ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))) →
        (neighbors S₀ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
        ∀ u ∈ neighbors S₀ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
          let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
          e ∈ S₀ ∨ (isDiag e = true ∧ oppDiag e ∈ S₀)) ∧
      (∀ v ∈ vertices S₀, 0 < v.1 → Y < v.2 →
        v.2 ≤ Y + M ∧ v.2 - v.1 ≤ Y - X + 3 * h ∧ X - M + 1 ≤ v.1 ∧
        (v.1 = X - M + 1 → Y + h - 1 ≤ v.2) ∧
        (v.1 = X - M + 2 → Y + h ≤ v.2))) :
    ((addedEdges (step (step (structureAt t)))).filter fun e => 0 < e.1.1).card = 16 := by
  dsimp only at h2
  obtain ⟨hE2_eq, _, hE2_props, hS2_nbr, _, _, _, _, _, hother_S1, hT3_nS1⟩ :=
    step_E2_spec t hn ht X Y M h hh_eq hM hY hXM hh4 h2
  let S₁ := step (structureAt t)
  let S₂ := step S₁
  let E2 : Finset Edge :=
    { mkEdge (X + h - 1, Y + M + 2) (X + h, Y + M + 1),
      mkEdge (X + h, Y + M + 1) (X + h + 1, Y + M + 2),
      mkEdge (X - h - 1, Y + M + 2) (X - h, Y + M + 1),
      mkEdge (X - h, Y + M + 1) (X - h + 1, Y + M + 2),
      mkEdge (X - M - 1, Y + h + 2) (X - M, Y + h + 1),
      mkEdge (X - M - 1, Y + h) (X - M, Y + h + 1),
      mkEdge (X - M - 1, Y + h) (X - M, Y + h - 1),
      mkEdge (X - M - 1, Y + h - 2) (X - M, Y + h - 1),
      mkEdge (X - M, Y + h - 3) (X - M + 1, Y + h - 2),
      mkEdge (X - M + 1, Y + h - 2) (X - M + 2, Y + h - 3) }
  let T3 : Finset Point :=
    {(X + h - 1, Y + M + 2), (X + h + 1, Y + M + 2),
     (X - h - 1, Y + M + 2), (X - h + 1, Y + M + 2),
     (X - M - 1, Y + h + 2), (X - M - 1, Y + h - 2),
     (X - M, Y + h - 3), (X - M + 2, Y + h - 3)}
  let E3 : Finset Edge :=
    { mkEdge (X + h - 2, Y + M + 2) (X + h - 1, Y + M + 2),
      mkEdge (X + h - 1, Y + M + 2) (X + h - 1, Y + M + 3),
      mkEdge (X + h + 1, Y + M + 2) (X + h + 2, Y + M + 2),
      mkEdge (X + h + 1, Y + M + 2) (X + h + 1, Y + M + 3),
      mkEdge (X - h - 2, Y + M + 2) (X - h - 1, Y + M + 2),
      mkEdge (X - h - 1, Y + M + 2) (X - h - 1, Y + M + 3),
      mkEdge (X - h + 1, Y + M + 2) (X - h + 2, Y + M + 2),
      mkEdge (X - h + 1, Y + M + 2) (X - h + 1, Y + M + 3),
      mkEdge (X - M - 2, Y + h + 2) (X - M - 1, Y + h + 2),
      mkEdge (X - M - 1, Y + h + 2) (X - M - 1, Y + h + 3),
      mkEdge (X - M - 2, Y + h - 2) (X - M - 1, Y + h - 2),
      mkEdge (X - M - 1, Y + h - 3) (X - M - 1, Y + h - 2),
      mkEdge (X - M - 1, Y + h - 3) (X - M, Y + h - 3),
      mkEdge (X - M, Y + h - 4) (X - M, Y + h - 3),
      mkEdge (X - M + 2, Y + h - 3) (X - M + 3, Y + h - 3),
      mkEdge (X - M + 2, Y + h - 4) (X - M + 2, Y + h - 3) }
  have hS1_eq_at : S₁ = structureAt (t + 1) := (structureAt_succ_eq t (by omega)).symm
  have hS2_eq_at : S₂ = structureAt (t + 2) := by
    change step S₁ = structureAt (t + 2)
    rw [hS1_eq_at, structureAt_succ_eq (t + 1) (by omega)]
  have hS1c : ∀ e ∈ S₁, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(structureAt_canon (t + 1) e (by rw [← hS1_eq_at]; exact he)).1,
      (structureAt_canon (t + 1) e (by rw [← hS1_eq_at]; exact he)).2.2.2⟩
  have hS2c : ∀ e ∈ S₂, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(structureAt_canon (t + 2) e (by rw [← hS2_eq_at]; exact he)).1,
      (structureAt_canon (t + 2) e (by rw [← hS2_eq_at]; exact he)).2.2.2⟩
  have hE2c : ∀ e ∈ E2, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hE2_props e he).1, (hE2_props e he).2.1⟩
  obtain ⟨hE2_n1, hE2_n2, hE2_n3, hE2_n4⟩ := e2_tip_nbrs_a X Y M h hM hh4 hE2c
  obtain ⟨hE2_n5, hE2_n6, hE2_n7, hE2_n8⟩ := e2_tip_nbrs_b X Y M h hM hh4 hE2c
  have hS2_n1 : neighbors S₂ (X + h - 1, Y + M + 2) = {(X + h, Y + M + 1)} := by
    rw [hS2_nbr _ (by omega), Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hT3_nS1 _ (by simp) ((mem_vertices_iff_neighbors_nonempty hS1c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE2_n1]
  have hS2_n2 : neighbors S₂ (X + h + 1, Y + M + 2) = {(X + h, Y + M + 1)} := by
    rw [hS2_nbr _ (by omega), Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hT3_nS1 _ (by simp) ((mem_vertices_iff_neighbors_nonempty hS1c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE2_n2]
  have hS2_n3 : neighbors S₂ (X - h - 1, Y + M + 2) = {(X - h, Y + M + 1)} := by
    rw [hS2_nbr _ (by omega), Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hT3_nS1 _ (by simp) ((mem_vertices_iff_neighbors_nonempty hS1c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE2_n3]
  have hS2_n4 : neighbors S₂ (X - h + 1, Y + M + 2) = {(X - h, Y + M + 1)} := by
    rw [hS2_nbr _ (by omega), Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hT3_nS1 _ (by simp) ((mem_vertices_iff_neighbors_nonempty hS1c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE2_n4]
  have hS2_n5 : neighbors S₂ (X - M - 1, Y + h + 2) = {(X - M, Y + h + 1)} := by
    rw [hS2_nbr _ (by omega), Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hT3_nS1 _ (by simp) ((mem_vertices_iff_neighbors_nonempty hS1c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE2_n5]
  have hS2_n6 : neighbors S₂ (X - M - 1, Y + h - 2) = {(X - M, Y + h - 1)} := by
    rw [hS2_nbr _ (by omega), Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hT3_nS1 _ (by simp) ((mem_vertices_iff_neighbors_nonempty hS1c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE2_n6]
  have hS2_n7 : neighbors S₂ (X - M, Y + h - 3) = {(X - M + 1, Y + h - 2)} := by
    rw [hS2_nbr _ (by omega), Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hT3_nS1 _ (by simp) ((mem_vertices_iff_neighbors_nonempty hS1c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE2_n7]
  have hS2_n8 : neighbors S₂ (X - M + 2, Y + h - 3) = {(X - M + 1, Y + h - 2)} := by
    rw [hS2_nbr _ (by omega), Finset.eq_empty_iff_forall_notMem.mpr (fun u hu =>
      hT3_nS1 _ (by simp) ((mem_vertices_iff_neighbors_nonempty hS1c _).mpr ⟨u, hu⟩)),
      Finset.empty_union, hE2_n8]
  have hother_S2 := e2_other_S2 S₁ S₂ E2 T3 X Y M h Finset.subset_union_left
    hS1c hS2c hE2c hS2_nbr (e2_deg2_in_S2 S₁ S₂ X Y M h hM hXM hh4 hS2_nbr hE2c)
    (e2_vertices_split X Y M h E2
      (by intro e he; simp only [E2, Finset.mem_insert, Finset.mem_singleton] at he; exact he))
    hother_S1
  obtain ⟨hE3_props, hE3_card⟩ := e3_props_and_card X Y M h hM hXM hh4
  have hE3_raw := e3_mem_raw_lemma S₂ X Y M h hM hY hXM hh4 hS2c
    hS2_n1 hS2_n2 hS2_n3 hS2_n4 hS2_n5 hS2_n6 hS2_n7 hS2_n8
  have hT3_step := e3_T3_step S₂ X Y M h hS2_n1 hS2_n2 hS2_n3 hS2_n4 hS2_n5 hS2_n6 hS2_n7 hS2_n8
  have hE3_not_S1 := e3_not_S1_lemma S₁ X Y M h hT3_nS1
  have hE3_mem_raw : ∀ e ∈ E3, e ∈ rawCandidates S₂ ∧ 0 < e.1.1 ∧
      e ∉ S₂ ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S₂) := by
    intro e he
    have hp := hE3_props e he
    refine ⟨hE3_raw e he, hp.2, ?_, fun ⟨hd, _⟩ => by simp [hp.1] at hd⟩
    intro hm
    simp only [S₂, step, Finset.mem_union] at hm
    rcases hm with hm1 | hmadd
    · exact hE3_not_S1 e he hm1
    · have hmE2 : e ∈ E2 := by
        dsimp only [E2]
        rw [← hE2_eq]
        exact Finset.mem_filter.mpr ⟨hmadd, hp.2⟩
      have hd := (hE2_props e hmE2).2.2.1
      simp [hp.1] at hd
  have hE3_self : ∀ e ∈ E3, ¬ (isDiag e = true ∧ oppDiag e ∈ E3) := by
    intro e he ⟨hd, _⟩
    have hnd := (hE3_props e he).1
    simp [hnd] at hd
  have hE3_eq : (addedEdges S₂).filter (fun e => 0 < e.1.1) = E3 := by
    rw [hS2_eq_at]
    refine addedEdges_filter_pos_eq T3 E3
      (by rw [← hS2_eq_at]; exact hE3_mem_raw)
      hE3_self
      (by rw [← hS2_eq_at]; exact hother_S2)
      (by rw [← hS2_eq_at]; exact hT3_step)
  rw [hE3_eq, hE3_card]

def H1 : Prop :=
  ∀ k K : ℕ, 2 ≤ k → 2 ^ k + 2 ≤ K →
    let X : ℤ := (2 ^ (K - 1) : ℕ)
    let Y : ℤ := (2 ^ K : ℕ)
    let M : ℤ := (2 ^ k : ℕ)
    let h : ℤ := (2 ^ (k - 1) : ℕ)
    let q : ℕ := 2 ^ (k - 2)
    ((addedEdges (structureAt (2 ^ K + 2 ^ k - 1))).filter fun e => 0 < e.1.1) =
      ((Finset.range (2 ^ (k - 1))).biUnion fun j =>
        { mkEdge (X - h + 2 * (j : ℤ), Y + M) (X - h + 2 * (j : ℤ) + 1, Y + M - 1),
          mkEdge (X - h + 2 * (j : ℤ) + 1, Y + M - 1) (X - h + 2 * (j : ℤ) + 2, Y + M) }) ∪
      ((Finset.range (q - 1)).biUnion fun j =>
        let u := X - h - 2 * (j : ℤ)
        let v := Y + M - 2 * (j : ℤ) - 2
        { mkEdge (u - 1, v + 1) (u, v), mkEdge (u - 1, v - 1) (u, v),
          mkEdge (u - 2, v) (u - 1, v - 1) }) ∪
      { mkEdge (X - M + 1, Y + h + 1) (X - M + 2, Y + h),
        mkEdge (X - M + 1, Y + h - 1) (X - M + 2, Y + h) }

def H2 : Prop :=
  ∀ k K : ℕ, 2 ≤ k → 2 ^ k + 2 ≤ K →
    let S₀ := structureAt (2 ^ K + 2 ^ k)
    let X : ℤ := (2 ^ (K - 1) : ℕ)
    let Y : ℤ := (2 ^ K : ℕ)
    let M : ℤ := (2 ^ k : ℕ)
    let h : ℤ := (2 ^ (k - 1) : ℕ)
    neighbors S₀ (X + h, Y + M) = {(X + h - 1, Y + M - 1)} ∧
    neighbors S₀ (X - M + 1, Y + h - 1) = {(X - M + 2, Y + h)} ∧
    (∀ i : ℕ, i < 2 ^ (k - 1) →
      neighbors S₀ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) =
        {(X - M + 2 + (i : ℤ), Y + h + (i : ℤ))}) ∧
    (∀ v ∈ vertices S₀, 0 < v.1 →
      v ≠ (X + h, Y + M) → v ≠ (X - M + 1, Y + h - 1) →
      (∀ i : ℕ, i < 2 ^ (k - 1) → v ≠ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))) →
      (neighbors S₀ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors S₀ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        e ∈ S₀ ∨ (isDiag e = true ∧ oppDiag e ∈ S₀)) ∧
    (∀ v ∈ vertices S₀, 0 < v.1 → Y < v.2 →
      v.2 ≤ Y + M ∧ v.2 - v.1 ≤ Y - X + 3 * h ∧ X - M + 1 ≤ v.1 ∧
      (v.1 = X - M + 1 → Y + h - 1 ≤ v.2) ∧
      (v.1 = X - M + 2 → Y + h ≤ v.2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194693.main := by
  intro hH1 hH2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    exact card_E0 k (2 ^ k + 2) hk le_rfl (hH1 k (2 ^ k + 2) hk le_rfl)
  · intro k hk
    let K := 2 ^ k + 3
    have hk2 : 2 ^ k + 2 ≤ K := by dsimp [K]; omega
    obtain ⟨hM, hY, hXM, hh2, _⟩ := corner_geom k K hk hk2
    obtain ⟨hR, hL0, hSt, hother, _⟩ := hH2 k K hk hk2
    have ht : 2 ≤ 2 ^ K + 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at this; omega
    obtain ⟨hE1_eq, hE1_card, _⟩ :=
      step_E1_spec (2 ^ K + 2 ^ k) (2 ^ (k - 1)) ht _ _ _ _ rfl hM hY hXM hh2 ⟨hR, hL0, hSt, hother⟩
    have hexp : 2 ^ k + 1 + 2 = K := by omega
    have hidx : 2 ^ (2 ^ k + 1 + 2) + (2 ^ k + 1) - 1 = 2 ^ K + 2 ^ k := by rw [hexp]; omega
    change ((addedEdges (structureAt (2 ^ (2 ^ k + 1 + 2) + (2 ^ k + 1) - 1))).filter fun e => 0 < e.1.1).card = 2 ^ k + 4
    rw [hidx, hE1_eq, hE1_card]
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega]
      ring
    omega
  · intro k hk3
    let K := 2 ^ k + 4
    have hk : 2 ≤ k := by omega
    have hk2 : 2 ^ k + 2 ≤ K := by dsimp [K]; omega
    obtain ⟨hM, hY, hXM, _, hh4fn⟩ := corner_geom k K hk hk2
    have hh4 := hh4fn hk3
    have ht : 2 ≤ 2 ^ K + 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at this; omega
    obtain ⟨hE2_eq, hE2_card, _⟩ :=
      step_E2_spec (2 ^ K + 2 ^ k) (2 ^ (k - 1)) ht _ _ _ _ rfl hM hY hXM hh4 (hH2 k K hk hk2)
    have hexp : 2 ^ k + 2 + 2 = K := by omega
    have hidx : 2 ^ (2 ^ k + 2 + 2) + (2 ^ k + 2) - 1 = (2 ^ K + 2 ^ k) + 1 := by rw [hexp]; omega
    change ((addedEdges (structureAt (2 ^ (2 ^ k + 2 + 2) + (2 ^ k + 2) - 1))).filter fun e => 0 < e.1.1).card = 10
    rw [hidx, structureAt_succ_eq _ (by omega), hE2_eq, hE2_card]
  · intro k hk3
    let K := 2 ^ k + 5
    have hk : 2 ≤ k := by omega
    have hk2 : 2 ^ k + 2 ≤ K := by dsimp [K]; omega
    obtain ⟨hM, hY, hXM, _, hh4fn⟩ := corner_geom k K hk hk2
    have hh4 := hh4fn hk3
    have ht : 2 ≤ 2 ^ K + 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at this; omega
    have hE3 := step_E3_spec (2 ^ K + 2 ^ k) (2 ^ (k - 1)) ht _ _ _ _ rfl hM hY hXM hh4 (hH2 k K hk hk2)
    have hexp : 2 ^ k + 3 + 2 = K := by omega
    have hidx : 2 ^ (2 ^ k + 3 + 2) + (2 ^ k + 3) - 1 = ((2 ^ K + 2 ^ k) + 1) + 1 := by rw [hexp]; omega
    change ((addedEdges (structureAt (2 ^ (2 ^ k + 3 + 2) + (2 ^ k + 3) - 1))).filter fun e => 0 < e.1.1).card = 16
    rw [hidx, structureAt_succ_eq _ (by omega), structureAt_succ_eq _ (by omega)]
    exact hE3

end OMA.R_oeis_a194693_R2
