import OMAStatements.S_mo_171643

namespace OMA.S_mo_171643

theorem dw_nodup : ∀ n, (directionWords n).Nodup
  | 0 => by simp [directionWords]
  | n+1 => by
    rw [directionWords, List.nodup_flatMap]
    refine ⟨fun d _ => (dw_nodup n).map (fun a b h => List.cons_injective h), ?_⟩
    refine (List.nodup_finRange 6).imp ?_
    intro a b hab x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨u, -, rfl⟩ := hx
    obtain ⟨v, -, hv⟩ := hy
    exact hab (List.cons.inj hv).1.symm

theorem dw_mem : ∀ n (w : List SnakeDir), w ∈ directionWords n ↔ w.length = n
  | 0, w => by simp [directionWords, List.length_eq_zero_iff]
  | n+1, w => by
    cases w with
    | nil => simp [directionWords]
    | cons d w => simp [directionWords, dw_mem n]

theorem adm_cons (rule : TurnRule) (p : SnakePoint) (seen : List SnakePoint)
    (past : List SnakeDir) (k : ℕ) (ks : List ℕ) (d : SnakeDir) (ds : List SnakeDir) :
    admissibleWord rule p seen past (k::ks) (d::ds) =
      ((rule past d && decide ((seen ++ segmentCells p d k).Nodup)) &&
        admissibleWord rule (advance p d k) (seen ++ segmentCells p d k) (d::past) ks ds) := by
  simp only [admissibleWord, permitted, latticeTrace, ← List.append_assoc]
  by_cases h : (seen ++ segmentCells p d k).Nodup
  · simp [h]; cases rule past d <;> simp
  · have : ¬ (seen ++ segmentCells p d k ++ latticeTrace (advance p d k) ks ds).Nodup :=
      fun h' => h (List.Nodup.of_append_left h')
    simp only [List.append_assoc] at this
    simp [h, this]

theorem count_len (rule : TurnRule) : ∀ (runs : List ℕ) p seen past, seen.Nodup →
    latticeCount rule p seen past runs =
      ((directionWords runs.length).filter (admissibleWord rule p seen past runs)).length
  | [], p, seen, past, hs => by
    simp [latticeCount, directionWords, admissibleWord, permitted, latticeTrace, hs]
  | k::ks, p, seen, past, hs => by
    rw [latticeCount, List.length_cons, directionWords, List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp, List.filter_map, List.length_map]
    by_cases hc : (rule past d && decide ((seen ++ segmentCells p d k).Nodup)) = true
    · rw [if_pos hc, count_len rule ks _ _ _ (by simp at hc; exact hc.2)]
      congr 1
      apply List.filter_congr
      intro w _
      simp only [Function.comp, adm_cons, hc, Bool.true_and]
    · rw [if_neg hc]
      symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w _
      simp only [Function.comp, adm_cons]
      simp at hc ⊢
      intro h1 h2
      exact absurd (hc h1) (by simp [h2])

theorem part1 : ∀ runs : List ℕ, (∀ k ∈ runs, 0 < k) →
      rootedLatticeCount normalizedTurn runs =
        (((directionWords runs.length).filter (admissibleWord normalizedTurn 0 [0] [] runs)).toFinset).card := by
  intro runs _
  rw [List.toFinset_card_of_nodup ((dw_nodup _).filter _), rootedLatticeCount, count_len _ _ _ _ _ (by simp)]

theorem dfs_mem : ∀ n (p : SnakePoint) (seen : Finset SnakePoint) (w : List SnakeDir),
    w ∈ cubeDFS p seen n ↔ w.length = n ∧ cubeWalk p seen w
  | 0, p, seen, w => by
    cases w <;> simp [cubeDFS, cubeWalk]
  | n+1, p, seen, w => by
    cases w with
    | nil =>
      simp only [cubeDFS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.length_nil]
      simp only [Nat.zero_ne_add_one, false_and, iff_false, not_exists]
      intro x
      split_ifs <;> simp
    | cons d w =>
      simp only [cubeDFS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.length_cons,
        cubeWalk]
      constructor
      · rintro ⟨e, he⟩
        split_ifs at he with hc
        · obtain ⟨w', hw', hew⟩ := Finset.mem_image.1 he
          obtain ⟨rfl, rfl⟩ := List.cons.inj hew
          rw [dfs_mem] at hw'
          exact ⟨by omega, hc.1, hc.2, hw'.2⟩
        · simp at he
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨d, ?_⟩
        rw [if_pos ⟨h1, h2⟩]
        exact Finset.mem_image.2 ⟨w, (dfs_mem n _ _ w).2 ⟨by omega, h3⟩, rfl⟩

theorem sig_mem (r : List ℕ) : r ∈ cubeSignatures ↔ physicalSignature r := by
  simp only [cubeSignatures, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    dfs_mem, physicalSignature]
  constructor
  · rintro ⟨s, w, ⟨h1, h2⟩, h3⟩; exact ⟨s, w, h1, h2, h3⟩
  · rintro ⟨s, w, h1, h2, h3⟩; exact ⟨s, w, ⟨h1, h2⟩, h3⟩

theorem optBy_mem {α : Type*} [DecidableEq α] (C : Finset α) (cost : α → ℕ) (maximize : Bool)
    (r : α) : r ∈ optBy C cost maximize ↔ r ∈ C ∧ ∀ s ∈ C,
      (if maximize then cost s ≤ cost r else cost r ≤ cost s) := by
  unfold optBy
  by_cases hS : (C.image cost).Nonempty
  · rw [dif_pos hS, Finset.mem_filter]
    constructor
    · rintro ⟨hr, he⟩
      refine ⟨hr, fun s hs => ?_⟩
      have hsS : cost s ∈ C.image cost := Finset.mem_image_of_mem _ hs
      cases maximize
      · simp only [Bool.false_eq_true, if_false] at he ⊢
        rw [he]; exact Finset.min'_le _ _ hsS
      · simp only [if_true] at he ⊢
        rw [he]; exact Finset.le_max' _ _ hsS
    · rintro ⟨hr, hall⟩
      refine ⟨hr, ?_⟩
      have hrS : cost r ∈ C.image cost := Finset.mem_image_of_mem _ hr
      cases maximize
      · simp only [Bool.false_eq_true, if_false] at hall ⊢
        apply le_antisymm _ (Finset.min'_le _ _ hrS)
        apply Finset.le_min'
        intro y hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        exact hall s hs
      · simp only [if_true] at hall ⊢
        apply le_antisymm (Finset.le_max' _ _ hrS)
        apply Finset.max'_le
        intro y hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        exact hall s hs
  · rw [dif_neg hS]
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨hr, -⟩
    exact hS ⟨_, Finset.mem_image_of_mem _ hr⟩

theorem part4 : ∀ (r : List ℕ) (maximize : Bool), r ∈ optimalSignatures maximize ↔ physicalSignature r ∧
      ∀ s, physicalSignature s → (if maximize then signatureScore s ≤ signatureScore r
        else signatureScore r ≤ signatureScore s) := by
  intro r maximize
  have key := sig_mem
  rw [optimalSignatures]
  generalize cubeSignatures = C at key ⊢
  rw [optBy_mem, key]
  apply and_congr Iff.rfl
  constructor
  · intro h s hs; exact h s ((key s).2 hs)
  · intro h s hs; exact h s ((key s).1 hs)

def FF (a b : SnakeDir) (s : Bool) (x : SnakeDir) : SnakeDir :=
  if x = a then 0 else if snakeAxis x = snakeAxis a then 1 else if x = b then 2
  else if snakeAxis x = snakeAxis b then 3 else if (decide (x.val % 2 = 0) == s) then 4 else 5

theorem FF_frame : ∀ a b : SnakeDir, snakeAxis a ≠ snakeAxis b → ∀ s, IsFrame (FF a b s) := by
  unfold IsFrame; decide

theorem FF_ab : ∀ a b : SnakeDir, snakeAxis a ≠ snakeAxis b → ∀ s, FF a b s a = 0 ∧ FF a b s b = 2 := by
  decide

theorem FF_P1 : ∀ a b : SnakeDir, snakeAxis a ≠ snakeAxis b → ∀ x,
    (snakeAxis (FF a b true x) = 2 ↔ snakeAxis (FF a b false x) = 2) := by decide

theorem FF_P2 : ∀ a b : SnakeDir, snakeAxis a ≠ snakeAxis b → ∀ x,
    snakeAxis (FF a b true x) ≠ 2 → FF a b true x = FF a b false x := by decide

theorem FF_P3 : ∀ a b : SnakeDir, snakeAxis a ≠ snakeAxis b → ∀ x,
    snakeAxis (FF a b true x) = 2 → FF a b true x = 4 ∨ FF a b false x = 4 := by decide

theorem lemA (g : SnakeDir → SnakeDir) (hg : ∀ i j, snakeAxis (g i) = snakeAxis (g j) ↔ snakeAxis i = snakeAxis j) :
    ∀ (ds : List SnakeDir) (e1 e2 : SnakeDir) (r : List SnakeDir),
    permitted turnAllowed (e1::e2::r) ds = true →
    ((e1::e2::r).map g).any (fun e => snakeAxis e == 2) = true →
    permitted normalizedTurn ((e1::e2::r).map g) (ds.map g) = true
  | [], _, _, _, _, _ => by simp [permitted]
  | d::ds, e1, e2, r, hp, hany => by
    simp only [permitted, Bool.and_eq_true, turnAllowed, decide_eq_true_eq] at hp
    simp only [List.map_cons, permitted, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons] at hany
      simp only [normalizedTurn, turnAllowed, Bool.and_eq_true, decide_eq_true_eq, hany, Bool.or_true,
        and_true]
      rw [Ne, hg]; exact hp.1
    · have := lemA g hg ds d e1 (e2::r) hp.2 (by
        simp only [List.map_cons, List.any_cons] at hany ⊢
        simp at hany ⊢; tauto)
      simpa using this

theorem lemB (F : Bool → SnakeDir → SnakeDir)
    (hg : ∀ s i j, snakeAxis (F s i) = snakeAxis (F s j) ↔ snakeAxis i = snakeAxis j)
    (P1 : ∀ x, (snakeAxis (F true x) = 2 ↔ snakeAxis (F false x) = 2))
    (P2 : ∀ x, snakeAxis (F true x) ≠ 2 → F true x = F false x)
    (P3 : ∀ x, snakeAxis (F true x) = 2 → F true x = 4 ∨ F false x = 4) :
    ∀ (ds : List SnakeDir) (e1 e2 : SnakeDir) (r : List SnakeDir),
    permitted turnAllowed (e1::e2::r) ds = true →
    ((e1::e2::r).map (F true)).any (fun e => snakeAxis e == 2) = false →
    ∃ s, permitted normalizedTurn ((e1::e2::r).map (F s)) (ds.map (F s)) = true
  | [], _, _, _, _, _ => ⟨true, by simp [permitted]⟩
  | d::ds, e1, e2, r, hp, hany => by
    have hp' := hp
    simp only [permitted, Bool.and_eq_true, turnAllowed, decide_eq_true_eq] at hp
    by_cases hd : snakeAxis (F true d) = 2
    · have h4 : ∃ s, F s d = 4 := by
        rcases P3 d hd with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
      obtain ⟨s, hs⟩ := h4
      refine ⟨s, ?_⟩
      simp only [List.map_cons, permitted, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [normalizedTurn, turnAllowed, Bool.and_eq_true, decide_eq_true_eq, hs]
        refine ⟨?_, by simp [show ((4:SnakeDir) != 5) = true from rfl]⟩
        rw [← hs, Ne, hg]; exact hp.1
      · have := lemA (F s) (hg s) ds d e1 (e2::r) hp.2 (by simp [hs, snakeAxis])
        simpa using this
    · obtain ⟨s, hs⟩ := lemB F hg P1 P2 P3 ds d e1 (e2::r) hp.2 (by
        simp only [List.map_cons, List.any_cons] at hany ⊢
        simp only [Bool.or_eq_false_iff] at hany ⊢
        exact ⟨by simpa using hd, hany.1, hany.2.1, hany.2.2⟩)
      refine ⟨s, ?_⟩
      have hds : snakeAxis (F s d) ≠ 2 := by
        cases s
        · intro h; exact hd ((P1 d).2 h)
        · exact hd
      simp only [List.map_cons, permitted, Bool.and_eq_true]
      refine ⟨?_, by simpa using hs⟩
      simp only [normalizedTurn, turnAllowed, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rw [Ne, hg]; exact hp.1
      · have : F s d ≠ 5 := fun h => hds (by rw [h]; decide)
        simp [this]

theorem part2 : ∀ (a b : SnakeDir) (ds : List SnakeDir), permitted turnAllowed [] (a::b::ds) = true →
      ∃ f, IsFrame f ∧ permitted normalizedTurn [] ((a::b::ds).map f) = true := by
  intro a b ds h
  simp only [permitted, turnAllowed, Bool.and_eq_true, decide_eq_true_eq, true_and] at h
  have hab : snakeAxis a ≠ snakeAxis b := fun e => h.1 e.symm
  obtain ⟨s, hs⟩ := lemB (FF a b) (fun s => (FF_frame a b hab s).2) (FF_P1 a b hab) (FF_P2 a b hab)
    (FF_P3 a b hab) ds b a [] h.2 (by
      simp [(FF_ab a b hab true).1, (FF_ab a b hab true).2, snakeAxis])
  refine ⟨FF a b s, FF_frame a b hab s, ?_⟩
  simp only [List.map_cons, permitted, Bool.and_eq_true]
  simp only [List.map_cons, List.map_nil] at hs
  refine ⟨by simp [normalizedTurn, (FF_ab a b hab s).1], by simp [normalizedTurn, (FF_ab a b hab s).2], hs⟩

theorem frame_cases (f : SnakeDir → SnakeDir) (hf : IsFrame f) (h0 : f 0 = 0) (h2 : f 2 = 2) :
    f 1 = 1 ∧ f 3 = 3 ∧ ((f 4 = 4 ∧ f 5 = 5) ∨ (f 4 = 5 ∧ f 5 = 4)) := by
  have a1 := (hf.2 1 0).2 rfl
  have b1 : f 1 ≠ f 0 := fun h => absurd (hf.1 _ _ h) (by decide)
  have a3 := (hf.2 3 2).2 rfl
  have b3 : f 3 ≠ f 2 := fun h => absurd (hf.1 _ _ h) (by decide)
  have a4 : snakeAxis (f 4) ≠ snakeAxis (f 0) := fun h => absurd ((hf.2 4 0).1 h) (by decide)
  have a4' : snakeAxis (f 4) ≠ snakeAxis (f 2) := fun h => absurd ((hf.2 4 2).1 h) (by decide)
  have a5 := (hf.2 5 4).2 rfl
  have b5 : f 5 ≠ f 4 := fun h => absurd (hf.1 _ _ h) (by decide)
  rw [h0] at a1 b1 a4
  rw [h2] at a3 b3 a4'
  revert a1 b1 a3 b3 a4 a4' a5 b5
  generalize f 1 = y1
  generalize f 3 = y3
  generalize f 4 = y4
  generalize f 5 = y5
  revert y1 y3 y4 y5
  decide

theorem lemC (f : SnakeDir → SnakeDir) (hf : ∀ x, snakeAxis (f x) = snakeAxis x) (h4 : f 4 = 5) :
    ∀ (ds : List SnakeDir) (e1 e2 : SnakeDir) (r : List SnakeDir),
    (e1::e2::r).any (fun e => snakeAxis e == 2) = false →
    permitted normalizedTurn (e1::e2::r) ds = true →
    permitted normalizedTurn ((e1::e2::r).map f) (ds.map f) = true →
    ∀ x ∈ ds, snakeAxis x ≠ 2
  | [], _, _, _, _, _, _ => by simp
  | d::ds, e1, e2, r, hany, h1, h2 => by
    have hany' : ((e1::e2::r).map f).any (fun e => snakeAxis e == 2) = false := by
      rw [List.any_map]; simpa [Function.comp, hf] using hany
    simp only [List.map_cons, permitted, Bool.and_eq_true] at h1 h2
    simp only [List.map_cons] at hany'
    have hd5 : d ≠ 5 := by
      have := h1.1
      simp only [normalizedTurn, Bool.and_eq_true, hany, Bool.or_false, bne_iff_ne] at this
      exact this.2
    have hfd5 : f d ≠ 5 := by
      have := h2.1
      simp only [normalizedTurn, Bool.and_eq_true, hany', Bool.or_false, bne_iff_ne] at this
      exact this.2
    have hd4 : d ≠ 4 := fun h => hfd5 (h ▸ h4)
    have hd : snakeAxis d ≠ 2 := by
      have key : ∀ d : SnakeDir, d ≠ 4 → d ≠ 5 → snakeAxis d ≠ 2 := by decide
      exact key d hd4 hd5
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hd
    · refine lemC f hf h4 ds d e1 (e2::r) ?_ h1.2 (by simpa using h2.2) x hx
      simp only [List.any_cons] at hany ⊢
      simp [hd, hany]

theorem part3 : ∀ (f : SnakeDir → SnakeDir), IsFrame f → ∀ (a b : SnakeDir) (ds : List SnakeDir),
      permitted normalizedTurn [] (a::b::ds) = true →
      permitted normalizedTurn [] ((a::b::ds).map f) = true → (a::b::ds).map f = a::b::ds := by
  intro f hf a b ds h1 h2
  simp only [List.map_cons, permitted, Bool.and_eq_true, normalizedTurn, beq_iff_eq] at h1 h2
  obtain ⟨rfl, rfl, h1⟩ := h1
  obtain ⟨hf0, hf2, h2⟩ := h2
  obtain ⟨hf1, hf3, h45⟩ := frame_cases f hf hf0 hf2
  simp only [List.map_cons, hf0, hf2, List.cons.injEq, true_and]
  rcases h45 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · conv_rhs => rw [← List.map_id ds]
    apply List.map_congr_left
    intro x _
    fin_cases x <;> simp_all
  · have hax : ∀ x, snakeAxis (f x) = snakeAxis x := by
      intro x; fin_cases x <;> simp [hf0, hf1, hf2, hf3, h4, h5] <;> decide
    have hz := lemC f hax h4 ds 2 0 [] (by decide) h1 (by simpa [hf0, hf2] using h2)
    conv_rhs => rw [← List.map_id ds]
    apply List.map_congr_left
    intro x hx
    have := hz x hx
    fin_cases x <;> first | exact absurd (by decide) this | simp_all

end OMA.S_mo_171643

theorem OMA.solution : type_of% @OMA.S_mo_171643.main :=
  ⟨OMA.S_mo_171643.part1, OMA.S_mo_171643.part2, OMA.S_mo_171643.part3, OMA.S_mo_171643.part4⟩
