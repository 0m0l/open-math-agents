import OMAReductions.R_wp_j_barwise_R1

-- Step wp-j-barwise.R1.H1: hypothesis H1 of reduction wp-j-barwise.R1
-- Credit: @rongou

open OMA.S_wp_j_barwise

private lemma lt_pair_of_pos {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · nlinarith
  · nlinarith

private def eraseAll (x : ℕ) (l : List ℕ) : List ℕ :=
  l.filterMap (fun y => if y = x then none else some y)

private lemma eraseAll_toFinset (x : ℕ) (l : List ℕ) :
    (eraseAll x l).toFinset = l.toFinset.erase x := by
  ext y
  simp only [eraseAll, List.mem_toFinset, List.mem_filterMap, Finset.mem_erase]
  constructor
  · rintro ⟨z, hz, h⟩
    split_ifs at h with hzx
    · cases h
      exact ⟨hzx, hz⟩
  · rintro ⟨hyx, hy⟩
    refine ⟨y, hy, ?_⟩
    simp [hyx]

private lemma primrec₂_eraseAll : Primrec₂ eraseAll := by
  change Primrec (fun p : ℕ × List ℕ =>
    p.2.filterMap (fun y => if y = p.1 then none else some y))
  refine Primrec.listFilterMap Primrec.snd ?_
  change Primrec (fun q : (ℕ × List ℕ) × ℕ => if q.2 = q.1.1 then none else some q.2)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
    (Primrec.const none) (Primrec.option_some.comp Primrec.snd)

private def decodeFree (n : ℕ) : Option (List ℕ × List ℕ) :=
  let tag := n.unpair.1
  let arg := n.unpair.2
  if h0 : tag = 0 then some ([arg.unpair.1, arg.unpair.2], [])
  else if h1 : tag = 1 then some ([arg.unpair.1, arg.unpair.2], [])
  else if h2 : tag = 2 then some ([arg.unpair.1], [arg.unpair.2])
  else if h3 : tag = 3 then
    have : arg < n := by
      have hlt := lt_pair_of_pos (a := tag) (b := arg) (by omega)
      rwa [Nat.pair_unpair] at hlt
    decodeFree arg
  else if h4 : tag = 4 then
    have hlt_arg : arg < n := by
      have hlt := lt_pair_of_pos (a := tag) (b := arg) (by omega)
      rwa [Nat.pair_unpair] at hlt
    have : arg.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le arg) hlt_arg
    have : arg.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le arg) hlt_arg
    (decodeFree arg.unpair.1).bind fun p1 =>
      (decodeFree arg.unpair.2).map fun p2 =>
        (p1.1 ++ p2.1, p1.2 ++ p2.2)
  else if h5 : tag = 5 then
    have hlt_arg : arg < n := by
      have hlt := lt_pair_of_pos (a := tag) (b := arg) (by omega)
      rwa [Nat.pair_unpair] at hlt
    have : arg.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le arg) hlt_arg
    (decodeFree arg.unpair.2).map fun p =>
      (eraseAll arg.unpair.1 p.1, p.2)
  else if h6 : tag = 6 then
    have hlt_arg : arg < n := by
      have hlt := lt_pair_of_pos (a := tag) (b := arg) (by omega)
      rwa [Nat.pair_unpair] at hlt
    have : arg.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le arg) hlt_arg
    (decodeFree arg.unpair.2).map fun p =>
      (p.1, eraseAll arg.unpair.1 p.2)
  else
    none

private def stepFree (L : List (Option (List ℕ × List ℕ))) : Option (List ℕ × List ℕ) :=
  let n := L.length
  let tag := n.unpair.1
  let arg := n.unpair.2
  if tag = 0 then some ([arg.unpair.1, arg.unpair.2], [])
  else if tag = 1 then some ([arg.unpair.1, arg.unpair.2], [])
  else if tag = 2 then some ([arg.unpair.1], [arg.unpair.2])
  else if tag = 3 then
    (L[arg]?).bind id
  else if tag = 4 then
    ((L[arg.unpair.1]?).bind id).bind fun p1 =>
      ((L[arg.unpair.2]?).bind id).map fun p2 =>
        (p1.1 ++ p2.1, p1.2 ++ p2.2)
  else if tag = 5 then
    ((L[arg.unpair.2]?).bind id).map fun p =>
      (eraseAll arg.unpair.1 p.1, p.2)
  else if tag = 6 then
    ((L[arg.unpair.2]?).bind id).map fun p =>
      (p.1, eraseAll arg.unpair.1 p.2)
  else
    none

private lemma primrec_stepFree : Primrec stepFree := by
  unfold stepFree
  have hlen : Primrec (fun L : List (Option (List ℕ × List ℕ)) => L.length) := Primrec.list_length
  have htag : Primrec (fun L : List (Option (List ℕ × List ℕ)) => L.length.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hlen)
  have harg : Primrec (fun L : List (Option (List ℕ × List ℕ)) => L.length.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hlen)
  have harg1 : Primrec (fun L : List (Option (List ℕ × List ℕ)) => L.length.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp harg)
  have harg2 : Primrec (fun L : List (Option (List ℕ × List ℕ)) => L.length.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp harg)
  have hpairList : Primrec (fun L : List (Option (List ℕ × List ℕ)) =>
      some ([L.length.unpair.2.unpair.1, L.length.unpair.2.unpair.2], ([] : List ℕ))) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.list_cons.comp harg1 (Primrec.list_cons.comp harg2 (Primrec.const [])))
      (Primrec.const []))
  have hmemList : Primrec (fun L : List (Option (List ℕ × List ℕ)) =>
      some ([L.length.unpair.2.unpair.1], [L.length.unpair.2.unpair.2])) :=
    Primrec.option_some.comp (Primrec.pair
      (Primrec.list_cons.comp harg1 (Primrec.const []))
      (Primrec.list_cons.comp harg2 (Primrec.const [])))
  have hgetArg : Primrec (fun L : List (Option (List ℕ × List ℕ)) => (L[L.length.unpair.2]?).bind id) :=
    Primrec.option_bind (Primrec.list_getElem?.comp Primrec.id harg) Primrec₂.right
  have hgetArg1 : Primrec (fun L : List (Option (List ℕ × List ℕ)) =>
      (L[L.length.unpair.2.unpair.1]?).bind id) :=
    Primrec.option_bind (Primrec.list_getElem?.comp Primrec.id harg1) Primrec₂.right
  have hgetArg2 : Primrec (fun L : List (Option (List ℕ × List ℕ)) =>
      (L[L.length.unpair.2.unpair.2]?).bind id) :=
    Primrec.option_bind (Primrec.list_getElem?.comp Primrec.id harg2) Primrec₂.right
  have hconj : Primrec (fun L : List (Option (List ℕ × List ℕ)) =>
      ((L[L.length.unpair.2.unpair.1]?).bind id).bind fun p1 =>
        ((L[L.length.unpair.2.unpair.2]?).bind id).map fun p2 =>
          (p1.1 ++ p2.1, p1.2 ++ p2.2)) := by
    refine Primrec.option_bind hgetArg1 ?_
    change Primrec (fun q : List (Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
      ((q.1[q.1.length.unpair.2.unpair.2]?).bind id).map fun p2 =>
        (q.2.1 ++ p2.1, q.2.2 ++ p2.2))
    refine Primrec.option_map (hgetArg2.comp Primrec.fst) ?_
    change Primrec (fun r : (List (Option (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
      (r.1.2.1 ++ r.2.1, r.1.2.2 ++ r.2.2))
    exact Primrec.pair
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  have hexElem : Primrec (fun L : List (Option (List ℕ × List ℕ)) =>
      ((L[L.length.unpair.2.unpair.2]?).bind id).map fun p =>
        (eraseAll L.length.unpair.2.unpair.1 p.1, p.2)) := by
    refine Primrec.option_map hgetArg2 ?_
    change Primrec (fun q : List (Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
      (eraseAll q.1.length.unpair.2.unpair.1 q.2.1, q.2.2))
    exact Primrec.pair
      (primrec₂_eraseAll.comp (harg1.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hexSet : Primrec (fun L : List (Option (List ℕ × List ℕ)) =>
      ((L[L.length.unpair.2.unpair.2]?).bind id).map fun p =>
        (p.1, eraseAll L.length.unpair.2.unpair.1 p.2)) := by
    refine Primrec.option_map hgetArg2 ?_
    change Primrec (fun q : List (Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
      (q.2.1, eraseAll q.1.length.unpair.2.unpair.1 q.2.2))
    exact Primrec.pair
      (Primrec.fst.comp Primrec.snd)
      (primrec₂_eraseAll.comp (harg1.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hpairList ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hpairList ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hmemList ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hgetArg ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hconj ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) hexElem ?_
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) hexSet (Primrec.const none)

private lemma stepFree_range (n : ℕ) :
    stepFree ((List.range n).map decodeFree) = decodeFree n := by
  have hget : ∀ k, k < n →
      (((List.range n).map decodeFree)[k]?).bind id = decodeFree k := by
    intro k hk
    simp [List.getElem?_range hk]
  conv_rhs => rw [decodeFree]
  unfold stepFree
  have hlen : ((List.range n).map decodeFree).length = n := by simp
  simp only [hlen]
  by_cases h0 : n.unpair.1 = 0
  · simp [h0]
  by_cases h1 : n.unpair.1 = 1
  · simp [h1]
  by_cases h2 : n.unpair.1 = 2
  · simp [h2]
  by_cases h3 : n.unpair.1 = 3
  · have hlt : n.unpair.2 < n := by
      have h := lt_pair_of_pos (a := n.unpair.1) (b := n.unpair.2) (by omega)
      rwa [Nat.pair_unpair] at h
    simp [h3, List.getElem?_range hlt]
  by_cases h4 : n.unpair.1 = 4
  · have hlt : n.unpair.2 < n := by
      have h := lt_pair_of_pos (a := n.unpair.1) (b := n.unpair.2) (by omega)
      rwa [Nat.pair_unpair] at h
    have hlt1 : n.unpair.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
    have hlt2 : n.unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
    simp [h4, List.getElem?_range hlt1, List.getElem?_range hlt2]
  by_cases h5 : n.unpair.1 = 5
  · have hlt : n.unpair.2 < n := by
      have h := lt_pair_of_pos (a := n.unpair.1) (b := n.unpair.2) (by omega)
      rwa [Nat.pair_unpair] at h
    have hlt2 : n.unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
    simp [h5, List.getElem?_range hlt2]
  by_cases h6 : n.unpair.1 = 6
  · have hlt : n.unpair.2 < n := by
      have h := lt_pair_of_pos (a := n.unpair.1) (b := n.unpair.2) (by omega)
      rwa [Nat.pair_unpair] at h
    have hlt2 : n.unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
    simp [h6, List.getElem?_range hlt2]
  · simp [h0, h1, h2, h3, h4, h5, h6]

private lemma primrec_decodeFree : Primrec decodeFree := by
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => decodeFree n) :=
    Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) => decodeFree n)
      (g := fun (_ : Unit) L => some (stepFree L))
      (Primrec.option_some.comp (primrec_stepFree.comp Primrec.snd))
      (fun _ n => by simp [stepFree_range])
  exact h2.comp (Primrec.const ()) Primrec.id

private lemma decodeFree_code (φ : Formula) :
    ∃ fe fs : List ℕ, decodeFree φ.code = some (fe, fs) ∧
      fe.toFinset = φ.freeElem ∧ fs.toFinset = φ.freeSet := by
  induction φ with
  | lt x y =>
    refine ⟨[x, y], [], ?_, ?_, ?_⟩
    · rw [Formula.code, decodeFree]
      simp [Nat.unpair_pair]
    · ext z; simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | eq x y =>
    refine ⟨[x, y], [], ?_, ?_, ?_⟩
    · rw [Formula.code, decodeFree]
      simp [Nat.unpair_pair]
    · ext z; simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | mem x X =>
    refine ⟨[x], [X], ?_, ?_, ?_⟩
    · rw [Formula.code, decodeFree]
      simp [Nat.unpair_pair]
    · simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | neg φ ih =>
    rcases ih with ⟨fe, fs, hdec, hfe, hfs⟩
    refine ⟨fe, fs, ?_, hfe, hfs⟩
    rw [Formula.code, decodeFree]
    simp [Nat.unpair_pair, hdec]
  | conj φ ψ ihφ ihψ =>
    rcases ihφ with ⟨fe1, fs1, hdec1, hfe1, hfs1⟩
    rcases ihψ with ⟨fe2, fs2, hdec2, hfe2, hfs2⟩
    refine ⟨fe1 ++ fe2, fs1 ++ fs2, ?_, ?_, ?_⟩
    · rw [Formula.code, decodeFree]
      simp [Nat.unpair_pair, hdec1, hdec2]
    · simp [Formula.freeElem, List.toFinset_append, hfe1, hfe2]
    · simp [Formula.freeSet, List.toFinset_append, hfs1, hfs2]
  | exElem x φ ih =>
    rcases ih with ⟨fe, fs, hdec, hfe, hfs⟩
    refine ⟨eraseAll x fe, fs, ?_, ?_, hfs⟩
    · rw [Formula.code, decodeFree]
      simp [Nat.unpair_pair, hdec]
    · rw [eraseAll_toFinset, hfe, Formula.freeElem]
  | exSet X φ ih =>
    rcases ih with ⟨fe, fs, hdec, hfe, hfs⟩
    refine ⟨fe, eraseAll X fs, ?_, hfe, ?_⟩
    · rw [Formula.code, decodeFree]
      simp [Nat.unpair_pair, hdec]
    · rw [eraseAll_toFinset, hfs, Formula.freeSet]

private lemma exists_formula_of_decodeFree_eq_some :
    ∀ n : ℕ, ∀ p : List ℕ × List ℕ, decodeFree n = some p → ∃ φ : Formula, φ.code = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp
    rw [decodeFree] at hp
    by_cases h0 : n.unpair.1 = 0
    · refine ⟨Formula.lt n.unpair.2.unpair.1 n.unpair.2.unpair.2, ?_⟩
      simp only [Formula.code, Nat.pair_unpair, ← h0]
    by_cases h1 : n.unpair.1 = 1
    · refine ⟨Formula.eq n.unpair.2.unpair.1 n.unpair.2.unpair.2, ?_⟩
      simp only [Formula.code, Nat.pair_unpair, ← h1]
    by_cases h2 : n.unpair.1 = 2
    · refine ⟨Formula.mem n.unpair.2.unpair.1 n.unpair.2.unpair.2, ?_⟩
      simp only [Formula.code, Nat.pair_unpair, ← h2]
    by_cases h3 : n.unpair.1 = 3
    · simp only [h3, ↓reduceDIte] at hp
      have hlt : n.unpair.2 < n := by
        have h := lt_pair_of_pos (a := n.unpair.1) (b := n.unpair.2) (by omega)
        rwa [Nat.pair_unpair] at h
      obtain ⟨φ, hφ⟩ := ih n.unpair.2 hlt p hp
      refine ⟨Formula.neg φ, ?_⟩
      simp only [Formula.code, hφ, ← h3, Nat.pair_unpair]
    by_cases h4 : n.unpair.1 = 4
    · simp only [h4, ↓reduceDIte] at hp
      have hlt : n.unpair.2 < n := by
        have h := lt_pair_of_pos (a := n.unpair.1) (b := n.unpair.2) (by omega)
        rwa [Nat.pair_unpair] at h
      have hlt1 : n.unpair.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
      have hlt2 : n.unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      cases hd1 : decodeFree n.unpair.2.unpair.1 with
      | none => simp [hd1] at hp
      | some p1 =>
        cases hd2 : decodeFree n.unpair.2.unpair.2 with
        | none => simp [hd1, hd2] at hp
        | some p2 =>
          obtain ⟨φ1, hφ1⟩ := ih _ hlt1 p1 hd1
          obtain ⟨φ2, hφ2⟩ := ih _ hlt2 p2 hd2
          refine ⟨Formula.conj φ1 φ2, ?_⟩
          simp only [Formula.code, hφ1, hφ2, Nat.pair_unpair, ← h4]
    by_cases h5 : n.unpair.1 = 5
    · simp only [h5, ↓reduceDIte] at hp
      have hlt : n.unpair.2 < n := by
        have h := lt_pair_of_pos (a := n.unpair.1) (b := n.unpair.2) (by omega)
        rwa [Nat.pair_unpair] at h
      have hlt2 : n.unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      cases hd : decodeFree n.unpair.2.unpair.2 with
      | none => simp [hd] at hp
      | some p1 =>
        obtain ⟨φ, hφ⟩ := ih _ hlt2 p1 hd
        refine ⟨Formula.exElem n.unpair.2.unpair.1 φ, ?_⟩
        simp only [Formula.code, hφ, Nat.pair_unpair, ← h5]
    by_cases h6 : n.unpair.1 = 6
    · simp only [h6, ↓reduceDIte] at hp
      have hlt : n.unpair.2 < n := by
        have h := lt_pair_of_pos (a := n.unpair.1) (b := n.unpair.2) (by omega)
        rwa [Nat.pair_unpair] at h
      have hlt2 : n.unpair.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
      cases hd : decodeFree n.unpair.2.unpair.2 with
      | none => simp [hd] at hp
      | some p1 =>
        obtain ⟨φ, hφ⟩ := ih _ hlt2 p1 hd
        refine ⟨Formula.exSet n.unpair.2.unpair.1 φ, ?_⟩
        simp only [Formula.code, hφ, Nat.pair_unpair, ← h6]
    · simp [h0, h1, h2, h3, h4, h5, h6] at hp

private def isSentenceCode (n : ℕ) : Bool :=
  decide (decodeFree n = some ([], []))

private lemma isSentenceCode_iff (n : ℕ) :
    (∃ φ : Formula, φ.code = n ∧ φ.IsSentence) ↔ isSentenceCode n = true := by
  simp only [isSentenceCode, decide_eq_true_eq]
  constructor
  · rintro ⟨φ, rfl, hfe_empty, hfs_empty⟩
    obtain ⟨fe, fs, hdec, hfe, hfs⟩ := decodeFree_code φ
    have hfe_nil : fe = [] := by
      cases fe with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
        rw [hfe, hfe_empty] at hx
        exact False.elim (Finset.notMem_empty x hx)
    have hfs_nil : fs = [] := by
      cases fs with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
        rw [hfs, hfs_empty] at hx
        exact False.elim (Finset.notMem_empty x hx)
    rw [hdec, hfe_nil, hfs_nil]
  · intro hdec
    obtain ⟨φ, hφ⟩ := exists_formula_of_decodeFree_eq_some n ([], []) hdec
    obtain ⟨fe, fs, hdec', hfe, hfs⟩ := decodeFree_code φ
    rw [hφ, hdec] at hdec'
    injection hdec' with hpair
    cases hpair
    refine ⟨φ, hφ, ?_, ?_⟩
    · simpa using hfe.symm
    · simpa using hfs.symm

theorem OMA.solution : OMA.R_wp_j_barwise_R1.H1 := by
  unfold OMA.R_wp_j_barwise_R1.H1
  rw [ComputablePred.computable_iff]
  refine ⟨isSentenceCode, ?_, ?_⟩
  · have hp : Primrec isSentenceCode :=
      (Primrec.eq.comp primrec_decodeFree (Primrec.const (some (([] : List ℕ), ([] : List ℕ))))).decide
    exact hp.to_comp
  · funext n
    exact propext (isSentenceCode_iff n)
