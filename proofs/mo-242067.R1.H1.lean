import OMAReductions.R_mo_242067_R1

-- Step mo-242067.R1.H1: hypothesis H1 of reduction mo-242067.R1
-- Credit: @shirasemory

namespace OMA.Proof_mo_242067_R1_H1

open OMA.S_mo_242067

private def blocks (n m : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => List.replicate ((n - (j + 1)) * m) (j + 1) ++ blocks n m j

private lemma mem_blocks {n m k x : ℕ} (hx : x ∈ blocks n m k) : 1 ≤ x ∧ x ≤ k := by
  induction k with
  | zero =>
    simp [blocks] at hx
  | succ j ih =>
    simp only [blocks, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · omega
    · have ⟨h1, h2⟩ := ih hx
      omega

private lemma blocks_mem_words {n m k : ℕ} (hk : k ≤ n) : blocks n m k ∈ words n := by
  intro x hx
  have ⟨h1, h2⟩ := mem_blocks hx
  exact ⟨h1, le_trans h2 hk⟩

private lemma count_blocks (n m k i : ℕ) :
    (blocks n m k).count i = if 1 ≤ i ∧ i ≤ k then (n - i) * m else 0 := by
  induction k with
  | zero =>
    rw [blocks, List.count_nil, if_neg (by omega)]
  | succ j ih =>
    rw [blocks, List.count_append, List.count_replicate, ih]
    simp only [beq_iff_eq]
    split_ifs <;> subst_vars <;> omega

private lemma rightYamanouchi_blocks {n m k : ℕ} (hk : k ≤ n) :
    rightYamanouchi (blocks n m k) := by
  induction k with
  | zero =>
    intro initial suffix h i _
    simp only [blocks, eq_comm, List.append_eq_nil_iff] at h
    rcases h with ⟨_, rfl⟩
    simp
  | succ j ih =>
    intro initial suffix h i hi
    rw [blocks] at h
    rcases List.append_eq_append_iff.mp h with ⟨l, _, h2⟩ | ⟨l, h1, h2⟩
    · exact ih (by omega) l suffix h2 i hi
    · have hl_eq : ∀ x ∈ l, x = j + 1 := by
        intro x hx
        have hmem : x ∈ List.replicate ((n - (j + 1)) * m) (j + 1) := by
          rw [h1]
          exact List.mem_append_right initial hx
        exact (List.mem_replicate.mp hmem).2
      have hl_len : l.length ≤ (n - (j + 1)) * m := by
        have hlen := congrArg List.length h1
        simp only [List.length_replicate, List.length_append] at hlen
        omega
      rw [h2, List.count_append, List.count_append, count_blocks, count_blocks]
      by_cases hlt : i < j
      · have hci1 : l.count (i + 1) = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem
          have := hl_eq (i + 1) hmem
          omega
        have hci0 : l.count i = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem
          have := hl_eq i hmem
          omega
        rw [hci1, hci0, if_pos (by omega), if_pos (by omega)]
        simpa using Nat.mul_le_mul_right m (show n - (i + 1) ≤ n - i by omega)
      · by_cases heq : i = j
        · subst heq
          have hle1 : l.count (i + 1) ≤ l.length := List.count_le_length
          rw [if_neg (by omega), if_pos (by omega)]
          have hmul : (n - (i + 1)) * m ≤ (n - i) * m :=
            Nat.mul_le_mul_right m (by omega)
          omega
        · have hci1 : l.count (i + 1) = 0 := by
            apply List.count_eq_zero.mpr
            intro hmem
            have := hl_eq (i + 1) hmem
            omega
          rw [hci1, if_neg (by omega)]
          omega

private lemma rightYamanouchi_append_blocks {n : ℕ} {w : List ℕ} (hw : w ∈ words n) :
    rightYamanouchi (w ++ blocks n w.length n) := by
  intro initial suffix h i hi
  rcases List.append_eq_append_iff.mp h with ⟨l, _, h2⟩ | ⟨l, h1, h2⟩
  · exact rightYamanouchi_blocks le_rfl l suffix h2 i hi
  · have hl_mem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := by
      intro x hx
      apply hw
      rw [h1]
      exact List.mem_append_right initial hx
    have hl_len : l.length ≤ w.length := by
      have hlen := congrArg List.length h1
      simp only [List.length_append] at hlen
      omega
    rw [h2, List.count_append, List.count_append, count_blocks, count_blocks]
    by_cases hin : i < n
    · rw [if_pos (by omega), if_pos (by omega)]
      have hcnt : l.count (i + 1) ≤ l.length := List.count_le_length
      have hsub : n - i = 1 + (n - (i + 1)) := by omega
      have hmul : w.length + (n - (i + 1)) * w.length = (n - i) * w.length := by
        rw [hsub, Nat.add_mul, one_mul]
      omega
    · have hci1 : l.count (i + 1) = 0 := by
        apply List.count_eq_zero.mpr
        intro hmem
        have := (hl_mem (i + 1) hmem).2
        omega
      rw [hci1, if_neg (by omega)]
      omega

private lemma isSubtableau_refl (p : Tableau) : IsSubtableau p p :=
  fun _ _ _ h => h

private lemma isSubtableau_trans {p q r : Tableau}
    (hpq : IsSubtableau p q) (hqr : IsSubtableau q r) : IsSubtableau p r :=
  fun i j x h => hqr i j x (hpq i j x h)

private lemma words_append {n : ℕ} {u v : List ℕ} (hu : u ∈ words n) (hv : v ∈ words n) :
    u ++ v ∈ words n := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hu x hx
  · exact hv x hx

private lemma isSubtableau_append {n : ℕ} {f : Correspondence}
    (hf : SatisfiesConditions n rightYamanouchi f)
    {w v : List ℕ} (hw : w ∈ words n) (hv : v ∈ words n) :
    IsSubtableau (f w).2 (f (w ++ v)).2 := by
  induction v using List.reverseRecOn with
  | nil =>
    simpa using isSubtableau_refl (f w).2
  | append_singleton v a ih =>
    have hv' : v ∈ words n := by
      intro x hx
      exact hv x (List.mem_append_left [a] hx)
    have ha : 1 ≤ a ∧ a ≤ n := hv a (List.mem_append_right v (by simp))
    have h1 : IsSubtableau (f w).2 (f (w ++ v)).2 := ih hv'
    have h2 : IsSubtableau (f (w ++ v)).2 (f ((w ++ v) ++ [a])).2 :=
      hf.2.2.1 (w ++ v) (words_append hw hv') a ha.1 ha.2
    rw [← List.append_assoc]
    exact isSubtableau_trans h1 h2

private def rskStep (st : Tableau × Tableau × ℕ) (x : ℕ) : Tableau × Tableau × ℕ :=
  let (p, q, k) := st
  let (p', row) := insertLetter x p
  (p', recordCell (k + 1) row q, k + 1)

private lemma recordCell_nonempty (label r : ℕ) (q : Tableau)
    (hq : ∀ row ∈ q, row ≠ []) : ∀ row ∈ recordCell label r q, row ≠ [] := by
  induction r generalizing q with
  | zero =>
    cases q with
    | nil =>
      intro row hrow
      simp only [recordCell, List.mem_singleton] at hrow
      subst hrow
      simp
    | cons hd tl =>
      intro row hrow
      simp only [recordCell, List.mem_cons] at hrow
      rcases hrow with rfl | htl
      · simp
      · exact hq row (List.mem_cons_of_mem hd htl)
  | succ r ih =>
    cases q with
    | nil =>
      intro row hrow
      simp only [recordCell, List.mem_singleton] at hrow
      subst hrow
      simp
    | cons hd tl =>
      intro row hrow
      simp only [recordCell, List.mem_cons] at hrow
      rcases hrow with rfl | htl
      · exact hq row (by simp)
      · exact ih tl (fun x hx => hq x (List.mem_cons_of_mem hd hx)) row htl

private lemma recordCell_flatten_length (label r : ℕ) (q : Tableau) :
    (recordCell label r q).flatten.length = q.flatten.length + 1 := by
  induction r generalizing q with
  | zero =>
    cases q with
    | nil => simp [recordCell]
    | cons hd tl =>
      simp only [recordCell, List.flatten_cons, List.length_append, List.length_singleton]
      omega
  | succ r ih =>
    cases q with
    | nil => simp [recordCell]
    | cons hd tl =>
      simp only [recordCell, List.flatten_cons, List.length_append]
      rw [ih tl]
      omega

private lemma recordCell_lookup (label r : ℕ) (q : Tableau) (i j x : ℕ)
    (h : ((recordCell label r q)[i]?).bind (fun row => row[j]?) = some x) :
    ((q[i]?).bind (fun row => row[j]?) = some x) ∨ x = label := by
  induction r generalizing q i with
  | zero =>
    cases q with
    | nil =>
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp [recordCell] at h
          exact Or.inr h.symm
        | succ j =>
          simp [recordCell] at h
      | succ i =>
        simp [recordCell] at h
    | cons hd tl =>
      cases i with
      | zero =>
        simp only [recordCell, List.getElem?_cons_zero, Option.bind_some] at h ⊢
        rw [List.getElem?_append] at h
        split_ifs at h with hj
        · exact Or.inl h
        · cases hdiff : j - hd.length with
          | zero =>
            rw [hdiff] at h
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            exact Or.inr h.symm
          | succ d =>
            rw [hdiff] at h
            simp at h
      | succ i =>
        simp only [recordCell, List.getElem?_cons_succ] at h ⊢
        exact Or.inl h
  | succ r ih =>
    cases q with
    | nil =>
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp [recordCell] at h
          exact Or.inr h.symm
        | succ j =>
          simp [recordCell] at h
      | succ i =>
        simp [recordCell] at h
    | cons hd tl =>
      cases i with
      | zero =>
        simp only [recordCell, List.getElem?_cons_zero] at h ⊢
        exact Or.inl h
      | succ i =>
        simp only [recordCell, List.getElem?_cons_succ] at h ⊢
        exact ih tl i h

private lemma foldl_rskStep_snd_snd (u : List ℕ) (p q : Tableau) (k : ℕ) :
    (u.foldl rskStep (p, q, k)).2.2 = k + u.length := by
  induction u generalizing p q k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, rskStep, List.length_cons]
    rw [ih]
    omega

private lemma foldl_rskStep_nonempty (u : List ℕ) (p q : Tableau) (k : ℕ)
    (hq : ∀ row ∈ q, row ≠ []) :
    ∀ row ∈ (u.foldl rskStep (p, q, k)).2.1, row ≠ [] := by
  induction u generalizing p q k with
  | nil => exact hq
  | cons a tl ih =>
    simp only [List.foldl_cons, rskStep]
    exact ih _ _ _ (recordCell_nonempty (k + 1) (insertLetter a p).2 q hq)

private lemma foldl_rskStep_flatten_length (u : List ℕ) (p q : Tableau) (k : ℕ) :
    (u.foldl rskStep (p, q, k)).2.1.flatten.length = q.flatten.length + u.length := by
  induction u generalizing p q k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, rskStep, List.length_cons]
    rw [ih, recordCell_flatten_length]
    omega

private lemma foldl_rskStep_lookup_le (u : List ℕ) (p q : Tableau) (k i j x : ℕ)
    (h : (((u.foldl rskStep (p, q, k)).2.1)[i]?).bind (fun row => row[j]?) = some x)
    (hx : x ≤ k) :
    ((q[i]?).bind (fun row => row[j]?)) = some x := by
  induction u generalizing p q k with
  | nil => exact h
  | cons a tl ih =>
    simp only [List.foldl_cons, rskStep] at h
    have hrec := ih (insertLetter a p).1 (recordCell (k + 1) (insertLetter a p).2 q) (k + 1) h (by omega)
    rcases recordCell_lookup (k + 1) (insertLetter a p).2 q i j x hrec with hq | hEq
    · exact hq
    · omega

private lemma rsk_snd_eq (w : List ℕ) :
    (rsk w).2 = (w.foldl rskStep (([], [], 0) : Tableau × Tableau × ℕ)).2.1 := by
  rfl

private lemma rsk_nonempty (w : List ℕ) : ∀ row ∈ (rsk w).2, row ≠ [] := by
  rw [rsk_snd_eq]
  exact foldl_rskStep_nonempty w [] [] 0 (by simp)

private lemma rsk_flatten_length (w : List ℕ) : (rsk w).2.flatten.length = w.length := by
  rw [rsk_snd_eq]
  simpa using foldl_rskStep_flatten_length w [] [] 0

private lemma rsk_append_lookup_le (w v : List ℕ) (i j x : ℕ)
    (h : (((rsk (w ++ v)).2)[i]?).bind (fun row => row[j]?) = some x)
    (hx : x ≤ w.length) :
    (((rsk w).2)[i]?).bind (fun row => row[j]?) = some x := by
  rw [rsk_snd_eq, List.foldl_append] at h
  rw [rsk_snd_eq]
  generalize hst : w.foldl rskStep (([], [], 0) : Tableau × Tableau × ℕ) = st at h ⊢
  rcases st with ⟨p0, q0, k0⟩
  have hk0 : k0 = w.length := by
    have := foldl_rskStep_snd_snd w [] [] 0
    rw [hst] at this
    simpa using this
  subst hk0
  exact foldl_rskStep_lookup_le v p0 q0 w.length i j x h hx

private lemma row_prefix_of_subtableau {rp rq : List ℕ} {pRest qRest : Tableau}
    (hsub : IsSubtableau (rp :: pRest) (rq :: qRest)) :
    rp.length ≤ rq.length ∧ ∀ j < rp.length, rq[j]? = rp[j]? := by
  have hget : ∀ (j : ℕ) (hj : j < rp.length), rq[j]? = some (rp[j]'hj) := by
    intro j hj
    have h := hsub 0 j (rp[j]'hj) (by simp [List.getElem?_eq_getElem hj])
    simpa using h
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hgt : rq.length < rp.length := Nat.lt_of_not_ge hlt
    have h0 := hget rq.length hgt
    rw [List.getElem?_eq_none (le_refl _)] at h0
    simp at h0
  · intro j hj
    rw [hget j hj, List.getElem?_eq_getElem hj]

private lemma flatten_length_le_of_isSubtableau {p q : Tableau}
    (hsub : IsSubtableau p q) (hp : ∀ row ∈ p, row ≠ []) :
    p.flatten.length ≤ q.flatten.length := by
  induction p generalizing q with
  | nil => simp
  | cons rp pRest ih =>
    have hrp : rp ≠ [] := hp rp (by simp)
    cases hrp_eq : rp with
    | nil => exact absurd hrp_eq hrp
    | cons a rp' =>
      have h0 : ((q[0]?).bind (fun row => row[0]?)) = some a := by
        apply hsub 0 0 a
        simp [hrp_eq]
      cases q with
      | nil => simp at h0
      | cons rq qRest =>
        rw [← hrp_eq]
        have hrow := (row_prefix_of_subtableau hsub).1
        have hsubRest : IsSubtableau pRest qRest := by
          intro i j x hx
          exact hsub (i + 1) j x hx
        have hrest := ih hsubRest (fun r hr => hp r (List.mem_cons_of_mem rp hr))
        simp only [List.flatten_cons, List.length_append]
        omega

private lemma eq_of_isSubtableau_of_length_eq {p q : Tableau}
    (hsub : IsSubtableau p q)
    (hp : ∀ row ∈ p, row ≠ [])
    (hq : ∀ row ∈ q, row ≠ [])
    (hlen : p.flatten.length = q.flatten.length) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons rq qRest =>
      have hrq : rq ≠ [] := hq rq (by simp)
      have hpos : 0 < rq.length := List.length_pos_of_ne_nil hrq
      simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at hlen
      omega
  | cons rp pRest ih =>
    have hrp : rp ≠ [] := hp rp (by simp)
    cases hrp_eq : rp with
    | nil => exact absurd hrp_eq hrp
    | cons a rp' =>
      have h0 : ((q[0]?).bind (fun row => row[0]?)) = some a := by
        apply hsub 0 0 a
        simp [hrp_eq]
      cases q with
      | nil => simp at h0
      | cons rq qRest =>
        rw [← hrp_eq]
        have ⟨hrow_le, hrow_get⟩ := row_prefix_of_subtableau hsub
        have hsubRest : IsSubtableau pRest qRest := by
          intro i j x hx
          exact hsub (i + 1) j x hx
        have hpRest : ∀ r ∈ pRest, r ≠ [] := fun r hr => hp r (List.mem_cons_of_mem rp hr)
        have hqRest : ∀ r ∈ qRest, r ≠ [] := fun r hr => hq r (List.mem_cons_of_mem rq hr)
        have hrest_le : pRest.flatten.length ≤ qRest.flatten.length :=
          flatten_length_le_of_isSubtableau hsubRest hpRest
        simp only [List.flatten_cons, List.length_append] at hlen
        have hrow_eq_len : rp.length = rq.length := by omega
        have hrest_eq_len : pRest.flatten.length = qRest.flatten.length := by omega
        have hr_eq : rp = rq := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < rp.length
          · exact (hrow_get j hj).symm
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        have htl_eq : pRest = qRest := ih hsubRest hpRest hqRest hrest_eq_len
        rw [hr_eq, htl_eq]

private lemma mem_flatten_of_lookup {q : Tableau} {i j x : ℕ}
    (h : ((q[i]?).bind (fun row => row[j]?)) = some x) : x ∈ q.flatten := by
  cases hqi : q[i]? with
  | none =>
    rw [hqi] at h
    simp at h
  | some row =>
    rw [hqi] at h
    simp only [Option.bind_some] at h
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? hqi, List.mem_of_getElem? h⟩

end OMA.Proof_mo_242067_R1_H1

open OMA.S_mo_242067 OMA.Proof_mo_242067_R1_H1 in
theorem OMA.solution : OMA.R_mo_242067_R1.H1 := by
  intro n f hf w hw
  let v := blocks n w.length n
  have hv : v ∈ words n := blocks_mem_words le_rfl
  have hwv : w ++ v ∈ words n := words_append hw hv
  have hyam : rightYamanouchi (w ++ v) := rightYamanouchi_append_blocks hw
  have hsub_ext : IsSubtableau (f w).2 (rsk (w ++ v)).2 := by
    have h1 := isSubtableau_append hf hw hv
    rw [hf.2.2.2 (w ++ v) hwv hyam] at h1
    exact h1
  have hpair : f w ∈ tableauPairs n := hf.1.mapsTo hw
  have hlen_f : (f w).2.flatten.length = w.length := by
    have h1 : (f w).1.flatten.length = w.length := (hf.2.1 w hw).length_eq
    have h2 : (f w).1.map List.length = (f w).2.map List.length := hpair.2.2.1
    rw [List.length_flatten, ← h2, ← List.length_flatten, h1]
  have hsub_w : IsSubtableau (f w).2 (rsk w).2 := by
    intro i j x hx
    have hx_mem : x ∈ (f w).2.flatten := mem_flatten_of_lookup hx
    have hx_range : x ∈ List.range' 1 (f w).2.flatten.length :=
      hpair.2.2.2.2.subset hx_mem
    rw [hlen_f, List.mem_range'] at hx_range
    have hx_le : x ≤ w.length := by omega
    exact rsk_append_lookup_le w v i j x (hsub_ext i j x hx) hx_le
  have hne_f : ∀ row ∈ (f w).2, row ≠ [] := fun row hrow => (hpair.2.1.1 row hrow).1
  exact eq_of_isSubtableau_of_length_eq hsub_w hne_f (rsk_nonempty w)
    (hlen_f.trans (rsk_flatten_length w).symm)
