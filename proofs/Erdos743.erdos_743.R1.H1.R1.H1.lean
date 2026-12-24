import OMAReductions.R_Erdos743_erdos_743_R1_H1_R1

/-!
# Packing Stars and Paths into Complete Graphs

This file proves the Gyarfas-Lehel / Zaks-Liu tree packing theorem for families
whose members are each either a star or a path: any collection of trees `T_2, ..., T_n`
on `2, ..., n` vertices, where each `T_k` is either a star or a path, packs edge-disjointly
into `K_n`.

The construction uses a two-corner staircase state machine running downward from `m = n`
to `m = 2`, maintaining either a single contiguous interval of vertices (`unsplit`) or two
anti-diagonal triangular regions (`split`) that alternate which side is active at each step.
-/

namespace Erdos743StarsPaths

private inductive St where
  | unsplit (L R : ℕ)
  | split (L sA R sB : ℕ)

private def Valid (n m : ℕ) : St → Prop
  | .unsplit L R => 2 ≤ m ∧ R < n ∧ R + 1 = L + m
  | .split L sA R sB =>
      2 ≤ m ∧ R < n ∧ sA < sB ∧
        ((sA = 2 * L + (m - 1) ∧ 2 * R = sB + (m - 2)) ∨
          (2 * R = sB + (m - 1) ∧ sA = 2 * L + (m - 2)))

private def avail (st : St) (u v : ℕ) : Prop :=
  let i := min u v
  let j := max u v
  i < j ∧
    match st with
    | .unsplit L R => L ≤ i ∧ j ≤ R
    | .split L sA R sB => (L ≤ i ∧ i + j ≤ sA) ∨ (j ≤ R ∧ sB ≤ i + j)

private theorem avail_symm {st : St} {u v : ℕ} (h : avail st u v) : avail st v u := by
  simpa only [avail, min_comm, max_comm] using h

private def canonAdj (b : Bool) (r1 r2 : ℕ) : Prop :=
  if b then r1 ≠ r2 ∧ (r1 = 0 ∨ r2 = 0)
  else r1 + 1 = r2 ∨ r2 + 1 = r1

private def embedVal (st : St) (m : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  match st with
  | .unsplit L R =>
      if b then L + r
      else if r % 2 = 0 then L + r / 2 else R - r / 2
  | .split L sA R _sB =>
      if sA = 2 * L + (m - 1) then
        if b then L + r
        else if r % 2 = 0 then (L + m - 1) - r / 2 else L + r / 2
      else
        if b then R - r
        else if r % 2 = 0 then (R - (m - 1)) + r / 2 else R - r / 2

private def step (st : St) (m : ℕ) (b : Bool) : St :=
  match st with
  | .unsplit L R =>
      if b then .unsplit (L + 1) R
      else .split L (L + R - 1) R (L + R + 2)
  | .split L sA R sB =>
      if sA = 2 * L + (m - 1) then
        if b then .split (L + 1) sA R sB
        else .split L (sA - 2) R sB
      else
        if b then .split L sA (R - 1) sB
        else .split L sA R (sB + 2)

private theorem embedVal_lt {n m : ℕ} {st : St} {b : Bool} {r : ℕ}
    (h : Valid n m st) (hr : r < m) : embedVal st m b r < n := by
  cases st with
  | unsplit L R =>
    simp only [Valid] at h
    cases b <;> simp only [embedVal, Bool.false_eq_true, ↓reduceIte]
    · split_ifs <;> omega
    · omega
  | split L sA R sB =>
    simp only [Valid] at h
    rcases h with ⟨hm, hR, hAB, hcase | hcase⟩
    · have hcond : sA = 2 * L + (m - 1) := hcase.1
      cases b <;> simp only [embedVal, hcond, ↓reduceIte, Bool.false_eq_true]
      · split_ifs <;> omega
      · omega
    · have hcond : ¬ (sA = 2 * L + (m - 1)) := by omega
      cases b <;> simp only [embedVal, hcond, ↓reduceIte, Bool.false_eq_true]
      · split_ifs <;> omega
      · omega

private theorem embedVal_inj {n m : ℕ} {st : St} {b : Bool} {r1 r2 : ℕ}
    (h : Valid n m st) (hr1 : r1 < m) (hr2 : r2 < m)
    (heq : embedVal st m b r1 = embedVal st m b r2) : r1 = r2 := by
  cases st with
  | unsplit L R =>
    simp only [Valid] at h
    cases b <;> simp only [embedVal, Bool.false_eq_true, ↓reduceIte] at heq
    · split_ifs at heq <;> omega
    · omega
  | split L sA R sB =>
    simp only [Valid] at h
    rcases h with ⟨hm, hR, hAB, hcase | hcase⟩
    · have hcond : sA = 2 * L + (m - 1) := hcase.1
      cases b <;> simp only [embedVal, hcond, ↓reduceIte, Bool.false_eq_true] at heq
      · split_ifs at heq <;> omega
      · omega
    · have hcond : ¬ (sA = 2 * L + (m - 1)) := by omega
      cases b <;> simp only [embedVal, hcond, ↓reduceIte, Bool.false_eq_true] at heq
      · split_ifs at heq <;> omega
      · omega

private theorem embedVal_avail {n m : ℕ} {st : St} {b : Bool} {r1 r2 : ℕ}
    (h : Valid n m st) (hr1 : r1 < m) (hr2 : r2 < m) (hadj : canonAdj b r1 r2) :
    avail st (embedVal st m b r1) (embedVal st m b r2) := by
  cases st with
  | unsplit L R =>
    simp only [Valid] at h
    cases b
    · simp only [canonAdj, Bool.false_eq_true, ↓reduceIte] at hadj
      simp only [avail, embedVal, Bool.false_eq_true, ↓reduceIte, min_def, max_def]
      rcases hadj with hstep | hstep <;> split_ifs <;> omega
    · simp only [canonAdj, ↓reduceIte] at hadj
      simp only [avail, embedVal, ↓reduceIte, min_def, max_def]
      rcases hadj.2 with rfl | rfl <;> split_ifs <;> omega
  | split L sA R sB =>
    simp only [Valid] at h
    rcases h with ⟨hm, hR, hAB, hcase | hcase⟩
    · have hcond : sA = 2 * L + (m - 1) := hcase.1
      cases b
      · simp only [canonAdj, Bool.false_eq_true, ↓reduceIte] at hadj
        simp only [avail, embedVal, hcond, ↓reduceIte, Bool.false_eq_true, min_def, max_def]
        rcases hadj with hstep | hstep <;> split_ifs <;> omega
      · simp only [canonAdj, ↓reduceIte] at hadj
        simp only [avail, embedVal, hcond, ↓reduceIte, min_def, max_def]
        rcases hadj.2 with rfl | rfl <;> split_ifs <;> omega
    · have hcond : ¬ (sA = 2 * L + (m - 1)) := by omega
      cases b
      · simp only [canonAdj, Bool.false_eq_true, ↓reduceIte] at hadj
        simp only [avail, embedVal, hcond, ↓reduceIte, Bool.false_eq_true, min_def, max_def]
        rcases hadj with hstep | hstep <;> split_ifs <;> omega
      · simp only [canonAdj, ↓reduceIte] at hadj
        simp only [avail, embedVal, hcond, ↓reduceIte, min_def, max_def]
        rcases hadj.2 with rfl | rfl <;> split_ifs <;> omega

private theorem embedVal_disjoint {n m : ℕ} {st : St} {b : Bool} {r1 r2 : ℕ}
    (h : Valid n m st) (hm3 : 3 ≤ m) (hr1 : r1 < m) (hr2 : r2 < m) (hadj : canonAdj b r1 r2) :
    ¬ avail (step st m b) (embedVal st m b r1) (embedVal st m b r2) := by
  cases st with
  | unsplit L R =>
    simp only [Valid] at h
    cases b
    · simp only [canonAdj, Bool.false_eq_true, ↓reduceIte] at hadj
      simp only [avail, step, embedVal, Bool.false_eq_true, ↓reduceIte, min_def, max_def]
      rcases hadj with hstep | hstep <;> split_ifs <;> omega
    · simp only [canonAdj, ↓reduceIte] at hadj
      simp only [avail, step, embedVal, ↓reduceIte, min_def, max_def]
      rcases hadj.2 with rfl | rfl <;> split_ifs <;> omega
  | split L sA R sB =>
    simp only [Valid] at h
    rcases h with ⟨hm, hR, hAB, hcase | hcase⟩
    · have hcond : sA = 2 * L + (m - 1) := hcase.1
      cases b
      · simp only [canonAdj, Bool.false_eq_true, ↓reduceIte] at hadj
        simp only [avail, step, embedVal, hcond, ↓reduceIte, Bool.false_eq_true, min_def, max_def]
        rcases hadj with hstep | hstep <;> split_ifs <;> omega
      · simp only [canonAdj, ↓reduceIte] at hadj
        simp only [avail, step, embedVal, hcond, ↓reduceIte, min_def, max_def]
        rcases hadj.2 with rfl | rfl <;> split_ifs <;> omega
    · have hcond : ¬ (sA = 2 * L + (m - 1)) := by omega
      cases b
      · simp only [canonAdj, Bool.false_eq_true, ↓reduceIte] at hadj
        simp only [avail, step, embedVal, hcond, ↓reduceIte, Bool.false_eq_true, min_def, max_def]
        rcases hadj with hstep | hstep <;> split_ifs <;> omega
      · simp only [canonAdj, ↓reduceIte] at hadj
        simp only [avail, step, embedVal, hcond, ↓reduceIte, min_def, max_def]
        rcases hadj.2 with rfl | rfl <;> split_ifs <;> omega

private theorem step_valid {n m : ℕ} {st : St} {b : Bool}
    (h : Valid n m st) (hm3 : 3 ≤ m) : Valid n (m - 1) (step st m b) := by
  cases st with
  | unsplit L R =>
    simp only [Valid] at h
    cases b <;> simp only [step, Valid, Bool.false_eq_true, ↓reduceIte] <;> omega
  | split L sA R sB =>
    simp only [Valid] at h
    rcases h with ⟨hm, hR, hAB, hcase | hcase⟩
    · have hcond : sA = 2 * L + (m - 1) := hcase.1
      cases b <;> simp only [step, Valid, hcond, ↓reduceIte, Bool.false_eq_true] <;> omega
    · have hcond : ¬ (sA = 2 * L + (m - 1)) := by omega
      cases b <;> simp only [step, Valid, hcond, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem step_avail {n m : ℕ} {st : St} {b : Bool} {u v : ℕ}
    (h : Valid n m st) (hm3 : 3 ≤ m) (ha : avail (step st m b) u v) : avail st u v := by
  cases st with
  | unsplit L R =>
    simp only [Valid] at h
    cases b <;> simp only [avail, step, Bool.false_eq_true, ↓reduceIte] at ha ⊢ <;> omega
  | split L sA R sB =>
    simp only [Valid] at h
    rcases h with ⟨hm, hR, hAB, hcase | hcase⟩
    · have hcond : sA = 2 * L + (m - 1) := hcase.1
      cases b <;> simp only [avail, step, hcond, ↓reduceIte, Bool.false_eq_true] at ha ⊢ <;> omega
    · have hcond : ¬ (sA = 2 * L + (m - 1)) := by omega
      cases b <;> simp only [avail, step, hcond, ↓reduceIte, Bool.false_eq_true] at ha ⊢ <;> omega

private def stateAt (n : ℕ) (isStar : ℕ → Bool) : ℕ → St
  | 0 => .unsplit 0 (n - 1)
  | d + 1 => step (stateAt n isStar d) (n - d) (isStar (n - d))

private theorem stateAt_valid {n : ℕ} (isStar : ℕ → Bool) {d : ℕ} (hd : d + 2 ≤ n) :
    Valid n (n - d) (stateAt n isStar d) := by
  induction d with
  | zero =>
    simp only [stateAt, Valid, Nat.sub_zero]
    omega
  | succ d ih =>
    have hd' : d + 2 ≤ n := by omega
    have hval := ih hd'
    have hm3 : 3 ≤ n - d := by omega
    have hst := step_valid (b := isStar (n - d)) hval hm3
    have hsub : n - d - 1 = n - (d + 1) := by omega
    rw [hsub] at hst
    exact hst

private theorem stateAt_avail_mono {n : ℕ} (isStar : ℕ → Bool) {d1 d2 u v : ℕ}
    (hle : d1 ≤ d2) (hd2 : d2 + 2 ≤ n)
    (ha : avail (stateAt n isStar d2) u v) :
    avail (stateAt n isStar d1) u v := by
  induction d2 with
  | zero =>
    have h0 : d1 = 0 := by omega
    subst h0
    exact ha
  | succ d2 ih =>
    by_cases heq : d1 = d2 + 1
    · subst heq
      exact ha
    · have hle' : d1 ≤ d2 := by omega
      have hd' : d2 + 2 ≤ n := by omega
      have hval := stateAt_valid isStar hd'
      have hm3 : 3 ≤ n - d2 := by omega
      have ha' : avail (stateAt n isStar d2) u v := step_avail hval hm3 ha
      exact ih hle' hd' ha'

private def packVal (n : ℕ) (isStar : ℕ → Bool) (k r : ℕ) : ℕ :=
  embedVal (stateAt n isStar (n - k)) k (isStar k) r

private theorem stateAt_valid_k {n k : ℕ} (isStar : ℕ → Bool) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Valid n k (stateAt n isStar (n - k)) := by
  have hd : n - k + 2 ≤ n := by omega
  have hval := stateAt_valid isStar hd
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at hval
  exact hval

private theorem packVal_lt {n k r : ℕ} (isStar : ℕ → Bool)
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hr : r < k) :
    packVal n isStar k r < n :=
  embedVal_lt (stateAt_valid_k isStar hk2 hkn) hr

private theorem packVal_inj {n k r1 r2 : ℕ} (isStar : ℕ → Bool)
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hr1 : r1 < k) (hr2 : r2 < k)
    (heq : packVal n isStar k r1 = packVal n isStar k r2) : r1 = r2 :=
  embedVal_inj (stateAt_valid_k isStar hk2 hkn) hr1 hr2 heq

private theorem packVal_edge_disjoint {n k l r1 r2 s1 s2 : ℕ} (isStar : ℕ → Bool)
    (hk2 : 2 ≤ k) (hkl : k < l) (hln : l ≤ n)
    (hr1 : r1 < k) (hr2 : r2 < k) (hs1 : s1 < l) (hs2 : s2 < l)
    (hadjK : canonAdj (isStar k) r1 r2) (hadjL : canonAdj (isStar l) s1 s2)
    (hpair : (packVal n isStar k r1 = packVal n isStar l s1 ∧
              packVal n isStar k r2 = packVal n isStar l s2) ∨
             (packVal n isStar k r1 = packVal n isStar l s2 ∧
              packVal n isStar k r2 = packVal n isStar l s1)) :
    False := by
  have hkn : k ≤ n := by omega
  have hl2 : 2 ≤ l := by omega
  have hl3 : 3 ≤ l := by omega
  have hvalK := stateAt_valid_k isStar hk2 hkn
  have hvalL := stateAt_valid_k isStar hl2 hln
  have haK : avail (stateAt n isStar (n - k)) (packVal n isStar k r1) (packVal n isStar k r2) :=
    embedVal_avail hvalK hr1 hr2 hadjK
  have haL1 : avail (stateAt n isStar (n - l + 1))
      (packVal n isStar k r1) (packVal n isStar k r2) :=
    stateAt_avail_mono isStar (by omega) (by omega) haK
  have hstepEq : stateAt n isStar (n - l + 1) =
      step (stateAt n isStar (n - l)) l (isStar l) := by
    have hsub : n - (n - l) = l := by omega
    simp only [stateAt, hsub]
  rw [hstepEq] at haL1
  have hnot := embedVal_disjoint hvalL hl3 hs1 hs2 hadjL
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at haL1
    exact hnot haL1
  · rw [h1, h2] at haL1
    exact hnot (avail_symm haL1)

end Erdos743StarsPaths

theorem OMA.solution : OMA.R_Erdos743_erdos_743_R1_H1_R1.H1 := by
  intro n T hT
  classical
  let isStar : ℕ → Bool := fun k => decide (∃ c : Fin k, T k = SimpleGraph.starGraph c)
  have hσ_exists :
      ∀ k : Set.Icc 2 n,
        ∃ σ : Fin k.1 ≃ Fin k.1,
          ∀ u v : Fin k.1,
            (T k.1).Adj u v ↔ Erdos743StarsPaths.canonAdj (isStar k.1) (σ u).val (σ v).val := by
    intro k
    have hk2 : 2 ≤ k.1 := k.2.1
    by_cases hstar : ∃ c : Fin k.1, T k.1 = SimpleGraph.starGraph c
    · rcases hstar with ⟨c, hc⟩
      have hflag : isStar k.1 = true := by
        simp only [isStar, decide_eq_true_eq]
        exact ⟨c, hc⟩
      let z : Fin k.1 := ⟨0, by omega⟩
      refine ⟨Equiv.swap z c, ?_⟩
      intro u v
      rw [hc, SimpleGraph.starGraph_adj, hflag]
      simp only [Erdos743StarsPaths.canonAdj, ↓reduceIte]
      constructor
      · rintro ⟨huv, hu | hv⟩
        · refine ⟨?_, Or.inl ?_⟩
          · intro h
            exact huv ((Equiv.swap z c).injective (Fin.ext h))
          · rw [hu]
            simp [z]
        · refine ⟨?_, Or.inr ?_⟩
          · intro h
            exact huv ((Equiv.swap z c).injective (Fin.ext h))
          · rw [hv]
            simp [z]
      · rintro ⟨huv, hu | hv⟩
        · refine ⟨?_, Or.inl ?_⟩
          · rintro rfl
            exact huv rfl
          · have hzu : Equiv.swap z c u = z := Fin.ext hu
            have h1 := congrArg (Equiv.swap z c) hzu
            simpa using h1
        · refine ⟨?_, Or.inr ?_⟩
          · rintro rfl
            exact huv rfl
          · have hzv : Equiv.swap z c v = z := Fin.ext hv
            have h1 := congrArg (Equiv.swap z c) hzv
            simpa using h1
    · have hflag : isStar k.1 = false := by
        simp only [isStar, decide_eq_false_iff_not]
        exact hstar
      have hpath : Nonempty (T k.1 ≃g SimpleGraph.pathGraph k.1) := by
        rcases (hT k.1 k.2).2 with hs | hp
        · exact absurd hs hstar
        · exact hp
      rcases hpath with ⟨e⟩
      refine ⟨e.toEquiv, ?_⟩
      intro u v
      rw [hflag]
      simp only [Erdos743StarsPaths.canonAdj, Bool.false_eq_true, ↓reduceIte]
      rw [← e.map_rel_iff, SimpleGraph.pathGraph_adj]
      rfl
  choose σ hσ using hσ_exists
  refine ⟨fun k u =>
    ⟨Erdos743StarsPaths.packVal n isStar k.1 (σ k u).val,
      Erdos743StarsPaths.packVal_lt isStar k.2.1 k.2.2 (σ k u).isLt⟩, ?_, ?_⟩
  · intro k u v huv
    have hval : Erdos743StarsPaths.packVal n isStar k.1 (σ k u).val =
        Erdos743StarsPaths.packVal n isStar k.1 (σ k v).val := congrArg Fin.val huv
    have hσeq : (σ k u).val = (σ k v).val :=
      Erdos743StarsPaths.packVal_inj isStar k.2.1 k.2.2 (σ k u).isLt (σ k v).isLt hval
    exact (σ k).injective (Fin.ext hσeq)
  · intro k l hkl
    rw [Set.disjoint_left]
    intro e heK heL
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at heK heL
      rcases heK with ⟨_, u, v, huv, hu, hv⟩
      rcases heL with ⟨_, s, t, hst, hs, ht⟩
      have hadjK := (hσ k u v).mp huv
      have hadjL := (hσ l s t).mp hst
      have h1 : Erdos743StarsPaths.packVal n isStar k.1 (σ k u).val =
          Erdos743StarsPaths.packVal n isStar l.1 (σ l s).val :=
        congrArg Fin.val (hu.trans hs.symm)
      have h2 : Erdos743StarsPaths.packVal n isStar k.1 (σ k v).val =
          Erdos743StarsPaths.packVal n isStar l.1 (σ l t).val :=
        congrArg Fin.val (hv.trans ht.symm)
      exact Erdos743StarsPaths.packVal_edge_disjoint isStar
        k.2.1 hkl l.2.2 (σ k u).isLt (σ k v).isLt (σ l s).isLt (σ l t).isLt
        hadjK hadjL (Or.inl ⟨h1, h2⟩)
