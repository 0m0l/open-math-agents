import OMAStatements.S_mo_214591

-- Classifies the game for every topology on a three-point set: a computable copy of the game is
-- checked by kernel evaluation over every family of subsets closed under union and intersection.
-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_214591 Finset

/-- A computable copy of `MoverWins` with a move budget `k`. -/
def fw : ℕ → Finset (Finset (Fin 3)) → Bool
  | 0, _ => false
  | k + 1, A => decide (∃ U ∈ A, fw k (after A U) = false)

lemma ac {A : Finset (Finset (Fin 3))} {U : Finset (Fin 3)} (h : U ∈ A) :
    (after A U).card < A.card :=
  card_lt_card (filter_ssubset.mpr ⟨U, h, by simp⟩)

lemma mw : ∀ k (A : Finset (Finset (Fin 3))), A.card ≤ k →
    (MoverWins A ↔ fw k A = true) := by
  intro k
  induction k with
  | zero =>
    intro A hA
    have h0 : A = ∅ := card_eq_zero.mp (Nat.le_zero.mp hA)
    subst h0
    rw [MoverWins]
    simp [fw]
  | succ k ih =>
    intro A hA
    rw [MoverWins]
    simp only [fw, decide_eq_true_eq]
    constructor
    · rintro ⟨U, hU, h⟩
      refine ⟨U, hU, ?_⟩
      have e := ih (after A U) (by have := ac hU; omega)
      rw [e] at h
      simpa using h
    · rintro ⟨U, hU, h⟩
      refine ⟨U, hU, ?_⟩
      rw [ih (after A U) (by have := ac hU; omega)]
      simp [h]

/-- The open sets of `t`, as a finset of finsets. -/
noncomputable def opens (t : TopologicalSpace (Fin 3)) : Finset (Finset (Fin 3)) := by
  classical
  exact univ.filter (fun U => @IsOpen (Fin 3) t (U : Set (Fin 3)))

/-- The proper nonempty members of a family. -/
def LF (F : Finset (Finset (Fin 3))) : Finset (Finset (Fin 3)) :=
  F.filter (fun U => U.Nonempty ∧ U ≠ univ)

theorem core : ∀ F : Finset (Finset (Fin 3)), ∅ ∈ F → univ ∈ F →
    (∀ U ∈ F, ∀ V ∈ F, U ∪ V ∈ F ∧ U ∩ V ∈ F) → (LF F).Nonempty →
    (fw 8 (LF F) = false ↔ ∃ U ∈ F, U.Nonempty ∧ U ≠ univ ∧ Uᶜ ∈ F) := by
  decide +kernel

lemma mo (t : TopologicalSpace (Fin 3)) (U : Finset (Fin 3)) :
    U ∈ opens t ↔ @IsOpen (Fin 3) t (U : Set (Fin 3)) := by
  classical
  simp [opens]

lemma le (t : TopologicalSpace (Fin 3)) : legal t = LF (opens t) := by
  classical
  ext U
  simp only [legal, LF, mem_filter, mem_univ, true_and, mo]
  tauto

lemma ci (t : TopologicalSpace (Fin 3)) : @ConnectedSpace (Fin 3) t ↔
    ¬ ∃ U ∈ opens t, U.Nonempty ∧ U ≠ univ ∧ Uᶜ ∈ opens t := by
  let _ : TopologicalSpace (Fin 3) := t
  rw [connectedSpace_iff_clopen]
  simp only [mo]
  constructor
  · rintro ⟨_, h⟩ ⟨U, hU, hne, hnu, hc⟩
    have hcl : IsClopen (U : Set (Fin 3)) := by
      refine ⟨?_, hU⟩
      rw [← isOpen_compl_iff]
      simpa using hc
    rcases h _ hcl with h1 | h1
    · exact hne.ne_empty (by exact_mod_cast h1)
    · exact hnu (by exact_mod_cast h1)
  · intro h
    refine ⟨⟨0⟩, fun s hs => ?_⟩
    classical
    by_contra hcon
    rw [not_or] at hcon
    apply h
    refine ⟨s.toFinset, by simpa using hs.2, ?_, ?_, ?_⟩
    · simpa [Set.nonempty_iff_ne_empty] using hcon.1
    · intro he
      apply hcon.2
      have := congrArg (fun W : Finset (Fin 3) => (W : Set (Fin 3))) he
      simpa using this
    · have h2 : IsOpen (s : Set (Fin 3))ᶜ := isOpen_compl_iff.mpr hs.1
      simpa using h2

theorem OMA.solution : type_of% @OMA.S_mo_214591.main := by
  intro t hne
  have hcard : (legal t).card ≤ 8 := by
    have := card_le_univ (legal t)
    simpa [Fintype.card_finset] using this
  have hF := core (opens t) ?_ ?_ ?_ (by rwa [← le])
  · rw [mw 8 (legal t) hcard, ci, not_not, le]
    simpa using hF
  · rw [mo]
    simp
  · rw [mo]
    simp
  · intro U hU V hV
    rw [mo] at hU hV
    rw [mo, mo]
    let _ : TopologicalSpace (Fin 3) := t
    constructor
    · simpa using hU.union hV
    · simpa using hU.inter hV

