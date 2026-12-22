import OMAReductions.R_oeis_a371904_R1

-- Credit: @chaselario

open OMA.S_oeis_a371904

private noncomputable def lastTerm (i : ℕ) : ℕ :=
  (terms i).getLast?.getD 1

private noncomputable def choices (i : ℕ) : Set ℕ :=
  {r | 1 ≤ r ∧ r ∉ terms i ∧ IsSubstring (lastTerm i) (2 ^ r)}

private noncomputable def successor (i : ℕ) : ℕ :=
  sInf (choices i)

private theorem terms_append (i : ℕ) :
    terms (i + 1) = terms i ++ [successor i] := rfl

private theorem successor_mem (i : ℕ) : successor i ∈ terms (i + 1) := by
  rw [terms_append]
  exact List.mem_append.mpr (Or.inr (by simp))

private theorem terms_mem_mono {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) :
    x ∈ terms j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    simpa only [he] using hx
  | succ j ih =>
    by_cases hs : i ≤ j
    · rw [terms_append]
      exact List.mem_append.mpr (Or.inl (ih hs))
    · have he : i = j + 1 := by omega
      simpa only [he] using hx

private theorem exists_lastTerm (n x : ℕ) (hx : x ∈ terms n) :
    ∃ i ≤ n, lastTerm i = x := by
  induction n with
  | zero =>
    have he : x = 1 := by simpa [terms] using hx
    exact ⟨0, le_rfl, by simp [lastTerm, terms, he]⟩
  | succ n ih =>
    rw [terms_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, he⟩ := ih hx
      exact ⟨i, Nat.le_succ_of_le hi, he⟩
    · have he : x = successor n := by simpa using hx
      exact ⟨n + 1, le_rfl, by simp [lastTerm, terms_append, List.getLast?_append, he]⟩

theorem OMA.solution : OMA.R_oeis_a371904_R1.H2 := by
  classical
  intro m n hm hmiss T hT
  have hloc : ∀ x : ↥T, ∃ i ≤ n, lastTerm i = x.val := by
    intro x
    exact exists_lastTerm n x.val (hT x.val x.property).2.2
  choose idx hidx hlast using hloc
  have hc (x : ↥T) : m ∈ choices (idx x) := by
    change 1 ≤ m ∧ m ∉ terms (idx x) ∧ IsSubstring (lastTerm (idx x)) (2 ^ m)
    refine ⟨hm, ?_, ?_⟩
    · intro hx
      exact hmiss (terms_mem_mono (Nat.le_succ_of_le (hidx x)) hx)
    · rw [hlast x]
      exact (hT x.val x.property).2.1
  have hs (x : ↥T) : successor (idx x) ∈ choices (idx x) :=
    Nat.sInf_mem ⟨m, hc x⟩
  have small (x : ↥T) : successor (idx x) < m := by
    have hle : successor (idx x) ≤ m := Nat.sInf_le (hc x)
    have hne : successor (idx x) ≠ m := by
      intro he
      have hmem := terms_mem_mono (Nat.succ_le_succ (hidx x)) (successor_mem (idx x))
      exact hmiss (he ▸ hmem)
    exact lt_of_le_of_ne hle hne
  let f : ↥T → ↥(Finset.Ico 1 m) := fun x =>
    ⟨successor (idx x), Finset.mem_Ico.mpr ⟨(hs x).1, small x⟩⟩
  have hnot (x y : ↥T) (hlt : idx x < idx y)
      (he : successor (idx x) = successor (idx y)) : False := by
    have hmem := terms_mem_mono (Nat.succ_le_of_lt hlt) (successor_mem (idx x))
    exact (hs y).2.1 (he ▸ hmem)
  have inj : Function.Injective f := by
    intro x y hxy
    have he : successor (idx x) = successor (idx y) := congrArg Subtype.val hxy
    have hi : idx x = idx y := by
      rcases lt_trichotomy (idx x) (idx y) with h | h | h
      · exact (hnot x y h he).elim
      · exact h
      · exact (hnot y x h he.symm).elim
    apply Subtype.ext
    calc
      x.val = lastTerm (idx x) := (hlast x).symm
      _ = lastTerm (idx y) := congrArg lastTerm hi
      _ = y.val := hlast y
  have hcard := Finset.card_le_card_of_injective (f := f) inj
  rw [Nat.card_Ico] at hcard
  omega
