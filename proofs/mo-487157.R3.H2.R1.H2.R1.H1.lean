import OMAReductions.R_mo_487157_R3_H2_R1_H2_R1

open OMA.S_mo_487157

lemma OMA.exit_step (piece T : Finset Cell) (a : Cell) (ha : a ∈ T) :
    ∀ w, Relation.ReflTransGen (fun a b : Cell =>
      a ∈ piece ∧ b ∈ piece ∧ |a.1 - b.1| + |a.2 - b.2| = 1) a w → w ∉ T →
      ∃ y ∈ T, ∃ z, z ∉ T ∧ z ∈ piece ∧ |y.1 - z.1| + |y.2 - z.2| = 1 := by
  intro w h
  induction h with
  | refl => intro h; exact absurd ha h
  | @tail b c hab hbc ih =>
    intro hc
    by_cases hb : b ∈ T
    · exact ⟨b, hb, c, hc, hbc.2.1, hbc.2.2⟩
    · exact ih hb

lemma OMA.box (piece : Finset Cell) (hconn : SideConnected piece) (a : Cell) (ha : a ∈ piece) :
    ∀ k : ℕ, k + 1 ≤ piece.card → ∃ T : Finset Cell, T ⊆ piece ∧ a ∈ T ∧ T.card = k + 1 ∧
      ∃ x0 x1 y0 y1 : ℤ, (∀ z ∈ T, x0 ≤ z.1 ∧ z.1 ≤ x1 ∧ y0 ≤ z.2 ∧ z.2 ≤ y1) ∧
        (x1 - x0) + (y1 - y0) ≤ k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{a}, by simpa using ha, by simp, by simp, a.1, a.1, a.2, a.2, ?_, by simp⟩
    intro z hz
    simp at hz
    subst hz
    simp
  | succ k ih =>
    intro hk
    obtain ⟨T, hT, haT, hcard, x0, x1, y0, y1, hbox, hper⟩ := ih (by omega)
    obtain ⟨w, hw, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T) (t := piece) (by omega)
    obtain ⟨y, hy, z, hz, hzp, hadj⟩ := OMA.exit_step piece T a haT w (hconn.2 a ha w hw) hwT
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hbox y hy
    refine ⟨insert z T, ?_, by simp [haT], by rw [Finset.card_insert_of_notMem hz, hcard], ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with h | h
      · rw [h]; exact hzp
      · exact hT h
    · refine ⟨min x0 z.1, max x1 z.1, min y0 z.2, max y1 z.2, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with h | h
        · subst h
          refine ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hbox u h
          exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _),
            le_trans (min_le_left _ _) h3, le_trans h4 (le_max_left _ _)⟩
      · push_cast
        rcases abs_cases (y.1 - z.1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rcases abs_cases (y.2 - z.2) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
          rw [e1, e2] at hadj <;> omega

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H2_R1.H1 := by
  intro piece vertical hcard hconn a ha b hb
  obtain ⟨T, hT, haT, hTc, x0, x1, y0, y1, hbox, hper⟩ := OMA.box piece hconn a ha 12 (by omega)
  have hTe : T = piece := Finset.eq_of_subset_of_card_le hT (by omega)
  subst hTe
  cases vertical
  · intro q r hw hin c hc e he
    simp only [q, r] at hw hin ⊢
    simp only [Bool.false_eq_true, if_false] at hw hin ⊢
    obtain ⟨a1, a2, a3, a4⟩ := hbox a ha
    obtain ⟨b1, b2, b3, b4⟩ := hbox b hb
    obtain ⟨c1, c2, c3, c4⟩ := hbox c hc
    obtain ⟨e1, e2, e3, e4⟩ := hbox e he
    rw [abs_le]
    constructor <;> omega
  · intro q r hw hin c hc e he
    simp only [q, r] at hw hin ⊢
    simp only [if_true] at hw hin ⊢
    obtain ⟨a1, a2, a3, a4⟩ := hbox a ha
    obtain ⟨b1, b2, b3, b4⟩ := hbox b hb
    obtain ⟨c1, c2, c3, c4⟩ := hbox c hc
    obtain ⟨e1, e2, e3, e4⟩ := hbox e he
    rw [abs_le]
    constructor <;> omega
