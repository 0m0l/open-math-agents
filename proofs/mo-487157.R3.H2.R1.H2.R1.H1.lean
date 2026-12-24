import OMAReductions.R_mo_487157_R3_H2_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace Mo487157Aux
open OMA.S_mo_487157

private def coord (v : Bool) (x : Cell) : ℤ := if v then x.2 else x.1

private lemma step (v : Bool) (x y : Cell)
    (h : |x.1 - y.1| + |x.2 - y.2| = 1) : |coord v x - coord v y| ≤ 1 := by
  have hx := abs_nonneg (x.1 - y.1)
  have hy := abs_nonneg (x.2 - y.2)
  cases v <;> simp [coord] <;> omega

private lemma hit (s : Finset Cell) (v : Bool) (hs : SideConnected s)
    (a b : Cell) (ha : a ∈ s) (hb : b ∈ s) (m : ℤ)
    (hl : coord v a ≤ m) (hr : m ≤ coord v b) :
    ∃ z ∈ s, coord v z = m := by
  have walk {z : Cell} (h : Relation.ReflTransGen
      (fun x y : Cell => x ∈ s ∧ y ∈ s ∧ |x.1 - y.1| + |x.2 - y.2| = 1) a z) :
      coord v z < m ∨ ∃ w ∈ s, coord v w = m := by
    induction h with
    | refl =>
      by_cases he : coord v a = m
      · exact Or.inr ⟨a, ha, he⟩
      · exact Or.inl (by omega)
    | @tail x y _ edge ih =>
      rcases ih with hlt | hhit
      · have hbnd := (abs_le.mp (step v x y edge.2.2)).1
        by_cases he : coord v y = m
        · exact Or.inr ⟨y, edge.2.1, he⟩
        · exact Or.inl (by omega)
      · exact Or.inr hhit
  exact (walk (hs.2 a ha b hb)).resolve_left (not_lt.mpr hr)

private lemma projections (s : Finset Cell) (hs : SideConnected s)
    (q r : Cell → ℤ)
    (edge : ∀ x y : Cell, |x.1 - y.1| + |x.2 - y.2| = 1 →
      q x = q y ∨ r x = r y) :
    (s.image q).card + (s.image r).card ≤ s.card + 1 := by
  classical
  have grow : ∀ n : ℕ, ∀ t : Finset Cell, t ⊆ s → t.Nonempty →
      s.card - t.card = n → (t.image q).card + (t.image r).card ≤ t.card + 1 →
      (s.image q).card + (s.image r).card ≤ s.card + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht htne hn hbound
      by_cases heq : t = s
      · simpa [heq] using hbound
      obtain ⟨a, ha⟩ := htne
      have ha' := ht ha
      have hex : ∃ b ∈ s, b ∉ t := by
        by_contra! hh
        exact heq (Finset.Subset.antisymm ht hh)
      obtain ⟨b, hb, hbt⟩ := hex
      have cross {z : Cell} (h : Relation.ReflTransGen
          (fun x y : Cell => x ∈ s ∧ y ∈ s ∧ |x.1 - y.1| + |x.2 - y.2| = 1) a z) :
          z ∈ t ∨ ∃ x ∈ t, ∃ y ∈ s, y ∉ t ∧ |x.1 - y.1| + |x.2 - y.2| = 1 := by
        induction h with
        | refl => exact Or.inl ha
        | @tail x y _ e ih' =>
          rcases ih' with hx | hex
          · by_cases hy : y ∈ t
            · exact Or.inl hy
            · exact Or.inr ⟨x, hx, y, e.2.1, hy, e.2.2⟩
          · exact Or.inr hex
      obtain ⟨x, hx, y, hy, hyt, hxy⟩ := (cross (hs.2 a ha' b hb)).resolve_left hbt
      have hin : insert y t ⊆ s := Finset.insert_subset hy ht
      have hc : (insert y t).card = t.card + 1 := Finset.card_insert_of_notMem hyt
      have hlt : s.card - (insert y t).card < n := by
        have hle := Finset.card_le_card hin
        omega
      apply ih _ hlt (insert y t) hin (Finset.insert_nonempty ..) rfl
      rcases edge x y hxy with h | h
      · have hm : q y ∈ t.image q := Finset.mem_image.mpr ⟨x, hx, h⟩
        rw [Finset.image_insert, Finset.card_insert_of_mem hm, Finset.image_insert, hc]
        have hle := Finset.card_insert_le (r y) (t.image r)
        omega
      · have hm : r y ∈ t.image r := Finset.mem_image.mpr ⟨x, hx, h⟩
        rw [Finset.image_insert, Finset.image_insert, Finset.card_insert_of_mem hm, hc]
        have hle := Finset.card_insert_le (q y) (t.image q)
        omega
  obtain ⟨a, ha⟩ := hs.1
  exact grow (s.card - 1) {a} (Finset.singleton_subset_iff.mpr ha) (by simp)
    (by simp) (by simp)

private lemma interval_card (s : Finset Cell) (v : Bool) (hs : SideConnected s)
    (a b : Cell) (ha : a ∈ s) (hb : b ∈ s) :
    (coord v b + 1 - coord v a).toNat ≤ (s.image (coord v)).card := by
  have hsub : Finset.Ico (coord v a) (coord v b + 1) ⊆ s.image (coord v) := by
    intro m hm
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hm
    obtain ⟨z, hz, he⟩ := hit s v hs a b ha hb m hl (by omega)
    exact Finset.mem_image.mpr ⟨z, hz, he⟩
  simpa using Finset.card_le_card hsub

end Mo487157Aux

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H2_R1.H1 := by
  classical
  intro s v hc hs a ha b hb
  dsimp only
  intro hw _ c hcs e hes
  have hedge : ∀ x y : OMA.S_mo_487157.Cell,
      |x.1 - y.1| + |x.2 - y.2| = 1 →
      Mo487157Aux.coord v x = Mo487157Aux.coord v y ∨
      Mo487157Aux.coord (!v) x = Mo487157Aux.coord (!v) y := by
    intro x y h
    have he : x.1 = y.1 ∨ x.2 = y.2 := by
      by_contra! hh
      have h1 := abs_pos.mpr (sub_ne_zero.mpr hh.1)
      have h2 := abs_pos.mpr (sub_ne_zero.mpr hh.2)
      omega
    cases v <;> simpa [Mo487157Aux.coord, or_comm] using he
  have hp := Mo487157Aux.projections s hs _ _ hedge
  have hab := Mo487157Aux.interval_card s v hs a b ha hb
  have hsmall : ∀ x ∈ s, ∀ y ∈ s,
      Mo487157Aux.coord (!v) x - Mo487157Aux.coord (!v) y ≤ 2 := by
    intro x hx y hy
    have hxy := Mo487157Aux.interval_card s (!v) hs y x hy hx
    change Mo487157Aux.coord v b - Mo487157Aux.coord v a = 10 at hw
    omega
  have hce := hsmall c hcs e hes
  have hec := hsmall e hes c hcs
  have heq : ∀ x, Mo487157Aux.coord (!v) x = (if v then x.1 else x.2) := by
    intro x
    cases v <;> rfl
  rw [heq c, heq e] at hce hec
  exact abs_le.mpr ⟨by omega, by omega⟩
