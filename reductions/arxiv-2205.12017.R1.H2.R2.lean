import OMAReductions.R_arxiv_2205_12017_R1
import Mathlib

namespace OMA.R_arxiv_2205_12017_R1_H2_R2

open OMA.S_arxiv_2205_12017

lemma seq_cast {G : Type} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
    (h : A = B) (hA : OMA.S_arxiv_2205_12017.Sequenceable A) : OMA.S_arxiv_2205_12017.Sequenceable B := by rwa [← h]

lemma four_list {G : Type} [AddCommGroup G] (a b c d : G)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0)
    (habc : a + b + c ≠ 0) (hbcd : b + c + d ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ [a, b, c, d].length →
      ([a, b, c, d].take i).sum = ([a, b, c, d].take j).sum →
      i = 0 ∧ j = [a, b, c, d].length := by
  intro i j _ hj hs
  simp only [List.length_cons, List.length_nil] at hj ⊢
  interval_cases j <;> interval_cases i <;> simp at hs ⊢
  · exact ha hs.symm
  · exact hab hs.symm
  · exact hb hs
  · exact habc (by simpa [add_assoc] using hs.symm)
  · exact hbc hs
  · exact hc hs
  · exact hbcd (by simpa [add_assoc] using hs)
  · exact hcd (by simpa [add_assoc] using hs)
  · exact hd hs

lemma four_seq {G : Type} [AddCommGroup G] [DecidableEq G]
    (a b c d : G)
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0)
    (habc : a + b + c ≠ 0) (hbcd : b + c + d ≠ 0) :
    OMA.S_arxiv_2205_12017.Sequenceable ({a, b, c, d} : Finset G) := by
  refine ⟨[a, b, c, d], ?_, ?_, four_list a b c d ha hb hc hd hab hbc hcd habc hbcd⟩
  · simp [hab', hac', had', hbc', hbd', hcd']
  · ext x; simp

lemma sum_rot {G : Type} [AddCommGroup G] (x y z : G) : x + (y + z) = y + x + z := by
  abel

lemma same_set4 {G : Type} [DecidableEq G] (a b c d : G) :
    ({a, b, d, c} : Finset G) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma eq_of_rest {G : Type} [AddCommGroup G] {a d s : G}
    (h1 : a + s = 0) (h2 : d + s = 0) : a = d := by
  have h : s + a = s + d := by
    calc
      s + a = a + s := by abel
      _ = 0 := h1
      _ = d + s := h2.symm
      _ = s + d := by abel
  exact add_left_cancel h

lemma as_left {G : Type} [AddCommGroup G] (x y z : G) (h : x + y + z = 0) : x + (y + z) = 0 := by
  simpa [add_assoc] using h

lemma triple_swap {G : Type} [AddCommGroup G] {a b c d : G}
    (h1 : a + b + c = 0) (h2 : a + b + d = 0) : c = d := by
  apply add_left_cancel (a := a + b)
  simpa [add_assoc] using h1.trans h2.symm

/-- Four nonzero group elements, none the inverse of another. -/
lemma card_four_no_inverse {G : Type} [AddCommGroup G] [DecidableEq G]
    (a b c d : G)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hno : ∀ {x y : G}, x ≠ y →
      (x = a ∨ x = b ∨ x = c ∨ x = d) → (y = a ∨ y = b ∨ y = c ∨ y = d) → x + y ≠ 0) :
    OMA.S_arxiv_2205_12017.Sequenceable ({a, b, c, d} : Finset G) := by
  have hab0 : a + b ≠ 0 := hno hab (by simp) (by simp)
  have hac0 : a + c ≠ 0 := hno hac (by simp) (by simp)
  have had0 : a + d ≠ 0 := hno had (by simp) (by simp)
  have hbc0 : b + c ≠ 0 := hno hbc (by simp) (by simp)
  have hbd0 : b + d ≠ 0 := hno hbd (by simp) (by simp)
  have hcd0 : c + d ≠ 0 := hno hcd (by simp) (by simp)
  by_cases h1 : a + b + c = 0
  · have habd : a + b + d ≠ 0 := fun h => hcd (triple_swap h1 h)
    have hbdc : b + d + c ≠ 0 := by
      intro h
      apply had
      exact eq_of_rest (as_left a b c h1) (by
        have : d + (b + c) = b + d + c := by abel
        rw [this]; exact h)
    have hdc0 : d + c ≠ 0 := hno hcd.symm (by simp) (by simp)
    exact seq_cast (by ext x; grind) <|
      four_seq a b d c hab had hac hbd hbc hcd.symm ha hb hd hc hab0 hbd0 hdc0 habd hbdc
  · by_cases h2 : a + b + d = 0
    · have habc : a + b + c ≠ 0 := fun h => hcd (triple_swap h h2)
      have hbcd : b + c + d ≠ 0 := by
        intro h
        apply hac
        exact eq_of_rest (as_left a b d h2) (by
          have : c + (b + d) = b + c + d := by abel
          rw [this]; exact h)
      exact four_seq a b c d hab hac had hbc hbd hcd ha hb hc hd hab0 hbc0 hcd0 habc hbcd
    · by_cases h3 : a + c + d = 0
      · have hcb0 : c + b ≠ 0 := hno hbc.symm (by simp) (by simp)
        have hbd0' : b + d ≠ 0 := hbd0
        have hacb : a + c + b ≠ 0 := by
          intro h
          apply hbd
          exact eq_of_rest
            (by
              have : b + (a + c) = a + c + b := by abel
              rw [this]; exact h)
            (by
              have : d + (a + c) = a + c + d := by abel
              rw [this]; exact h3)
        have hcbd : c + b + d ≠ 0 := by
          intro h
          apply hab
          exact eq_of_rest (as_left a c d h3) (by
            have : b + (c + d) = c + b + d := by abel
            rw [this]; exact h)
        exact seq_cast (by ext x; grind) <|
          four_seq a c b d hac hab had hbc.symm hcd hbd ha hc hb hd hac0 hcb0 hbd0' hacb hcbd
      · by_cases h4 : b + c + d = 0
        · have hca0 : c + a ≠ 0 := hno hac.symm (by simp) (by simp)
          have hbca : b + c + a ≠ 0 := by
            intro h
            apply had
            exact eq_of_rest
              (by
                have : a + (b + c) = b + c + a := by abel
                rw [this]; exact h)
              (by
                have : d + (b + c) = b + c + d := by abel
                rw [this]; exact h4)
          have hcad : c + a + d ≠ 0 := by
            intro h
            apply hab
            exact eq_of_rest (s := c + d)
              (show a + (c + d) = 0 from by
                have : a + (c + d) = c + a + d := by abel
                rw [this]; exact h)
              (show b + (c + d) = 0 from by
                have : b + (c + d) = b + c + d := by abel
                rw [this]; exact h4)
          exact seq_cast (by ext x; grind) <|
            four_seq b c a d hbc hab.symm hbd hac.symm hcd had hb hc ha hd hbc0 hca0 had0 hbca hcad
        · exact four_seq a b c d hab hac had hbc hbd hcd ha hb hc hd hab0 hbc0 hcd0 h1 h4

lemma two_pairs {G : Type} [AddCommGroup G] [DecidableEq G]
    (a b c d : G) (hab0 : a + b = 0) (_hcd0 : c + d = 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    OMA.S_arxiv_2205_12017.Sequenceable ({a, b, c, d} : Finset G) := by
  have hac0 : a + c ≠ 0 := fun h => hbc (by grind)
  have hcb0 : c + b ≠ 0 := fun h => hac (by grind)
  have hbd0 : b + d ≠ 0 := fun h => had (by grind)
  have hacb : a + c + b ≠ 0 := fun h => hc (by grind)
  have hcbd : c + b + d ≠ 0 := fun h => ha (by grind)
  exact seq_cast (by ext x; grind) <|
    four_seq a c b d hac hab had hbc.symm hcd hbd ha hc hb hd hac0 hcb0 hbd0 hacb hcbd

lemma one_pair {G : Type} [AddCommGroup G] [DecidableEq G]
    (a b c d : G) (hab0 : a + b = 0) (_hcd0 : c + d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    OMA.S_arxiv_2205_12017.Sequenceable ({a, b, c, d} : Finset G) := by
  have hac0 : a + c ≠ 0 := fun h => hbc (by grind)
  have hcb0 : c + b ≠ 0 := fun h => hac (by grind)
  have hbd0 : b + d ≠ 0 := fun h => had (by grind)
  have hcab : c + a + b ≠ 0 := by
    intro h
    have : c = 0 := by grind
    exact hc this
  by_cases hsum : c + d = a
  · have hda0 : d + a ≠ 0 := fun h => hbc (by grind)
    have hdb0 : d + b ≠ 0 := fun h => hc (by grind)
    have hcad : c + a + d ≠ 0 := fun h => hab (by grind)
    have hadb' : a + d + b ≠ 0 := fun h => hac (by grind)
    exact seq_cast (by ext x; grind) <|
      four_seq c a d b hac.symm hcd hbc.symm had hab hbd.symm hc ha hd hb
        (by simpa [add_comm] using hac0) (by simpa [add_comm] using hda0) hdb0 hcad hadb'
  · have hcbd : c + b + d ≠ 0 := fun h => hsum (by grind)
    exact seq_cast (by ext x; grind) <|
      four_seq a c b d hac hab had hbc.symm hcd hbd ha hc hb hd hac0 hcb0 hbd0
        (fun h => hcab (by grind)) hcbd

lemma card_four {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (h0 : (0 : G) ∉ A) (hcard : A.card = 4) : OMA.S_arxiv_2205_12017.Sequenceable A := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hcard
  have ha : a ≠ 0 := fun h => h0 (by simp [h])
  have hb : b ≠ 0 := fun h => h0 (by simp [h])
  have hc : c ≠ 0 := fun h => h0 (by simp [h])
  have hd : d ≠ 0 := fun h => h0 (by simp [h])
  classical
  by_cases hab0 : a + b = 0
  · by_cases hcd0 : c + d = 0
    · exact two_pairs a b c d hab0 hcd0 hab hac had hbc hbd hcd ha hb hc hd
    · exact one_pair a b c d hab0 hcd0 hab hac had hbc hbd hcd ha hb hc hd
  · by_cases hac0 : a + c = 0
    · by_cases hbd0 : b + d = 0
      · exact seq_cast (by ext x; grind) <|
          two_pairs a c b d hac0 hbd0 hac hab had hbc.symm hcd hbd ha hc hb hd
      · exact seq_cast (by ext x; grind) <|
          one_pair a c b d hac0 hbd0 hac hab had hbc.symm hcd hbd ha hc hb hd
    · by_cases had0 : a + d = 0
      · by_cases hbc0 : b + c = 0
        · exact seq_cast (by ext x; grind) <|
            two_pairs a d b c had0 hbc0 had hab hac hbd.symm hcd.symm hbc ha hd hb hc
        · exact seq_cast (by ext x; grind) <|
            one_pair a d b c had0 hbc0 had hab hac hbd.symm hcd.symm hbc ha hd hb hc
      · by_cases hbc0 : b + c = 0
        · by_cases had0' : a + d = 0
          · exact (had0 had0').elim
          · exact seq_cast (by ext x; grind) <|
              one_pair b c a d hbc0 had0 hbc hab.symm hbd hac.symm hcd had hb hc ha hd
        · by_cases hbd0 : b + d = 0
          · exact seq_cast (by ext x; grind) <|
              one_pair b d a c hbd0 hac0 hbd hab.symm hbc had.symm hcd.symm hac hb hd ha hc
          · by_cases hcd0 : c + d = 0
            · exact seq_cast (by ext x; grind) <|
                one_pair c d a b hcd0 hab0 hcd hac.symm hbc.symm had.symm hbd.symm hab hc hd ha hb
            · exact card_four_no_inverse a b c d hab hac had hbc hbd hcd ha hb hc hd <| by
                intro x y hxy hx hy hsum
                rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
                · exact hxy rfl
                · exact hab0 hsum
                · exact hac0 hsum
                · exact had0 hsum
                · exact hab0 (by grind)
                · exact hxy rfl
                · exact hbc0 hsum
                · exact hbd0 hsum
                · exact hac0 (by grind)
                · exact hbc0 (by grind)
                · exact hxy rfl
                · exact hcd0 hsum
                · exact had0 (by grind)
                · exact hbd0 (by grind)
                · exact hcd0 (by grind)
                · exact hxy rfl


def H1 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  A.card = 5 → OMA.S_arxiv_2205_12017.Sequenceable A

def H2 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  6 ≤ A.card → A.card ≤ 9 → OMA.S_arxiv_2205_12017.Sequenceable A

theorem main : H1 → H2 → OMA.R_arxiv_2205_12017_R1.H2 := by
  intro h5 hrest G _ _ A h0 hlo hhi
  interval_cases hcard : A.card
  · exact card_four A h0 hcard
  · exact h5 G A h0 hcard
  · exact hrest G A h0 (by omega) (by omega)
  · exact hrest G A h0 (by omega) (by omega)
  · exact hrest G A h0 (by omega) (by omega)
  · exact hrest G A h0 (by omega) (by omega)

end OMA.R_arxiv_2205_12017_R1_H2_R2
