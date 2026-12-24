import OMAReductions.R_oeis_a146126_R2

/-!
# Proof of H2 for OEIS A146126

Establishes the core-cardinality decomposition for every `m ≥ 2`: every valid
`(m + 4) × (m + 4)` grid has core sum `≤ 3` or `= 5`, and grids with core sum `5`
are counted in closed form by `0` (`m = 2`), `65` (`m = 3`), and
`12*m^4 - 36*m^3 - 77*m^2 + 328*m - 220` (`m ≥ 4`).
-/

namespace OMA.P_oeis_a146126_R2_H2

open OMA.S_oeis_a146126




-- ### Stage 1: Binary reduction, `a 4 = 0`, `a 5 = 235`

def BlockSumsBool {n : ℕ} (k s : ℕ) (x : Fin n → Fin n → Bool) : Prop :=
  ∀ r c : Fin (n + 1), r.val + k ≤ n → c.val + k ≤ n →
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      r.val ≤ p.1.val ∧ p.1.val < r.val + k ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + k ∧ x p.1 p.2 = true)).card = s

def NeighborBool {n : ℕ} (x : Fin n → Fin n → Bool) : Prop :=
  ∀ p : Fin n × Fin n, ∃ q : Fin n × Fin n, Adj p q ∧ x q.1 q.2 = x p.1 p.2

def ValidBool (n : ℕ) : Type :=
  {x : Fin n → Fin n → Bool // BlockSumsBool (n - 2) 5 x ∧ NeighborBool x}

noncomputable instance (n : ℕ) : Fintype (ValidBool n) := by
  classical
  unfold ValidBool
  exact inferInstance

lemma cell_in_some_block {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ∃ r : ℕ, r + (n - 2) ≤ n ∧ r ≤ i.val ∧ i.val < r + (n - 2) := by
  by_cases h : i.val < n - 2
  · exact ⟨0, by omega, by omega, by omega⟩
  · exact ⟨2, by omega, by omega, by omega⟩

lemma adj_pair_in_common_block {n : ℕ} (hn : 4 ≤ n) {a b : Fin n}
    (hab : a.val + 1 = b.val ∨ b.val + 1 = a.val) :
    ∃ r : ℕ, r + (n - 2) ≤ n ∧ r ≤ a.val ∧ a.val < r + (n - 2) ∧ r ≤ b.val ∧ b.val < r + (n - 2) := by
  by_cases h0 : a.val < n - 2 ∧ b.val < n - 2
  · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h1 : 1 ≤ a.val ∧ 1 ≤ b.val ∧ a.val < n - 1 ∧ b.val < n - 1
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩

lemma entry_le_five {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ}
    (hB : BlockSums (n - 2) 5 x) (i j : Fin n) : x i j ≤ 5 := by
  obtain ⟨r, hr1, hr2, hr3⟩ := cell_in_some_block hn i
  obtain ⟨c, hc1, hc2, hc3⟩ := cell_in_some_block hn j
  have hsum := hB r c hr1 hc1
  have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
      r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2)) := by
    simp [hr2, hr3, hc2, hc3]
  have hle : x i j ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
      r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2)), x p.1 p.2 :=
    Finset.single_le_sum (f := fun p : Fin n × Fin n => x p.1 p.2) (fun _ _ => Nat.zero_le _) hmem
  omega

lemma entry_ne_four {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ}
    (hB : BlockSums (n - 2) 5 x)
    (hN : ∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2)
    (i j : Fin n) : x i j ≠ 4 := by
  intro h4
  obtain ⟨q, hadj, hq⟩ := hN (i, j)
  have hq4 : x q.1 q.2 = 4 := by rw [hq, h4]
  have hne : (i, j) ≠ q := by
    intro heq; subst heq; rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have hex : ∃ r c : ℕ, r + (n - 2) ≤ n ∧ c + (n - 2) ≤ n ∧
      r ≤ i.val ∧ i.val < r + (n - 2) ∧ c ≤ j.val ∧ j.val < c + (n - 2) ∧
      r ≤ q.1.val ∧ q.1.val < r + (n - 2) ∧ c ≤ q.2.val ∧ q.2.val < c + (n - 2) := by
    rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · obtain ⟨r, hr1, hr2, hr3⟩ := cell_in_some_block hn i
      obtain ⟨c, hc1, hc2, hc3, hc4, hc5⟩ := adj_pair_in_common_block hn hc
      exact ⟨r, c, hr1, hc1, hr2, hr3, hc2, hc3, hr ▸ hr2, hr ▸ hr3, hc4, hc5⟩
    · obtain ⟨r, hr1, hr2, hr3, hr4, hr5⟩ := adj_pair_in_common_block hn hr
      obtain ⟨c, hc1, hc2, hc3⟩ := cell_in_some_block hn j
      exact ⟨r, c, hr1, hc1, hr2, hr3, hc2, hc3, hr4, hr5, hc ▸ hc2, hc ▸ hc3⟩
  obtain ⟨r, c, hr1, hc1, h1, h2, h3, h4', h5, h6, h7, h8⟩ := hex
  have hsum := hB r c hr1 hc1
  let S := Finset.univ.filter (fun p : Fin n × Fin n =>
      r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2))
  have hsub : ({(i, j), q} : Finset (Fin n × Fin n)) ⊆ S := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [S, h1, h2, h3, h4', h5, h6, h7, h8]
  have hle := Finset.sum_le_sum_of_subset (f := fun p : Fin n × Fin n => x p.1 p.2) hsub
  rw [Finset.sum_pair hne, h4, hq4] at hle
  change 4 + 4 ≤ ∑ p ∈ S, x p.1 p.2 at hle
  change ∑ p ∈ S, x p.1 p.2 = 5 at hsum
  omega

lemma entry_zero_or_one {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ}
    (hSq : ∀ i j, IsSquare (x i j))
    (hB : BlockSums (n - 2) 5 x)
    (hN : ∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2)
    (i j : Fin n) : x i j = 0 ∨ x i j = 1 := by
  have hle := entry_le_five hn hB i j
  have hne4 := entry_ne_four hn hB hN i j
  obtain ⟨k, hk⟩ := hSq i j
  have hk2 : k ≤ 2 := by nlinarith
  interval_cases k <;> omega

lemma a_eq_card_validBool {n : ℕ} (hn : 4 ≤ n) :
    a n = Fintype.card (ValidBool n) := by
  classical
  unfold a
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, hSq, hB, hN⟩
    refine ⟨fun i j => decide (x i j = 1), ?_, ?_⟩
    · intro r c hr hc
      have hsum := hB r.val c.val hr hc
      rw [← hsum, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases entry_zero_or_one hn hSq hB hN p.1 p.2 with h0 | h1
      · by_cases hp : r.val ≤ p.1.val ∧ p.1.val < r.val + (n - 2) ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + (n - 2) <;>
          simp [hp, h0]
      · by_cases hp : r.val ≤ p.1.val ∧ p.1.val < r.val + (n - 2) ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + (n - 2)
        · simp [hp, h1]
        · have hnot : ¬(r.val ≤ p.1.val ∧ p.1.val < r.val + (n - 2) ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + (n - 2) ∧ decide (x p.1 p.2 = 1) = true) :=
            fun h => hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          rw [if_neg hnot, if_neg hp]
    · intro p; obtain ⟨q, hadj, hq⟩ := hN p; exact ⟨q, hadj, by simp [hq]⟩
  · rintro ⟨x, hB, hN⟩
    refine ⟨fun i j => if x i j then 1 else 0, ?_, ?_, ?_⟩
    · intro i j; cases h : x i j
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    · intro r c hr hc
      have hcard := hB ⟨r, by omega⟩ ⟨c, by omega⟩ hr hc
      dsimp only at hcard
      rw [← hcard, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2)
      · cases hx : x p.1 p.2 <;> simp [hp, hx]
      · have hnot : ¬(r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2) ∧ x p.1 p.2 = true) :=
          fun h => hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        rw [if_neg hp, if_neg hnot]
    · intro p; obtain ⟨q, hadj, hq⟩ := hN p; exact ⟨q, hadj, by simp [hq]⟩
  · rintro ⟨x, hSq, hB, hN⟩; apply Subtype.ext; funext i j
    rcases entry_zero_or_one hn hSq hB hN i j with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨x, hB, hN⟩; apply Subtype.ext; funext i j; cases x i j <;> simp




-- ### Part 1: Rectangular Valid Grids & D4 Symmetries

def AdjRect {h w : ℕ} (p q : Fin h × Fin w) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

def BlockSumsRect {h w : ℕ} (x : Fin h → Fin w → Bool) : Prop :=
  ∀ r c : Fin 3,
    (Finset.univ.filter (fun p : Fin h × Fin w =>
      r.val ≤ p.1.val ∧ p.1.val < r.val + (h - 2) ∧
      c.val ≤ p.2.val ∧ p.2.val < c.val + (w - 2) ∧
      x p.1 p.2 = true)).card = 5

def NeighborRect {h w : ℕ} (x : Fin h → Fin w → Bool) : Prop :=
  ∀ p : Fin h × Fin w, ∃ q : Fin h × Fin w, AdjRect p q ∧ x q.1 q.2 = x p.1 p.2

def ValidRect (h w : ℕ) : Type :=
  {x : Fin h → Fin w → Bool // BlockSumsRect x ∧ NeighborRect x}

noncomputable instance (h w : ℕ) : Fintype (ValidRect h w) := by
  classical
  unfold ValidRect
  exact inferInstance

lemma adjRect_symm {h w : ℕ} {p q : Fin h × Fin w} (hpq : AdjRect p q) : AdjRect q p := by
  rcases hpq with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

def validRectTranspose {h w : ℕ} : ValidRect h w ≃ ValidRect w h where
  toFun x := ⟨fun i j => x.1 j i, by
    refine ⟨fun r c => ?_, fun p => ?_⟩
    · have hb := x.2.1 c r
      rw [← hb]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; tauto
      · intro p1 _ p2 _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; tauto
    · obtain ⟨q, hadj, hq⟩ := x.2.2 (p.2, p.1)
      refine ⟨(q.2, q.1), ?_, hq⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩⟩
  invFun x := ⟨fun i j => x.1 j i, by
    refine ⟨fun r c => ?_, fun p => ?_⟩
    · have hb := x.2.1 c r
      rw [← hb]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; tauto
      · intro p1 _ p2 _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; tauto
    · obtain ⟨q, hadj, hq⟩ := x.2.2 (p.2, p.1)
      refine ⟨(q.2, q.1), ?_, hq⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl

def validRectHFlip {h w : ℕ} (hw : 4 ≤ w) : ValidRect h w ≃ ValidRect h w where
  toFun x := ⟨fun i j => x.1 i j.rev, by
    refine ⟨fun r c => ?_, fun p => ?_⟩
    · have hb := x.2.1 r ⟨2 - c.val, by omega⟩
      rw [← hb]
      refine Finset.card_bij (fun p _ => (p.1, p.2.rev)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hp ⊢
        have := p.2.isLt; have := c.isLt; exact ⟨hp.1, hp.2.1, by omega, by omega, hp.2.2.2.2⟩
      · intro p1 _ p2 _ heq
        exact Prod.ext (Prod.mk.inj heq).1 (Fin.rev_inj.mp (Prod.mk.inj heq).2)
      · intro q hq
        refine ⟨(q.1, q.2.rev), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev, Fin.rev_rev] at hq ⊢
        have := q.2.isLt; have := c.isLt; exact ⟨hq.1, hq.2.1, by omega, by omega, hq.2.2.2.2⟩
    · obtain ⟨q, hadj, hq⟩ := x.2.2 (p.1, p.2.rev)
      refine ⟨(q.1, q.2.rev), ?_, by simpa using hq⟩
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
      · dsimp only [Fin.val_rev] at h2; have := p.2.isLt; have := q.2.isLt
        exact Or.inl ⟨h1, Or.inr (by dsimp [Fin.val_rev]; omega)⟩
      · dsimp only [Fin.val_rev] at h2; have := p.2.isLt; have := q.2.isLt
        exact Or.inl ⟨h1, Or.inl (by dsimp [Fin.val_rev]; omega)⟩
      · exact Or.inr ⟨by rw [← h1, Fin.rev_rev], h2⟩⟩
  invFun x := ⟨fun i j => x.1 i j.rev, by
    refine ⟨fun r c => ?_, fun p => ?_⟩
    · have hb := x.2.1 r ⟨2 - c.val, by omega⟩
      rw [← hb]
      refine Finset.card_bij (fun p _ => (p.1, p.2.rev)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hp ⊢
        have := p.2.isLt; have := c.isLt; exact ⟨hp.1, hp.2.1, by omega, by omega, hp.2.2.2.2⟩
      · intro p1 _ p2 _ heq
        exact Prod.ext (Prod.mk.inj heq).1 (Fin.rev_inj.mp (Prod.mk.inj heq).2)
      · intro q hq
        refine ⟨(q.1, q.2.rev), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev, Fin.rev_rev] at hq ⊢
        have := q.2.isLt; have := c.isLt; exact ⟨hq.1, hq.2.1, by omega, by omega, hq.2.2.2.2⟩
    · obtain ⟨q, hadj, hq⟩ := x.2.2 (p.1, p.2.rev)
      refine ⟨(q.1, q.2.rev), ?_, by simpa using hq⟩
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
      · dsimp only [Fin.val_rev] at h2; have := p.2.isLt; have := q.2.isLt
        exact Or.inl ⟨h1, Or.inr (by dsimp [Fin.val_rev]; omega)⟩
      · dsimp only [Fin.val_rev] at h2; have := p.2.isLt; have := q.2.isLt
        exact Or.inl ⟨h1, Or.inl (by dsimp [Fin.val_rev]; omega)⟩
      · exact Or.inr ⟨by rw [← h1, Fin.rev_rev], h2⟩⟩
  left_inv x := by apply Subtype.ext; funext i j; simp
  right_inv x := by apply Subtype.ext; funext i j; simp

def validRectVFlip {h w : ℕ} (hh : 4 ≤ h) : ValidRect h w ≃ ValidRect h w :=
  validRectTranspose.trans ((validRectHFlip hh).trans validRectTranspose.symm)

lemma validRectTranspose_apply {h w : ℕ} (x : ValidRect h w) (i : Fin w) (j : Fin h) :
    (validRectTranspose x).1 i j = x.1 j i := rfl

lemma validRectHFlip_apply {h w : ℕ} (hw : 4 ≤ w) (x : ValidRect h w) (i : Fin h) (j : Fin w) :
    (validRectHFlip hw x).1 i j = x.1 i j.rev := rfl

lemma validRectVFlip_apply {h w : ℕ} (hh : 4 ≤ h) (x : ValidRect h w) (i : Fin h) (j : Fin w) :
    (validRectVFlip hh x).1 i j = x.1 i.rev j := rfl

-- ### Part 2: Core Structural Lemmas for `(m + 4) × (m + 4)` (`m ≥ 2`)

def blockSet {m : ℕ} (a b : Fin 3) (x : Fin (m + 4) → Fin (m + 4) → Bool) : Finset (Fin (m + 4) × Fin (m + 4)) :=
  Finset.univ.filter fun p =>
    a.val ≤ p.1.val ∧ p.1.val < a.val + (m + 2) ∧
    b.val ≤ p.2.val ∧ p.2.val < b.val + (m + 2) ∧
    x p.1 p.2 = true

lemma blockSet_card {m : ℕ} (x : ValidRect (m + 4) (m + 4)) (a b : Fin 3) :
    (blockSet a b x.1).card = 5 := by
  have hb := x.2.1 a b
  simpa [blockSet] using hb

lemma mem_blockSet {m : ℕ} {a b : Fin 3} {x : Fin (m + 4) → Fin (m + 4) → Bool} {p} :
    p ∈ blockSet a b x ↔
      a.val ≤ p.1.val ∧ p.1.val < a.val + (m + 2) ∧
      b.val ≤ p.2.val ∧ p.2.val < b.val + (m + 2) ∧
      x p.1 p.2 = true := by
  simp [blockSet]

def coreTrueSet {m : ℕ} (x : Fin (m + 4) → Fin (m + 4) → Bool) : Finset (Fin (m + 4) × Fin (m + 4)) :=
  Finset.univ.filter fun p =>
    2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true

lemma mem_coreTrueSet {m : ℕ} {x : Fin (m + 4) → Fin (m + 4) → Bool} {p} :
    p ∈ coreTrueSet x ↔
      2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true := by
  simp [coreTrueSet]

def coreSum {m : ℕ} (x : Fin (m + 4) → Fin (m + 4) → Bool) : ℕ :=
  (coreTrueSet x).card

lemma coreTrueSet_subset_blockSet {m : ℕ} (x : Fin (m + 4) → Fin (m + 4) → Bool) (a b : Fin 3) :
    coreTrueSet x ⊆ blockSet a b x := by
  intro p hp
  simp only [coreTrueSet, blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have := a.isLt; have := b.isLt
  exact ⟨by omega, by omega, by omega, by omega, hp.2.2.2.2⟩

lemma core_sum_le_five {m : ℕ} (x : ValidRect (m + 4) (m + 4)) : coreSum x.1 ≤ 5 := by
  have hsub := coreTrueSet_subset_blockSet x.1 0 0
  have hle := Finset.card_le_card hsub
  rw [blockSet_card x 0 0] at hle
  exact hle

-- Lemma: No isolated interior `false` cell in `[1..m+2] × [1..m+2]` for ALL `m ≥ 2` (only requires `BlockSumsRect` + `NeighborTrue`)!
lemma no_isolated_interior_zero_gen {m : ℕ} (hm : 2 ≤ m) (x : Fin (m + 4) → Fin (m + 4) → Bool)
    (hB : BlockSumsRect x) (hT : ∀ p : Fin (m + 4) × Fin (m + 4), x p.1 p.2 = true → ∃ q, AdjRect p q ∧ x q.1 q.2 = true)
    (i j : Fin (m + 4)) (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ m + 2)
    (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ m + 2) (h0 : x i j = false) :
    ∃ q : Fin (m + 4) × Fin (m + 4), AdjRect (i, j) q ∧ x q.1 q.2 = false := by
  have hbc : ∀ a b : Fin 3, (blockSet a b x).card = 5 := fun a b => by simpa [blockSet] using hB a b
  by_contra hall
  push Not at hall
  set pN : Fin (m + 4) × Fin (m + 4) := (⟨i.val - 1, by omega⟩, j)
  set pS : Fin (m + 4) × Fin (m + 4) := (⟨i.val + 1, by omega⟩, j)
  set pW : Fin (m + 4) × Fin (m + 4) := (i, ⟨j.val - 1, by omega⟩)
  set pE : Fin (m + 4) × Fin (m + 4) := (i, ⟨j.val + 1, by omega⟩)
  have hN : x pN.1 pN.2 = true := by
    have := hall pN (Or.inr ⟨rfl, Or.inr (by show i.val - 1 + 1 = i.val; omega)⟩)
    cases h : x pN.1 pN.2 <;> simp_all
  have hS : x pS.1 pS.2 = true := by
    have := hall pS (Or.inr ⟨rfl, Or.inl (by rfl)⟩)
    cases h : x pS.1 pS.2 <;> simp_all
  have hW : x pW.1 pW.2 = true := by
    have := hall pW (Or.inl ⟨rfl, Or.inr (by show j.val - 1 + 1 = j.val; omega)⟩)
    cases h : x pW.1 pW.2 <;> simp_all
  have hE : x pE.1 pE.2 = true := by
    have := hall pE (Or.inl ⟨rfl, Or.inl (by rfl)⟩)
    cases h : x pE.1 pE.2 <;> simp_all
  -- Each of pN, pS, pW, pE has an orthogonal true neighbor!
  obtain ⟨qN, hadjN, hqN⟩ := hT pN hN
  obtain ⟨qS, hadjS, hqS⟩ := hT pS hS
  obtain ⟨qW, hadjW, hqW⟩ := hT pW hW
  obtain ⟨qE, hadjE, hqE⟩ := hT pE hE
  -- None of qN, qS, qW, qE is in {pN, pS, pW, pE} (Manhattan distance / parity!) and none is (i, j)
  have hnot_in4 : ∀ q, x q.1 q.2 = true → (AdjRect pN q ∨ AdjRect pS q ∨ AdjRect pW q ∨ AdjRect pE q) →
      q ∉ ({pN, pS, pW, pE} : Finset (Fin (m + 4) × Fin (m + 4))) ∧ q ≠ (i, j) := by
    intro q hqt hadj
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases hadj with h | h | h | h
      all_goals
        rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          have h1' := congrArg (fun p : Fin (m + 4) × Fin (m + 4) => p.1.val) heq <;>
          have h2' := congrArg (fun p : Fin (m + 4) × Fin (m + 4) => p.2.val) heq <;>
          have ha := congrArg Fin.val h1 <;>
          dsimp only [pN, pS, pW, pE] at * <;> omega
    · intro heq; subst heq; rw [h0] at hqt; exact Bool.noConfusion hqt
  -- Pick canonical block B_{a, b} containing {pN, pS, pW, pE}:
  let a : Fin 3 := if i.val = 1 then 0 else if i.val = m + 2 then 2 else 1
  let b : Fin 3 := if j.val = 1 then 0 else if j.val = m + 2 then 2 else 1
  have h4card : ({pN, pS, pW, pE} : Finset (Fin (m + 4) × Fin (m + 4))).card = 4 := by
    have h1 : pN ≠ pS := fun h => by have := congrArg (fun p => p.1.val) h; dsimp [pN, pS] at this; omega
    have h2 : pN ≠ pW := fun h => by have := congrArg (fun p => p.1.val) h; dsimp [pN, pW] at this; omega
    have h3 : pN ≠ pE := fun h => by have := congrArg (fun p => p.1.val) h; dsimp [pN, pE] at this; omega
    have h4 : pS ≠ pW := fun h => by have := congrArg (fun p => p.1.val) h; dsimp [pS, pW] at this; omega
    have h5 : pS ≠ pE := fun h => by have := congrArg (fun p => p.1.val) h; dsimp [pS, pE] at this; omega
    have h6 : pW ≠ pE := fun h => by have := congrArg (fun p => p.2.val) h; dsimp [pW, pE] at this; omega
    simp [h1, h2, h3, h4, h5, h6]
  have h4sub : ∀ (a' b' : Fin 3),
      a'.val ≤ i.val - 1 → i.val + 1 < a'.val + (m + 2) →
      b'.val ≤ j.val - 1 → j.val + 1 < b'.val + (m + 2) →
      ({pN, pS, pW, pE} : Finset (Fin (m + 4) × Fin (m + 4))) ⊆ blockSet a' b' x := by
    intro a' b' ha1 ha2 hb1 hb2 q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [pN, pS, pW, pE] <;>
      first | exact ⟨by omega, by omega, by omega, by omega, hN⟩
            | exact ⟨by omega, by omega, by omega, by omega, hS⟩
            | exact ⟨by omega, by omega, by omega, by omega, hW⟩
            | exact ⟨by omega, by omega, by omega, by omega, hE⟩
  -- Key geometric fact: if TWO distinct true cells u, v ∉ {pN, pS, pW, pE} lie in ANY block B_{a', b'} containing {pN, pS, pW, pE}, contradiction (card ≥ 6 > 5)!
  have hcard_contra : ∀ (a' b' : Fin 3) (u v : Fin (m + 4) × Fin (m + 4)),
      a'.val ≤ i.val - 1 → i.val + 1 < a'.val + (m + 2) →
      b'.val ≤ j.val - 1 → j.val + 1 < b'.val + (m + 2) →
      u ∈ blockSet a' b' x → v ∈ blockSet a' b' x →
      u ∉ ({pN, pS, pW, pE} : Finset _) → v ∉ ({pN, pS, pW, pE} : Finset _) → u ≠ v → False := by
    intro a' b' u v ha1 ha2 hb1 hb2 hu hv hu4 hv4 huv
    have hsub : insert u (insert v ({pN, pS, pW, pE} : Finset _)) ⊆ blockSet a' b' x := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hu
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hv
        · exact h4sub a' b' ha1 ha2 hb1 hb2 hw
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [huv, hu4]), Finset.card_insert_of_notMem hv4, h4card, hbc a' b'] at hc
    omega
  -- Key Manhattan fact: NO single cell q ≠ (i, j) can be adjacent to BOTH pN and pS, nor BOTH pW and pE!
  have hnot_NS : ∀ q, q ≠ (i, j) → AdjRect pN q → AdjRect pS q → False := by
    intro q hne h1 h2
    rcases h1 with ⟨a1, b1 | b1⟩ | ⟨a1, b1 | b1⟩ <;> rcases h2 with ⟨a2, b2 | b2⟩ | ⟨a2, b2 | b2⟩ <;>
    · have ha1 := congrArg Fin.val a1; have ha2 := congrArg Fin.val a2
      dsimp only [pN, pS] at *
      first | omega | exact hne (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
  have hnot_WE : ∀ q, q ≠ (i, j) → AdjRect pW q → AdjRect pE q → False := by
    intro q hne h1 h2
    rcases h1 with ⟨a1, b1 | b1⟩ | ⟨a1, b1 | b1⟩ <;> rcases h2 with ⟨a2, b2 | b2⟩ | ⟨a2, b2 | b2⟩ <;>
    · have ha1 := congrArg Fin.val a1; have ha2 := congrArg Fin.val a2
      dsimp only [pW, pE] at *
      first | omega | exact hne (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
  -- Now: check which of qN, qS, qW, qE lie in blockSet a b x!
  have ha_in : a.val ≤ i.val - 1 ∧ i.val + 1 < a.val + (m + 2) := by
    dsimp only [a]; split_ifs <;> simp <;> omega
  have hb_in : b.val ≤ j.val - 1 ∧ j.val + 1 < b.val + (m + 2) := by
    dsimp only [b]; split_ifs <;> simp <;> omega
  have hmem_of : ∀ q, x q.1 q.2 = true → a.val ≤ q.1.val → q.1.val < a.val + (m + 2) →
      b.val ≤ q.2.val → q.2.val < b.val + (m + 2) → q ∈ blockSet a b x := by
    intro q hq h1 h2 h3 h4; simp [blockSet, hq, h1, h2, h3, h4]
  -- Helper: qN can ONLY escape blockSet a b if qN.1.val = 0 and a.val = 1 (i.e. i.val = 2)!
  -- Similarly qS only if i.val = m+1 and qS.1.val = m+3; qW only if j.val = 2 and qW.2.val = 0; qE only if j.val = m+1 and qE.2.val = m+3!
  have hqN_case : qN ∈ blockSet a b x ∨ (i.val = 2 ∧ qN = (⟨0, by omega⟩, j)) := by
    by_cases h : qN ∈ blockSet a b x
    · exact Or.inl h
    · right
      rcases hadjN with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exfalso; apply h; apply hmem_of qN hqN
        · have := congrArg Fin.val h1; dsimp [pN] at *; omega
        · have := congrArg Fin.val h1; dsimp [pN] at *; omega
        · dsimp [pN] at *; omega
        · dsimp [pN] at *; omega
      · exfalso; apply h; apply hmem_of qN hqN
        · have := congrArg Fin.val h1; dsimp [pN] at *; omega
        · have := congrArg Fin.val h1; dsimp [pN] at *; omega
        · dsimp [pN] at *; omega
        · dsimp [pN] at *; omega
      · exfalso; apply h; apply hmem_of qN hqN
        · dsimp [pN] at *; omega
        · dsimp [pN] at *; omega
        · have := congrArg Fin.val h1; dsimp [pN] at *; omega
        · have := congrArg Fin.val h1; dsimp [pN] at *; omega
      · have hq2 : qN.2 = j := h1.symm
        dsimp [pN] at h2
        have ha1 : a.val ≤ qN.1.val → False := by
          intro hge; apply h; apply hmem_of qN hqN hge (by omega) (by rw [hq2]; omega) (by rw [hq2]; omega)
        have ha_val : i.val = 2 ∧ qN.1.val = 0 := by
          by_cases hc1 : i.val = 1
          · omega
          · by_cases hc2 : i.val = m + 2
            · have ha2 : a.val = 2 := by dsimp only [a]; rw [if_neg hc1, if_pos hc2]; rfl
              exfalso; exact ha1 (by omega)
            · have ha2 : a.val = 1 := by dsimp only [a]; rw [if_neg hc1, if_neg hc2]; rfl
              have hlt : qN.1.val < 1 := by by_contra hge; exact ha1 (by omega)
              omega
        exact ⟨ha_val.1, Prod.ext (Fin.ext ha_val.2) hq2⟩
  have hqS_case : qS ∈ blockSet a b x ∨ (i.val = m + 1 ∧ qS = (⟨m + 3, by omega⟩, j)) := by
    by_cases h : qS ∈ blockSet a b x
    · exact Or.inl h
    · right
      rcases hadjS with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exfalso; apply h; apply hmem_of qS hqS
        · have := congrArg Fin.val h1; dsimp [pS] at *; omega
        · have := congrArg Fin.val h1; dsimp [pS] at *; omega
        · dsimp [pS] at *; omega
        · dsimp [pS] at *; omega
      · exfalso; apply h; apply hmem_of qS hqS
        · have := congrArg Fin.val h1; dsimp [pS] at *; omega
        · have := congrArg Fin.val h1; dsimp [pS] at *; omega
        · dsimp [pS] at *; omega
        · dsimp [pS] at *; omega
      · have hq2 : qS.2 = j := h1.symm
        dsimp [pS] at h2
        have ha2 : qS.1.val < a.val + (m + 2) → False := by
          intro hlt; apply h; apply hmem_of qS hqS (by omega) hlt (by rw [hq2]; omega) (by rw [hq2]; omega)
        have ha_val : i.val = m + 1 ∧ qS.1.val = m + 3 := by
          by_cases hc1 : i.val = 1
          · have ha0 : a.val = 0 := by dsimp only [a]; rw [if_pos hc1]; rfl
            exfalso; exact ha2 (by omega)
          · by_cases hc2 : i.val = m + 2
            · have := qS.1.isLt; omega
            · have ha1' : a.val = 1 := by dsimp only [a]; rw [if_neg hc1, if_neg hc2]; rfl
              have hge : m + 3 ≤ qS.1.val := by by_contra hlt; exact ha2 (by omega)
              have := qS.1.isLt; omega
        exact ⟨ha_val.1, Prod.ext (Fin.ext ha_val.2) hq2⟩
      · exfalso; apply h; apply hmem_of qS hqS
        · dsimp [pS] at *; omega
        · dsimp [pS] at *; omega
        · have := congrArg Fin.val h1; dsimp [pS] at *; omega
        · have := congrArg Fin.val h1; dsimp [pS] at *; omega
  have hqW_case : qW ∈ blockSet a b x ∨ (j.val = 2 ∧ qW = (i, ⟨0, by omega⟩)) := by
    by_cases h : qW ∈ blockSet a b x
    · exact Or.inl h
    · right
      rcases hadjW with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exfalso; apply h; apply hmem_of qW hqW
        · have := congrArg Fin.val h1; dsimp [pW] at *; omega
        · have := congrArg Fin.val h1; dsimp [pW] at *; omega
        · dsimp [pW] at *; omega
        · dsimp [pW] at *; omega
      · have hq1 : qW.1 = i := h1.symm
        dsimp [pW] at h2
        have hb1 : b.val ≤ qW.2.val → False := by
          intro hge; apply h; apply hmem_of qW hqW (by rw [hq1]; omega) (by rw [hq1]; omega) hge (by omega)
        have hb_val : j.val = 2 ∧ qW.2.val = 0 := by
          by_cases hc1 : j.val = 1
          · omega
          · by_cases hc2 : j.val = m + 2
            · have hb2 : b.val = 2 := by dsimp only [b]; rw [if_neg hc1, if_pos hc2]; rfl
              exfalso; exact hb1 (by omega)
            · have hb2 : b.val = 1 := by dsimp only [b]; rw [if_neg hc1, if_neg hc2]; rfl
              have hlt : qW.2.val < 1 := by by_contra hge; exact hb1 (by omega)
              omega
        exact ⟨hb_val.1, Prod.ext hq1 (Fin.ext hb_val.2)⟩
      · exfalso; apply h; apply hmem_of qW hqW
        · dsimp [pW] at *; omega
        · dsimp [pW] at *; omega
        · have := congrArg Fin.val h1; dsimp [pW] at *; omega
        · have := congrArg Fin.val h1; dsimp [pW] at *; omega
      · exfalso; apply h; apply hmem_of qW hqW
        · dsimp [pW] at *; omega
        · dsimp [pW] at *; omega
        · have := congrArg Fin.val h1; dsimp [pW] at *; omega
        · have := congrArg Fin.val h1; dsimp [pW] at *; omega
  have hqE_case : qE ∈ blockSet a b x ∨ (j.val = m + 1 ∧ qE = (i, ⟨m + 3, by omega⟩)) := by
    by_cases h : qE ∈ blockSet a b x
    · exact Or.inl h
    · right
      rcases hadjE with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · have hq1 : qE.1 = i := h1.symm
        dsimp [pE] at h2
        have hb2 : qE.2.val < b.val + (m + 2) → False := by
          intro hlt; apply h; apply hmem_of qE hqE (by rw [hq1]; omega) (by rw [hq1]; omega) (by omega) hlt
        have hb_val : j.val = m + 1 ∧ qE.2.val = m + 3 := by
          by_cases hc1 : j.val = 1
          · have hb0 : b.val = 0 := by dsimp only [b]; rw [if_pos hc1]; rfl
            exfalso; exact hb2 (by omega)
          · by_cases hc2 : j.val = m + 2
            · have := qE.2.isLt; omega
            · have hb1' : b.val = 1 := by dsimp only [b]; rw [if_neg hc1, if_neg hc2]; rfl
              have hge : m + 3 ≤ qE.2.val := by by_contra hlt; exact hb2 (by omega)
              have := qE.2.isLt; omega
        exact ⟨hb_val.1, Prod.ext hq1 (Fin.ext hb_val.2)⟩
      · exfalso; apply h; apply hmem_of qE hqE
        · have := congrArg Fin.val h1; dsimp [pE] at *; omega
        · have := congrArg Fin.val h1; dsimp [pE] at *; omega
        · dsimp [pE] at *; omega
        · dsimp [pE] at *; omega
      · exfalso; apply h; apply hmem_of qE hqE
        · dsimp [pE] at *; omega
        · dsimp [pE] at *; omega
        · have := congrArg Fin.val h1; dsimp [pE] at *; omega
        · have := congrArg Fin.val h1; dsimp [pE] at *; omega
      · exfalso; apply h; apply hmem_of qE hqE
        · dsimp [pE] at *; omega
        · dsimp [pE] at *; omega
        · have := congrArg Fin.val h1; dsimp [pE] at *; omega
        · have := congrArg Fin.val h1; dsimp [pE] at *; omega
  -- Now finish in 4 lines! If BOTH qN, qS ∈ blockSet a b -> qN = qS -> hnot_NS!
  -- If BOTH qW, qE ∈ blockSet a b -> qW = qE -> hnot_WE!
  -- Otherwise one of {qN, qS} AND one of {qW, qE} escape -> shift to corner block B_{0/2, 0/2}, which contains BOTH escaping cells + {pN,pS,pW,pE} = 6 > 5!
  have hNS_in : qN ∈ blockSet a b x → qS ∈ blockSet a b x → False := by
    intro h1 h2
    have h1' := hnot_in4 qN hqN (Or.inl hadjN)
    have h2' := hnot_in4 qS hqS (Or.inr (Or.inl hadjS))
    by_cases heq : qN = qS
    · exact hnot_NS qN h1'.2 hadjN (heq ▸ hadjS)
    · exact hcard_contra a b qN qS ha_in.1 ha_in.2 hb_in.1 hb_in.2 h1 h2 h1'.1 h2'.1 heq
  have hWE_in : qW ∈ blockSet a b x → qE ∈ blockSet a b x → False := by
    intro h1 h2
    have h1' := hnot_in4 qW hqW (Or.inr (Or.inr (Or.inl hadjW)))
    have h2' := hnot_in4 qE hqE (Or.inr (Or.inr (Or.inr hadjE)))
    by_cases heq : qW = qE
    · exact hnot_WE qW h1'.2 hadjW (heq ▸ hadjE)
    · exact hcard_contra a b qW qE ha_in.1 ha_in.2 hb_in.1 hb_in.2 h1 h2 h1'.1 h2'.1 heq
  rcases hqN_case with hNin | ⟨hi_2, hqN_eq⟩
  · rcases hqS_case with hSin | ⟨hi_m1, hqS_eq⟩
    · exact hNS_in hNin hSin
    · rcases hqW_case with hWin | ⟨hj_2, hqW_eq⟩
      · rcases hqE_case with hEin | ⟨hj_m1, hqE_eq⟩
        · exact hWE_in hWin hEin
        · -- S and E escaped -> block (2, 2) contains {pN,pS,pW,pE, qS, qE}!
          exact hcard_contra 2 2 qS qE (by show 2 ≤ _; omega) (by show _ < 2 + _; omega) (by show 2 ≤ _; omega) (by show _ < 2 + _; omega)
            (by simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_two]; exact ⟨by rw [hqS_eq]; dsimp; omega, by rw [hqS_eq]; dsimp; omega, by rw [hqS_eq]; dsimp; omega, by rw [hqS_eq]; dsimp; omega, hqS⟩)
            (by simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_two]; exact ⟨by rw [hqE_eq]; dsimp; omega, by rw [hqE_eq]; dsimp; omega, by rw [hqE_eq]; dsimp; omega, by rw [hqE_eq]; dsimp; omega, hqE⟩)
            (hnot_in4 qS hqS (Or.inr (Or.inl hadjS))).1
            (hnot_in4 qE hqE (Or.inr (Or.inr (Or.inr hadjE)))).1
            (by rw [hqS_eq, hqE_eq]; intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega)
      · -- S and W escaped -> block (2, 0) contains {pN,pS,pW,pE, qS, qW}!
        exact hcard_contra 2 0 qS qW (by show 2 ≤ _; omega) (by show _ < 2 + _; omega) (by show 0 ≤ _; omega) (by show _ < 0 + _; omega)
          (by simp only [mem_blockSet, Fin.val_two, Fin.val_zero]; exact ⟨by rw [hqS_eq]; dsimp; omega, by rw [hqS_eq]; dsimp; omega, Nat.zero_le _, by rw [hqS_eq]; dsimp; omega, hqS⟩)
          (by simp only [mem_blockSet, Fin.val_two, Fin.val_zero]; exact ⟨by rw [hqW_eq]; dsimp; omega, by rw [hqW_eq]; dsimp; omega, Nat.zero_le _, by rw [hqW_eq]; dsimp; omega, hqW⟩)
          (hnot_in4 qS hqS (Or.inr (Or.inl hadjS))).1
          (hnot_in4 qW hqW (Or.inr (Or.inr (Or.inl hadjW)))).1
          (by rw [hqS_eq, hqW_eq]; intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega)
  · rcases hqW_case with hWin | ⟨hj_2, hqW_eq⟩
    · rcases hqE_case with hEin | ⟨hj_m1, hqE_eq⟩
      · exact hWE_in hWin hEin
      · -- N and E escaped -> block (0, 2) contains {pN,pS,pW,pE, qN, qE}!
        exact hcard_contra 0 2 qN qE (by show 0 ≤ _; omega) (by show _ < 0 + _; omega) (by show 2 ≤ _; omega) (by show _ < 2 + _; omega)
          (by simp only [mem_blockSet, Fin.val_zero, Fin.val_two]; exact ⟨Nat.zero_le _, by rw [hqN_eq]; dsimp; omega, by rw [hqN_eq]; dsimp; omega, by rw [hqN_eq]; dsimp; omega, hqN⟩)
          (by simp only [mem_blockSet, Fin.val_zero, Fin.val_two]; exact ⟨Nat.zero_le _, by rw [hqE_eq]; dsimp; omega, by rw [hqE_eq]; dsimp; omega, by rw [hqE_eq]; dsimp; omega, hqE⟩)
          (hnot_in4 qN hqN (Or.inl hadjN)).1
          (hnot_in4 qE hqE (Or.inr (Or.inr (Or.inr hadjE)))).1
          (by rw [hqN_eq, hqE_eq]; intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega)
    · -- N and W escaped -> block (0, 0) contains {pN,pS,pW,pE, qN, qW}!
      exact hcard_contra 0 0 qN qW (by show 0 ≤ _; omega) (by show _ < 0 + _; omega) (by show 0 ≤ _; omega) (by show _ < 0 + _; omega)
        (by simp only [mem_blockSet, Fin.val_zero]; exact ⟨Nat.zero_le _, by rw [hqN_eq]; dsimp; omega, Nat.zero_le _, by rw [hqN_eq]; dsimp; omega, hqN⟩)
        (by simp only [mem_blockSet, Fin.val_zero]; exact ⟨Nat.zero_le _, by rw [hqW_eq]; dsimp; omega, Nat.zero_le _, by rw [hqW_eq]; dsimp; omega, hqW⟩)
        (hnot_in4 qN hqN (Or.inl hadjN)).1
        (hnot_in4 qW hqW (Or.inr (Or.inr (Or.inl hadjW)))).1
        (by rw [hqN_eq, hqW_eq]; intro h; have := congrArg (fun p => p.1.val) h; dsimp at this; omega)

lemma no_isolated_interior_zero {m : ℕ} (hm : 2 ≤ m) (x : ValidRect (m + 4) (m + 4))
    (i j : Fin (m + 4)) (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ m + 2)
    (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ m + 2) (h0 : x.1 i j = false) :
    ∃ q : Fin (m + 4) × Fin (m + 4), AdjRect (i, j) q ∧ x.1 q.1 q.2 = false :=
  no_isolated_interior_zero_gen hm x.1 x.2.1 (fun p hp => by obtain ⟨q, h1, h2⟩ := x.2.2 p; exact ⟨q, h1, h2.trans hp⟩) i j hi1 hi2 hj1 hj2 h0

-- Lemma: `coreSum x.1 ≠ 4` for ALL `m ≥ 2`!
lemma core_sum_ne_four {m : ℕ} (hm : 2 ≤ m) (x : ValidRect (m + 4) (m + 4)) : coreSum x.1 ≠ 4 := by
  intro hc4
  -- Middle block B_{1, 1} has card 5 and contains coreTrueSet x.1 (card 4), so B_{1,1} \ core has card 1!
  have hmid_diff : (blockSet 1 1 x.1 \ coreTrueSet x.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset (coreTrueSet_subset_blockSet x.1 1 1), blockSet_card x 1 1]
    exact by unfold coreSum at hc4; omega
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hmid_diff
  have hu_mem : u ∈ blockSet 1 1 x.1 \ coreTrueSet x.1 := by rw [hu_eq]; exact Finset.mem_singleton_self u
  simp only [Finset.mem_sdiff, blockSet, coreTrueSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_one] at hu_mem
  have hu_ring : u.1.val = 1 ∨ u.1.val = m + 2 ∨ u.2.val = 1 ∨ u.2.val = m + 2 := by
    rcases hu_mem with ⟨⟨h1, h2, h3, h4, ht⟩, hnot⟩
    by_contra hnone; push Not at hnone
    exact hnot ⟨by omega, by omega, by omega, by omega, ht⟩
  have hcase_top : ∀ (y : ValidRect (m + 4) (m + 4)), coreSum y.1 = 4 →
      ∀ u0 : Fin (m + 4) × Fin (m + 4), blockSet 1 1 y.1 \ coreTrueSet y.1 = {u0} → u0.1.val = 1 → False := by
    intro y hyc4 u0 hu0_eq hu0_r
    have hdiff20 : (blockSet 2 0 y.1 \ coreTrueSet y.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (coreTrueSet_subset_blockSet y.1 2 0), blockSet_card y 2 0]; unfold coreSum at hyc4; omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hdiff20
    have hp_mem : p ∈ blockSet 2 0 y.1 \ coreTrueSet y.1 := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_b := (Finset.mem_sdiff.mp hp_mem).1
    have hp_nc := (Finset.mem_sdiff.mp hp_mem).2
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_two, Fin.val_zero] at hp_b
    obtain ⟨q, hadj, hq⟩ := y.2.2 p
    rw [hp_b.2.2.2.2] at hq
    have hpq_ne : p ≠ q := by
      intro heq; subst heq; rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
    -- Case 1: q ∈ coreTrueSet y.1 -> then p is adjacent to a cell in core, so p ∈ B_{1, 1} \ core = {u0} -> p.1 = 1, contradicts p.1 ≥ 2!
    by_cases hqc : q ∈ coreTrueSet y.1
    · simp only [coreTrueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hqc
      have hp11 : p ∈ blockSet 1 1 y.1 \ coreTrueSet y.1 := by
        refine Finset.mem_sdiff.mpr ⟨?_, hp_nc⟩
        simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_one]
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · have := congrArg Fin.val h1; exact ⟨by omega, by omega, by omega, by omega, hp_b.2.2.2.2⟩
        · have := congrArg Fin.val h1; exact ⟨by omega, by omega, by omega, by omega, hp_b.2.2.2.2⟩
        · have := congrArg Fin.val h1; exact ⟨by omega, by omega, by omega, by omega, hp_b.2.2.2.2⟩
        · have := congrArg Fin.val h1; exact ⟨by omega, by omega, by omega, by omega, hp_b.2.2.2.2⟩
      rw [hu0_eq, Finset.mem_singleton] at hp11
      rw [hp11] at hp_b; omega
    · -- Case 2: q ∉ coreTrueSet y.1!
      -- Could q ∈ blockSet 2 0 y.1? Then q ∈ B_{2, 0} \ core = {p}, contradicting p ≠ q!
      have hq_not20 : q ∉ blockSet 2 0 y.1 := by
        intro hq20
        have hqm : q ∈ blockSet 2 0 y.1 \ coreTrueSet y.1 := Finset.mem_sdiff.mpr ⟨hq20, hqc⟩
        rw [hp_eq, Finset.mem_singleton] at hqm
        exact hpq_ne hqm.symm
      -- Since p ∈ B_{2, 0} = [2..m+3] × [0..m+1] and q ∉ B_{2, 0} and AdjRect p q:
      -- EITHER (q.1 = 1 ∧ p.1 = 2 ∧ q.2 = p.2 ≤ m+1) OR (q.2 = m+2 ∧ p.2 = m+1 ∧ q.1 = p.1 ≥ 2)!
      have hq_out : (q.1.val = 1 ∧ p.1.val = 2 ∧ q.2.val ≤ m + 1) ∨ (q.2.val = m + 2 ∧ p.2.val = m + 1 ∧ 2 ≤ q.1.val) := by
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · have h1' := congrArg Fin.val h1
          by_cases hlt : q.2.val < m + 2
          · exfalso; apply hq_not20; simp [blockSet, hq]; omega
          · right; omega
        · have h1' := congrArg Fin.val h1
          exfalso; apply hq_not20; simp [blockSet, hq]; omega
        · have h1' := congrArg Fin.val h1
          exfalso; apply hq_not20; simp [blockSet, hq]; have := q.1.isLt; omega
        · have h1' := congrArg Fin.val h1
          by_cases hge : 2 ≤ q.1.val
          · exfalso; apply hq_not20; simp [blockSet, hq]; have := q.1.isLt; omega
          · left; omega
      rcases hq_out with ⟨hq1, hp1_eq, hq2⟩ | ⟨hq2, hp2_eq, hq1⟩
      · -- q = (1, p.2), p = (2, p.2), p.2 ≤ m+1 -> BOTH p and q lie in B_{1, 0} \ core -> card ≥ 6 > 5!
        have hsub : insert p (insert q (coreTrueSet y.1)) ⊆ blockSet 1 0 y.1 := by
          intro w hw; simp only [Finset.mem_insert] at hw
          rcases hw with rfl | rfl | hw
          · simp [mem_blockSet, hp_b.2.2.2.2]; omega
          · simp [mem_blockSet, hq]; omega
          · exact coreTrueSet_subset_blockSet y.1 1 0 hw
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hp_nc]), Finset.card_insert_of_notMem hqc, blockSet_card y 1 0] at hc
        unfold coreSum at hyc4; omega
      · -- q = (p.1, m+2), p = (p.1, m+1), p.1 ≥ 2 -> BOTH p and q lie in B_{2, 1} \ core -> card ≥ 6 > 5!
        have hp1_lt := p.1.isLt; have hq1_lt := q.1.isLt
        have hsub : insert p (insert q (coreTrueSet y.1)) ⊆ blockSet 2 1 y.1 := by
          intro w hw; simp only [Finset.mem_insert] at hw
          rcases hw with rfl | rfl | hw
          · simp [mem_blockSet, hp_b.2.2.2.2]; omega
          · simp [mem_blockSet, hq]; omega
          · exact coreTrueSet_subset_blockSet y.1 2 1 hw
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hp_nc]), Finset.card_insert_of_notMem hqc, blockSet_card y 2 1] at hc
        unfold coreSum at hyc4; omega
  -- Now dispatch all 4 cases of hu_ring via D4 symmetries!
  have hcore_trans : ∀ y : ValidRect (m + 4) (m + 4), coreSum (validRectTranspose y).1 = coreSum y.1 := by
    intro y; unfold coreSum
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [mem_coreTrueSet, validRectTranspose_apply] at hp ⊢
      exact ⟨hp.2.2.1, hp.2.2.2.1, hp.1, hp.2.1, hp.2.2.2.2⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [mem_coreTrueSet, validRectTranspose_apply] at hq ⊢
      exact ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, hq.2.2.2.2⟩
  have hcore_vflip : ∀ y : ValidRect (m + 4) (m + 4), coreSum (validRectVFlip (by omega) y).1 = coreSum y.1 := by
    intro y; unfold coreSum
    refine Finset.card_bij (fun p _ => (p.1.rev, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_coreTrueSet, validRectVFlip_apply, Fin.val_rev] at hp ⊢
      have := p.1.isLt; exact ⟨by omega, by omega, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (Fin.rev_inj.mp (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
    · intro q hq; refine ⟨(q.1.rev, q.2), ?_, by simp⟩
      simp only [mem_coreTrueSet, validRectVFlip_apply, Fin.val_rev, Fin.rev_rev] at hq ⊢
      have := q.1.isLt; exact ⟨by omega, by omega, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩
  rcases hu_ring with hr1 | hrm | hc1 | hcm
  · exact hcase_top x hc4 u hu_eq hr1
  · refine hcase_top (validRectVFlip (by omega) x) ((hcore_vflip x).trans hc4) (u.1.rev, u.2) ?_ (by simp [Fin.val_rev]; omega)
    ext p
    have hiff : p ∈ blockSet 1 1 (validRectVFlip (by omega) x).1 \ coreTrueSet (validRectVFlip (by omega) x).1 ↔
        (p.1.rev, p.2) ∈ blockSet 1 1 x.1 \ coreTrueSet x.1 := by
      simp only [Finset.mem_sdiff, mem_blockSet, mem_coreTrueSet, validRectVFlip_apply, Fin.val_one, Fin.val_rev]
      have := p.1.isLt; constructor <;> rintro ⟨⟨a1, a2, a3, a4, a5⟩, hn⟩ <;> refine ⟨⟨by omega, by omega, a3, a4, a5⟩, ?_⟩ <;>
        intro h <;> apply hn <;> exact ⟨by omega, by omega, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    rw [hiff, hu_eq, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · intro h; exact Prod.ext (Fin.rev_inj.mp (by rw [Fin.rev_rev]; exact (Prod.mk.inj h).1)) (Prod.mk.inj h).2
    · intro h; rw [h]; simp
  · refine hcase_top (validRectTranspose x) ((hcore_trans x).trans hc4) (u.2, u.1) ?_ hc1
    ext p
    have hiff : p ∈ blockSet 1 1 (validRectTranspose x).1 \ coreTrueSet (validRectTranspose x).1 ↔
        (p.2, p.1) ∈ blockSet 1 1 x.1 \ coreTrueSet x.1 := by
      simp only [Finset.mem_sdiff, mem_blockSet, mem_coreTrueSet, validRectTranspose_apply, Fin.val_one]
      tauto
    rw [hiff, hu_eq, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · intro h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro h; rw [h]
  · let y := validRectVFlip (by omega) (validRectTranspose x)
    have hyc4 : coreSum y.1 = 4 := (hcore_vflip (validRectTranspose x)).trans ((hcore_trans x).trans hc4)
    refine hcase_top y hyc4 (u.2.rev, u.1) ?_ (by simp [Fin.val_rev]; omega)
    ext p
    have hiff : p ∈ blockSet 1 1 y.1 \ coreTrueSet y.1 ↔ (p.2, p.1.rev) ∈ blockSet 1 1 x.1 \ coreTrueSet x.1 := by
      simp only [y, Finset.mem_sdiff, mem_blockSet, mem_coreTrueSet, validRectVFlip_apply, validRectTranspose_apply,
        Fin.val_one, Fin.val_rev]
      have := p.1.isLt
      constructor
      · rintro ⟨⟨a1, a2, a3, a4, a5⟩, hn⟩
        refine ⟨⟨a3, a4, by omega, by omega, a5⟩, ?_⟩
        intro h; apply hn; exact ⟨by omega, by omega, h.1, h.2.1, h.2.2.2.2⟩
      · rintro ⟨⟨a1, a2, a3, a4, a5⟩, hn⟩
        refine ⟨⟨by omega, by omega, a1, a2, a5⟩, ?_⟩
        intro h; apply hn; exact ⟨h.2.2.1, h.2.2.2.1, by omega, by omega, h.2.2.2.2⟩
    rw [hiff, hu_eq, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · intro h; exact Prod.ext (Fin.rev_inj.mp (by rw [Fin.rev_rev]; exact (Prod.mk.inj h).2)) (Prod.mk.inj h).1
    · intro h; rw [h]; simp


def GridAdj (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

instance (p q : ℕ × ℕ) : Decidable (GridAdj p q) := by
  unfold GridAdj; exact inferInstance

lemma gridAdj_symm {p q : ℕ × ℕ} (h : GridAdj p q) : GridAdj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma gridAdj_ne {p q : ℕ × ℕ} (h : GridAdj p q) : p ≠ q := by
  intro heq; subst heq; rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

def NoIsoNat (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∃ q ∈ S, GridAdj p q

instance (S : Finset (ℕ × ℕ)) : Decidable (NoIsoNat S) := by
  unfold NoIsoNat; exact inferInstance

def layer (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => if u ∈ S then {u} else ∅
  | k + 1 => layer S u k ∪ S.filter (fun w => ∃ x ∈ layer S u k, GridAdj x w)

lemma layer_subset (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) : ∀ k, layer S u k ⊆ S
  | 0 => by
      intro x hx; simp only [layer] at hx
      split_ifs at hx with hu
      · rw [Finset.mem_singleton] at hx; exact hx ▸ hu
      · simp at hx
  | k + 1 => by
      intro x hx; simp only [layer, Finset.mem_union, Finset.mem_filter] at hx
      rcases hx with h | ⟨h, _⟩
      · exact layer_subset S u k h
      · exact h

lemma layer_mono_succ (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) (k : ℕ) :
    layer S u k ⊆ layer S u (k + 1) := by
  intro x hx; simp only [layer, Finset.mem_union]; exact Or.inl hx

lemma layer_mono (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) {j k : ℕ} (h : j ≤ k) :
    layer S u j ⊆ layer S u k := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (layer_mono_succ S u _)

lemma mem_layer_zero {S : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} :
    v ∈ layer S u 0 ↔ u ∈ S ∧ v = u := by
  simp only [layer]
  split_ifs with hu <;> simp [hu]

lemma mem_layer_succ {S : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} {k : ℕ} :
    v ∈ layer S u (k + 1) ↔ v ∈ layer S u k ∨ (v ∈ S ∧ ∃ x ∈ layer S u k, GridAdj x v) := by
  simp [layer]

lemma mem_layer_one {S : Finset (ℕ × ℕ)} {u v : ℕ × ℕ} :
    v ∈ layer S u 1 ↔ u ∈ S ∧ v ∈ S ∧ (v = u ∨ GridAdj u v) := by
  rw [mem_layer_succ]
  simp only [mem_layer_zero]
  constructor
  · rintro (⟨hu, rfl⟩ | ⟨hv, x, ⟨hu, rfl⟩, hadj⟩)
    · exact ⟨hu, hu, Or.inl rfl⟩
    · exact ⟨hu, hv, Or.inr hadj⟩
  · rintro ⟨hu, hv, rfl | hadj⟩
    · exact Or.inl ⟨hu, rfl⟩
    · exact Or.inr ⟨hv, u, ⟨hu, rfl⟩, hadj⟩

lemma layer_add (S : Finset (ℕ × ℕ)) (u v : ℕ × ℕ) (j : ℕ) :
    ∀ k, v ∈ layer S u (j + k) ↔ ∃ x ∈ layer S u j, v ∈ layer S x k
  | 0 => by
      simp only [Nat.add_zero, mem_layer_zero]
      constructor
      · intro hv; exact ⟨v, hv, layer_subset S u j hv, rfl⟩
      · rintro ⟨x, hx, _, rfl⟩; exact hx
  | k + 1 => by
      rw [← Nat.add_assoc]
      simp only [layer, Finset.mem_union, Finset.mem_filter]
      rw [layer_add S u v j k]
      constructor
      · rintro (⟨x, hx, hvk⟩ | ⟨hvS, w, hw, hadj⟩)
        · exact ⟨x, hx, Or.inl hvk⟩
        · rw [layer_add S u w j k] at hw
          rcases hw with ⟨x, hx, hwk⟩
          exact ⟨x, hx, Or.inr ⟨hvS, w, hwk, hadj⟩⟩
      · rintro ⟨x, hx, hvk | ⟨hvS, w, hwk, hadj⟩⟩
        · exact Or.inl ⟨x, hx, hvk⟩
        · exact Or.inr ⟨hvS, w, (layer_add S u w j k).mpr ⟨x, hx, hwk⟩, hadj⟩

lemma layer_symm (S : Finset (ℕ × ℕ)) : ∀ k u v, v ∈ layer S u k ↔ u ∈ layer S v k
  | 0, u, v => by simp only [mem_layer_zero]; constructor <;> rintro ⟨h, rfl⟩ <;> exact ⟨h, rfl⟩
  | k + 1, u, v => by
      have h1 : k + 1 = 1 + k := by omega
      rw [h1, layer_add]
      constructor
      · rintro ⟨x, hx, hvx⟩
        have hxv : x ∈ layer S v k := (layer_symm S k x v).mp hvx
        have hux : u ∈ layer S x 1 := by
          rw [mem_layer_one] at hx ⊢
          rcases hx with ⟨hu, hxS, rfl | hadj⟩
          · exact ⟨hxS, hu, Or.inl rfl⟩
          · exact ⟨hxS, hu, Or.inr (gridAdj_symm hadj)⟩
        rw [Nat.add_comm 1 k, layer_add]
        exact ⟨x, hxv, hux⟩
      · intro hu
        rw [Nat.add_comm 1 k, layer_add] at hu
        rcases hu with ⟨x, hxv, hux⟩
        have hvx : v ∈ layer S x k := (layer_symm S k v x).mp hxv
        have hxu : x ∈ layer S u 1 := by
          rw [mem_layer_one] at hux ⊢
          rcases hux with ⟨hxS, huS, rfl | hadj⟩
          · exact ⟨huS, hxS, Or.inl rfl⟩
          · exact ⟨huS, hxS, Or.inr (gridAdj_symm hadj)⟩
        exact ⟨x, hxu, hvx⟩

lemma layer_stab (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) (k : ℕ)
    (h : layer S u k = layer S u (k + 1)) : ∀ t, layer S u (k + t) = layer S u k
  | 0 => rfl
  | t + 1 => by
      have ih := layer_stab S u k h t
      rw [← Nat.add_assoc]
      ext w
      simp only [layer, Finset.mem_union, Finset.mem_filter, ih]
      have h' : w ∈ layer S u (k + 1) ↔ w ∈ layer S u k := by rw [h]
      simp only [layer, Finset.mem_union, Finset.mem_filter] at h'
      exact h'

lemma layer_dist_bound (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) :
    ∀ k p, p ∈ layer S u k → p.1 ≤ u.1 + k ∧ u.1 ≤ p.1 + k ∧ p.2 ≤ u.2 + k ∧ u.2 ≤ p.2 + k
  | 0, p, hp => by
      rw [mem_layer_zero] at hp; rcases hp with ⟨_, rfl⟩; omega
  | k + 1, p, hp => by
      simp only [layer, Finset.mem_union, Finset.mem_filter] at hp
      rcases hp with h | ⟨_, w, hw, hadj⟩
      · have ih := layer_dist_bound S u k p h; omega
      · have ih := layer_dist_bound S u k w hw
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega

lemma layer_card_ge_or_eq (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) (hu : u ∈ S) :
    ∀ k, (∀ j < k, layer S u j ≠ layer S u (j + 1)) → k + 1 ≤ (layer S u k).card
  | 0, _ => by simp [layer, hu]
  | k + 1, hne => by
      have ih := layer_card_ge_or_eq S u hu k (fun j hj => hne j (by omega))
      have hss : layer S u k ⊂ layer S u (k + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨layer_mono_succ S u k, hne k (by omega)⟩
      have hlt := Finset.card_lt_card hss
      omega

lemma layer_stab_of_card (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) (hu : u ∈ S) :
    layer S u (S.card - 1) = layer S u S.card := by
  by_contra hne
  have hall : ∀ j < S.card, layer S u j ≠ layer S u (j + 1) := by
    intro j hj heq
    have h1 := layer_stab S u j heq (S.card - 1 - j)
    have h2 := layer_stab S u j heq (S.card - j)
    have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
    rw [show j + (S.card - 1 - j) = S.card - 1 by omega] at h1
    rw [show j + (S.card - j) = S.card by omega] at h2
    exact hne (h1.trans h2.symm)
  have hge := layer_card_ge_or_eq S u hu S.card hall
  have hle := Finset.card_le_card (layer_subset S u S.card)
  omega

lemma layer_eq_at_card_sub_one (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) (hu : u ∈ S) (N : ℕ)
    (hN : layer S u N = S) : layer S u (S.card - 1) = S := by
  have hst := layer_stab_of_card S u hu
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  by_cases hle : N ≤ S.card - 1
  · exact Finset.Subset.antisymm (layer_subset S u _) (fun x hx => layer_mono S u hle (by rw [hN]; exact hx))
  · have hge := layer_stab S u (S.card - 1)
      (by rw [show S.card - 1 + 1 = S.card by omega]; exact hst) (N - (S.card - 1))
    rw [show S.card - 1 + (N - (S.card - 1)) = N by omega, hN] at hge
    exact hge.symm

def IsConn (S : Finset (ℕ × ℕ)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, layer S u (S.card - 1) = S

instance (S : Finset (ℕ × ℕ)) : Decidable (IsConn S) := by
  unfold IsConn; exact inferInstance

lemma isConn_iff_exists (S : Finset (ℕ × ℕ)) :
    IsConn S ↔ ∃ u ∈ S, ∃ N, layer S u N = S := by
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩; exact ⟨u, hu, S.card - 1, h u hu⟩
  · rintro ⟨u, hu, N, hN⟩
    refine ⟨⟨u, hu⟩, fun v hv => ?_⟩
    apply layer_eq_at_card_sub_one S v hv (N + N)
    apply Finset.Subset.antisymm (layer_subset S v _)
    intro w hw
    rw [layer_add]
    have hvu : v ∈ layer S u N := hN.symm ▸ hv
    have huv : u ∈ layer S v N := (layer_symm S N u v).mp hvu
    have hwu : w ∈ layer S u N := hN.symm ▸ hw
    exact ⟨u, huv, hwu⟩

lemma isConn_exists_erase {S : Finset (ℕ × ℕ)} (hconn : IsConn S) (h2 : 2 ≤ S.card) :
    ∃ v ∈ S, IsConn (S.erase v) := by
  rcases hconn with ⟨⟨u, hu⟩, hall⟩
  have hfull : ∃ k, layer S u k = S := ⟨S.card - 1, hall u hu⟩
  classical
  let k := Nat.find hfull
  have hk_eq : layer S u k = S := Nat.find_spec hfull
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', layer, if_pos hu] at hk_eq
    have := congrArg Finset.card hk_eq
    simp at this; omega
  have hkm1_ne : layer S u (k - 1) ≠ S := Nat.find_min hfull (by omega)
  have hdiff_ne : (S \ layer S u (k - 1)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hkm1_ne (Finset.Subset.antisymm (layer_subset S u _) hemp)
  obtain ⟨v, hv⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hv
  have huv_ne : u ≠ v := by
    intro heq; apply hv.2
    have : u ∈ layer S u 0 := mem_layer_zero.mpr ⟨hu, rfl⟩
    exact layer_mono S u (Nat.zero_le _) (heq ▸ this)
  have hlayer_eq : ∀ j ≤ k - 1, layer (S.erase v) u j = layer S u j := by
    intro j hj
    induction j with
    | zero =>
        simp only [layer, Finset.mem_erase, huv_ne, hu, and_self, ne_eq, not_false_eq_true, if_pos]
    | succ j ih =>
        have ih' := ih (by omega)
        ext w
        simp only [layer, Finset.mem_union, Finset.mem_filter, ih', Finset.mem_erase]
        constructor
        · rintro (h | ⟨⟨_, hwS⟩, x, hx, hadj⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hwS, x, hx, hadj⟩
        · rintro (h | ⟨hwS, x, hx, hadj⟩)
          · exact Or.inl h
          · right
            refine ⟨⟨?_, hwS⟩, x, hx, hadj⟩
            intro hwv
            apply hv.2
            have : v ∈ layer S u (j + 1) := by
              rw [← hwv]
              simp only [layer, Finset.mem_union, Finset.mem_filter]
              exact Or.inr ⟨hwS, x, hx, hadj⟩
            exact layer_mono S u hj this
  refine ⟨v, hv.1, (isConn_iff_exists _).mpr ⟨u, Finset.mem_erase.mpr ⟨huv_ne, hu⟩, k, ?_⟩⟩
  apply Finset.Subset.antisymm (layer_subset (S.erase v) u k)
  intro w hw
  have hwS : w ∈ S := (Finset.mem_erase.mp hw).2
  have hwk : w ∈ layer S u k := hk_eq.symm ▸ hwS
  rw [show k = (k - 1) + 1 by omega] at hwk ⊢
  simp only [layer, Finset.mem_union, Finset.mem_filter] at hwk ⊢
  rw [hlayer_eq (k - 1) le_rfl]
  rcases hwk with h | ⟨_, x, hx, hadj⟩
  · exact Or.inl h
  · exact Or.inr ⟨hw, x, hx, hadj⟩

lemma layer_no_exit (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ) (hu : u ∈ S) :
    ∀ p ∈ layer S u (S.card - 1), ∀ q ∈ S, GridAdj p q → q ∈ layer S u (S.card - 1) := by
  intro p hp q hq hadj
  have hst := layer_stab_of_card S u hu
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  rw [hst, show S.card = (S.card - 1) + 1 by omega]
  simp only [layer, Finset.mem_union, Finset.mem_filter]
  exact Or.inr ⟨hq, p, hp, hadj⟩

lemma isConn_of_noIso_card_le_three {D : Finset (ℕ × ℕ)} (hni : NoIsoNat D)
    (hne : D.Nonempty) (hle : D.card ≤ 3) : IsConn D := by
  obtain ⟨u, hu⟩ := hne
  let C := layer D u (D.card - 1)
  have hCsub : C ⊆ D := layer_subset D u _
  have huC : u ∈ C := layer_mono D u (Nat.zero_le _) (mem_layer_zero.mpr ⟨hu, rfl⟩)
  obtain ⟨v, hvD, huv⟩ := hni u hu
  have hvC : v ∈ C := layer_no_exit D u hu u huC v hvD huv
  have h2C : 2 ≤ C.card := by
    have hsub : ({u, v} : Finset (ℕ × ℕ)) ⊆ C := by
      intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (gridAdj_ne huv)] at hc; exact hc
  by_cases hCD : C = D
  · exact (isConn_iff_exists D).mpr ⟨u, hu, D.card - 1, hCD⟩
  · exfalso
    have hdiff_ne : (D \ C).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hCD (Finset.Subset.antisymm hCsub hemp)
    obtain ⟨w, hw⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hw
    obtain ⟨z, hzD, hwz⟩ := hni w hw.1
    have hz_notC : z ∉ C := by
      intro hzC; exact hw.2 (layer_no_exit D u hu z hzC w hw.1 (gridAdj_symm hwz))
    have h2D : 2 ≤ (D \ C).card := by
      have hsub : ({w, z} : Finset (ℕ × ℕ)) ⊆ D \ C := by
        intro a ha; simp at ha; rcases ha with rfl | rfl
        · exact Finset.mem_sdiff.mpr hw
        · exact Finset.mem_sdiff.mpr ⟨hzD, hz_notC⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (gridAdj_ne hwz)] at hc; exact hc
    have hsum := Finset.card_sdiff_of_subset hCsub
    omega

lemma noIso_of_isConn_ge_two {S : Finset (ℕ × ℕ)} (hconn : IsConn S) (h2 : 2 ≤ S.card) :
    NoIsoNat S := by
  intro p hp
  have hfull := hconn.2 p hp
  have hne : layer S p 1 ≠ layer S p 0 := by
    intro heq
    have hst := layer_stab S p 0 heq.symm (S.card - 1)
    rw [Nat.zero_add, hfull, layer, if_pos hp] at hst
    have := congrArg Finset.card hst
    simp at this; omega
  have hdiff : (layer S p 1 \ layer S p 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hemp (layer_mono_succ S p 0))
  obtain ⟨q, hq⟩ := hdiff
  rw [Finset.mem_sdiff, mem_layer_one, mem_layer_zero] at hq
  rcases hq with ⟨⟨_, hqS, rfl | hadj⟩, hnot⟩
  · exfalso; exact hnot ⟨hp, rfl⟩
  · exact ⟨q, hqS, hadj⟩

-- ### Part 2: Bitmask & Point-List Representation of `[0..4] × [0..4]` Shapes

lemma sum_pow2_lt (P : ℕ → Bool) :
    ∀ n, (Finset.range n).sum (fun i => if P i then 2 ^ i else 0) < 2 ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have ih := sum_pow2_lt P n
      split_ifs <;> omega

lemma testBit_add_pow2 {a n k : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit k = if k = n then true else a.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hkn : k = n
  · subst hkn; simp only [ite_true]
    have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha]
    rw [hdiv]; decide
  · simp only [hkn, ite_false]
    by_cases hlt : k < n
    · have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : (a + 2 ^ n) / 2 ^ k = a / 2 ^ k + 2 ^ (n - k) := by
        rw [hpow, Nat.mul_comm (2 ^ k), Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      have heven : 2 ^ (n - k) % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, n - k = t + 1 := ⟨n - k - 1, by omega⟩
        rw [ht, Nat.pow_succ]; omega
      rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    · have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : (a + 2 ^ n) / 2 ^ k = 0 := Nat.div_eq_of_lt (by rw [Nat.pow_succ] at hle; omega)
      have h2 : a / 2 ^ k = 0 := Nat.div_eq_of_lt (by rw [Nat.pow_succ] at hle; omega)
      rw [h1, h2]

lemma testBit_sum_pow2 (P : ℕ → Bool) :
    ∀ n k, ((Finset.range n).sum (fun i => if P i then 2 ^ i else 0)).testBit k =
      (decide (k < n) && P k)
  | 0, k => by simp
  | n + 1, k => by
      rw [Finset.sum_range_succ]
      have ih := testBit_sum_pow2 P n k
      have hlt := sum_pow2_lt P n
      by_cases hPn : P n = true
      · rw [if_pos hPn, testBit_add_pow2 hlt, ih]
        by_cases hkn : k = n
        · subst hkn; simp [hPn]
        · simp only [hkn, ite_false]
          by_cases hlt' : k < n
          · have : k < n + 1 := by omega
            simp [hlt', this]
          · have : ¬ k < n + 1 := by omega
            simp [hlt', this]
      · have hPf : P n = false := Bool.eq_false_iff.mpr hPn
        rw [if_neg hPn, Nat.add_zero, ih]
        by_cases hkn : k = n
        · subst hkn; simp [hPf]
        · by_cases hlt' : k < n
          · have : k < n + 1 := by omega
            simp [hlt', this]
          · have : ¬ k < n + 1 := by omega
            simp [hlt', this]

def maskBit (m k : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div m (2 ^ k)) 2) 1

lemma maskBit_eq_testBit (m k : ℕ) : maskBit m k = m.testBit k := by
  rw [maskBit, Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]
  rfl

def maskPts5 (m : ℕ) : List (ℕ × ℕ) :=
  (List.range 25).filterMap fun k => if maskBit m k then some (k / 5, k % 5) else none

lemma mem_maskPts5 {m : ℕ} {p : ℕ × ℕ} :
    p ∈ maskPts5 m ↔ p.1 < 5 ∧ p.2 < 5 ∧ m.testBit (5 * p.1 + p.2) = true := by
  simp only [maskPts5, List.mem_filterMap, List.mem_range, maskBit_eq_testBit]
  constructor
  · rintro ⟨k, hk, h⟩
    split_ifs at h with hb
    injection h with hp; subst hp
    refine ⟨by omega, by omega, ?_⟩
    simpa [show 5 * (k / 5) + k % 5 = k by omega] using hb
  · rintro ⟨h1, h2, hb⟩
    refine ⟨5 * p.1 + p.2, by omega, ?_⟩
    rw [if_pos hb]
    exact congrArg some (Prod.ext (by omega) (by omega))

lemma nodup_maskPts5 (m : ℕ) : (maskPts5 m).Nodup := by
  unfold maskPts5
  refine List.Nodup.filterMap (fun a b p ha hb => ?_) (List.nodup_range)
  split_ifs at ha with h1
  · split_ifs at hb with h2
    · injection ha with ha'; injection hb with hb'
      have hab := ha'.trans hb'.symm
      have hdiv : a / 5 = b / 5 := congrArg Prod.fst hab
      have hmod : a % 5 = b % 5 := congrArg Prod.snd hab
      omega
    · cases hb
  · cases ha

def ofMask5 (m : ℕ) : Finset (ℕ × ℕ) := (maskPts5 m).toFinset

lemma mem_ofMask5 {m : ℕ} {p : ℕ × ℕ} :
    p ∈ ofMask5 m ↔ p.1 < 5 ∧ p.2 < 5 ∧ m.testBit (5 * p.1 + p.2) = true := by
  rw [ofMask5, List.mem_toFinset, mem_maskPts5]

lemma card_ofMask5 (m : ℕ) : (ofMask5 m).card = (maskPts5 m).length :=
  List.toFinset_card_of_nodup (nodup_maskPts5 m)

def toMask5 (S : Finset (ℕ × ℕ)) : ℕ :=
  (Finset.range 25).sum (fun k => if decide ((k / 5, k % 5) ∈ S) then 2 ^ k else 0)

lemma ofMask5_toMask5 {S : Finset (ℕ × ℕ)} (hb : ∀ p ∈ S, p.1 < 5 ∧ p.2 < 5) :
    ofMask5 (toMask5 S) = S := by
  ext p
  rw [mem_ofMask5]; unfold toMask5; rw [testBit_sum_pow2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hlt : 5 * p.1 + p.2 < 25 := by omega
    simp only [hlt, decide_true, Bool.true_and, decide_eq_true_eq] at h3
    rw [show (5 * p.1 + p.2) / 5 = p.1 by omega, show (5 * p.1 + p.2) % 5 = p.2 by omega] at h3
    exact h3
  · intro hp
    have ⟨h1, h2⟩ := hb p hp
    refine ⟨h1, h2, ?_⟩
    simp [show 5 * p.1 + p.2 < 25 by omega, show (5 * p.1 + p.2) / 5 = p.1 by omega,
      show (5 * p.1 + p.2) % 5 = p.2 by omega, hp]

lemma toMask5_ofMask5 {m : ℕ} (hm : m < 2 ^ 25) : toMask5 (ofMask5 m) = m := by
  apply Nat.eq_of_testBit_eq; intro k
  unfold toMask5; rw [testBit_sum_pow2]
  by_cases hlt : k < 25
  · simp only [hlt, decide_true, Bool.true_and, mem_ofMask5]
    simp [show k / 5 < 5 by omega, show k % 5 < 5 by omega, show 5 * (k / 5) + k % 5 = k by omega]
  · simp only [hlt, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))

def maskFromPts (pts : List (ℕ × ℕ)) : ℕ :=
  ((List.range 25).map (fun k =>
    if pts.any (fun p => Nat.beq p.1 (k / 5) && Nat.beq p.2 (k % 5)) then 2 ^ k else 0)).sum

lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → ℕ) : (l.map f).sum = l.toFinset.sum f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

lemma maskFromPts_eq_toMask5 (pts : List (ℕ × ℕ)) : maskFromPts pts = toMask5 pts.toFinset := by
  unfold maskFromPts toMask5
  rw [list_map_sum_eq_toFinset_sum List.nodup_range]
  have hr : (List.range 25).toFinset = Finset.range 25 := by ext x; simp
  rw [hr]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hiff : (pts.any fun p => Nat.beq p.1 (k / 5) && Nat.beq p.2 (k % 5)) = true ↔
      (k / 5, k % 5) ∈ pts.toFinset := by
    simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, List.mem_toFinset]
    constructor
    · rintro ⟨⟨a, b⟩, hp, rfl, rfl⟩; exact hp
    · intro hp; exact ⟨(k / 5, k % 5), hp, rfl, rfl⟩
  by_cases h : (k / 5, k % 5) ∈ pts.toFinset
  · rw [if_pos (hiff.mpr h), if_pos (decide_eq_true h)]
  · rw [if_neg (fun ht => h (hiff.mp ht)), if_neg (by simp [h])]

-- ### Part 3: Translation & Normalization of Finite Grid Subsets

def minRow (S : Finset (ℕ × ℕ)) (h : S.Nonempty) : ℕ :=
  (S.image Prod.fst).min' (h.image Prod.fst)

def minCol (S : Finset (ℕ × ℕ)) (h : S.Nonempty) : ℕ :=
  (S.image Prod.snd).min' (h.image Prod.snd)

def maxRow (S : Finset (ℕ × ℕ)) (h : S.Nonempty) : ℕ :=
  (S.image Prod.fst).max' (h.image Prod.fst)

def maxCol (S : Finset (ℕ × ℕ)) (h : S.Nonempty) : ℕ :=
  (S.image Prod.snd).max' (h.image Prod.snd)

lemma minRow_le {S : Finset (ℕ × ℕ)} (h : S.Nonempty) {p : ℕ × ℕ} (hp : p ∈ S) :
    minRow S h ≤ p.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hp)

lemma minCol_le {S : Finset (ℕ × ℕ)} (h : S.Nonempty) {p : ℕ × ℕ} (hp : p ∈ S) :
    minCol S h ≤ p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hp)

lemma le_maxRow {S : Finset (ℕ × ℕ)} (h : S.Nonempty) {p : ℕ × ℕ} (hp : p ∈ S) :
    p.1 ≤ maxRow S h := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hp)

lemma le_maxCol {S : Finset (ℕ × ℕ)} (h : S.Nonempty) {p : ℕ × ℕ} (hp : p ∈ S) :
    p.2 ≤ maxCol S h := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd hp)

lemma exists_eq_minRow {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    ∃ p ∈ S, p.1 = minRow S h := by
  simpa [minRow, Finset.mem_image] using Finset.min'_mem (S.image Prod.fst) (h.image Prod.fst)

lemma exists_eq_minCol {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    ∃ p ∈ S, p.2 = minCol S h := by
  simpa [minCol, Finset.mem_image] using Finset.min'_mem (S.image Prod.snd) (h.image Prod.snd)

lemma exists_eq_maxRow {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    ∃ p ∈ S, p.1 = maxRow S h := by
  simpa [maxRow, Finset.mem_image] using Finset.max'_mem (S.image Prod.fst) (h.image Prod.fst)

lemma exists_eq_maxCol {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    ∃ p ∈ S, p.2 = maxCol S h := by
  simpa [maxCol, Finset.mem_image] using Finset.max'_mem (S.image Prod.snd) (h.image Prod.snd)

def shiftSet (dr dc : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image (fun p => (p.1 + dr, p.2 + dc))

def normSet (S : Finset (ℕ × ℕ)) (h : S.Nonempty) : Finset (ℕ × ℕ) :=
  S.image (fun p => (p.1 - minRow S h, p.2 - minCol S h))

lemma shiftSet_normSet {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    shiftSet (minRow S h) (minCol S h) (normSet S h) = S := by
  ext p; simp only [shiftSet, normSet, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨a, ha, rfl⟩, hq⟩
    have hr := minRow_le h ha; have hc := minCol_le h ha
    have : a = p := Prod.ext (by have := congrArg Prod.fst hq; dsimp at this; omega)
      (by have := congrArg Prod.snd hq; dsimp at this; omega)
    exact this ▸ ha
  · intro hp
    have hr := minRow_le h hp; have hc := minCol_le h hp
    exact ⟨(p.1 - minRow S h, p.2 - minCol S h), ⟨p, hp, rfl⟩, Prod.ext (by omega) (by omega)⟩

lemma normSet_card {S : Finset (ℕ × ℕ)} (h : S.Nonempty) : (normSet S h).card = S.card := by
  unfold normSet; apply Finset.card_image_of_injOn
  intro p hp q hq heq
  have := minRow_le h hp; have := minCol_le h hp
  have := minRow_le h hq; have := minCol_le h hq
  exact Prod.ext (by have := congrArg Prod.fst heq; dsimp at this; omega)
    (by have := congrArg Prod.snd heq; dsimp at this; omega)

lemma shiftSet_card (dr dc : ℕ) (S : Finset (ℕ × ℕ)) : (shiftSet dr dc S).card = S.card := by
  unfold shiftSet; apply Finset.card_image_of_injOn
  intro p _ q _ heq
  exact Prod.ext (by have := congrArg Prod.fst heq; dsimp at this; omega)
    (by have := congrArg Prod.snd heq; dsimp at this; omega)

lemma minRow_shiftSet {S : Finset (ℕ × ℕ)} (h : S.Nonempty) (dr dc : ℕ) :
    minRow (shiftSet dr dc S) (h.image (fun p => (p.1 + dr, p.2 + dc))) = minRow S h + dr := by
  have hsh : (shiftSet dr dc S).Nonempty := h.image (fun p => (p.1 + dr, p.2 + dc))
  apply le_antisymm
  · obtain ⟨p, hp, hp_eq⟩ := exists_eq_minRow h
    have hmem : (p.1 + dr, p.2 + dc) ∈ shiftSet dr dc S := Finset.mem_image_of_mem _ hp
    have hle := minRow_le hsh hmem
    dsimp at hle; omega
  · obtain ⟨q, hq, hq_eq⟩ := exists_eq_minRow hsh
    simp only [shiftSet, Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩
    have hle := minRow_le h hp
    dsimp at hq_eq; omega

lemma minCol_shiftSet {S : Finset (ℕ × ℕ)} (h : S.Nonempty) (dr dc : ℕ) :
    minCol (shiftSet dr dc S) (h.image (fun p => (p.1 + dr, p.2 + dc))) = minCol S h + dc := by
  have hsh : (shiftSet dr dc S).Nonempty := h.image (fun p => (p.1 + dr, p.2 + dc))
  apply le_antisymm
  · obtain ⟨p, hp, hp_eq⟩ := exists_eq_minCol h
    have hmem : (p.1 + dr, p.2 + dc) ∈ shiftSet dr dc S := Finset.mem_image_of_mem _ hp
    have hle := minCol_le hsh hmem
    dsimp at hle; omega
  · obtain ⟨q, hq, hq_eq⟩ := exists_eq_minCol hsh
    simp only [shiftSet, Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩
    have hle := minCol_le h hp
    dsimp at hq_eq; omega

lemma maxRow_shiftSet {S : Finset (ℕ × ℕ)} (h : S.Nonempty) (dr dc : ℕ) :
    maxRow (shiftSet dr dc S) (h.image (fun p => (p.1 + dr, p.2 + dc))) = maxRow S h + dr := by
  have hsh : (shiftSet dr dc S).Nonempty := h.image (fun p => (p.1 + dr, p.2 + dc))
  apply le_antisymm
  · obtain ⟨q, hq, hq_eq⟩ := exists_eq_maxRow hsh
    simp only [shiftSet, Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩
    have hle := le_maxRow h hp
    dsimp at hq_eq; omega
  · obtain ⟨p, hp, hp_eq⟩ := exists_eq_maxRow h
    have hmem : (p.1 + dr, p.2 + dc) ∈ shiftSet dr dc S := Finset.mem_image_of_mem _ hp
    have hle := le_maxRow hsh hmem
    dsimp at hle; omega

lemma maxCol_shiftSet {S : Finset (ℕ × ℕ)} (h : S.Nonempty) (dr dc : ℕ) :
    maxCol (shiftSet dr dc S) (h.image (fun p => (p.1 + dr, p.2 + dc))) = maxCol S h + dc := by
  have hsh : (shiftSet dr dc S).Nonempty := h.image (fun p => (p.1 + dr, p.2 + dc))
  apply le_antisymm
  · obtain ⟨q, hq, hq_eq⟩ := exists_eq_maxCol hsh
    simp only [shiftSet, Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩
    have hle := le_maxCol h hp
    dsimp at hq_eq; omega
  · obtain ⟨p, hp, hp_eq⟩ := exists_eq_maxCol h
    have hmem : (p.1 + dr, p.2 + dc) ∈ shiftSet dr dc S := Finset.mem_image_of_mem _ hp
    have hle := le_maxCol hsh hmem
    dsimp at hle; omega

lemma normSet_shiftSet {S : Finset (ℕ × ℕ)} (h : S.Nonempty) (dr dc : ℕ) :
    normSet (shiftSet dr dc S) (h.image (fun p => (p.1 + dr, p.2 + dc))) = normSet S h := by
  ext p
  unfold normSet
  rw [minRow_shiftSet h dr dc, minCol_shiftSet h dr dc]
  simp only [shiftSet, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a.1 + dr, a.2 + dc), ⟨a, ha, rfl⟩, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

lemma normSet_eq_self_of_min_zero {S : Finset (ℕ × ℕ)} (h : S.Nonempty)
    (hr : minRow S h = 0) (hc : minCol S h = 0) : normSet S h = S := by
  ext p; simp [normSet, hr, hc]

lemma isConn_shiftSet {S : Finset (ℕ × ℕ)} (dr dc : ℕ) :
    IsConn (shiftSet dr dc S) ↔ IsConn S := by
  have hlayer : ∀ u k, layer (shiftSet dr dc S) (u.1 + dr, u.2 + dc) k =
      shiftSet dr dc (layer S u k) := by
    intro u k
    induction k with
    | zero =>
        ext p; simp only [layer, shiftSet, Finset.mem_image]
        by_cases hu : u ∈ S
        · have hu' : ∃ a ∈ S, (a.1 + dr, a.2 + dc) = (u.1 + dr, u.2 + dc) := ⟨u, hu, rfl⟩
          simp only [if_pos hu', if_pos hu, Finset.mem_singleton]
          constructor
          · rintro rfl; exact ⟨u, rfl, rfl⟩
          · rintro ⟨a, rfl, rfl⟩; rfl
        · have hu' : ¬ ∃ a ∈ S, (a.1 + dr, a.2 + dc) = (u.1 + dr, u.2 + dc) := by
            rintro ⟨a, ha, heq⟩
            have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
            have hau : a = u := Prod.ext (by omega) (by omega)
            exact hu (hau ▸ ha)
          simp [hu]
    | succ k ih =>
        ext p
        rw [mem_layer_succ, ih]
        simp only [shiftSet, Finset.mem_image, mem_layer_succ]
        constructor
        · rintro (⟨a, ha, rfl⟩ | ⟨⟨a, haS, rfl⟩, x, ⟨b, hb, rfl⟩, hadj⟩)
          · exact ⟨a, Or.inl ha, rfl⟩
          · refine ⟨a, Or.inr ⟨haS, b, hb, ?_⟩, rfl⟩
            rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> dsimp at h1 h2
            · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
            · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
            · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
            · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
        · rintro ⟨a, ha | ⟨haS, b, hb, hadj⟩, rfl⟩
          · exact Or.inl ⟨a, ha, rfl⟩
          · refine Or.inr ⟨⟨a, haS, rfl⟩, (b.1 + dr, b.2 + dc), ⟨b, hb, rfl⟩, ?_⟩
            rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
            · exact Or.inl ⟨by dsimp; omega, Or.inl (by dsimp; omega)⟩
            · exact Or.inl ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩
            · exact Or.inr ⟨by dsimp; omega, Or.inl (by dsimp; omega)⟩
            · exact Or.inr ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩
  rw [isConn_iff_exists, isConn_iff_exists]
  constructor
  · rintro ⟨p, hp, N, hN⟩
    simp only [shiftSet, Finset.mem_image] at hp
    rcases hp with ⟨u, hu, rfl⟩
    refine ⟨u, hu, N, ?_⟩
    rw [hlayer u N] at hN
    ext a
    constructor
    · intro ha; exact layer_subset S u N ha
    · intro ha
      have : (a.1 + dr, a.2 + dc) ∈ shiftSet dr dc (layer S u N) := by
        rw [hN]; exact Finset.mem_image_of_mem _ ha
      simp only [shiftSet, Finset.mem_image] at this
      rcases this with ⟨b, hb, heq⟩
      have hba : b = a := Prod.ext (by have := congrArg Prod.fst heq; dsimp at this; omega)
        (by have := congrArg Prod.snd heq; dsimp at this; omega)
      exact hba ▸ hb
  · rintro ⟨u, hu, N, hN⟩
    exact ⟨(u.1 + dr, u.2 + dc), Finset.mem_image_of_mem _ hu, N, by rw [hlayer u N, hN]⟩

lemma isConn_normSet {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    IsConn (normSet S h) ↔ IsConn S := by
  rw [← isConn_shiftSet (minRow S h) (minCol S h), shiftSet_normSet h]

lemma normSet_bound_of_isConn {S : Finset (ℕ × ℕ)} (hconn : IsConn S) :
    ∀ p ∈ normSet S hconn.1, p.1 < S.card ∧ p.2 < S.card := by
  intro p hp
  simp only [normSet, Finset.mem_image] at hp
  rcases hp with ⟨q, hq, rfl⟩
  obtain ⟨pr, hpr, hpr_eq⟩ := exists_eq_minRow hconn.1
  obtain ⟨pc, hpc, hpc_eq⟩ := exists_eq_minCol hconn.1
  have h1 := layer_dist_bound S pr (S.card - 1) q (by rw [hconn.2 pr hpr]; exact hq)
  have h2 := layer_dist_bound S pc (S.card - 1) q (by rw [hconn.2 pc hpc]; exact hq)
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr hconn.1
  dsimp; omega

-- ### Part 4: Canonical Connected Shapes `canonConn1..5` (100% Verified!)

def canonConn1 : List ℕ := [1]
def canonConn2 : List ℕ := [3, 33]
def canonConn3 : List ℕ := [7, 35, 67, 97, 98, 1057]
def canonConn4 : List ℕ := [15, 39, 71, 99, 102, 135, 195, 225, 226, 228, 1059, 1121, 1122, 2115, 2145, 2146, 3105, 3138, 33825]
def canonConn5 : List ℕ := [31, 47, 79, 103, 110, 143, 167, 199, 227, 229, 230, 236, 271, 391, 451, 481, 482, 484, 488, 1063, 1123, 1126, 1249, 1250, 1252, 2119, 2147, 2150, 2243, 2273, 2274, 2276, 3107, 3139, 3142, 3169, 3170, 3266, 3268, 4231, 4291, 4321, 4322, 4324, 6211, 6241, 6242, 7201, 7234, 7300, 33827, 33889, 33890, 35873, 35906, 67651, 67681, 67682, 68641, 68674, 99361, 100418, 1082401]

def adjPairB (p q : ℕ × ℕ) : Bool :=
  (Nat.beq p.1 q.1 && (Nat.beq (p.2 + 1) q.2 || Nat.beq (q.2 + 1) p.2)) ||
  (Nat.beq p.2 q.2 && (Nat.beq (p.1 + 1) q.1 || Nat.beq (q.1 + 1) p.1))

lemma adjPairB_eq_true (p q : ℕ × ℕ) : adjPairB p q = true ↔ GridAdj p q := by
  simp [adjPairB, GridAdj, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]

def reachPts (m : ℕ) (u : ℕ × ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => if (maskPts5 m).any (fun q => Nat.beq q.1 u.1 && Nat.beq q.2 u.2) then [u] else []
  | k + 1 =>
      let prev := reachPts m u k
      (maskPts5 m).filter fun p =>
        prev.any fun q => (Nat.beq q.1 p.1 && Nat.beq q.2 p.2) || adjPairB q p

lemma mem_reachPts (m : ℕ) (u : ℕ × ℕ) :
    ∀ k p, p ∈ reachPts m u k ↔ p ∈ layer (ofMask5 m) u k
  | 0, p => by
      simp only [reachPts, mem_layer_zero, ofMask5, List.mem_toFinset]
      have hiff : (maskPts5 m).any (fun q => Nat.beq q.1 u.1 && Nat.beq q.2 u.2) = true ↔
          u ∈ maskPts5 m := by
        simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq]
        constructor
        · rintro ⟨⟨a, b⟩, hq, rfl, rfl⟩; exact hq
        · intro hu; exact ⟨u, hu, rfl, rfl⟩
      by_cases hu : u ∈ maskPts5 m
      · rw [if_pos (hiff.mpr hu)]; simp [hu]
      · rw [if_neg (fun ht => hu (hiff.mp ht))]; simp [hu]
  | k + 1, p => by
      rw [mem_layer_succ]
      simp only [reachPts, List.mem_filter, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        Nat.beq_eq, adjPairB_eq_true, ofMask5, List.mem_toFinset]
      constructor
      · rintro ⟨hp, q, hq, ⟨h1, h2⟩ | hadj⟩
        · have : p = q := Prod.ext h1.symm h2.symm
          exact Or.inl (this ▸ (mem_reachPts m u k q).mp hq)
        · exact Or.inr ⟨hp, q, (mem_reachPts m u k q).mp hq, hadj⟩
      · rintro (hp | ⟨hp, q, hq, hadj⟩)
        · have hpM : p ∈ maskPts5 m := List.mem_toFinset.mp (layer_subset (ofMask5 m) u k hp)
          exact ⟨hpM, p, (mem_reachPts m u k p).mpr hp, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hp, q, (mem_reachPts m u k q).mpr hq, Or.inr hadj⟩

def isValidCanon (k m : ℕ) : Bool :=
  let pts := maskPts5 m
  Nat.ble m 33554431 &&
  Nat.beq pts.length k &&
  pts.any (fun p => Nat.beq p.1 0) &&
  pts.any (fun p => Nat.beq p.2 0) &&
  match pts with
  | [] => false
  | u :: _ =>
      let r := reachPts m u k
      pts.all fun p => r.any fun q => Nat.beq q.1 p.1 && Nat.beq q.2 p.2

def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictSorted (b :: rest)

def normPtsList (pts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let mr := pts.foldl (fun a p => Nat.min a p.1) 10
  let mc := pts.foldl (fun a p => Nat.min a p.2) 10
  pts.map (fun p => (p.1 - mr, p.2 - mc))

def checkStep (src tgt : List ℕ) : Bool :=
  src.all fun m =>
    let pts := (maskPts5 m).map (fun p => (p.1 + 1, p.2 + 1))
    (List.range 6).all fun r =>
      (List.range 6).all fun c =>
        let p := (r, c)
        if pts.any (fun q => Nat.beq q.1 r && Nat.beq q.2 c) then true
        else if pts.any (fun q => adjPairB q p) then
          tgt.any (fun t => Nat.beq t (maskFromPts (normPtsList (p :: pts))))
        else true

theorem check_canon_all :
    (isStrictSorted canonConn1 &&
    isStrictSorted canonConn2 &&
    isStrictSorted canonConn3 &&
    isStrictSorted canonConn4 &&
    isStrictSorted canonConn5 &&
    canonConn1.all (isValidCanon 1) &&
    canonConn2.all (isValidCanon 2) &&
    canonConn3.all (isValidCanon 3) &&
    canonConn4.all (isValidCanon 4) &&
    canonConn5.all (isValidCanon 5) &&
    checkStep canonConn1 canonConn2 &&
    checkStep canonConn2 canonConn3 &&
    checkStep canonConn3 canonConn4 &&
    checkStep canonConn4 canonConn5) = true := by
  decide +kernel

lemma lt_of_isStrictSorted :
    ∀ (a : ℕ) (l : List ℕ), isStrictSorted (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, h => by simp at h
  | a, b :: rest, h, x, hx => by
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact Nat.lt_trans h.1 (lt_of_isStrictSorted b rest h.2 x hx')

lemma nodup_of_isStrictSorted : ∀ l : List ℕ, isStrictSorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
      have hgt := lt_of_isStrictSorted a (b :: rest) h
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      exact List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl a (hgt a hmem),
        nodup_of_isStrictSorted (b :: rest) h.2⟩

lemma validCanon_props {k m : ℕ} (h : isValidCanon k m = true) :
    m < 2 ^ 25 ∧ (ofMask5 m).card = k ∧
    ∃ hne : (ofMask5 m).Nonempty,
      IsConn (ofMask5 m) ∧ minRow (ofMask5 m) hne = 0 ∧ minCol (ofMask5 m) hne = 0 := by
  unfold isValidCanon at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.any_eq_true] at h
  rcases h with ⟨⟨⟨⟨hm_le, hlen⟩, ⟨pr, hpr, hpr0⟩⟩, ⟨pc, hpc, hpc0⟩⟩, hconn_b⟩
  have hm_lt : m < 2 ^ 25 := by omega
  have hcard : (ofMask5 m).card = k := by rw [card_ofMask5, hlen]
  have hne : (ofMask5 m).Nonempty := ⟨pr, List.mem_toFinset.mpr hpr⟩
  have hmr : minRow (ofMask5 m) hne = 0 :=
    Nat.eq_zero_of_le_zero (hpr0 ▸ minRow_le hne (List.mem_toFinset.mpr hpr))
  have hmc : minCol (ofMask5 m) hne = 0 :=
    Nat.eq_zero_of_le_zero (hpc0 ▸ minCol_le hne (List.mem_toFinset.mpr hpc))
  have hconn : IsConn (ofMask5 m) := by
    cases hpts : maskPts5 m with
    | nil => simp [hpts] at hpr
    | cons u rest =>
        rw [hpts] at hconn_b
        simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hconn_b
        refine (isConn_iff_exists (ofMask5 m)).mpr ⟨u, List.mem_toFinset.mpr (by rw [hpts]; exact List.mem_cons_self ..), k, ?_⟩
        apply Finset.Subset.antisymm (layer_subset (ofMask5 m) u k)
        intro p hp
        have hp_mem : p ∈ u :: rest := by rw [← hpts]; exact List.mem_toFinset.mp hp
        obtain ⟨q, hq, h1, h2⟩ := hconn_b p hp_mem
        have : p = q := Prod.ext h1.symm h2.symm
        exact this ▸ (mem_reachPts m u k q).mp hq
  exact ⟨hm_lt, hcard, hne, hconn, hmr, hmc⟩

-- Helper: `foldl min` over a list equals `minRow`/`minCol` of `pts.toFinset`!
lemma foldl_min_le (f : ℕ × ℕ → ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : ℕ), l.foldl (fun a p => Nat.min a (f p)) init ≤ init ∧
      ∀ p ∈ l, l.foldl (fun a p => Nat.min a (f p)) init ≤ f p
  | [], init => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: xs, init => by
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := foldl_min_le f xs (Nat.min init (f x))
      refine ⟨le_trans h1 (Nat.min_le_left _ _), fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact le_trans h1 (Nat.min_le_right _ _)
      · exact h2 p hp'

lemma foldl_min_ge (f : ℕ × ℕ → ℕ) (b : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : ℕ), b ≤ init → (∀ p ∈ l, b ≤ f p) →
      b ≤ l.foldl (fun a p => Nat.min a (f p)) init
  | [], init, hinit, _ => hinit
  | x :: xs, init, hinit, hall => by
      simp only [List.foldl_cons]
      exact foldl_min_ge f b xs (Nat.min init (f x))
        (le_min hinit (hall x (List.mem_cons_self ..)))
        (fun p hp => hall p (List.mem_cons_of_mem _ hp))

lemma foldl_min_eq_minRow {l : List (ℕ × ℕ)} (h : l.toFinset.Nonempty)
    (h10 : ∀ p ∈ l, p.1 ≤ 10) :
    l.foldl (fun a p => Nat.min a p.1) 10 = minRow l.toFinset h := by
  apply le_antisymm
  · obtain ⟨p, hp, hp_eq⟩ := exists_eq_minRow h
    rw [← hp_eq]
    exact (foldl_min_le Prod.fst l 10).2 p (List.mem_toFinset.mp hp)
  · have ⟨q, hq⟩ := h
    have hq10 : minRow l.toFinset h ≤ 10 := le_trans (minRow_le h hq) (h10 q (List.mem_toFinset.mp hq))
    exact foldl_min_ge Prod.fst (minRow l.toFinset h) l 10 hq10 (fun p hp => minRow_le h (List.mem_toFinset.mpr hp))

lemma foldl_min_eq_minCol {l : List (ℕ × ℕ)} (h : l.toFinset.Nonempty)
    (h10 : ∀ p ∈ l, p.2 ≤ 10) :
    l.foldl (fun a p => Nat.min a p.2) 10 = minCol l.toFinset h := by
  apply le_antisymm
  · obtain ⟨p, hp, hp_eq⟩ := exists_eq_minCol h
    rw [← hp_eq]
    exact (foldl_min_le Prod.snd l 10).2 p (List.mem_toFinset.mp hp)
  · have ⟨q, hq⟩ := h
    have hq10 : minCol l.toFinset h ≤ 10 := le_trans (minCol_le h hq) (h10 q (List.mem_toFinset.mp hq))
    exact foldl_min_ge Prod.snd (minCol l.toFinset h) l 10 hq10 (fun p hp => minCol_le h (List.mem_toFinset.mpr hp))

lemma normPtsList_toFinset {l : List (ℕ × ℕ)} (h : l.toFinset.Nonempty)
    (hb : ∀ p ∈ l, p.1 ≤ 10 ∧ p.2 ≤ 10) :
    (normPtsList l).toFinset = normSet l.toFinset h := by
  unfold normPtsList
  rw [foldl_min_eq_minRow h (fun p hp => (hb p hp).1),
      foldl_min_eq_minCol h (fun p hp => (hb p hp).2)]
  ext q; simp [normSet]

-- Inductive completeness of `canonConn 1..5`!
lemma canon_step_complete {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {src tgt : List ℕ}
    (hstep : checkStep src tgt = true)
    (hsrc_comp : ∀ T : Finset (ℕ × ℕ), ∀ hT : IsConn T, T.card = k → toMask5 (normSet T hT.1) ∈ src)
    {S : Finset (ℕ × ℕ)} (hS : IsConn S) (hcard : S.card = k + 1) :
    toMask5 (normSet S hS.1) ∈ tgt := by
  obtain ⟨v, hvS, hconnE⟩ := isConn_exists_erase hS (by omega)
  let T := S.erase v
  have hTcard : T.card = k := by rw [Finset.card_erase_of_mem hvS, hcard]; omega
  let mT := toMask5 (normSet T hconnE.1)
  have hmT_mem : mT ∈ src := hsrc_comp T hconnE hTcard
  have hnormT_lt : ∀ p ∈ normSet T hconnE.1, p.1 < 5 ∧ p.2 < 5 := by
    intro p hp; have ⟨h1, h2⟩ := normSet_bound_of_isConn hconnE p hp; rw [hTcard] at h1 h2; omega
  have hofMaskT : ofMask5 mT = normSet T hconnE.1 := ofMask5_toMask5 hnormT_lt
  -- Since `S` is connected, `v` has a neighbor `w ∈ T`!
  have hv_adj : ∃ w ∈ T, GridAdj w v := by
    obtain ⟨w, hwS, hvw⟩ := noIso_of_isConn_ge_two hS (by omega) v hvS
    exact ⟨w, Finset.mem_erase.mpr ⟨(gridAdj_ne hvw).symm, hwS⟩, gridAdj_symm hvw⟩
  obtain ⟨w, hwT, hwv⟩ := hv_adj
  -- Shift `T` and `v` by `(1 - minRow T, 1 - minCol T)` so `T` becomes `shiftSet 1 1 (normSet T)`!
  let r0 := minRow T hconnE.1
  let c0 := minCol T hconnE.1
  have hw_ge1 : r0 ≤ w.1 := minRow_le hconnE.1 hwT
  have hw_ge2 : c0 ≤ w.2 := minCol_le hconnE.1 hwT
  have hw_norm_lt := normSet_bound_of_isConn hconnE (w.1 - r0, w.2 - c0)
    (Finset.mem_image_of_mem _ hwT)
  rw [hTcard] at hw_norm_lt; dsimp at hw_norm_lt
  have hv_ge : r0 ≤ v.1 + 1 ∧ c0 ≤ v.2 + 1 ∧ v.1 + 1 < r0 + 6 ∧ v.2 + 1 < c0 + 6 := by
    rcases hwv with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
  let r := v.1 + 1 - r0
  let c := v.2 + 1 - c0
  have hr_lt : r < 6 := by omega
  have hc_lt : c < 6 := by omega
  let pts := (maskPts5 mT).map (fun p => (p.1 + 1, p.2 + 1))
  have hpts_finset : pts.toFinset = shiftSet 1 1 (normSet T hconnE.1) := by
    ext p; simp only [pts, List.mem_toFinset, List.mem_map, shiftSet, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, by rw [← hofMaskT]; exact List.mem_toFinset.mpr hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩; rw [← hofMaskT] at hq; exact ⟨q, List.mem_toFinset.mp hq, rfl⟩
  have hrc_notmem : (r, c) ∉ pts := by
    intro hmem
    have hmem' : (r, c) ∈ shiftSet 1 1 (normSet T hconnE.1) := hpts_finset ▸ List.mem_toFinset.mpr hmem
    simp only [shiftSet, normSet, Finset.mem_image] at hmem'
    rcases hmem' with ⟨_, ⟨a, haT, rfl⟩, heq⟩
    have ha1 : r0 ≤ a.1 := minRow_le hconnE.1 haT
    have ha2 : c0 ≤ a.2 := minCol_le hconnE.1 haT
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp [r, c, r0, c0] at h1 h2 ha1 ha2
    have hav : a = v := Prod.ext (by omega) (by omega)
    exact (Finset.mem_erase.mp (hav ▸ haT)).1 rfl
  have hrc_adj : ∃ q ∈ pts, GridAdj q (r, c) := by
    let qw := (w.1 - r0 + 1, w.2 - c0 + 1)
    have hqw_mem : qw ∈ pts := by
      rw [← List.mem_toFinset, hpts_finset]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hwT)
    refine ⟨qw, hqw_mem, ?_⟩
    rcases hwv with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨by dsimp [qw, r]; omega, Or.inl (by dsimp [qw, c]; omega)⟩
    · exact Or.inl ⟨by dsimp [qw, r]; omega, Or.inr (by dsimp [qw, c]; omega)⟩
    · exact Or.inr ⟨by dsimp [qw, c]; omega, Or.inl (by dsimp [qw, r]; omega)⟩
    · exact Or.inr ⟨by dsimp [qw, c]; omega, Or.inr (by dsimp [qw, r]; omega)⟩
  -- Unpack `checkStep src tgt = true` at `(mT, r, c)`!
  unfold checkStep at hstep
  simp only [List.all_eq_true, List.mem_range] at hstep
  have hstep_rc := hstep mT hmT_mem r hr_lt c hc_lt
  have hnot_any : (pts.any fun q => Nat.beq q.1 r && Nat.beq q.2 c) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨a, b⟩, hq, rfl, rfl⟩; exact hrc_notmem hq
  have hadj_any : (pts.any fun q => adjPairB q (r, c)) = true := by
    simp only [List.any_eq_true, adjPairB_eq_true]; exact hrc_adj
  rw [if_neg (by rw [hnot_any]; decide), if_pos hadj_any] at hstep_rc
  simp only [List.any_eq_true, Nat.beq_eq] at hstep_rc
  obtain ⟨t, ht_mem, ht_eq⟩ := hstep_rc
  -- Show `((r, c) :: pts).toFinset` is a translate of `S`, so `normPtsList ((r, c) :: pts)` has `toFinset = normSet S`!
  have hshift_eq : shiftSet r0 c0 ((r, c) :: pts).toFinset = shiftSet 1 1 S := by
    ext p
    simp only [shiftSet, List.toFinset_cons, Finset.mem_image, Finset.mem_insert, hpts_finset]
    constructor
    · rintro ⟨q, rfl | ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨v, hvS, Prod.ext (by dsimp [r]; omega) (by dsimp [c]; omega)⟩
      · simp only [normSet, Finset.mem_image] at ha
        rcases ha with ⟨b, hbT, rfl⟩
        have hb1 : r0 ≤ b.1 := minRow_le hconnE.1 hbT; have hb2 : c0 ≤ b.2 := minCol_le hconnE.1 hbT
        dsimp [r0, c0] at hb1 hb2 ⊢
        exact ⟨b, (Finset.mem_erase.mp hbT).2, Prod.ext (by omega) (by omega)⟩
    · rintro ⟨a, haS, rfl⟩
      by_cases hav : a = v
      · subst hav; exact ⟨(r, c), Or.inl rfl, Prod.ext (by dsimp [r]; omega) (by dsimp [c]; omega)⟩
      · have haT : a ∈ T := Finset.mem_erase.mpr ⟨hav, haS⟩
        have ha1 : r0 ≤ a.1 := minRow_le hconnE.1 haT; have ha2 : c0 ≤ a.2 := minCol_le hconnE.1 haT
        refine ⟨(a.1 - r0 + 1, a.2 - c0 + 1), Or.inr ⟨(a.1 - r0, a.2 - c0), Finset.mem_image_of_mem _ haT, rfl⟩, ?_⟩
        dsimp [r0, c0] at ha1 ha2 ⊢
        exact Prod.ext (by omega) (by omega)
  have hcons_ne : ((r, c) :: pts).toFinset.Nonempty := ⟨(r, c), by simp⟩
  have hcons_le10 : ∀ p ∈ (r, c) :: pts, p.1 ≤ 10 ∧ p.2 ≤ 10 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · omega
    · have hp'' : p ∈ shiftSet 1 1 (normSet T hconnE.1) := hpts_finset ▸ List.mem_toFinset.mpr hp'
      simp only [shiftSet, Finset.mem_image] at hp''
      rcases hp'' with ⟨q, hq, rfl⟩
      have ⟨h1, h2⟩ := hnormT_lt q hq; dsimp; omega
  have hnorm_eq : normSet ((r, c) :: pts).toFinset hcons_ne = normSet S hS.1 := by
    have h1 := normSet_shiftSet hcons_ne r0 c0
    have h2 := normSet_shiftSet hS.1 1 1
    rw [← h1, ← h2]
    congr 1
  rw [maskFromPts_eq_toMask5, normPtsList_toFinset hcons_ne hcons_le10, hnorm_eq] at ht_eq
  exact ht_eq ▸ ht_mem

lemma canonConn1_complete {S : Finset (ℕ × ℕ)} (hS : IsConn S) (hcard : S.card = 1) :
    toMask5 (normSet S hS.1) ∈ canonConn1 := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have hnorm : normSet S hS.1 = {(0, 0)} := by
    ext p; simp only [normSet, Finset.mem_image, Finset.mem_singleton]
    have hminr : minRow S hS.1 = u.1 := by
      obtain ⟨q, hq, hq_eq⟩ := exists_eq_minRow hS.1
      rw [hu, Finset.mem_singleton] at hq; rw [← hq_eq, hq]
    have hminc : minCol S hS.1 = u.2 := by
      obtain ⟨q, hq, hq_eq⟩ := exists_eq_minCol hS.1
      rw [hu, Finset.mem_singleton] at hq; rw [← hq_eq, hq]
    rw [hminr, hminc, hu]
    simp [eq_comm]
  rw [hnorm]; decide

lemma canonConn2_complete {S : Finset (ℕ × ℕ)} (hS : IsConn S) (hcard : S.card = 2) :
    toMask5 (normSet S hS.1) ∈ canonConn2 := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  exact canon_step_complete (by omega) (by omega) hc.1.1.1.2 (fun _ hT h => canonConn1_complete hT h) hS hcard

lemma canonConn3_complete {S : Finset (ℕ × ℕ)} (hS : IsConn S) (hcard : S.card = 3) :
    toMask5 (normSet S hS.1) ∈ canonConn3 := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  exact canon_step_complete (by omega) (by omega) hc.1.1.2 (fun _ hT h => canonConn2_complete hT h) hS hcard

lemma canonConn4_complete {S : Finset (ℕ × ℕ)} (hS : IsConn S) (hcard : S.card = 4) :
    toMask5 (normSet S hS.1) ∈ canonConn4 := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  exact canon_step_complete (by omega) (by omega) hc.1.2 (fun _ hT h => canonConn3_complete hT h) hS hcard

lemma canonConn5_complete {S : Finset (ℕ × ℕ)} (hS : IsConn S) (hcard : S.card = 5) :
    toMask5 (normSet S hS.1) ∈ canonConn5 := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  exact canon_step_complete (by omega) (by omega) hc.2 (fun _ hT h => canonConn4_complete hT h) hS hcard

-- ### Part 5: Exact Grid Placement Counts (`numDom`, `numTrom`, `Conn5`, `BadDT`, `NoIso5`)

def maskMaxR (m : ℕ) : ℕ := (maskPts5 m).foldl (fun a p => Nat.max a p.1) 0
def maskMaxC (m : ℕ) : ℕ := (maskPts5 m).foldl (fun a p => Nat.max a p.2) 0
def maskH (m : ℕ) : ℕ := maskMaxR m + 1
def maskW (m : ℕ) : ℕ := maskMaxC m + 1

lemma foldl_max_ge (f : ℕ × ℕ → ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : ℕ), init ≤ l.foldl (fun a p => Nat.max a (f p)) init ∧
      ∀ p ∈ l, f p ≤ l.foldl (fun a p => Nat.max a (f p)) init
  | [], init => ⟨le_rfl, fun _ h => by simp at h⟩
  | x :: xs, init => by
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := foldl_max_ge f xs (Nat.max init (f x))
      refine ⟨le_trans (Nat.le_max_left _ _) h1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact le_trans (Nat.le_max_right _ _) h1
      · exact h2 p hp'

lemma foldl_max_le (f : ℕ × ℕ → ℕ) (b : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : ℕ), init ≤ b → (∀ p ∈ l, f p ≤ b) →
      l.foldl (fun a p => Nat.max a (f p)) init ≤ b
  | [], init, hinit, _ => hinit
  | x :: xs, init, hinit, hall => by
      simp only [List.foldl_cons]
      exact foldl_max_le f b xs (Nat.max init (f x))
        (max_le hinit (hall x (List.mem_cons_self ..)))
        (fun p hp => hall p (List.mem_cons_of_mem _ hp))

lemma maskMaxR_eq_maxRow {m : ℕ} (hne : (ofMask5 m).Nonempty) :
    maskMaxR m = maxRow (ofMask5 m) hne := by
  apply le_antisymm
  · exact foldl_max_le Prod.fst _ (maskPts5 m) 0 (Nat.zero_le _)
      (fun p hp => le_maxRow hne (List.mem_toFinset.mpr hp))
  · obtain ⟨p, hp, hp_eq⟩ := exists_eq_maxRow hne
    rw [← hp_eq]; exact (foldl_max_ge Prod.fst (maskPts5 m) 0).2 p (List.mem_toFinset.mp hp)

lemma maskMaxC_eq_maxCol {m : ℕ} (hne : (ofMask5 m).Nonempty) :
    maskMaxC m = maxCol (ofMask5 m) hne := by
  apply le_antisymm
  · exact foldl_max_le Prod.snd _ (maskPts5 m) 0 (Nat.zero_le _)
      (fun p hp => le_maxCol hne (List.mem_toFinset.mpr hp))
  · obtain ⟨p, hp, hp_eq⟩ := exists_eq_maxCol hne
    rw [← hp_eq]; exact (foldl_max_ge Prod.snd (maskPts5 m) 0).2 p (List.mem_toFinset.mp hp)

def ConnInGrid (m k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range m ×ˢ Finset.range m).powerset.filter (fun S => S.card = k ∧ IsConn S)

lemma mem_connInGrid {m k : ℕ} {S : Finset (ℕ × ℕ)} :
    S ∈ ConnInGrid m k ↔ (∀ p ∈ S, p.1 < m ∧ p.2 < m) ∧ S.card = k ∧ IsConn S := by
  simp [ConnInGrid, Finset.subset_iff, Finset.mem_product, Finset.mem_range]

lemma card_connInGrid (m k : ℕ) (hk : k ≤ 5) (L : List ℕ)
    (hnd : L.Nodup) (hval : L.all (isValidCanon k) = true)
    (hcomp : ∀ S : Finset (ℕ × ℕ), ∀ hS : IsConn S, S.card = k → toMask5 (normSet S hS.1) ∈ L) :
    (ConnInGrid m k).card =
      (L.map (fun mask => (m + 1 - maskH mask) * (m + 1 - maskW mask))).sum := by
  let idxSet : Finset (ℕ × ℕ × ℕ) :=
    L.toFinset.biUnion fun mask =>
      (Finset.range (m + 1 - maskH mask) ×ˢ Finset.range (m + 1 - maskW mask)).image fun rc =>
        (mask, rc.1, rc.2)
  have hcard_idx : idxSet.card =
      (L.map (fun mask => (m + 1 - maskH mask) * (m + 1 - maskW mask))).sum := by
    rw [Finset.card_biUnion]
    · rw [list_map_sum_eq_toFinset_sum hnd]
      refine Finset.sum_congr rfl fun mask _ => ?_
      rw [Finset.card_image_of_injOn]
      · simp [Finset.card_product, Finset.card_range]
      · intro a _ b _ heq; exact Prod.ext (by injection heq with _ h; injection h) (by injection heq with _ h; injection h)
    · intro m1 _ m2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, heq⟩
      exact hne (by injection heq with h; exact h.symm)
  rw [← hcard_idx]
  symm
  refine Finset.card_bij (fun (t : ℕ × ℕ × ℕ) _ => shiftSet t.2.1 t.2.2 (ofMask5 t.1)) ?_ ?_ ?_
  · intro t ht
    simp only [idxSet, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_product,
      Finset.mem_range] at ht
    rcases ht with ⟨mask, hmL, ⟨r0, c0⟩, ⟨hr0, hc0⟩, rfl⟩
    have hv := validCanon_props (List.all_eq_true.mp hval mask hmL)
    rcases hv with ⟨_, hcard, hne, hconn, _, _⟩
    rw [mem_connInGrid]
    refine ⟨fun p hp => ?_, by rw [shiftSet_card, hcard], (isConn_shiftSet r0 c0).mpr hconn⟩
    simp only [shiftSet, Finset.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hq1 : q.1 ≤ maskMaxR mask := by rw [maskMaxR_eq_maxRow hne]; exact le_maxRow hne hq
    have hq2 : q.2 ≤ maskMaxC mask := by rw [maskMaxC_eq_maxCol hne]; exact le_maxCol hne hq
    unfold maskH at hr0; unfold maskW at hc0
    dsimp; omega
  · intro t1 ht1 t2 ht2 heq
    simp only [idxSet, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_product,
      Finset.mem_range] at ht1 ht2
    rcases ht1 with ⟨m1, hm1L, ⟨r1, c1⟩, _, rfl⟩
    rcases ht2 with ⟨m2, hm2L, ⟨r2, c2⟩, _, rfl⟩
    have hv1 := validCanon_props (List.all_eq_true.mp hval m1 hm1L)
    have hv2 := validCanon_props (List.all_eq_true.mp hval m2 hm2L)
    rcases hv1 with ⟨hm1_lt, _, hne1, _, hmr1, hmc1⟩
    rcases hv2 with ⟨hm2_lt, _, hne2, _, hmr2, hmc2⟩
    have hr_eq : r1 = r2 := by
      have h1 := minRow_shiftSet hne1 r1 c1
      have h2 := minRow_shiftSet hne2 r2 c2
      rw [hmr1, Nat.zero_add] at h1; rw [hmr2, Nat.zero_add] at h2
      have : minRow (shiftSet r1 c1 (ofMask5 m1)) (hne1.image _) =
          minRow (shiftSet r2 c2 (ofMask5 m2)) (hne2.image _) := by simp only [heq]
      omega
    have hc_eq : c1 = c2 := by
      have h1 := minCol_shiftSet hne1 r1 c1
      have h2 := minCol_shiftSet hne2 r2 c2
      rw [hmc1, Nat.zero_add] at h1; rw [hmc2, Nat.zero_add] at h2
      have : minCol (shiftSet r1 c1 (ofMask5 m1)) (hne1.image _) =
          minCol (shiftSet r2 c2 (ofMask5 m2)) (hne2.image _) := by simp only [heq]
      omega
    have hnorm_eq : ofMask5 m1 = ofMask5 m2 := by
      have h1 := normSet_shiftSet hne1 r1 c1
      have h2 := normSet_shiftSet hne2 r2 c2
      rw [normSet_eq_self_of_min_zero hne1 hmr1 hmc1] at h1
      rw [normSet_eq_self_of_min_zero hne2 hmr2 hmc2] at h2
      rw [← h1, ← h2]; simp only [heq]
    have hm_eq : m1 = m2 := by
      rw [← toMask5_ofMask5 hm1_lt, ← toMask5_ofMask5 hm2_lt, hnorm_eq]
    rw [hm_eq, hr_eq, hc_eq]
  · intro S hS
    rw [mem_connInGrid] at hS
    rcases hS with ⟨hbound, hcard, hconn⟩
    let mask := toMask5 (normSet S hconn.1)
    have hmask_mem : mask ∈ L := hcomp S hconn hcard
    have hnorm_lt : ∀ p ∈ normSet S hconn.1, p.1 < 5 ∧ p.2 < 5 := by
      intro p hp; have ⟨h1, h2⟩ := normSet_bound_of_isConn hconn p hp; omega
    have hof : ofMask5 mask = normSet S hconn.1 := ofMask5_toMask5 hnorm_lt
    have hv := validCanon_props (List.all_eq_true.mp hval mask hmask_mem)
    rcases hv with ⟨_, _, hne, _, _, _⟩
    let r0 := minRow S hconn.1
    let c0 := minCol S hconn.1
    have hr0_lt : r0 < m + 1 - maskH mask := by
      obtain ⟨q, hq, hq_eq⟩ := exists_eq_maxRow hne
      have hq' : q ∈ normSet S hconn.1 := hof ▸ hq
      simp only [normSet, Finset.mem_image] at hq'
      rcases hq' with ⟨a, haS, rfl⟩
      have ha_lt := (hbound a haS).1
      have ha_ge := minRow_le hconn.1 haS
      unfold maskH; rw [maskMaxR_eq_maxRow hne, ← hq_eq]; dsimp; omega
    have hc0_lt : c0 < m + 1 - maskW mask := by
      obtain ⟨q, hq, hq_eq⟩ := exists_eq_maxCol hne
      have hq' : q ∈ normSet S hconn.1 := hof ▸ hq
      simp only [normSet, Finset.mem_image] at hq'
      rcases hq' with ⟨a, haS, rfl⟩
      have ha_lt := (hbound a haS).2
      have ha_ge := minCol_le hconn.1 haS
      unfold maskW; rw [maskMaxC_eq_maxCol hne, ← hq_eq]; dsimp; omega
    refine ⟨(mask, r0, c0), ?_, by rw [hof]; exact shiftSet_normSet hconn.1⟩
    simp only [idxSet, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    exact ⟨mask, hmask_mem, (r0, c0), ⟨hr0_lt, hc0_lt⟩, rfl⟩

lemma card_dom (m : ℕ) : (ConnInGrid m 2).card = 2 * m * (m - 1) := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  rw [card_connInGrid m 2 (by omega) canonConn2
    (nodup_of_isStrictSorted _ hc.1.1.1.1.1.1.1.1.1.1.1.1.2)
    hc.1.1.1.1.1.1.1.2 (fun _ hS h => canonConn2_complete hS h)]
  have hvals : (canonConn2.map fun mask => (maskH mask, maskW mask)) = [(1, 2), (2, 1)] := by decide
  have hmap : (canonConn2.map fun mask => (m + 1 - maskH mask) * (m + 1 - maskW mask)) =
      [(m + 1 - 1) * (m + 1 - 2), (m + 1 - 2) * (m + 1 - 1)] := by
    have : (canonConn2.map fun mask => (m + 1 - maskH mask) * (m + 1 - maskW mask)) =
        (canonConn2.map fun mask => (maskH mask, maskW mask)).map (fun hw => (m + 1 - hw.1) * (m + 1 - hw.2)) := by
      simp [List.map_map]
    rw [this, hvals]; rfl
  rw [hmap]; simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  have h1 : m + 1 - 1 = m := by omega
  have h2 : m + 1 - 2 = m - 1 := by omega
  rw [h1, h2]; ring

lemma card_trom (m : ℕ) : (ConnInGrid m 3).card = 2 * m * (m - 2) + 4 * (m - 1) * (m - 1) := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  rw [card_connInGrid m 3 (by omega) canonConn3
    (nodup_of_isStrictSorted _ hc.1.1.1.1.1.1.1.1.1.1.1.2)
    hc.1.1.1.1.1.1.2 (fun _ hS h => canonConn3_complete hS h)]
  have hvals : (canonConn3.map fun mask => (maskH mask, maskW mask)) =
      [(1, 3), (2, 2), (2, 2), (2, 2), (2, 2), (3, 1)] := by decide
  have hmap : (canonConn3.map fun mask => (m + 1 - maskH mask) * (m + 1 - maskW mask)) =
      (canonConn3.map fun mask => (maskH mask, maskW mask)).map (fun hw => (m + 1 - hw.1) * (m + 1 - hw.2)) := by
    simp [List.map_map]
  rw [hmap, hvals]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h1 : m + 1 - 1 = m := by omega
  have h2 : m + 1 - 2 = m - 1 := by omega
  have h3 : m + 1 - 3 = m - 2 := by omega
  rw [h1, h2, h3]; ring

lemma list_sum_box_int (L : List (ℕ × ℕ)) (m : ℕ)
    (hle : ∀ p ∈ L, p.1 ≤ m + 1 ∧ p.2 ≤ m + 1) :
    (((L.map (fun p => (m + 1 - p.1) * (m + 1 - p.2))).sum : ℕ) : ℤ) =
      (L.length : ℤ) * ((m : ℤ) + 1) ^ 2 -
      (((L.map (fun p => p.1 + p.2)).sum : ℕ) : ℤ) * ((m : ℤ) + 1) +
      (((L.map (fun p => p.1 * p.2)).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one]
      have hx := hle x (List.mem_cons_self ..)
      have ih' := ih (fun p hp => hle p (List.mem_cons_of_mem _ hp))
      have h1 : ((m + 1 - x.1 : ℕ) : ℤ) = (m : ℤ) + 1 - (x.1 : ℤ) := by omega
      have h2 : ((m + 1 - x.2 : ℕ) : ℤ) = (m : ℤ) + 1 - (x.2 : ℤ) := by omega
      rw [h1, h2, ih']; push_cast; ring

theorem check_pent_sums :
    ((canonConn5.all fun m => Nat.ble (maskH m) 5 && Nat.ble (maskW m) 5) &&
    Nat.beq canonConn5.length 63 &&
    Nat.beq (canonConn5.map fun m => maskH m + maskW m).sum 366 &&
    Nat.beq (canonConn5.map fun m => maskH m * maskW m).sum 499) = true := by
  decide +kernel

lemma card_pent_ge4 {m : ℕ} (hm : 4 ≤ m) :
    ((ConnInGrid m 5).card : ℤ) = 63 * ((m : ℤ) + 1) ^ 2 - 366 * ((m : ℤ) + 1) + 499 := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  rw [card_connInGrid m 5 (by omega) canonConn5
    (nodup_of_isStrictSorted _ hc.1.1.1.1.1.1.1.1.1.2)
    hc.1.1.1.1.2 (fun _ hS h => canonConn5_complete hS h)]
  have hp := check_pent_sums; simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at hp
  let L := canonConn5.map fun mask => (maskH mask, maskW mask)
  have hmap : (canonConn5.map fun mask => (m + 1 - maskH mask) * (m + 1 - maskW mask)) =
      L.map (fun p => (m + 1 - p.1) * (m + 1 - p.2)) := by simp [L, List.map_map]
  rw [hmap, list_sum_box_int L m]
  · have hlen : L.length = 63 := by simp [L, hp.1.1.2]
    have hsum1 : (L.map fun p => p.1 + p.2).sum = 366 := by
      dsimp only [L]; rw [List.map_map]; exact hp.1.2
    have hsum2 : (L.map fun p => p.1 * p.2).sum = 499 := by
      dsimp only [L]; rw [List.map_map]; exact hp.2
    rw [hlen, hsum1, hsum2]; push_cast; ring
  · intro p hpL; simp only [L, List.mem_map] at hpL
    rcases hpL with ⟨mask, hmL, rfl⟩
    have ⟨h1, h2⟩ := hp.1.1.1 mask hmL; omega

-- Bad (Domino, Tromino) overlapping or adjacent pairs!
def badDTList : List (ℕ × ℕ × ℕ × ℕ) :=
  canonConn2.flatMap fun mD =>
    canonConn3.flatMap fun mT =>
      (List.range 6).flatMap fun dr =>
        (List.range 6).filterMap fun dc =>
          let ptsD := (maskPts5 mD).map (fun p => (p.1 + 3, p.2 + 3))
          let ptsT := (maskPts5 mT).map (fun p => (p.1 + dr, p.2 + dc))
          if ptsD.any (fun p => ptsT.any (fun q => (Nat.beq p.1 q.1 && Nat.beq p.2 q.2) || adjPairB p q))
          then some (mD, mT, dr, dc)
          else none

def badDTH (x : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  max (maskMaxR x.1 + 3) (maskMaxR x.2.1 + x.2.2.1) - min 3 x.2.2.1 + 1

def badDTW (x : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  max (maskMaxC x.1 + 3) (maskMaxC x.2.1 + x.2.2.2) - min 3 x.2.2.2 + 1

theorem check_badDT_sums :
    ((badDTList.all fun x => Nat.ble (badDTH x) 5 && Nat.ble (badDTW x) 5) &&
    Nat.beq badDTList.length 172 &&
    Nat.beq (badDTList.map fun x => badDTH x + badDTW x).sum 920 &&
    Nat.beq (badDTList.map fun x => badDTH x * badDTW x).sum 1164) = true := by
  decide +kernel

lemma nodup_badDTList : badDTList.Nodup := by decide +kernel

lemma mem_badDTList_iff {x : ℕ × ℕ × ℕ × ℕ} :
    x ∈ badDTList ↔ x.1 ∈ canonConn2 ∧ x.2.1 ∈ canonConn3 ∧ x.2.2.1 < 6 ∧ x.2.2.2 < 6 ∧
      ∃ p ∈ ofMask5 x.1, ∃ q ∈ ofMask5 x.2.1,
        (p.1 + 3, p.2 + 3) = (q.1 + x.2.2.1, q.2 + x.2.2.2) ∨
        GridAdj (p.1 + 3, p.2 + 3) (q.1 + x.2.2.1, q.2 + x.2.2.2) := by
  rcases x with ⟨mD, mT, dr, dc⟩
  unfold badDTList
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨mD', hmD', mT', hmT', dr', hdr', dc', hdc', hif⟩
    split_ifs at hif with hcond
    injection hif with heq
    injection heq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
    subst h1; subst h2; subst h3; subst h4
    simp only [List.any_eq_true, List.mem_map, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
      adjPairB_eq_true] at hcond
    rcases hcond with ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, ⟨e1, e2⟩ | hadj⟩
    · exact ⟨hmD', hmT', hdr', hdc', p, List.mem_toFinset.mpr hp, q, List.mem_toFinset.mpr hq,
        Or.inl (Prod.ext e1 e2)⟩
    · exact ⟨hmD', hmT', hdr', hdc', p, List.mem_toFinset.mpr hp, q, List.mem_toFinset.mpr hq,
        Or.inr hadj⟩
  · rintro ⟨hmD, hmT, hdr, hdc, p, hp, q, hq, htouch⟩
    refine ⟨mD, hmD, mT, hmT, dr, hdr, dc, hdc, ?_⟩
    have hcond : ((maskPts5 mD).map (fun p => (p.1 + 3, p.2 + 3))).any
        (fun p => ((maskPts5 mT).map (fun p => (p.1 + dr, p.2 + dc))).any
          (fun q => (Nat.beq p.1 q.1 && Nat.beq p.2 q.2) || adjPairB p q)) = true := by
      simp only [List.any_eq_true, List.mem_map, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
        adjPairB_eq_true]
      refine ⟨(p.1 + 3, p.2 + 3), ⟨p, List.mem_toFinset.mp hp, rfl⟩,
        (q.1 + dr, q.2 + dc), ⟨q, List.mem_toFinset.mp hq, rfl⟩, ?_⟩
      rcases htouch with heq | hadj
      · exact Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · exact Or.inr hadj
    rw [if_pos hcond]

def BadDTInGrid (m : ℕ) : Finset (Finset (ℕ × ℕ) × Finset (ℕ × ℕ)) :=
  (ConnInGrid m 2 ×ˢ ConnInGrid m 3).filter fun p =>
    ∃ a ∈ p.1, ∃ b ∈ p.2, a = b ∨ GridAdj a b

def badDTIdx (BL : List (ℕ × ℕ × ℕ × ℕ)) (m : ℕ) : Finset ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) :=
  BL.toFinset.biUnion fun item =>
    (Finset.range (m + 1 - badDTH item) ×ˢ Finset.range (m + 1 - badDTW item)).image fun rc =>
      (item, rc.1, rc.2)

def badDTPlace (t : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) :=
  let item := t.1; let r0 := t.2.1; let c0 := t.2.2
  (shiftSet (r0 + (3 - min 3 item.2.2.1)) (c0 + (3 - min 3 item.2.2.2)) (ofMask5 item.1),
   shiftSet (r0 + (item.2.2.1 - min 3 item.2.2.1)) (c0 + (item.2.2.2 - min 3 item.2.2.2)) (ofMask5 item.2.1))

lemma card_badDTIdx (BL : List (ℕ × ℕ × ℕ × ℕ)) (hnd : BL.Nodup) (m : ℕ) :
    (badDTIdx BL m).card = (BL.map fun x => (m + 1 - badDTH x) * (m + 1 - badDTW x)).sum := by
  unfold badDTIdx
  rw [Finset.card_biUnion]
  · rw [list_map_sum_eq_toFinset_sum hnd]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_image_of_injOn]
    · simp [Finset.card_product, Finset.card_range]
    · intro a _ b _ heq; exact Prod.ext (by injection heq with _ h; injection h) (by injection heq with _ h; injection h)
  · intro x1 _ x2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z h1 h2; simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
    exact hne (by injection heq with h; exact h.symm)

lemma badDTPlace_mem {BL : List (ℕ × ℕ × ℕ × ℕ)}
    (hmem : ∀ x, x ∈ BL ↔ x.1 ∈ canonConn2 ∧ x.2.1 ∈ canonConn3 ∧ x.2.2.1 < 6 ∧ x.2.2.2 < 6 ∧
      ∃ p ∈ ofMask5 x.1, ∃ q ∈ ofMask5 x.2.1,
        (p.1 + 3, p.2 + 3) = (q.1 + x.2.2.1, q.2 + x.2.2.2) ∨
        GridAdj (p.1 + 3, p.2 + 3) (q.1 + x.2.2.1, q.2 + x.2.2.2))
    {m : ℕ} {t} (ht : t ∈ badDTIdx BL m) : badDTPlace t ∈ BadDTInGrid m := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  have hval2 := hc.1.1.1.1.1.1.1.2
  have hval3 := hc.1.1.1.1.1.1.2
  simp only [badDTIdx, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_product,
    Finset.mem_range] at ht
  rcases ht with ⟨⟨mD, mT, dr, dc⟩, hitem, ⟨r0, c0⟩, ⟨hr0, hc0⟩, rfl⟩
  rcases (hmem _).mp hitem with ⟨hmD, hmT, _, _, p, hp, q, hq, htouch⟩
  rcases validCanon_props (List.all_eq_true.mp hval2 mD hmD) with ⟨_, hcardD, hneD, hconnD, _, _⟩
  rcases validCanon_props (List.all_eq_true.mp hval3 mT hmT) with ⟨_, hcardT, hneT, hconnT, _, _⟩
  simp only [badDTPlace, BadDTInGrid, Finset.mem_filter, Finset.mem_product, mem_connInGrid]
  unfold badDTH at hr0; unfold badDTW at hc0; dsimp at hr0 hc0
  refine ⟨⟨⟨fun a ha => ?_, by rw [shiftSet_card, hcardD], (isConn_shiftSet _ _).mpr hconnD⟩,
           ⟨fun b hb => ?_, by rw [shiftSet_card, hcardT], (isConn_shiftSet _ _).mpr hconnT⟩⟩, ?_⟩
  · simp only [shiftSet, Finset.mem_image] at ha; rcases ha with ⟨u, hu, rfl⟩
    have hu1 : u.1 ≤ maskMaxR mD := by rw [maskMaxR_eq_maxRow hneD]; exact le_maxRow hneD hu
    have hu2 : u.2 ≤ maskMaxC mD := by rw [maskMaxC_eq_maxCol hneD]; exact le_maxCol hneD hu
    dsimp; omega
  · simp only [shiftSet, Finset.mem_image] at hb; rcases hb with ⟨u, hu, rfl⟩
    have hu1 : u.1 ≤ maskMaxR mT := by rw [maskMaxR_eq_maxRow hneT]; exact le_maxRow hneT hu
    have hu2 : u.2 ≤ maskMaxC mT := by rw [maskMaxC_eq_maxCol hneT]; exact le_maxCol hneT hu
    dsimp; omega
  · refine ⟨(p.1 + (r0 + (3 - min 3 dr)), p.2 + (c0 + (3 - min 3 dc))),
      Finset.mem_image_of_mem _ hp,
      (q.1 + (r0 + (dr - min 3 dr)), q.2 + (c0 + (dc - min 3 dc))),
      Finset.mem_image_of_mem _ hq, ?_⟩
    rcases htouch with heq | hadj
    · left; exact Prod.ext (by have := congrArg Prod.fst heq; dsimp at this; omega)
        (by have := congrArg Prod.snd heq; dsimp at this; omega)
    · right
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> dsimp at h1 h2
      · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
      · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
      · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
      · exact Or.inr ⟨by omega, Or.inr (by omega)⟩

lemma badDTPlace_inj {BL : List (ℕ × ℕ × ℕ × ℕ)}
    (hmem : ∀ x, x ∈ BL ↔ x.1 ∈ canonConn2 ∧ x.2.1 ∈ canonConn3 ∧ x.2.2.1 < 6 ∧ x.2.2.2 < 6 ∧
      ∃ p ∈ ofMask5 x.1, ∃ q ∈ ofMask5 x.2.1,
        (p.1 + 3, p.2 + 3) = (q.1 + x.2.2.1, q.2 + x.2.2.2) ∨
        GridAdj (p.1 + 3, p.2 + 3) (q.1 + x.2.2.1, q.2 + x.2.2.2))
    {m : ℕ} {t1 t2} (ht1 : t1 ∈ badDTIdx BL m) (ht2 : t2 ∈ badDTIdx BL m)
    (heq : badDTPlace t1 = badDTPlace t2) : t1 = t2 := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  have hval2 := hc.1.1.1.1.1.1.1.2
  have hval3 := hc.1.1.1.1.1.1.2
  simp only [badDTIdx, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_product,
    Finset.mem_range] at ht1 ht2
  rcases ht1 with ⟨⟨mD1, mT1, dr1, dc1⟩, hi1, ⟨r1, c1⟩, _, rfl⟩
  rcases ht2 with ⟨⟨mD2, mT2, dr2, dc2⟩, hi2, ⟨r2, c2⟩, _, rfl⟩
  rcases (hmem _).mp hi1 with ⟨hmD1, hmT1, _, _, _⟩
  rcases (hmem _).mp hi2 with ⟨hmD2, hmT2, _, _, _⟩
  rcases validCanon_props (List.all_eq_true.mp hval2 mD1 hmD1) with ⟨hltD1, _, hneD1, _, hmrD1, hmcD1⟩
  rcases validCanon_props (List.all_eq_true.mp hval3 mT1 hmT1) with ⟨hltT1, _, hneT1, _, hmrT1, hmcT1⟩
  rcases validCanon_props (List.all_eq_true.mp hval2 mD2 hmD2) with ⟨hltD2, _, hneD2, _, hmrD2, hmcD2⟩
  rcases validCanon_props (List.all_eq_true.mp hval3 mT2 hmT2) with ⟨hltT2, _, hneT2, _, hmrT2, hmcT2⟩
  have hD_eq := congrArg Prod.fst heq
  have hT_eq := congrArg Prod.snd heq
  dsimp [badDTPlace] at hD_eq hT_eq
  have hmD_eq : mD1 = mD2 := by
    have h1 := normSet_shiftSet hneD1 (r1 + (3 - min 3 dr1)) (c1 + (3 - min 3 dc1))
    have h2 := normSet_shiftSet hneD2 (r2 + (3 - min 3 dr2)) (c2 + (3 - min 3 dc2))
    rw [normSet_eq_self_of_min_zero hneD1 hmrD1 hmcD1] at h1
    rw [normSet_eq_self_of_min_zero hneD2 hmrD2 hmcD2] at h2
    have hof : ofMask5 mD1 = ofMask5 mD2 := by rw [← h1, ← h2]; simp only [hD_eq]
    rw [← toMask5_ofMask5 hltD1, ← toMask5_ofMask5 hltD2, hof]
  have hmT_eq : mT1 = mT2 := by
    have h1 := normSet_shiftSet hneT1 (r1 + (dr1 - min 3 dr1)) (c1 + (dc1 - min 3 dc1))
    have h2 := normSet_shiftSet hneT2 (r2 + (dr2 - min 3 dr2)) (c2 + (dc2 - min 3 dc2))
    rw [normSet_eq_self_of_min_zero hneT1 hmrT1 hmcT1] at h1
    rw [normSet_eq_self_of_min_zero hneT2 hmrT2 hmcT2] at h2
    have hof : ofMask5 mT1 = ofMask5 mT2 := by rw [← h1, ← h2]; simp only [hT_eq]
    rw [← toMask5_ofMask5 hltT1, ← toMask5_ofMask5 hltT2, hof]
  have hminRD : r1 + (3 - min 3 dr1) = r2 + (3 - min 3 dr2) := by
    have h1 := minRow_shiftSet hneD1 (r1 + (3 - min 3 dr1)) (c1 + (3 - min 3 dc1))
    have h2 := minRow_shiftSet hneD2 (r2 + (3 - min 3 dr2)) (c2 + (3 - min 3 dc2))
    rw [hmrD1, Nat.zero_add] at h1; rw [hmrD2, Nat.zero_add] at h2
    rw [← h1, ← h2]; simp only [hD_eq]
  have hminRT : r1 + (dr1 - min 3 dr1) = r2 + (dr2 - min 3 dr2) := by
    have h1 := minRow_shiftSet hneT1 (r1 + (dr1 - min 3 dr1)) (c1 + (dc1 - min 3 dc1))
    have h2 := minRow_shiftSet hneT2 (r2 + (dr2 - min 3 dr2)) (c2 + (dc2 - min 3 dc2))
    rw [hmrT1, Nat.zero_add] at h1; rw [hmrT2, Nat.zero_add] at h2
    rw [← h1, ← h2]; simp only [hT_eq]
  have hminCD : c1 + (3 - min 3 dc1) = c2 + (3 - min 3 dc2) := by
    have h1 := minCol_shiftSet hneD1 (r1 + (3 - min 3 dr1)) (c1 + (3 - min 3 dc1))
    have h2 := minCol_shiftSet hneD2 (r2 + (3 - min 3 dr2)) (c2 + (3 - min 3 dc2))
    rw [hmcD1, Nat.zero_add] at h1; rw [hmcD2, Nat.zero_add] at h2
    rw [← h1, ← h2]; simp only [hD_eq]
  have hminCT : c1 + (dc1 - min 3 dc1) = c2 + (dc2 - min 3 dc2) := by
    have h1 := minCol_shiftSet hneT1 (r1 + (dr1 - min 3 dr1)) (c1 + (dc1 - min 3 dc1))
    have h2 := minCol_shiftSet hneT2 (r2 + (dr2 - min 3 dr2)) (c2 + (dc2 - min 3 dc2))
    rw [hmcT1, Nat.zero_add] at h1; rw [hmcT2, Nat.zero_add] at h2
    rw [← h1, ← h2]; simp only [hT_eq]
  have hdr_eq : dr1 = dr2 := by omega
  have hdc_eq : dc1 = dc2 := by omega
  have hr_eq : r1 = r2 := by omega
  have hc_eq : c1 = c2 := by omega
  rw [hmD_eq, hmT_eq, hdr_eq, hdc_eq, hr_eq, hc_eq]

lemma badDTPlace_surj {BL : List (ℕ × ℕ × ℕ × ℕ)}
    (hmem : ∀ x, x ∈ BL ↔ x.1 ∈ canonConn2 ∧ x.2.1 ∈ canonConn3 ∧ x.2.2.1 < 6 ∧ x.2.2.2 < 6 ∧
      ∃ p ∈ ofMask5 x.1, ∃ q ∈ ofMask5 x.2.1,
        (p.1 + 3, p.2 + 3) = (q.1 + x.2.2.1, q.2 + x.2.2.2) ∨
        GridAdj (p.1 + 3, p.2 + 3) (q.1 + x.2.2.1, q.2 + x.2.2.2))
    {m : ℕ} {DT} (hDT : DT ∈ BadDTInGrid m) :
    ∃ t ∈ badDTIdx BL m, badDTPlace t = DT := by
  have hc := check_canon_all; simp only [Bool.and_eq_true] at hc
  have hval2 := hc.1.1.1.1.1.1.1.2
  have hval3 := hc.1.1.1.1.1.1.2
  rcases DT with ⟨D, T⟩
  simp only [BadDTInGrid, Finset.mem_filter, Finset.mem_product, mem_connInGrid] at hDT
  rcases hDT with ⟨⟨⟨hD_b, hD_c, hD_conn⟩, ⟨hT_b, hT_c, hT_conn⟩⟩, a, haD, b, hbT, htouch⟩
  let mD := toMask5 (normSet D hD_conn.1)
  let mT := toMask5 (normSet T hT_conn.1)
  have hmD : mD ∈ canonConn2 := canonConn2_complete hD_conn hD_c
  have hmT : mT ∈ canonConn3 := canonConn3_complete hT_conn hT_c
  have hD_lt : ∀ p ∈ normSet D hD_conn.1, p.1 < 5 ∧ p.2 < 5 := by
    intro p hp; have ⟨h1, h2⟩ := normSet_bound_of_isConn hD_conn p hp; omega
  have hT_lt : ∀ p ∈ normSet T hT_conn.1, p.1 < 5 ∧ p.2 < 5 := by
    intro p hp; have ⟨h1, h2⟩ := normSet_bound_of_isConn hT_conn p hp; omega
  have hofD : ofMask5 mD = normSet D hD_conn.1 := ofMask5_toMask5 hD_lt
  have hofT : ofMask5 mT = normSet T hT_conn.1 := ofMask5_toMask5 hT_lt
  let rD := minRow D hD_conn.1; let cD := minCol D hD_conn.1
  let rT := minRow T hT_conn.1; let cT := minCol T hT_conn.1
  have ha_n := normSet_bound_of_isConn hD_conn (a.1 - rD, a.2 - cD) (Finset.mem_image_of_mem _ haD)
  have hb_n := normSet_bound_of_isConn hT_conn (b.1 - rT, b.2 - cT) (Finset.mem_image_of_mem _ hbT)
  have ha_ge1 : rD ≤ a.1 := minRow_le hD_conn.1 haD
  have ha_ge2 : cD ≤ a.2 := minCol_le hD_conn.1 haD
  have hb_ge1 : rT ≤ b.1 := minRow_le hT_conn.1 hbT
  have hb_ge2 : cT ≤ b.2 := minCol_le hT_conn.1 hbT
  dsimp at ha_n hb_n
  have hab_diff : rD ≤ rT + 3 ∧ rT + 3 < rD + 6 ∧ cD ≤ cT + 3 ∧ cT + 3 < cD + 6 := by
    rcases htouch with rfl | hadj
    · omega
    · rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
  let dr := rT + 3 - rD
  let dc := cT + 3 - cD
  let r0 := min rD rT
  let c0 := min cD cT
  have hitem : (mD, mT, dr, dc) ∈ BL := by
    rw [hmem]
    refine ⟨hmD, hmT, by dsimp [dr]; omega, by dsimp [dc]; omega,
      (a.1 - rD, a.2 - cD), hofD.symm ▸ Finset.mem_image_of_mem _ haD,
      (b.1 - rT, b.2 - cT), hofT.symm ▸ Finset.mem_image_of_mem _ hbT, ?_⟩
    rcases htouch with rfl | hadj
    · left; exact Prod.ext (by dsimp [dr]; omega) (by dsimp [dc]; omega)
    · right
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨by dsimp [dr]; omega, Or.inl (by dsimp [dc]; omega)⟩
      · exact Or.inl ⟨by dsimp [dr]; omega, Or.inr (by dsimp [dc]; omega)⟩
      · exact Or.inr ⟨by dsimp [dc]; omega, Or.inl (by dsimp [dr]; omega)⟩
      · exact Or.inr ⟨by dsimp [dc]; omega, Or.inr (by dsimp [dr]; omega)⟩
  rcases validCanon_props (List.all_eq_true.mp hval2 mD hmD) with ⟨_, _, hneD, _, _, _⟩
  rcases validCanon_props (List.all_eq_true.mp hval3 mT hmT) with ⟨_, _, hneT, _, _, _⟩
  have hmaxRD_lt : rD + maskMaxR mD < m := by
    obtain ⟨u, hu, hu_eq⟩ := exists_eq_maxRow hneD
    have hu' : u ∈ normSet D hD_conn.1 := hofD ▸ hu
    simp only [normSet, Finset.mem_image] at hu'; rcases hu' with ⟨w, hwD, rfl⟩
    have := (hD_b w hwD).1; have : rD ≤ w.1 := minRow_le hD_conn.1 hwD
    rw [maskMaxR_eq_maxRow hneD, ← hu_eq]; dsimp [rD] at this ⊢; omega
  have hmaxRT_lt : rT + maskMaxR mT < m := by
    obtain ⟨u, hu, hu_eq⟩ := exists_eq_maxRow hneT
    have hu' : u ∈ normSet T hT_conn.1 := hofT ▸ hu
    simp only [normSet, Finset.mem_image] at hu'; rcases hu' with ⟨w, hwT, rfl⟩
    have := (hT_b w hwT).1; have : rT ≤ w.1 := minRow_le hT_conn.1 hwT
    rw [maskMaxR_eq_maxRow hneT, ← hu_eq]; dsimp [rT] at this ⊢; omega
  have hmaxCD_lt : cD + maskMaxC mD < m := by
    obtain ⟨u, hu, hu_eq⟩ := exists_eq_maxCol hneD
    have hu' : u ∈ normSet D hD_conn.1 := hofD ▸ hu
    simp only [normSet, Finset.mem_image] at hu'; rcases hu' with ⟨w, hwD, rfl⟩
    have := (hD_b w hwD).2; have : cD ≤ w.2 := minCol_le hD_conn.1 hwD
    rw [maskMaxC_eq_maxCol hneD, ← hu_eq]; dsimp [cD] at this ⊢; omega
  have hmaxCT_lt : cT + maskMaxC mT < m := by
    obtain ⟨u, hu, hu_eq⟩ := exists_eq_maxCol hneT
    have hu' : u ∈ normSet T hT_conn.1 := hofT ▸ hu
    simp only [normSet, Finset.mem_image] at hu'; rcases hu' with ⟨w, hwT, rfl⟩
    have := (hT_b w hwT).2; have : cT ≤ w.2 := minCol_le hT_conn.1 hwT
    rw [maskMaxC_eq_maxCol hneT, ← hu_eq]; dsimp [cT] at this ⊢; omega
  refine ⟨((mD, mT, dr, dc), r0, c0), ?_, ?_⟩
  · simp only [badDTIdx, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image,
      Finset.mem_product, Finset.mem_range]
    refine ⟨(mD, mT, dr, dc), hitem, (r0, c0), ⟨?_, ?_⟩, rfl⟩
    · unfold badDTH; dsimp [r0, dr]; omega
    · unfold badDTW; dsimp [c0, dc]; omega
  · have hrD_eq : r0 + (3 - min 3 dr) = rD := by dsimp [r0, dr]; omega
    have hcD_eq : c0 + (3 - min 3 dc) = cD := by dsimp [c0, dc]; omega
    have hrT_eq : r0 + (dr - min 3 dr) = rT := by dsimp [r0, dr]; omega
    have hcT_eq : c0 + (dc - min 3 dc) = cT := by dsimp [c0, dc]; omega
    exact Prod.ext
      (by dsimp [badDTPlace]; rw [hrD_eq, hcD_eq, hofD]; exact shiftSet_normSet hD_conn.1)
      (by dsimp [badDTPlace]; rw [hrT_eq, hcT_eq, hofT]; exact shiftSet_normSet hT_conn.1)

lemma card_badDT_eq_sum (BL : List (ℕ × ℕ × ℕ × ℕ)) (hnd : BL.Nodup)
    (hmem : ∀ x, x ∈ BL ↔ x.1 ∈ canonConn2 ∧ x.2.1 ∈ canonConn3 ∧ x.2.2.1 < 6 ∧ x.2.2.2 < 6 ∧
      ∃ p ∈ ofMask5 x.1, ∃ q ∈ ofMask5 x.2.1,
        (p.1 + 3, p.2 + 3) = (q.1 + x.2.2.1, q.2 + x.2.2.2) ∨
        GridAdj (p.1 + 3, p.2 + 3) (q.1 + x.2.2.1, q.2 + x.2.2.2))
    (m : ℕ) :
    (BadDTInGrid m).card = (BL.map fun x => (m + 1 - badDTH x) * (m + 1 - badDTW x)).sum := by
  rw [← card_badDTIdx BL hnd m]
  symm
  exact Finset.card_bij (fun t _ => badDTPlace t)
    (fun _ ht => badDTPlace_mem hmem ht)
    (fun _ h1 _ h2 heq => badDTPlace_inj hmem h1 h2 heq)
    (fun _ hDT => let ⟨t, ht, heq⟩ := badDTPlace_surj hmem hDT; ⟨t, ht, heq⟩)

lemma card_badDT_ge4 {m : ℕ} (hm : 4 ≤ m) :
    ((BadDTInGrid m).card : ℤ) = 172 * ((m : ℤ) + 1) ^ 2 - 920 * ((m : ℤ) + 1) + 1164 := by
  rw [card_badDT_eq_sum badDTList nodup_badDTList (fun _ => mem_badDTList_iff) m]
  have hb := check_badDT_sums; simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at hb
  let L := badDTList.map fun x => (badDTH x, badDTW x)
  have hmap : (badDTList.map fun x => (m + 1 - badDTH x) * (m + 1 - badDTW x)) =
      L.map (fun p => (m + 1 - p.1) * (m + 1 - p.2)) := by simp [L, List.map_map]
  rw [hmap, list_sum_box_int L m]
  · have hlen : L.length = 172 := by simp [L, hb.1.1.2]
    have hsum1 : (L.map fun p => p.1 + p.2).sum = 920 := by
      dsimp only [L]; rw [List.map_map]; exact hb.1.2
    have hsum2 : (L.map fun p => p.1 * p.2).sum = 1164 := by
      dsimp only [L]; rw [List.map_map]; exact hb.2
    rw [hlen, hsum1, hsum2]; push_cast; ring
  · intro p hpL; simp only [L, List.mem_map] at hpL
    rcases hpL with ⟨x, hxL, rfl⟩
    have ⟨h1, h2⟩ := hb.1.1.1 x hxL; omega

def NoIso5InGrid (m : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range m ×ˢ Finset.range m).powerset.filter (fun S => S.card = 5 ∧ NoIsoNat S)

lemma mem_noIso5InGrid {m : ℕ} {S : Finset (ℕ × ℕ)} :
    S ∈ NoIso5InGrid m ↔ (∀ p ∈ S, p.1 < m ∧ p.2 < m) ∧ S.card = 5 ∧ NoIsoNat S := by
  simp [NoIso5InGrid, Finset.subset_iff, Finset.mem_product, Finset.mem_range]

lemma card_noIso5_ge4 {m : ℕ} (hm : 4 ≤ m) :
    ((NoIso5InGrid m).card : ℤ) =
      12 * (m : ℤ) ^ 4 - 36 * (m : ℤ) ^ 3 - 77 * (m : ℤ) ^ 2 + 328 * (m : ℤ) - 220 := by
  -- Split `NoIso5InGrid m` into `ConnInGrid m 5` and disconnected (`¬ IsConn S`)
  have hsub_conn : ConnInGrid m 5 ⊆ NoIso5InGrid m := by
    intro S hS; rw [mem_connInGrid] at hS; rw [mem_noIso5InGrid]
    exact ⟨hS.1, hS.2.1, noIso_of_isConn_ge_two hS.2.2 (by omega)⟩
  let disc := NoIso5InGrid m \ ConnInGrid m 5
  have hsplit : (NoIso5InGrid m).card = (ConnInGrid m 5).card + disc.card := by
    have := Finset.card_sdiff_of_subset hsub_conn
    have := Finset.card_le_card hsub_conn
    dsimp only [disc]; omega
  -- Biject `disc` with `(ConnInGrid m 2 ×ˢ ConnInGrid m 3) \ BadDTInGrid m` via `(D, T) ↦ D ∪ T`!
  let goodDT := (ConnInGrid m 2 ×ˢ ConnInGrid m 3) \ BadDTInGrid m
  have hdisc_eq : disc.card = goodDT.card := by
    symm
    refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
    · rintro ⟨D, T⟩ hDT
      simp only [goodDT, BadDTInGrid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
        mem_connInGrid, not_and] at hDT
      rcases hDT with ⟨⟨⟨hD_b, hD_c, hD_conn⟩, ⟨hT_b, hT_c, hT_conn⟩⟩, hnot⟩
      have hnot' : ∀ a ∈ D, ∀ b ∈ T, a ≠ b ∧ ¬ GridAdj a b := by
        intro a ha b hb; by_contra h; push Not at h
        apply hnot ⟨⟨hD_b, hD_c, hD_conn⟩, ⟨hT_b, hT_c, hT_conn⟩⟩
        exact ⟨a, ha, b, hb, by by_cases heq : a = b; exact Or.inl heq; exact Or.inr (h heq)⟩
      have hdisj : Disjoint D T := Finset.disjoint_left.mpr fun a haD haT => (hnot' a haD a haT).1 rfl
      have hcard5 : (D ∪ T).card = 5 := by rw [Finset.card_union_of_disjoint hdisj, hD_c, hT_c]
      have hnoiso : NoIsoNat (D ∪ T) := by
        intro p hp; rcases Finset.mem_union.mp hp with hpD | hpT
        · obtain ⟨q, hq, hadj⟩ := noIso_of_isConn_ge_two hD_conn (by omega) p hpD
          exact ⟨q, Finset.mem_union_left _ hq, hadj⟩
        · obtain ⟨q, hq, hadj⟩ := noIso_of_isConn_ge_two hT_conn (by omega) p hpT
          exact ⟨q, Finset.mem_union_right _ hq, hadj⟩
      have hnot_conn : ¬ IsConn (D ∪ T) := by
        intro hc
        obtain ⟨u, huD⟩ := hD_conn.1
        obtain ⟨v, hvT⟩ := hT_conn.1
        have hstay : ∀ k, layer (D ∪ T) u k ⊆ D := by
          intro k; induction k with
          | zero => intro w hw; rw [mem_layer_zero] at hw; exact hw.2 ▸ huD
          | succ k ih =>
              intro w hw; rw [mem_layer_succ] at hw
              rcases hw with h | ⟨hwU, x, hx, hadj⟩
              · exact ih h
              · rcases Finset.mem_union.mp hwU with hwD | hwT
                · exact hwD
                · exfalso; exact (hnot' x (ih hx) w hwT).2 hadj
        have hv_in := hc.2 u (Finset.mem_union_left _ huD)
        have hvD : v ∈ D := hstay _ (by rw [hv_in]; exact Finset.mem_union_right _ hvT)
        exact (hnot' v hvD v hvT).1 rfl
      simp only [disc, Finset.mem_sdiff, mem_noIso5InGrid, mem_connInGrid]
      refine ⟨⟨fun p hp => ?_, hcard5, hnoiso⟩, fun h => hnot_conn h.2.2⟩
      rcases Finset.mem_union.mp hp with hpD | hpT
      · exact hD_b p hpD
      · exact hT_b p hpT
    · rintro ⟨D1, T1⟩ h1 ⟨D2, T2⟩ h2 heq
      dsimp at heq
      have hcomp_eq : ∀ (D T : Finset (ℕ × ℕ)), (D, T) ∈ goodDT →
          ∀ u ∈ D, layer (D ∪ T) u 4 = D := by
        intro D T hDT u huD
        simp only [goodDT, BadDTInGrid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          mem_connInGrid, not_and] at hDT
        rcases hDT with ⟨⟨⟨hD_b, hD_c, hD_conn⟩, ⟨hT_b, hT_c, hT_conn⟩⟩, hnot⟩
        have hnot' : ∀ a ∈ D, ∀ b ∈ T, a ≠ b ∧ ¬ GridAdj a b := by
          intro a ha b hb; by_contra h; push Not at h
          apply hnot ⟨⟨hD_b, hD_c, hD_conn⟩, ⟨hT_b, hT_c, hT_conn⟩⟩
          exact ⟨a, ha, b, hb, by by_cases heq' : a = b; exact Or.inl heq'; exact Or.inr (h heq')⟩
        have hlayer_eq : ∀ k, layer (D ∪ T) u k = layer D u k := by
          intro k; induction k with
          | zero => simp [layer, huD]
          | succ k ih =>
              ext w; rw [mem_layer_succ, mem_layer_succ, ih]
              simp only [Finset.mem_union]
              constructor
              · rintro (h | ⟨hwD | hwT, x, hx, hadj⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hwD, x, hx, hadj⟩
                · exfalso; exact (hnot' x (layer_subset D u k hx) w hwT).2 hadj
              · rintro (h | ⟨hwD, x, hx, hadj⟩)
                · exact Or.inl h
                · exact Or.inr ⟨Or.inl hwD, x, hx, hadj⟩
        rw [hlayer_eq 4]
        have hsub1 : D ⊆ layer D u 4 := by
          intro w hw
          have h1 := hD_conn.2 u huD; rw [hD_c] at h1
          exact layer_mono D u (show 2 - 1 ≤ 4 by omega) (by rw [h1]; exact hw)
        exact Finset.Subset.antisymm (layer_subset D u 4) hsub1
      have hcomp_T : ∀ (D T : Finset (ℕ × ℕ)), (D, T) ∈ goodDT →
          ∀ u ∈ T, layer (D ∪ T) u 4 = T := by
        intro D T hDT u huT
        simp only [goodDT, BadDTInGrid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          mem_connInGrid, not_and] at hDT
        rcases hDT with ⟨⟨⟨hD_b, hD_c, hD_conn⟩, ⟨hT_b, hT_c, hT_conn⟩⟩, hnot⟩
        have hnot' : ∀ a ∈ D, ∀ b ∈ T, a ≠ b ∧ ¬ GridAdj a b := by
          intro a ha b hb; by_contra h; push Not at h
          apply hnot ⟨⟨hD_b, hD_c, hD_conn⟩, ⟨hT_b, hT_c, hT_conn⟩⟩
          exact ⟨a, ha, b, hb, by by_cases heq' : a = b; exact Or.inl heq'; exact Or.inr (h heq')⟩
        have hlayer_eq : ∀ k, layer (D ∪ T) u k = layer T u k := by
          intro k; induction k with
          | zero => simp [layer, huT]
          | succ k ih =>
              ext w; rw [mem_layer_succ, mem_layer_succ, ih]
              simp only [Finset.mem_union]
              constructor
              · rintro (h | ⟨hwD | hwT, x, hx, hadj⟩)
                · exact Or.inl h
                · exfalso; exact (hnot' w hwD x (layer_subset T u k hx)).2 (gridAdj_symm hadj)
                · exact Or.inr ⟨hwT, x, hx, hadj⟩
              · rintro (h | ⟨hwT, x, hx, hadj⟩)
                · exact Or.inl h
                · exact Or.inr ⟨Or.inr hwT, x, hx, hadj⟩
        rw [hlayer_eq 4]
        have hsub1 : T ⊆ layer T u 4 := by
          intro w hw
          have h1 := hT_conn.2 u huT; rw [hT_c] at h1
          exact layer_mono T u (show 3 - 1 ≤ 4 by omega) (by rw [h1]; exact hw)
        exact Finset.Subset.antisymm (layer_subset T u 4) hsub1
      have hD_char : ∀ (D T : Finset (ℕ × ℕ)), (D, T) ∈ goodDT →
          D = (D ∪ T).filter (fun u => (layer (D ∪ T) u 4).card = 2) := by
        intro D T hDT
        have hDc : D.card = 2 := by
          simp only [goodDT, Finset.mem_sdiff, Finset.mem_product, mem_connInGrid] at hDT; exact hDT.1.1.2.1
        have hTc : T.card = 3 := by
          simp only [goodDT, Finset.mem_sdiff, Finset.mem_product, mem_connInGrid] at hDT; exact hDT.1.2.2.1
        ext u; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · intro huD; exact ⟨Or.inl huD, by rw [hcomp_eq D T hDT u huD, hDc]⟩
        · rintro ⟨huD | huT, hcard2⟩
          · exact huD
          · rw [hcomp_T D T hDT u huT, hTc] at hcard2; omega
      have hD_eq : D1 = D2 := by
        rw [hD_char D1 T1 h1, hD_char D2 T2 h2, heq]
      have hdisj1 : Disjoint D1 T1 := by
        simp only [goodDT, BadDTInGrid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, not_and] at h1
        exact Finset.disjoint_left.mpr fun a ha1 ha2 => h1.2 h1.1 ⟨a, ha1, a, ha2, Or.inl rfl⟩
      have hdisj2 : Disjoint D2 T2 := by
        simp only [goodDT, BadDTInGrid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, not_and] at h2
        exact Finset.disjoint_left.mpr fun a ha1 ha2 => h2.2 h2.1 ⟨a, ha1, a, ha2, Or.inl rfl⟩
      have hT_eq : T1 = T2 := by
        rw [← Finset.union_sdiff_cancel_left hdisj1, ← Finset.union_sdiff_cancel_left hdisj2, heq, hD_eq]
      exact Prod.ext hD_eq hT_eq
    · intro S hS
      simp only [disc, Finset.mem_sdiff, mem_noIso5InGrid, mem_connInGrid] at hS
      rcases hS with ⟨⟨hSb, hSc, hSni⟩, hSnc⟩
      have hnot_conn : ¬ IsConn S := fun hc => hSnc ⟨hSb, hSc, hc⟩
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, huS⟩ := hSne
      let C := layer S u 4
      let R := S \ C
      have hCsub : C ⊆ S := layer_subset S u 4
      have hCno_exit : ∀ p ∈ C, ∀ q ∈ S, GridAdj p q → q ∈ C := by
        intro p hp q hq hadj
        have h4 : S.card - 1 = 4 := by omega
        have hres := layer_no_exit S u huS p (by rw [h4]; exact hp) q hq hadj
        rw [h4] at hres; exact hres
      have hCni : NoIsoNat C := by
        intro p hp; obtain ⟨q, hqS, hadj⟩ := hSni p (hCsub hp)
        exact ⟨q, hCno_exit p hp q hqS hadj, hadj⟩
      have hRni : NoIsoNat R := by
        intro p hp; rw [Finset.mem_sdiff] at hp
        obtain ⟨q, hqS, hadj⟩ := hSni p hp.1
        refine ⟨q, Finset.mem_sdiff.mpr ⟨hqS, fun hqC => hp.2 (hCno_exit q hqC p hp.1 (gridAdj_symm hadj))⟩, hadj⟩
      have hCne : C.Nonempty := ⟨u, layer_mono S u (Nat.zero_le 4) (mem_layer_zero.mpr ⟨huS, rfl⟩)⟩
      have hRne : R.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hnot_conn ((isConn_iff_exists S).mpr ⟨u, huS, 4, Finset.Subset.antisymm hCsub hemp⟩)
      have hC2 : 2 ≤ C.card := by
        obtain ⟨a, ha⟩ := hCne; obtain ⟨b, hb, hab⟩ := hCni a ha
        have := Finset.card_le_card (show ({a, b} : Finset (ℕ × ℕ)) ⊆ C by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
        rw [Finset.card_pair (gridAdj_ne hab)] at this; exact this
      have hR2 : 2 ≤ R.card := by
        obtain ⟨a, ha⟩ := hRne; obtain ⟨b, hb, hab⟩ := hRni a ha
        have := Finset.card_le_card (show ({a, b} : Finset (ℕ × ℕ)) ⊆ R by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
        rw [Finset.card_pair (gridAdj_ne hab)] at this; exact this
      have hCRsum : C.card + R.card = 5 := by
        have := Finset.card_sdiff_of_subset hCsub
        have := Finset.card_le_card hCsub
        dsimp only [R]; omega
      have hCconn : IsConn C := isConn_of_noIso_card_le_three hCni hCne (by omega)
      have hRconn : IsConn R := isConn_of_noIso_card_le_three hRni hRne (by omega)
      have hnoCR : ∀ a ∈ C, ∀ b ∈ R, a ≠ b ∧ ¬ GridAdj a b := by
        intro a haC b hbR; rw [Finset.mem_sdiff] at hbR
        exact ⟨fun heq => hbR.2 (heq ▸ haC), fun hadj => hbR.2 (hCno_exit a haC b hbR.1 hadj)⟩
      by_cases hC2' : C.card = 2
      · refine ⟨(C, R), ?_, Finset.union_sdiff_of_subset hCsub⟩
        simp only [goodDT, BadDTInGrid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          mem_connInGrid]
        refine ⟨⟨⟨fun p hp => hSb p (hCsub hp), hC2', hCconn⟩,
                 ⟨fun p hp => hSb p (Finset.sdiff_subset hp), by omega, hRconn⟩⟩, ?_⟩
        rintro ⟨_, a, haC, b, hbR, heq | hadj⟩
        · exact (hnoCR a haC b hbR).1 heq
        · exact (hnoCR a haC b hbR).2 hadj
      · refine ⟨(R, C), ?_, by rw [Finset.union_comm]; exact Finset.union_sdiff_of_subset hCsub⟩
        simp only [goodDT, BadDTInGrid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          mem_connInGrid]
        refine ⟨⟨⟨fun p hp => hSb p (Finset.sdiff_subset hp), by omega, hRconn⟩,
                 ⟨fun p hp => hSb p (hCsub hp), by omega, hCconn⟩⟩, ?_⟩
        rintro ⟨_, a, haR, b, hbC, heq | hadj⟩
        · exact (hnoCR b hbC a haR).1 heq.symm
        · exact (hnoCR b hbC a haR).2 (gridAdj_symm hadj)
  have hbad_sub : BadDTInGrid m ⊆ ConnInGrid m 2 ×ˢ ConnInGrid m 3 := Finset.filter_subset _ _
  have hgood_card : goodDT.card + (BadDTInGrid m).card = (ConnInGrid m 2).card * (ConnInGrid m 3).card := by
    have := Finset.card_sdiff_of_subset hbad_sub
    rw [Finset.card_product] at this
    have hle := Finset.card_le_card hbad_sub; rw [Finset.card_product] at hle
    dsimp only [goodDT]; omega
  have hdom : ((ConnInGrid m 2).card : ℤ) = 2 * (m : ℤ) * ((m : ℤ) - 1) := by
    rw [card_dom m]; have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    push_cast; rw [this]
  have htrom : ((ConnInGrid m 3).card : ℤ) = 2 * (m : ℤ) * ((m : ℤ) - 2) + 4 * ((m : ℤ) - 1) ^ 2 := by
    rw [card_trom m]
    have h1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have h2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    push_cast; rw [h1, h2]; ring
  have hpent := card_pent_ge4 hm
  have hbad := card_badDT_ge4 hm
  have htot : ((NoIso5InGrid m).card : ℤ) =
      ((ConnInGrid m 5).card : ℤ) + ((ConnInGrid m 2).card : ℤ) * ((ConnInGrid m 3).card : ℤ) -
      ((BadDTInGrid m).card : ℤ) := by
    rw [hsplit, hdisc_eq]; omega
  rw [htot, hpent, hdom, htrom, hbad]; ring

-- Exact `NoIso5InGrid` for `m = 2` and `m = 3`!
lemma card_noIso5_m2 : (NoIso5InGrid 2).card = 0 := by
  apply Finset.card_eq_zero.mpr; ext S
  simp only [mem_noIso5InGrid, Finset.notMem_empty, iff_false]
  rintro ⟨hb, hc, _⟩
  have hsub : S ⊆ Finset.range 2 ×ˢ Finset.range 2 := by
    intro p hp; simp only [Finset.mem_product, Finset.mem_range]; exact hb p hp
  have hle := Finset.card_le_card hsub; simp at hle; omega

def isNoIso5Mask3 (mask : ℕ) : Bool :=
  let pts := (List.range 9).filterMap fun k => if maskBit mask k then some (k / 3, k % 3) else none
  Nat.beq pts.length 5 && pts.all fun p => pts.any fun q => adjPairB p q

theorem count_noIso5_m3_aux :
    ((List.range 512).filter isNoIso5Mask3).length = 65 := by
  decide +kernel

lemma card_noIso5_m3 : (NoIso5InGrid 3).card = 65 := by
  rw [← count_noIso5_m3_aux]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  refine Finset.card_bij (fun S _ => (Finset.range 9).sum fun k => if decide ((k / 3, k % 3) ∈ S) then 2 ^ k else 0)
    ?_ ?_ ?_
  · intro S hS
    rw [mem_noIso5InGrid] at hS
    rcases hS with ⟨hb, hc, hni⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    let m := (Finset.range 9).sum fun k => if decide ((k / 3, k % 3) ∈ S) then 2 ^ k else 0
    have hm_lt : m < 512 := by simpa [m] using sum_pow2_lt (fun k => decide ((k / 3, k % 3) ∈ S)) 9
    have hm_bit : ∀ k < 9, maskBit m k = decide ((k / 3, k % 3) ∈ S) := by
      intro k hk; rw [maskBit_eq_testBit]; dsimp [m]; rw [testBit_sum_pow2]; simp [hk]
    refine ⟨hm_lt, ?_⟩
    unfold isNoIso5Mask3
    set pts := (List.range 9).filterMap fun k => if maskBit m k then some (k / 3, k % 3) else none
    have hpts_nd : pts.Nodup := by
      dsimp only [pts]
      refine List.Nodup.filterMap (fun a b p ha hb' => ?_) List.nodup_range
      split_ifs at ha with h1
      · split_ifs at hb' with h2
        · injection ha with ha'; injection hb' with hb''
          have hab := ha'.trans hb''.symm
          have h1' : a / 3 = b / 3 := congrArg Prod.fst hab
          have h2' : a % 3 = b % 3 := congrArg Prod.snd hab
          omega
        · cases hb'
      · cases ha
    have hpts_fin : pts.toFinset = S := by
      ext p; simp only [pts, List.mem_toFinset, List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨k, hk, hif⟩; rw [hm_bit k hk] at hif
        split_ifs at hif with hmem
        injection hif with hp; exact hp ▸ (of_decide_eq_true hmem)
      · intro hp; have ⟨h1, h2⟩ := hb p hp
        refine ⟨3 * p.1 + p.2, by omega, ?_⟩
        rw [hm_bit (3 * p.1 + p.2) (by omega)]
        have hdiv : (3 * p.1 + p.2) / 3 = p.1 := by omega
        have hmod : (3 * p.1 + p.2) % 3 = p.2 := by omega
        rw [hdiv, hmod, decide_eq_true hp, if_pos rfl]
    have hlen : pts.length = 5 := by rw [← List.toFinset_card_of_nodup hpts_nd, hpts_fin, hc]
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.any_eq_true, adjPairB_eq_true]
    refine ⟨hlen, fun p hp => ?_⟩
    obtain ⟨q, hq, hadj⟩ := hni p (hpts_fin ▸ List.mem_toFinset.mpr hp)
    exact ⟨q, List.mem_toFinset.mp (hpts_fin.symm ▸ hq), hadj⟩
  · intro S1 h1 S2 h2 heq
    rw [mem_noIso5InGrid] at h1 h2
    ext p
    by_cases hp : p.1 < 3 ∧ p.2 < 3
    · have hk : 3 * p.1 + p.2 < 9 := by omega
      have htb := congrArg (fun n => n.testBit (3 * p.1 + p.2)) heq
      rw [testBit_sum_pow2, testBit_sum_pow2] at htb
      simp only [hk, decide_true, Bool.true_and,
        show (3 * p.1 + p.2) / 3 = p.1 by omega, show (3 * p.1 + p.2) % 3 = p.2 by omega] at htb
      exact decide_eq_decide.mp htb
    · exact ⟨fun h => False.elim (hp (h1.1 p h)), fun h => False.elim (hp (h2.1 p h))⟩
  · intro mask hm
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hm
    rcases hm with ⟨hm_lt, hchk⟩
    unfold isNoIso5Mask3 at hchk
    set pts := (List.range 9).filterMap fun k => if maskBit mask k then some (k / 3, k % 3) else none
    have hpts_nd : pts.Nodup := by
      dsimp only [pts]
      refine List.Nodup.filterMap (fun a b p ha hb' => ?_) List.nodup_range
      split_ifs at ha with h1
      · split_ifs at hb' with h2
        · injection ha with ha'; injection hb' with hb''
          have hab := ha'.trans hb''.symm
          have h1' : a / 3 = b / 3 := congrArg Prod.fst hab
          have h2' : a % 3 = b % 3 := congrArg Prod.snd hab
          omega
        · cases hb'
      · cases ha
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.any_eq_true, adjPairB_eq_true] at hchk
    refine ⟨pts.toFinset, ?_, ?_⟩
    · rw [mem_noIso5InGrid]
      refine ⟨fun p hp => ?_, by rw [List.toFinset_card_of_nodup hpts_nd, hchk.1], fun p hp => ?_⟩
      · simp only [pts, List.mem_toFinset, List.mem_filterMap, List.mem_range] at hp
        rcases hp with ⟨k, hk, hif⟩; split_ifs at hif
        injection hif with hp'; subst hp'; omega
      · obtain ⟨q, hq, hadj⟩ := hchk.2 p (List.mem_toFinset.mp hp)
        exact ⟨q, List.mem_toFinset.mpr hq, hadj⟩
    · apply Nat.eq_of_testBit_eq; intro k
      rw [testBit_sum_pow2]
      by_cases hk : k < 9
      · simp only [hk, decide_true, Bool.true_and, pts, List.mem_toFinset, List.mem_filterMap,
          List.mem_range, maskBit_eq_testBit]
        have hiff : (∃ a < 9, (if mask.testBit a = true then some (a / 3, a % 3) else none) = some (k / 3, k % 3)) ↔
            mask.testBit k = true := by
          constructor
          · rintro ⟨a, ha, hif⟩; split_ifs at hif with hb
            injection hif with heq
            have : a = k := by
              have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2; omega
            exact this ▸ hb
          · intro hb; exact ⟨k, hk, by rw [if_pos hb]⟩
        by_cases hb : mask.testBit k = true
        · rw [hb, decide_eq_true (hiff.mpr hb)]
        · rw [Bool.eq_false_iff.mpr hb]; exact decide_eq_false (fun h => hb (hiff.mp h))
      · simp only [hk, decide_false, Bool.false_and]
        have hm_pow : mask < 2 ^ 9 := hm_lt
        symm; exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm_pow (Nat.pow_le_pow_right (by omega) (by omega)))

-- ### Part 6: Bijection `{x : ValidRect (m+4) (m+4) // coreSum x.1 = 5} ≃ NoIso5InGrid m`

lemma card_validRect_c5_eq_noIso5 {m : ℕ} (hm : 2 ≤ m) :
    Fintype.card {x : ValidRect (m + 4) (m + 4) // coreSum x.1 = 5} = (NoIso5InGrid m).card := by
  classical
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun (x : {x : ValidRect (m + 4) (m + 4) // coreSum x.1 = 5}) _ =>
      (coreTrueSet x.1.1).image (fun p => (p.1.val - 2, p.2.val - 2))) ?_ ?_ ?_
  · intro x _
    have hc5 : coreSum x.1.1 = 5 := x.2
    -- Every cell outside core is false!
    have hout : ∀ i j : Fin (m + 4), ¬ (2 ≤ i.val ∧ i.val < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2) →
        x.1.1 i j = false := by
      intro i j hnot
      by_contra ht
      have htr : x.1.1 i j = true := by cases h : x.1.1 i j <;> simp_all
      let a : Fin 3 := if i.val < 2 then 0 else if i.val < m + 2 then 1 else 2
      let b : Fin 3 := if j.val < 2 then 0 else if j.val < m + 2 then 1 else 2
      have hij_in : (i, j) ∈ blockSet a b x.1.1 := by
        rw [mem_blockSet]
        have hi := i.isLt; have hj := j.isLt
        refine ⟨?_, ?_, ?_, ?_, htr⟩
        · dsimp [a]; split_ifs <;> simp <;> omega
        · dsimp [a]; split_ifs <;> simp <;> omega
        · dsimp [b]; split_ifs <;> simp <;> omega
        · dsimp [b]; split_ifs <;> simp <;> omega
      have heq_set : coreTrueSet x.1.1 = blockSet a b x.1.1 :=
        Finset.eq_of_subset_of_card_le (coreTrueSet_subset_blockSet x.1.1 a b)
          (by rw [blockSet_card x.1 a b]; exact hc5.ge)
      have hcore : (i, j) ∈ coreTrueSet x.1.1 := heq_set.symm ▸ hij_in
      rw [mem_coreTrueSet] at hcore
      exact hnot ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1⟩
    rw [mem_noIso5InGrid]
    refine ⟨fun p hp => ?_, ?_, fun p hp => ?_⟩
    · simp only [Finset.mem_image, mem_coreTrueSet] at hp
      rcases hp with ⟨q, ⟨h1, h2, h3, h4, _⟩, rfl⟩; dsimp; omega
    · rw [Finset.card_image_of_injOn]
      · exact hc5
      · intro p hp q hq heq
        rw [Finset.mem_coe, mem_coreTrueSet] at hp hq
        exact Prod.ext (Fin.ext (by have := congrArg Prod.fst heq; dsimp at this; omega))
          (Fin.ext (by have := congrArg Prod.snd heq; dsimp at this; omega))
    · simp only [Finset.mem_image, mem_coreTrueSet] at hp
      rcases hp with ⟨q, ⟨h1, h2, h3, h4, hqt⟩, rfl⟩
      obtain ⟨r, hadj, hrt⟩ := x.1.2.2 q
      rw [hqt] at hrt
      have hr_in : 2 ≤ r.1.val ∧ r.1.val < m + 2 ∧ 2 ≤ r.2.val ∧ r.2.val < m + 2 := by
        by_contra hnot; have := hout r.1 r.2 hnot; rw [hrt] at this; cases this
      refine ⟨(r.1.val - 2, r.2.val - 2),
        Finset.mem_image_of_mem _ (mem_coreTrueSet.mpr ⟨hr_in.1, hr_in.2.1, hr_in.2.2.1, hr_in.2.2.2, hrt⟩), ?_⟩
      rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩
      · exact Or.inl ⟨by dsimp; rw [e1], Or.inl (by dsimp; omega)⟩
      · exact Or.inl ⟨by dsimp; rw [e1], Or.inr (by dsimp; omega)⟩
      · exact Or.inr ⟨by dsimp; rw [e1], Or.inl (by dsimp; omega)⟩
      · exact Or.inr ⟨by dsimp; rw [e1], Or.inr (by dsimp; omega)⟩
  · intro x1 _ x2 _ heq
    have hout : ∀ (x : {x : ValidRect (m + 4) (m + 4) // coreSum x.1 = 5}) (i j : Fin (m + 4)),
        ¬ (2 ≤ i.val ∧ i.val < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2) → x.1.1 i j = false := by
      intro x i j hnot; by_contra ht
      have htr : x.1.1 i j = true := by cases h : x.1.1 i j <;> simp_all
      let a : Fin 3 := if i.val < 2 then 0 else if i.val < m + 2 then 1 else 2
      let b : Fin 3 := if j.val < 2 then 0 else if j.val < m + 2 then 1 else 2
      have hij_in : (i, j) ∈ blockSet a b x.1.1 := by
        rw [mem_blockSet]; have := i.isLt; have := j.isLt
        exact ⟨by dsimp [a]; split_ifs <;> simp <;> omega, by dsimp [a]; split_ifs <;> simp <;> omega,
               by dsimp [b]; split_ifs <;> simp <;> omega, by dsimp [b]; split_ifs <;> simp <;> omega, htr⟩
      have hcore := (Finset.eq_of_subset_of_card_le (coreTrueSet_subset_blockSet x.1.1 a b)
        (by rw [blockSet_card x.1 a b]; exact x.2.ge)).symm ▸ hij_in
      rw [mem_coreTrueSet] at hcore; exact hnot ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1⟩
    apply Subtype.ext; apply Subtype.ext; funext i j
    by_cases hin : 2 ≤ i.val ∧ i.val < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2
    · rcases hin with ⟨hi1, hi2, hj1, hj2⟩
      have hiff : (i.val - 2, j.val - 2) ∈ (coreTrueSet x1.1.1).image (fun p => (p.1.val - 2, p.2.val - 2)) ↔
          (i.val - 2, j.val - 2) ∈ (coreTrueSet x2.1.1).image (fun p => (p.1.val - 2, p.2.val - 2)) := by
        rw [heq]
      have hmem : ∀ (x : ValidRect (m + 4) (m + 4)),
          (i.val - 2, j.val - 2) ∈ (coreTrueSet x.1).image (fun p => (p.1.val - 2, p.2.val - 2)) ↔
          x.1 i j = true := by
        intro x; simp only [Finset.mem_image, mem_coreTrueSet]
        constructor
        · rintro ⟨q, ⟨h1, h2, h3, h4, hqt⟩, hqe⟩
          have hq1 : q.1.val - 2 = i.val - 2 := (Prod.mk.inj hqe).1
          have hq2 : q.2.val - 2 = j.val - 2 := (Prod.mk.inj hqe).2
          have hqij : q = (i, j) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          rw [hqij] at hqt; exact hqt
        · intro ht; exact ⟨(i, j), ⟨hi1, hi2, hj1, hj2, ht⟩, rfl⟩
      rw [hmem x1.1, hmem x2.1] at hiff
      cases h1 : x1.1.1 i j <;> cases h2 : x2.1.1 i j <;> simp_all
    · rw [hout x1 i j hin, hout x2 i j hin]
  · intro S hS
    rw [mem_noIso5InGrid] at hS
    rcases hS with ⟨hSb, hSc, hSni⟩
    let f : Fin (m + 4) → Fin (m + 4) → Bool := fun i j =>
      decide (2 ≤ i.val ∧ i.val < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2 ∧ (i.val - 2, j.val - 2) ∈ S)
    have hf_true : ∀ i j, f i j = true ↔
        2 ≤ i.val ∧ i.val < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2 ∧ (i.val - 2, j.val - 2) ∈ S := by
      intro i j; simp [f]
    have himg : (coreTrueSet f).image (fun p => (p.1.val - 2, p.2.val - 2)) = S := by
      ext p; simp only [Finset.mem_image, mem_coreTrueSet, hf_true]
      constructor
      · rintro ⟨q, ⟨_, _, _, _, _, _, _, _, hqS⟩, rfl⟩; exact hqS
      · intro hp; have ⟨h1, h2⟩ := hSb p hp
        refine ⟨(⟨p.1 + 2, by omega⟩, ⟨p.2 + 2, by omega⟩), ?_, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
        have hmemS : (p.1 + 2 - 2, p.2 + 2 - 2) ∈ S := by
          simpa [show p.1 + 2 - 2 = p.1 by omega, show p.2 + 2 - 2 = p.2 by omega] using hp
        exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
          by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hmemS⟩
    have hcore_card : coreSum f = 5 := by
      unfold coreSum
      have hinj : Set.InjOn (fun p : Fin (m + 4) × Fin (m + 4) => (p.1.val - 2, p.2.val - 2)) (coreTrueSet f) := by
        intro p hp q hq heq
        rw [Finset.mem_coe, mem_coreTrueSet] at hp hq
        exact Prod.ext (Fin.ext (by have := congrArg Prod.fst heq; dsimp at this; omega))
          (Fin.ext (by have := congrArg Prod.snd heq; dsimp at this; omega))
      rw [← Finset.card_image_of_injOn hinj, himg, hSc]
    have hblocks : BlockSumsRect f := by
      intro r c
      have hsub : blockSet r c f = coreTrueSet f := by
        ext p; simp only [mem_blockSet, mem_coreTrueSet, hf_true]
        have := r.isLt; have := c.isLt
        constructor
        · rintro ⟨_, _, _, _, h1, h2, h3, h4, hpS⟩; exact ⟨h1, h2, h3, h4, h1, h2, h3, h4, hpS⟩
        · rintro ⟨h1, h2, h3, h4, _, _, _, _, hpS⟩; exact ⟨by omega, by omega, by omega, by omega, h1, h2, h3, h4, hpS⟩
      simpa [blockSet] using (congrArg Finset.card hsub).trans hcore_card
    have hneigh : NeighborRect f := by
      intro ⟨i, j⟩
      by_cases ht : f i j = true
      · rw [hf_true] at ht
        obtain ⟨q, hqS, hadj⟩ := hSni (i.val - 2, j.val - 2) ht.2.2.2.2
        have ⟨hq1, hq2⟩ := hSb q hqS
        refine ⟨(⟨q.1 + 2, by omega⟩, ⟨q.2 + 2, by omega⟩), ?_, ?_⟩
        · rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;> dsimp at e1 e2
          · exact Or.inl ⟨Fin.ext (by dsimp; omega), Or.inl (by dsimp; omega)⟩
          · exact Or.inl ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩
          · exact Or.inr ⟨Fin.ext (by dsimp; omega), Or.inl (by dsimp; omega)⟩
          · exact Or.inr ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩
        · rw [(hf_true _ _).mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by simpa using hqS⟩,
              (hf_true _ _).mpr ht]
      · have hff : f i j = false := Bool.eq_false_iff.mpr ht
        rw [hff]
        have hfalse_out : ∀ a b : Fin (m + 4), ¬ (2 ≤ a.val ∧ a.val < m + 2 ∧ 2 ≤ b.val ∧ b.val < m + 2) → f a b = false := by
          intro a b hnot; rw [Bool.eq_false_iff, ne_eq, hf_true]; intro h; exact hnot ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        by_cases hi0 : i.val = 0
        · exact ⟨(Fin.mk 1 (by omega), j), Or.inr ⟨rfl, Or.inl (by show i.val + 1 = 1; omega)⟩,
            hfalse_out _ _ (by intro ⟨h1, _⟩; change 2 ≤ 1 at h1; omega)⟩
        · by_cases hi1 : i.val = 1
          · exact ⟨(Fin.mk 0 (by omega), j), Or.inr ⟨rfl, Or.inr (by show 0 + 1 = i.val; omega)⟩,
              hfalse_out _ _ (by intro ⟨h1, _⟩; change 2 ≤ 0 at h1; omega)⟩
          · by_cases hi2 : i.val = m + 2
            · exact ⟨(Fin.mk (m + 3) (by omega), j), Or.inr ⟨rfl, Or.inl (by show i.val + 1 = m + 3; omega)⟩,
                hfalse_out _ _ (by intro ⟨_, h2, _⟩; change m + 3 < m + 2 at h2; omega)⟩
            · by_cases hi3 : i.val = m + 3
              · exact ⟨(Fin.mk (m + 2) (by omega), j), Or.inr ⟨rfl, Or.inr (by show m + 2 + 1 = i.val; omega)⟩,
                  hfalse_out _ _ (by intro ⟨_, h2, _⟩; change m + 2 < m + 2 at h2; omega)⟩
              · by_cases hj0 : j.val = 0
                · exact ⟨(i, Fin.mk 1 (by omega)), Or.inl ⟨rfl, Or.inl (by show j.val + 1 = 1; omega)⟩,
                    hfalse_out _ _ (by intro ⟨_, _, h3, _⟩; change 2 ≤ 1 at h3; omega)⟩
                · by_cases hj1 : j.val = 1
                  · exact ⟨(i, Fin.mk 0 (by omega)), Or.inl ⟨rfl, Or.inr (by show 0 + 1 = j.val; omega)⟩,
                      hfalse_out _ _ (by intro ⟨_, _, h3, _⟩; change 2 ≤ 0 at h3; omega)⟩
                  · by_cases hj2 : j.val = m + 2
                    · exact ⟨(i, Fin.mk (m + 3) (by omega)), Or.inl ⟨rfl, Or.inl (by show j.val + 1 = m + 3; omega)⟩,
                        hfalse_out _ _ (by intro ⟨_, _, _, h4⟩; change m + 3 < m + 2 at h4; omega)⟩
                    · by_cases hj3 : j.val = m + 3
                      · exact ⟨(i, Fin.mk (m + 2) (by omega)), Or.inl ⟨rfl, Or.inr (by show m + 2 + 1 = j.val; omega)⟩,
                          hfalse_out _ _ (by intro ⟨_, _, _, h4⟩; change m + 2 < m + 2 at h4; omega)⟩
                      · -- `(i, j)` is strictly inside the core `[2..m+1] × [2..m+1]`!
                        have hi_lt := i.isLt; have hj_lt := j.isLt
                        by_contra hno; push Not at hno
                        have hall : ∀ q : Fin (m + 4) × Fin (m + 4), AdjRect (i, j) q → f q.1 q.2 = true := by
                          intro q hadj; cases hq : f q.1 q.2
                          · exfalso; exact hno q hadj hq
                          · rfl
                        have hN := (hf_true _ _).mp (hall (⟨i.val - 1, by omega⟩, j) (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩))
                        have hS' := (hf_true _ _).mp (hall (⟨i.val + 1, by omega⟩, j) (Or.inr ⟨rfl, Or.inl rfl⟩))
                        have hW := (hf_true _ _).mp (hall (i, ⟨j.val - 1, by omega⟩) (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩))
                        have hE := (hf_true _ _).mp (hall (i, ⟨j.val + 1, by omega⟩) (Or.inl ⟨rfl, Or.inl rfl⟩))
                        have hi3' : 3 ≤ i.val := by dsimp at hN; omega
                        have hj3' : 3 ≤ j.val := by dsimp at hW; omega
                        let pN : ℕ × ℕ := (i.val - 3, j.val - 2)
                        let pS : ℕ × ℕ := (i.val - 1, j.val - 2)
                        let pW : ℕ × ℕ := (i.val - 2, j.val - 3)
                        let pE : ℕ × ℕ := (i.val - 2, j.val - 1)
                        have hpN : pN ∈ S := by simpa [pN, show i.val - 1 - 2 = i.val - 3 by omega] using hN.2.2.2.2
                        have hpS : pS ∈ S := by simpa [pS, show i.val + 1 - 2 = i.val - 1 by omega] using hS'.2.2.2.2
                        have hpW : pW ∈ S := by simpa [pW, show j.val - 1 - 2 = j.val - 3 by omega] using hW.2.2.2.2
                        have hpE : pE ∈ S := by simpa [pE, show j.val + 1 - 2 = j.val - 1 by omega] using hE.2.2.2.2
                        let F4 : Finset (ℕ × ℕ) := {pN, pS, pW, pE}
                        have hF4_sub : F4 ⊆ S := by
                          intro w hw; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hw
                          rcases hw with rfl | rfl | rfl | rfl <;> assumption
                        have hF4_card : F4.card = 4 := by
                          simp only [F4]
                          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                              Finset.card_insert_of_notMem, Finset.card_singleton]
                          · simp [pW, pE]; omega
                          · simp [pS, pW, pE]; constructor <;> intro h <;> omega
                          · simp [pN, pS, pW, pE]; refine ⟨by omega, fun h => by omega, fun h => by omega⟩
                        have hdiff1 : (S \ F4).card = 1 := by
                          rw [Finset.card_sdiff_of_subset hF4_sub, hSc, hF4_card]
                        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hdiff1
                        obtain ⟨q1, hq1S, hq1_adj⟩ := hSni pN hpN
                        obtain ⟨q2, hq2S, hq2_adj⟩ := hSni pS hpS
                        have hnot_in4 : ∀ w, GridAdj pN w ∨ GridAdj pS w → w ∉ F4 := by
                          intro w hw hw4
                          simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hw4
                          rcases hw4 with rfl | rfl | rfl | rfl <;>
                            rcases hw with (⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩) | (⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩) <;>
                            dsimp [pN, pS, pW, pE] at e1 e2 <;> omega
                        have hq1_eq : q1 = q := Finset.mem_singleton.mp (hq_eq ▸ Finset.mem_sdiff.mpr ⟨hq1S, hnot_in4 q1 (Or.inl hq1_adj)⟩)
                        have hq2_eq : q2 = q := Finset.mem_singleton.mp (hq_eq ▸ Finset.mem_sdiff.mpr ⟨hq2S, hnot_in4 q2 (Or.inr hq2_adj)⟩)
                        rw [hq1_eq] at hq1S hq1_adj
                        rw [hq2_eq] at hq2_adj
                        -- `q` is adjacent to BOTH `pN = (i-3, j-2)` and `pS = (i-1, j-2)` -> `q = (i-2, j-2)`!
                        have hq_ij : q = (i.val - 2, j.val - 2) := by
                          rcases hq1_adj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
                            rcases hq2_adj with ⟨f1, f2 | f2⟩ | ⟨f1, f2 | f2⟩ <;>
                            dsimp [pN, pS] at e1 e2 f1 f2 <;>
                            first | omega | exact Prod.ext (by omega) (by omega)
                        have hij_inS : (i.val - 2, j.val - 2) ∈ S := hq_ij ▸ hq1S
                        exact ht ((hf_true i j).mpr ⟨by omega, by omega, by omega, by omega, hij_inS⟩)
    exact ⟨⟨⟨f, hblocks, hneigh⟩, hcore_card⟩, Finset.mem_univ _, himg⟩


private lemma card_validBool_eq_card_validRect {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (ValidBool n) = Fintype.card (ValidRect n n) := by
  classical
  refine Fintype.card_congr
    ⟨fun x => ⟨x.1, fun r c => x.2.1 ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), x.2.2⟩,
     fun x => ⟨x.1, fun r c hr hc => x.2.1 ⟨r.val, by omega⟩ ⟨c.val, by omega⟩, x.2.2⟩,
     fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩

private lemma card_coreLe3_eq_natCard {m : ℕ} :
    Fintype.card {x : ValidRect (m + 4) (m + 4) // coreSum x.1 ≤ 3} =
      Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
        BlockSums (m + 2) 5 (fun r c => (x r c).toNat) ∧
        (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
        (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
          2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ 3} := by
  classical
  rw [← Nat.card_eq_fintype_card]
  have hB_iff : ∀ x : Fin (m + 4) → Fin (m + 4) → Bool,
      BlockSumsRect x ↔ BlockSums (m + 2) 5 (fun r c => (x r c).toNat) := by
    intro x
    have hsum_eq : ∀ r c : ℕ,
        (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 4) × Fin (m + 4) =>
          r ≤ p.1.val ∧ p.1.val < r + (m + 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (m + 2)), (x p.1 p.2).toNat) =
        (Finset.univ.filter (fun p : Fin (m + 4) × Fin (m + 4) =>
          r ≤ p.1.val ∧ p.1.val < r + (m + 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (m + 2) ∧ x p.1 p.2 = true)).card := by
      intro r c
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : r ≤ p.1.val ∧ p.1.val < r + (m + 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (m + 2)
      · cases x p.1 p.2 <;> simp [hp]
      · have hnot : ¬(r ≤ p.1.val ∧ p.1.val < r + (m + 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (m + 2) ∧ x p.1 p.2 = true) :=
          fun h => hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        rw [if_neg hp, if_neg hnot]
    constructor
    · intro h r c hr hc
      rw [hsum_eq]
      have h' := h ⟨r, by omega⟩ ⟨c, by omega⟩
      rwa [show m + 4 - 2 = m + 2 by omega] at h'
    · intro h r c
      rw [show m + 4 - 2 = m + 2 by omega, ← hsum_eq]
      exact h r.val c.val (by omega) (by omega)
  refine Nat.card_congr
    ⟨fun x => ⟨x.1.1, (hB_iff x.1.1).mp x.1.2.1, x.1.2.2, x.2⟩,
     fun x => ⟨⟨x.1, (hB_iff x.1).mpr x.2.1, x.2.2.1⟩, x.2.2.2⟩,
     fun _ => rfl, fun _ => rfl⟩

private theorem solution_aux : OMA.R_oeis_a146126_R2.H2 := by
  classical
  intro m hm
  rw [a_eq_card_validBool (by omega), card_validBool_eq_card_validRect (by omega)]
  have hsplit : Fintype.card (ValidRect (m + 4) (m + 4)) =
      Fintype.card {x : ValidRect (m + 4) (m + 4) // coreSum x.1 ≤ 3} +
      Fintype.card {x : ValidRect (m + 4) (m + 4) // coreSum x.1 = 5} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      ⟨fun x => if h : coreSum x.1 ≤ 3 then Sum.inl ⟨x, h⟩ else
          Sum.inr ⟨x, by have hle := core_sum_le_five x; have hne := core_sum_ne_four hm x; omega⟩,
       fun y => match y with | Sum.inl x => x.1 | Sum.inr x => x.1,
       fun x => by dsimp only; split_ifs <;> rfl,
       fun y => by
         rcases y with x | x
         · dsimp only; rw [dif_pos x.2]
         · dsimp only; rw [dif_neg (by have := x.2; omega)]⟩
  rw [hsplit, card_coreLe3_eq_natCard, card_validRect_c5_eq_noIso5 hm]
  push_cast
  by_cases hm2 : m = 2
  · subst hm2; refine congrArg (_ + ·) ?_; rw [card_noIso5_m2]; norm_num
  · by_cases hm3 : m = 3
    · subst hm3; refine congrArg (_ + ·) ?_; rw [card_noIso5_m3]; norm_num
    · refine congrArg (_ + ·) ?_; rw [if_neg hm2, if_neg hm3, card_noIso5_ge4 (by omega)]

end OMA.P_oeis_a146126_R2_H2

theorem OMA.solution : OMA.R_oeis_a146126_R2.H2 :=
  OMA.P_oeis_a146126_R2_H2.solution_aux
