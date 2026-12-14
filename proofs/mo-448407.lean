import OMAStatements.S_mo_448407
import Mathlib

namespace OMA.Aux448407

def det (a b c : ℝ × ℝ) : ℝ := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

lemma collinear_of_det (a b c : ℝ × ℝ) (hab : a ≠ b) (h : det a b c = 0) :
    Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  unfold det at h
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · by_cases h1 : b.1 - a.1 = 0
    · have h2 : b.2 - a.2 ≠ 0 := by
        intro h2; apply hab; ext <;> linarith
      refine ⟨(p.2 - a.2) / (b.2 - a.2), ?_⟩
      ext
      · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        have : p.1 - a.1 = 0 := by
          have := h; rw [h1] at this
          have : (b.2 - a.2) * (p.1 - a.1) = 0 := by linarith
          rcases mul_eq_zero.1 this with h3 | h3
          · exact absurd h3 h2
          · exact h3
        rw [h1]; linarith
      · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp; ring
    · refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_⟩
      ext
      · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        field_simp; ring
      · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp
        linear_combination h

/-- general position on a finset -/
def GP (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0

lemma mem_os {a b v : ℝ × ℝ} (h : v ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ v = a + t • (b - a) := by
  rw [openSegment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨t, h0, h1, rfl⟩

lemma det_os {a b v : ℝ × ℝ} (h : v ∈ openSegment ℝ a b) (c d : ℝ × ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ det c d v = (1 - t) * det c d a + t * det c d b ∧ det a b v = 0 := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_os h
  refine ⟨t, h0, h1, ?_, ?_⟩ <;>
  · simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]; ring

/-- Crossing of open segments forces opposite signs. -/
lemma cross_signs {P : Finset (ℝ × ℝ)} (hP : GP P) {a b c d v : ℝ × ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : v ∈ openSegment ℝ a b) (h2 : v ∈ openSegment ℝ c d) :
    det a b c * det a b d < 0 ∧ det c d a * det c d b < 0 := by
  obtain ⟨u, hu0, hu1, hu, -⟩ := det_os h2 a b
  obtain ⟨t, ht0, ht1, ht, -⟩ := det_os h1 c d
  obtain ⟨-, -, -, -, hz1⟩ := det_os h1 a b
  obtain ⟨-, -, -, -, hz2⟩ := det_os h2 a b
  have e1 := hP a ha b hb c hc hab hac hbc
  have e2 := hP a ha b hb d hd hab had hbd
  have e3 := hP c hc d hd a ha hcd (Ne.symm hac) (Ne.symm had)
  have e4 := hP c hc d hd b hb hcd (Ne.symm hbc) (Ne.symm hbd)
  obtain ⟨-, -, -, -, hz3⟩ := det_os h2 c d
  rw [hz1] at hu; rw [hz3] at ht
  constructor
  · rcases lt_or_gt_of_ne e1 with h | h <;> rcases lt_or_gt_of_ne e2 with h' | h' <;> nlinarith
  · rcases lt_or_gt_of_ne e3 with h | h <;> rcases lt_or_gt_of_ne e4 with h' | h' <;> nlinarith

/-- Opposite signs give a crossing point. -/
lemma signs_cross {a b c d : ℝ × ℝ}
    (h1 : det a b c * det a b d < 0) (h2 : det c d a * det c d b < 0) :
    ∃ v, v ∈ openSegment ℝ a b ∧ v ∈ openSegment ℝ c d := by
  set A := det a b c; set B := det a b d; set C := det c d a; set D := det c d b
  have hAB : A - B ≠ 0 := by
    intro h
    have : A = B := by linarith
    rw [this] at h1; nlinarith
  have hCD : C - D ≠ 0 := by
    intro h
    have : C = D := by linarith
    rw [this] at h2; nlinarith
  refine ⟨a + (C / (C - D)) • (b - a), ?_, ?_⟩
  · rw [openSegment_eq_image']
    refine ⟨C / (C - D), ⟨?_, ?_⟩, rfl⟩
    · rcases lt_or_gt_of_ne hCD with h | h
      · apply div_pos_of_neg_of_neg _ h; nlinarith
      · apply div_pos _ h; nlinarith
    · rcases lt_or_gt_of_ne hCD with h | h
      · rw [div_lt_one_of_neg h]; nlinarith
      · rw [div_lt_one h]; nlinarith
  · rw [openSegment_eq_image']
    refine ⟨A / (A - B), ⟨?_, ?_⟩, ?_⟩
    · rcases lt_or_gt_of_ne hAB with h | h
      · apply div_pos_of_neg_of_neg _ h; nlinarith
      · apply div_pos _ h; nlinarith
    · rcases lt_or_gt_of_ne hAB with h | h
      · rw [div_lt_one_of_neg h]; nlinarith
      · rw [div_lt_one h]; nlinarith
    · simp only [A, B, C, D] at hAB hCD ⊢
      ext <;> simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hAB hCD ⊢ <;> field_simp <;> ring


lemma det_cyc (a b c : ℝ × ℝ) : det b c a = det a b c := by unfold det; ring
lemma det_swap (a b c : ℝ × ℝ) : det a c b = - det a b c := by unfold det; ring

lemma cross_unique {P : Finset (ℝ × ℝ)} (hP : GP P) {a b c d v w : ℝ × ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : v ∈ openSegment ℝ a b) (h2 : v ∈ openSegment ℝ c d)
    (h3 : w ∈ openSegment ℝ a b) (h4 : w ∈ openSegment ℝ c d) : v = w := by
  have hs := (cross_signs hP ha hb hc hd hab hac had hbc hbd hcd h1 h2).2
  obtain ⟨t, -, -, ht, -⟩ := det_os h1 c d
  obtain ⟨-, -, -, -, hz⟩ := det_os h2 c d
  obtain ⟨t', -, -, ht', -⟩ := det_os h3 c d
  obtain ⟨-, -, -, -, hz'⟩ := det_os h4 c d
  rw [hz] at ht; rw [hz'] at ht'
  have hne : det c d a - det c d b ≠ 0 := by
    intro h; have : det c d a = det c d b := by linarith
    rw [this] at hs; nlinarith
  have htt : t = t' := by
    have : (t - t') * (det c d a - det c d b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hne
  obtain ⟨t1, -, -, rfl⟩ := mem_os h1
  obtain ⟨t2, -, -, rfl⟩ := mem_os h3
  obtain ⟨s1, -, -, -, -⟩ := det_os h1 c d
  -- recompute parameters directly
  have e1 : det c d (a + t1 • (b - a)) = (1 - t1) * det c d a + t1 * det c d b := by
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]; ring
  have e2 : det c d (a + t2 • (b - a)) = (1 - t2) * det c d a + t2 * det c d b := by
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]; ring
  rw [hz] at e1; rw [hz'] at e2
  have : t1 = t2 := by
    have : (t1 - t2) * (det c d a - det c d b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hne
  rw [this]

lemma no_two {P : Finset (ℝ × ℝ)} (hP : GP P) {a b c d v w : ℝ × ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : v ∈ openSegment ℝ a b) (h2 : v ∈ openSegment ℝ c d)
    (h3 : w ∈ openSegment ℝ a c) (h4 : w ∈ openSegment ℝ b d) : False := by
  obtain ⟨x1, x2⟩ := cross_signs hP ha hb hc hd hab hac had hbc hbd hcd h1 h2
  obtain ⟨y1, y2⟩ := cross_signs hP ha hc hb hd hac hab had (Ne.symm hbc) hcd hbd h3 h4
  have id4 : det a b c - det a b d + det a c d - det b c d = 0 := by unfold det; ring
  rw [det_cyc a c d, det_cyc b c d] at x2
  rw [det_swap a b c] at y1
  rw [det_cyc a b d, det_swap b c d] at y2
  have e1 := hP a ha b hb c hc hab hac hbc
  have e2 := hP a ha b hb d hd hab had hbd
  have e3 := hP a ha c hc d hd hac had hcd
  have e4 := hP b hb c hc d hd hbc hbd hcd
  rcases lt_or_gt_of_ne e1 with h | h <;>
  rcases lt_or_gt_of_ne e2 with h' | h' <;>
  rcases lt_or_gt_of_ne e3 with h'' | h'' <;>
  rcases lt_or_gt_of_ne e4 with h''' | h''' <;>
  first
  | linarith
  | nlinarith

lemma perm4 {α : Type*} [DecidableEq α] (R : α → α → α → α → Prop)
    (s1 : ∀ x y z w, R x y z w → R y x z w) (s2 : ∀ x y z w, R x y z w → R z w x y)
    {a b c d a' b' c' d' : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d') (hbc' : b' ≠ c') (hbd' : b' ≠ d')
    (hcd' : c' ≠ d')
    (heq : ({a', b', c', d'} : Finset α) = {a, b, c, d}) (h : R a' b' c' d') :
    R a b c d ∨ R a c b d ∨ R a d b c := by
  have ma : a' ∈ ({a, b, c, d} : Finset α) := heq ▸ by simp
  have mb : b' ∈ ({a, b, c, d} : Finset α) := heq ▸ by simp
  have mc : c' ∈ ({a, b, c, d} : Finset α) := heq ▸ by simp
  have md : d' ∈ ({a, b, c, d} : Finset α) := heq ▸ by simp
  have g1 := s1 _ _ _ _ h
  have g2 := s2 _ _ _ _ h
  have g3 := s1 _ _ _ _ g2
  have g4 := s2 _ _ _ _ g1
  have g5 := s1 _ _ _ _ g4
  have g6 := s2 _ _ _ _ g3
  have g7 := s1 _ _ _ _ g6
  clear heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb mc md
  rcases ma with rfl | rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl | rfl <;>
  rcases mc with rfl | rfl | rfl | rfl <;> rcases md with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl ‹_›
  | exact Or.inl ‹_›
  | exact Or.inr (Or.inl ‹_›)
  | exact Or.inr (Or.inr ‹_›)


open Classical in
lemma card5 (P : Finset (Fin 5) → Prop) :
    ((Finset.univ.powersetCard 4).filter P).card =
      (if P {1,2,3,4} then 1 else 0) + (if P {0,2,3,4} then 1 else 0) +
      (if P {0,1,3,4} then 1 else 0) + (if P {0,1,2,4} then 1 else 0) +
      (if P {0,1,2,3} then 1 else 0) := by
  rw [show (Finset.univ : Finset (Fin 5)).powersetCard 4 =
    {{1,2,3,4}, {0,2,3,4}, {0,1,3,4}, {0,1,2,4}, {0,1,2,3}} by decide]
  rw [Finset.card_filter]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sgn_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y < 0 ↔ (decide (0 < x) != decide (0 < y)) = true := by
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with h' | h'
  · have : 0 < x * y := mul_pos_of_neg_of_neg h h'
    simp [not_lt.2 h.le, not_lt.2 h'.le]; linarith
  · have : x * y < 0 := mul_neg_of_neg_of_pos h h'
    simp [not_lt.2 h.le, h', this]
  · have : x * y < 0 := mul_neg_of_pos_of_neg h h'
    simp [h, not_lt.2 h'.le, this]
  · have : 0 < x * y := mul_pos h h'
    simp [h, h']; linarith

lemma dec_neg {x y : ℝ} (h : x = -y) (hy : y ≠ 0) : decide (0 < x) = !decide (0 < y) := by
  subst h
  rcases lt_or_gt_of_ne hy with h | h
  · have h2 : 0 < -y := by linarith
    simp [h2, not_lt.2 h.le]
  · have h2 : ¬ 0 < -y := by linarith
    simp [h2, h]

lemma four_term {x y z w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : x - y + z - w = 0) :
    ¬ (decide (0 < x) = true ∧ decide (0 < y) = false ∧ decide (0 < z) = true ∧
        decide (0 < w) = false) ∧
    ¬ (decide (0 < x) = false ∧ decide (0 < y) = true ∧ decide (0 < z) = false ∧
        decide (0 < w) = true) := by
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have : y < 0 := lt_of_le_of_ne h2 hy
    have : w < 0 := lt_of_le_of_ne h4 hw
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    have : x < 0 := lt_of_le_of_ne h1 hx
    have : z < 0 := lt_of_le_of_ne h3 hz
    linarith

def Cr (a b c d : ℝ × ℝ) : Prop := ∃ v, v ∈ openSegment ℝ a b ∧ v ∈ openSegment ℝ c d

lemma cr_iff {P : Finset (ℝ × ℝ)} (hP : GP P) {a b c d : ℝ × ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Cr a b c d ↔ (decide (0 < det a b c) != decide (0 < det a b d)) = true ∧
      (decide (0 < det c d a) != decide (0 < det c d b)) = true := by
  rw [← sgn_mul (hP a ha b hb c hc hab hac hbc) (hP a ha b hb d hd hab had hbd),
    ← sgn_mul (hP c hc d hd a ha hcd (Ne.symm hac) (Ne.symm had))
      (hP c hc d hd b hb hcd (Ne.symm hbc) (Ne.symm hbd))]
  constructor
  · rintro ⟨v, h1, h2⟩
    exact cross_signs hP ha hb hc hd hab hac had hbc hbd hcd h1 h2
  · rintro ⟨h1, h2⟩
    exact signs_cross h1 h2

def CrossAt (Q : Finset (ℝ × ℝ)) (v : ℝ × ℝ) : Prop :=
  ∃ a b c d, Q = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    v ∈ openSegment ℝ a b ∧ v ∈ openSegment ℝ c d

def Conv (Q : Finset (ℝ × ℝ)) : Prop := ∃ v, CrossAt Q v

lemma conv_iff {a b c d : ℝ × ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Conv {a, b, c, d} ↔ Cr a b c d ∨ Cr a c b d ∨ Cr a d b c := by
  constructor
  · rintro ⟨v, a', b', c', d', heq, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have := perm4 (fun x y z w => v ∈ openSegment ℝ x y ∧ v ∈ openSegment ℝ z w)
      (fun x y z w h => ⟨openSegment_symm ℝ x y ▸ h.1, h.2⟩) (fun x y z w h => ⟨h.2, h.1⟩)
      hab hac had hbc hbd hcd h1 h2 h3 h4 h5 h6 heq.symm ⟨h7, h8⟩
    rcases this with h | h | h
    · exact Or.inl ⟨v, h⟩
    · exact Or.inr (Or.inl ⟨v, h⟩)
    · exact Or.inr (Or.inr ⟨v, h⟩)
  · rintro (⟨v, h⟩ | ⟨v, h⟩ | ⟨v, h⟩)
    · exact ⟨v, a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, h⟩
    · exact ⟨v, a, c, b, d, by ext; simp; tauto, hac, hab, had, Ne.symm hbc, hcd, hbd, h⟩
    · exact ⟨v, a, d, b, c, by ext; simp; tauto, had, hab, hac, Ne.symm hbd, Ne.symm hcd, hbc, h⟩


set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5_fff : ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (false = true ∧ false = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (false = false ∧ false = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (false = true ∧ false = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (false = false ∧ false = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (false = true ∧ false = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (false = false ∧ false = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((false != false) = true ∧ (b5 != b8) = true) ∨ (((!false) != b5) = true ∧ (false != (!b8)) = true) ∨ (((!false) != (!b5)) = true ∧ (false != b8) = true) then 1 else 0) +
      (if ((false != false) = true ∧ (b4 != b7) = true) ∨ (((!false) != b4) = true ∧ (false != (!b7)) = true) ∨ (((!false) != (!b4)) = true ∧ (false != b7) = true) then 1 else 0) +
      (if ((false != false) = true ∧ (b3 != b6) = true) ∨ (((!false) != b3) = true ∧ (false != (!b6)) = true) ∨ (((!false) != (!b3)) = true ∧ (false != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5_fft : ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (false = true ∧ false = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (false = false ∧ false = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (false = true ∧ true = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (false = false ∧ true = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (false = true ∧ true = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (false = false ∧ true = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((false != true) = true ∧ (b5 != b8) = true) ∨ (((!false) != b5) = true ∧ (true != (!b8)) = true) ∨ (((!true) != (!b5)) = true ∧ (false != b8) = true) then 1 else 0) +
      (if ((false != true) = true ∧ (b4 != b7) = true) ∨ (((!false) != b4) = true ∧ (true != (!b7)) = true) ∨ (((!true) != (!b4)) = true ∧ (false != b7) = true) then 1 else 0) +
      (if ((false != false) = true ∧ (b3 != b6) = true) ∨ (((!false) != b3) = true ∧ (false != (!b6)) = true) ∨ (((!false) != (!b3)) = true ∧ (false != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5_ftf : ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (false = true ∧ true = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (false = false ∧ true = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (false = true ∧ false = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (false = false ∧ false = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (true = true ∧ false = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (true = false ∧ false = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((true != false) = true ∧ (b5 != b8) = true) ∨ (((!true) != b5) = true ∧ (false != (!b8)) = true) ∨ (((!false) != (!b5)) = true ∧ (true != b8) = true) then 1 else 0) +
      (if ((false != false) = true ∧ (b4 != b7) = true) ∨ (((!false) != b4) = true ∧ (false != (!b7)) = true) ∨ (((!false) != (!b4)) = true ∧ (false != b7) = true) then 1 else 0) +
      (if ((false != true) = true ∧ (b3 != b6) = true) ∨ (((!false) != b3) = true ∧ (true != (!b6)) = true) ∨ (((!true) != (!b3)) = true ∧ (false != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5_ftt : ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (false = true ∧ true = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (false = false ∧ true = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (false = true ∧ true = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (false = false ∧ true = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (true = true ∧ true = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (true = false ∧ true = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((true != true) = true ∧ (b5 != b8) = true) ∨ (((!true) != b5) = true ∧ (true != (!b8)) = true) ∨ (((!true) != (!b5)) = true ∧ (true != b8) = true) then 1 else 0) +
      (if ((false != true) = true ∧ (b4 != b7) = true) ∨ (((!false) != b4) = true ∧ (true != (!b7)) = true) ∨ (((!true) != (!b4)) = true ∧ (false != b7) = true) then 1 else 0) +
      (if ((false != true) = true ∧ (b3 != b6) = true) ∨ (((!false) != b3) = true ∧ (true != (!b6)) = true) ∨ (((!true) != (!b3)) = true ∧ (false != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5_tff : ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (true = true ∧ false = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (true = false ∧ false = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (true = true ∧ false = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (true = false ∧ false = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (false = true ∧ false = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (false = false ∧ false = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((false != false) = true ∧ (b5 != b8) = true) ∨ (((!false) != b5) = true ∧ (false != (!b8)) = true) ∨ (((!false) != (!b5)) = true ∧ (false != b8) = true) then 1 else 0) +
      (if ((true != false) = true ∧ (b4 != b7) = true) ∨ (((!true) != b4) = true ∧ (false != (!b7)) = true) ∨ (((!false) != (!b4)) = true ∧ (true != b7) = true) then 1 else 0) +
      (if ((true != false) = true ∧ (b3 != b6) = true) ∨ (((!true) != b3) = true ∧ (false != (!b6)) = true) ∨ (((!false) != (!b3)) = true ∧ (true != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5_tft : ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (true = true ∧ false = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (true = false ∧ false = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (true = true ∧ true = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (true = false ∧ true = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (false = true ∧ true = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (false = false ∧ true = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((false != true) = true ∧ (b5 != b8) = true) ∨ (((!false) != b5) = true ∧ (true != (!b8)) = true) ∨ (((!true) != (!b5)) = true ∧ (false != b8) = true) then 1 else 0) +
      (if ((true != true) = true ∧ (b4 != b7) = true) ∨ (((!true) != b4) = true ∧ (true != (!b7)) = true) ∨ (((!true) != (!b4)) = true ∧ (true != b7) = true) then 1 else 0) +
      (if ((true != false) = true ∧ (b3 != b6) = true) ∨ (((!true) != b3) = true ∧ (false != (!b6)) = true) ∨ (((!false) != (!b3)) = true ∧ (true != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5_ttf : ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (true = true ∧ true = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (true = false ∧ true = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (true = true ∧ false = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (true = false ∧ false = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (true = true ∧ false = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (true = false ∧ false = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((true != false) = true ∧ (b5 != b8) = true) ∨ (((!true) != b5) = true ∧ (false != (!b8)) = true) ∨ (((!false) != (!b5)) = true ∧ (true != b8) = true) then 1 else 0) +
      (if ((true != false) = true ∧ (b4 != b7) = true) ∨ (((!true) != b4) = true ∧ (false != (!b7)) = true) ∨ (((!false) != (!b4)) = true ∧ (true != b7) = true) then 1 else 0) +
      (if ((true != true) = true ∧ (b3 != b6) = true) ∨ (((!true) != b3) = true ∧ (true != (!b6)) = true) ∨ (((!true) != (!b3)) = true ∧ (true != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5_ttt : ∀ b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (true = true ∧ true = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (true = false ∧ true = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (true = true ∧ true = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (true = false ∧ true = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (true = true ∧ true = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (true = false ∧ true = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((true != true) = true ∧ (b5 != b8) = true) ∨ (((!true) != b5) = true ∧ (true != (!b8)) = true) ∨ (((!true) != (!b5)) = true ∧ (true != b8) = true) then 1 else 0) +
      (if ((true != true) = true ∧ (b4 != b7) = true) ∨ (((!true) != b4) = true ∧ (true != (!b7)) = true) ∨ (((!true) != (!b4)) = true ∧ (true != b7) = true) then 1 else 0) +
      (if ((true != true) = true ∧ (b3 != b6) = true) ∨ (((!true) != b3) = true ∧ (true != (!b6)) = true) ∨ (((!true) != (!b3)) = true ∧ (true != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma dec5 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (¬ (b0 = true ∧ b1 = false ∧ b3 = true ∧ b6 = false) ∧ ¬ (b0 = false ∧ b1 = true ∧ b3 = false ∧ b6 = true)) →
    (¬ (b0 = true ∧ b2 = false ∧ b4 = true ∧ b7 = false) ∧ ¬ (b0 = false ∧ b2 = true ∧ b4 = false ∧ b7 = true)) →
    (¬ (b1 = true ∧ b2 = false ∧ b5 = true ∧ b8 = false) ∧ ¬ (b1 = false ∧ b2 = true ∧ b5 = false ∧ b8 = true)) →
    (¬ (b3 = true ∧ b4 = false ∧ b5 = true ∧ b9 = false) ∧ ¬ (b3 = false ∧ b4 = true ∧ b5 = false ∧ b9 = true)) →
    (¬ (b6 = true ∧ b7 = false ∧ b8 = true ∧ b9 = false) ∧ ¬ (b6 = false ∧ b7 = true ∧ b8 = false ∧ b9 = true)) →
    (if ((b6 != b7) = true ∧ (b8 != b9) = true) ∨ (((!b6) != b8) = true ∧ (b7 != (!b9)) = true) ∨ (((!b7) != (!b8)) = true ∧ (b6 != b9) = true) then 1 else 0) +
      (if ((b3 != b4) = true ∧ (b5 != b9) = true) ∨ (((!b3) != b5) = true ∧ (b4 != (!b9)) = true) ∨ (((!b4) != (!b5)) = true ∧ (b3 != b9) = true) then 1 else 0) +
      (if ((b1 != b2) = true ∧ (b5 != b8) = true) ∨ (((!b1) != b5) = true ∧ (b2 != (!b8)) = true) ∨ (((!b2) != (!b5)) = true ∧ (b1 != b8) = true) then 1 else 0) +
      (if ((b0 != b2) = true ∧ (b4 != b7) = true) ∨ (((!b0) != b4) = true ∧ (b2 != (!b7)) = true) ∨ (((!b2) != (!b4)) = true ∧ (b0 != b7) = true) then 1 else 0) +
      (if ((b0 != b1) = true ∧ (b3 != b6) = true) ∨ (((!b0) != b3) = true ∧ (b1 != (!b6)) = true) ∨ (((!b1) != (!b3)) = true ∧ (b0 != b6) = true) then 1 else 0) ∈ ({1, 3, 5} : Finset ℕ) := by
  intro b0 b1 b2
  cases b0 <;> cases b1 <;> cases b2
  all_goals first
    | exact dec5_fff
    | exact dec5_fft
    | exact dec5_ftf
    | exact dec5_ftt
    | exact dec5_tff
    | exact dec5_tft
    | exact dec5_ttf
    | exact dec5_ttt

open Classical in
lemma T5core {P : Finset (ℝ × ℝ)} (hP : GP P) (q : Fin 5 → ℝ × ℝ) (hq : ∀ i, q i ∈ P)
    (hinj : Function.Injective q) :
    ((Finset.univ.powersetCard 4).filter (fun s : Finset (Fin 5) => Conv (s.map ⟨q, hinj⟩))).card
      ∈ ({1, 3, 5} : Finset ℕ) := by
  have hne : ∀ i j : Fin 5, i ≠ j → q i ≠ q j := fun i j h => hinj.ne h
  have hnz : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → det (q i) (q j) (q k) ≠ 0 :=
    fun i j k h1 h2 h3 => hP _ (hq i) _ (hq j) _ (hq k) (hne _ _ h1) (hne _ _ h2) (hne _ _ h3)
  rw [card5]
  simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk]
  rw [conv_iff (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide))]
  rw [conv_iff (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide))]
  rw [conv_iff (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 3 4 (by decide))]
  rw [conv_iff (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 1 2 (by decide)) (hne 1 4 (by decide)) (hne 2 4 (by decide))]
  rw [conv_iff (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))]
  rw [cr_iff hP (hq 1) (hq 2) (hq 3) (hq 4) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide))]
  rw [cr_iff hP (hq 1) (hq 3) (hq 2) (hq 4) (hne 1 3 (by decide)) (hne 1 2 (by decide)) (hne 1 4 (by decide)) (hne 3 2 (by decide)) (hne 3 4 (by decide)) (hne 2 4 (by decide))]
  rw [cr_iff hP (hq 1) (hq 4) (hq 2) (hq 3) (hne 1 4 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 4 2 (by decide)) (hne 4 3 (by decide)) (hne 2 3 (by decide))]
  rw [cr_iff hP (hq 0) (hq 2) (hq 3) (hq 4) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide))]
  rw [cr_iff hP (hq 0) (hq 3) (hq 2) (hq 4) (hne 0 3 (by decide)) (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 3 2 (by decide)) (hne 3 4 (by decide)) (hne 2 4 (by decide))]
  rw [cr_iff hP (hq 0) (hq 4) (hq 2) (hq 3) (hne 0 4 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 4 2 (by decide)) (hne 4 3 (by decide)) (hne 2 3 (by decide))]
  rw [cr_iff hP (hq 0) (hq 1) (hq 3) (hq 4) (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 3 4 (by decide))]
  rw [cr_iff hP (hq 0) (hq 3) (hq 1) (hq 4) (hne 0 3 (by decide)) (hne 0 1 (by decide)) (hne 0 4 (by decide)) (hne 3 1 (by decide)) (hne 3 4 (by decide)) (hne 1 4 (by decide))]
  rw [cr_iff hP (hq 0) (hq 4) (hq 1) (hq 3) (hne 0 4 (by decide)) (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 4 1 (by decide)) (hne 4 3 (by decide)) (hne 1 3 (by decide))]
  rw [cr_iff hP (hq 0) (hq 1) (hq 2) (hq 4) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 1 2 (by decide)) (hne 1 4 (by decide)) (hne 2 4 (by decide))]
  rw [cr_iff hP (hq 0) (hq 2) (hq 1) (hq 4) (hne 0 2 (by decide)) (hne 0 1 (by decide)) (hne 0 4 (by decide)) (hne 2 1 (by decide)) (hne 2 4 (by decide)) (hne 1 4 (by decide))]
  rw [cr_iff hP (hq 0) (hq 4) (hq 1) (hq 2) (hne 0 4 (by decide)) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 4 1 (by decide)) (hne 4 2 (by decide)) (hne 1 2 (by decide))]
  rw [cr_iff hP (hq 0) (hq 1) (hq 2) (hq 3) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))]
  rw [cr_iff hP (hq 0) (hq 2) (hq 1) (hq 3) (hne 0 2 (by decide)) (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 2 1 (by decide)) (hne 2 3 (by decide)) (hne 1 3 (by decide))]
  rw [cr_iff hP (hq 0) (hq 3) (hq 1) (hq 2) (hne 0 3 (by decide)) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 3 1 (by decide)) (hne 3 2 (by decide)) (hne 1 2 (by decide))]
  have u0 : decide (0 < det (q 0) (q 2) (q 1)) = !decide (0 < det (q 0) (q 1) (q 2)) := dec_neg (by unfold det; ring) (hnz 0 1 2 (by decide) (by decide) (by decide))
  have u1 : decide (0 < det (q 0) (q 3) (q 1)) = !decide (0 < det (q 0) (q 1) (q 3)) := dec_neg (by unfold det; ring) (hnz 0 1 3 (by decide) (by decide) (by decide))
  have u2 : decide (0 < det (q 0) (q 3) (q 2)) = !decide (0 < det (q 0) (q 2) (q 3)) := dec_neg (by unfold det; ring) (hnz 0 2 3 (by decide) (by decide) (by decide))
  have u3 : decide (0 < det (q 0) (q 4) (q 1)) = !decide (0 < det (q 0) (q 1) (q 4)) := dec_neg (by unfold det; ring) (hnz 0 1 4 (by decide) (by decide) (by decide))
  have u4 : decide (0 < det (q 0) (q 4) (q 2)) = !decide (0 < det (q 0) (q 2) (q 4)) := dec_neg (by unfold det; ring) (hnz 0 2 4 (by decide) (by decide) (by decide))
  have u5 : decide (0 < det (q 0) (q 4) (q 3)) = !decide (0 < det (q 0) (q 3) (q 4)) := dec_neg (by unfold det; ring) (hnz 0 3 4 (by decide) (by decide) (by decide))
  have u6 : decide (0 < det (q 1) (q 2) (q 0)) = decide (0 < det (q 0) (q 1) (q 2)) := by rw [show det (q 1) (q 2) (q 0) = det (q 0) (q 1) (q 2) by unfold det; ring]
  have u7 : decide (0 < det (q 1) (q 3) (q 0)) = decide (0 < det (q 0) (q 1) (q 3)) := by rw [show det (q 1) (q 3) (q 0) = det (q 0) (q 1) (q 3) by unfold det; ring]
  have u8 : decide (0 < det (q 1) (q 3) (q 2)) = !decide (0 < det (q 1) (q 2) (q 3)) := dec_neg (by unfold det; ring) (hnz 1 2 3 (by decide) (by decide) (by decide))
  have u9 : decide (0 < det (q 1) (q 4) (q 0)) = decide (0 < det (q 0) (q 1) (q 4)) := by rw [show det (q 1) (q 4) (q 0) = det (q 0) (q 1) (q 4) by unfold det; ring]
  have u10 : decide (0 < det (q 1) (q 4) (q 2)) = !decide (0 < det (q 1) (q 2) (q 4)) := dec_neg (by unfold det; ring) (hnz 1 2 4 (by decide) (by decide) (by decide))
  have u11 : decide (0 < det (q 1) (q 4) (q 3)) = !decide (0 < det (q 1) (q 3) (q 4)) := dec_neg (by unfold det; ring) (hnz 1 3 4 (by decide) (by decide) (by decide))
  have u12 : decide (0 < det (q 2) (q 3) (q 0)) = decide (0 < det (q 0) (q 2) (q 3)) := by rw [show det (q 2) (q 3) (q 0) = det (q 0) (q 2) (q 3) by unfold det; ring]
  have u13 : decide (0 < det (q 2) (q 3) (q 1)) = decide (0 < det (q 1) (q 2) (q 3)) := by rw [show det (q 2) (q 3) (q 1) = det (q 1) (q 2) (q 3) by unfold det; ring]
  have u14 : decide (0 < det (q 2) (q 4) (q 0)) = decide (0 < det (q 0) (q 2) (q 4)) := by rw [show det (q 2) (q 4) (q 0) = det (q 0) (q 2) (q 4) by unfold det; ring]
  have u15 : decide (0 < det (q 2) (q 4) (q 1)) = decide (0 < det (q 1) (q 2) (q 4)) := by rw [show det (q 2) (q 4) (q 1) = det (q 1) (q 2) (q 4) by unfold det; ring]
  have u16 : decide (0 < det (q 2) (q 4) (q 3)) = !decide (0 < det (q 2) (q 3) (q 4)) := dec_neg (by unfold det; ring) (hnz 2 3 4 (by decide) (by decide) (by decide))
  have u17 : decide (0 < det (q 3) (q 4) (q 0)) = decide (0 < det (q 0) (q 3) (q 4)) := by rw [show det (q 3) (q 4) (q 0) = det (q 0) (q 3) (q 4) by unfold det; ring]
  have u18 : decide (0 < det (q 3) (q 4) (q 1)) = decide (0 < det (q 1) (q 3) (q 4)) := by rw [show det (q 3) (q 4) (q 1) = det (q 1) (q 3) (q 4) by unfold det; ring]
  have u19 : decide (0 < det (q 3) (q 4) (q 2)) = decide (0 < det (q 2) (q 3) (q 4)) := by rw [show det (q 3) (q 4) (q 2) = det (q 2) (q 3) (q 4) by unfold det; ring]
  rw [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]
  have f0 := four_term (hnz 0 1 2 (by decide) (by decide) (by decide)) (hnz 0 1 3 (by decide) (by decide) (by decide)) (hnz 0 2 3 (by decide) (by decide) (by decide)) (hnz 1 2 3 (by decide) (by decide) (by decide)) (by unfold det; ring)
  have f1 := four_term (hnz 0 1 2 (by decide) (by decide) (by decide)) (hnz 0 1 4 (by decide) (by decide) (by decide)) (hnz 0 2 4 (by decide) (by decide) (by decide)) (hnz 1 2 4 (by decide) (by decide) (by decide)) (by unfold det; ring)
  have f2 := four_term (hnz 0 1 3 (by decide) (by decide) (by decide)) (hnz 0 1 4 (by decide) (by decide) (by decide)) (hnz 0 3 4 (by decide) (by decide) (by decide)) (hnz 1 3 4 (by decide) (by decide) (by decide)) (by unfold det; ring)
  have f3 := four_term (hnz 0 2 3 (by decide) (by decide) (by decide)) (hnz 0 2 4 (by decide) (by decide) (by decide)) (hnz 0 3 4 (by decide) (by decide) (by decide)) (hnz 2 3 4 (by decide) (by decide) (by decide)) (by unfold det; ring)
  have f4 := four_term (hnz 1 2 3 (by decide) (by decide) (by decide)) (hnz 1 2 4 (by decide) (by decide) (by decide)) (hnz 1 3 4 (by decide) (by decide) (by decide)) (hnz 2 3 4 (by decide) (by decide) (by decide)) (by unfold det; ring)
  generalize decide (0 < det (q 0) (q 1) (q 2)) = b0 at *
  generalize decide (0 < det (q 0) (q 1) (q 3)) = b1 at *
  generalize decide (0 < det (q 0) (q 1) (q 4)) = b2 at *
  generalize decide (0 < det (q 0) (q 2) (q 3)) = b3 at *
  generalize decide (0 < det (q 0) (q 2) (q 4)) = b4 at *
  generalize decide (0 < det (q 0) (q 3) (q 4)) = b5 at *
  generalize decide (0 < det (q 1) (q 2) (q 3)) = b6 at *
  generalize decide (0 < det (q 1) (q 2) (q 4)) = b7 at *
  generalize decide (0 < det (q 1) (q 3) (q 4)) = b8 at *
  generalize decide (0 < det (q 2) (q 3) (q 4)) = b9 at *
  convert dec5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 f0 f1 f2 f3 f4


lemma same_end {P : Finset (ℝ × ℝ)} (hP : GP P) {a b d v : ℝ × ℝ} (ha : a ∈ P) (hb : b ∈ P)
    (hd : d ∈ P) (hab : a ≠ b) (had : a ≠ d) (h1 : v ∈ openSegment ℝ a b)
    (h2 : v ∈ openSegment ℝ a d) : b = d := by
  by_contra hbd
  obtain ⟨u, hu0, -, hu, -⟩ := det_os h2 a b
  obtain ⟨-, -, -, -, hz⟩ := det_os h1 a b
  have h0 : det a b a = 0 := by unfold det; ring
  rw [hz, h0] at hu
  have : u * det a b d = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact hP a ha b hb d hd hab had hbd h

lemma seg4 {P : Finset (ℝ × ℝ)} (hP : GP P) {a b c d v : ℝ × ℝ} (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (hd : d ∈ P) (hab : a ≠ b) (hcd : c ≠ d) (h1 : v ∈ openSegment ℝ a b)
    (h2 : v ∈ openSegment ℝ c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
  by_cases hac : a = c
  · subst hac; exact Or.inl ⟨rfl, same_end hP ha hb hd hab hcd h1 h2⟩
  by_cases had : a = d
  · subst had
    rw [openSegment_symm] at h2
    exact Or.inr (Or.inl ⟨rfl, same_end hP ha hb hc hab (Ne.symm hcd) h1 h2⟩)
  by_cases hbc : b = c
  · subst hbc
    rw [openSegment_symm] at h1
    exact Or.inr (Or.inl ⟨(same_end hP hb ha hd (Ne.symm hab) hcd h1 h2), rfl⟩)
  by_cases hbd : b = d
  · subst hbd
    rw [openSegment_symm] at h1 h2
    exact Or.inl ⟨same_end hP hb ha hc (Ne.symm hab) (Ne.symm hcd) h1 h2, rfl⟩
  exact Or.inr (Or.inr ⟨hac, had, hbc, hbd⟩)

open Classical

noncomputable def Seg (v : ℝ × ℝ) (W : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) :=
  (W.powersetCard 2).filter (fun e => ∃ a b, e = {a, b} ∧ a ≠ b ∧ v ∈ openSegment ℝ a b)

noncomputable def CW (W : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) :=
  (W.powersetCard 4).filter Conv

lemma seg_disjoint {P W : Finset (ℝ × ℝ)} (hP : GP P) (hW : W ⊆ P) {v : ℝ × ℝ}
    {e f : Finset (ℝ × ℝ)} (he : e ∈ Seg v W) (hf : f ∈ Seg v W) (hef : e ≠ f) :
    Disjoint e f := by
  simp only [Seg, Finset.mem_filter, Finset.mem_powersetCard] at he hf
  obtain ⟨⟨heW, -⟩, a, b, rfl, hab, h1⟩ := he
  obtain ⟨⟨hfW, -⟩, c, d, rfl, hcd, h2⟩ := hf
  have ha : a ∈ P := hW (heW (by simp))
  have hb : b ∈ P := hW (heW (by simp))
  have hc : c ∈ P := hW (hfW (by simp))
  have hd : d ∈ P := hW (hfW (by simp))
  rcases seg4 hP ha hb hc hd hab hcd h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h3, h4, h5, h6⟩
  · exact absurd rfl hef
  · exact absurd (Finset.pair_comm _ _) hef
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> simp_all

lemma seg_card {P W : Finset (ℝ × ℝ)} (hP : GP P) (hW : W ⊆ P) (v : ℝ × ℝ) :
    2 * (Seg v W).card ≤ W.card := by
  have h := Finset.card_biUnion (s := Seg v W) (t := id) (fun e he f hf hef =>
    seg_disjoint hP hW he hf hef)
  have h2 : ∀ e ∈ Seg v W, (id e).card = 2 := by
    intro e he
    simp only [Seg, Finset.mem_filter, Finset.mem_powersetCard] at he
    exact he.1.2
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h
  have h3 : (Seg v W).biUnion id ⊆ W := by
    intro x hx
    simp only [Finset.mem_biUnion, id] at hx
    obtain ⟨e, he, hx⟩ := hx
    simp only [Seg, Finset.mem_filter, Finset.mem_powersetCard] at he
    exact he.1.1 hx
  have := Finset.card_le_card h3
  omega

lemma four_eq (a b c d : ℝ × ℝ) : ({a, b} : Finset (ℝ × ℝ)) ∪ {c, d} = {a, b, c, d} := by
  ext x; simp; tauto

lemma card4 {a b c d : ℝ × ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset (ℝ × ℝ)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

lemma fib_card {P W : Finset (ℝ × ℝ)} (hP : GP P) (hW : W ⊆ P) (v : ℝ × ℝ) :
    ((CW W).filter (fun Q => CrossAt Q v)).card = (Seg v W).card.choose 2 := by
  rw [← Finset.card_powersetCard]
  symm
  apply Finset.card_bij (fun T _ => T.sup id)
  · intro T hT
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hT
    obtain ⟨hTs, e, f, hef, rfl⟩ := hT
    have he : e ∈ Seg v W := hTs (by simp)
    have hf : f ∈ Seg v W := hTs (by simp)
    have hdis := seg_disjoint hP hW he hf hef
    simp only [Seg, Finset.mem_filter, Finset.mem_powersetCard] at he hf
    obtain ⟨⟨heW, -⟩, a, b, rfl, hab, h1⟩ := he
    obtain ⟨⟨hfW, -⟩, c, d, rfl, hcd, h2⟩ := hf
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton] at hdis
    have hac : a ≠ c := fun h => hdis (Or.inl rfl) (Or.inl h)
    have had : a ≠ d := fun h => hdis (Or.inl rfl) (Or.inr h)
    have hbc : b ≠ c := fun h => hdis (Or.inr rfl) (Or.inl h)
    have hbd : b ≠ d := fun h => hdis (Or.inr rfl) (Or.inr h)
    have hsup : ({{a, b}, {c, d}} : Finset (Finset (ℝ × ℝ))).sup id = {a, b, c, d} := by
      rw [Finset.sup_insert, Finset.sup_singleton]; exact four_eq a b c d
    rw [hsup]
    have hcr : CrossAt {a, b, c, d} v := ⟨a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, h1, h2⟩
    simp only [CW, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨?_, card4 hab hac had hbc hbd hcd⟩, v, hcr⟩, hcr⟩
    rw [← four_eq]; exact Finset.union_subset heW hfW
  · intro T1 hT1 T2 hT2 heq
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hT1 hT2
    obtain ⟨hT1s, e, f, hef, rfl⟩ := hT1
    obtain ⟨hT2s, e', f', hef', rfl⟩ := hT2
    simp only [Finset.sup_insert, Finset.sup_singleton, id] at heq
    have he : e ∈ Seg v W := hT1s (by simp)
    have hf : f ∈ Seg v W := hT1s (by simp)
    have he' : e' ∈ Seg v W := hT2s (by simp)
    have hf' : f' ∈ Seg v W := hT2s (by simp)
    have ne : ∀ g ∈ Seg v W, g.Nonempty := by
      intro g hg
      simp only [Seg, Finset.mem_filter, Finset.mem_powersetCard] at hg
      rw [← Finset.card_pos, hg.1.2]; norm_num
    have key : ∀ g ∈ Seg v W, g ⊆ e ⊔ f → g = e ∨ g = f := by
      intro g hg hsub
      by_contra hne
      simp only [not_or] at hne
      have d1 := seg_disjoint hP hW hg he hne.1
      have d2 := seg_disjoint hP hW hg hf hne.2
      obtain ⟨x, hx⟩ := ne g hg
      have := hsub hx
      simp only [Finset.sup_eq_union, Finset.mem_union] at this
      rcases this with h | h
      · exact Finset.disjoint_left.1 d1 hx h
      · exact Finset.disjoint_left.1 d2 hx h
    have k1 := key e' he' (by rw [heq]; exact le_sup_left)
    have k2 := key f' hf' (by rw [heq]; exact le_sup_right)
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
    · exact absurd rfl hef'
    · rfl
    · exact Finset.pair_comm _ _
    · exact absurd rfl hef'
  · intro Q hQ
    simp only [CW, Finset.mem_filter, Finset.mem_powersetCard] at hQ
    obtain ⟨⟨⟨hQW, -⟩, -⟩, a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, h1, h2⟩ := hQ
    refine ⟨{{a, b}, {c, d}}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      constructor
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · simp only [Seg, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨fun x hx => hQW (by simp at hx ⊢; tauto), Finset.card_pair hab⟩, a, b, rfl, hab, h1⟩
        · simp only [Seg, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨fun x hx => hQW (by simp at hx ⊢; tauto), Finset.card_pair hcd⟩, c, d, rfl, hcd, h2⟩
      · apply Finset.card_pair
        intro h
        have : a ∈ ({c, d} : Finset (ℝ × ℝ)) := h ▸ (by simp)
        simp at this; tauto
    · rw [Finset.sup_insert, Finset.sup_singleton]; exact four_eq a b c d


end OMA.Aux448407


namespace OMA.Aux448407
open Classical

lemma count_super {α : Type*} [DecidableEq α] {W Q : Finset α} (hQ : Q ⊆ W) (hc : Q.card = 4) :
    ((W.powersetCard 5).filter (fun F => Q ⊆ F)).card = W.card - 4 := by
  have : (W.powersetCard 5).filter (fun F => Q ⊆ F) = (W \ Q).image (fun u => insert u Q) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hFW, hF5⟩, hQF⟩
      have h1 : (F \ Q).card = 1 := by rw [Finset.card_sdiff_of_subset hQF]; omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
      have hu' : u ∈ F \ Q := by rw [hu]; simp
      rw [Finset.mem_sdiff] at hu'
      refine ⟨u, ⟨hFW hu'.1, hu'.2⟩, ?_⟩
      ext z
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hz)
        · exact hu'.1
        · exact hQF hz
      · intro hz
        by_cases hzQ : z ∈ Q
        · exact Or.inr hzQ
        · have : z ∈ F \ Q := Finset.mem_sdiff.2 ⟨hz, hzQ⟩
          rw [hu] at this; simp at this; exact Or.inl this
    · rintro ⟨u, ⟨huW, huQ⟩, rfl⟩
      refine ⟨⟨Finset.insert_subset huW hQ, ?_⟩, Finset.subset_insert _ _⟩
      rw [Finset.card_insert_of_notMem huQ, hc]
  rw [this, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hQ, hc]
  intro u hu u' hu' h
  simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hu hu'
  have : u ∈ insert u' Q := by
    have := Finset.mem_insert_self u Q
    simp only at h
    rw [h] at this; exact this
  rw [Finset.mem_insert] at this
  rcases this with h' | h'
  · exact h'
  · exact absurd h' hu.2

lemma dc {α : Type*} [DecidableEq α] (W : Finset α) (C : Finset (Finset α))
    (hC : ∀ Q ∈ C, Q ⊆ W ∧ Q.card = 4) :
    ∑ F ∈ W.powersetCard 5, (C.filter (fun Q => Q ⊆ F)).card = C.card * (W.card - 4) := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ Q ∈ C, (∑ F ∈ W.powersetCard 5, if Q ⊆ F then 1 else 0) = W.card - 4 := by
    intro Q hQ
    rw [← Finset.card_filter]
    exact count_super (hC Q hQ).1 (hC Q hQ).2
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]

lemma T5card {P F : Finset (ℝ × ℝ)} (hP : GP P) (hFP : F ⊆ P) (hF : F.card = 5) :
    (CW F).card ∈ ({1, 3, 5} : Finset ℕ) := by
  let e := F.equivFin
  let q : Fin 5 → ℝ × ℝ := fun i => (e.symm (Fin.cast hF.symm i) : ℝ × ℝ)
  have hinj : Function.Injective q := by
    intro i j h
    have := Subtype.val_injective h
    have := e.symm.injective this
    exact Fin.cast_injective _ this
  have hq : ∀ i, q i ∈ P := fun i => hFP (e.symm _).2
  have hFm : F = Finset.univ.map ⟨q, hinj⟩ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      refine ⟨Fin.cast hF (e ⟨x, hx⟩), ?_⟩
      simp [q]
    · rintro ⟨i, rfl⟩
      exact (e.symm _).2
  have := T5core hP q hq hinj
  rw [CW, hFm, Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
  convert this using 3
  simp [Finset.mapEmbedding_apply]

lemma cross_inner {P Q : Finset (ℝ × ℝ)} (hQ : Q ⊆ P) {v : ℝ × ℝ} (h : CrossAt Q v) :
    v ∈ OMA.S_mo_448407.innerPoints P := by
  obtain ⟨a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, h1, h2⟩ := h
  refine ⟨a, hQ (by simp), b, hQ (by simp), c, hQ (by simp), d, hQ (by simp), hab, hcd, ?_, h1, h2⟩
  intro h
  have : a ∈ ({c, d} : Set (ℝ × ℝ)) := h ▸ (by simp)
  simp at this; tauto

lemma inner_cross {P : Finset (ℝ × ℝ)} (hP : GP P) {v : ℝ × ℝ}
    (h : v ∈ OMA.S_mo_448407.innerPoints P) : ∃ Q ∈ CW P, CrossAt Q v := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1, h2⟩ := h
  rcases seg4 hP ha hb hc hd hab hcd h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hac, had, hbc, hbd⟩
  · exact absurd rfl hne
  · exact absurd (Set.pair_comm _ _) hne
  · have hcr : CrossAt {a, b, c, d} v := ⟨a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, h1, h2⟩
    refine ⟨{a, b, c, d}, ?_, hcr⟩
    simp only [CW, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, card4 hab hac had hbc hbd hcd⟩, v, hcr⟩
    intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption

lemma uniq {P Q : Finset (ℝ × ℝ)} (hP : GP P) (hQ : Q ⊆ P) {v w : ℝ × ℝ}
    (hv : CrossAt Q v) (hw : CrossAt Q w) : v = w := by
  obtain ⟨a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, h1, h2⟩ := hv
  obtain ⟨a', b', c', d', heq, h1', h2', h3', h4', h5', h6', h7, h8⟩ := hw
  have ha : a ∈ P := hQ (by simp)
  have hb : b ∈ P := hQ (by simp)
  have hc : c ∈ P := hQ (by simp)
  have hd : d ∈ P := hQ (by simp)
  have := perm4 (fun x y z u => w ∈ openSegment ℝ x y ∧ w ∈ openSegment ℝ z u)
    (fun x y z u h => ⟨openSegment_symm ℝ x y ▸ h.1, h.2⟩) (fun x y z u h => ⟨h.2, h.1⟩)
    hab hac had hbc hbd hcd h1' h2' h3' h4' h5' h6' heq.symm ⟨h7, h8⟩
  rcases this with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact cross_unique hP ha hb hc hd hab hac had hbc hbd hcd h1 h2 k1 k2
  · exact (no_two hP ha hb hc hd hab hac had hbc hbd hcd h1 h2 k1 k2).elim
  · rw [openSegment_symm] at h2
    exact (no_two hP ha hb hd hc hab had hac hbd hbc (Ne.symm hcd) h1 h2 k1 k2).elim


lemma five_one {P F : Finset (ℝ × ℝ)} (hP : GP P) {x y : ℝ × ℝ}
    (hI : OMA.S_mo_448407.innerPoints P = {x, y}) (hFP : F ⊆ P) (hF : F.card = 5) :
    (CW F).card = 1 := by
  have h := T5card hP hFP hF
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  by_contra hne
  have h3 : 2 < (CW F).card := by omega
  obtain ⟨Q1, Q2, Q3, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h3
  have conv : ∀ Q ∈ CW F, ∃ v, CrossAt Q v ∧ (v = x ∨ v = y) := by
    intro Q hQ
    simp only [CW, Finset.mem_filter, Finset.mem_powersetCard] at hQ
    obtain ⟨⟨hQF, -⟩, v, hv⟩ := hQ
    have := cross_inner (hQF.trans hFP) hv
    rw [hI] at this
    exact ⟨v, hv, this⟩
  have fib1 : ∀ v, ∀ Q ∈ CW F, ∀ Q' ∈ CW F, CrossAt Q v → CrossAt Q' v → Q = Q' := by
    intro v Q hQ Q' hQ' hv hv'
    have hc := fib_card hP hFP v
    have hs := seg_card hP hFP v
    rw [hF] at hs
    have hle : ((CW F).filter (fun Q => CrossAt Q v)).card ≤ 1 := by
      rw [hc]
      have : (Seg v F).card ≤ 2 := by omega
      interval_cases (Seg v F).card <;> simp
    exact Finset.card_le_one.1 hle Q (by simp [hQ, hv]) Q' (by simp [hQ', hv'])
  obtain ⟨v1, c1, e1⟩ := conv Q1 h1
  obtain ⟨v2, c2, e2⟩ := conv Q2 h2
  obtain ⟨v3, c3, e3⟩ := conv Q3 h3
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl
  all_goals first
    | exact h12 (fib1 _ Q1 h1 Q2 h2 c1 c2)
    | exact h13 (fib1 _ Q1 h1 Q3 h3 c1 c3)
    | exact h23 (fib1 _ Q2 h2 Q3 h3 c2 c3)

lemma keyW {P W : Finset (ℝ × ℝ)} (hP : GP P) {x y : ℝ × ℝ} (hxy : x ≠ y)
    (hI : OMA.S_mo_448407.innerPoints P = {x, y}) (hWP : W ⊆ P) :
    (CW W).card = ((CW W).filter (fun Q => CrossAt Q x)).card +
      ((CW W).filter (fun Q => CrossAt Q y)).card ∧
    (5 ≤ W.card → (CW W).card * (W.card - 4) = W.card.choose 5) ∧
    (CW W).card ≤ W.card.choose 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext Q
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hQ
        have hQ' := hQ
        simp only [CW, Finset.mem_filter, Finset.mem_powersetCard] at hQ'
        obtain ⟨⟨hQW, -⟩, v, hv⟩ := hQ'
        have := cross_inner (hQW.trans hWP) hv
        rw [hI] at this
        rcases this with rfl | rfl
        · exact Or.inl ⟨hQ, hv⟩
        · exact Or.inr ⟨hQ, hv⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rw [Finset.disjoint_filter]
      intro Q hQ hx hy
      simp only [CW, Finset.mem_filter, Finset.mem_powersetCard] at hQ
      exact hxy (uniq hP (hQ.1.1.trans hWP) hx hy)
  · intro h5
    rw [← dc W (CW W)]
    · have : ∀ F ∈ W.powersetCard 5, ((CW W).filter (fun Q => Q ⊆ F)).card = 1 := by
        intro F hF
        rw [Finset.mem_powersetCard] at hF
        rw [← five_one hP hI (hF.1.trans hWP) hF.2]
        congr 1
        ext Q
        simp only [CW, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨⟨-, h4⟩, hc⟩, hQF⟩
          exact ⟨⟨hQF, h4⟩, hc⟩
        · rintro ⟨⟨hQF, h4⟩, hc⟩
          exact ⟨⟨⟨hQF.trans hF.1, h4⟩, hc⟩, hQF⟩
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_powersetCard]
    · intro Q hQ
      simp only [CW, Finset.mem_filter, Finset.mem_powersetCard] at hQ
      exact hQ.1
  · rw [← Finset.card_powersetCard]
    exact Finset.card_le_card (Finset.filter_subset _ _)

lemma num1 (a b c m : ℕ) (ha : 2 * a ≤ m) (hb : 2 * b ≤ m) (hm : m ≤ 7)
    (hfx : 1 ≤ a.choose 2) (hfy : 1 ≤ b.choose 2) (k1 : c = a.choose 2 + b.choose 2)
    (k2 : 5 ≤ m → c * (m - 4) = m.choose 5) (k3 : c ≤ m.choose 4) : False := by
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  subst k1
  interval_cases m <;> interval_cases a <;> interval_cases b <;>
    simp [Nat.choose] at hfx hfy k2 k3 ⊢

lemma num2 (a b c : ℕ) (ha : 2 * a ≤ 7) (hb : 2 * b ≤ 7) (k1 : c = a.choose 2 + b.choose 2)
    (k2 : c * 3 = 21) : False := by
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  subst k1
  interval_cases a <;> interval_cases b <;> simp [Nat.choose] at k2

lemma final (P : Finset (ℝ × ℝ)) (hP : GP P)
    (h2 : (OMA.S_mo_448407.innerPoints P).ncard = 2) : False := by
  obtain ⟨x, y, hxy, hI⟩ := Set.ncard_eq_two.1 h2
  have fibs : ∀ W ⊆ P, ∀ v, ((CW W).filter (fun Q => CrossAt Q v)).card =
      (Seg v W).card.choose 2 ∧ 2 * (Seg v W).card ≤ W.card :=
    fun W hW v => ⟨fib_card hP hW v, seg_card hP hW v⟩
  by_cases h7 : P.card ≤ 7
  · obtain ⟨k1, k2, k3⟩ := keyW hP hxy hI (subset_refl P)
    obtain ⟨Qx, hQx, cx⟩ := inner_cross hP (show x ∈ OMA.S_mo_448407.innerPoints P by rw [hI]; simp)
    obtain ⟨Qy, hQy, cy⟩ := inner_cross hP (show y ∈ OMA.S_mo_448407.innerPoints P by rw [hI]; simp)
    have fx : 1 ≤ ((CW P).filter (fun Q => CrossAt Q x)).card :=
      Finset.card_pos.2 ⟨Qx, by simp [hQx, cx]⟩
    have fy : 1 ≤ ((CW P).filter (fun Q => CrossAt Q y)).card :=
      Finset.card_pos.2 ⟨Qy, by simp [hQy, cy]⟩
    obtain ⟨ex, sx⟩ := fibs P (subset_refl P) x
    obtain ⟨ey, sy⟩ := fibs P (subset_refl P) y
    rw [ex] at fx k1; rw [ey] at fy k1
    exact num1 _ _ _ _ sx sy h7 fx fy k1 k2 k3
  · obtain ⟨W, hWP, hW7⟩ := Finset.exists_subset_card_eq (show 7 ≤ P.card by omega)
    obtain ⟨k1, k2, -⟩ := keyW hP hxy hI hWP
    obtain ⟨ex, sx⟩ := fibs W hWP x
    obtain ⟨ey, sy⟩ := fibs W hWP y
    rw [ex, ey] at k1
    rw [hW7] at k2 sx sy
    exact num2 _ _ _ sx sy k1 (by have := k2 (by norm_num); simpa [Nat.choose] using this)

lemma gp_of {P : Finset (ℝ × ℝ)} (h : OMA.S_mo_448407.NoThreeCollinear P) : GP P := by
  intro a ha b hb c hc hab hac hbc hdet
  exact h a ha b hb c hc hab hac hbc (collinear_of_det a b c hab hdet)

end OMA.Aux448407

theorem OMA.solution : type_of% @OMA.S_mo_448407.main := by
  rintro ⟨P, hNC, hk⟩
  exact OMA.Aux448407.final P (OMA.Aux448407.gp_of hNC) hk
