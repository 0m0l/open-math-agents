import OMAStatements.S_mo_438323
open OMA.S_mo_438323
namespace TP
section
universe u
variable {X : Type u} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop}

/-! ### Part A1: betweenness, congruence, lines, half-turns, midpoints (any Tarski space) -/

theorem cong_refl (h : IsTarskiSpace B Cong) (a b : X) : Cong a b a b :=
  h.cong_inner_trans b a a b a b (h.cong_pseudo_refl b a) (h.cong_pseudo_refl b a)
theorem cong_symm (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : Cong a b c d) : Cong c d a b :=
  h.cong_inner_trans a b c d a b h1 (cong_refl h a b)
theorem cong_trans (h : IsTarskiSpace B Cong) {a b c d e f : X} (h1 : Cong a b c d) (h2 : Cong c d e f) : Cong a b e f :=
  h.cong_inner_trans c d a b e f (cong_symm h h1) h2
theorem cong_left (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : Cong a b c d) : Cong b a c d :=
  h.cong_inner_trans a b b a c d (h.cong_pseudo_refl a b) h1
theorem cong_right (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : Cong a b c d) : Cong a b d c :=
  cong_trans h h1 (h.cong_pseudo_refl c d)
theorem a1_flip (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : Cong a b c d) : Cong b a d c :=
  cong_left h (cong_right h h1)
theorem cong_zero (h : IsTarskiSpace B Cong) (a b : X) : Cong a a b b := by
  obtain ⟨x, -, hx⟩ := h.segment_construction a a b b
  have hh := h.cong_identity a x b hx
  rw [← hh] at hx
  exact hx
theorem cong_zero' (h : IsTarskiSpace B Cong) {a c d : X} (h1 : Cong a a c d) : c = d :=
  h.cong_identity c d a (cong_symm h h1)
theorem bet_right (h : IsTarskiSpace B Cong) (a b : X) : B a b b := by
  obtain ⟨x, h1, hx⟩ := h.segment_construction a b b b
  have hh := h.cong_identity b x b hx
  rw [← hh] at h1
  exact h1
theorem bet_symm (h : IsTarskiSpace B Cong) {a b c : X} (h1 : B a b c) : B c b a := by
  obtain ⟨x, h2, h3⟩ := h.inner_pasch a b c b c h1 (bet_right h b c)
  have hh := h.between_identity b x h2
  rw [← hh] at h3
  exact h3
theorem bet_left (h : IsTarskiSpace B Cong) (a b : X) : B a a b := bet_symm h (bet_right h b a)
theorem bet_antisymm (h : IsTarskiSpace B Cong) {a b c : X} (h1 : B a b c) (h2 : B b a c) : a = b := by
  obtain ⟨x, h3, h4⟩ := h.inner_pasch a b c b a h1 h2
  exact (h.between_identity a x h4).trans (h.between_identity b x h3).symm

theorem ext_uniq (h : IsTarskiSpace B Cong) {q a x y : X} (hne : q ≠ a) (h1 : B q a x) (h2 : B q a y)
    (h3 : Cong a x a y) : x = y :=
  (cong_zero' h (h.five_segment q a x x q a y x hne h1 h2 (cong_refl h q a) h3 (cong_refl h q x)
    (cong_refl h a x))).symm

/-- SST 3.5 -/
theorem bet_t1 (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : B a b d) (h2 : B b c d) : B a b c := by
  obtain ⟨x, h3, h4⟩ := h.inner_pasch a b d b c h1 h2
  have hh := h.between_identity b x h3
  rw [← hh] at h4
  exact bet_symm h h4
/-- SST 3.6 -/
theorem bet_t3 (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : B a b c) (h2 : B a c d) : B b c d :=
  bet_symm h (bet_t1 h (bet_symm h h2) (bet_symm h h1))
/-- SST 3.7 -/
theorem bet_t5 (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : B a b c) (h2 : B b c d) (hne : b ≠ c) : B a c d := by
  obtain ⟨x, h3, h4⟩ := h.segment_construction a c c d
  have hh : x = d := ext_uniq h hne (bet_t3 h h1 h3) h2 h4
  rw [hh] at h3
  exact h3
theorem bet_t2 (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : B a b d) (h2 : B b c d) : B a c d := by
  by_cases hbc : b = c
  · rw [← hbc]; exact h1
  · exact bet_t5 h (bet_t1 h h1 h2) h2 hbc
theorem bet_t4 (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : B a b c) (h2 : B a c d) : B a b d :=
  bet_symm h (bet_t2 h (bet_symm h h2) (bet_symm h h1))
theorem bet_t6 (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : B a b c) (h2 : B b c d) (hne : b ≠ c) : B a b d :=
  bet_symm h (bet_t5 h (bet_symm h h2) (bet_symm h h1) hne.symm)

/-- SST 2.11, 4.3, 4.2, 4.6, 2.12 -/
theorem cong_add (h : IsTarskiSpace B Cong) {a b c a' b' c' : X} (h1 : B a b c) (h2 : B a' b' c')
    (h3 : Cong a b a' b') (h4 : Cong b c b' c') : Cong a c a' c' := by
  by_cases hab : a = b
  · subst hab
    have hh := cong_zero' h h3
    subst hh
    exact h4
  · exact a1_flip h (h.five_segment a b c a a' b' c' a' hab h1 h2 h3 h4 (cong_zero h a a') (a1_flip h h3))
theorem five_in (h : IsTarskiSpace B Cong) {a b c d a' b' c' d' : X} (h1 : B a b c) (h2 : B a' b' c')
    (h3 : Cong a c a' c') (h4 : Cong b c b' c') (h5 : Cong a d a' d') (h6 : Cong c d c' d') : Cong b d b' d' := by
  by_cases hac : a = c
  · subst hac
    have e1 := h.between_identity a b h1
    have e2 := cong_zero' h h3
    subst e2
    have e3 := h.between_identity a' b' h2
    subst e1
    subst e3
    exact h5
  · obtain ⟨e, he1, he2⟩ := h.segment_construction a c a c
    obtain ⟨e', he1', he2'⟩ := h.segment_construction a' c' c e
    have hec : e ≠ c := by
      intro hh
      rw [hh] at he2
      exact hac (cong_zero' h he2)
    have h7 : Cong e d e' d' :=
      h.five_segment a c e d a' c' e' d' hac he1 he1' h3 (cong_symm h he2') h5 h6
    exact h.five_segment e c b d e' c' b' d' hec (bet_symm h (bet_t3 h h1 he1)) (bet_symm h (bet_t3 h h2 he1'))
      (a1_flip h (cong_symm h he2')) (a1_flip h h4) h7 h6
theorem cong_sub (h : IsTarskiSpace B Cong) {a b c a' b' c' : X} (h1 : B a b c) (h2 : B a' b' c')
    (h3 : Cong a c a' c') (h4 : Cong b c b' c') : Cong a b a' b' :=
  a1_flip h (five_in h h1 h2 h3 h4 (cong_zero h a a') (a1_flip h h3))
/-- SST 4.5 -/
theorem a1_45 (h : IsTarskiSpace B Cong) {a b c a' c' : X} (h1 : B a b c) (h5 : Cong a c a' c') :
    ∃ b', B a' b' c' ∧ Cong a b a' b' ∧ Cong b c b' c' := by
  by_cases hac : a = c
  · subst hac
    have e1 := h.between_identity a b h1
    have e2 := cong_zero' h h5
    subst e2
    subst e1
    exact ⟨a', bet_right h a' a', h5, h5⟩
  · obtain ⟨d', hd1, hd2⟩ := h.segment_construction c' a' a c
    have hne : d' ≠ a' := by
      intro hh
      rw [hh] at hd2
      exact hac (cong_zero' h hd2)
    obtain ⟨b', hb1, hb2⟩ := h.segment_construction d' a' a b
    obtain ⟨c2, hc1, hc2⟩ := h.segment_construction d' b' b c
    have h6 : B a' b' c2 := bet_t3 h hb1 hc1
    have h7 : Cong a c a' c2 := cong_add h h1 h6 (cong_symm h hb2) (cong_symm h hc2)
    have h8 : c2 = c' := ext_uniq h hne (bet_t4 h hb1 hc1) (bet_symm h hd1) (cong_trans h (cong_symm h h7) h5)
    subst h8
    exact ⟨b', h6, cong_symm h hb2, cong_symm h hc2⟩
theorem cong_bet (h : IsTarskiSpace B Cong) {a b c a' b' c' : X} (h1 : B a b c)
    (h3 : Cong a b a' b') (h4 : Cong b c b' c') (h5 : Cong a c a' c') : B a' b' c' := by
  obtain ⟨x, hx1, hx2, hx3⟩ := a1_45 h h1 h5
  have h6 : Cong x x x b' := five_in h hx1 hx1 (cong_refl h _ _) (cong_refl h _ _)
    (cong_trans h (cong_symm h hx2) h3) (a1_flip h (cong_trans h (cong_symm h hx3) h4))
  rw [← cong_zero' h h6]
  exact hx1

/-- SST 5.1, 5.2, 5.3 -/
theorem bet_conn (h : IsTarskiSpace B Cong) {a b c d : X} (hne : a ≠ b) (h1 : B a b c) (h2 : B a b d) : B a c d ∨ B a d c := by
  by_cases hcd : c = d
  · subst hcd; exact Or.inl (bet_right h a c)
  by_cases hbc : b = c
  · subst hbc; exact Or.inl h2
  obtain ⟨c', hc1, hc2⟩ := h.segment_construction a d c d
  obtain ⟨d', hd1, hd2⟩ := h.segment_construction a c c d
  by_cases hcc : c = c'
  · subst hcc; exact Or.inr hc1
  obtain ⟨b', hb1, hb2⟩ := h.segment_construction a c' c b
  obtain ⟨b2, hb3, hb4⟩ := h.segment_construction a d' d b
  have abc' : B a b c' := bet_t4 h h2 hc1
  have abd' : B a b d' := bet_t4 h h1 hd1
  have bdc' : B b d c' := bet_t3 h h2 hc1
  have bcd' : B b c d' := bet_t3 h h1 hd1
  have cdb2 : B c d' b2 := bet_t3 h hd1 hb3
  have dcb' : B d c' b' := bet_t3 h hc1 hb1
  have bcb' : B b c' b' := bet_t3 h abc' hb1
  have bcb2 : B b c b2 := bet_t3 h h1 (bet_t4 h hd1 hb3)
  have e1 : Cong b c' b2 c := cong_add h bdc' (bet_symm h cdb2) (a1_flip h (cong_symm h hb4))
    (cong_trans h hc2 (cong_symm h (cong_left h hd2)))
  have e2 : Cong b b' b2 b := cong_add h bcb' (bet_symm h bcb2) e1 hb2
  have e3 : b2 = b' := (ext_uniq h hne (bet_t4 h abc' hb1) (bet_t4 h abd' hb3) (cong_right h e2)).symm
  rw [e3] at hb3 hb4 cdb2 bcb2 e1 e2
  have e4 : Cong d' c' d c := h.five_segment b c d' c' b' c' d c hbc bcd' (bet_symm h dcb')
    (a1_flip h (cong_symm h hb2)) (cong_trans h hd2 (cong_symm h (cong_left h hc2))) e1
    (h.cong_pseudo_refl c c')
  obtain ⟨e, he1, he2⟩ := h.inner_pasch c' d' b d c (bet_symm h bdc') (bet_symm h bcd')
  have e5 : Cong e c e c' := five_in h he1 he1 (cong_refl h d d') (cong_refl h e d')
    (cong_symm h (cong_right h hc2)) (cong_trans h (a1_flip h hd2) (cong_symm h e4))
  have e6 : Cong e d e d' := five_in h he2 he2 (cong_refl h c c') (cong_refl h e c')
    (cong_symm h hd2) (cong_trans h (cong_left h hc2) (a1_flip h (cong_symm h e4)))
  by_cases hed : d' = e
  · rw [hed] at e6
    rw [hed, h.cong_identity _ _ _ e6] at hd1
    exact Or.inl hd1
  exfalso
  have nec : c ≠ e := by
    intro hh
    rw [← hh] at e5
    exact hcc (cong_zero' h e5)
  have ncd' : d' ≠ c := by
    intro hh
    rw [hh] at hd2
    exact hcd (cong_zero' h hd2)
  obtain ⟨p, hp1, hp2⟩ := h.segment_construction c' c c d'
  obtain ⟨r, hr1, hr2⟩ := h.segment_construction d' c c e
  obtain ⟨q, hq1, hq2⟩ := h.segment_construction p r r p
  have pce : B p c e := bet_symm h (bet_t3 h (bet_symm h he2) hp1)
  have dcpc : Cong d' c p c := a1_flip h (cong_symm h hp2)
  have e7 : Cong r p e d' := h.five_segment d' c r p p c e d' ncd' hr1 pce dcpc hr2
    (h.cong_pseudo_refl d' p) hp2
  have e8 : Cong d c q c := h.five_segment d' e d c p r q c hed (bet_symm h he1) hq1
    (a1_flip h (cong_symm h e7)) (cong_trans h e6 (cong_trans h (cong_symm h e7) (cong_symm h hq2)))
    dcpc (a1_flip h (cong_symm h hr2))
  have e9 : Cong c p c q := cong_trans h hp2 (cong_trans h hd2 (a1_flip h e8))
  have e10 : Cong r p r q := cong_symm h hq2
  have nrc : r ≠ c := by
    intro hh
    rw [hh] at hr2
    exact nec (cong_zero' h hr2)
  have e11 : Cong d' p d' q := h.five_segment r c d' p r c d' q nrc (bet_symm h hr1) (bet_symm h hr1)
    (cong_refl h _ _) (cong_refl h _ _) e10 e9
  have e12 : Cong b p b q := h.five_segment d' c b p d' c b q ncd' (bet_symm h bcd') (bet_symm h bcd')
    (cong_refl h _ _) (cong_refl h _ _) e11 e9
  have e13 : Cong b' p b' q := h.five_segment c d' b' p c d' b' q ncd'.symm cdb2 cdb2
    (cong_refl h _ _) (cong_refl h _ _) e9 e11
  have e14 : Cong c' p c' q := five_in h bcb' bcb' (cong_refl h _ _) (cong_refl h _ _) e12 e13
  have e15 : Cong p p p q := h.five_segment c' c p p c' c p q (Ne.symm hcc) hp1 hp1
    (cong_refl h _ _) (cong_refl h _ _) e14 e9
  have e16 := cong_zero' h e15
  rw [← e16] at hq1
  have e17 := h.between_identity p r hq1
  rw [← e17] at e7
  exact hed (cong_zero' h e7).symm
theorem bet_conn2 (h : IsTarskiSpace B Cong) {a b c d : X} (hne : a ≠ b) (h1 : B a b c) (h2 : B a b d) : B b c d ∨ B b d c := by
  rcases bet_conn h hne h1 h2 with h3 | h3
  · exact Or.inl (bet_t3 h h1 h3)
  · exact Or.inr (bet_t3 h h2 h3)
theorem bet_conn3 (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : B a b d) (h2 : B a c d) : B a b c ∨ B a c b := by
  by_cases had : a = d
  · subst had
    rw [← h.between_identity a b h1]
    exact Or.inl (bet_left h a c)
  · obtain ⟨x, hx1, hx2⟩ := h.segment_construction d a a d
    have hne : x ≠ a := by
      intro hh
      rw [hh] at hx2
      exact had (cong_zero' h hx2)
    exact bet_conn2 h hne (bet_symm h (bet_t3 h (bet_symm h h1) hx1)) (bet_symm h (bet_t3 h (bet_symm h h2) hx1))

/-! Lines -/
def Line (B : X → X → X → Prop) (a b : X) : Set X := {x | Col B a b x}
def IsLine (B : X → X → X → Prop) (l : Set X) : Prop := ∃ a b, a ≠ b ∧ l = Line B a b

theorem a1_col_swap (h : IsTarskiSpace B Cong) {a b c : X} (h1 : Col B a b c) : Col B b a c := by
  rcases h1 with h1 | h1 | h1
  · exact Or.inr (Or.inr (bet_symm h h1))
  · exact Or.inr (Or.inl (bet_symm h h1))
  · exact Or.inl (bet_symm h h1)
theorem a1_col_trans (h : IsTarskiSpace B Cong) {a b c d : X} (hne : a ≠ b) (h1 : Col B a b c) (h2 : Col B a b d) :
    Col B a c d := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · rcases bet_conn h hne h1 h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl (bet_symm h h3))
  · exact Or.inr (Or.inl (bet_symm h (bet_t4 h (bet_symm h h2) h1)))
  · exact Or.inr (Or.inr (bet_t6 h h2 h1 hne))
  · exact Or.inl (bet_t4 h (bet_symm h h1) h2)
  · rcases bet_conn3 h (bet_symm h h1) (bet_symm h h2) with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl (bet_symm h h3))
  · exact Or.inr (Or.inr (bet_t1 h h2 (bet_symm h h1)))
  · exact Or.inr (Or.inr (bet_symm h (bet_t6 h h1 h2 hne)))
  · exact Or.inr (Or.inr (bet_symm h (bet_t1 h h1 (bet_symm h h2))))
  · rcases bet_conn2 h hne.symm (bet_symm h h1) (bet_symm h h2) with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl (bet_symm h h3))
theorem a1_col3 (h : IsTarskiSpace B Cong) {p q a b c : X} (hne : p ≠ q) (ha : Col B p q a) (hb : Col B p q b)
    (hc : Col B p q c) : Col B a b c := by
  by_cases hap : a = p
  · subst hap; exact a1_col_trans h hne hb hc
  · exact a1_col_trans h hap (a1_col_swap h (a1_col_trans h hne ha hb)) (a1_col_swap h (a1_col_trans h hne ha hc))

theorem line_isLine {a b : X} (hne : a ≠ b) : IsLine B (Line B a b) := ⟨a, b, hne, rfl⟩
theorem left_mem (h : IsTarskiSpace B Cong) (a b : X) : a ∈ Line B a b := Or.inr (Or.inr (bet_left h a b))
theorem right_mem (h : IsTarskiSpace B Cong) (a b : X) : b ∈ Line B a b := Or.inl (bet_right h a b)
theorem line_eq (h : IsTarskiSpace B Cong) {l : Set X} {a b : X} (hl : IsLine B l) (hne : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) : l = Line B a b := by
  obtain ⟨p, q, hpq, rfl⟩ := hl
  ext x
  constructor
  · intro hx
    exact a1_col3 h hpq ha hb hx
  · intro hx
    exact a1_col3 h hne (a1_col3 h hpq ha hb (left_mem h p q)) (a1_col3 h hpq ha hb (right_mem h p q)) hx
theorem line_uniq (h : IsTarskiSpace B Cong) {l m : Set X} {a b : X} (hl : IsLine B l) (hm : IsLine B m)
    (hne : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (ha' : a ∈ m) (hb' : b ∈ m) : l = m :=
  (line_eq h hl hne ha hb).trans (line_eq h hm hne ha' hb').symm
theorem line_ex (h : IsTarskiSpace B Cong) {a b : X} (hne : a ≠ b) : ∃ l, IsLine B l ∧ a ∈ l ∧ b ∈ l :=
  ⟨Line B a b, line_isLine hne, left_mem h a b, right_mem h a b⟩
/-- three points of a line are ordered somehow -/
theorem line_col (h : IsTarskiSpace B Cong) {l : Set X} {a b c : X} (hl : IsLine B l)
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) : B a b c ∨ B b c a ∨ B c a b := by
  obtain ⟨p, q, hpq, rfl⟩ := hl
  exact a1_col3 h hpq ha hb hc
/-- a line containing two of the points of a betweenness contains the third -/
theorem line_bet (h : IsTarskiSpace B Cong) {l : Set X} {a b c : X} (hl : IsLine B l) (h1 : B a b c) :
    (a ≠ b → a ∈ l → b ∈ l → c ∈ l) ∧ (b ≠ c → b ∈ l → c ∈ l → a ∈ l) ∧ (a ≠ c → a ∈ l → c ∈ l → b ∈ l) := by
  refine ⟨fun hne h2 h3 => ?_, fun hne h2 h3 => ?_, fun hne h2 h3 => ?_⟩
  · rw [line_eq h hl hne h2 h3]
    exact Or.inl h1
  · rw [line_eq h hl hne h2 h3]
    exact Or.inr (Or.inr h1)
  · rw [line_eq h hl hne h2 h3]
    exact Or.inr (Or.inl (bet_symm h h1))
theorem line_two (h : IsTarskiSpace B Cong) {l : Set X} (hl : IsLine B l) (p : X) : ∃ a ∈ l, a ≠ p := by
  obtain ⟨a, b, hne, rfl⟩ := hl
  by_cases hap : a = p
  · exact ⟨b, right_mem h a b, fun hh => hne (hap.trans hh.symm)⟩
  · exact ⟨a, left_mem h a b, hap⟩

/-! Half-turns -/
open Classical in
noncomputable def ht (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (p a : X) : X :=
  if hx : ∃ x, B a p x ∧ Cong p x p a then hx.choose else a
/-- motions: surjective congruence preserving maps -/
structure Mot (Cong : X → X → X → X → Prop) (f : X → X) : Prop where
  cong : ∀ a b, Cong a b (f a) (f b)
  surj : Function.Surjective f

theorem a1_ht_spec (h : IsTarskiSpace B Cong) (p a : X) :
    B a p (ht B Cong p a) ∧ Cong p (ht B Cong p a) p a := by
  have hx : ∃ x, B a p x ∧ Cong p x p a := h.segment_construction a p p a
  unfold ht
  rw [dif_pos hx]
  exact hx.choose_spec
theorem ht_bet (h : IsTarskiSpace B Cong) (p a : X) : B a p (ht B Cong p a) := (a1_ht_spec h p a).1
theorem ht_cong (h : IsTarskiSpace B Cong) (p a : X) : Cong p a p (ht B Cong p a) :=
  cong_symm h (a1_ht_spec h p a).2
theorem ht_uniq (h : IsTarskiSpace B Cong) {p a x : X} (h1 : B a p x) (h2 : Cong p a p x) : ht B Cong p a = x := by
  have h3 := ht_cong h p a
  by_cases hap : a = p
  · subst hap
    exact (cong_zero' h h3).symm.trans (cong_zero' h h2)
  · exact ext_uniq h hap (ht_bet h p a) h1 (cong_trans h (cong_symm h h3) h2)
theorem ht_ht (h : IsTarskiSpace B Cong) (p a : X) : ht B Cong p (ht B Cong p a) = a :=
  ht_uniq h (bet_symm h (ht_bet h p a)) (cong_symm h (ht_cong h p a))
theorem ht_self (h : IsTarskiSpace B Cong) (p : X) : ht B Cong p p = p :=
  ht_uniq h (bet_right h p p) (cong_refl h p p)
theorem ht_fix (h : IsTarskiSpace B Cong) {p a : X} (h1 : ht B Cong p a = a) : a = p := by
  have h2 := ht_bet h p a
  rw [h1] at h2
  exact h.between_identity a p h2
theorem a1_ext (h : IsTarskiSpace B Cong) {p a a' : X} (hne : a ≠ p) (h1 : B a p a') (h2 : Cong p a p a') (u v : X) :
    ∃ x x', B p a x ∧ B p a' x' ∧ B x p x' ∧ Cong a x u v ∧ Cong a' x' u v ∧ Cong p x p x' ∧ x ≠ p := by
  obtain ⟨x, hx1, hx2⟩ := h.segment_construction p a u v
  obtain ⟨x', hx1', hx2'⟩ := h.segment_construction p a' u v
  have hne' : p ≠ a' := by
    intro hh
    rw [← hh] at h2
    exact hne (h.cong_identity p a p h2).symm
  refine ⟨x, x', hx1, hx1', ?_, hx2, hx2', cong_add h hx1 hx1' h2 (cong_trans h hx2 (cong_symm h hx2')), ?_⟩
  · exact bet_t5 h (bet_symm h hx1) (bet_t6 h h1 hx1' hne') hne
  · intro hh
    rw [hh] at hx1
    exact hne (h.between_identity p a hx1).symm
theorem a1_ht_cong (h : IsTarskiSpace B Cong) (p a b : X) : Cong a b (ht B Cong p a) (ht B Cong p b) := by
  by_cases hap : a = p
  · subst hap; rw [ht_self h]; exact ht_cong h a b
  by_cases hbp : b = p
  · subst hbp; rw [ht_self h]; exact a1_flip h (ht_cong h b a)
  have ha1 := ht_bet h p a
  have ha2 := ht_cong h p a
  have hb1 := ht_bet h p b
  have hb2 := ht_cong h p b
  generalize ht B Cong p a = a' at *
  generalize ht B Cong p b = b' at *
  obtain ⟨x, x', x1, x2, x3, x4, x5, x6, x7⟩ := a1_ext h hap ha1 ha2 p b
  obtain ⟨y, y', y1, y2, y3, y4, y5, y6, y7⟩ := a1_ext h hbp hb1 hb2 p a
  have e1 : Cong x p p y := cong_add h (bet_symm h x1) y1 (cong_left h x4) (cong_left h (cong_symm h y4))
  have e2 : Cong x' y' y x := h.five_segment x p x' y' y' p y x x7 x3 (bet_symm h y3)
    (cong_trans h e1 (cong_right h y6)) (cong_trans h (cong_symm h x6) (cong_left h e1))
    (h.cong_pseudo_refl x y') (cong_trans h (cong_symm h y6) (cong_symm h (cong_left h e1)))
  have e3 : Cong b x b' x' := five_in h (bet_symm h y1) (bet_symm h y2) (a1_flip h y6) (a1_flip h hb2)
    (cong_right h (cong_symm h e2)) x6
  exact five_in h (bet_symm h x1) (bet_symm h x2) (a1_flip h x6) (a1_flip h ha2) (a1_flip h e3) hb2
/-- SST 7.13 -/
theorem ht_mot (h : IsTarskiSpace B Cong) (p : X) : Mot Cong (ht B Cong p) :=
  ⟨a1_ht_cong h p, fun x => ⟨ht B Cong p x, ht_ht h p x⟩⟩
/-- SST 7.17 -/
theorem ht_center (h : IsTarskiSpace B Cong) {p q a : X} (h1 : ht B Cong p a = ht B Cong q a) : p = q := by
  have h2 := ht_bet h q a
  have h3 := ht_cong h q a
  rw [← h1] at h2 h3
  have h4 := a1_ht_cong h p q a
  have h5 := a1_ht_cong h p q (ht B Cong p a)
  rw [ht_ht h] at h5
  have h6 : Cong q q q (ht B Cong p q) := five_in h h2 h2 (cong_refl h _ _) (cong_refl h _ _)
    (a1_flip h (cong_trans h h3 h5)) (a1_flip h (cong_trans h (cong_symm h h3) h4))
  exact (ht_fix h (cong_zero' h h6).symm).symm
/-- SST 7.20 -/
theorem ht_of_col (h : IsTarskiSpace B Cong) {l : Set X} {m a b : X} (hl : IsLine B l) (ha : a ∈ l) (hb : b ∈ l) (hm : m ∈ l)
    (hne : a ≠ b) (h1 : Cong m a m b) : ht B Cong m a = b := by
  rcases line_col h hl ha hm hb with h2 | h2 | h2
  · exact ht_uniq h h2 h1
  · exact absurd (h.cong_identity a b b (cong_sub h (bet_symm h h2) (bet_left h b m) (a1_flip h h1)
      (cong_refl h b m))) hne
  · exact absurd (h.cong_identity b a a (cong_sub h h2 (bet_left h a m) (a1_flip h (cong_symm h h1))
      (cong_refl h a m))).symm hne
/-- SST 7.25 -/
theorem mid_isosc (h : IsTarskiSpace B Cong) {a b c : X} (h1 : Cong c a c b) : ∃ m, ht B Cong m a = b := by
  by_cases hab : a = b
  · subst hab; exact ⟨a, ht_self h a⟩
  by_cases hcol : Col B a b c
  · exact ⟨c, ht_of_col h (line_isLine hab) (left_mem h a b) (right_mem h a b) hcol hab h1⟩
  have hca : c ≠ a := by
    intro hh
    subst hh
    exact hcol (left_mem h c b)
  obtain ⟨p, hp1, hp2⟩ := h.segment_construction c a c a
  have hap : a ≠ p := by
    intro hh
    rw [← hh] at hp2
    exact hca (cong_zero' h hp2)
  obtain ⟨q, hq1, hq2⟩ := h.segment_construction c b a p
  obtain ⟨r, hr1, hr2⟩ := h.inner_pasch p q c a b (bet_symm h hp1) (bet_symm h hq1)
  obtain ⟨x, hx1, hx2⟩ := h.inner_pasch c b p a r hp1 hr2
  have e1 : Cong p b q a := h.five_segment c a p b c b q a hca hp1 hq1 h1 (cong_symm h hq2)
    (cong_symm h h1) (h.cong_pseudo_refl a b)
  have e2 : Cong a q b p := a1_flip h (cong_symm h e1)
  obtain ⟨r', hr3, hr4, hr5⟩ := a1_45 h hr1 e2
  have e3 : Cong r b r' a := five_in h hr1 hr3 e2 hr5 (h.cong_pseudo_refl a b) (a1_flip h hq2)
  have e4 : Cong r p r' q := five_in h hr1 hr3 e2 hr5 (cong_symm h hq2) (h.cong_pseudo_refl q p)
  have e5 : B a r' q := cong_bet h hr2 (a1_flip h e3) e4 (cong_symm h e2)
  have e6 : r = r' := by
    by_contra hrr
    have haq : a ≠ q := by
      intro hh
      rw [← hh] at hr1 e5
      exact hrr ((h.between_identity a r hr1).symm.trans (h.between_identity a r' e5))
    have hbp : b ≠ p := by
      intro hh
      rw [← hh] at hr2 hr3
      exact hrr ((h.between_identity b r hr2).symm.trans (h.between_identity b r' hr3))
    have l1 : IsLine B (Line B a q) := line_isLine haq
    have l2 : IsLine B (Line B b p) := line_isLine hbp
    have l3 : Line B a q = Line B b p := line_uniq h l1 l2 hrr
      ((line_bet h l1 hr1).2.2 haq (left_mem h a q) (right_mem h a q))
      ((line_bet h l1 e5).2.2 haq (left_mem h a q) (right_mem h a q))
      ((line_bet h l2 hr2).2.2 hbp (left_mem h b p) (right_mem h b p))
      ((line_bet h l2 hr3).2.2 hbp (left_mem h b p) (right_mem h b p))
    have ha : a ∈ Line B b p := l3 ▸ left_mem h a q
    have hc : c ∈ Line B b p := (line_bet h l2 hp1).2.1 hap ha (right_mem h b p)
    exact hcol (line_col h l2 ha (left_mem h b p) hc)
  rw [← e6] at e3
  exact ⟨x, ht_uniq h hx1 (five_in h hx2 hx2 (cong_refl h _ _) (cong_refl h _ _) (cong_symm h e3) h1)⟩

/-! Motions -/
theorem Mot.comp' (h : IsTarskiSpace B Cong) {f g : X → X} (hf : Mot Cong f) (hg : Mot Cong g) : Mot Cong (fun x => f (g x)) :=
  ⟨fun a b => cong_trans h (hg.cong a b) (hf.cong (g a) (g b)), hf.surj.comp hg.surj⟩
theorem mot_inj (h : IsTarskiSpace B Cong) {f : X → X} (hf : Mot Cong f) : Function.Injective f := by
  intro x y hxy
  have h1 := hf.cong x y
  rw [hxy] at h1
  exact h.cong_identity x y (f y) h1
theorem mot_bet (h : IsTarskiSpace B Cong) {f : X → X} (hf : Mot Cong f) (a b c : X) : B (f a) (f b) (f c) ↔ B a b c :=
  ⟨fun h1 => cong_bet h h1 (cong_symm h (hf.cong a b)) (cong_symm h (hf.cong b c)) (cong_symm h (hf.cong a c)),
   fun h1 => cong_bet h h1 (hf.cong a b) (hf.cong b c) (hf.cong a c)⟩
theorem mot_line (h : IsTarskiSpace B Cong) {f : X → X} (hf : Mot Cong f) {l : Set X} (hl : IsLine B l) : IsLine B (f '' l) := by
  obtain ⟨a, b, hne, rfl⟩ := hl
  refine ⟨f a, f b, fun hh => hne (mot_inj h hf hh), ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hf.surj y
  rw [(mot_inj h hf).mem_set_image]
  exact (or_congr (mot_bet h hf a b x) (or_congr (mot_bet h hf b x a) (mot_bet h hf x a b))).symm
theorem mot_ht (h : IsTarskiSpace B Cong) {f : X → X} (hf : Mot Cong f) (p x : X) :
    f (ht B Cong p x) = ht B Cong (f p) (f x) :=
  (ht_uniq h ((mot_bet h hf x p _).2 (ht_bet h p x))
    (cong_trans h (cong_symm h (hf.cong p x)) (cong_trans h (ht_cong h p x) (hf.cong p _)))).symm
end
end TP
namespace TP
section
universe u
variable {X : Type u} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop}

/-! ### Part A2: perpendiculars and line reflections (Tarski plane) -/

theorem exists_off (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) : ∃ p, p ∉ l := by
  by_contra hc
  have hc' : ∀ p, p ∈ l := fun p => by
    by_contra hp
    exact hc ⟨p, hp⟩
  obtain ⟨a, b, c, habc⟩ := h.lower_dim
  exact habc (line_col h.toIsTarskiSpace hl (hc' a) (hc' b) (hc' c))

theorem a2_flip (h : IsTarskiSpace B Cong) {a b c d : X} (h1 : Cong a b c d) : Cong b a d c :=
  cong_left h (cong_right h h1)

theorem a2_mem (h : IsTarskiSpace B Cong) {l : Set X} {a b c : X} (hl : IsLine B l) (hne : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) (hc : Col B a b c) : c ∈ l := by
  rw [line_eq h hl hne ha hb]; exact hc

theorem a2_two {l : Set X} (h : IsTarskiSpace B Cong) (hl : IsLine B l) : ∃ y ∈ l, ∃ z ∈ l, y ≠ z := by
  obtain ⟨y, z, hyz, e⟩ := hl
  rw [e]
  exact ⟨y, left_mem h y z, z, right_mem h y z, hyz⟩

theorem a2_col (h : IsTarskiSpace B Cong) {a b c a' b' c' : X} (hc : Col B a b c)
    (c1 : Cong a b a' b') (c2 : Cong b c b' c') (c3 : Cong a c a' c') : Col B a' b' c' := by
  rcases hc with hc | hc | hc
  · exact Or.inl (cong_bet h hc c1 c2 c3)
  · exact Or.inr (Or.inl (cong_bet h hc c2 (a2_flip h c3) (a2_flip h c1)))
  · exact Or.inr (Or.inr (cong_bet h hc (a2_flip h c3) c1 (a2_flip h c2)))

/-- SST 4.16 -/
theorem a2_tr (h : IsTarskiSpace B Cong) {a b c d a' b' c' d' : X} (hne : a ≠ b) (hc : Col B a b c)
    (c1 : Cong a b a' b') (c2 : Cong b c b' c') (c3 : Cong a c a' c')
    (d1 : Cong a d a' d') (d2 : Cong b d b' d') : Cong c d c' d' := by
  rcases hc with hc | hc | hc
  · exact h.five_segment a b c d a' b' c' d' hne hc (cong_bet h hc c1 c2 c3) c1 c2 d1 d2
  · exact five_in h hc (cong_bet h hc c2 (a2_flip h c3) (a2_flip h c1)) (a2_flip h c1) (a2_flip h c3) d2 d1
  · exact h.five_segment b a c d b' a' c' d' hne.symm (bet_symm h hc)
      (bet_symm h (cong_bet h hc (a2_flip h c3) c1 (a2_flip h c2))) (a2_flip h c1) c3 d2 d1

theorem a2_eqd (h : IsTarskiSpace B Cong) {l : Set X} (hl : IsLine B l) {y z q a b : X} (hne : y ≠ z)
    (hy : y ∈ l) (hz : z ∈ l) (hq : q ∈ l) (c1 : Cong y a y b) (c2 : Cong z a z b) : Cong q a q b :=
  a2_tr h hne (line_col h hl hy hz hq) (cong_refl h _ _) (cong_refl h _ _) (cong_refl h _ _) c1 c2

/-- `x` is the mirror image of `a` in the line `l` -/
def IsRf (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (l : Set X) (a x : X) : Prop :=
  (∃ m ∈ l, ht B Cong m a = x) ∧ ∀ q ∈ l, Cong q a q x
open Classical in
noncomputable def rf (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (l : Set X) (a : X) : X :=
  if hx : ∃ x, IsRf B Cong l a x then hx.choose else a

theorem a2_isRf_of (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {y z a x : X} (hne : y ≠ z)
    (hy : y ∈ l) (hz : z ∈ l) (c1 : Cong y a y x) (c2 : Cong z a z x) (hax : a ≠ x) : IsRf B Cong l a x := by
  have hs := h.toIsTarskiSpace
  obtain ⟨m, hm⟩ := mid_isosc hs c1
  have hc : Cong m a m x := by
    have := ht_cong hs m a
    rwa [hm] at this
  exact ⟨⟨m, a2_mem hs hl hne hy hz (h.upper_dim y z m a x hax c1 c2 hc), hm⟩,
    fun q hq => a2_eqd hs hl hne hy hz hq c1 c2⟩

/-- Gupta's construction, SST 8.18 -/
theorem a2_foot (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {C : X} (hC : C ∉ l) :
    ∃ C', C ≠ C' ∧ ∃ y ∈ l, ∃ z ∈ l, y ≠ z ∧ Cong y C y C' ∧ Cong z C z C' := by
  have hs := h.toIsTarskiSpace
  obtain ⟨A, hA, hAC⟩ := line_two hs hl C
  obtain ⟨D, hD, hDA⟩ := line_two hs hl A
  obtain ⟨Y, hY1, hY2⟩ := h.segment_construction D A A C
  have hAY : A ≠ Y := by
    intro e
    rw [← e] at hY2
    exact hAC (cong_zero' hs hY2)
  have hYl : Y ∈ l := (line_bet hs hl hY1).1 hDA hD hA
  have hCY : C ≠ Y := by
    intro e
    rw [e] at hC
    exact hC hYl
  obtain ⟨P, hP⟩ := mid_isosc hs (cong_symm hs hY2)
  have hCPY : B C P Y := by
    have := ht_bet hs P C
    rwa [hP] at this
  have hPC : Cong P C P Y := by
    have := ht_cong hs P C
    rwa [hP] at this
  have hPY : P ≠ Y := by
    intro e
    rw [← e] at hPC
    exact hCY ((h.cong_identity _ _ _ hPC).symm.trans e)
  have hAP : A ≠ P := by
    intro e
    rw [← e] at hCPY
    exact hC ((line_bet hs hl hCPY).2.1 hAY hA hYl)
  obtain ⟨Z, hZ1, hZ2⟩ := h.segment_construction A Y Y P
  have hYZ : Y ≠ Z := by
    intro e
    rw [← e] at hZ2
    exact hPY (cong_zero' hs hZ2).symm
  have hZl : Z ∈ l := (line_bet hs hl hZ1).1 hAY hA hYl
  obtain ⟨Q, hQ1, hQ2⟩ := h.segment_construction P Y Y A
  have hCYQ : B C Y Q := bet_t5 hs hCPY hQ1 hPY
  have hQY : Q ≠ Y := by
    intro e
    rw [e] at hQ2
    exact hAY (cong_zero' hs hQ2).symm
  have k1 : Cong A P Q Z := h.five_segment Z Y A P P Y Q Z hYZ.symm (bet_symm hs hZ1) hQ1
    (a2_flip hs hZ2) (cong_symm hs hQ2) (h.cong_pseudo_refl Z P) (cong_symm hs hZ2)
  have k2 : Cong (ht B Cong P A) Y A Y := by
    have := (ht_mot hs P).cong A C
    rw [hP] at this
    exact cong_trans hs (cong_symm hs this) (cong_symm hs hY2)
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = ht B Cong Z Q := ⟨_, rfl⟩
  have hQb : B Q Z Q' := by rw [hQ']; exact ht_bet hs Z Q
  have hQc : Cong Z Q Z Q' := by rw [hQ']; exact ht_cong hs Z Q
  have k3 : Cong (ht B Cong P A) Y Q' Y := h.five_segment A P (ht B Cong P A) Y Q Z Q' Y hAP
    (ht_bet hs P A) hQb k1
    (cong_trans hs (cong_symm hs (ht_cong hs P A)) (cong_trans hs (a2_flip hs k1) hQc))
    (a2_flip hs (cong_symm hs hQ2)) (a2_flip hs (cong_symm hs hZ2))
  have k4 : Cong Q Y Q' Y := cong_trans hs (a2_flip hs hQ2) (cong_trans hs (cong_symm hs k2) k3)
  obtain ⟨C', hC1, hC2⟩ := h.segment_construction Q' Y Y C
  have k5 : Cong C Z C' Z := h.five_segment Q Y C Z Q' Y C' Z hQY (bet_symm hs hCYQ) hC1 k4
    (cong_symm hs hC2) (a2_flip hs hQc) (cong_refl hs Y Z)
  refine ⟨C', ?_, Y, hYl, Z, hZl, hYZ, cong_symm hs hC2, a2_flip hs k5⟩
  intro e
  rw [← e] at hC1
  have e2 : Q = Q' := ext_uniq hs hCY hCYQ (bet_symm hs hC1) (a2_flip hs k4)
  rw [← e2] at hQb
  have e3 : Q = Z := h.between_identity _ _ hQb
  rw [e3] at k1
  exact hAP (h.cong_identity _ _ _ k1)

theorem a2_isRf_self (h : IsTarskiSpace B Cong) {l : Set X} {a : X} (ha : a ∈ l) : IsRf B Cong l a a :=
  ⟨⟨a, ha, ht_self h a⟩, fun q _ => cong_refl h q a⟩

theorem a2_isRf_ex (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (a : X) : ∃ x, IsRf B Cong l a x := by
  by_cases ha : a ∈ l
  · exact ⟨a, a2_isRf_self h.toIsTarskiSpace ha⟩
  · obtain ⟨x, hax, y, hy, z, hz, hyz, c1, c2⟩ := a2_foot h hl ha
    exact ⟨x, a2_isRf_of h hl hyz hy hz c1 c2 hax⟩

/-- the foot of the perpendicular exists: SST 8.18 -/
theorem rf_spec (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (a : X) : IsRf B Cong l a (rf B Cong l a) := by
  have hx := a2_isRf_ex h hl a
  unfold rf
  rw [dif_pos hx]
  exact hx.choose_spec

/-- SST 8.7 -/
theorem a2_per_uniq (h : IsTarskiSpace B Cong) {a m n : X} (h1 : Cong n a n (ht B Cong m a))
    (h2 : Cong m a m (ht B Cong n a)) : m = n := by
  by_contra hne
  have e1 : Cong (ht B Cong m n) a (ht B Cong m n) (ht B Cong n a) :=
    h.five_segment n m (ht B Cong m n) a n m (ht B Cong m n) (ht B Cong n a) (Ne.symm hne)
      (ht_bet h m n) (ht_bet h m n) (cong_refl h _ _) (cong_refl h _ _) (ht_cong h n a) h2
  have e2 : Cong (ht B Cong m n) a n a := by
    have := (ht_mot h m).cong n (ht B Cong m a)
    rw [ht_ht h] at this
    exact cong_trans h (cong_symm h this) (cong_symm h h1)
  have e3 : B a (ht B Cong m n) (ht B Cong n a) := cong_bet h (ht_bet h n a)
    (a2_flip h (cong_symm h e2))
    (cong_trans h (cong_symm h (ht_cong h n a)) (cong_trans h (cong_symm h e2) e1)) (cong_refl h _ _)
  exact hne (ht_fix h (ht_center h (ht_uniq h e3 e1))).symm

theorem rf_uniq (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a x : X} (h1 : IsRf B Cong l a x) : rf B Cong l a = x := by
  obtain ⟨⟨m, hm, em⟩, h1c⟩ := h1
  obtain ⟨⟨n, hn, en⟩, h2c⟩ := rf_spec h hl a
  have e : m = n := a2_per_uniq h.toIsTarskiSpace (by rw [em]; exact h1c n hn) (by rw [en]; exact h2c m hm)
  rw [← en, ← e, em]

theorem rf_rf (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (a : X) : rf B Cong l (rf B Cong l a) = a := by
  have hs := h.toIsTarskiSpace
  obtain ⟨⟨m, hm, em⟩, hc⟩ := rf_spec h hl a
  exact rf_uniq h hl ⟨⟨m, hm, by rw [← em, ht_ht hs]⟩, fun q hq => cong_symm hs (hc q hq)⟩

theorem rf_fix (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (a : X) : rf B Cong l a = a ↔ a ∈ l := by
  constructor
  · intro e
    obtain ⟨⟨m, hm, em⟩, -⟩ := rf_spec h hl a
    rw [e] at em
    rw [ht_fix h.toIsTarskiSpace em]
    exact hm
  · intro ha
    exact rf_uniq h hl (a2_isRf_self h.toIsTarskiSpace ha)

theorem a2_eq_rf (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {y z a x : X} (hne : y ≠ z)
    (hy : y ∈ l) (hz : z ∈ l) (c1 : Cong y a y x) (c2 : Cong z a z x) (hax : a ≠ x) : rf B Cong l a = x :=
  rf_uniq h hl (a2_isRf_of h hl hne hy hz c1 c2 hax)

theorem a2_cross (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a x b : X} (ha : a ∉ l) (hx : x ∈ l)
    (hb : B a x b) : Cong a b (rf B Cong l a) (rf B Cong l b) := by
  have hs := h.toIsTarskiSpace
  have hax : a ≠ x := by
    intro e
    rw [e] at ha
    exact ha hx
  have sp := (rf_spec h hl a).2
  obtain ⟨b', hb1, hb2⟩ := h.segment_construction (rf B Cong l a) x x b
  have hq : ∀ q ∈ l, Cong q b q b' := fun q hq =>
    a2_flip hs (h.five_segment a x b q (rf B Cong l a) x b' q hax hb hb1 (a2_flip hs (sp x hx))
      (cong_symm hs hb2) (a2_flip hs (sp q hq)) (cong_refl hs x q))
  have hrf : rf B Cong l b = b' := by
    by_cases hbl : b ∈ l
    · have e := cong_zero' hs (hq b hbl)
      rw [← e]
      exact (rf_fix h hl b).2 hbl
    · obtain ⟨y, hy, z, hz, hyz⟩ := a2_two hs hl
      refine a2_eq_rf h hl hyz hy hz (hq y hy) (hq z hz) ?_
      intro e
      rw [← e] at hb1
      have hbx : b ≠ x := by
        intro e
        rw [e] at hbl
        exact hbl hx
      have e2 : a = rf B Cong l a := ext_uniq hs hbx (bet_symm hs hb) (bet_symm hs hb1) (sp x hx)
      exact ha ((rf_fix h hl a).1 e2.symm)
  rw [hrf]
  exact cong_add hs hb hb1 (a2_flip hs (sp x hx)) (cong_symm hs hb2)

theorem a2_ht_ne (h : IsTarskiSpace B Cong) {p a : X} (hne : a ≠ p) : ht B Cong p a ≠ p := by
  intro e
  have := ht_ht h p a
  rw [e, ht_self h] at this
  exact hne this.symm

/-- SST 8.21: erect a perpendicular at `m`, on the other side of `b` -/
theorem a2_erect (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {m b : X} (hm : m ∈ l) (hb : b ∉ l) :
    ∃ Q t, Q ≠ m ∧ t ∈ l ∧ B b t Q ∧ rf B Cong l Q = ht B Cong m Q := by
  have hs := h.toIsTarskiSpace
  obtain ⟨⟨n, hn, en⟩, sp⟩ := rf_spec h hl b
  have hbn : b ≠ n := by
    intro e
    rw [e] at hb
    exact hb hn
  by_cases hnm : n = m
  · subst hnm
    refine ⟨rf B Cong l b, n, ?_, hn, ?_, ?_⟩
    · rw [← en]
      exact a2_ht_ne hs hbn
    · rw [← en]
      exact ht_bet hs n b
    · rw [rf_rf h hl, ← en, ht_ht hs]
  · have hbC : rf B Cong l b ≠ b := fun e => hb ((rf_fix h hl b).1 e)
    obtain ⟨C1, hC1⟩ : ∃ C1, C1 = rf B Cong l b := ⟨_, rfl⟩
    rw [← hC1] at en sp hbC
    have g0 : Cong m b m C1 := sp m hm
    have g1 := ht_cong hs m b
    have g2 := ht_cong hs m C1
    have bn : B b n C1 := by rw [← en]; exact ht_bet hs n b
    have cn : Cong n b n C1 := by rw [← en]; exact ht_cong hs n b
    obtain ⟨P, hP⟩ := mid_isosc hs (cong_trans hs (cong_symm hs g0) g1)
    have f1 := (ht_mot hs m).cong b C1
    have f2 : Cong b (ht B Cong m b) (ht B Cong m C1) C1 :=
      cong_add hs (ht_bet hs m b) (bet_symm hs (ht_bet hs m C1)) (a2_flip hs (cong_trans hs g0 g2))
        (cong_trans hs (cong_symm hs g1) g0)
    have bP : B C1 P (ht B Cong m b) := by
      have := ht_bet hs P C1
      rwa [hP] at this
    have cP : Cong P C1 P (ht B Cong m b) := by
      have := ht_cong hs P C1
      rwa [hP] at this
    have f3 : Cong P b P (ht B Cong m C1) := five_in hs bP (bet_symm hs bP) (h.cong_pseudo_refl _ _)
      (cong_symm hs cP) (cong_left hs f1) (a2_flip hs f2)
    have f4 : Cong n P (ht B Cong m n) P := five_in hs (bet_symm hs bn)
      ((mot_bet hs (ht_mot hs m) b n C1).2 bn) (cong_left hs f1)
      (cong_trans hs cn ((ht_mot hs m).cong n C1)) (a2_flip hs cP) (a2_flip hs f3)
    have f5 : Cong n P n (ht B Cong m P) := by
      have := (ht_mot hs m).cong (ht B Cong m n) P
      rw [ht_ht hs] at this
      exact cong_trans hs f4 this
    have hPm : P ≠ m := by
      intro e
      rw [e] at hP
      exact hbC (mot_inj hs (ht_mot hs m) hP)
    obtain ⟨R, hR1, hR2⟩ := h.inner_pasch b (ht B Cong m b) C1 n P bn (bet_symm hs bP)
    obtain ⟨T, hT1, hT2⟩ := h.inner_pasch b n (ht B Cong m b) m R (ht_bet hs m b) hR1
    refine ⟨P, T, hPm, (line_bet hs hl hT1).2.2 (Ne.symm hnm) hm hn, bet_symm hs (bet_t2 hs hR2 hT2), ?_⟩
    exact a2_eq_rf h hl (Ne.symm hnm) hm hn (ht_cong hs m P) f5 (fun e => hPm (ht_fix hs e.symm))

theorem a2_eqy (h : IsTarskiSpace B Cong) {m y P : X} (c : Cong y P y (ht B Cong m P)) :
    Cong P y P (ht B Cong m y) := by
  have := (ht_mot h m).cong y (ht B Cong m P)
  rw [ht_ht h] at this
  exact a2_flip h (cong_trans h c this)

theorem a2_rf_iso (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (a b : X) :
    Cong a b (rf B Cong l a) (rf B Cong l b) := by
  have hs := h.toIsTarskiSpace
  by_cases ha : a ∈ l
  · rw [(rf_fix h hl a).2 ha]
    exact (rf_spec h hl b).2 a ha
  by_cases hb : b ∈ l
  · rw [(rf_fix h hl b).2 hb]
    exact a2_flip hs ((rf_spec h hl a).2 b hb)
  obtain ⟨⟨m, hm, em⟩, sp⟩ := rf_spec h hl a
  obtain ⟨Q, t, hQm, ht', hbt, hrQ⟩ := a2_erect h hl hm hb
  obtain ⟨y, hy, hym⟩ := line_two hs hl m
  have cQ : Cong Q y Q (ht B Cong m y) := a2_eqy hs (by
    rw [← hrQ]
    exact (rf_spec h hl Q).2 y hy)
  have ca : Cong a y a (ht B Cong m y) := a2_eqy hs (by
    rw [em]
    exact sp y hy)
  have hcol : Col B m Q a := h.upper_dim m Q a y (ht B Cong m y) (fun e => hym (ht_fix hs e.symm))
    (ht_cong hs m y) cQ ca
  have d2 := a2_cross h hl hb ht' hbt
  rw [hrQ] at d2
  have := a2_tr hs hQm.symm hcol (ht_cong hs m Q) ((ht_mot hs m).cong Q a) (ht_cong hs m a)
    ((rf_spec h hl b).2 m hm) (a2_flip hs d2)
  rwa [em] at this

/-- SST 10.10 -/
theorem rf_mot (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) : Mot Cong (rf B Cong l) :=
  ⟨a2_rf_iso h hl, fun a => ⟨rf B Cong l a, rf_rf h hl a⟩⟩

theorem a2_mot_eq (h : IsTarskiSpace B Cong) {f g : X → X} (hf : Mot Cong f) (hg : Mot Cong g) {l : Set X}
    (hl : IsLine B l) {a b c : X} (hne : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (ea : f a = g a) (eb : f b = g b) : f c = g c := by
  have hcol : Col B (f a) (f b) (f c) := by
    rcases line_col h hl ha hb hc with k | k | k
    · exact Or.inl ((mot_bet h hf _ _ _).2 k)
    · exact Or.inr (Or.inl ((mot_bet h hf _ _ _).2 k))
    · exact Or.inr (Or.inr ((mot_bet h hf _ _ _).2 k))
  have c2 : Cong (f b) (f c) (f b) (g c) := by
    have := cong_trans h (cong_symm h (hf.cong b c)) (hg.cong b c)
    rwa [← eb] at this
  have c3 : Cong (f a) (f c) (f a) (g c) := by
    have := cong_trans h (cong_symm h (hf.cong a c)) (hg.cong a c)
    rwa [← ea] at this
  exact h.cong_identity _ _ _ (a2_tr h (fun e => hne (mot_inj h hf e)) hcol (cong_refl h _ _) c2 c3
    (cong_refl h (f a) (g c)) (cong_refl h (f b) (g c)))

/-- SST 4.5 -/
theorem a2_split (h : IsTarskiSpace B Cong) {a b c a' c' : X} (h1 : B a b c) (h2 : Cong a c a' c') (hne : a' ≠ c') :
    ∃ b', B a' b' c' ∧ Cong a b a' b' ∧ Cong b c b' c' := by
  have he : ht B Cong a' c' ≠ a' := a2_ht_ne h hne.symm
  have hb0 : B (ht B Cong a' c') a' c' := bet_symm h (ht_bet h a' c')
  obtain ⟨b', hb1, hb2⟩ := h.segment_construction (ht B Cong a' c') a' a b
  obtain ⟨c'', hc1, hc2⟩ := h.segment_construction (ht B Cong a' c') b' b c
  have k1 : B a' b' c'' := bet_t3 h hb1 hc1
  have k2 : B (ht B Cong a' c') a' c'' := bet_t4 h hb1 hc1
  have k3 : Cong a' c'' a c := cong_add h k1 h1 hb2 hc2
  have e : c'' = c' := ext_uniq h he k2 hb0 (cong_trans h k3 h2)
  rw [e] at k1 hc2
  exact ⟨b', k1, cong_symm h hb2, cong_symm h hc2⟩

/-- SST 8.24 -/
theorem a2_mid_aux (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a b P R Q T : X} (hne : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) (hP : P ∉ l) (hPa : rf B Cong l P = ht B Cong a P) (hT : T ∈ l)
    (hQ : B P T Q) (hR : B b R Q) (hRb : rf B Cong l R = ht B Cong b R) (hc : Cong a P b R) :
    ∃ m, ht B Cong m a = b := by
  have hs := h.toIsTarskiSpace
  obtain ⟨Z, hZ1, hZ2⟩ := h.inner_pasch P b Q T R hQ hR
  have hZl : Z ∈ l := by
    by_cases e : T = b
    · rw [e] at hZ1
      rw [← h.between_identity _ _ hZ1]
      exact hb
    · exact (line_bet hs hl hZ1).2.2 e hT hb
  have hPR : P ≠ R := by
    intro e
    rw [← e] at hZ2
    rw [← h.between_identity _ _ hZ2] at hZl
    exact hP hZl
  have k0 : Cong P R (ht B Cong b R) (ht B Cong a P) := by
    have := (rf_mot h hl).cong P R
    rw [hPa, hRb] at this
    exact cong_right hs this
  have k1 : Cong a (ht B Cong a P) b R := cong_trans hs (cong_symm hs (ht_cong hs a P)) hc
  have k2 : Cong P (ht B Cong a P) (ht B Cong b R) R := cong_add hs (ht_bet hs a P)
    (bet_symm hs (ht_bet hs b R)) (a2_flip hs (cong_trans hs hc (ht_cong hs b R))) k1
  have k3 : Cong a R b (ht B Cong a P) := five_in hs (ht_bet hs a P) (bet_symm hs (ht_bet hs b R)) k2 k1 k0
    (h.cong_pseudo_refl _ _)
  have k : Cong a R b P := by
    have := (rf_spec h hl P).2 b hb
    rw [hPa] at this
    exact cong_trans hs k3 (cong_symm hs this)
  obtain ⟨Z', hY1, hY2, hY3⟩ := a2_split hs hZ2 (h.cong_pseudo_refl R P) hPR
  have j1 : Cong Z a Z' b := five_in hs hZ2 hY1 (h.cong_pseudo_refl R P) hY3 (a2_flip hs k) (a2_flip hs hc)
  have j2 : Cong Z b Z' a := five_in hs hZ2 hY1 (h.cong_pseudo_refl R P) hY3
    (cong_symm hs (a2_flip hs hc)) (cong_symm hs (a2_flip hs k))
  have hZ'l : Z' ∈ l := a2_mem hs hl hne.symm hb ha
    (a2_col hs (line_col hs hl ha hb hZl) (h.cong_pseudo_refl a b) (a2_flip hs j2) (a2_flip hs j1))
  have e : Z = Z' := by
    by_contra hZZ
    have := line_uniq hs hl (line_isLine hPR) hZZ hZl hZ'l (Or.inr (Or.inl hZ2)) (Or.inr (Or.inl (bet_symm hs hY1)))
    rw [this] at hP
    exact hP (left_mem hs P R)
  rw [← e] at j1
  exact ⟨Z, ht_of_col hs hl ha hb hZl hne j1⟩

theorem a2_ray (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {p Q x : X} (hp : p ∈ l) (hQ : Q ≠ p)
    (e : rf B Cong l Q = ht B Cong p Q) (hx : x ∈ Line B p Q) : rf B Cong l x = ht B Cong p x := by
  have hs := h.toIsTarskiSpace
  exact a2_mot_eq hs (rf_mot h hl) (ht_mot hs p) (line_isLine hQ.symm) hQ.symm (left_mem hs p Q) (right_mem hs p Q)
    hx (by rw [(rf_fix h hl p).2 hp, ht_self hs]) e

theorem a2_off (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {p Q : X} (hQ : Q ≠ p)
    (e : rf B Cong l Q = ht B Cong p Q) : Q ∉ l := by
  intro hQl
  rw [(rf_fix h hl Q).2 hQl] at e
  exact hQ (ht_fix h.toIsTarskiSpace e.symm)

/-- SST 8.22 -/
theorem mid_ex (h : IsTarskiPlane B Cong) (a b : X) : ∃ m, ht B Cong m a = b := by
  have hs := h.toIsTarskiSpace
  by_cases hab : a = b
  · rw [← hab]
    exact ⟨a, ht_self hs a⟩
  obtain ⟨l, hl, ha, hb⟩ := line_ex hs hab
  obtain ⟨p0, hp0⟩ := exists_off h hl
  obtain ⟨P, _, hPa, -, -, eP⟩ := a2_erect h hl ha hp0
  have hP := a2_off h hl hPa eP
  obtain ⟨Q, T, hQb, hT, hPTQ, eQ⟩ := a2_erect h hl hb hP
  have hQ := a2_off h hl hQb eQ
  obtain ⟨R, hR1, hR2⟩ := h.segment_construction (ht B Cong b Q) b a P
  rcases bet_conn2 hs (a2_ht_ne hs hQb) hR1 (bet_symm hs (ht_bet hs b Q)) with k | k
  · exact a2_mid_aux h hl hab ha hb hP eP hT hPTQ k
      (a2_ray h hl hb hQb eQ (Or.inr (Or.inl (bet_symm hs k)))) (cong_symm hs hR2)
  · obtain ⟨S, hS1, hS2, -⟩ := a2_split hs k hR2 hPa.symm
    obtain ⟨m, hm⟩ := a2_mid_aux h hl (Ne.symm hab) hb ha hQ eQ hT (bet_symm hs hPTQ) hS1
      (a2_ray h hl ha hPa eP (Or.inr (Or.inl (bet_symm hs hS1)))) hS2
    exact ⟨m, by rw [← hm, ht_ht hs]⟩

/-- perpendicular bisector -/
theorem rf_swap (h : IsTarskiPlane B Cong) {a b : X} (hne : a ≠ b) : ∃ l, IsLine B l ∧ rf B Cong l a = b := by
  have hs := h.toIsTarskiSpace
  obtain ⟨m, hm⟩ := mid_ex h a b
  obtain ⟨l, hl, ha, hb⟩ := line_ex hs hne
  have hbet : B a m b := by rw [← hm]; exact ht_bet hs m a
  have hml : m ∈ l := (line_bet hs hl hbet).2.2 hne ha hb
  obtain ⟨p0, hp0⟩ := exists_off h hl
  obtain ⟨Q, _, hQm, -, -, eQ⟩ := a2_erect h hl hml hp0
  have c : Cong Q a Q b := by
    rw [← hm]
    apply a2_eqy hs
    rw [← eQ]
    exact (rf_spec h hl Q).2 a ha
  exact ⟨Line B m Q, line_isLine hQm.symm, a2_eq_rf h (line_isLine hQm.symm) hQm.symm (left_mem hs m Q)
    (right_mem hs m Q) (by have := ht_cong hs m a; rwa [hm] at this) c hne⟩

theorem rf_mem (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a : X} (ha : a ∉ l) (q : X) :
    Cong q a q (rf B Cong l a) ↔ q ∈ l := by
  have hs := h.toIsTarskiSpace
  have sp := (rf_spec h hl a).2
  constructor
  · intro c
    obtain ⟨y, hy, z, hz, hyz⟩ := a2_two hs hl
    exact a2_mem hs hl hyz hy hz (h.upper_dim y z q a _ (fun e => ha ((rf_fix h hl a).1 e.symm)) (sp y hy) (sp z hz) c)
  · exact sp q

theorem a2_id_mot (h : IsTarskiSpace B Cong) : Mot Cong (fun x : X => x) :=
  ⟨fun a b => cong_refl h a b, fun a => ⟨a, rfl⟩⟩

/-- a motion fixing two points -/
theorem rigid (h : IsTarskiPlane B Cong) {f : X → X} (hf : Mot Cong f) {l : Set X} (hl : IsLine B l) {a b : X} (hne : a ≠ b)
    (hal : a ∈ l) (hbl : b ∈ l) (ha : f a = a) (hb : f b = b) : (∀ x, f x = x) ∨ (∀ x, f x = rf B Cong l x) := by
  have hs := h.toIsTarskiSpace
  have key : ∀ x, f x ≠ x → rf B Cong l x = f x := by
    intro x hx
    have c1 := hf.cong a x
    have c2 := hf.cong b x
    rw [ha] at c1
    rw [hb] at c2
    exact a2_eq_rf h hl hne hal hbl c1 c2 hx.symm
  by_cases hall : ∀ x, f x = x
  · exact Or.inl hall
  · right
    obtain ⟨x, hx⟩ := not_forall.1 hall
    have hxl : x ∉ l := fun hxl => hx (a2_mot_eq hs hf (a2_id_mot hs) hl hne hal hbl hxl ha hb)
    intro y
    by_cases hy : f y = y
    · have c := hf.cong y x
      rw [hy, ← key x hx] at c
      rw [hy, (rf_fix h hl y).2 ((rf_mem h hl hxl y).1 c)]
    · exact (key y hy).symm

theorem mot_rf (h : IsTarskiPlane B Cong) {f : X → X} (hf : Mot Cong f) {l : Set X} (hl : IsLine B l) (x : X) :
    f (rf B Cong l x) = rf B Cong (f '' l) (f x) := by
  have hs := h.toIsTarskiSpace
  obtain ⟨⟨m, hm, em⟩, sp⟩ := rf_spec h hl x
  symm
  apply rf_uniq h (mot_line hs hf hl)
  refine ⟨⟨f m, ⟨m, hm, rfl⟩, by rw [← mot_ht hs hf, em]⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact cong_trans hs (cong_symm hs (hf.cong q x)) (cong_trans hs (sp q hq) (hf.cong q _))

def Perp (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (l m : Set X) : Prop :=
  IsLine B l ∧ IsLine B m ∧ l ≠ m ∧ ∀ x ∈ m, rf B Cong l x ∈ m

theorem a2_foot_mem (h : IsTarskiPlane B Cong) {l m : Set X} (hl : IsLine B l) (hm : IsLine B m) {x n : X}
    (hx : x ∉ l) (hxm : x ∈ m) (hxm' : rf B Cong l x ∈ m) (en : ht B Cong n x = rf B Cong l x) : n ∈ m := by
  have hs := h.toIsTarskiSpace
  have hbet : B x n (rf B Cong l x) := by rw [← en]; exact ht_bet hs n x
  exact (line_bet hs hm hbet).2.2 (fun e => hx ((rf_fix h hl x).1 e.symm)) hxm hxm'

theorem a2_meet_uniq (h : IsTarskiSpace B Cong) {l m : Set X} (hl : IsLine B l) (hm : IsLine B m) (hne : l ≠ m)
    {p q : X} (hp : p ∈ l) (hp' : p ∈ m) (hq : q ∈ l) (hq' : q ∈ m) : p = q := by
  by_contra e
  exact hne (line_uniq h hl hm e hp hq hp' hq')

theorem perp_meet (h : IsTarskiPlane B Cong) {l m : Set X} (h1 : Perp B Cong l m) : ∃ p, p ∈ l ∧ p ∈ m := by
  obtain ⟨hl, hm, hne, hr⟩ := h1
  obtain ⟨x, hx, -⟩ := a2_two h.toIsTarskiSpace hm
  by_cases hxl : x ∈ l
  · exact ⟨x, hxl, hx⟩
  · obtain ⟨n, hn, en⟩ := (rf_spec h hl x).1
    exact ⟨n, hn, a2_foot_mem h hl hm hxl hx (hr x hx) en⟩

theorem a2_perp_on (h : IsTarskiPlane B Cong) {l m : Set X} {p : X} (h1 : Perp B Cong l m) (hl : p ∈ l) (hm : p ∈ m)
    {x : X} (hx : x ∈ m) : rf B Cong l x = ht B Cong p x := by
  have hs := h.toIsTarskiSpace
  obtain ⟨hl', hm', hne, hr⟩ := h1
  by_cases hxl : x ∈ l
  · rw [(rf_fix h hl' x).2 hxl, a2_meet_uniq hs hl' hm' hne hxl hx hl hm, ht_self hs]
  · obtain ⟨n, hn, en⟩ := (rf_spec h hl' x).1
    rw [← en, a2_meet_uniq hs hl' hm' hne hn (a2_foot_mem h hl' hm' hxl hx (hr x hx) en) hl hm]

theorem a2_ht_mem (h : IsTarskiSpace B Cong) {l : Set X} (hl : IsLine B l) {p x : X} (hp : p ∈ l) (hx : x ∈ l) :
    ht B Cong p x ∈ l := by
  by_cases e : x = p
  · rw [e, ht_self h]
    exact hp
  · exact (line_bet h hl (ht_bet h p x)).1 e hx hp

theorem perp_symm (h : IsTarskiPlane B Cong) {l m : Set X} (h1 : Perp B Cong l m) : Perp B Cong m l := by
  have hs := h.toIsTarskiSpace
  obtain ⟨p, hpl, hpm⟩ := perp_meet h h1
  refine ⟨h1.2.1, h1.1, h1.2.2.1.symm, fun y hy => ?_⟩
  have e : rf B Cong m y = ht B Cong p y := by
    refine rf_uniq h h1.2.1 ⟨⟨p, hpm, rfl⟩, fun x hx => ?_⟩
    apply a2_eqy hs
    rw [← a2_perp_on h h1 hpl hpm hx]
    exact (rf_spec h h1.1 x).2 y hy
  rw [e]
  exact a2_ht_mem hs h1.1 hpl hy

theorem a2_perp_line (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {p Q : X} (hp : p ∈ l) (hQ : Q ≠ p)
    (e : rf B Cong l Q = ht B Cong p Q) : Perp B Cong l (Line B p Q) := by
  have hs := h.toIsTarskiSpace
  refine ⟨hl, line_isLine hQ.symm, ?_, fun x hx => ?_⟩
  · intro e2
    apply a2_off h hl hQ e
    rw [e2]
    exact right_mem hs p Q
  · rw [a2_ray h hl hp hQ e hx]
    exact a2_ht_mem hs (line_isLine hQ.symm) (left_mem hs p Q) hx

theorem perp_ex (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (p : X) : ∃ m, Perp B Cong l m ∧ p ∈ m := by
  have hs := h.toIsTarskiSpace
  by_cases hp : p ∈ l
  · obtain ⟨p0, hp0⟩ := exists_off h hl
    obtain ⟨Q, _, hQ, -, -, eQ⟩ := a2_erect h hl hp hp0
    exact ⟨_, a2_perp_line h hl hp hQ eQ, left_mem hs p Q⟩
  · obtain ⟨n, hn, en⟩ := (rf_spec h hl p).1
    have hpn : p ≠ n := by
      intro e
      rw [e] at hp
      exact hp hn
    exact ⟨_, a2_perp_line h hl hn hpn en.symm, right_mem hs n p⟩

theorem perp_uniq (h : IsTarskiPlane B Cong) {l m m' : Set X} {p : X} (h1 : Perp B Cong l m) (h2 : Perp B Cong l m')
    (hp : p ∈ m) (hp' : p ∈ m') : m = m' := by
  have hs := h.toIsTarskiSpace
  by_cases hpl : p ∈ l
  · obtain ⟨y, hy, hyp⟩ := line_two hs h1.1 p
    obtain ⟨q, hq, hqp⟩ := line_two hs h1.2.1 p
    obtain ⟨q', hq', hqp'⟩ := line_two hs h2.2.1 p
    have c1 : Cong q y q (ht B Cong p y) := a2_eqy hs (by
      rw [← a2_perp_on h h1 hpl hp hq]
      exact (rf_spec h h1.1 q).2 y hy)
    have c2 : Cong q' y q' (ht B Cong p y) := a2_eqy hs (by
      rw [← a2_perp_on h h2 hpl hp' hq']
      exact (rf_spec h h1.1 q').2 y hy)
    have hq'm : q' ∈ m := a2_mem hs h1.2.1 hqp.symm hp hq
      (h.upper_dim p q q' y _ (fun e => hyp (ht_fix hs e.symm)) (ht_cong hs p y) c1 c2)
    exact line_uniq hs h1.2.1 h2.2.1 hqp'.symm hp hq'm hp' hq'
  · obtain ⟨n, hn, en⟩ := (rf_spec h h1.1 p).1
    have hpn : p ≠ n := by
      intro e
      rw [e] at hpl
      exact hpl hn
    exact line_uniq hs h1.2.1 h2.2.1 hpn hp (a2_foot_mem h h1.1 h1.2.1 hpl hp (h1.2.2.2 p hp) en) hp'
      (a2_foot_mem h h1.1 h2.2.1 hpl hp' (h2.2.2.2 p hp') en)

theorem perp_ht (h : IsTarskiPlane B Cong) {l m : Set X} {p : X} (h1 : Perp B Cong l m) (hl : p ∈ l) (hm : p ∈ m) (x : X) :
    rf B Cong l (rf B Cong m x) = ht B Cong p x := by
  have hs := h.toIsTarskiSpace
  have hk : Mot Cong (fun x => ht B Cong p ((fun x => rf B Cong l (rf B Cong m x)) x)) :=
    Mot.comp' hs (ht_mot hs p) (Mot.comp' hs (rf_mot h h1.1) (rf_mot h h1.2.1))
  have onm : ∀ y ∈ m, ht B Cong p (rf B Cong l (rf B Cong m y)) = y := by
    intro y hy
    rw [(rf_fix h h1.2.1 y).2 hy, a2_perp_on h h1 hl hm hy, ht_ht hs]
  obtain ⟨q, hq, hqp⟩ := line_two hs h1.2.1 p
  rcases rigid h hk h1.2.1 hqp hq hm (onm q hq) (onm p hm) with k | k
  · have := k x
    simp only at this
    rw [← this, ht_ht hs, this]
  · exfalso
    obtain ⟨y, hy, hyp⟩ := line_two hs h1.1 p
    have e := k y
    simp only at e
    have hy' := (perp_symm h h1).2.2.2 y hy
    rw [(rf_fix h h1.1 _).2 hy', a2_perp_on h (perp_symm h h1) hm hl hy, ht_ht hs] at e
    exact hyp (ht_fix hs e.symm)

/-- a line joining a point off `l` to its mirror image is perpendicular to `l` -/
theorem perp_of_rf (h : IsTarskiPlane B Cong) {l m : Set X} (hl : IsLine B l) (hm : IsLine B m) {a : X} (ha : a ∉ l)
    (h1 : a ∈ m) (h2 : rf B Cong l a ∈ m) : Perp B Cong l m := by
  have hs := h.toIsTarskiSpace
  obtain ⟨n, hn, en⟩ := (rf_spec h hl a).1
  have han : a ≠ n := by
    intro e
    rw [e] at ha
    exact ha hn
  rw [line_eq hs hm han.symm (a2_foot_mem h hl hm ha h1 h2 en) h1]
  exact a2_perp_line h hl hn han en.symm

/-! foot of the perpendicular -/
open Classical in
noncomputable def ft (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (l : Set X) (a : X) : X :=
  if hx : ∃ m ∈ l, ht B Cong m a = rf B Cong l a then hx.choose else a
theorem ft_spec (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (a : X) :
    ft B Cong l a ∈ l ∧ ht B Cong (ft B Cong l a) a = rf B Cong l a := by
  have hx := (rf_spec h hl a).1
  unfold ft
  rw [dif_pos hx]
  exact hx.choose_spec
theorem ft_uniq (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a m : X} (hm : m ∈ l)
    (h1 : ht B Cong m a = rf B Cong l a) : ft B Cong l a = m :=
  ht_center h.toIsTarskiSpace ((ft_spec h hl a).2.trans h1.symm)
theorem ft_perp (h : IsTarskiPlane B Cong) {l m : Set X} (h1 : Perp B Cong l m) {a p : X} (ha : a ∈ m) (hp : p ∈ m) (hp' : p ∈ l) :
    ft B Cong l a = p :=
  ft_uniq h h1.1 hp' (a2_perp_on h h1 hp' hp ha).symm
theorem ft_mot (h : IsTarskiPlane B Cong) {f : X → X} (hf : Mot Cong f) {l : Set X} (hl : IsLine B l) (a : X) :
    f (ft B Cong l a) = ft B Cong (f '' l) (f a) := by
  have hs := h.toIsTarskiSpace
  obtain ⟨k1, k2⟩ := ft_spec h hl a
  symm
  exact ft_uniq h (mot_line hs hf hl) ⟨_, k1, rfl⟩ (by rw [← mot_ht hs hf, k2, mot_rf h hf hl])

end
end TP
namespace TP
section
universe u

/-- the operators generated by `S`, as a type -/
def b4_M {L : Type u} (S : Set (L → L)) : Type u := {f : L → L // ∀ P : (L → L) → Prop, P id → (∀ f g, P f → P g → P (f ∘ g)) → (∀ f ∈ S, P f) → P f}

theorem b4_group {L : Type u} [LinearOrder L] [Nonempty L] (S : Set (L → L))
    (hc : ∀ f ∈ S, ∀ g ∈ S, ∀ a, f (g a) = g (f a)) (hm : ∀ f ∈ S, StrictMono f)
    (hd : ∀ a b : L, ∃ f ∈ S, ∃ g ∈ S, f a = g b) :
    ∃ (G : Type u) (_ : CommGroup G) (_ : LinearOrder G) (_ : IsOrderedMonoid G) (v : L → G),
      StrictMono v ∧ (∀ f ∈ S, ∀ a b, v (f a) * v b = v (f b) * v a) ∧ (∀ t : G, ∃ a b, t * v b = v a) := by
  classical
  -- every operator commutes with every other one and is strictly monotone
  have c1 : ∀ f : b4_M S, ∀ g ∈ S, ∀ a, f.1 (g a) = g (f.1 a) := by
    intro f
    refine f.2 (fun f => ∀ g ∈ S, ∀ a, f (g a) = g (f a)) (fun _ _ _ => rfl) ?_ hc
    intro f g hf hg k hk a
    simp only [Function.comp]
    rw [hg k hk, hf k hk]
  have c2 : ∀ f g : b4_M S, ∀ a, f.1 (g.1 a) = g.1 (f.1 a) := by
    intro f g
    refine g.2 (fun g => ∀ a, f.1 (g a) = g (f.1 a)) (fun _ => rfl) ?_ (c1 f)
    intro p q hp hq a
    simp only [Function.comp]
    rw [hp, hq]
  have mono : ∀ f : b4_M S, StrictMono f.1 := by
    intro f
    exact f.2 StrictMono strictMono_id (fun f g hf hg => hf.comp hg) hm
  obtain ⟨a0⟩ := ‹Nonempty L›
  -- comparison does not depend on the length
  have key : ∀ f g : b4_M S, ∀ a b, f.1 a < g.1 a → f.1 b < g.1 b := by
    intro f g a b h
    obtain ⟨p, hp, q, hq, e⟩ := hd a b
    have h1 : p (f.1 a) < p (g.1 a) := hm p hp h
    rw [← c1 f p hp, ← c1 g p hp, e, c1 f q hq, c1 g q hq] at h1
    exact (hm q hq).lt_iff_lt.mp h1
  have keyeq : ∀ f g : b4_M S, ∀ a, f.1 a = g.1 a → f = g := by
    intro f g a h
    apply Subtype.ext
    funext b
    rcases lt_trichotomy (f.1 b) (g.1 b) with h1 | h1 | h1
    · exact absurd h (key f g b a h1).ne
    · exact h1
    · exact absurd h.symm (key g f b a h1).ne
  let one : b4_M S := ⟨id, fun P h _ _ => h⟩
  let mul : b4_M S → b4_M S → b4_M S := fun f g => ⟨f.1 ∘ g.1, fun P h1 h2 h3 => h2 _ _ (f.2 P h1 h2 h3) (g.2 P h1 h2 h3)⟩
  let _ : CommMonoid (b4_M S) :=
    { mul := mul, one := one
      mul_assoc := fun _ _ _ => rfl
      one_mul := fun _ => rfl
      mul_one := fun _ => rfl
      mul_comm := fun f g => Subtype.ext (funext fun a => c2 f g a) }
  have mul_def : ∀ (f g : b4_M S) (a : L), (f * g).1 a = f.1 (g.1 a) := fun _ _ _ => rfl
  let _ : LinearOrder (b4_M S) := LinearOrder.lift' (fun f => f.1 a0) (fun f g h => keyeq f g a0 h)
  have le_def : ∀ f g : b4_M S, f ≤ g ↔ f.1 a0 ≤ g.1 a0 := fun _ _ => Iff.rfl
  have lt_def : ∀ f g : b4_M S, f < g ↔ f.1 a0 < g.1 a0 := fun _ _ => Iff.rfl
  have _ : IsOrderedCancelMonoid (b4_M S) :=
    { mul_le_mul_left := by
        intro f g h k
        rw [mul_comm f k, mul_comm g k, le_def, mul_def, mul_def]
        exact (mono k).monotone h
      le_of_mul_le_mul_left := by
        intro k f g h
        rw [le_def, mul_def, mul_def] at h
        exact (mono k).le_iff_le.mp h }
  let emb : ∀ f ∈ S, b4_M S := fun f hf => ⟨f, fun P _ _ h3 => h3 f hf⟩
  choose p hp q hq e using fun a => hd a a0
  -- `p a` applied to `a` is `q a` applied to `a0`
  let v : L → Algebra.GrothendieckGroup (b4_M S) := fun a => Localization.mk (emb (q a) (hq a)) (⟨emb (p a) (hp a), Submonoid.mem_top _⟩ : (⊤ : Submonoid (b4_M S)))
  have veq : ∀ a (f g : b4_M S), f.1 a = g.1 a0 → v a = Localization.mk g (⟨f, Submonoid.mem_top _⟩ : (⊤ : Submonoid (b4_M S))) := by
    intro a f g h
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
    simp only [OneMemClass.coe_one, one_mul]
    apply keyeq _ _ a0
    show f.1 (q a a0) = p a (g.1 a0)
    rw [← e, ← h, c1 f _ (hp a)]
  refine ⟨Algebra.GrothendieckGroup (b4_M S), inferInstance, inferInstance, inferInstance, v, ?_, ?_, ?_⟩
  · intro a b hab
    show Localization.mk _ _ < Localization.mk _ _
    rw [Localization.mk_lt_mk, lt_def]
    show p b (q a a0) < p a (q b a0)
    rw [← e, ← e, hc _ (hp b) _ (hp a)]
    exact hm _ (hp a) (hm _ (hp b) hab)
  · intro f hf a b
    have h1 : v (f a) = Localization.mk (emb f hf * emb (q a) (hq a)) (⟨emb (p a) (hp a), Submonoid.mem_top _⟩ : (⊤ : Submonoid (b4_M S))) := by
      apply veq
      show p a (f a) = f (q a a0)
      rw [hc _ (hp a) _ hf, e]
    have h2 : v (f b) = Localization.mk (emb f hf * emb (q b) (hq b)) (⟨emb (p b) (hp b), Submonoid.mem_top _⟩ : (⊤ : Submonoid (b4_M S))) := by
      apply veq
      show p b (f b) = f (q b a0)
      rw [hc _ (hp b) _ hf, e]
    rw [h1, h2]
    show _ * Localization.mk _ _ = _ * Localization.mk _ _
    rw [Localization.mk_mul, Localization.mk_mul]
    congr 1
    · rw [mul_assoc, mul_assoc, mul_comm (emb (q a) (hq a))]
    · exact mul_comm _ _
  · intro t
    induction t using Localization.induction_on with
    | H y =>
      obtain ⟨g, ⟨f, hf⟩⟩ := y
      -- t = g / f, take b = f a0 , a = g a0
      refine ⟨g.1 a0, f.1 a0, ?_⟩
      rw [veq (f.1 a0) 1 f rfl, veq (g.1 a0) 1 g rfl, Localization.mk_mul]
      refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
      simp [mul_comm]
end
end TP
namespace TP
section
universe u
variable {X : Type u} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop}

/-! ### Part B: the group of ratios of 'sinh of lengths' and the law of sines -/
structure LawG (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (G : Type u) [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] (s : X → X → G) : Prop where
  cong : ∀ {a b c d : X}, a ≠ b → c ≠ d → (s a b = s c d ↔ Cong a b c d)
  mono : ∀ {a b c : X}, a ≠ b → b ≠ c → B a b c → s a b < s a c
  ls : ∀ {l : Set X} {o p q : X}, IsLine B l → o ∈ l → p ∉ l → q ∉ l → Col B o p q →
    s p (ft B Cong l p) * s o q = s q (ft B Cong l q) * s o p
  surj : ∀ t : G, ∃ a b c d, a ≠ b ∧ c ≠ d ∧ t * s c d = s a b

/-! incidence helpers -/
theorem b_bet_mem (h : IsTarskiSpace B Cong) {l : Set X} (hl : IsLine B l) {a t c : X} (ha : a ∈ l) (hc : c ∈ l)
    (hb : B a t c) : t ∈ l := by
  by_cases hac : a = c
  · subst hac; rw [← h.between_identity _ _ hb]; exact ha
  · exact (line_bet h hl hb).2.2 hac ha hc
theorem b_ht_mem (h : IsTarskiSpace B Cong) {l : Set X} (hl : IsLine B l) {m a : X} (hm : m ∈ l) (ha : a ∈ l) :
    ht B Cong m a ∈ l := by
  by_cases ham : a = m
  · subst ham; rw [ht_self h]; exact ha
  · exact (line_bet h hl (ht_bet h m a)).1 ham ha hm
theorem b_mid_mem (h : IsTarskiSpace B Cong) {l : Set X} (hl : IsLine B l) {m a : X} (ha : a ∈ l)
    (hb : ht B Cong m a ∈ l) : m ∈ l := b_bet_mem h hl ha hb (ht_bet h m a)
theorem b_ht_img (h : IsTarskiSpace B Cong) {l : Set X} (hl : IsLine B l) {m : X} (hm : m ∈ l) :
    ht B Cong m '' l = l := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact b_ht_mem h hl hm hy
  · intro hx; exact ⟨_, b_ht_mem h hl hm hx, ht_ht h m x⟩
theorem b_perp_img (h : IsTarskiPlane B Cong) {b l : Set X} (hp : Perp B Cong b l) : rf B Cong b '' l = l := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact hp.2.2.2 y hy
  · intro hx; exact ⟨_, hp.2.2.2 x hx, rf_rf h hp.1 x⟩
theorem b_meet (h : IsTarskiSpace B Cong) {l m : Set X} (hl : IsLine B l) (hm : IsLine B m) (hne : l ≠ m) {a b : X}
    (h1 : a ∈ l) (h2 : a ∈ m) (h3 : b ∈ l) (h4 : b ∈ m) : a = b := by
  by_contra hab; exact hne (line_uniq h hl hm hab h1 h3 h2 h4)
theorem b_exline (h : IsTarskiPlane B Cong) (p : X) : ∃ l, IsLine B l ∧ p ∈ l := by
  obtain ⟨a, b, c, habc⟩ := h.lower_dim
  have hab : a ≠ b := by rintro rfl; exact habc (Or.inl (bet_left h.toIsTarskiSpace _ _))
  obtain ⟨q, -, hq⟩ := line_two h.toIsTarskiSpace (line_isLine (B := B) hab) p
  obtain ⟨l, hl, h1, h2⟩ := line_ex h.toIsTarskiSpace hq
  exact ⟨l, hl, h2⟩
theorem b_rf_ne (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a : X} (ha : a ∉ l) : rf B Cong l a ≠ a :=
  fun e => ha ((rf_fix h hl a).1 e)

/-! motions -/
theorem b_axis (h : IsTarskiPlane B Cong) {p a b : X} (h1 : Cong p a p b) : ∃ d, IsLine B d ∧ p ∈ d ∧ rf B Cong d a = b := by
  by_cases hab : a = b
  · subst hab
    by_cases hpa : p = a
    · subst hpa; obtain ⟨l, hl, hp⟩ := b_exline h p; exact ⟨l, hl, hp, (rf_fix h hl p).2 hp⟩
    · obtain ⟨l, hl, hp, ha⟩ := line_ex h.toIsTarskiSpace hpa; exact ⟨l, hl, hp, (rf_fix h hl a).2 ha⟩
  · obtain ⟨d, hd, hs⟩ := rf_swap h hab
    refine ⟨d, hd, ?_, hs⟩
    have ha : a ∉ d := fun ha => hab (by rw [← hs, (rf_fix h hd a).2 ha])
    exact (rf_mem h hd ha p).1 (by rw [hs]; exact h1)
theorem b_motex (h : IsTarskiPlane B Cong) {a b c d : X} (h1 : Cong a b c d) : ∃ f, Mot Cong f ∧ f a = c ∧ f b = d := by
  have hid : ∃ f, Mot Cong f ∧ f a = c := by
    by_cases hac : a = c
    · exact ⟨id, ⟨fun a b => cong_refl h.toIsTarskiSpace a b, Function.surjective_id⟩, hac⟩
    · obtain ⟨e, he, hs⟩ := rf_swap h hac; exact ⟨_, rf_mot h he, hs⟩
  obtain ⟨f, hf, hfa⟩ := hid
  have h2 : Cong c (f b) c d := by
    have := hf.cong a b
    rw [hfa] at this
    exact cong_trans h.toIsTarskiSpace (cong_symm h.toIsTarskiSpace this) h1
  obtain ⟨e, he, hce, hs⟩ := b_axis h h2
  exact ⟨fun x => rf B Cong e (f x), Mot.comp' h.toIsTarskiSpace (rf_mot h he) hf, by simp only [hfa]; exact (rf_fix h he c).2 hce, hs⟩
theorem b_half (h : IsTarskiPlane B Cong) {a c m n : X} (h1 : Cong a (ht B Cong m a) c (ht B Cong n c)) : Cong a m c n := by
  obtain ⟨f, hf, ha, hb⟩ := b_motex h h1
  rw [mot_ht h.toIsTarskiSpace hf, ha] at hb
  have := hf.cong a m
  rwa [ht_center h.toIsTarskiSpace hb, ha] at this

/-! three reflections -/
theorem b_three (h : IsTarskiPlane B Cong) {a b c : Set X} {p : X} (ha : IsLine B a) (hb : IsLine B b) (hc : IsLine B c)
    (hpa : p ∈ a) (hpb : p ∈ b) (hpc : p ∈ c) : ∃ d, IsLine B d ∧ p ∈ d ∧
      ∀ x, rf B Cong a (rf B Cong b (rf B Cong c x)) = rf B Cong d x := by
  have h' := h.toIsTarskiSpace
  obtain ⟨q, hq, hqp⟩ := line_two h' hc p
  have h1 : Cong p q p (rf B Cong a (rf B Cong b q)) := by
    have := (Mot.comp' h' (rf_mot h ha) (rf_mot h hb)).cong p q
    simpa only [(rf_fix h hb p).2 hpb, (rf_fix h ha p).2 hpa] using this
  obtain ⟨d, hd, hpd, hs⟩ := b_axis h h1
  refine ⟨d, hd, hpd, ?_⟩
  have hm : Mot Cong (fun x => rf B Cong d (rf B Cong a (rf B Cong b x))) :=
    Mot.comp' h' (rf_mot h hd) (Mot.comp' h' (rf_mot h ha) (rf_mot h hb))
  rcases rigid h hm hc hqp hq hpc (by simp only [← hs, rf_rf h hd])
    (by simp only [(rf_fix h hb p).2 hpb, (rf_fix h ha p).2 hpa, (rf_fix h hd p).2 hpd]) with h2 | h2
  · exfalso
    have h3 : ∀ x, rf B Cong a (rf B Cong b x) = rf B Cong d x := fun x => by
      rw [← rf_rf h hd (rf B Cong a (rf B Cong b x))]; exact congrArg _ (h2 x)
    by_cases hab : a = b
    · subst hab
      obtain ⟨z, hz⟩ := exists_off h hd
      exact b_rf_ne h hd hz (by rw [← h3, rf_rf h ha])
    · obtain ⟨z, hz, hzp⟩ := line_two h' hb p
      have hza : z ∉ a := fun hza => hzp (b_meet h' ha hb hab hza hz hpa hpb)
      have h4 : rf B Cong a z ∈ b := by
        apply (rf_fix h hb _).1
        have := rf_rf h hd z
        rw [← h3 z, ← h3, (rf_fix h hb z).2 hz] at this
        rw [← rf_rf h ha (rf B Cong b _), this]
      have hP := perp_of_rf h ha hb hza hz h4
      obtain ⟨w, hw, hwp⟩ := line_two h' hd p
      apply hwp
      apply ht_fix h'
      rw [← perp_ht h hP hpa hpb, h3]; exact (rf_fix h hd w).2 hw
  · intro x
    have := h2 (rf B Cong c x)
    simp only [rf_rf h hc] at this
    apply mot_inj h' (rf_mot h hd)
    rw [rf_rf h hd]; exact this
theorem b_three_inv (h : IsTarskiPlane B Cong) {a b c d : Set X} (ha : IsLine B a) (hb : IsLine B b) (hc : IsLine B c)
    (hd : IsLine B d) (h1 : ∀ x, rf B Cong a (rf B Cong b (rf B Cong c x)) = rf B Cong d x) (x : X) :
    rf B Cong d x = rf B Cong c (rf B Cong b (rf B Cong a x)) := by
  apply mot_inj h.toIsTarskiSpace (rf_mot h hd)
  rw [rf_rf h hd, ← h1, rf_rf h hc, rf_rf h hb, rf_rf h ha]
theorem b_rot (h : IsTarskiPlane B Cong) {a b : Set X} {p q r : X} (ha : IsLine B a) (hb : IsLine B b)
    (hpa : p ∈ a) (hpb : p ∈ b) (hqr : Cong p q p r) :
    Cong q (rf B Cong a (rf B Cong b q)) r (rf B Cong a (rf B Cong b r)) := by
  have h' := h.toIsTarskiSpace
  obtain ⟨c, hc, hpc, hs⟩ := b_axis h hqr
  obtain ⟨d, hd, hpd, h3⟩ := b_three h hc ha hb hpc hpa hpb
  have hs' : rf B Cong c r = q := by rw [← hs, rf_rf h hc]
  have h4 := (rf_mot h hc).cong r (rf B Cong a (rf B Cong b r))
  rw [h3, b_three_inv h hc ha hb hd h3, hs'] at h4
  have h5 := (Mot.comp' h' (rf_mot h ha) (rf_mot h hb)).cong q (rf B Cong b (rf B Cong a q))
  simp only [rf_rf h hb, rf_rf h ha] at h5
  exact cong_symm h' (cong_trans h' h4 (cong_right h' h5))

/-! point reflections on a line -/
theorem b_linerigid (h : IsTarskiPlane B Cong) {A : Set X} (hA : IsLine B A) {f : X → X} (hf : Mot Cong f) {c : X}
    (hc : c ∈ A) (hfc : f c = c) (hfA : ∀ x ∈ A, f x ∈ A) : (∀ x ∈ A, f x = x) ∨ (∀ x ∈ A, f x = ht B Cong c x) := by
  have h' := h.toIsTarskiSpace
  have key : ∀ g : X → X, Mot Cong g → g c = c → ∀ q ∈ A, q ≠ c → g q = q → ∀ x ∈ A, g x = x := by
    intro g hg hgc q hq hqc hgq x hx
    rcases rigid h hg hA hqc hq hc hgq hgc with h1 | h1
    · exact h1 x
    · rw [h1]; exact (rf_fix h hA x).2 hx
  obtain ⟨q, hq, hqc⟩ := line_two h' hA c
  by_cases hfq : f q = q
  · exact Or.inl (key f hf hfc q hq hqc hfq)
  · right
    have h1 : Cong c q c (f q) := by have := hf.cong c q; rwa [hfc] at this
    have h2 := ht_of_col h' hA hq (hfA q hq) hc (Ne.symm hfq) h1
    intro x hx
    have := key (fun x => ht B Cong c (f x)) (Mot.comp' h' (ht_mot h' c) hf) (by simp only [hfc, ht_self h']) q hq hqc
      (by simp only [← h2, ht_ht h']) x hx
    exact mot_inj h' (ht_mot h' c) (this.trans (ht_ht h' c x).symm)
theorem b_three_pt (h : IsTarskiPlane B Cong) {A : Set X} (hA : IsLine B A) {a b c : X} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    ∃ d ∈ A, ∀ x ∈ A, ht B Cong a (ht B Cong b (ht B Cong c x)) = ht B Cong d x := by
  have h' := h.toIsTarskiSpace
  have hj : ht B Cong a (ht B Cong b c) ∈ A := b_ht_mem h' hA ha (b_ht_mem h' hA hb hc)
  obtain ⟨d, hd⟩ := mid_ex h c (ht B Cong a (ht B Cong b c))
  have hdA : d ∈ A := b_mid_mem h' hA hc (by rw [hd]; exact hj)
  refine ⟨d, hdA, ?_⟩
  rcases b_linerigid h hA (f := fun x => ht B Cong d (ht B Cong a (ht B Cong b x)))
    (Mot.comp' h' (ht_mot h' d) (Mot.comp' h' (ht_mot h' a) (ht_mot h' b))) hc (by simp only [← hd, ht_ht h'])
    (fun x hx => b_ht_mem h' hA hdA (b_ht_mem h' hA ha (b_ht_mem h' hA hb hx))) with h1 | h1
  · exfalso
    have h2 : ∀ x ∈ A, ht B Cong a (ht B Cong b x) = ht B Cong d x := fun x hx => by
      rw [← ht_ht h' d (ht B Cong a (ht B Cong b x))]; exact congrArg _ (h1 x hx)
    have h3 : ht B Cong a b = b := by
      have h4 := ht_ht h' d b
      rw [← h2 b hb, ← h2 _ (b_ht_mem h' hA ha (b_ht_mem h' hA hb hb)), ht_self h'] at h4
      have h5 : ht B Cong b (ht B Cong a b) = ht B Cong a b := by rw [← ht_ht h' a (ht B Cong b _), h4]
      exact ht_fix h' h5
    have hab := ht_fix h' h3
    subst hab
    obtain ⟨z, hz, hzd⟩ := line_two h' hA d
    exact hzd (ht_fix h' (by rw [← h2 z hz, ht_ht h']))
  · intro x hx
    have := h1 (ht B Cong c x) (b_ht_mem h' hA hc hx)
    simp only [ht_ht h'] at this
    rw [← this, ht_ht h', this]
theorem b_trans (h : IsTarskiPlane B Cong) {A : Set X} (hA : IsLine B A) {r q x y : X} (hr : r ∈ A) (hq : q ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) :
    Cong x (ht B Cong r (ht B Cong q x)) y (ht B Cong r (ht B Cong q y)) := by
  have h' := h.toIsTarskiSpace
  obtain ⟨n, hn⟩ := mid_ex h x y
  have hnA : n ∈ A := b_mid_mem h' hA hx (by rw [hn]; exact hy)
  have hn' : ht B Cong n y = x := by rw [← hn, ht_ht h']
  obtain ⟨d, hd, h3⟩ := b_three_pt h hA hnA hr hq
  have h4 : ht B Cong d y = ht B Cong q (ht B Cong r x) := by
    apply mot_inj h' (ht_mot h' d)
    rw [ht_ht h', ← h3 _ (b_ht_mem h' hA hq (b_ht_mem h' hA hr hx)), ht_ht h', ht_ht h', hn]
  have h5 := (ht_mot h' n).cong y (ht B Cong r (ht B Cong q y))
  rw [h3 y hy, hn', h4] at h5
  have h6 := (Mot.comp' h' (ht_mot h' r) (ht_mot h' q)).cong x (ht B Cong q (ht B Cong r x))
  simp only [ht_ht h'] at h6
  exact cong_symm h' (cong_trans h' h5 (cong_right h' h6))

/-! a line does not meet all three sides of a triangle -/
theorem b_pasch3 (h : IsTarskiSpace B Cong) {A : Set X} (hA : IsLine B A) {x y z r s t : X} (hx : x ∉ A) (hz : z ∉ A)
    (hr : r ∈ A) (hs : s ∈ A) (ht : t ∈ A) (h1 : B x r y) (h2 : B y s z) (h3 : B x t z) : r = s := by
  obtain ⟨v, hv1, hv2⟩ := h.inner_pasch x z y r s h1 (bet_symm h h2)
  obtain ⟨w, hw1, hw2⟩ := h.inner_pasch r x z v t hv1 h3
  have hwA := b_bet_mem h hA ht hr hw2
  have h4 : B x w s := bet_t4 h (bet_symm h hw1) (bet_symm h hv2)
  have hws : w = s := by
    by_contra hws; exact hx ((line_bet h hA h4).2.1 hws hwA hs)
  subst hws
  have h5 : w = v := bet_antisymm h hv2 hw1
  subst h5
  by_contra hrs
  exact hz ((line_bet h hA hv1).1 hrs hr hs)

theorem b_footline (h : IsTarskiPlane B Cong) {l n : Set X} (hp : Perp B Cong l n) {x p : X} (hpn : p ∈ n) (_ : p ∈ l)
    (hx : ft B Cong l x = p) : x ∈ n := by
  obtain ⟨n', hn', hxn⟩ := perp_ex h hp.1 x
  obtain ⟨p', h1, h2⟩ := perp_meet h hn'
  have := ft_perp h hn' hxn h2 h1
  rw [hx] at this; subst this
  rw [perp_uniq h hp hn' hpn h2]; exact hxn

/-- the glide reflection `rf m ∘ ht q` moves every point across its axis -/
theorem b_glide (h : IsTarskiPlane B Cong) {m A : Set X} (hp : Perp B Cong m A) {q : X} (hq : q ∈ A) (x : X) :
    ∃ n ∈ A, ht B Cong n x = rf B Cong m (ht B Cong q x) := by
  have h' := h.toIsTarskiSpace
  have hA := hp.2.1
  by_cases hx : x ∈ A
  · obtain ⟨n, hn⟩ := mid_ex h x (rf B Cong m (ht B Cong q x))
    exact ⟨n, b_mid_mem h' hA hx (by rw [hn]; exact hp.2.2.2 _ (b_ht_mem h' hA hq hx)), hn⟩
  obtain ⟨p, hpm, hpA⟩ := perp_meet h hp
  have hf : Mot Cong (fun x => ht B Cong p (ht B Cong q x)) := Mot.comp' h' (ht_mot h' p) (ht_mot h' q)
  have hz : rf B Cong A (rf B Cong m (ht B Cong q x)) = ht B Cong p (ht B Cong q x) := perp_ht h (perp_symm h hp) hpA hpm _
  have hzA : ht B Cong p (ht B Cong q x) ∉ A := fun hh => hx (by
    have := b_ht_mem h' hA hq (b_ht_mem h' hA hpA hh); rwa [ht_ht h', ht_ht h'] at this)
  have hfoot : ht B Cong p (ht B Cong q (ft B Cong A x)) = ft B Cong A (ht B Cong p (ht B Cong q x)) := by
    have := ft_mot h hf hA x
    rwa [show (fun x => ht B Cong p (ht B Cong q x)) '' A = A by
      rw [← Set.image_image (ht B Cong p) (ht B Cong q), b_ht_img h' hA hq, b_ht_img h' hA hpA]] at this
  have hfx := (ft_spec h hA x).1
  have hfz := (ft_spec h hA (ht B Cong p (ht B Cong q x))).1
  obtain ⟨n, hn⟩ := mid_ex h (ft B Cong A x) (ft B Cong A (ht B Cong p (ht B Cong q x)))
  have hnA : n ∈ A := b_mid_mem h' hA hfx (by rw [hn]; exact hfz)
  refine ⟨n, hnA, ?_⟩
  obtain ⟨c, hc, hcz⟩ := perp_ex h hA (ht B Cong p (ht B Cong q x))
  obtain ⟨e, heA, hec⟩ := perp_meet h hc
  have he := ft_perp h hc hcz hec heA
  have hwc : ht B Cong n x ∈ c := by
    apply b_footline h hc hec heA
    have := ft_mot h (ht_mot h' n) hA x
    rw [b_ht_img h' hA hnA, hn, he] at this
    exact this.symm
  have hcong : Cong e (ht B Cong p (ht B Cong q x)) e (ht B Cong n x) := by
    have h1 := hf.cong (ft B Cong A x) x
    have h2 := (ht_mot h' n).cong (ft B Cong A x) x
    simp only [hfoot, he] at h1
    rw [hn, he] at h2
    exact cong_trans h' (cong_symm h' h1) h2
  by_cases hw : ht B Cong p (ht B Cong q x) = ht B Cong n x
  · exfalso
    have h1 := b_pasch3 h' hA hx hzA hq hpA hnA (ht_bet h' q x) (ht_bet h' p _) (by rw [hw]; exact ht_bet h' n x)
    subst h1
    rw [ht_ht h'] at hw
    exact hx (by rw [ht_fix h' hw.symm]; exact hnA)
  · have h1 := ht_of_col h' hc.2.1 hcz hwc hec hw hcong
    rw [← h1, ← he, (ft_spec h hA _).2, ← hz, rf_rf h hA]
theorem b_gl (h : IsTarskiPlane B Cong) {m m' : Set X} {q q' : X} (hm : IsLine B m) (hm' : IsLine B m')
    (hg : ∀ x, rf B Cong m (ht B Cong q x) = ht B Cong q' (rf B Cong m' x)) :
    Cong q (rf B Cong m q) q' (rf B Cong m' q') := by
  have h' := h.toIsTarskiSpace
  obtain ⟨A, hp, hq⟩ := perp_ex h hm q
  have hA := hp.2.1
  obtain ⟨n1, hn1, h1⟩ := b_glide h hp hq (rf B Cong m' q')
  obtain ⟨n2, hn2, h2⟩ := b_glide h hp hq q'
  rw [hg, rf_rf h hm', ht_self h'] at h1
  rw [hg] at h2
  have h3 := mot_ht h' (ht_mot h' q') n1 (rf B Cong m' q')
  rw [h1, ht_self h'] at h3
  have h4 : ht B Cong (ht B Cong q' n1) q' = ht B Cong n2 q' := by
    rw [h2]; nth_rewrite 2 [h3]; rw [ht_ht h']
  have hq' : q' ∈ A := b_mid_mem h' hA hn1 (by rw [ht_center h' h4]; exact hn2)
  obtain ⟨r, hrm, hrA⟩ := perp_meet h hp
  have h5 : ∀ x ∈ A, rf B Cong m x = ht B Cong r x := fun x hx => by
    rw [← perp_ht h hp hrm hrA, (rf_fix h hA x).2 hx]
  have h6 := b_trans h hA hrA hq hq hq'
  rw [← h5 _ (b_ht_mem h' hA hq hq), ← h5 _ (b_ht_mem h' hA hq hq'), hg q', ht_self h'] at h6
  exact cong_trans h' h6 (cong_symm h' (ht_cong h' q' _))

/-- sine operators commute -/
theorem b_comm (h : IsTarskiPlane B Cong) {k l l' : Set X} {o p y z : X} (hk : IsLine B k) (hl : IsLine B l) (hl' : IsLine B l')
    (hop : o ≠ p) (hok : o ∈ k) (hpk : p ∈ k) (hol : o ∈ l) (hol' : o ∈ l') (hy : y ∈ k) (hz : z ∈ k)
    (h1 : Cong o y p (ft B Cong l p)) (h2 : Cong o z p (ft B Cong l' p)) :
    Cong y (ft B Cong l' y) z (ft B Cong l z) := by
  have h' := h.toIsTarskiSpace
  apply b_half h
  rw [(ft_spec h hl' y).2, (ft_spec h hl z).2]
  obtain ⟨c, hc, hs⟩ := rf_swap h hop
  have hs' : rf B Cong c p = o := by rw [← hs, rf_rf h hc]
  have hoc : o ∉ c := fun ho => hop (by rw [← hs, (rf_fix h hc o).2 ho])
  have hck : Perp B Cong c k := perp_of_rf h hc hk hoc hok (by rw [hs]; exact hpk)
  have hl2 : IsLine B (rf B Cong c '' l') := mot_line h' (rf_mot h hc) hl'
  have hpl2 : p ∈ rf B Cong c '' l' := ⟨o, hol', hs⟩
  obtain ⟨n, hn, hpn⟩ := perp_ex h hl p
  obtain ⟨q, hql, hqn⟩ := perp_meet h hn
  have hq := ft_perp h hn hpn hqn hql
  obtain ⟨n', hn', hon'⟩ := perp_ex h hl2 o
  obtain ⟨q', hql', hqn'⟩ := perp_meet h hn'
  have hq' := ft_perp h hn' hon' hqn' hql'
  obtain ⟨m, hm, hpm, h3⟩ := b_three h hl2 hk hn.2.1 hpl2 hpk hpn
  obtain ⟨m', hm', hom', h4⟩ := b_three h hl hk hn'.2.1 hol hok hon'
  have hg : ∀ x, rf B Cong m (ht B Cong q x) = ht B Cong q' (rf B Cong m' x) := fun x => by
    rw [← h3, b_three_inv h hl hk hn'.2.1 hm' h4, ← perp_ht h (perp_symm h hn) hqn hql, ← perp_ht h hn' hql' hqn',
      rf_rf h hn.2.1, rf_rf h hn'.2.1]
  have h5 := b_gl h hm hm' hg
  have h6 : Cong y (rf B Cong l' y) q (rf B Cong m q) := by
    have e1 := (rf_mot h hc).cong y (rf B Cong l' y)
    rw [mot_rf h (rf_mot h hc) hl'] at e1
    have e2 : Cong p (rf B Cong c y) p q := by
      have := (rf_mot h hc).cong o y
      rw [hs] at this
      rw [← hq]
      exact cong_trans h' (cong_symm h' this) h1
    have e3 := b_rot h hl2 hk hpl2 hpk e2
    rw [(rf_fix h hk _).2 (hck.2.2.2 y hy)] at e3
    have e4 := h3 q
    rw [(rf_fix h hn.2.1 q).2 hqn] at e4
    rw [e4] at e3
    exact cong_trans h' e1 e3
  have h7 : Cong z (rf B Cong l z) q' (rf B Cong m' q') := by
    have e2 : Cong o z o q' := by
      have := (rf_mot h hc).cong p (ft B Cong l' p)
      rw [ft_mot h (rf_mot h hc) hl', hs', hq'] at this
      exact cong_trans h' h2 this
    have e3 := b_rot h hl hk hol hok e2
    rw [(rf_fix h hk _).2 hz] at e3
    have e4 := h4 q'
    rw [(rf_fix h hn'.2.1 q').2 hqn'] at e4
    rwa [e4] at e3
  exact cong_trans h' h6 (cong_trans h' h5 (cong_symm h' h7))

/-! monotonicity -/
theorem b_le_antisymm (h : IsTarskiPlane B Cong) {o x y e v w : X} (hox : o ≠ x) (h1 : B o x y) (h2 : B e v w)
    (h3 : Cong e v o y) (h4 : Cong e w o x) : x = y := by
  have h' := h.toIsTarskiSpace
  obtain ⟨t, ht1, ht2⟩ := h.segment_construction o y v w
  have h5 : Cong o t o x := cong_trans h' (cong_add h' ht1 h2 (cong_symm h' h3) ht2) h4
  have h6 : B o x t := bet_t4 h' h1 ht1
  have h7 : B (ht B Cong o x) o x := bet_symm h' (ht_bet h' o x)
  have h8 : ht B Cong o x ≠ o := fun e1 => hox (by
    have := ht_ht h' o x; rwa [e1, ht_self h'] at this)
  have h9 : t = x := ext_uniq h' h8 (bet_t6 h' h7 h6 hox) h7 h5
  subst h9
  exact (bet_antisymm h' (bet_symm h' h1) (bet_symm h' ht1)).symm
theorem b_seg (h : IsTarskiPlane B Cong) {n : Set X} (hn : IsLine B n) {f x y e v w : X} (hf : f ∈ n) (hx : x ∈ n) (hy : y ∈ n)
    (h2 : B e v w) (h3 : Cong e v f y) (h4 : Cong e w f x) : B x y (ht B Cong f x) := by
  have h' := h.toIsTarskiSpace
  obtain ⟨g, hg, h5, h6⟩ := b_motex h h4
  have h7 : B f (g v) x := by have := (mot_bet h' hg e v w).2 h2; rwa [h5, h6] at this
  have h8 : Cong f (g v) f y := by
    have := hg.cong e v; rw [h5] at this; exact cong_trans h' (cong_symm h' this) h3
  by_cases h9 : g v = y
  · rw [h9] at h7; exact bet_t4 h' (bet_symm h' h7) (ht_bet h' f x)
  · have h10 := ht_of_col h' hn (b_bet_mem h' hn hf hx h7) hy hf h9 h8
    have h11 := (mot_bet h' (ht_mot h' f) f (g v) x).2 h7
    rw [ht_self h', h10] at h11
    exact bet_symm h' (bet_t4 h' (bet_symm h' h11) (bet_symm h' (ht_bet h' f x)))
theorem b_mono (h : IsTarskiPlane B Cong) {l : Set X} {o x y e v w : X} (hl : IsLine B l) (hol : o ∈ l) (hx : x ∉ l)
    (hb : B o x y) (hxy : x ≠ y) (h2 : B e v w) (h3 : Cong e v (ft B Cong l y) y) (h4 : Cong e w (ft B Cong l x) x) : False := by
  have h' := h.toIsTarskiSpace
  have hox : o ≠ x := by rintro rfl; exact hx hol
  by_cases hF : ft B Cong l x = ft B Cong l y
  · obtain ⟨n, hn, hFn⟩ := perp_ex h hl (ft B Cong l x)
    have hFl := (ft_spec h hl x).1
    have hxn := b_footline h hn hFn hFl rfl
    have hyn := b_footline h hn hFn hFl hF.symm
    have hon := (line_bet h' hn.2.1 hb).2.1 hxy hxn hyn
    have hoF := b_meet h' hl hn.2.1 hn.2.2.1 hol hon hFl hFn
    rw [← hF, ← hoF] at h3
    rw [← hoF] at h4
    exact hxy (b_le_antisymm h hox hb h2 h3 h4)
  · obtain ⟨m, hm⟩ := mid_ex h (ft B Cong l x) (ft B Cong l y)
    have hFl := (ft_spec h hl x).1
    have hml : m ∈ l := b_mid_mem h' hl hFl (by rw [hm]; exact (ft_spec h hl y).1)
    obtain ⟨b, hlb, hmb⟩ := perp_ex h hl m
    have hbl := perp_symm h hlb
    have hbL := hlb.2.1
    have hFb : rf B Cong b (ft B Cong l x) = ft B Cong l y := by
      rw [← hm, ← perp_ht h hbl hmb hml, (rf_fix h hl _).2 hFl]
    have hfx' : ft B Cong l (rf B Cong b x) = ft B Cong l y := by
      have := ft_mot h (rf_mot h hbL) hl x
      rw [b_perp_img h hbl, hFb] at this
      exact this.symm
    have hxb : x ∉ b := fun hxb => hF (by rw [← hfx', (rf_fix h hbL x).2 hxb])
    obtain ⟨n', hn', hyn'⟩ := perp_ex h hl y
    obtain ⟨f, hfl, hfn⟩ := perp_meet h hn'
    have hf := ft_perp h hn' hyn' hfn hfl
    rw [hf] at hfx' h3 hFb
    have hx'n := b_footline h hn' hfn hfl hfx'
    have hseg : B (rf B Cong b x) y (ht B Cong m x) := by
      have := b_seg h hn'.2.1 hfn hx'n hyn' h2 h3 (cong_trans h' h4 (by
        have := (rf_mot h hbL).cong (ft B Cong l x) x; rwa [hFb] at this))
      rwa [← hfx', (ft_spec h hl _).2, perp_ht h hlb hml hmb] at this
    obtain ⟨hNb, hNx⟩ := ft_spec h hbL x
    generalize ft B Cong b x = N at hNb hNx
    have hN : ft B Cong b x = N := ft_uniq h hbL hNb hNx
    obtain ⟨s, hs1, hs2⟩ := h.inner_pasch x (ht B Cong m x) (rf B Cong b x) N y (by rw [← hNx]; exact ht_bet h' N x)
      (bet_symm h' hseg)
    obtain ⟨T, hT1, hT2⟩ := h.inner_pasch x N (ht B Cong m x) m s (ht_bet h' m x) hs1
    have hTb := b_bet_mem h' hbL hmb hNb hT1
    have hxTy : B x T y := bet_t4 h' (bet_symm h' hT2) (bet_symm h' hs2)
    have hoxT : B o x T := bet_t1 h' hb hxTy
    have hmo := ft_perp h hbl hol hml hmb
    obtain ⟨c, hc⟩ := mid_ex h N m
    have hcb : c ∈ b := b_mid_mem h' hbL hNb (by rw [hc]; exact hmb)
    obtain ⟨n1, hn1, hxn1⟩ := perp_ex h hbL x
    obtain ⟨N', hN'b, hN'n⟩ := perp_meet h hn1
    have := ft_perp h hn1 hxn1 hN'n hN'b
    rw [hN] at this; subst this
    have ho2 : ht B Cong c o ∈ n1 := by
      apply b_footline h hn1 hN'n hNb
      have := ft_mot h (ht_mot h' c) hbL o
      rw [b_ht_img h' hbL hcb, hmo, ← hc, ht_ht h'] at this
      exact this.symm
    obtain ⟨t, ht1, ht2⟩ := h.inner_pasch T (ht B Cong c o) o x c (bet_symm h' hoxT) (bet_symm h' (ht_bet h' c o))
    have htN := b_meet h' hbL hn1.2.1 hn1.2.2.1 (b_bet_mem h' hbL hcb hTb ht2) (b_bet_mem h' hn1.2.1 hxn1 ho2 ht1) hNb hN'n
    subst htN
    have hTN : T = t := by
      by_cases htc : t = c
      · subst htc
        rw [ht_self h'] at hc; subst hc
        exact (h.between_identity _ _ hT1).symm
      · have h5 : B t c m := by rw [← hc]; exact ht_bet h' c t
        exact (bet_antisymm h' (bet_symm h' hT1) (bet_t6 h' (bet_symm h' ht2) h5 htc)).symm
    subst hTN
    have hxT : x ≠ T := by rintro rfl; exact hxb hTb
    have hon1 := (line_bet h' hn1.2.1 hoxT).2.1 hxT hxn1 hN'n
    have h5 := ft_perp h hn1 hon1 hN'n hTb
    rw [hmo] at h5; subst h5
    exact hx (by rw [perp_uniq h hbl hn1 hml hN'n]; exact hxn1)

/-! assembly -/
/-- the angle between the line `op` and `l'` can be moved to the base ray -/
theorem b_transport (h : IsTarskiPlane B Cong) {Z O : X} (hZO : Z ≠ O) {l' : Set X} {o p : X} (hl' : IsLine B l')
    (ho : o ∈ l') (hp : p ∉ l') : ∃ l, IsLine B l ∧ O ∈ l ∧ Z ∉ l ∧ ∀ q x, Col B o p q → q ∉ l' → B Z O x → Cong O x o q →
      Cong x (ft B Cong l x) q (ft B Cong l' q) := by
  have h' := h.toIsTarskiSpace
  have hop : o ≠ p := by rintro rfl; exact hp ho
  obtain ⟨P, hP1, hP2⟩ := h.segment_construction Z O o p
  have hOP : O ≠ P := by rintro rfl; exact hop (cong_zero' h' hP2)
  obtain ⟨f, hf, hfo, hfp⟩ := b_motex h (cong_symm h' hP2)
  have hl : IsLine B (f '' l') := mot_line h' hf hl'
  have hOl : O ∈ f '' l' := ⟨o, ho, hfo⟩
  have hfn : ∀ q, q ∉ l' → f q ∉ f '' l' := by
    rintro q hq ⟨r, hr, e⟩; rw [mot_inj h' hf e] at hr; exact hq hr
  refine ⟨f '' l', hl, hOl, fun hZ => hfn p hp ?_, ?_⟩
  · rw [hfp]; exact (line_bet h' hl hP1).1 hZO hZ hOl
  · intro q x hc hq hx hxq
    obtain ⟨k, hk, hZk, hOk⟩ := line_ex h' hZO
    have hPk := (line_bet h' hk hP1).1 hZO hZk hOk
    have hxk := (line_bet h' hk hx).1 hZO hZk hOk
    have hqk : f q ∈ k := by
      have : Col B O P (f q) := by
        rw [← hfo, ← hfp]
        rcases hc with hc | hc | hc
        · exact Or.inl ((mot_bet h' hf _ _ _).2 hc)
        · exact Or.inr (Or.inl ((mot_bet h' hf _ _ _).2 hc))
        · exact Or.inr (Or.inr ((mot_bet h' hf _ _ _).2 hc))
      rw [line_eq h' hk hOP hOk hPk]; exact this
    have h1 : Cong O (f q) O x := by
      have := hf.cong o q; rw [hfo] at this
      exact cong_symm h' (cong_trans h' hxq this)
    have h2 := hf.cong q (ft B Cong l' q)
    rw [ft_mot h hf hl'] at h2
    by_cases he : f q = x
    · rw [he] at h2; exact cong_symm h' h2
    · have h3 := ht_of_col h' hk hqk hxk hOk he h1
      have h4 := (ht_mot h' O).cong (f q) (ft B Cong (f '' l') (f q))
      rw [ft_mot h (ht_mot h' O) hl, b_ht_img h' hl hOl, h3] at h4
      exact cong_symm h' (cong_trans h' h2 h4)

theorem lawG_ex (h : IsTarskiPlane B Cong) : ∃ (G : Type u) (_ : CommGroup G) (_ : LinearOrder G) (_ : IsOrderedMonoid G)
    (s : X → X → G), LawG B Cong G s := by
  classical
  have h' := h.toIsTarskiSpace
  obtain ⟨O, -⟩ := h.lower_dim
  obtain ⟨k, hk, hOk⟩ := b_exline h O
  obtain ⟨Z, hZk, hZO⟩ := line_two h' hk O
  let L := {x : X // B Z O x ∧ O ≠ x}
  have hLk : ∀ x : L, x.1 ∈ k := fun x => (line_bet h' hk x.2.1).1 hZO hZk hOk
  have hun : ∀ x y : L, Cong O x.1 O y.1 → x = y := fun x y e => Subtype.ext (ext_uniq h' hZO x.2.1 y.2.1 e)
  have hlen : ∀ a b : X, ∃ x : L, a ≠ b → Cong O x.1 a b := by
    intro a b
    by_cases hab : a = b
    · obtain ⟨x, hx1, hx2⟩ := h.segment_construction Z O Z O
      exact ⟨⟨x, hx1, by rintro rfl; exact hZO (cong_zero' h' hx2)⟩, fun e => absurd hab e⟩
    · obtain ⟨x, hx1, hx2⟩ := h.segment_construction Z O a b
      exact ⟨⟨x, hx1, by rintro rfl; exact hab (cong_zero' h' hx2)⟩, fun _ => hx2⟩
  choose len hlen using hlen
  letI : LinearOrder L :=
    { le := fun x y => B O x.1 y.1
      le_refl := fun x => bet_right h' _ _
      le_trans := fun x y z h1 h2 => bet_t4 h' h1 h2
      le_antisymm := fun x y h1 h2 => Subtype.ext (bet_antisymm h' (bet_symm h' h2) (bet_symm h' h1))
      le_total := fun x y => bet_conn2 h' hZO x.2.1 y.2.1
      toDecidableLE := Classical.decRel _ }
  haveI : Nonempty L := ⟨len Z O⟩
  have hle : ∀ x y : L, x ≤ y ↔ B O x.1 y.1 := fun _ _ => Iff.rfl
  let S : Set (L → L) := {f | ∃ l, IsLine B l ∧ O ∈ l ∧ Z ∉ l ∧ ∀ x : L, Cong O (f x).1 x.1 (ft B Cong l x.1)}
  have hoff : ∀ l, IsLine B l → O ∈ l → Z ∉ l → ∀ x : L, x.1 ∉ l := fun l hl hO hZ x hx =>
    hZ ((line_bet h' hl x.2.1).2.1 x.2.2 hO hx)
  have hS : ∀ l, IsLine B l → O ∈ l → Z ∉ l → ∃ f ∈ S, ∀ x : L, Cong O (f x).1 x.1 (ft B Cong l x.1) := by
    intro l hl hO hZ
    have : ∀ x : L, Cong O (len x.1 (ft B Cong l x.1)).1 x.1 (ft B Cong l x.1) := fun x =>
      hlen _ _ (fun e => hoff l hl hO hZ x (by rw [e]; exact (ft_spec h hl _).1))
    exact ⟨fun x => len x.1 (ft B Cong l x.1), ⟨l, hl, hO, hZ, this⟩, this⟩
  have hlaw : ∀ {l' : Set X} {o p : X}, IsLine B l' → o ∈ l' → p ∉ l' → ∃ f ∈ S, ∀ q, Col B o p q → q ∉ l' →
      f (len o q) = len q (ft B Cong l' q) := by
    intro l' o p hl' ho hp
    obtain ⟨l, hl, hO, hZ, h1⟩ := b_transport h hZO hl' ho hp
    obtain ⟨f, hf, h2⟩ := hS l hl hO hZ
    refine ⟨f, hf, fun q hq hql => hun _ _ ?_⟩
    have h3 := h1 q (len o q).1 hq hql (len o q).2.1 (hlen o q (by rintro rfl; exact hql ho))
    exact cong_trans h' (h2 _) (cong_trans h' h3 (cong_symm h' (hlen q _ (by
      intro e; apply hql; rw [e]; exact (ft_spec h hl' _).1))))
  have hcomm : ∀ f ∈ S, ∀ g ∈ S, ∀ a, f (g a) = g (f a) := by
    rintro f ⟨l, hl, hO, hZ, h1⟩ g ⟨l', hl', hO', hZ', h2⟩ a
    apply hun
    have := b_comm h hk hl hl' a.2.2 hOk (hLk a) hO hO' (hLk (f a)) (hLk (g a)) (h1 a) (h2 a)
    exact cong_trans h' (h1 _) (cong_trans h' (cong_symm h' this) (cong_symm h' (h2 _)))
  have hmono : ∀ f ∈ S, StrictMono f := by
    rintro f ⟨l, hl, hO, hZ, h1⟩ x y hxy
    by_contra hcon
    have h2 : B O (f y).1 (f x).1 := (hle _ _).1 (not_lt.1 hcon)
    exact b_mono h hl hO (hoff l hl hO hZ x) ((hle _ _).1 hxy.le) (fun e => hxy.ne (Subtype.ext e)) h2
      (cong_right h' (h1 y)) (cong_right h' (h1 x))
  have hdir : ∀ a b : L, ∃ f ∈ S, ∃ g ∈ S, f a = g b := by
    intro a b
    obtain ⟨j, hj, hOj⟩ := perp_ex h hk O
    obtain ⟨b1, hb1, hbO⟩ := line_two h' hj.2.1 O
    obtain ⟨b0, hb2, hb3⟩ := h.segment_construction b1 O O b.1
    have hb0 : b0 ∈ j := (line_bet h' hj.2.1 hb2).1 hbO hb1 hOj
    have hOb : O ≠ b0 := by rintro rfl; exact b.2.2 (cong_zero' h' hb3)
    have hbk : b0 ∉ k := fun hh => hOb (b_meet h' hk hj.2.1 hj.2.2.1 hOk hOj hh hb0)
    have haj : a.1 ∉ j := fun hh => a.2.2 (b_meet h' hk hj.2.1 hj.2.2.1 hOk hOj (hLk a) hh)
    obtain ⟨f, hf, h1⟩ := hlaw hk (hLk a) hbk
    obtain ⟨g, hg, h2⟩ := hlaw hj.2.1 hb0 haj
    have h3 := h1 b0 (Or.inl (bet_right h' _ _)) hbk
    have h4 := h2 a.1 (Or.inl (bet_right h' _ _)) haj
    rw [ft_perp h hj hb0 hOj hOk] at h3
    rw [ft_perp h (perp_symm h hj) (hLk a) hOk hOj] at h4
    have hab : a.1 ≠ b0 := fun e => hbk (by rw [← e]; exact hLk a)
    have h5 : len a.1 b0 = len b0 a.1 := hun _ _ (cong_trans h' (hlen _ _ hab)
      (cong_symm h' (cong_right h' (hlen _ _ hab.symm))))
    have h6 : len b0 O = b := hun _ _ (cong_trans h' (hlen _ _ hOb.symm) (cong_left h' hb3))
    have h7 : len a.1 O = a := hun _ _ (cong_right h' (hlen _ _ a.2.2.symm))
    rw [h6] at h3
    rw [h7] at h4
    refine ⟨f, hf, g, hg, ?_⟩
    rw [← h4, ← h3, h5]; exact hcomm f hf g hg _
  obtain ⟨G, i1, i2, i3, v, hv, h1, h2⟩ := b4_group S hcomm hmono hdir
  refine ⟨G, i1, i2, i3, fun a b => v (len a b), ?_, ?_, ?_, ?_⟩
  · intro a b c d hab hcd
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := hv.injective e
      exact cong_trans h' (cong_symm h' (hlen a b hab)) (by rw [this]; exact hlen c d hcd)
    · exact congrArg v (hun _ _ (cong_trans h' (hlen a b hab) (cong_trans h' e (cong_symm h' (hlen c d hcd)))))
  · intro a b c hab hbc hb
    have hac : a ≠ c := by rintro rfl; exact hab (h.between_identity _ _ hb)
    apply hv
    by_contra hcon
    have h3 : B O (len a c).1 (len a b).1 := (hle _ _).1 (not_lt.1 hcon)
    exact hbc (b_le_antisymm h hab hb h3 (hlen a c hac) (hlen a b hab))
  · intro l o p q hl ho hp hq hc
    obtain ⟨f, hf, h3⟩ := hlaw hl ho hp
    simp only [← h3 p (Or.inl (bet_right h' _ _)) hp, ← h3 q hc hq]
    exact h1 f hf _ _
  · intro t
    obtain ⟨a, b, e⟩ := h2 t
    refine ⟨O, a.1, O, b.1, a.2.2, b.2.2, ?_⟩
    have h7 : ∀ a : L, len O a.1 = a := fun a => hun _ _ (hlen _ _ a.2.2)
    simp only [h7]; exact e
end
end TP
namespace TP
section
universe u
variable {X : Type u} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop}

/-! ### Part C1: weighted points -/
/-- the weighted point `(n,r)` is the sum of `(l,p)` and `(m,q)`, `p ≠ q`, `l,m` positive (lever law) -/
def Sm (B : X → X → X → Prop) {G : Type u} [CommGroup G] (s : X → X → G) (l : G) (p : X) (m : G) (q : X) (n : G) (r : X) : Prop :=
  p ≠ q ∧ B p r q ∧ r ≠ p ∧ r ≠ q ∧ l * s p q = n * s r q ∧ m * s p q = n * s p r

theorem c1_m {G : Type u} [CommGroup G] {a b c d : G} (h1 : a = b) (h2 : c = d) : a * c = b * d := by
  rw [h1, h2]
theorem c1_c {G : Type u} [CommGroup G] {a b p q : G} (h1 : p = q) (h2 : a * q = b * p) : a = b := by
  subst h1; exact mul_right_cancel h2
theorem c1_off (h : IsTarskiSpace B Cong) {l m : Set X} (hl : IsLine B l) (hm : IsLine B m) (hne : l ≠ m) {p r : X}
    (pl : p ∈ l) (pm : p ∈ m) (rl : r ∈ l) (hrp : r ≠ p) : r ∉ m :=
  fun rm => hne (line_uniq h hl hm hrp rl pl rm pm)
theorem c1_mem (h : IsTarskiSpace B Cong) {l : Set X} (hl : IsLine B l) {a b c : X} (hne : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) (k : Col B a b c) : c ∈ l := by
  rw [line_eq h hl hne ha hb]; exact k

section
variable {G : Type u} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] {s : X → X → G}
theorem s_symm (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {a b : X} (hne : a ≠ b) : s a b = s b a :=
  (L.cong hne hne.symm).mpr (h.cong_pseudo_refl a b)

/-- Menelaus -/
theorem c1_men (L : LawG B Cong G s) {l : Set X} (hl : IsLine B l) {a b c d e f : X}
    (ha : a ∉ l) (hb : b ∉ l) (hc : c ∉ l) (hd : d ∈ l) (he : e ∈ l) (hf : f ∈ l)
    (h1 : Col B d a b) (h2 : Col B e b c) (h3 : Col B f c a) :
    s d a * s e b * s f c = s d b * s e c * s f a := by
  have e1 := L.ls hl hd ha hb h1
  have e2 := L.ls hl he hb hc h2
  have e3 := L.ls hl hf hc ha h3
  refine c1_c (c1_m (c1_m e1 e2) e3).symm ?_
  ac_rfl

/-- division of a segment in a ratio less than one -/
theorem c1_div (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {e q a b c d : X} (hne : e ≠ q) (hab : a ≠ b)
    (hcd : c ≠ d) (hlt : s a b < s c d) :
    ∃ x, B e x q ∧ x ≠ e ∧ x ≠ q ∧ s e x * s c d = s x q * s a b := by
  have H := h.toIsTarskiSpace
  obtain ⟨l, hl, el, ql⟩ := line_ex H hne
  obtain ⟨w, wl⟩ := exists_off h hl
  have hwe : w ≠ e := fun k => wl (k ▸ el)
  obtain ⟨m, hm, wm, em⟩ := line_ex H hwe
  have hml : l ≠ m := by rintro rfl; exact wl wm
  have qm : q ∉ m := c1_off H hl hm hml el em ql hne.symm
  obtain ⟨p, hp1, hp2⟩ := H.segment_construction w e a b
  have hpe : p ≠ e := by rintro rfl; exact hab (cong_zero' H hp2)
  have pm : p ∈ m := (line_bet H hm hp1).1 hwe wm em
  obtain ⟨p', hp3, hp4⟩ := H.segment_construction e p a b
  have hpp : p' ≠ p := by rintro rfl; exact hab (cong_zero' H hp4)
  obtain ⟨t, ht1, ht2⟩ := H.segment_construction p' p c d
  have hpt : p ≠ t := by rintro rfl; exact hcd (cong_zero' H ht2)
  have s1 : s p e = s a b := (L.cong hpe hab).mpr (cong_left H hp2)
  have s2 : s p t = s c d := (L.cong hpt hcd).mpr ht2
  have het : e ≠ t := by rintro rfl; rw [← s1, ← s2] at hlt; exact lt_irrefl _ hlt
  have hbet : B p e t := by
    rcases bet_conn2 H hpp (bet_symm H hp3) ht1 with k | k
    · exact k
    · have := L.mono hpt het.symm k
      rw [s1, s2] at this
      exact absurd this (lt_asymm hlt)
  have tm : t ∈ m := (line_bet H hm hbet).1 hpe pm em
  have htq : t ≠ q := by rintro rfl; exact qm tm
  obtain ⟨f, hf⟩ := mid_ex h t q
  have f1 := ht_bet H f t
  have f2 := ht_cong H f t
  rw [hf] at f1 f2
  have hft : f ≠ t := by rintro rfl; exact htq (by rw [← hf, ht_self H])
  have hfq : f ≠ q := by rintro rfl; exact htq (H.cong_identity _ _ _ f2).symm
  have fm : f ∉ m := fun k => qm ((line_bet H hm f1).1 hft.symm tm k)
  obtain ⟨x, x1, x2⟩ := H.inner_pasch p q t e f hbet (bet_symm H f1)
  have hpf : p ≠ f := by rintro rfl; exact fm pm
  obtain ⟨n, hn, pn, fn⟩ := line_ex H hpf
  have hmn : m ≠ n := by rintro rfl; exact fm fn
  have tn : t ∉ n := c1_off H hm hn hmn pm pn tm hpt.symm
  have en : e ∉ n := c1_off H hm hn hmn pm pn em hpe.symm
  have qn : q ∉ n := fun k => tn ((line_bet H hn f1).2.1 hfq fn k)
  have xn : x ∈ n := (line_bet H hn x2).2.2 hpf.symm fn pn
  have hxe : x ≠ e := by rintro rfl; exact en xn
  have hxq : x ≠ q := by rintro rfl; exact qn xn
  have M := c1_men L hn tn en qn pn xn fn (Or.inr (Or.inl (bet_symm H hbet)))
    (Or.inr (Or.inr (bet_symm H x1))) (Or.inr (Or.inr f1))
  have s3 : s f t = s f q := (L.cong hft hfq).mpr f2
  rw [s1, s2, s3, s_symm h L hxe] at M
  refine ⟨x, x1, hxe, hxq, c1_c M ?_⟩
  ac_rfl

theorem c1_div' (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {e q a b c d : X} (hne : e ≠ q) (hab : a ≠ b)
    (hcd : c ≠ d) : ∃ x, B e x q ∧ x ≠ e ∧ x ≠ q ∧ s e x * s c d = s x q * s a b := by
  have H := h.toIsTarskiSpace
  rcases lt_trichotomy (s a b) (s c d) with k | k | k
  · exact c1_div h L hne hab hcd k
  · obtain ⟨f, hf⟩ := mid_ex h e q
    have f1 := ht_bet H f e
    have f2 := ht_cong H f e
    rw [hf] at f1 f2
    have hfe : f ≠ e := by rintro rfl; exact hne (by rw [← hf, ht_self H])
    have hfq : f ≠ q := by rintro rfl; exact hne (H.cong_identity _ _ _ f2).symm
    refine ⟨f, f1, hfe, hfq, ?_⟩
    rw [k, s_symm h L hfe.symm, (L.cong hfe hfq).mpr f2]
  · obtain ⟨x, x1, x2, x3, x4⟩ := c1_div h L hne.symm hcd hab k
    refine ⟨x, bet_symm H x1, x3, x2, ?_⟩
    rw [s_symm h L x3.symm, s_symm h L x2, x4]

theorem sm_ex (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {p q : X} (hne : p ≠ q) (l m : G) : ∃ n r, Sm B s l p m q n r := by
  obtain ⟨a, b, c, d, hab, hcd, e⟩ := L.surj (m * l⁻¹)
  obtain ⟨x, x1, x2, x3, x4⟩ := c1_div' h L hne hab hcd
  refine ⟨l * s p q * (s x q)⁻¹, x, hne, x1, x2, x3, by rw [inv_mul_cancel_right], ?_⟩
  have e' : m * s c d = l * s a b := by rw [← e, ← mul_assoc, mul_comm l, inv_mul_cancel_right]
  have e'' : l * s p x = m * s x q := by
    refine c1_c (c1_m x4 e'.symm) ?_
    ac_rfl
  have e3 : l * s p q * (s x q)⁻¹ * s p x = (l * s p x) * s p q * (s x q)⁻¹ := by ac_rfl
  rw [e3, e'', mul_right_comm, mul_inv_cancel_right]

theorem c1_uniq (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {p q r r' : X} {l m n n' : G}
    (h1 : Sm B s l p m q n r) (h2 : Sm B s l p m q n' r') (hb : B p r r') : r = r' := by
  have H := h.toIsTarskiSpace
  obtain ⟨_, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨_, b1, b2, b3, b4, b5⟩ := h2
  by_contra hne
  have k1 := L.mono a2.symm hne hb
  have k2 := L.mono b3.symm (Ne.symm hne) (bet_symm H (bet_t3 H hb b1))
  rw [← s_symm h L a3, ← s_symm h L b3] at k2
  have k3 := a4.symm.trans b4
  have k4 := a5.symm.trans b5
  rcases le_or_gt n' n with k | k
  · exact absurd k3.symm (mul_lt_mul_of_le_of_lt k k2).ne
  · exact absurd k4 (mul_lt_mul_of_le_of_lt k.le k1).ne

theorem sm_uniq (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {p q r r' : X} {l m n n' : G}
    (h1 : Sm B s l p m q n r) (h2 : Sm B s l p m q n' r') : n = n' ∧ r = r' := by
  have H := h.toIsTarskiSpace
  have e : r = r' := by
    rcases bet_conn3 H h1.2.1 h2.2.1 with k | k
    · exact c1_uniq h L h1 h2 k
    · exact (c1_uniq h L h2 h1 k).symm
  subst e
  exact ⟨mul_right_cancel (h1.2.2.2.2.1.symm.trans h2.2.2.2.2.1), rfl⟩

theorem sm_comm (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {p q r : X} {l m n : G}
    (h1 : Sm B s l p m q n r) : Sm B s m q l p n r := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1
  refine ⟨a0.symm, bet_symm h.toIsTarskiSpace a1, a3, a2, ?_, ?_⟩
  · rw [← s_symm h L a0, s_symm h L a2, a5]
  · rw [← s_symm h L a0, ← s_symm h L a3, a4]

theorem sm_scale {p q r : X} {l m n : G} (h1 : Sm B s l p m q n r) (t : G) : Sm B s (t * l) p (t * m) q (t * n) r := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1
  exact ⟨a0, a1, a2, a3, by rw [mul_assoc, a4, mul_assoc], by rw [mul_assoc, a5, mul_assoc]⟩

theorem sm_mot (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {f : X → X} (hf : Mot Cong f) {p q r : X} {l m n : G}
    (h1 : Sm B s l p m q n r) : Sm B s l (f p) m (f q) n (f r) := by
  have H := h.toIsTarskiSpace
  have hi := mot_inj H hf
  have hs : ∀ {a b : X}, a ≠ b → s (f a) (f b) = s a b := fun {a b} k =>
    (L.cong (hi.ne k) k).mpr (cong_symm H (hf.cong a b))
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1
  refine ⟨hi.ne a0, (mot_bet H hf _ _ _).mpr a1, hi.ne a2, hi.ne a3, ?_, ?_⟩
  · rw [hs a0, hs a3, a4]
  · rw [hs a0, hs a2.symm, a5]

/-- coefficients of a point strictly inside a segment -/
theorem sm_coef (h : IsTarskiPlane B Cong) {p q r : X} (h1 : B p r q) (h2 : r ≠ p) (h3 : r ≠ q) (n : G) :
    ∃ l m, Sm B s l p m q n r := by
  have hne : p ≠ q := by rintro rfl; exact h2 (h.between_identity _ _ h1).symm
  exact ⟨n * s r q * (s p q)⁻¹, n * s p r * (s p q)⁻¹, hne, h1, h2, h3, inv_mul_cancel_right _ _, inv_mul_cancel_right _ _⟩

/-- associativity for non-collinear points: (a+b)+c = a+(b+c) (Menelaus and inner Pasch) -/
theorem sm_assoc (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {a b c x z g : X} {la lb lc lx lz lg : G}
    (hnc : ¬ Col B a b c) (h1 : Sm B s la a lb b lx x) (h2 : Sm B s lx x lc c lg g) (h3 : Sm B s lb b lc c lz z) :
    Sm B s la a lz z lg g := by
  have H := h.toIsTarskiSpace
  have h2' := h2
  obtain ⟨hab, hx, hxa, hxb, e1, e2⟩ := h1
  obtain ⟨hxc, hg, hgx, hgc, e3, e4⟩ := h2
  obtain ⟨hbc, hz, hzb, hzc, e5, e6⟩ := h3
  obtain ⟨AB, hAB, aAB, bAB⟩ := line_ex H hab
  obtain ⟨BC, hBC, bBC, cBC⟩ := line_ex H hbc
  have cAB : c ∉ AB := fun k => hnc (line_col H hAB aAB bAB k)
  have n1 : AB ≠ BC := by rintro rfl; exact cAB cBC
  have xAB : x ∈ AB := (line_bet H hAB hx).2.2 hab aAB bAB
  have zBC : z ∈ BC := (line_bet H hBC hz).2.2 hbc bBC cBC
  have aBC : a ∉ BC := c1_off H hAB hBC n1 bAB bBC aAB hab
  have xBC : x ∉ BC := c1_off H hAB hBC n1 bAB bBC xAB hxb
  have zAB : z ∉ AB := c1_off H hBC hAB n1.symm bBC bAB zBC hzb
  have haz : a ≠ z := by rintro rfl; exact zAB aAB
  obtain ⟨AZ, hAZ, aAZ, zAZ⟩ := line_ex H haz
  obtain ⟨XC, hXC, xXC, cXC⟩ := line_ex H hxc
  have n2 : AB ≠ AZ := by rintro rfl; exact zAB zAZ
  have n3 : BC ≠ AZ := by rintro rfl; exact aBC aAZ
  have n4 : AB ≠ XC := by rintro rfl; exact cAB cXC
  have n5 : BC ≠ XC := by rintro rfl; exact xBC xXC
  have xAZ : x ∉ AZ := c1_off H hAB hAZ n2 aAB aAZ xAB hxa
  have bAZ : b ∉ AZ := c1_off H hAB hAZ n2 aAB aAZ bAB hab.symm
  have cAZ : c ∉ AZ := c1_off H hBC hAZ n3 zBC zAZ cBC hzc.symm
  have aXC : a ∉ XC := c1_off H hAB hXC n4 xAB xXC aAB hxa.symm
  have bXC : b ∉ XC := c1_off H hAB hXC n4 xAB xXC bAB hxb.symm
  have zXC : z ∉ XC := c1_off H hBC hXC n5 cBC cXC zBC hzc
  have gXC : g ∈ XC := (line_bet H hXC hg).2.2 hxc xXC cXC
  have gBC : g ∉ BC := c1_off H hXC hBC n5.symm cXC cBC gXC hgc
  obtain ⟨g', g1, g2⟩ := H.inner_pasch a c b x z hx (bet_symm H hz)
  have gAZ' : g' ∈ AZ := (line_bet H hAZ g2).2.2 haz.symm zAZ aAZ
  have gXC' : g' ∈ XC := (line_bet H hXC g1).2.2 hxc xXC cXC
  have hgx' : g' ≠ x := by rintro rfl; exact xAZ gAZ'
  have hgc' : g' ≠ c := by rintro rfl; exact cAZ gAZ'
  have M1 := c1_men L hAZ xAZ bAZ cAZ aAZ zAZ gAZ' (line_col H hAB aAB xAB bAB)
    (line_col H hBC zBC bBC cBC) (line_col H hXC gXC' cXC xXC)
  rw [s_symm h L hzb, s_symm h L hgx'] at M1
  have k1 : lc * s g' c = lx * s x g' := by
    refine c1_c (c1_m (c1_m (c1_m M1 e2) e6) e5.symm) ?_
    ac_rfl
  have S : Sm B s lx x lc c (lx * s x c * (s g' c)⁻¹) g' := by
    refine ⟨hxc, g1, hgx', hgc', by rw [inv_mul_cancel_right], ?_⟩
    have e3 : lx * s x c * (s g' c)⁻¹ * s x g' = (lx * s x g') * s x c * (s g' c)⁻¹ := by ac_rfl
    rw [e3, ← k1, mul_right_comm, mul_inv_cancel_right]
  obtain ⟨-, rfl⟩ := sm_uniq h L h2' S
  have hga : g ≠ a := by rintro rfl; exact aXC gXC
  have hgz : g ≠ z := by rintro rfl; exact zXC gXC
  have M2 := c1_men L hXC aXC zXC bXC gXC cXC xXC (line_col H hAZ gAZ' aAZ zAZ)
    (line_col H hBC cBC zBC bBC) (line_col H hAB xAB bAB aAB)
  have M3 := c1_men L hBC gBC xBC aBC cBC bBC zBC (line_col H hXC cXC gXC xXC)
    (line_col H hAB bAB xAB aAB) (line_col H hAZ zAZ aAZ gAZ')
  rw [s_symm h L hga, s_symm h L hzc.symm, s_symm h L hbc.symm, s_symm h L hxa] at M2
  rw [s_symm h L hgc.symm, s_symm h L hxb.symm, s_symm h L haz.symm, s_symm h L hxc.symm, s_symm h L hab.symm,
    s_symm h L hgz.symm] at M3
  have G1 : la * s a z = lg * s g z := by
    refine c1_c (c1_m (c1_m M3 e1) e3) ?_
    ac_rfl
  refine ⟨haz, bet_symm H g2, hga, hgz, G1, ?_⟩
  refine c1_c (c1_m (c1_m (c1_m (c1_m G1 M2.symm) e1.symm) e2) e5.symm) ?_
  ac_rfl

theorem sm_cancel (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {a b b' x : X} {la lb lb' lx : G}
    (h1 : Sm B s la a lb b lx x) (h2 : Sm B s la a lb' b' lx x) : lb = lb' ∧ b = b' := by
  have H := h.toIsTarskiSpace
  obtain ⟨AB, hAB, aAB, bAB⟩ := line_ex H h1.1
  have xAB : x ∈ AB := (line_bet H hAB h1.2.1).2.2 h1.1 aAB bAB
  have bAB' : b' ∈ AB := (line_bet H hAB h2.2.1).1 h1.2.2.1.symm aAB xAB
  obtain ⟨d, dAB⟩ := exists_off h hAB
  have had : a ≠ d := by rintro rfl; exact dAB aAB
  have hxd : x ≠ d := by rintro rfl; exact dAB xAB
  obtain ⟨ly, y, hy⟩ := sm_ex h L had la la
  obtain ⟨lg, g, hg⟩ := sm_ex h L hxd lx la
  have A1 := sm_assoc h L (fun k => dAB (c1_mem H hAB h1.1.symm bAB aAB k)) (sm_comm h L h1) hg hy
  have A2 := sm_assoc h L (fun k => dAB (c1_mem H hAB h2.1.symm bAB' aAB k)) (sm_comm h L h2) hg hy
  have e : b = b' := by
    by_contra hne
    obtain ⟨AD, hAD, aAD, dAD⟩ := line_ex H had
    have n1 : AD ≠ AB := by rintro rfl; exact dAB dAD
    have yAD : y ∈ AD := (line_bet H hAD hy.2.1).2.2 had aAD dAD
    have yAB : y ∉ AB := c1_off H hAD hAB n1 aAD aAB yAD hy.2.2.1
    have hgy : g ≠ y := A1.2.2.2.1
    obtain ⟨M, hM, gM, yM⟩ := line_ex H hgy
    have bM := (line_bet H hM A1.2.1).2.1 hgy gM yM
    have bM' := (line_bet H hM A2.2.1).2.1 hgy gM yM
    exact yAB (line_uniq H hM hAB hne bM bM' bAB bAB' ▸ yM)
  subst e
  exact ⟨mul_right_cancel (h1.2.2.2.2.2.trans h2.2.2.2.2.2.symm), rfl⟩
end
end
end TP
namespace TP
section
universe u
variable {X : Type u} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop}

/-! ### Part C2: the ordered field -/
structure LawK (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : X → X → K) : Prop where
  pos : ∀ {a b : X}, a ≠ b → 0 < s a b
  self : ∀ a : X, s a a = 0
  cong : ∀ {a b c d : X}, s a b = s c d ↔ Cong a b c d
  ls : ∀ {l : Set X} {o p q : X}, IsLine B l → o ∈ l → Col B o p q →
    s p (ft B Cong l p) * s o q = s q (ft B Cong l q) * s o p
  /-- Ptolemy for four points in order on a line -/
  ptol : ∀ {w x y z : X}, B w x y → B w y z → s w y * s x z = s w x * s y z + s w z * s x y
  surj : ∀ t : K, 0 < t → ∃ a b c d, a ≠ b ∧ c ≠ d ∧ t * s c d = s a b
  divide : ∀ {p q : X} {l m : K}, p ≠ q → 0 < l → 0 < m → ∃ n, B p n q ∧ n ≠ p ∧ n ≠ q ∧ l * s p n = m * s n q

/-! #### (ii) a commutative group with a second addition is the positive cone of an ordered field -/

/-- adjoin a zero -/
theorem c2_semi {G : Type u} [CommGroup G] (op : G → G → G) (hc : ∀ a b, op a b = op b a)
    (ha : ∀ a b c, op (op a b) c = op a (op b c)) (hd : ∀ t a b, t * op a b = op (t * a) (t * b)) :
    ∃ (_ : CommSemiring (Option G)), (∀ a b : G, (some a * some b : Option G) = some (a * b)) ∧
      (∀ a b : G, (some a + some b : Option G) = some (op a b)) ∧ (0 : Option G) = none ∧ (1 : Option G) = some 1 := by
  let ad : Option G → Option G → Option G := fun x y => match x, y with
    | none, y => y
    | some a, none => some a
    | some a, some b => some (op a b)
  let mu : Option G → Option G → Option G := fun x y => match x, y with
    | some a, some b => some (a * b)
    | none, _ => none
    | some _, none => none
  have hd' : ∀ a b c, op a b * c = op (a * c) (b * c) := fun a b c => by
    rw [mul_comm, hd, mul_comm c a, mul_comm c b]
  refine ⟨{ add := ad, zero := none, mul := mu, one := some 1, nsmul := @nsmulRec _ ⟨none⟩ ⟨ad⟩,
            add_assoc := ?pa, zero_add := ?pb, add_zero := ?pc, add_comm := ?pd, left_distrib := ?pe, right_distrib := ?pf,
            zero_mul := ?pg, mul_zero := ?pi, mul_assoc := ?pj, one_mul := ?pk, mul_one := ?pl, mul_comm := ?pm },
          fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  case pa => rintro (_ | a) (_ | b) (_ | c) <;> first | rfl | exact congrArg some (ha _ _ _)
  case pb => rintro (_ | a) <;> rfl
  case pc => rintro (_ | a) <;> rfl
  case pd => rintro (_ | a) (_ | b) <;> first | rfl | exact congrArg some (hc _ _)
  case pe => rintro (_ | a) (_ | b) (_ | c) <;> first | rfl | exact congrArg some (hd _ _ _)
  case pf => rintro (_ | a) (_ | b) (_ | c) <;> first | rfl | exact congrArg some (hd' _ _ _)
  case pg => rintro (_ | a) <;> rfl
  case pi => rintro (_ | a) <;> rfl
  case pj => rintro (_ | a) (_ | b) (_ | c) <;> first | rfl | exact congrArg some (mul_assoc _ _ _)
  case pk => rintro (_ | a) <;> first | rfl | exact congrArg some (one_mul _)
  case pl => rintro (_ | a) <;> first | rfl | exact congrArg some (mul_one _)
  case pm => rintro (_ | a) (_ | b) <;> first | rfl | exact congrArg some (mul_comm _ _)

/-- the ring of differences -/
theorem c2_groth (S : Type u) [CommSemiring S] (hcan : ∀ a b c : S, a + c = b + c → a = b) :
    ∃ (R : Type u) (_ : CommRing R) (i : S →+* R), Function.Injective i ∧ ∀ r, ∃ a b, r = i a - i b := by
  have hC : IsRightCancelAdd S := ⟨fun c a b h => hcan a b c h⟩
  let r : Setoid (S × S) := ⟨fun x y => x.1 + y.2 = y.1 + x.2, fun x => rfl, fun h => h.symm, by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ h1 h2
    simp only at h1 h2 ⊢
    apply hcan _ _ (c + d)
    linear_combination h1 + h2⟩
  let ad : Quotient r → Quotient r → Quotient r := Quotient.map₂ (fun x y => (x.1 + y.1, x.2 + y.2)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 ⟨e, f⟩ ⟨g, k⟩ h2
    change a + d = c + b at h1; change e + k = g + f at h2
    change a + e + (d + k) = c + g + (b + f)
    linear_combination h1 + h2)
  let mu : Quotient r → Quotient r → Quotient r := Quotient.map₂ (fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 ⟨e, f⟩ ⟨g, k⟩ h2
    change a + d = c + b at h1; change e + k = g + f at h2
    change a * e + b * f + (c * k + d * g) = c * g + d * k + (a * f + b * e)
    apply hcan _ _ (d * e + c * f)
    linear_combination e * h1 + f * h1.symm + c * h2 + d * h2.symm)
  let ne : Quotient r → Quotient r := Quotient.map (fun x => (x.2, x.1)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1
    change a + d = c + b at h1
    change b + c = d + a
    linear_combination h1.symm)
  let R : CommRing (Quotient r) :=
    { add := ad, zero := Quotient.mk r (0, 0), mul := mu, one := Quotient.mk r (1, 0), neg := ne
      nsmul := @nsmulRec _ ⟨Quotient.mk r (0, 0)⟩ ⟨ad⟩
      zsmul := @zsmulRec _ ⟨Quotient.mk r (0, 0)⟩ ⟨ad⟩ ⟨ne⟩ (@nsmulRec _ ⟨Quotient.mk r (0, 0)⟩ ⟨ad⟩)
      add_assoc := by
        rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; apply Quotient.sound
        change a + c + e + (b + (d + f)) = a + (c + e) + (b + d + f); ring
      zero_add := by
        rintro ⟨a, b⟩; apply Quotient.sound
        change 0 + a + b = a + (0 + b); ring
      add_zero := by
        rintro ⟨a, b⟩; apply Quotient.sound
        change a + 0 + b = a + (b + 0); ring
      add_comm := by
        rintro ⟨a, b⟩ ⟨c, d⟩; apply Quotient.sound
        change a + c + (d + b) = c + a + (b + d); ring
      left_distrib := by
        rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; apply Quotient.sound
        change a * (c + e) + b * (d + f) + (a * d + b * c + (a * f + b * e)) =
          a * c + b * d + (a * e + b * f) + (a * (d + f) + b * (c + e)); ring
      right_distrib := by
        rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; apply Quotient.sound
        change (a + c) * e + (b + d) * f + (a * f + b * e + (c * f + d * e)) =
          a * e + b * f + (c * e + d * f) + ((a + c) * f + (b + d) * e); ring
      zero_mul := by
        rintro ⟨a, b⟩; apply Quotient.sound
        change 0 * a + 0 * b + 0 = 0 + (0 * b + 0 * a); ring
      mul_zero := by
        rintro ⟨a, b⟩; apply Quotient.sound
        change a * 0 + b * 0 + 0 = 0 + (a * 0 + b * 0); ring
      mul_assoc := by
        rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩; apply Quotient.sound
        change (a * c + b * d) * e + (a * d + b * c) * f + (a * (c * f + d * e) + b * (c * e + d * f)) =
          a * (c * e + d * f) + b * (c * f + d * e) + ((a * c + b * d) * f + (a * d + b * c) * e); ring
      one_mul := by
        rintro ⟨a, b⟩; apply Quotient.sound
        change 1 * a + 0 * b + b = a + (1 * b + 0 * a); ring
      mul_one := by
        rintro ⟨a, b⟩; apply Quotient.sound
        change a * 1 + b * 0 + b = a + (a * 0 + b * 1); ring
      mul_comm := by
        rintro ⟨a, b⟩ ⟨c, d⟩; apply Quotient.sound
        change a * c + b * d + (c * b + d * a) = c * a + d * b + (a * d + b * c); ring
      neg_add_cancel := by
        rintro ⟨a, b⟩; apply Quotient.sound
        change b + a + 0 = 0 + (a + b); ring }
  · refine ⟨Quotient r, R, { toFun := fun a => Quotient.mk r (a, 0), map_one' := rfl, map_zero' := rfl, map_add' := ?_, map_mul' := ?_ }, ?_, ?_⟩
    · intro a b
      apply Quotient.sound
      change a * b + (a * 0 + 0 * b) = a * b + 0 * 0 + 0
      ring
    · intro a b
      apply Quotient.sound
      change a + b + (0 + 0) = a + b + 0
      ring
    · intro a b hab
      have h1 : a + 0 = b + 0 := Quotient.exact hab
      simpa using h1
    · rintro ⟨a, b⟩
      refine ⟨a, b, ?_⟩
      rw [sub_eq_add_neg]
      apply Quotient.sound
      change a + (0 + b) = a + 0 + b
      ring

/-- the order and the inverses -/
theorem c2_ord {S R : Type u} [CommSemiring S] [CommRing R] (i : S →+* R) (hi : Function.Injective i)
    (hs : ∀ r, (∃ s, r = i s) ∨ ∃ s, r = - i s) (h0 : ∀ a b : S, a + b = 0 → a = 0)
    (hinv : ∀ a : S, a ≠ 0 → ∃ b, a * b = 1) (h1 : (1 : S) ≠ 0) :
    ∃ (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R) (j : S → R), Function.Injective j ∧ j 0 = 0 ∧
      (∀ a b, j (a + b) = j a + j b) ∧ (∀ a b, j (a * b) = j a * j b) ∧ ∀ t, 0 ≤ t ↔ ∃ a, t = j a := by
  classical
  have hle : ∀ a b : S, i a = - i b → a = 0 := fun a b hab => h0 a b (hi (by rw [map_add, map_zero, hab]; ring))
  have hF : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1 := by
    intro a ha
    rcases hs a with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨y, hy⟩ := hinv x (by rintro rfl; exact ha (map_zero i))
      exact ⟨i y, by rw [← map_mul, hy, map_one]⟩
    · obtain ⟨y, hy⟩ := hinv x (by rintro rfl; exact ha (by rw [map_zero, neg_zero]))
      exact ⟨- i y, by rw [neg_mul_neg, ← map_mul, hy, map_one]⟩
  have hN : Nontrivial R := ⟨0, 1, fun h => h1 (hi (by rw [map_one, map_zero, h]))⟩
  let O : LinearOrder R :=
    { le := fun x y => ∃ a, y = x + i a
      le_refl := fun x => ⟨0, by rw [map_zero, add_zero]⟩
      le_trans := by
        rintro x y z ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by rw [map_add, add_assoc]⟩
      le_antisymm := by
        rintro x y ⟨a, rfl⟩ ⟨b, hb⟩
        have : a = 0 := hle a b (by linear_combination - hb)
        rw [this, map_zero, add_zero]
      le_total := by
        intro x y
        rcases hs (y - x) with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact Or.inl ⟨a, by rw [← ha]; ring⟩
        · exact Or.inr ⟨a, by linear_combination - ha⟩
      toDecidableLE := Classical.decRel _ }
  have hnn : ∀ t : R, 0 ≤ t ↔ ∃ a, t = i a := fun t => by
    change (∃ a, t = 0 + i a) ↔ _
    simp only [zero_add]
  have hA : IsOrderedAddMonoid R :=
    { add_le_add_left := by
        rintro x y ⟨a, rfl⟩ z
        exact ⟨a, by ring⟩ }
  have hZ : ZeroLEOneClass R := ⟨(hnn 1).2 ⟨1, (map_one i).symm⟩⟩
  have hO : IsStrictOrderedRing R := IsStrictOrderedRing.of_mul_pos (by
    intro x y hx hy
    obtain ⟨a, rfl⟩ := (hnn x).1 hx.le
    obtain ⟨b, rfl⟩ := (hnn y).1 hy.le
    refine lt_of_le_of_ne ((hnn _).2 ⟨a * b, (map_mul i a b).symm⟩) ?_
    intro h2
    obtain ⟨c, hc⟩ := hF _ hx.ne'
    exact hy.ne' (by linear_combination - i b * hc - c * h2))
  let F : Field R :=
    { (inferInstance : CommRing R) with
      inv := fun a => if ha : a = 0 then 0 else (hF a ha).choose
      exists_pair_ne := hN.exists_pair_ne
      mul_inv_cancel := fun a ha => by
        change a * (if ha : a = 0 then 0 else (hF a ha).choose) = 1
        rw [dif_neg ha]; exact (hF a ha).choose_spec
      inv_zero := dif_pos rfl
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  exact ⟨F, O, hO, i, hi, map_zero i, map_add i, map_mul i, hnn⟩

theorem c2_field {G : Type u} [CommGroup G] (op : G → G → G) (hc : ∀ a b, op a b = op b a)
    (ha : ∀ a b c, op (op a b) c = op a (op b c)) (hd : ∀ t a b, t * op a b = op (t * a) (t * b))
    (ht : ∀ a b, a = b ∨ (∃ f, op a f = b) ∨ ∃ f, op b f = a) (hne : ∀ a f, op a f ≠ a) :
    ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K) (i : G → K),
      Function.Injective i ∧ (∀ a, 0 < i a) ∧ (∀ a b, i (a * b) = i a * i b) ∧
      (∀ a b, i (op a b) = i a + i b) ∧ ∀ t, 0 < t → ∃ a, t = i a := by
  obtain ⟨S, hm, ho, hz, h1⟩ := c2_semi op hc ha hd
  have hne' : ∀ a f, op f a ≠ a := fun a f => by rw [hc]; exact hne a f
  have hcan : ∀ a b c : Option G, a + c = b + c → a = b := by
    rintro a b (_ | c) h
    · rwa [← hz, add_zero, add_zero] at h
    · rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · rw [← hz, zero_add, ho] at h
        exact absurd (Option.some.inj h).symm (hne' _ _)
      · rw [← hz, zero_add, ho] at h
        exact absurd (Option.some.inj h) (hne' _ _)
      · rw [ho, ho] at h
        have h := Option.some.inj h
        rcases ht a b with rfl | ⟨f, rfl⟩ | ⟨f, rfl⟩
        · rfl
        · rw [ha, hc f c, ← ha] at h
          exact absurd h.symm (hne _ _)
        · rw [ha, hc f c, ← ha] at h
          exact absurd h (hne _ _)
  obtain ⟨R, _, i, hi, hR⟩ := c2_groth (Option G) hcan
  obtain ⟨F, O, hO, j, hj, hj0, hja, hjm, hjp⟩ := c2_ord i hi (by
    intro r
    obtain ⟨a, b, rfl⟩ := hR r
    rcases a with _ | a <;> rcases b with _ | b
    · exact Or.inl ⟨0, by rw [sub_self, map_zero]⟩
    · exact Or.inr ⟨some b, by rw [← hz, map_zero, zero_sub]⟩
    · exact Or.inl ⟨some a, by rw [← hz, map_zero, sub_zero]⟩
    · rcases ht a b with rfl | ⟨f, rfl⟩ | ⟨f, rfl⟩
      · exact Or.inl ⟨0, by rw [sub_self, map_zero]⟩
      · exact Or.inr ⟨some f, by rw [← ho, map_add]; ring⟩
      · exact Or.inl ⟨some f, by rw [← ho, map_add]; ring⟩) (by
    rintro (_ | a) (_ | b) h
    · exact hz.symm
    · exact hz.symm
    · rwa [← hz, add_zero] at h
    · rw [ho, hz] at h; exact absurd h (by simp)) (by
    rintro (_ | a) h
    · exact absurd hz.symm h
    · exact ⟨some a⁻¹, by rw [hm, h1, mul_inv_cancel]⟩) (by rw [h1, hz]; simp)
  refine ⟨R, F, O, hO, fun a => j (some a), fun a b h => Option.some.inj (hj h), ?_, ?_, ?_, ?_⟩
  · intro a
    refine lt_of_le_of_ne ((hjp _).2 ⟨_, rfl⟩) ?_
    rw [← hj0]
    intro h
    have := hj h
    rw [hz] at this
    exact absurd this (by simp)
  · intro a b
    change j _ = j _ * j _
    rw [← hjm, hm]
  · intro a b
    change j _ = j _ + j _
    rw [← hja, ho]
  · intro t h
    obtain ⟨a, rfl⟩ := (hjp t).1 h.le
    rcases a with _ | a
    · rw [← hz, hj0] at h; exact absurd h (lt_irrefl _)
    · exact ⟨a, rfl⟩

/-! #### (i) the addition on `G` -/
theorem c2_rot {a b c : X} (h1 : Col B a b c) : Col B b c a := by
  rcases h1 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
theorem c2_swap (h : IsTarskiPlane B Cong) {a b c : X} (h1 : Col B a b c) : Col B b a c := by
  have hT := h.toIsTarskiSpace
  rcases h1 with h | h | h
  · exact Or.inr (Or.inr (bet_symm hT h))
  · exact Or.inr (Or.inl (bet_symm hT h))
  · exact Or.inl (bet_symm hT h)
theorem c2_ne (h : IsTarskiPlane B Cong) {a b c : X} (h1 : ¬ Col B a b c) : a ≠ b := by
  rintro rfl
  exact h1 (Or.inl (bet_left h.toIsTarskiSpace _ _))
/-- replacing `b` by a point `u ≠ a` of the segment `ab` -/
theorem c2_nc (h : IsTarskiPlane B Cong) {a b c u : X} (h1 : ¬ Col B a b c) (h2 : B a u b) (h3 : u ≠ a) : ¬ Col B a u c := by
  intro h4
  have hT := h.toIsTarskiSpace
  have hl : IsLine B (Line B a u) := line_isLine h3.symm
  exact h1 (line_col hT hl (left_mem hT a u)
    ((line_bet hT hl h2).1 h3.symm (left_mem hT a u) (right_mem hT a u)) h4)

section
variable {G : Type u} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] {s : X → X → G}

theorem c2_coef {p q r : X} {l l' m m' n : G} (h1 : Sm B s l p m q n r) (h2 : Sm B s l' p m' q n r) : l = l' ∧ m = m' := by
  obtain ⟨-, -, -, -, a1, a2⟩ := h1
  obtain ⟨-, -, -, -, b1, b2⟩ := h2
  exact ⟨mul_right_cancel (a1.trans b1.symm), mul_right_cancel (a2.trans b2.symm)⟩
/-- a+(b+c) = (a+b)+c -/
theorem c2_assoc' (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {a b c x z g : X} {la lb lc lx lz lg : G}
    (hnc : ¬ Col B a b c) (h1 : Sm B s la a lb b lx x) (h3 : Sm B s lb b lc c lz z) (h2 : Sm B s la a lz z lg g) :
    Sm B s lx x lc c lg g := by
  exact sm_comm h L (sm_assoc h L (fun h4 => hnc (c2_rot (c2_swap h (c2_rot (c2_rot h4)))))
    (sm_comm h L h3) (sm_comm h L h2) (sm_comm h L h1))

/-- `(a e₁ + b e₂) + c e₁ = x e₁ + b e₂` -/
def c2_Pl (B : X → X → X → Prop) (s : X → X → G) (e₁ e₂ : X) (b a c x : G) : Prop :=
  ∃ n r n' r', Sm B s a e₁ b e₂ n r ∧ Sm B s n r c e₁ n' r' ∧ Sm B s x e₁ b e₂ n' r'

theorem c2_pl_ex (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {e₁ e₂ : X} (hne : e₁ ≠ e₂) (b a c : G) :
    ∃ x, c2_Pl B s e₁ e₂ b a c x := by
  have hT := h.toIsTarskiSpace
  obtain ⟨n, r, h1⟩ := sm_ex h L hne a b
  obtain ⟨n', r', h2⟩ := sm_ex h L h1.2.2.1 n c
  have hb : B e₁ r' r := bet_symm hT h2.2.1
  have hr : r' ≠ e₂ := by
    rintro rfl
    exact h2.2.2.1 (bet_antisymm hT (bet_symm hT hb) (bet_symm hT h1.2.1)).symm
  obtain ⟨x, m, h3⟩ := sm_coef h (bet_t4 hT hb h1.2.1) h2.2.2.2.1 hr n'
  have hm : m = b := by
    apply mul_right_cancel (b := s e₁ e₂)
    rw [h3.2.2.2.2.2, h1.2.2.2.2.2, s_symm h L h1.2.2.1.symm, h2.2.2.2.2.1, s_symm h L h2.2.2.2.1]
  subst hm
  exact ⟨x, n, r, n', r', h1, h2, h3⟩
theorem c2_pl_uniq (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {e₁ e₂ : X} {b a c x y : G}
    (h1 : c2_Pl B s e₁ e₂ b a c x) (h2 : c2_Pl B s e₁ e₂ b a c y) : x = y := by
  obtain ⟨n, r, n', r', a1, a2, a3⟩ := h1
  obtain ⟨m, t, m', t', b1, b2, b3⟩ := h2
  obtain ⟨rfl, rfl⟩ := sm_uniq h L a1 b1
  obtain ⟨rfl, rfl⟩ := sm_uniq h L a2 b2
  exact (c2_coef a3 b3).1
theorem c2_pl_off (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {e₁ e₂ e₃ z : X} {b a c x d lz : G}
    (hnc : ¬ Col B e₁ e₂ e₃) (h1 : c2_Pl B s e₁ e₂ b a c x) (h2 : Sm B s b e₂ d e₃ lz z) : c2_Pl B s e₁ z lz a c x := by
  obtain ⟨n, r, n', r', a1, a2, a3⟩ := h1
  have hn1 : ¬ Col B e₁ r e₃ := c2_nc h hnc a1.2.1 a1.2.2.1
  have hn2 : ¬ Col B e₁ r' e₃ := c2_nc h hnc a3.2.1 a3.2.2.1
  have h31 : e₃ ≠ e₁ := c2_ne h (fun h4 => hn1 (c2_rot h4))
  obtain ⟨w, W, hW⟩ := sm_ex h L (c2_ne h (fun h4 => hn1 (c2_rot (c2_rot h4))) : r ≠ e₃) n d
  obtain ⟨w', W', hW'⟩ := sm_ex h L (c2_ne h (fun h4 => hn2 (c2_rot (c2_rot h4))) : r' ≠ e₃) n' d
  obtain ⟨k, t, hk⟩ := sm_ex h L h31 d c
  refine ⟨w, W, w', W', sm_assoc h L hnc a1 hW h2, ?_, sm_assoc h L hnc a3 hW' h2⟩
  have h4 : Sm B s n r k t w' W' := sm_assoc h L (fun h4 => hn1 (c2_swap h h4)) a2 hW' (sm_comm h L hk)
  exact c2_assoc' h L (fun h4 => hn1 (c2_rot (c2_rot h4))) hW hk h4
theorem c2_pl_indep (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {e₁ e₂ e₃ : X} {b a c x d y : G}
    (h2 : e₁ ≠ e₂) (h3 : e₁ ≠ e₃) (hx : c2_Pl B s e₁ e₂ b a c x) (hy : c2_Pl B s e₁ e₃ d a c y) : x = y := by
  have key : ∀ {e₂ e₃ : X} {b x d y : G}, ¬ Col B e₁ e₂ e₃ → c2_Pl B s e₁ e₂ b a c x → c2_Pl B s e₁ e₃ d a c y → x = y := by
    intro e₂ e₃ b x d y hnc hx hy
    obtain ⟨lz, z, hz⟩ := sm_ex h L (c2_ne h (fun h4 => hnc (c2_rot (c2_rot h4))) : e₂ ≠ e₃) b d
    exact c2_pl_uniq h L (c2_pl_off h L hnc hx hz)
      (c2_pl_off h L (fun h4 => hnc (c2_rot (c2_swap h h4))) hy (sm_comm h L hz))
  by_cases hc : Col B e₁ e₂ e₃
  · have hT := h.toIsTarskiSpace
    have hl : IsLine B (Line B e₁ e₂) := line_isLine h2
    obtain ⟨e₄, h4⟩ := exists_off h hl
    have h34 : ¬ Col B e₁ e₃ e₄ := by
      intro h5
      apply h4
      rw [line_eq hT hl h3 (left_mem hT _ _) hc]
      exact h5
    obtain ⟨v, hv⟩ := c2_pl_ex h L (c2_ne h (fun h5 => h4 (c2_rot (c2_rot (c2_swap h (c2_rot h5))))) : e₁ ≠ e₄) b a c
    exact (key h4 hx hv).trans (key h34 hy hv).symm
  · exact key hc hx hy
theorem c2_op_ex (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) :
    ∃ op : G → G → G, ∀ e₁ e₂ b a c, e₁ ≠ e₂ → c2_Pl B s e₁ e₂ b a c (op a c) := by
  obtain ⟨p, q, q', hpq⟩ := h.lower_dim
  have hne : p ≠ q := c2_ne h hpq
  choose op hop using fun a c => c2_pl_ex h L hne 1 a c
  refine ⟨op, fun e₁ e₂ b a c he => ?_⟩
  obtain ⟨x, hx⟩ := c2_pl_ex h L he b a c
  obtain ⟨m, hm⟩ := mid_ex h e₁ p
  have hf := ht_mot h.toIsTarskiSpace m
  obtain ⟨n, r, n', r', a1, a2, a3⟩ := hx
  have b1 := sm_mot h L hf a1
  have b2 := sm_mot h L hf a2
  have b3 := sm_mot h L hf a3
  rw [hm] at b1 b2 b3
  have := c2_pl_indep h L b1.1 hne ⟨_, _, _, _, b1, b2, b3⟩ (hop a c)
  rw [← this]
  exact ⟨n, r, n', r', a1, a2, a3⟩

theorem c2_sum (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {op : G → G → G}
    (H : ∀ e₁ e₂ b a c, e₁ ≠ e₂ → c2_Pl B s e₁ e₂ b a c (op a c)) {e₁ e₂ e₃ r t z g : X} {a b c d n k lz m : G}
    (hnc : ¬ Col B e₁ e₂ e₃) (hu : Sm B s a e₁ b e₂ n r) (hw : Sm B s c e₁ d e₃ k t) (hz : Sm B s b e₂ d e₃ lz z)
    (hg : Sm B s n r k t m g) : Sm B s (op a c) e₁ lz z m g := by
  obtain ⟨n₁, r₁, n', r', a1, a2, a3⟩ := H e₁ e₂ b a c (c2_ne h hnc)
  obtain ⟨rfl, rfl⟩ := sm_uniq h L hu a1
  have hn1 : ¬ Col B e₁ r e₃ := c2_nc h hnc hu.2.1 hu.2.2.1
  exact sm_assoc h L hnc a3 (c2_assoc' h L (fun h4 => hn1 (c2_swap h h4)) a2 hw hg) hz
omit [LinearOrder G] [IsOrderedMonoid G] in
/-- points strictly inside two sides are not collinear with the common vertex -/
theorem c2_nc2 (h : IsTarskiPlane B Cong) {e₁ e₂ e₃ r t : X} {a b c d n k : G} (hnc : ¬ Col B e₁ e₂ e₃)
    (hu : Sm B s a e₁ b e₂ n r) (hw : Sm B s c e₁ d e₃ k t) : ¬ Col B r t e₁ := by
  have hn1 : ¬ Col B e₁ r e₃ := c2_nc h hnc hu.2.1 hu.2.2.1
  have hn2 : ¬ Col B e₁ t r := c2_nc h (fun h4 => hn1 (c2_rot (c2_swap h h4))) hw.2.1 hw.2.2.1
  exact fun h4 => hn2 (c2_swap h (c2_rot h4))
theorem c2_op_comm (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {op : G → G → G}
    (H : ∀ e₁ e₂ b a c, e₁ ≠ e₂ → c2_Pl B s e₁ e₂ b a c (op a c)) (a c : G) : op a c = op c a := by
  obtain ⟨e₁, e₂, e₃, hnc⟩ := h.lower_dim
  have hnc' : ¬ Col B e₁ e₃ e₂ := fun h4 => hnc (c2_rot (c2_swap h h4))
  obtain ⟨n, r, hu⟩ := sm_ex h L (c2_ne h hnc) a 1
  obtain ⟨k, t, hw⟩ := sm_ex h L (c2_ne h hnc') c 1
  obtain ⟨lz, z, hz⟩ := sm_ex h L (c2_ne h (fun h4 => hnc (c2_rot (c2_rot h4))) : e₂ ≠ e₃) 1 1
  obtain ⟨m, g, hg⟩ := sm_ex h L (c2_ne h (c2_nc2 h hnc hu hw)) n k
  exact (c2_coef (c2_sum h L H hnc hu hw hz hg)
    (c2_sum h L H hnc' hw hu (sm_comm h L hz) (sm_comm h L hg))).1
theorem c2_op_assoc (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {op : G → G → G}
    (H : ∀ e₁ e₂ b a c, e₁ ≠ e₂ → c2_Pl B s e₁ e₂ b a c (op a c)) (a c f : G) : op (op a c) f = op a (op c f) := by
  obtain ⟨e₁, e₂, e₃, hnc⟩ := h.lower_dim
  have hnc' : ¬ Col B e₁ e₃ e₂ := fun h4 => hnc (c2_rot (c2_swap h h4))
  obtain ⟨n, r, hu⟩ := sm_ex h L (c2_ne h hnc) a 1
  obtain ⟨k, t, k', t', hw, hw2, hw3⟩ := H e₁ e₃ 1 c f (c2_ne h hnc')
  obtain ⟨lz, z, hz⟩ := sm_ex h L (c2_ne h (fun h4 => hnc (c2_rot (c2_rot h4))) : e₂ ≠ e₃) 1 1
  have hrt := c2_nc2 h hnc hu hw
  obtain ⟨m, g, hg⟩ := sm_ex h L (c2_ne h hrt) n k
  obtain ⟨m', g', hg'⟩ := sm_ex h L (c2_ne h (c2_nc2 h hnc hu hw3)) n k'
  have h1 := c2_sum h L H hnc hu hw hz hg
  have h2 := c2_sum h L H hnc hu hw3 hz hg'
  have h3 := c2_assoc' h L hrt hg hw2 hg'
  obtain ⟨m₁, g₁, m₂, g₂, b1, b2, b3⟩ := H e₁ z lz (op a c) f h1.1
  obtain ⟨rfl, rfl⟩ := sm_uniq h L h1 b1
  obtain ⟨rfl, rfl⟩ := sm_uniq h L h3 b2
  exact (c2_coef b3 h2).1
theorem c2_op_mul (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {op : G → G → G}
    (H : ∀ e₁ e₂ b a c, e₁ ≠ e₂ → c2_Pl B s e₁ e₂ b a c (op a c)) (t a c : G) : t * op a c = op (t * a) (t * c) := by
  obtain ⟨e₁, e₂, e₃, hnc⟩ := h.lower_dim
  have hne := c2_ne h hnc
  obtain ⟨n, r, n', r', a1, a2, a3⟩ := H e₁ e₂ 1 a c hne
  exact c2_pl_uniq h L ⟨_, _, _, _, sm_scale a1 t, sm_scale a2 t, sm_scale a3 t⟩ (H e₁ e₂ (t * 1) (t * a) (t * c) hne)
theorem c2_op_ne (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {op : G → G → G}
    (H : ∀ e₁ e₂ b a c, e₁ ≠ e₂ → c2_Pl B s e₁ e₂ b a c (op a c)) (a f : G) : op a f ≠ a := by
  obtain ⟨e₁, e₂, e₃, hnc⟩ := h.lower_dim
  obtain ⟨n, r, n', r', a1, a2, a3⟩ := H e₁ e₂ 1 a f (c2_ne h hnc)
  intro h1
  rw [h1] at a3
  exact a2.2.2.1 (sm_uniq h L a3 a1).2
theorem c2_op_tri (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {op : G → G → G}
    (H : ∀ e₁ e₂ b a c, e₁ ≠ e₂ → c2_Pl B s e₁ e₂ b a c (op a c)) (a c : G) :
    a = c ∨ (∃ f, op a f = c) ∨ ∃ f, op c f = a := by
  have hT := h.toIsTarskiSpace
  obtain ⟨e₁, e₂, e₃, hnc⟩ := h.lower_dim
  have hne := c2_ne h hnc
  have key : ∀ {a c n n' : G} {r r' : X}, Sm B s a e₁ 1 e₂ n r → Sm B s c e₁ 1 e₂ n' r' → r' ≠ r → B e₁ r' r →
      ∃ f, op a f = c := by
    intro a c n n' r r' a1 a2 hr hb
    obtain ⟨m, f, h3⟩ := sm_coef h (bet_symm hT hb) hr a2.2.2.1 n'
    have hm : m = n := by
      apply mul_right_cancel (b := s r e₁)
      rw [h3.2.2.2.2.1, s_symm h L a2.2.2.1, ← a2.2.2.2.2.2, a1.2.2.2.2.2, s_symm h L a1.2.2.1]
    subst hm
    exact ⟨f, c2_pl_uniq h L (H e₁ e₂ 1 a f hne) ⟨_, _, _, _, a1, h3, a2⟩⟩
  obtain ⟨n, r, a1⟩ := sm_ex h L hne a 1
  obtain ⟨n', r', a2⟩ := sm_ex h L hne c 1
  by_cases hr : r = r'
  · subst hr
    left
    have hn : n = n' := by
      apply mul_right_cancel (b := s e₁ r)
      rw [← a1.2.2.2.2.2, ← a2.2.2.2.2.2]
    subst hn
    exact (c2_coef a1 a2).1
  · right
    rcases bet_conn3 hT a1.2.1 a2.2.1 with hb | hb
    · exact Or.inr (key a2 a1 hr hb)
    · exact Or.inl (key a1 a2 (Ne.symm hr) hb)
/-- Ptolemy on a line, nondegenerate case -/
theorem c2_op_ptol (h : IsTarskiPlane B Cong) (L : LawG B Cong G s) {op : G → G → G}
    (H : ∀ e₁ e₂ b a c, e₁ ≠ e₂ → c2_Pl B s e₁ e₂ b a c (op a c)) {w x y z : X} (h1 : B w x y) (h2 : B w y z)
    (hwx : w ≠ x) (hxy : x ≠ y) (hyz : y ≠ z) : s w y * s x z = op (s w x * s y z) (s w z * s x y) := by
  have hT := h.toIsTarskiSpace
  have hwy : w ≠ y := by rintro rfl; exact hwx (h.between_identity _ _ h1)
  have hwz : w ≠ z := by rintro rfl; exact hwy (h.between_identity _ _ h2)
  have hxz : x ≠ z := by
    rintro rfl
    exact hxy (bet_antisymm hT (bet_symm hT h2) (bet_symm hT h1)).symm.symm
  have e := s_symm h L hwy
  have e1 := s_symm h L hwx
  have e2 := s_symm h L hxy
  have h3 : c2_Pl B s w z (s w x * s w y / s w z) (s w x * s y z / s w z) (s x y) (s w y * s x z / s w z) := by
    refine ⟨s w x, y, s w y, x, ⟨hwz, h2, hwy.symm, hyz, ?_, ?_⟩,
      ⟨hwy.symm, bet_symm hT h1, hxy, hwx.symm, ?_, ?_⟩, ⟨hwz, bet_t4 hT h1 h2, hwx.symm, hxz, ?_, ?_⟩⟩
    · rw [div_mul_cancel]
    · rw [div_mul_cancel]
    · rw [← e, ← e1, mul_comm]
    · rw [← e, ← e2, mul_comm]
    · rw [div_mul_cancel]
    · rw [div_mul_cancel, mul_comm]
  have h4 := c2_pl_uniq h L h3 (H w z _ _ _ hwz)
  have h5 := c2_op_mul h L H (s w z) (s w x * s y z / s w z) (s x y)
  rw [← h4, mul_div_cancel, mul_div_cancel] at h5
  exact h5
end

theorem lawK_ex (h : IsTarskiPlane B Cong) : ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
    (s : X → X → K), LawK B Cong K s := by
  classical
  have hT := h.toIsTarskiSpace
  obtain ⟨G, _, _, _, s, L⟩ := lawG_ex h
  obtain ⟨op, H⟩ := c2_op_ex h L
  obtain ⟨K, F, O, hO, i, hi, hp, hm, ha, hs⟩ := c2_field op (c2_op_comm h L H) (c2_op_assoc h L H) (c2_op_mul h L H)
    (c2_op_tri h L H) (c2_op_ne h L H)
  let S : X → X → K := fun a b => if a = b then 0 else i (s a b)
  have S0 : ∀ a, S a a = 0 := fun a => if_pos rfl
  have S1 : ∀ {a b}, a ≠ b → S a b = i (s a b) := fun hab => if_neg hab
  refine ⟨K, F, O, hO, S, ?_, S0, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [S1 hab]; exact hp _
  · intro a b c d
    by_cases hab : a = b <;> by_cases hcd : c = d
    · subst hab; subst hcd
      rw [S0, S0]; exact ⟨fun _ => cong_zero hT _ _, fun _ => rfl⟩
    · subst hab
      rw [S0, S1 hcd]
      exact ⟨fun h1 => absurd h1 (hp _).ne, fun h1 => absurd (cong_zero' hT h1) hcd⟩
    · subst hcd
      rw [S0, S1 hab]
      exact ⟨fun h1 => absurd h1 (hp _).ne', fun h1 => absurd (cong_zero' hT (cong_symm hT h1)) hab⟩
    · rw [S1 hab, S1 hcd, ← L.cong hab hcd]
      exact ⟨fun h1 => hi h1, fun h1 => congrArg i h1⟩
  · have key : ∀ {l : Set X} {o p q : X}, IsLine B l → o ∈ l → Col B o p q → p ∈ l →
        S p (ft B Cong l p) * S o q = S q (ft B Cong l q) * S o p := by
      intro l o p q hl ho hc hpl
      have hf : ∀ {p}, p ∈ l → ft B Cong l p = p := fun {p} hpl =>
        ft_uniq h hl hpl (by rw [ht_self hT, (rf_fix h hl p).2 hpl])
      rw [hf hpl, S0, zero_mul]
      by_cases hop : o = p
      · rw [hop, S0, mul_zero]
      · have hq : q ∈ l := by rw [line_eq hT hl hop ho hpl]; exact hc
        rw [hf hq, S0, zero_mul]
    intro l o p q hl ho hc
    by_cases hpl : p ∈ l
    · exact key hl ho hc hpl
    · by_cases hql : q ∈ l
      · exact (key hl ho (c2_rot (c2_swap h hc)) hql).symm
      · have n1 : ∀ {p}, p ∉ l → o ≠ p := fun {p} hp h1 => hp (h1 ▸ ho)
        have n2 : ∀ {p}, p ∉ l → p ≠ ft B Cong l p := fun {p} hp h1 => hp (by rw [h1]; exact (ft_spec h hl p).1)
        rw [S1 (n1 hpl), S1 (n1 hql), S1 (n2 hpl), S1 (n2 hql), ← hm, ← hm, L.ls hl ho hpl hql hc]
  · intro w x y z h1 h2
    by_cases hwx : w = x
    · subst hwx; rw [S0]; ring
    by_cases hxy : x = y
    · subst hxy; rw [S0]; ring
    by_cases hyz : y = z
    · subst hyz; rw [S0]; ring
    have hwy : w ≠ y := by rintro rfl; exact hwx (h.between_identity _ _ h1)
    have hwz : w ≠ z := by rintro rfl; exact hwy (h.between_identity _ _ h2)
    have hxz : x ≠ z := by
      rintro rfl
      exact hxy (bet_antisymm hT (bet_symm hT h1) (bet_symm hT h2)).symm
    rw [S1 hwy, S1 hxz, S1 hwx, S1 hyz, S1 hwz, S1 hxy, ← hm, ← hm, ← hm, ← ha,
      c2_op_ptol h L H h1 h2 hwx hxy hyz]
  · intro t ht
    obtain ⟨g, rfl⟩ := hs t ht
    obtain ⟨a, b, c, d, hab, hcd, h1⟩ := L.surj g
    exact ⟨a, b, c, d, hab, hcd, by rw [S1 hcd, S1 hab, ← hm, h1]⟩
  · intro p q l m hpq hl hmm
    obtain ⟨l, rfl⟩ := hs l hl
    obtain ⟨m, rfl⟩ := hs m hmm
    obtain ⟨n, r, h1, h2, h3, h4, h5, h6⟩ := sm_ex h L hpq l m
    refine ⟨r, h2, h3, h4, ?_⟩
    rw [S1 (Ne.symm h3), S1 h4, ← hm, ← hm]
    congr 1
    apply mul_right_cancel (b := n * s p q)
    calc l * s p r * (n * s p q) = (l * s p q) * (n * s p r) := by ac_rfl
      _ = (n * s r q) * (m * s p q) := by rw [h5, h6]
      _ = m * s r q * (n * s p q) := by ac_rfl
end
end TP
namespace TP
section
universe u
variable {X : Type u} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop}

/-! ### Part D: linear functions, signed distances, the invariant form -/

/-! Sides of a line -/
/-- `l` meets the segment `ab` -/
def d_Op (B : X → X → X → Prop) (l : Set X) (a b : X) : Prop := ∃ o ∈ l, B a o b
/-- `a`, `b` lie on one ray from `o` -/
def d_Ry (B : X → X → X → Prop) (o a b : X) : Prop := B o a b ∨ B o b a

theorem d_mid (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a b c : X} (ha : a ∈ l) (hc : c ∈ l)
    (h1 : B a b c) : b ∈ l := by
  by_cases hac : a = c
  · subst hac
    rw [← h.between_identity _ _ h1]; exact ha
  · exact (line_bet h.toIsTarskiSpace hl h1).2.2 hac ha hc

theorem d_op_symm (h : IsTarskiPlane B Cong) {l : Set X} {a b : X} (h1 : d_Op B l a b) : d_Op B l b a := by
  obtain ⟨o, ho, h2⟩ := h1
  exact ⟨o, ho, bet_symm h.toIsTarskiSpace h2⟩

theorem d_ry_trans (h : IsTarskiPlane B Cong) {o a b c : X} (hb : o ≠ b) (h1 : d_Ry B o a b) (h2 : d_Ry B o b c) :
    d_Ry B o a c := by
  have hS := h.toIsTarskiSpace
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (bet_t4 hS h1 h2)
  · exact bet_conn3 hS h1 h2
  · exact bet_conn hS hb h1 h2
  · exact Or.inr (bet_t4 hS h2 h1)

theorem d_ht_mem (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {N x : X} (hN : N ∈ l) (hx : x ∈ l) :
    ht B Cong N x ∈ l := by
  have hS := h.toIsTarskiSpace
  by_cases hxN : x = N
  · subst hxN; rw [ht_self hS]; exact hx
  · exact (line_bet hS hl (ht_bet hS N x)).1 hxN hx hN

theorem d_ht_off (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {N x : X} (hN : N ∈ l) (hx : x ∉ l) :
    ht B Cong N x ∉ l := by
  intro hh
  have h1 := d_ht_mem h hl hN hh
  rw [ht_ht h.toIsTarskiSpace] at h1
  exact hx h1

theorem d_ht_img (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {N : X} (hN : N ∈ l) :
    ht B Cong N '' l = l := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact d_ht_mem h hl hN hx
  · intro hy
    exact ⟨ht B Cong N y, d_ht_mem h hl hN hy, ht_ht h.toIsTarskiSpace _ _⟩

theorem d_ft_ht (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {N : X} (hN : N ∈ l) (a : X) :
    ft B Cong l (ht B Cong N a) = ht B Cong N (ft B Cong l a) := by
  have h1 := ft_mot h (ht_mot h.toIsTarskiSpace N) hl a
  rw [d_ht_img h hl hN] at h1
  exact h1.symm

theorem d_ft_line (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (p : X) :
    ∃ m, Perp B Cong l m ∧ p ∈ m ∧ ft B Cong l p ∈ m := by
  obtain ⟨m, hm, hp⟩ := perp_ex h hl p
  obtain ⟨z, hz, hz'⟩ := perp_meet h hm
  exact ⟨m, hm, hp, by rw [ft_perp h hm hp hz' hz]; exact hz'⟩

theorem d_foot_col (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {p q : X}
    (he : ft B Cong l p = ft B Cong l q) : d_Ry B (ft B Cong l q) p q ∨ B p (ft B Cong l q) q := by
  have hS := h.toIsTarskiSpace
  obtain ⟨m, hm, hp, hp'⟩ := d_ft_line h hl p
  obtain ⟨n, hn, hq, hq'⟩ := d_ft_line h hl q
  rw [he] at hp'
  have hmn := perp_uniq h hm hn hp' hq'
  rw [← hmn] at hq
  rcases line_col hS hm.2.1 hp' hp hq with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (bet_symm hS h1))
  · exact Or.inr (bet_symm hS h1)

theorem d_nosac (h : IsTarskiPlane B Cong) {l g : Set X} (hg : Perp B Cong l g) {a x : X} (ha : a ∉ l) (hx : x ∈ l)
    (h1 : B a x (rf B Cong g a)) : False := by
  have hS := h.toIsTarskiSpace
  by_cases hag : a ∈ g
  · rw [(rf_fix h hg.2.1 a).2 hag] at h1
    rw [← h.between_identity _ _ h1] at hx
    exact ha hx
  · have hne : a ≠ rf B Cong g a := fun hh => hag ((rf_fix h hg.2.1 a).1 hh.symm)
    obtain ⟨m, hm, h2, h3⟩ := line_ex hS hne
    have h4 := perp_of_rf h hg.2.1 hm hag h2 h3
    have h5 := perp_uniq h h4 (perp_symm h hg) (d_mid h hm h2 h3 h1) hx
    rw [h5] at h2
    exact ha h2

theorem d_g1 (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a c N : X} (ha : a ∉ l) (hc : c ∉ l) (hN : N ∈ l)
    (he : ft B Cong l (ht B Cong N a) = ft B Cong l c) (hop : d_Op B l a c) :
    d_Ry B (ft B Cong l c) (ht B Cong N a) c := by
  have hS := h.toIsTarskiSpace
  rcases d_foot_col h hl he with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨t, ht', hatc⟩ := hop
    obtain ⟨g, hg, hNg⟩ := perp_ex h hl N
    have hfc := (ft_spec h hl c).1
    have e1 : ht B Cong (ft B Cong l c) (ht B Cong N a) = rf B Cong g a := by
      rw [← he, (ft_spec h hl _).2, ← perp_ht h hg hN hNg a, rf_rf h hl]
    have b1 := ht_bet hS (ft B Cong l c) (ht B Cong N a)
    rw [e1] at b1
    have hne : ht B Cong N a ≠ ft B Cong l c := fun hh => d_ht_off h hl hN ha (by rw [hh]; exact hfc)
    rcases bet_conn2 hS hne b1 h1 with h2 | h2
    · obtain ⟨x, hx1, hx2⟩ := h.inner_pasch a (ft B Cong l c) c t (rf B Cong g a) hatc h2
      exact d_nosac h hg ha (d_mid h hl ht' hfc hx1) (bet_symm hS hx2)
    · have h3 := (mot_bet hS (rf_mot h hg.2.1) _ _ _).2 h2
      rw [rf_rf h hg.2.1] at h3
      obtain ⟨x, hx1, hx2⟩ := h.inner_pasch c (rf B Cong g (ft B Cong l c)) a t (rf B Cong g c) (bet_symm hS hatc) h3
      exact d_nosac h hg hc (d_mid h hl ht' ((perp_symm h hg).2.2.2 _ hfc) hx1) (bet_symm hS hx2)

theorem d_q1 (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a b r N : X} (hN : N ∈ l) (hr : r ∈ l)
    (h1 : d_Ry B r a b) : d_Op B l b (ht B Cong N a) := by
  have hS := h.toIsTarskiSpace
  rcases h1 with h1 | h1
  · have h2 := (mot_bet hS (ht_mot hS N) _ _ _).2 h1
    obtain ⟨x, hx1, hx2⟩ := h.inner_pasch _ _ _ _ _ h2 (ht_bet hS N b)
    exact ⟨x, d_mid h hl hN (d_ht_mem h hl hN hr) hx2, bet_symm hS hx1⟩
  · obtain ⟨x, hx1, hx2⟩ := h.inner_pasch _ _ _ _ _ h1 (bet_symm hS (ht_bet hS N a))
    exact ⟨x, d_mid h hl hN hr hx2, hx1⟩

theorem d_g2 (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a c o N : X} (hN : N ∈ l) (ho : o ∈ l)
    (h1 : d_Ry B o (ht B Cong N a) c) : d_Op B l a c := by
  have h2 := d_q1 h hl hN ho h1
  rw [ht_ht h.toIsTarskiSpace] at h2
  exact d_op_symm h h2

theorem d_feet (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) (a c : X) :
    ∃ N ∈ l, ft B Cong l (ht B Cong N a) = ft B Cong l c := by
  obtain ⟨N, hN⟩ := mid_ex h (ft B Cong l a) (ft B Cong l c)
  have h1 := ht_bet h.toIsTarskiSpace N (ft B Cong l a)
  rw [hN] at h1
  have hNl := d_mid h hl (ft_spec h hl a).1 (ft_spec h hl c).1 h1
  exact ⟨N, hNl, by rw [d_ft_ht h hl hNl, hN]⟩

/-- SST 9.5 -/
theorem d_side (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a b c r : X} (ha : a ∉ l) (hb : b ∉ l) (hc : c ∉ l)
    (hr : r ∈ l) (h1 : d_Ry B r a b) (hop : d_Op B l a c) : d_Op B l b c := by
  obtain ⟨N, hN, he⟩ := d_feet h hl a c
  have h2 := d_g1 h hl ha hc hN he hop
  have h3 := d_q1 h hl hN hr h1
  obtain ⟨N', hN', he'⟩ := d_feet h hl b (ht B Cong N a)
  have h4 := d_g1 h hl hb (d_ht_off h hl hN ha) hN' he' h3
  rw [he] at h4
  have hfc := (ft_spec h hl c).1
  exact d_g2 h hl hN' hfc (d_ry_trans h (fun hh => d_ht_off h hl hN ha (by rw [← hh]; exact hfc)) h4 h2)

/-- SST 9.8 -/
theorem d_os (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a b c d : X} (ha : a ∉ l) (hb : b ∉ l) (hc : c ∉ l)
    (hd : d ∉ l) (h1 : d_Op B l a d) (h2 : d_Op B l b d) (h3 : d_Op B l a c) : d_Op B l b c := by
  have hS := h.toIsTarskiSpace
  obtain ⟨x, hx, h1⟩ := h1
  obtain ⟨y, hy, h2⟩ := h2
  obtain ⟨z, hz1, hz2⟩ := h.inner_pasch _ _ _ _ _ h1 h2
  by_cases hz : z ∈ l
  · have e1 : x = z := by
      by_contra hne
      exact hb ((line_bet hS hl hz1).1 hne hx hz)
    have e2 : y = z := by
      by_contra hne
      exact ha ((line_bet hS hl hz2).1 hne hy hz)
    have e3 : y = x := by rw [e1, e2]
    subst e3
    exact d_side h hl ha hb hc hx
      (bet_conn2 hS (fun hh => hd (by rw [hh]; exact hx)) (bet_symm hS h1) (bet_symm hS h2)) h3
  · exact d_side h hl hz hb hc hx (Or.inl hz1) (d_side h hl ha hz hc hy (Or.inr hz2) h3)

theorem d_p1 (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a b c : X} (ha : a ∉ l) (hb : b ∉ l) (hc : c ∉ l)
    (h1 : d_Op B l a b) (h2 : d_Op B l b c) : ¬ d_Op B l a c := by
  intro h3
  obtain ⟨x, hx, h4⟩ := d_os h hl ha hc hc hb h1 (d_op_symm h h2) h3
  rw [← h.between_identity _ _ h4] at hx
  exact hc hx

theorem d_p2 (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {a b c : X} (ha : a ∉ l) (hb : b ∉ l) (hc : c ∉ l)
    (h1 : ¬ d_Op B l a b) (h3 : d_Op B l a c) : d_Op B l b c := by
  have hS := h.toIsTarskiSpace
  obtain ⟨N, hN, he⟩ := d_feet h hl a b
  have hfb := (ft_spec h hl b).1
  rcases d_foot_col h hl he with h2 | h2
  · exact absurd (d_g2 h hl hN hfb h2) h1
  · exact d_os h hl ha hb hc (d_ht_off h hl hN ha) ⟨N, hN, ht_bet hS N a⟩ ⟨_, hfb, bet_symm hS h2⟩ h3

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {s : X → X → K}
def Lin (B : X → X → X → Prop) (s : X → X → K) (f : X → K) : Prop :=
  ∀ p n q, B p n q → s p q * f n = s n q * f p + s p n * f q

theorem d_comm (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) (a b : X) : s a b = s b a :=
  L.cong.2 (h.cong_pseudo_refl a b)

theorem d_mot (L : LawK B Cong K s) {φ : X → X} (hφ : Mot Cong φ) (a b : X) : s (φ a) (φ b) = s a b :=
  (L.cong.2 (hφ.cong a b)).symm

theorem lin_comb {f g : X → K} (hf : Lin B s f) (hg : Lin B s g) (a b : K) : Lin B s (fun p => a * f p + b * g p) := by
  intro p n q hb
  have h1 := hf p n q hb
  have h2 := hg p n q hb
  show s p q * (a * f n + b * g n) = s n q * (a * f p + b * g p) + s p n * (a * f q + b * g q)
  linear_combination a * h1 + b * h2

theorem lin_mot (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {f : X → K} (hf : Lin B s f) {φ : X → X} (hφ : Mot Cong φ) :
    Lin B s (fun p => f (φ p)) := by
  intro p n q hb
  have h1 := hf _ _ _ ((mot_bet h.toIsTarskiSpace hφ p n q).2 hb)
  rw [d_mot L hφ, d_mot L hφ, d_mot L hφ] at h1
  exact h1

theorem d_line0 (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {f : X → K} (hf : Lin B s f) {l : Set X} (hl : IsLine B l)
    {a b p : X} (ha : a ∈ l) (hb : b ∈ l) (hp : p ∈ l) (hab : a ≠ b) (fa : f a = 0) (fb : f b = 0) : f p = 0 := by
  have h0 := ne_of_gt (L.pos hab)
  rcases line_col h.toIsTarskiSpace hl ha hb hp with h1 | h1 | h1
  · have h2 := hf _ _ _ h1
    rw [fa, fb] at h2
    have h3 : s a b * f p = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 h3).resolve_left h0
  · have h2 := hf _ _ _ h1
    rw [fa, fb, d_comm h L b a] at h2
    have h3 : s a b * f p = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h3).resolve_left h0
  · have h2 := hf _ _ _ h1
    rw [fa, fb] at h2
    have h3 : s a b * f p = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 h3).resolve_left h0

/-- a linear function vanishing at three non-collinear points is zero -/
theorem lin_zero (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {f : X → K} (hf : Lin B s f) {l : Set X} (hl : IsLine B l)
    {a b c : X} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∉ l) (hab : a ≠ b) (fa : f a = 0) (fb : f b = 0) (fc : f c = 0) (p : X) : f p = 0 := by
  have hS := h.toIsTarskiSpace
  have key : ∀ c, c ∉ l → f c = 0 → d_Op B l p c → f p = 0 := by
    intro c hc fc hop
    obtain ⟨o, ho, h1⟩ := hop
    have fo := d_line0 h L hf hl ha hb ho hab fa fb
    have hne : o ≠ c := fun hh => hc (by rw [← hh]; exact ho)
    obtain ⟨m, hm, h2, h3⟩ := line_ex hS hne
    exact d_line0 h L hf hm h2 h3 ((line_bet hS hm h1).2.1 hne h2 h3) hne fo fc
  by_cases hp : p ∈ l
  · exact d_line0 h L hf hl ha hb hp hab fa fb
  by_cases hop : d_Op B l p c
  · exact key c hc fc hop
  have hc' := d_ht_off h hl ha hc
  have hac : a ≠ c := fun hh => hc (by rw [← hh]; exact ha)
  refine key _ hc' ?_ (d_p2 h hl hc hp hc' (fun hh => hop (d_op_symm h hh)) ⟨a, ha, ht_bet hS a c⟩)
  obtain ⟨m, hm, h2, h3⟩ := line_ex hS hac
  exact d_line0 h L hf hm h2 h3 (d_ht_mem h hm h2 h3) hac fa fc

/-! signed distance -/
open Classical in
noncomputable def d_sg (B : X → X → X → Prop) (K : Type u) [Field K] (l : Set X) (r p : X) : K :=
  if d_Op B l p r then -1 else 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem d_sg1 (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {p q r : X} (hp : p ∉ l) (hq : q ∉ l) (hr : r ∉ l)
    (h1 : d_Op B l p q) : d_sg B K l r p = - d_sg B K l r q := by
  unfold d_sg
  by_cases h2 : d_Op B l p r
  · have h3 : ¬ d_Op B l q r := d_p1 h hl hq hp hr (d_op_symm h h1) h2
    rw [if_pos h2, if_neg h3]
  · have h3 : d_Op B l q r := d_op_symm h (d_p2 h hl hp hr hq h2 h1)
    rw [if_neg h2, if_pos h3, neg_neg]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem d_sg2 (h : IsTarskiPlane B Cong) {l : Set X} (hl : IsLine B l) {p q r : X} (hp : p ∉ l) (hq : q ∉ l) (hr : r ∉ l)
    (h1 : ¬ d_Op B l p q) : d_sg B K l r p = d_sg B K l r q := by
  unfold d_sg
  by_cases h2 : d_Op B l p r
  · rw [if_pos h2, if_pos (d_p2 h hl hp hq hr h1 h2)]
  · rw [if_neg h2, if_neg (fun h3 => h2 (d_p2 h hl hq hp hr (fun hh => h1 (d_op_symm h hh)) h3))]

theorem d_zero (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {l : Set X} (hl : IsLine B l) {p : X} (hp : p ∈ l) :
    s p (ft B Cong l p) = 0 := by
  have h1 : ft B Cong l p = p := ft_uniq h hl hp (by rw [ht_self h.toIsTarskiSpace, (rf_fix h hl p).2 hp])
  rw [h1, L.self]

theorem d_npos (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {l : Set X} (hl : IsLine B l) {p : X} (hp : p ∉ l) :
    0 < s p (ft B Cong l p) :=
  L.pos (fun hh => hp (by rw [hh]; exact (ft_spec h hl p).1))

theorem d_same (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {l : Set X} (hl : IsLine B l) {r o x y : X} (hr : r ∉ l)
    (ho : o ∈ l) (h1 : B o x y) :
    d_sg B K l r x * s x (ft B Cong l x) = d_sg B K l r y * s x (ft B Cong l x) := by
  have hS := h.toIsTarskiSpace
  by_cases hx : x ∈ l
  · rw [d_zero h L hl hx, mul_zero, mul_zero]
  · have hy : y ∉ l := fun hy => hx (d_mid h hl ho hy h1)
    rw [d_sg2 h hl hx hy hr]
    rintro ⟨z, hz, h2⟩
    exact hx (d_mid h hl ho hz (bet_t1 hS h1 h2))

theorem d_opp (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {l : Set X} (hl : IsLine B l) {r o x y : X} (hr : r ∉ l)
    (ho : o ∈ l) (hy : y ∉ l) (h1 : B x o y) :
    d_sg B K l r x * s x (ft B Cong l x) = - d_sg B K l r y * s x (ft B Cong l x) := by
  by_cases hx : x ∈ l
  · rw [d_zero h L hl hx, mul_zero, mul_zero]
  · rw [d_sg1 h hl hx hy hr ⟨o, ho, h1⟩]

/-- the linearity equation at one triple -/
def d_E (s : X → X → K) (f : X → K) (p n q : X) : Prop := s p q * f n = s n q * f p + s p n * f q

theorem d_E_swap (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {f : X → K} {p n q : X} (h1 : d_E s f q n p) :
    d_E s f p n q := by
  unfold d_E at *
  rw [d_comm h L p q, d_comm h L n q, d_comm h L p n]
  linear_combination h1

theorem d_A1 (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {l : Set X} (hl : IsLine B l) {r o p n q : X} (hr : r ∉ l)
    (ho : o ∈ l) (hb : B p n q) (hc : B o p q) : d_E s (fun p => d_sg B K l r p * s p (ft B Cong l p)) p n q := by
  have hS := h.toIsTarskiSpace
  have b1 := bet_t1 hS hc hb
  have b2 := bet_t2 hS hc hb
  show s p q * (d_sg B K l r n * s n (ft B Cong l n)) = s n q * (d_sg B K l r p * s p (ft B Cong l p))
    + s p n * (d_sg B K l r q * s q (ft B Cong l q))
  rw [d_same h L hl hr ho b2, d_same h L hl hr ho hc]
  by_cases hq : o = q
  · subst hq
    have e1 := h.between_identity _ _ hc
    subst e1
    have e2 := h.between_identity _ _ hb
    subst e2
    rw [L.self]; ring
  have e1 := L.ls hl ho (Or.inl hc)
  have e2 := L.ls hl ho (Or.inl b2)
  have e3 := L.ptol b1 b2
  have h0 := ne_of_gt (L.pos hq)
  have key : s p q * s n (ft B Cong l n) = s n q * s p (ft B Cong l p) + s p n * s q (ft B Cong l q) := by
    apply mul_left_cancel₀ h0
    linear_combination s p q * e2 - s n q * e1 + s q (ft B Cong l q) * e3
  linear_combination d_sg B K l r q * key

theorem d_A3 (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {l : Set X} (hl : IsLine B l) {r o p n q : X} (hr : r ∉ l)
    (ho : o ∈ l) (hb : B p n q) (hc : B p o n) : d_E s (fun p => d_sg B K l r p * s p (ft B Cong l p)) p n q := by
  have hS := h.toIsTarskiSpace
  have b1 := bet_t3 hS hc hb
  have b2 := bet_t4 hS hc hb
  show s p q * (d_sg B K l r n * s n (ft B Cong l n)) = s n q * (d_sg B K l r p * s p (ft B Cong l p))
    + s p n * (d_sg B K l r q * s q (ft B Cong l q))
  by_cases hq : q ∈ l
  · rw [d_zero h L hl hq, d_zero h L hl (d_mid h hl ho hq b1)]
    by_cases hoq : o = q
    · subst hoq
      have e1 := h.between_identity _ _ b1
      subst e1
      rw [L.self]; ring
    · rw [d_zero h L hl ((line_bet hS hl b2).2.1 hoq ho hq)]; ring
  have hoq : o ≠ q := fun hh => hq (by rw [← hh]; exact ho)
  rw [d_same h L hl hr ho b1, d_opp h L hl hr ho hq b2]
  have e1 : s p (ft B Cong l p) * s o q = s q (ft B Cong l q) * s o p :=
    L.ls hl ho (Or.inr (Or.inr (bet_symm hS b2)))
  have e2 := L.ls hl ho (Or.inl b1)
  have e3 := L.ptol hc hb
  rw [d_comm h L p o] at e3
  have h0 := ne_of_gt (L.pos hoq)
  have key : s p q * s n (ft B Cong l n) = - s n q * s p (ft B Cong l p) + s p n * s q (ft B Cong l q) := by
    apply mul_left_cancel₀ h0
    linear_combination s p q * e2 + s n q * e1 - s q (ft B Cong l q) * e3
  linear_combination d_sg B K l r q * key

theorem d_A (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {l : Set X} (hl : IsLine B l) {r o p n q : X} (hr : r ∉ l)
    (ho : o ∈ l) (hb : B p n q) (hc : Col B o p q) : d_E s (fun p => d_sg B K l r p * s p (ft B Cong l p)) p n q := by
  have hS := h.toIsTarskiSpace
  rcases hc with hc | hc | hc
  · exact d_A1 h L hl hr ho hb hc
  · exact d_E_swap h L (d_A1 h L hl hr ho (bet_symm hS hb) (bet_symm hS hc))
  · rcases bet_conn3 hS hb (bet_symm hS hc) with h1 | h1
    · exact d_E_swap h L (d_A3 h L hl hr ho (bet_symm hS hb) (bet_symm hS (bet_t3 hS h1 (bet_symm hS hc))))
    · exact d_A3 h L hl hr ho hb h1

theorem d_shift (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {f : X → K} {o p n q x y : X} (hnc : ¬ Col B o p q)
    (h1 : B p n q) (h2 : B p x o) (h3 : B x y q) (h4 : B n y o) (hxo : x ≠ o) (fo : f o = 0)
    (e1 : d_E s f p x o) (e2 : d_E s f n y o) (e3 : d_E s f x y q) : d_E s f p n q := by
  have hS := h.toIsTarskiSpace
  unfold d_E at *
  by_cases hnp : p = n
  · subst hnp; rw [L.self]; ring
  by_cases hnq : n = q
  · subst hnq; rw [L.self]; ring
  have hpo : o ≠ p := fun hh => hnc (by subst hh; exact Or.inl (bet_left hS _ _))
  have hno : o ≠ n := fun hh => hnc (by subst hh; exact Or.inr (Or.inr (bet_symm hS h1)))
  obtain ⟨m, hm, om, nm⟩ := line_ex hS hno
  obtain ⟨m', hm', om', pm'⟩ := line_ex hS hpo
  have qm : q ∉ m := fun qm => hnc (line_col hS hm om ((line_bet hS hm h1).2.1 hnq nm qm) qm)
  have qm' : q ∉ m' := fun qm => hnc (line_col hS hm' om' pm' qm)
  have xm' : x ∈ m' := d_mid h hm' pm' om' h2
  have ym : y ∈ m := d_mid h hm nm om h4
  have hxq : x ≠ q := fun hh => qm' (by rw [← hh]; exact xm')
  have hyo : o ≠ y := by
    intro hh
    subst hh
    exact qm' ((line_bet hS hm' h3).1 hxo xm' om')
  have a1 := L.ls hm nm (Or.inr (Or.inr (bet_symm hS h1)) : Col B n p q)
  have a2 := L.ls hm ym (Or.inr (Or.inr (bet_symm hS h3)) : Col B y x q)
  have a3 := L.ls hm om (Or.inl (bet_symm hS h2) : Col B o x p)
  have c1 := L.ls hm' pm' (Or.inl h1 : Col B p n q)
  have c2 := L.ls hm' xm' (Or.inl h3 : Col B x y q)
  have c3 := L.ls hm' om' (Or.inl (bet_symm hS h4) : Col B o y n)
  have Eq := ne_of_gt (d_npos h L hm qm)
  have Eq' := ne_of_gt (d_npos h L hm' qm')
  have pn := ne_of_gt (L.pos hnp)
  have po := ne_of_gt (L.pos hpo)
  have no := ne_of_gt (L.pos hno)
  have yo := ne_of_gt (L.pos hyo)
  have xq := ne_of_gt (L.pos hxq)
  rw [d_comm h L n p] at a1
  rw [d_comm h L y x] at a2
  rw [fo, d_comm h L p o, d_comm h L x o] at e1
  rw [fo, d_comm h L n o, d_comm h L y o] at e2
  have R1 : s x y * s o n * s p q = s p n * s o y * s x q := by
    apply mul_left_cancel₀ Eq'
    linear_combination (-(s o n * s p q)) * c2 + s x q * s p q * c3 + s o y * s x q * c1
  have R2 : s x y * s o p * s n q = s p n * s o x * s y q := by
    apply mul_left_cancel₀ Eq
    linear_combination (-(s o p * s n q)) * a2 + s y q * s n q * a3 + s o x * s y q * a1
  have xy : s x y ≠ 0 := by
    intro hh
    rw [hh, zero_mul, zero_mul] at R1
    exact mul_ne_zero (mul_ne_zero pn yo) xq R1.symm
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero po no) xy)
  linear_combination s o p * f n * R1 - s o n * f p * R2 - s p n * s o p * s x q * e2 + s p n * s o p * s o n * e3
    + s p n * s o n * s y q * e1

/-- signed distance to a line, positive at `r` -/
theorem sd_ex (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {l : Set X} (hl : IsLine B l) {r : X} (hr : r ∉ l) :
    ∃ d : X → K, Lin B s d ∧ (∀ p, |d p| = s p (ft B Cong l p)) ∧ 0 < d r := by
  have hS := h.toIsTarskiSpace
  refine ⟨fun p => d_sg B K l r p * s p (ft B Cong l p), ?_, ?_, ?_⟩
  · intro p n q hb
    show d_E s (fun p => d_sg B K l r p * s p (ft B Cong l p)) p n q
    by_cases hA : ∃ o ∈ l, Col B o p q
    · obtain ⟨o, ho, hc⟩ := hA
      exact d_A h L hl hr ho hb hc
    have hA' : ∀ o ∈ l, ¬ Col B o p q := fun o ho hc => hA ⟨o, ho, hc⟩
    have hp : p ∉ l := fun hp => hA' p hp (Or.inl (bet_left hS _ _))
    have hq : q ∉ l := fun hq => hA' q hq (Or.inr (Or.inl (bet_right hS _ _)))
    have hpq : ¬ d_Op B l q p := by
      rintro ⟨o, ho, h1⟩
      exact hA' o ho (Or.inr (Or.inr h1))
    obtain ⟨o, ho, -⟩ := line_two hS hl p
    have hc := d_ht_off h hl ho hq
    have b1 := ht_bet hS o q
    obtain ⟨o1, ho1, b2⟩ := d_p2 h hl hq hp hc hpq ⟨o, ho, b1⟩
    obtain ⟨x, hx1, hx2⟩ := h.inner_pasch _ _ _ _ _ b2 b1
    obtain ⟨y, hy1, hy2⟩ := h.inner_pasch _ _ _ _ _ hx2 (bet_symm hS hb)
    have hxo : x ≠ o := by
      intro hh
      subst hh
      have e1 : o1 = x := by
        by_contra hne
        exact hq ((line_bet hS hl hx1).1 hne ho1 ho)
      subst e1
      have hqo : q ≠ o1 := fun hh => hq (by rw [hh]; exact ho)
      obtain ⟨m, hm, qm, om⟩ := line_ex hS hqo
      have cm := (line_bet hS hm b1).1 hqo qm om
      have pm := (line_bet hS hm b2).2.1 (fun hh => hc (by rw [← hh]; exact ho)) om cm
      exact hA' o1 ho (line_col hS hm om pm qm)
    refine d_shift h L (hA' o ho) hb (bet_symm hS hx2) hy1 hy2 hxo ?_ ?_ ?_ ?_
    · show d_sg B K l r o * s o (ft B Cong l o) = 0
      rw [d_zero h L hl ho, mul_zero]
    · exact d_A h L hl hr ho (bet_symm hS hx2) (Or.inr (Or.inl (bet_right hS _ _)))
    · exact d_A h L hl hr ho hy2 (Or.inr (Or.inl (bet_right hS _ _)))
    · exact d_A h L hl hr ho1 hy1 (Or.inl hx1)
  · intro p
    have h0 : 0 ≤ s p (ft B Cong l p) := by
      by_cases hp : p ∈ l
      · rw [d_zero h L hl hp]
      · exact (d_npos h L hl hp).le
    show |d_sg B K l r p * s p (ft B Cong l p)| = _
    unfold d_sg
    split_ifs
    · rw [neg_one_mul, abs_neg, abs_of_nonneg h0]
    · rw [one_mul, abs_of_nonneg h0]
  · show 0 < d_sg B K l r r * s r (ft B Cong l r)
    have h1 : ¬ d_Op B l r r := by
      rintro ⟨o, ho, h1⟩
      rw [← h.between_identity _ _ h1] at ho
      exact hr ho
    unfold d_sg
    rw [if_neg h1, one_mul]
    exact d_npos h L hl hr

theorem d_line_off (h : IsTarskiPlane B Cong) (o : X) : ∃ l, IsLine B l ∧ o ∉ l := by
  have hS := h.toIsTarskiSpace
  obtain ⟨a, b, c, hn⟩ := h.lower_dim
  have hab : a ≠ b := fun hh => hn (by subst hh; exact Or.inl (bet_left hS _ _))
  obtain ⟨l, hl, -, -⟩ := line_ex hS hab
  by_cases ho : o ∈ l
  · obtain ⟨p, hp⟩ := exists_off h hl
    obtain ⟨a, ha, hao⟩ := line_two hS hl o
    have hap : a ≠ p := fun hh => hp (by rw [← hh]; exact ha)
    obtain ⟨m, hm, am, pm⟩ := line_ex hS hap
    refine ⟨m, hm, fun om => hp ?_⟩
    rw [line_uniq hS hl hm hao ha ho am om]; exact pm
  · exact ⟨l, hl, ho⟩

/-- an even linear function, positive at `o` -/
theorem d_even (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) (o : X) :
    ∃ f : X → K, Lin B s f ∧ (∀ p, f (ht B Cong o p) = f p) ∧ 0 < f o := by
  have hS := h.toIsTarskiSpace
  obtain ⟨l, hl, ho⟩ := d_line_off h o
  obtain ⟨d, hd, -, hpos⟩ := sd_ex h L hl ho
  refine ⟨fun p => 1 * d p + 1 * d (ht B Cong o p), lin_comb hd (lin_mot h L hd (ht_mot hS o)) 1 1, ?_, ?_⟩
  · intro p
    show 1 * d (ht B Cong o p) + 1 * d (ht B Cong o (ht B Cong o p)) = 1 * d p + 1 * d (ht B Cong o p)
    rw [ht_ht hS]; ring
  · show 0 < 1 * d o + 1 * d (ht B Cong o o)
    rw [ht_self hS]; linarith

/-- the invariant form (cosh of the distance) -/
theorem form_ex (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) : ∃ F : X → X → K, (∀ o, Lin B s (F o)) ∧ (∀ p, F p p = 1) ∧
    (∀ p q, F p q = F q p) ∧ (∀ φ, Mot Cong φ → ∀ p q, F (φ p) (φ q) = F p q) ∧ (∀ p q, 0 < F p q) := by
  classical
  have hS := h.toIsTarskiSpace
  let F : X → X → K := fun o p => if p = o then 1 else s p (ht B Cong o p) / (2 * s o p)
  have F1 : ∀ p, F p p = 1 := fun p => if_pos rfl
  have F2 : ∀ o p, p ≠ o → F o p = s p (ht B Cong o p) / (2 * s o p) := fun o p hne => if_neg hne
  have Fm : ∀ φ, Mot Cong φ → ∀ p q, F (φ p) (φ q) = F p q := by
    intro φ hφ p q
    by_cases hpq : q = p
    · rw [hpq, F1, F1]
    · rw [F2 _ _ hpq, F2 _ _ (fun hh => hpq (mot_inj hS hφ hh)), ← mot_ht hS hφ, d_mot L hφ, d_mot L hφ]
  refine ⟨F, ?_, F1, ?_, Fm, ?_⟩
  · intro o
    obtain ⟨f, hf, he, hpos⟩ := d_even h L o
    have e : F o = fun p => (1 / f o) * f p + 0 * f p := by
      funext p
      by_cases hp : p = o
      · rw [hp, F1]; field_simp; ring
      · rw [F2 _ _ hp]
        have h1 := hf _ _ _ (ht_bet hS o p)
        rw [he, ← L.cong.2 (ht_cong hS o p), d_comm h L p o] at h1
        have h2 := L.pos (Ne.symm hp)
        have h3 := ne_of_gt h2
        have h4 := ne_of_gt hpos
        rw [zero_mul, add_zero, div_eq_iff (mul_ne_zero two_ne_zero h3)]
        field_simp
        linear_combination h1
    rw [e]
    exact lin_comb hf hf _ _
  · intro p q
    obtain ⟨m, hm⟩ := mid_ex h p q
    have h1 := Fm _ (ht_mot hS m) p q
    have h2 : ht B Cong m q = p := by rw [← hm, ht_ht hS]
    rw [hm, h2] at h1
    exact h1.symm
  · intro p q
    by_cases hpq : q = p
    · rw [hpq, F1]; exact one_pos
    · rw [F2 _ _ hpq]
      have h1 : q ≠ ht B Cong p q := fun hh => hpq (ht_fix hS hh.symm)
      exact div_pos (L.pos h1) (mul_pos two_pos (L.pos (Ne.symm hpq)))
end
end TP
namespace TP
section
universe u
variable {X : Type u} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop}

/-! ### Part E: coordinates -/
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
structure Coord (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (k : K) (c x y : X → K) : Prop where
  pyth : ∀ a b : K, ∃ r, r ^ 2 = a ^ 2 + b ^ 2
  c_pos : ∀ p, 0 < c p
  norm : ∀ p, c p ^ 2 + k * (x p ^ 2 + y p ^ 2) = 1
  form_pos : ∀ p q, 0 < c p * c q + k * (x p * x q + y p * y q)
  inj : ∀ p q, c p = c q → x p = x q → y p = y q → p = q
  bet : ∀ p n q, B p n q ↔ ∃ l m : K, 0 ≤ l ∧ 0 ≤ m ∧ c n = l * c p + m * c q ∧ x n = l * x p + m * x q ∧ y n = l * y p + m * y q
  cong : ∀ p q p' q', Cong p q p' q' ↔
    (x p * c q - x q * c p) ^ 2 + (y p * c q - y q * c p) ^ 2 + k * (x p * y q - y p * x q) ^ 2 =
    (x p' * c q' - x q' * c p') ^ 2 + (y p' * c q' - y q' * c p') ^ 2 + k * (x p' * y q' - y p' * x q') ^ 2
  cone : ∀ p q, ∀ l m : K, 0 ≤ l → 0 ≤ m → 0 < l + m → ∃ (t : K) (n : X), 0 < t ∧
    t * c n = l * c p + m * c q ∧ t * x n = l * x p + m * x q ∧ t * y n = l * y p + m * y q
  /-- the image is closed under rotations about the origin -/
  rot : ∀ p, ∀ a b : K, a ^ 2 + b ^ 2 = x p ^ 2 + y p ^ 2 → ∃ q, x q = a ∧ y q = b
  nontriv : ∃ p, x p ^ 2 + y p ^ 2 ≠ 0

variable {s : X → X → K}

theorem e_symm (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) (a b : X) : s a b = s b a :=
  L.cong.2 (h.cong_pseudo_refl a b)

theorem e_nn (L : LawK B Cong K s) (a b : X) : 0 ≤ s a b := by
  by_cases hab : a = b
  · subst hab; exact (L.self a).ge
  · exact (L.pos hab).le

theorem e_eq (L : LawK B Cong K s) {a b : X} (h0 : s a b = 0) : a = b := by
  by_contra hab
  exact (L.pos hab).ne' h0

/-- a motion fixing `o` and exchanging two points at the same distance -/
theorem e_sw (h : IsTarskiPlane B Cong) {o p q : X} (hc : Cong o p o q) :
    ∃ φ, Mot Cong φ ∧ φ o = o ∧ φ p = q ∧ φ q = p := by
  by_cases hpq : p = q
  · subst hpq
    exact ⟨fun x => x, ⟨fun a b => cong_refl h.toIsTarskiSpace a b, fun x => ⟨x, rfl⟩⟩, rfl, rfl, rfl⟩
  · obtain ⟨l, hl, hr⟩ := rf_swap h hpq
    have hp : p ∉ l := fun hp => hpq (((rf_fix h hl p).2 hp).symm.trans hr)
    have ho : o ∈ l := (rf_mem h hl hp o).1 (by rw [hr]; exact hc)
    exact ⟨rf B Cong l, rf_mot h hl, (rf_fix h hl o).2 ho, hr, by rw [← hr, rf_rf h hl]⟩

theorem e_odd (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {f : X → K} (hf : Lin B s f) {o : X} (h0 : f o = 0)
    (p : X) : f (ht B Cong o p) = - f p := by
  by_cases hp : p = o
  · subst hp; rw [ht_self h.toIsTarskiSpace, h0, neg_zero]
  · have h1 := hf _ _ _ (ht_bet h.toIsTarskiSpace o p)
    have h2 : s o p = s o (ht B Cong o p) := L.cong.2 (ht_cong h.toIsTarskiSpace o p)
    rw [h0, e_symm h L p o, ← h2] at h1
    have h3 := L.pos (Ne.symm hp)
    have h4 : s o p * (f (ht B Cong o p) + f p) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 h3.ne'
    · linear_combination h5

/-- a point at a prescribed distance on a ray -/
theorem e_ray (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {o n : X} (hn : n ≠ o) (r : X) :
    ∃ q, Cong o q o r ∧ (∀ l, IsLine B l → o ∈ l → n ∈ l → q ∈ l) ∧
      ∀ f, Lin B s f → f o = 0 → s o n * f q = s o r * f n := by
  have h' := h.toIsTarskiSpace
  obtain ⟨q, hq1, hq2⟩ := h.segment_construction (ht B Cong o n) o o r
  have hne : ht B Cong o n ≠ o := fun h1 => hn (by
    have := congrArg (ht B Cong o) h1
    rwa [ht_ht h', ht_self h'] at this)
  refine ⟨q, hq2, fun l hl ho hnl => ?_, fun f hf h0 => ?_⟩
  · have h1 : ht B Cong o n ∈ l := (line_bet h' hl (ht_bet h' o n)).1 hn hnl ho
    exact (line_bet h' hl hq1).1 hne h1 ho
  · have h1 := hf _ _ _ hq1
    have h2 : s o n = s o (ht B Cong o n) := L.cong.2 (ht_cong h' o n)
    rw [h0, e_symm h L _ o, ← h2, e_odd h L hf h0, L.cong.2 hq2] at h1
    linear_combination -h1

theorem e_off (h : IsTarskiPlane B Cong) {l m : Set X} (hp : Perp B Cong l m) {o p : X} (h1 : o ∈ l) (h2 : o ∈ m)
    (h3 : p ∈ m) (hne : p ≠ o) : p ∉ l := fun h4 =>
  hp.2.2.1 (line_uniq h.toIsTarskiSpace hp.1 hp.2.1 hne h4 h1 h3 h2)

theorem e_rf (h : IsTarskiPlane B Cong) {l m : Set X} (hp : Perp B Cong l m) {o p : X} (h1 : o ∈ l) (h2 : o ∈ m)
    (h3 : p ∈ m) : rf B Cong l p = ht B Cong o p := by
  have := perp_ht h hp h1 h2 p
  rwa [(rf_fix h hp.2.1 p).2 h3] at this

/-- an orthogonal frame -/
theorem e_frame (h : IsTarskiPlane B Cong) : ∃ (o e1 e2 : X) (g j : Set X), Perp B Cong g j ∧ o ∈ g ∧ o ∈ j ∧
    e1 ∈ g ∧ e2 ∈ j ∧ e1 ≠ o ∧ e2 ≠ o ∧ Cong o e1 o e2 := by
  have h' := h.toIsTarskiSpace
  obtain ⟨a, b, c, hc⟩ := h.lower_dim
  have hab : a ≠ b := fun h1 => hc (Or.inl (h1 ▸ bet_left h' a c))
  obtain ⟨g, hg, hag, hbg⟩ := line_ex h' hab
  obtain ⟨j, hj, haj⟩ := perp_ex h hg a
  obtain ⟨d, hd, hda⟩ := line_two h' hj.2.1 a
  obtain ⟨e2, h1, h2⟩ := h.segment_construction d a a b
  refine ⟨a, b, e2, g, j, hj, hag, haj, hbg, (line_bet h' hj.2.1 h1).1 hda hd haj, hab.symm, ?_, cong_symm h' h2⟩
  rintro rfl
  exact hab (cong_zero' h' h2)

/-- a coordinate: the signed distance to `j`, where `e1` lies on the perpendicular `g` to `j` at `o` -/
theorem e_crd (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {g j : Set X} (hp : Perp B Cong j g) {o e1 : X}
    (h1 : o ∈ j) (h2 : o ∈ g) (h3 : e1 ∈ g) (hne : e1 ≠ o) :
    ∃ x : X → K, Lin B s x ∧ (∀ p ∈ j, x p = 0) ∧ x e1 = s o e1 := by
  obtain ⟨d, hd1, hd2, hd3⟩ := sd_ex h L hp.1 (e_off h hp h1 h2 h3 hne)
  refine ⟨d, hd1, fun p hpj => ?_, ?_⟩
  · have h4 : ft B Cong j p = p := ft_uniq h hp.1 hpj (by
      rw [ht_self h.toIsTarskiSpace, (rf_fix h hp.1 p).2 hpj])
    have h5 := hd2 p
    rw [h4, L.self] at h5
    exact abs_eq_zero.1 h5
  · have h5 := hd2 e1
    rw [ft_perp h hp h3 h2 h1, abs_of_pos hd3] at h5
    rw [h5, e_symm h L]

/-- the coordinate along the direction `oq`, compared with the coordinate `x` -/
theorem e_ax (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {g j : Set X} (hp : Perp B Cong j g) {o e1 q : X}
    (h1 : o ∈ j) (h2 : o ∈ g) (h3 : e1 ∈ g) (hne : e1 ≠ o) (hq : q ≠ o) {x : X → K} (hx : Lin B s x)
    (hx0 : ∀ p ∈ j, x p = 0) (hx1 : x e1 = s o e1) :
    ∃ f : X → K, Lin B s f ∧ f o = 0 ∧ f q = s o q ∧ (∀ r, Cong r q r (ht B Cong o q) → f r = 0) ∧
      s o q * f e1 = s o e1 * x q := by
  have h' := h.toIsTarskiSpace
  obtain ⟨E, hE1, hE2, hE3⟩ := e_ray h L hne q
  have hEg := hE2 g hp.2.1 h2 h3
  have hEo : E ≠ o := by
    rintro rfl
    exact hq (cong_zero' h' hE1).symm
  obtain ⟨φ, hφ, hφo, hφE, hφq⟩ := e_sw h hE1
  have hf := lin_mot h L hx hφ
  have he := L.pos hne.symm
  have hf0 : x (φ o) = 0 := by rw [hφo]; exact hx0 o h1
  refine ⟨fun p => x (φ p), hf, hf0, ?_, fun r hr => ?_, ?_⟩
  · have h4 := hE3 x hx (hx0 o h1)
    rw [hx1] at h4
    show x (φ q) = s o q
    rw [hφq]
    exact mul_left_cancel₀ he.ne' (by linear_combination h4)
  · apply hx0
    refine (rf_mem h hp.1 (e_off h hp h1 h2 hEg hEo) (φ r)).1 ?_
    rw [e_rf h hp h1 h2 hEg]
    have h4 : φ (ht B Cong o q) = ht B Cong o E := by rw [mot_ht h' hφ, hφo, hφq]
    have h5 := cong_trans h' (cong_symm h' (hφ.cong r q)) (cong_trans h' hr (hφ.cong r (ht B Cong o q)))
    rwa [hφq, h4] at h5
  · have h4 := hE3 _ hf hf0
    simp only [hφE] at h4
    linear_combination -h4

/-- Pythagoras at the origin -/
theorem e_pyth (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {g j : Set X} (hp : Perp B Cong g j) {o e1 e2 : X}
    (h1 : o ∈ g) (h2 : o ∈ j) (h3 : e1 ∈ g) (h4 : e2 ∈ j) (hne1 : e1 ≠ o) (hne2 : e2 ≠ o) {x y : X → K}
    (hx : Lin B s x) (hx0 : ∀ p ∈ j, x p = 0) (hx1 : x e1 = s o e1)
    (hy : Lin B s y) (hy0 : ∀ p ∈ g, y p = 0) (hy1 : y e2 = s o e2) (q : X) : s o q ^ 2 = x q ^ 2 + y q ^ 2 := by
  have h' := h.toIsTarskiSpace
  by_cases hq : q = o
  · subst hq; rw [L.self, hx0 q h2, hy0 q h1]; ring
  obtain ⟨f, hf, hfo, hfq, hfr, hf1⟩ := e_ax h L (perp_symm h hp) h2 h1 h3 hne1 hq hx hx0 hx1
  obtain ⟨f', hf', hfo', hfq', hfr', hf1'⟩ := e_ax h L hp h1 h2 h4 hne2 hq hy hy0 hy1
  have hs := L.pos (Ne.symm hq)
  have hff : ∀ p, f p = f' p := by
    obtain ⟨l, hl, hol, hql⟩ := line_ex h' (Ne.symm hq)
    obtain ⟨m, hm, hom⟩ := perp_ex h hl o
    obtain ⟨r, hr, hro⟩ := line_two h' hm.2.1 o
    have hr1 : Cong r q r (ht B Cong o q) := by
      rw [← e_rf h (perp_symm h hm) hom hol hql]
      exact (rf_mem h hm.2.1 (e_off h (perp_symm h hm) hom hol hql hq) r).2 hr
    intro p
    have h5 := lin_zero h L (lin_comb hf hf' 1 (-1)) hl hol hql (e_off h hm hol hom hr hro) (Ne.symm hq)
      (by simp only [hfo, hfo']; ring) (by simp only [hfq, hfq']; ring) (by simp only [hfr r hr1, hfr' r hr1]; ring) p
    linear_combination h5
  have hF : Lin B s (fun p => s o q * f p - (x q * x p + y q * y p)) := by
    intro a n b hB
    linear_combination s o q * hf a n b hB - x q * hx a n b hB - y q * hy a n b hB
  have h5 := lin_zero h L hF hp.1 h1 h3 (e_off h hp h1 h2 h4 hne2) (Ne.symm hne1)
    (by simp only [hfo, hx0 o h2, hy0 o h1]; ring)
    (by simp only [hy0 e1 h3, hx1]; linear_combination hf1)
    (by simp only [hx0 e2 h4, hy1, hff e2]; linear_combination hf1') q
  simp only [hfq] at h5
  linear_combination h5

/-- the invariant form in coordinates -/
theorem e_form (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {g j : Set X} (hp : Perp B Cong g j) {o e1 e2 : X}
    (h1 : o ∈ g) (h2 : o ∈ j) (h3 : e1 ∈ g) (h4 : e2 ∈ j) (hne1 : e1 ≠ o) (hne2 : e2 ≠ o) (hc : Cong o e1 o e2)
    {x y : X → K}
    (hx : Lin B s x) (hx0 : ∀ p ∈ j, x p = 0) (hx1 : x e1 = s o e1)
    (hy : Lin B s y) (hy0 : ∀ p ∈ g, y p = 0) (hy1 : y e2 = s o e2) {F : X → X → K}
    (hF1 : ∀ o, Lin B s (F o)) (hF2 : ∀ p, F p p = 1) (hF3 : ∀ p q, F p q = F q p)
    (hF4 : ∀ φ, Mot Cong φ → ∀ p q, F (φ p) (φ q) = F p q) :
    ∃ k : K, ∀ p q, F p q = F o p * F o q + k * (x p * x q + y p * y q) := by
  have h' := h.toIsTarskiSpace
  have he := L.pos hne1.symm
  have hce : F o e2 = F o e1 := by
    obtain ⟨φ, hφ, hφo, hφ1, -⟩ := e_sw h hc
    have := hF4 φ hφ o e1
    rwa [hφo, hφ1] at this
  have hs2 : s o e2 = s o e1 := (L.cong.2 hc).symm
  have hxo := hx0 o h2
  have hyo := hy0 o h1
  have hx2 := hx0 e2 h4
  have hy1' := hy0 e1 h3
  have h12 : F e1 e2 = F o e1 * F o e2 := by
    have hf : Lin B s (fun p => 1 * F e1 p + (-F o e1) * F o p) := lin_comb (hF1 e1) (hF1 o) _ _
    have h5 := e_odd h L hf (o := o) (by simp only [hF2, hF3 e1 o]; ring) e2
    have h6 := hF4 _ (rf_mot h hp.1) e1 e2
    have h7 := hF4 _ (rf_mot h hp.1) o e2
    rw [(rf_fix h hp.1 _).2 h3, e_rf h hp h1 h2 h4] at h6
    rw [(rf_fix h hp.1 _).2 h1, e_rf h hp h1 h2 h4] at h7
    simp only [h6, h7] at h5
    linear_combination h5 / 2
  obtain ⟨k, hk⟩ : ∃ k : K, k * s o e1 ^ 2 = 1 - F o e1 ^ 2 := ⟨(1 - F o e1 ^ 2) / s o e1 ^ 2, by field_simp⟩
  have hoff := e_off h hp h1 h2 h4 hne2
  have hL : ∀ p, Lin B s (fun q => F p q - (F o p * F o q + k * (x p * x q + y p * y q))) := by
    intro p a n b hB
    linear_combination hF1 p a n b hB - F o p * hF1 o a n b hB - k * x p * hx a n b hB - k * y p * hy a n b hB
  have hq1 : ∀ q, F e1 q - (F o e1 * F o q + k * (x e1 * x q + y e1 * y q)) = 0 :=
    lin_zero h L (hL e1) hp.1 h1 h3 hoff hne1.symm
      (by simp only [hF2, hF3 e1 o, hxo, hyo]; ring)
      (by simp only [hF2, hx1, hy1']; linear_combination -hk)
      (by simp only [h12, hx2, hy1']; ring)
  have hq2 : ∀ q, F e2 q - (F o e2 * F o q + k * (x e2 * x q + y e2 * y q)) = 0 :=
    lin_zero h L (hL e2) hp.1 h1 h3 hoff hne1.symm
      (by simp only [hF2, hF3 e2 o, hxo, hyo]; ring)
      (by simp only [hF3 e2 e1, h12, hx2, hy1']; ring)
      (by simp only [hF2, hx2, hy1, hs2, hce]; linear_combination -hk)
  refine ⟨k, fun p q => ?_⟩
  have h5 := lin_zero h L (hL q) hp.1 h1 h3 hoff hne1.symm
      (by simp only [hF2, hF3 q o, hxo, hyo]; ring)
      (by rw [hF3 q e1]; linear_combination hq1 q)
      (by rw [hF3 q e2]; linear_combination hq2 q) p
  rw [hF3 p q]
  linear_combination h5

/-- the distance in coordinates -/
theorem e_dist (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) {o : X} {x y : X → K}
    (hx : Lin B s x) (hy : Lin B s y) (hxo : x o = 0) (hyo : y o = 0) (hP : ∀ q, s o q ^ 2 = x q ^ 2 + y q ^ 2)
    {F : X → X → K} (hF1 : ∀ o, Lin B s (F o)) (hF2 : ∀ p, F p p = 1)
    (hF4 : ∀ φ, Mot Cong φ → ∀ p q, F (φ p) (φ q) = F p q) (hF5 : ∀ p q, 0 < F p q) {k : K}
    (hk : ∀ p q, F p q = F o p * F o q + k * (x p * x q + y p * y q)) (p q : X) :
    s p q ^ 2 = (x p * F o q - x q * F o p) ^ 2 + (y p * F o q - y q * F o p) ^ 2 + k * (x p * y q - y p * x q) ^ 2 := by
  have h' := h.toIsTarskiSpace
  obtain ⟨m, hm⟩ := mid_ex h p o
  have hφ := ht_mot h' m
  have h1 : s p q = s o (ht B Cong m q) := by
    have := L.cong.2 (hφ.cong p q)
    rwa [hm] at this
  have hN : ∀ p, F o p ^ 2 + k * (x p ^ 2 + y p ^ 2) = 1 := fun p => by
    linear_combination hF2 p - hk p p
  rw [h1, hP]
  by_cases hk0 : k = 0
  · subst hk0
    have hc : ∀ p, F o p = 1 := fun p => by
      have h2 : (F o p - 1) * (F o p + 1) = 0 := by linear_combination hN p
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linear_combination h3
      · have := hF5 o p; linarith
    have hF : ∀ p q, F p q = 1 := fun p q => by rw [hk, hc, hc]; ring
    have key : ∀ f, Lin B s f → f o = 0 → f (ht B Cong m q) = f p - f q := by
      intro f hf h0
      have h2 : Lin B s (fun z => 1 * f z + (-f m) * F m z) := lin_comb hf (hF1 m) _ _
      have h3 := e_odd h L h2 (o := m) (by simp only [hF]; ring)
      have h4 := h3 p
      have h5 := h3 q
      simp only [hF, hm, h0] at h4 h5
      linear_combination h5 - h4
    rw [key x hx hxo, key y hy hyo, hc, hc]
    ring
  · have h2 := hF4 _ hφ p q
    rw [hm] at h2
    have h3 := hN (ht B Cong m q)
    rw [h2, hk p q] at h3
    apply mul_left_cancel₀ hk0
    linear_combination h3 - (F o q ^ 2 + k * (x q ^ 2 + y q ^ 2)) * hN p - hN q

/-- positive combinations -/
theorem e_cone (h : IsTarskiPlane B Cong) (L : LawK B Cong K s) (p q : X) {l m : K} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hlm : 0 < l + m) : ∃ (t : K) (n : X), 0 < t ∧ B p n q ∧ ∀ f, Lin B s f → t * f n = l * f p + m * f q := by
  have h' := h.toIsTarskiSpace
  by_cases hpq : p = q
  · subst hpq
    exact ⟨l + m, p, hlm, bet_left h' p p, fun f _ => by ring⟩
  rcases hl.eq_or_lt with hl0 | hl0
  · subst hl0
    exact ⟨m, q, by linarith, bet_right h' p q, fun f _ => by ring⟩
  rcases hm.eq_or_lt with hm0 | hm0
  · subst hm0
    exact ⟨l, p, by linarith, bet_left h' p q, fun f _ => by ring⟩
  obtain ⟨n, hn, hnp, hnq, he⟩ := L.divide hpq hl0 hm0
  have h1 := L.pos hpq
  have h2 := L.pos (Ne.symm hnp)
  refine ⟨s p q * m / s p n, n, by positivity, hn, fun f hf => ?_⟩
  have h3 := hf p n q hn
  field_simp
  linear_combination m * h3 - f p * he

theorem coord_ex (h : IsTarskiPlane B Cong) {s : X → X → K} (L : LawK B Cong K s) :
    ∃ (k : K) (c x y : X → K), Coord B Cong k c x y := by
  have h' := h.toIsTarskiSpace
  obtain ⟨o, e1, e2, g, j, hp, h1, h2, h3, h4, hne1, hne2, hc⟩ := e_frame h
  obtain ⟨x, hx, hx0, hx1⟩ := e_crd h L (perp_symm h hp) h2 h1 h3 hne1
  obtain ⟨y, hy, hy0, hy1⟩ := e_crd h L hp h1 h2 h4 hne2
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5⟩ := form_ex h L
  obtain ⟨k, hk⟩ := e_form h L hp h1 h2 h3 h4 hne1 hne2 hc hx hx0 hx1 hy hy0 hy1 hF1 hF2 hF3 hF4
  have hP := e_pyth h L hp h1 h2 h3 h4 hne1 hne2 hx hx0 hx1 hy hy0 hy1
  have hxo := hx0 o h2
  have hyo := hy0 o h1
  have hD := e_dist h L hx hy hxo hyo hP hF1 hF2 hF4 hF5 hk
  have he := L.pos hne1.symm
  have hs2 : s o e2 = s o e1 := (L.cong.2 hc).symm
  have hN : ∀ p, F o p ^ 2 + k * (x p ^ 2 + y p ^ 2) = 1 := fun p => by
    linear_combination hF2 p - hk p p
  have hinj : ∀ p q, F o p = F o q → x p = x q → y p = y q → p = q := by
    intro p q a1 a2 a3
    apply e_eq L
    have := hD p q
    rw [a1, a2, a3] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (this.trans (by ring))
  -- a point in the direction `(a, b)`
  have hdir : ∀ a b : K, 0 < |a| + |b| → ∃ (t : K) (n : X), 0 < t ∧ t * x n = a * s o e1 ∧ t * y n = b * s o e1 := by
    intro a b hab
    have hs : ∀ (a : K) (f : X → K), Lin B s f → f o = 0 → ∀ e, ∃ e', |a| * f e' = a * f e ∧
        ∀ f', Lin B s f' → f' o = 0 → f' e = 0 → f' e' = 0 := by
      intro a f hf hfo e
      rcases le_total 0 a with ha | ha
      · exact ⟨e, by rw [abs_of_nonneg ha], fun f' _ _ h0 => h0⟩
      · exact ⟨ht B Cong o e, by rw [abs_of_nonpos ha, e_odd h L hf hfo]; ring,
          fun f' hf' h0 h0' => by rw [e_odd h L hf' h0, h0', neg_zero]⟩
    obtain ⟨p, hp1, hp2⟩ := hs a x hx hxo e1
    obtain ⟨q, hq1, hq2⟩ := hs b y hy hyo e2
    obtain ⟨t, n, ht, -, hn⟩ := e_cone h L p q (abs_nonneg a) (abs_nonneg b) hab
    refine ⟨t, n, ht, ?_, ?_⟩
    · rw [hn x hx, hp1, hq2 x hx hxo (hx0 e2 h4), hx1]; ring
    · rw [hn y hy, hq1, hp2 y hy hyo (hy0 e1 h3), hy1, hs2]; ring
  have hab0 : ∀ a b : K, ¬ 0 < |a| + |b| → a = 0 ∧ b = 0 := by
    intro a b hab
    have ha := abs_nonneg a
    have hb := abs_nonneg b
    exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  refine ⟨k, F o, x, y, ?_, hF5 o, hN, fun p q => hk p q ▸ hF5 p q, hinj, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases hab : 0 < |a| + |b|
    · obtain ⟨t, n, ht, hn1, hn2⟩ := hdir a b hab
      refine ⟨t * s o n / s o e1, ?_⟩
      field_simp
      rw [hP n]
      linear_combination (t * x n + a * s o e1) * hn1 + (t * y n + b * s o e1) * hn2
    · obtain ⟨rfl, rfl⟩ := hab0 a b hab
      exact ⟨0, by ring⟩
  · intro p n q
    constructor
    · intro hB
      by_cases hpq : p = q
      · subst hpq
        obtain rfl := h.between_identity _ _ hB
        exact ⟨1, 0, zero_le_one, le_rfl, by ring, by ring, by ring⟩
      · have h5 := L.pos hpq
        refine ⟨s n q / s p q, s p n / s p q, div_nonneg (e_nn L _ _) h5.le, div_nonneg (e_nn L _ _) h5.le, ?_, ?_, ?_⟩
        · have := hF1 o p n q hB
          field_simp
          linear_combination this
        · have := hx p n q hB
          field_simp
          linear_combination this
        · have := hy p n q hB
          field_simp
          linear_combination this
    · rintro ⟨l, m, hl, hm, a1, a2, a3⟩
      have hlm : 0 < l + m := by
        rcases hl.eq_or_lt with hl0 | hl0
        · rcases hm.eq_or_lt with hm0 | hm0
          · have := hF5 o n
            rw [a1, ← hl0, ← hm0] at this
            simp at this
          · linarith
        · linarith
      obtain ⟨t, n', ht, hB, hn⟩ := e_cone h L p q hl hm hlm
      have b1 := (hn _ (hF1 o)).trans a1.symm
      have b2 := (hn _ hx).trans a2.symm
      have b3 := (hn _ hy).trans a3.symm
      have ht1 : t = 1 := by
        have h5 := hN n
        rw [← b1, ← b2, ← b3] at h5
        have h6 : (t - 1) * (t + 1) = 0 := by linear_combination h5 - t ^ 2 * hN n'
        rcases mul_eq_zero.1 h6 with h7 | h7
        · linear_combination h7
        · linarith
      rw [ht1, one_mul] at b1 b2 b3
      rwa [← hinj n' n b1 b2 b3]
  · intro p q p' q'
    rw [← hD, ← hD, ← L.cong]
    exact ⟨fun h5 => by rw [h5], fun h5 => (pow_left_inj₀ (e_nn L _ _) (e_nn L _ _) two_ne_zero).1 h5⟩
  · intro p q l m hl hm hlm
    obtain ⟨t, n, ht, -, hn⟩ := e_cone h L p q hl hm hlm
    exact ⟨t, n, ht, hn _ (hF1 o), hn _ hx, hn _ hy⟩
  · intro p a b hab
    by_cases h0 : 0 < |a| + |b|
    · obtain ⟨t, n, ht, hn1, hn2⟩ := hdir a b h0
      have hno : n ≠ o := by
        rintro rfl
        rw [hxo, mul_zero] at hn1
        rw [hyo, mul_zero] at hn2
        have ha : a = 0 := (mul_eq_zero.1 hn1.symm).resolve_right he.ne'
        have hb : b = 0 := (mul_eq_zero.1 hn2.symm).resolve_right he.ne'
        rw [ha, hb] at h0
        simp at h0
      obtain ⟨q, hq1, -, hq2⟩ := e_ray h L hno p
      have hq3 := hq2 x hx hxo
      have hq4 := hq2 y hy hyo
      have hso := L.pos (Ne.symm hno)
      obtain ⟨u, hu⟩ : ∃ u, u = s o p * s o e1 / (s o n * t) := ⟨_, rfl⟩
      have hu0 : 0 ≤ u := by
        rw [hu]; exact div_nonneg (mul_nonneg (e_nn L _ _) he.le) (mul_pos hso ht).le
      have hxq : x q = u * a := by
        rw [hu]; field_simp
        linear_combination t * hq3 + s o p * hn1
      have hyq : y q = u * b := by
        rw [hu]; field_simp
        linear_combination t * hq4 + s o p * hn2
      have h5 : s o q = s o p := L.cong.2 hq1
      have h6 : (u ^ 2 - 1) * (a ^ 2 + b ^ 2) = 0 := by
        have h7 := hP q
        rw [h5, hP p, hxq, hyq] at h7
        linear_combination -h7 - hab
      have h8 : a ^ 2 + b ^ 2 ≠ 0 := by
        intro h9
        obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).1 h9
        rw [pow_eq_zero_iff two_ne_zero] at ha hb
        rw [ha, hb] at h0
        simp at h0
      have hu1 : u = 1 := by
        have h9 := (mul_eq_zero.1 h6).resolve_right h8
        have h10 : (u - 1) * (u + 1) = 0 := by linear_combination h9
        rcases mul_eq_zero.1 h10 with h11 | h11
        · linear_combination h11
        · linarith
      exact ⟨q, by rw [hxq, hu1, one_mul], by rw [hyq, hu1, one_mul]⟩
    · obtain ⟨rfl, rfl⟩ := hab0 a b h0
      exact ⟨o, hxo, hyo⟩
  · refine ⟨e1, ?_⟩
    rw [hx1, hy0 e1 h3]
    have := pow_pos he 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact this.ne'
end
end TP
namespace TP
section
universe u
variable {X : Type u} {B : X → X → X → Prop} {Cong : X → X → X → X → Prop}

/-! ### Part F: the three-dimensional space -/
section
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- points of the space: vectors of norm one whose radius occurs in the plane -/
structure f_Y (k : K) (x y : X → K) : Type u where
  a0 : K
  a1 : K
  a2 : K
  a3 : K
  pos : 0 < a0
  norm : a0 ^ 2 + k * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) = 1
  rad : ∃ p, x p ^ 2 + y p ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2

variable {k : K} {c x y : X → K}

def f_B (u v w : f_Y k x y) : Prop := ∃ l m : K, 0 ≤ l ∧ 0 ≤ m ∧ v.a0 = l * u.a0 + m * w.a0 ∧
  v.a1 = l * u.a1 + m * w.a1 ∧ v.a2 = l * u.a2 + m * w.a2 ∧ v.a3 = l * u.a3 + m * w.a3

def f_E (u v : f_Y k x y) : K :=
  (u.a1 * v.a0 - v.a1 * u.a0) ^ 2 + (u.a2 * v.a0 - v.a2 * u.a0) ^ 2 + (u.a3 * v.a0 - v.a3 * u.a0) ^ 2
  + k * ((u.a1 * v.a2 - u.a2 * v.a1) ^ 2 + (u.a1 * v.a3 - u.a3 * v.a1) ^ 2 + (u.a2 * v.a3 - u.a3 * v.a2) ^ 2)

def f_F (u v : f_Y k x y) : K := u.a0 * v.a0 + k * (u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3)

/-- the pair `p, q` of the plane has the same Gram matrix as `u, v` -/
def f_G (c : X → K) (u v : f_Y k x y) (p q : X) : Prop := c p = u.a0 ∧ c q = v.a0 ∧
  x p ^ 2 + y p ^ 2 = u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2 ∧
  x q ^ 2 + y q ^ 2 = v.a1 ^ 2 + v.a2 ^ 2 + v.a3 ^ 2 ∧
  x p * x q + y p * y q = u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3

theorem f_ext {u v : f_Y k x y} (h0 : u.a0 = v.a0) (h1 : u.a1 = v.a1) (h2 : u.a2 = v.a2)
    (h3 : u.a3 = v.a3) : u = v := by
  cases u; cases v; simp_all

theorem f_sq {a b : K} (ha : 0 < a) (hb : 0 < b) (e : a ^ 2 = b ^ 2) : a = b := by
  have h1 : (a - b) * (a + b) = 0 := by linear_combination e
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · linarith

theorem f_three {a b d : K} (e : a ^ 2 + b ^ 2 + d ^ 2 = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  have h1 := sq_nonneg a
  have h2 := sq_nonneg b
  have h3 := sq_nonneg d
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩

theorem f_c0 (C : Coord B Cong k c x y) (u : f_Y k x y) {p : X}
    (hp : x p ^ 2 + y p ^ 2 = u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) : c p = u.a0 :=
  f_sq (C.c_pos p) u.pos (by linear_combination C.norm p - u.norm - k * hp)

theorem f_pair (C : Coord B Cong k c x y) (u v : f_Y k x y) : ∃ p q, f_G c u v p q := by
  obtain ⟨r1, h1⟩ := C.pyth u.a1 u.a2
  obtain ⟨r, hr⟩ := C.pyth r1 u.a3
  obtain ⟨P, hP⟩ := u.rad
  obtain ⟨Q, hQ⟩ := v.rad
  by_cases h0 : r = 0
  · obtain ⟨z1, z2, z3⟩ := f_three (a := u.a1) (b := u.a2) (d := u.a3)
      (by rw [h0] at hr; linear_combination -hr - h1)
    obtain ⟨p, hx, hy⟩ := C.rot P 0 0 (by rw [hP, z1, z2, z3]; ring)
    have hp : x p ^ 2 + y p ^ 2 = u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2 := by rw [hx, hy, z1, z2, z3]; ring
    exact ⟨p, Q, f_c0 C u hp, f_c0 C v hQ, hp, hQ, by rw [hx, hy, z1, z2, z3]; ring⟩
  · obtain ⟨s1, h2⟩ := C.pyth (u.a1 * v.a2 - u.a2 * v.a1) (u.a1 * v.a3 - u.a3 * v.a1)
    obtain ⟨s, hs⟩ := C.pyth s1 (u.a2 * v.a3 - u.a3 * v.a2)
    obtain ⟨p, hx, hy⟩ := C.rot P r 0 (by rw [hP]; linear_combination hr + h1)
    obtain ⟨q, hx', hy'⟩ := C.rot Q ((u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3) / r) (s / r) (by
      rw [hQ]; field_simp
      linear_combination hs + h2 - (v.a1 ^ 2 + v.a2 ^ 2 + v.a3 ^ 2) * (hr + h1))
    have hp : x p ^ 2 + y p ^ 2 = u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2 := by
      rw [hx, hy]; linear_combination hr + h1
    have hq : x q ^ 2 + y q ^ 2 = v.a1 ^ 2 + v.a2 ^ 2 + v.a3 ^ 2 := by
      rw [hx', hy']; field_simp
      linear_combination hs + h2 - (v.a1 ^ 2 + v.a2 ^ 2 + v.a3 ^ 2) * (hr + h1)
    exact ⟨p, q, f_c0 C u hp, f_c0 C v hq, hp, hq, by rw [hx, hy, hx', hy']; field_simp; ring⟩

theorem f_comb (C : Coord B Cong k c x y) {u v : f_Y k x y} {p q : X} (G : f_G c u v p q) {l m : K} {n : X}
    (h0 : c n = l * c p + m * c q) (h1 : x n = l * x p + m * x q) (h2 : y n = l * y p + m * y q) :
    ∃ w : f_Y k x y, w.a0 = l * u.a0 + m * v.a0 ∧ w.a1 = l * u.a1 + m * v.a1 ∧
      w.a2 = l * u.a2 + m * v.a2 ∧ w.a3 = l * u.a3 + m * v.a3 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := G
  have hr : x n ^ 2 + y n ^ 2 = (l * u.a1 + m * v.a1) ^ 2 + (l * u.a2 + m * v.a2) ^ 2 +
      (l * u.a3 + m * v.a3) ^ 2 := by
    rw [h1, h2]; linear_combination l ^ 2 * g3 + m ^ 2 * g4 + 2 * l * m * g5
  have hc : c n = l * u.a0 + m * v.a0 := by rw [h0, g1, g2]
  refine ⟨⟨l * u.a0 + m * v.a0, l * u.a1 + m * v.a1, l * u.a2 + m * v.a2, l * u.a3 + m * v.a3,
    ?_, ?_, n, hr⟩, rfl, rfl, rfl, rfl⟩
  · rw [← hc]; exact C.c_pos n
  · rw [← hc, ← hr]; exact C.norm n

theorem f_EG {u v : f_Y k x y} {p q : X} (G : f_G c u v p q) : f_E u v =
    (x p * c q - x q * c p) ^ 2 + (y p * c q - y q * c p) ^ 2 + k * (x p * y q - y p * x q) ^ 2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := G
  rw [g1, g2, f_E]
  linear_combination -(v.a0 ^ 2 * g3 + u.a0 ^ 2 * g4 - 2 * u.a0 * v.a0 * g5 +
    k * ((x q ^ 2 + y q ^ 2) * g3 + (u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) * g4 -
      (x p * x q + y p * y q + (u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3)) * g5))

theorem f_F_pos (C : Coord B Cong k c x y) (u v : f_Y k x y) : 0 < f_F u v := by
  obtain ⟨p, q, g1, g2, g3, g4, g5⟩ := f_pair C u v
  have h := C.form_pos p q
  rwa [g1, g2, g5] at h

theorem f_FE (u v : f_Y k x y) : f_F u v ^ 2 = 1 - k * f_E u v := by
  rw [f_F, f_E]
  linear_combination (v.a0 ^ 2 + k * (v.a1 ^ 2 + v.a2 ^ 2 + v.a3 ^ 2)) * u.norm + v.norm

theorem f_F_eq (C : Coord B Cong k c x y) {u v u' v' : f_Y k x y} (e : f_E u v = f_E u' v') :
    f_F u v = f_F u' v' :=
  f_sq (f_F_pos C u v) (f_F_pos C u' v') (by rw [f_FE, f_FE, e])

theorem f_E_zero (h : IsTarskiPlane B Cong) (C : Coord B Cong k c x y) {u v : f_Y k x y}
    (e : f_E u v = 0) : u = v := by
  obtain ⟨p, q, G⟩ := f_pair C u v
  have h1 : p = q := h.cong_identity p q p ((C.cong p q p p).2 (by rw [← f_EG G, e]; ring))
  subst h1
  obtain ⟨g1, g2, g3, g4, g5⟩ := G
  obtain ⟨z1, z2, z3⟩ := f_three (a := u.a1 - v.a1) (b := u.a2 - v.a2) (d := u.a3 - v.a3)
    (by linear_combination 2 * g5 - g3 - g4)
  exact f_ext (g1.symm.trans g2) (by linarith) (by linarith) (by linarith)

theorem f_cone (C : Coord B Cong k c x y) (u v : f_Y k x y) {l m : K} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hs : 0 < l + m) : ∃ (t : K) (w : f_Y k x y), 0 < t ∧ t * w.a0 = l * u.a0 + m * v.a0 ∧
      t * w.a1 = l * u.a1 + m * v.a1 ∧ t * w.a2 = l * u.a2 + m * v.a2 ∧
      t * w.a3 = l * u.a3 + m * v.a3 := by
  obtain ⟨p, q, G⟩ := f_pair C u v
  obtain ⟨t, n, ht, h0, h1, h2⟩ := C.cone p q l m hl hm hs
  have ht' := ht.ne'
  obtain ⟨w, w0, w1, w2, w3⟩ := f_comb C G (l := l / t) (m := m / t) (n := n)
    (by field_simp; linear_combination h0) (by field_simp; linear_combination h1)
    (by field_simp; linear_combination h2)
  exact ⟨t, w, ht, by rw [w0]; field_simp, by rw [w1]; field_simp, by rw [w2]; field_simp,
    by rw [w3]; field_simp⟩

/-- a multiple of a point is the point itself -/
theorem f_mul {u v : f_Y k x y} {l : K} (h0 : u.a0 = l * v.a0) (h1 : u.a1 = l * v.a1)
    (h2 : u.a2 = l * v.a2) (h3 : u.a3 = l * v.a3) : u = v := by
  have e := u.norm
  have hl : 0 < l := by
    have h4 := u.pos
    rw [h0] at h4
    exact pos_of_mul_pos_left h4 v.pos.le
  rw [h0, h1, h2, h3] at e
  have h5 : l = 1 := f_sq hl one_pos (by linear_combination e - l ^ 2 * v.norm)
  rw [h5, one_mul] at h0 h1 h2 h3
  exact f_ext h0 h1 h2 h3

theorem f_seg0 (h : IsTarskiPlane B Cong) (C : Coord B Cong k c x y) (q a b d : f_Y k x y)
    (hqa : q ≠ a) : ∃ w, f_B q a w ∧ f_E a w = f_E b d := by
  obtain ⟨q1, a1, G⟩ := f_pair C q a
  obtain ⟨b1, d1, G'⟩ := f_pair C b d
  obtain ⟨n, hn, hc⟩ := h.segment_construction q1 a1 b1 d1
  obtain ⟨l, m, hl, hm, e0, e1, e2⟩ := (C.bet q1 a1 n).1 hn
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0] at e0 e1 e2
    exact hqa (f_E_zero h C (by rw [f_EG G, e0, e1, e2]; ring))
  have n0 : c n = (-l / m) * c q1 + (1 / m) * c a1 := by field_simp; linear_combination -e0
  have n1 : x n = (-l / m) * x q1 + (1 / m) * x a1 := by field_simp; linear_combination -e1
  have n2 : y n = (-l / m) * y q1 + (1 / m) * y a1 := by field_simp; linear_combination -e2
  obtain ⟨w, w0, w1, w2, w3⟩ := f_comb C G n0 n1 n2
  refine ⟨w, ⟨l, m, hl, hm, by rw [w0]; field_simp; ring, by rw [w1]; field_simp; ring,
    by rw [w2]; field_simp; ring, by rw [w3]; field_simp; ring⟩, ?_⟩
  have h1 : f_E a w = (l / m) ^ 2 * f_E q a := by
    simp only [f_E, w0, w1, w2, w3]; ring
  rw [h1, f_EG G', ← (C.cong a1 n b1 d1).1 hc, f_EG G, n0, n1, n2]; ring

/-- the embedding -/
def f_emb (C : Coord B Cong k c x y) (p : X) : f_Y k x y :=
  ⟨c p, x p, y p, 0, C.c_pos p, by linear_combination C.norm p, p, by ring⟩

theorem f_ne (C : Coord B Cong k c x y) (a : f_Y k x y) : ∃ q : f_Y k x y, q ≠ a := by
  obtain ⟨p, hp⟩ := C.nontriv
  obtain ⟨q, h1, h2⟩ := C.rot p (-x p) (-y p) (by ring)
  by_cases h3 : f_emb C p = a
  · refine ⟨f_emb C q, fun h4 => hp ?_⟩
    have h5 := h3.trans h4.symm
    simp only [f_emb, f_Y.mk.injEq] at h5
    have h6 : x p = 0 := by linarith [h5.2.1]
    have h7 : y p = 0 := by linarith [h5.2.2.1]
    rw [h6, h7]; ring
  · exact ⟨_, h3⟩

theorem f_seg (h : IsTarskiPlane B Cong) (C : Coord B Cong k c x y) (q a b d : f_Y k x y) :
    ∃ w, f_B q a w ∧ f_E a w = f_E b d := by
  by_cases hq : q = a
  · obtain ⟨q', hq'⟩ := f_ne C a
    obtain ⟨w, -, hw⟩ := f_seg0 h C q' a b d hq'
    exact ⟨w, ⟨1, 0, zero_le_one, le_rfl, by rw [hq]; ring, by rw [hq]; ring, by rw [hq]; ring,
      by rw [hq]; ring⟩, hw⟩
  · exact f_seg0 h C q a b d hq

theorem f_pasch (C : Coord B Cong k c x y) (a b d p q : f_Y k x y) (h1 : f_B a p d) (h2 : f_B b q d) :
    ∃ w, f_B p w b ∧ f_B q w a := by
  obtain ⟨l, m, hl, hm, p0, p1, p2, p3⟩ := h1
  obtain ⟨l', m', hl', hm', q0, q1, q2, q3⟩ := h2
  by_cases h0 : m' = 0
  · subst h0
    have e : q = b := f_mul (l := l') (by linear_combination q0) (by linear_combination q1)
      (by linear_combination q2) (by linear_combination q3)
    exact ⟨b, ⟨0, 1, le_rfl, zero_le_one, by ring, by ring, by ring, by ring⟩,
      ⟨1, 0, zero_le_one, le_rfl, by rw [e]; ring, by rw [e]; ring, by rw [e]; ring, by rw [e]; ring⟩⟩
  · have hp : 0 < m' := lt_of_le_of_ne hm' (Ne.symm h0)
    have hs : 0 ≤ m * l' := mul_nonneg hm hl'
    obtain ⟨t, w, ht, w0, w1, w2, w3⟩ := f_cone C p b hm' hs (by linarith)
    have ht' := ht.ne'
    refine ⟨w, ⟨m' / t, m * l' / t, div_nonneg hm' ht.le, div_nonneg hs ht.le, ?_, ?_, ?_, ?_⟩,
      ⟨m / t, m' * l / t, div_nonneg hm ht.le, div_nonneg (mul_nonneg hm' hl) ht.le, ?_, ?_, ?_, ?_⟩⟩
    · field_simp; linear_combination w0
    · field_simp; linear_combination w1
    · field_simp; linear_combination w2
    · field_simp; linear_combination w3
    · field_simp; linear_combination w0 + m' * p0 - m * q0
    · field_simp; linear_combination w1 + m' * p1 - m * q1
    · field_simp; linear_combination w2 + m' * p2 - m * q2
    · field_simp; linear_combination w3 + m' * p3 - m * q3

/-- outer point as a combination, with the coefficients determined by the lengths -/
theorem f_out {a b d : f_Y k x y} (hab : a ≠ b) (hb : f_B a b d) : ∃ s t : K, 0 ≤ t ∧
    s = f_F b d + t * f_F a b ∧ t ^ 2 * f_E a b = f_E b d ∧ d.a0 = s * b.a0 - t * a.a0 ∧
    d.a1 = s * b.a1 - t * a.a1 ∧ d.a2 = s * b.a2 - t * a.a2 ∧ d.a3 = s * b.a3 - t * a.a3 := by
  obtain ⟨l, m, hl, hm, e0, e1, e2, e3⟩ := hb
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0] at e0 e1 e2 e3
    exact hab (f_mul (l := l) (by linear_combination e0) (by linear_combination e1)
      (by linear_combination e2) (by linear_combination e3)).symm
  have d0 : d.a0 = 1 / m * b.a0 - l / m * a.a0 := by field_simp; linear_combination -e0
  have d1 : d.a1 = 1 / m * b.a1 - l / m * a.a1 := by field_simp; linear_combination -e1
  have d2 : d.a2 = 1 / m * b.a2 - l / m * a.a2 := by field_simp; linear_combination -e2
  have d3 : d.a3 = 1 / m * b.a3 - l / m * a.a3 := by field_simp; linear_combination -e3
  refine ⟨1 / m, l / m, div_nonneg hl hm, ?_, ?_, d0, d1, d2, d3⟩
  · simp only [f_F, d0, d1, d2, d3]; linear_combination (-(1 / m)) * b.norm
  · simp only [f_E, d0, d1, d2, d3]; ring

theorem f_a0 (hk : k = 0) (u : f_Y k x y) : u.a0 = 1 :=
  f_sq u.pos one_pos (by linear_combination u.norm - (u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) * hk)

theorem f_stew (hk : k = 0) {a b e d : f_Y k x y} {s t : K} (e0 : e.a0 = s * b.a0 - t * a.a0)
    (e1 : e.a1 = s * b.a1 - t * a.a1) (e2 : e.a2 = s * b.a2 - t * a.a2) (e3 : e.a3 = s * b.a3 - t * a.a3) :
    f_E e d = s * f_E b d - t * f_E a d + s * t * f_E a b := by
  rw [f_a0 hk, f_a0 hk, f_a0 hk] at e0
  have hs : s = 1 + t := by linear_combination -e0
  simp only [f_E, e1, e2, e3, f_a0 hk, hk, hs]; ring

theorem f_five (h : IsTarskiPlane B Cong) (C : Coord B Cong k c x y) (a b e d a' b' e' d' : f_Y k x y)
    (hab : a ≠ b) (hb : f_B a b e) (hb' : f_B a' b' e') (h1 : f_E a b = f_E a' b')
    (h2 : f_E b e = f_E b' e') (h3 : f_E a d = f_E a' d') (h4 : f_E b d = f_E b' d') :
    f_E e d = f_E e' d' := by
  have hn : f_E a b ≠ 0 := fun h0 => hab (f_E_zero h C h0)
  have hab' : a' ≠ b' := by
    intro h0
    apply hn
    rw [h1, h0, f_E]; ring
  obtain ⟨s, t, ht, hs, hE, e0, e1, e2, e3⟩ := f_out hab hb
  obtain ⟨s', t', ht', hs', hE', e0', e1', e2', e3'⟩ := f_out hab' hb'
  have ht2 : t = t' := by
    have h5 : f_E a b * ((t - t') * (t + t')) = 0 := by
      rw [← h1, ← h2] at hE'
      linear_combination hE - hE'
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hn) with h6 | h6
    · linarith
    · linarith
  subst ht2
  have hs2 : s = s' := by rw [hs, hs', f_F_eq C h1, f_F_eq C h2]
  subst hs2
  by_cases hk : k = 0
  · rw [f_stew hk e0 e1 e2 e3, f_stew hk e0' e1' e2' e3', h1, h3, h4]
  · have h5 : f_F e d = s * f_F b d - t * f_F a d := by simp only [f_F, e0, e1, e2, e3]; ring
    have h6 : f_F e' d' = s * f_F b' d' - t * f_F a' d' := by simp only [f_F, e0', e1', e2', e3']; ring
    have h7 : f_F e d = f_F e' d' := by rw [h5, h6, f_F_eq C h3, f_F_eq C h4]
    have h8 := f_FE e d
    rw [h7, f_FE] at h8
    exact mul_left_cancel₀ hk (by linear_combination h8)

/-- three vectors of the plane are dependent -/
theorem f_dep2 (a b d a' b' d' : K) : ∃ l m n : K, (l ≠ 0 ∨ m ≠ 0 ∨ n ≠ 0) ∧
    l * a + m * b + n * d = 0 ∧ l * a' + m * b' + n * d' = 0 := by
  by_cases h1 : a * b' - a' * b = 0
  · by_cases h2 : a = 0
    · by_cases h3 : a' = 0
      · exact ⟨1, 0, 0, Or.inl one_ne_zero, by rw [h2]; ring, by rw [h3]; ring⟩
      · exact ⟨b', -a', 0, Or.inr (Or.inl (neg_ne_zero.2 h3)), by linear_combination h1, by ring⟩
    · exact ⟨b, -a, 0, Or.inr (Or.inl (neg_ne_zero.2 h2)), by ring, by linear_combination -h1⟩
  · exact ⟨b * d' - b' * d, d * a' - d' * a, a * b' - a' * b, Or.inr (Or.inr h1), by ring, by ring⟩

def f_D (a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 : K) : Prop := ∃ l m n : K, (l ≠ 0 ∨ m ≠ 0 ∨ n ≠ 0) ∧
    l * a0 + m * b0 + n * d0 = 0 ∧ l * a1 + m * b1 + n * d1 = 0 ∧
    l * a2 + m * b2 + n * d2 = 0 ∧ l * a3 + m * b3 + n * d3 = 0

theorem f_dep3 {l0 l1 l2 l3 m0 m1 m2 m3 a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 : K} (hl : l0 ≠ 0)
    (la : a0 * l0 + a1 * l1 + a2 * l2 + a3 * l3 = 0) (lb : b0 * l0 + b1 * l1 + b2 * l2 + b3 * l3 = 0)
    (ld : d0 * l0 + d1 * l1 + d2 * l2 + d3 * l3 = 0) (ma : a0 * m0 + a1 * m1 + a2 * m2 + a3 * m3 = 0)
    (mb : b0 * m0 + b1 * m1 + b2 * m2 + b3 * m3 = 0) (md : d0 * m0 + d1 * m1 + d2 * m2 + d3 * m3 = 0)
    (hm : l0 * m1 - m0 * l1 ≠ 0) : f_D a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 := by
  obtain ⟨l, m, n, hz, h2, h3⟩ := f_dep2 a2 b2 d2 a3 b3 d3
  have h1 : l * a1 + m * b1 + n * d1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hm
    linear_combination l0 * (l * ma + m * mb + n * md) - m0 * (l * la + m * lb + n * ld) -
      (l0 * m2 - m0 * l2) * h2 - (l0 * m3 - m0 * l3) * h3
  refine ⟨l, m, n, hz, ?_, h1, h2, h3⟩
  refine (mul_eq_zero.1 ?_).resolve_left hl
  linear_combination l * la + m * lb + n * ld - l1 * h1 - l2 * h2 - l3 * h3

theorem f_dep4 {l0 l1 l2 l3 m0 m1 m2 m3 a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 : K} (hl : l0 ≠ 0)
    (la : a0 * l0 + a1 * l1 + a2 * l2 + a3 * l3 = 0) (lb : b0 * l0 + b1 * l1 + b2 * l2 + b3 * l3 = 0)
    (ld : d0 * l0 + d1 * l1 + d2 * l2 + d3 * l3 = 0) (ma : a0 * m0 + a1 * m1 + a2 * m2 + a3 * m3 = 0)
    (mb : b0 * m0 + b1 * m1 + b2 * m2 + b3 * m3 = 0) (md : d0 * m0 + d1 * m1 + d2 * m2 + d3 * m3 = 0) :
    (∃ t : K, m0 = t * l0 ∧ m1 = t * l1 ∧ m2 = t * l2 ∧ m3 = t * l3) ∨
    f_D a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 := by
  by_cases h1 : l0 * m1 - m0 * l1 = 0
  · by_cases h2 : l0 * m2 - m0 * l2 = 0
    · by_cases h3 : l0 * m3 - m0 * l3 = 0
      · exact Or.inl ⟨m0 / l0, by field_simp, by field_simp; linear_combination h1,
          by field_simp; linear_combination h2, by field_simp; linear_combination h3⟩
      · obtain ⟨l, m, n, hz, e0, e3, e1, e2⟩ := f_dep3 (l1 := l3) (l2 := l1) (l3 := l2) (m1 := m3)
          (m2 := m1) (m3 := m2)
            (a0 := a0) (a1 := a3) (a2 := a1) (a3 := a2) (b0 := b0) (b1 := b3) (b2 := b1) (b3 := b2) (d0 := d0) (d1 := d3) (d2 := d1) (d3 := d2) hl (by linear_combination la) (by linear_combination lb)
          (by linear_combination ld) (by linear_combination ma) (by linear_combination mb)
          (by linear_combination md) h3
        exact Or.inr ⟨l, m, n, hz, e0, e1, e2, e3⟩
    · obtain ⟨l, m, n, hz, e0, e2, e1, e3⟩ := f_dep3 (l1 := l2) (l2 := l1) (l3 := l3) (m1 := m2)
        (m2 := m1) (m3 := m3)
            (a0 := a0) (a1 := a2) (a2 := a1) (a3 := a3) (b0 := b0) (b1 := b2) (b2 := b1) (b3 := b3) (d0 := d0) (d1 := d2) (d2 := d1) (d3 := d3) hl (by linear_combination la) (by linear_combination lb)
        (by linear_combination ld) (by linear_combination ma) (by linear_combination mb)
        (by linear_combination md) h2
      exact Or.inr ⟨l, m, n, hz, e0, e1, e2, e3⟩
  · exact Or.inr (f_dep3 hl la lb ld ma mb md h1)

theorem f_dep {l0 l1 l2 l3 m0 m1 m2 m3 a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 : K}
    (hl : l0 ≠ 0 ∨ l1 ≠ 0 ∨ l2 ≠ 0 ∨ l3 ≠ 0)
    (la : a0 * l0 + a1 * l1 + a2 * l2 + a3 * l3 = 0) (lb : b0 * l0 + b1 * l1 + b2 * l2 + b3 * l3 = 0)
    (ld : d0 * l0 + d1 * l1 + d2 * l2 + d3 * l3 = 0) (ma : a0 * m0 + a1 * m1 + a2 * m2 + a3 * m3 = 0)
    (mb : b0 * m0 + b1 * m1 + b2 * m2 + b3 * m3 = 0) (md : d0 * m0 + d1 * m1 + d2 * m2 + d3 * m3 = 0) :
    (∃ t : K, m0 = t * l0 ∧ m1 = t * l1 ∧ m2 = t * l2 ∧ m3 = t * l3) ∨
    f_D a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 := by
  rcases hl with h | h | h | h
  · exact f_dep4 h la lb ld ma mb md
  · rcases f_dep4 (l1 := l0) (l2 := l2) (l3 := l3) (m0 := m1) (m1 := m0) (m2 := m2) (m3 := m3)
            (a0 := a1) (a1 := a0) (a2 := a2) (a3 := a3) (b0 := b1) (b1 := b0) (b2 := b2) (b3 := b3) (d0 := d1) (d1 := d0) (d2 := d2) (d3 := d3) h
      (by linear_combination la) (by linear_combination lb) (by linear_combination ld)
      (by linear_combination ma) (by linear_combination mb) (by linear_combination md) with
      ⟨t, e1, e0, e2, e3⟩ | ⟨l, m, n, hz, e1, e0, e2, e3⟩
    · exact Or.inl ⟨t, e0, e1, e2, e3⟩
    · exact Or.inr ⟨l, m, n, hz, e0, e1, e2, e3⟩
  · rcases f_dep4 (l1 := l0) (l2 := l1) (l3 := l3) (m0 := m2) (m1 := m0) (m2 := m1) (m3 := m3)
            (a0 := a2) (a1 := a0) (a2 := a1) (a3 := a3) (b0 := b2) (b1 := b0) (b2 := b1) (b3 := b3) (d0 := d2) (d1 := d0) (d2 := d1) (d3 := d3) h
      (by linear_combination la) (by linear_combination lb) (by linear_combination ld)
      (by linear_combination ma) (by linear_combination mb) (by linear_combination md) with
      ⟨t, e2, e0, e1, e3⟩ | ⟨l, m, n, hz, e2, e0, e1, e3⟩
    · exact Or.inl ⟨t, e0, e1, e2, e3⟩
    · exact Or.inr ⟨l, m, n, hz, e0, e1, e2, e3⟩
  · rcases f_dep4 (l1 := l0) (l2 := l1) (l3 := l2) (m0 := m3) (m1 := m0) (m2 := m1) (m3 := m2)
            (a0 := a3) (a1 := a0) (a2 := a1) (a3 := a2) (b0 := b3) (b1 := b0) (b2 := b1) (b3 := b2) (d0 := d3) (d1 := d0) (d2 := d1) (d3 := d2) h
      (by linear_combination la) (by linear_combination lb) (by linear_combination ld)
      (by linear_combination ma) (by linear_combination mb) (by linear_combination md) with
      ⟨t, e3, e0, e1, e2⟩ | ⟨l, m, n, hz, e3, e0, e1, e2⟩
    · exact Or.inl ⟨t, e0, e1, e2, e3⟩
    · exact Or.inr ⟨l, m, n, hz, e0, e1, e2, e3⟩

theorem f_col1 {a b d : f_Y k x y} {l m n : K} (hl : l ≤ 0) (hm : 0 < m) (hn : n ≤ 0)
    (h0 : l * a.a0 + m * b.a0 + n * d.a0 = 0) (h1 : l * a.a1 + m * b.a1 + n * d.a1 = 0)
    (h2 : l * a.a2 + m * b.a2 + n * d.a2 = 0) (h3 : l * a.a3 + m * b.a3 + n * d.a3 = 0) :
    f_B a b d := by
  have hm' := hm.ne'
  refine ⟨-l / m, -n / m, div_nonneg (by linarith) hm.le, div_nonneg (by linarith) hm.le, ?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination h0
  · field_simp; linear_combination h1
  · field_simp; linear_combination h2
  · field_simp; linear_combination h3

/-- a dependence with a positive coefficient and a nonpositive one -/
theorem f_col2 {a b d : f_Y k x y} {l m n : K} (hm : 0 < m)
    (h0 : l * a.a0 + m * b.a0 + n * d.a0 = 0) (h1 : l * a.a1 + m * b.a1 + n * d.a1 = 0)
    (h2 : l * a.a2 + m * b.a2 + n * d.a2 = 0) (h3 : l * a.a3 + m * b.a3 + n * d.a3 = 0) :
    Col f_B a b d := by
  have pb := mul_pos hm b.pos
  rcases le_or_gt l 0 with hl | hl
  · rcases le_or_gt n 0 with hn | hn
    · exact Or.inl (f_col1 hl hm hn h0 h1 h2 h3)
    · have pd := mul_pos hn d.pos
      have hl' : 0 < -l := by
        rcases hl.lt_or_eq with h4 | h4
        · linarith
        · rw [h4] at h0; linarith
      exact Or.inr (Or.inr (f_col1 (l := -n) (m := -l) (n := -m) (by linarith) hl' (by linarith)
        (by linear_combination -h0) (by linear_combination -h1) (by linear_combination -h2)
        (by linear_combination -h3)))
  · have pa := mul_pos hl a.pos
    have hn' : 0 < -n := by
      by_contra h4
      have := mul_nonneg (show 0 ≤ n by linarith) d.pos.le
      linarith
    exact Or.inr (Or.inl (f_col1 (l := -m) (m := -n) (n := -l) (by linarith) hn' (by linarith)
      (by linear_combination -h0) (by linear_combination -h1) (by linear_combination -h2)
      (by linear_combination -h3)))

theorem f_col {a b d : f_Y k x y}
    (h : f_D a.a0 a.a1 a.a2 a.a3 b.a0 b.a1 b.a2 b.a3 d.a0 d.a1 d.a2 d.a3) : Col f_B a b d := by
  obtain ⟨l, m, n, hz, h0, h1, h2, h3⟩ := h
  have rot : Col f_B b d a → Col f_B a b d := by
    rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  rcases lt_trichotomy m 0 with hm | hm | hm
  · exact f_col2 (l := -l) (m := -m) (n := -n) (by linarith) (by linear_combination -h0)
      (by linear_combination -h1) (by linear_combination -h2) (by linear_combination -h3)
  · rcases lt_trichotomy n 0 with hn | hn | hn
    · exact rot (f_col2 (l := -m) (m := -n) (n := -l) (by linarith) (by linear_combination -h0)
        (by linear_combination -h1) (by linear_combination -h2) (by linear_combination -h3))
    · rw [hm, hn] at h0
      rcases hz with h4 | h4 | h4
      · exact absurd (by linear_combination h0) (mul_ne_zero h4 a.pos.ne')
      · exact absurd hm h4
      · exact absurd hn h4
    · exact rot (f_col2 (l := m) (m := n) (n := l) hn (by linear_combination h0)
        (by linear_combination h1) (by linear_combination h2) (by linear_combination h3))
  · exact f_col2 hm h0 h1 h2 h3

/-- `r` on the line `p q` at parameter `t`, with `N` the squared chord: only the two ends occur -/
theorem f_end {p q r : f_Y k x y} (hpr : p ≠ r) (hqr : q ≠ r) {t N : K} (hN : N ≠ 0)
    (e : (t ^ 2 - t) * N = 0) (h0 : p.a0 - r.a0 = t * (p.a0 - q.a0)) (h1 : p.a1 - r.a1 = t * (p.a1 - q.a1))
    (h2 : p.a2 - r.a2 = t * (p.a2 - q.a2)) (h3 : p.a3 - r.a3 = t * (p.a3 - q.a3)) : False := by
  have h4 : t * (t - 1) = 0 := by
    have := (mul_eq_zero.1 e).resolve_right hN
    linear_combination this
  rcases mul_eq_zero.1 h4 with h5 | h5
  · rw [h5] at h0 h1 h2 h3
    exact hpr (f_ext (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
      (by linear_combination h3))
  · have h6 : t = 1 := by linear_combination h5
    rw [h6] at h0 h1 h2 h3
    exact hqr (f_ext (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
      (by linear_combination h3))

theorem f_upper (h : IsTarskiPlane B Cong) (C : Coord B Cong k c x y) (a b d p q r : f_Y k x y)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (a1 : f_E a p = f_E a q) (a2 : f_E a p = f_E a r)
    (b1 : f_E b p = f_E b q) (b2 : f_E b p = f_E b r) (d1 : f_E d p = f_E d q) (d2 : f_E d p = f_E d r) :
    Col f_B a b d := by
  by_cases hk : k = 0
  · have key : ∀ a p q : f_Y k x y, f_E a p = f_E a q → a.a0 * (q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2 -
        (p.a1 ^ 2 + p.a2 ^ 2 + p.a3 ^ 2)) + a.a1 * (2 * (p.a1 - q.a1)) + a.a2 * (2 * (p.a2 - q.a2)) +
        a.a3 * (2 * (p.a3 - q.a3)) = 0 := by
      intro a p q e
      simp only [f_E, f_a0 hk, hk] at e
      rw [f_a0 hk]
      linear_combination -e
    have hN : (p.a1 - q.a1) ^ 2 + (p.a2 - q.a2) ^ 2 + (p.a3 - q.a3) ^ 2 ≠ 0 := by
      intro h0
      obtain ⟨z1, z2, z3⟩ := f_three h0
      exact hpq (f_ext (by rw [f_a0 hk, f_a0 hk]) (by linarith) (by linarith) (by linarith))
    have hz : q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2 - (p.a1 ^ 2 + p.a2 ^ 2 + p.a3 ^ 2) ≠ 0 ∨ 2 * (p.a1 - q.a1) ≠ 0 ∨
        2 * (p.a2 - q.a2) ≠ 0 ∨ 2 * (p.a3 - q.a3) ≠ 0 := by
      by_contra h0
      push Not at h0
      obtain ⟨-, z1, z2, z3⟩ := h0
      exact hpq (f_ext (by rw [f_a0 hk, f_a0 hk]) (by linarith) (by linarith) (by linarith))
    rcases f_dep hz (key a p q a1) (key b p q b1) (key d p q d1) (key a p r a2) (key b p r b2)
      (key d p r d2) with ⟨t, e0, e1, e2, e3⟩ | h0
    · have e1' : p.a1 - r.a1 = t * (p.a1 - q.a1) := by linear_combination e1 / 2
      have e2' : p.a2 - r.a2 = t * (p.a2 - q.a2) := by linear_combination e2 / 2
      have e3' : p.a3 - r.a3 = t * (p.a3 - q.a3) := by linear_combination e3 / 2
      refine (f_end hpr hqr hN ?_ (by simp only [f_a0 hk]; ring) e1' e2' e3').elim
      have r1 : r.a1 = p.a1 - t * (p.a1 - q.a1) := by linear_combination -e1'
      have r2 : r.a2 = p.a2 - t * (p.a2 - q.a2) := by linear_combination -e2'
      have r3 : r.a3 = p.a3 - t * (p.a3 - q.a3) := by linear_combination -e3'
      rw [r1, r2, r3] at e0
      linear_combination e0
    · exact f_col h0
  · have key : ∀ a p q : f_Y k x y, f_E a p = f_E a q → a.a0 * (p.a0 - q.a0) + a.a1 * (k * (p.a1 - q.a1)) +
        a.a2 * (k * (p.a2 - q.a2)) + a.a3 * (k * (p.a3 - q.a3)) = 0 := by
      intro a p q e
      have e' := f_F_eq C e
      simp only [f_F] at e'
      linear_combination e'
    have hN : 1 - f_F p q ≠ 0 := by
      intro h0
      have h1 : f_F p q = 1 := by linear_combination -h0
      have h2 := f_FE p q
      rw [h1] at h2
      have h3 : k * f_E p q = 0 := by linear_combination h2
      exact hpq (f_E_zero h C ((mul_eq_zero.1 h3).resolve_left hk))
    have hz : p.a0 - q.a0 ≠ 0 ∨ k * (p.a1 - q.a1) ≠ 0 ∨ k * (p.a2 - q.a2) ≠ 0 ∨ k * (p.a3 - q.a3) ≠ 0 := by
      by_contra h0
      push Not at h0
      obtain ⟨z0, z1, z2, z3⟩ := h0
      have z1' := (mul_eq_zero.1 z1).resolve_left hk
      have z2' := (mul_eq_zero.1 z2).resolve_left hk
      have z3' := (mul_eq_zero.1 z3).resolve_left hk
      exact hpq (f_ext (by linarith) (by linarith) (by linarith) (by linarith))
    rcases f_dep hz (key a p q a1) (key b p q b1) (key d p q d1) (key a p r a2) (key b p r b2)
      (key d p r d2) with ⟨t, e0, e1, e2, e3⟩ | h0
    · have e1' : p.a1 - r.a1 = t * (p.a1 - q.a1) := mul_left_cancel₀ hk (by linear_combination e1)
      have e2' : p.a2 - r.a2 = t * (p.a2 - q.a2) := mul_left_cancel₀ hk (by linear_combination e2)
      have e3' : p.a3 - r.a3 = t * (p.a3 - q.a3) := mul_left_cancel₀ hk (by linear_combination e3)
      refine (f_end hpr hqr hN ?_ e0 e1' e2' e3').elim
      have r0 : r.a0 = p.a0 - t * (p.a0 - q.a0) := by linear_combination -e0
      have r1 : r.a1 = p.a1 - t * (p.a1 - q.a1) := by linear_combination -e1'
      have r2 : r.a2 = p.a2 - t * (p.a2 - q.a2) := by linear_combination -e2'
      have r3 : r.a3 = p.a3 - t * (p.a3 - q.a3) := by linear_combination -e3'
      have hr := r.norm
      rw [r0, r1, r2, r3] at hr
      rw [f_F]
      linear_combination hr / 2 - (1 - t) ^ 2 / 2 * p.norm - t ^ 2 / 2 * q.norm
    · exact f_col h0

theorem f_emb_B (C : Coord B Cong k c x y) (p q r : X) :
    B p q r ↔ f_B (f_emb C p) (f_emb C q) (f_emb C r) := by
  rw [C.bet]; simp [f_B, f_emb]

theorem f_emb_Cong (C : Coord B Cong k c x y) (p q r s : X) :
    Cong p q r s ↔ f_E (f_emb C p) (f_emb C q) = f_E (f_emb C r) (f_emb C s) := by
  rw [C.cong]; simp only [f_E, f_emb]
  constructor
  · intro e; linear_combination e
  · intro e; linear_combination e

theorem f_lower (h : IsTarskiPlane B Cong) (C : Coord B Cong k c x y) : ∃ a b d p q : f_Y k x y, p ≠ q ∧
    f_E a p = f_E a q ∧ f_E b p = f_E b q ∧ f_E d p = f_E d q ∧ ¬ Col f_B a b d := by
  obtain ⟨a, b, d, hn⟩ := h.lower_dim
  obtain ⟨p, hp⟩ := C.nontriv
  obtain ⟨e, he⟩ := C.pyth (x p) (y p)
  have key : ∀ a : X, ∀ u v : f_Y k x y, u.a0 = v.a0 → u.a1 = 0 → u.a2 = 0 → v.a1 = 0 → v.a2 = 0 →
      u.a3 = -v.a3 → f_E (f_emb C a) u = f_E (f_emb C a) v := by
    intro a u v h0 h1 h2 h3 h4 h5
    simp only [f_E, f_emb, h0, h1, h2, h3, h4, h5]; ring
  let u : f_Y k x y := ⟨c p, 0, 0, e, C.c_pos p, by linear_combination C.norm p + k * he, p,
    by linear_combination -he⟩
  let v : f_Y k x y := ⟨c p, 0, 0, -e, C.c_pos p, by linear_combination C.norm p + k * he, p,
    by linear_combination -he⟩
  have huv : ∀ a : X, f_E (f_emb C a) u = f_E (f_emb C a) v := fun a =>
    key a u v rfl rfl rfl rfl rfl (neg_neg e).symm
  refine ⟨f_emb C a, f_emb C b, f_emb C d, u, v, ?_, huv a, huv b, huv d, ?_⟩
  · intro h0
    have h1 : e = -e := congrArg f_Y.a3 h0
    have h2 : e = 0 := by linarith
    apply hp
    rw [← he, h2]; ring
  · rintro (h0 | h0 | h0)
    · exact hn (Or.inl ((f_emb_B C _ _ _).2 h0))
    · exact hn (Or.inr (Or.inl ((f_emb_B C _ _ _).2 h0)))
    · exact hn (Or.inr (Or.inr ((f_emb_B C _ _ _).2 h0)))
end

theorem space_ex (h : IsTarskiPlane B Cong) {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : K} {c x y : X → K} (C : Coord B Cong k c x y) :
    ∃ (Y : Type u) (B' : Y → Y → Y → Prop) (Cong' : Y → Y → Y → Y → Prop) (f : X → Y),
        IsTarskiSpace3 B' Cong' ∧ Function.Injective f ∧
        (∀ x y z, B x y z ↔ B' (f x) (f y) (f z)) ∧
        (∀ a b c d, Cong a b c d ↔ Cong' (f a) (f b) (f c) (f d)) := by
  refine ⟨f_Y k x y, f_B, fun a b d e => f_E a b = f_E d e, f_emb C,
    { cong_pseudo_refl := fun a b => by simp only [f_E]; ring
      cong_identity := fun a b d e => f_E_zero h C (by rw [e]; simp only [f_E]; ring)
      cong_inner_trans := fun a b p q r s e e' => e.symm.trans e'
      between_identity := ?_
      five_segment := f_five h C
      segment_construction := f_seg h C
      inner_pasch := f_pasch C
      lower_dim := f_lower h C
      upper_dim := f_upper h C }, ?_, f_emb_B C, f_emb_Cong C⟩
  · rintro a b ⟨l, m, -, -, h0, h1, h2, h3⟩
    exact (f_mul (l := l + m) (by linear_combination h0) (by linear_combination h1)
      (by linear_combination h2) (by linear_combination h3)).symm
  · intro p q e
    simp only [f_emb, f_Y.mk.injEq] at e
    exact C.inj p q e.1 e.2.1 e.2.2.1
end
end TP
theorem OMA.solution : type_of% @OMA.S_mo_438323.main := by
  intro X B Cong h
  obtain ⟨K, _, _, _, s, L⟩ := TP.lawK_ex h
  obtain ⟨k, c, x, y, C⟩ := TP.coord_ex h L
  exact TP.space_ex h C

