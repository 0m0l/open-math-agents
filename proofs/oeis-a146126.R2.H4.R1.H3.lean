import OMAReductions.R_oeis_a146126_R2_H4_R1

/-!
# Proof of `oeis-a146126.R2.H4.R1.H3`

Proves the combinatorial grid-bijection reduction for `k_int ≥ 2` valid grids for all `m ≥ 4`:
classifies interior core sets into dominoes (`k_int = 2`, plain border vs. unique failing
border cell) and trominoes (`k_int = 3`), and reduces each class via direct core-XOR bijections.
-/

namespace OMA.P_oeis_a146126_R2_H4_R1_H3
open OMA.S_oeis_a146126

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


def coreTrueSet {m : ℕ} (x : Fin (m + 4) → Fin (m + 4) → Bool) : Finset (Fin (m + 4) × Fin (m + 4)) :=
  Finset.univ.filter fun p =>
    2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true


lemma mem_coreTrueSet {m : ℕ} {x : Fin (m + 4) → Fin (m + 4) → Bool} {p} :
    p ∈ coreTrueSet x ↔
      2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true := by
  simp [coreTrueSet]


def coreSum {m : ℕ} (x : Fin (m + 4) → Fin (m + 4) → Bool) : ℕ :=
  (coreTrueSet x).card


def GridAdj (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))


instance (p q : ℕ × ℕ) : Decidable (GridAdj p q) := by unfold GridAdj; exact inferInstance


lemma gridAdj_symm {p q : ℕ × ℕ} (h : GridAdj p q) : GridAdj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩


lemma gridAdj_ne {p q : ℕ × ℕ} (h : GridAdj p q) : p ≠ q := by
  intro heq; subst heq; rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega


def NoIsoNat (S : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ S, ∃ q ∈ S, GridAdj p q


instance (S : Finset (ℕ × ℕ)) : Decidable (NoIsoNat S) := by unfold NoIsoNat; exact inferInstance


def IsConn (S : Finset (ℕ × ℕ)) : Prop := NoIsoNat S


instance (S : Finset (ℕ × ℕ)) : Decidable (IsConn S) := by unfold IsConn; exact inferInstance


lemma isConn_of_noIso_card_le_three {S : Finset (ℕ × ℕ)} (h : NoIsoNat S) (_ : S.Nonempty) (_ : S.card ≤ 3) : IsConn S := h


lemma noIso_of_isConn_ge_two {S : Finset (ℕ × ℕ)} (h : IsConn S) (_ : 2 ≤ S.card) : NoIsoNat S := h


def ConnInGrid (m k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range m ×ˢ Finset.range m).powerset.filter (fun S => S.card = k ∧ IsConn S)


lemma mem_connInGrid {m k : ℕ} {S : Finset (ℕ × ℕ)} :
    S ∈ ConnInGrid m k ↔ (∀ p ∈ S, p.1 < m ∧ p.2 < m) ∧ S.card = k ∧ IsConn S := by
  simp [ConnInGrid, Finset.subset_iff, Finset.mem_product, Finset.mem_range]


lemma card_dom (m : ℕ) : (ConnInGrid m 2).card = 2 * m * (m - 1) := by
  let H := (Finset.range m ×ˢ Finset.range (m - 1)).image fun p => ({(p.1, p.2), (p.1, p.2 + 1)} : Finset (ℕ × ℕ))
  let V := (Finset.range (m - 1) ×ˢ Finset.range m).image fun p => ({(p.1, p.2), (p.1 + 1, p.2)} : Finset (ℕ × ℕ))
  have heq : ConnInGrid m 2 = H ∪ V := by
    ext S; simp only [mem_connInGrid, Finset.mem_union, H, V, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hb, hc, hni⟩
      obtain ⟨⟨ra, ca⟩, ⟨rb, cb⟩, hab, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨q, hq, hadj⟩ := hni (ra, ca) (Finset.mem_insert_self _ _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hqb : q = (rb, cb) := hq.resolve_left (gridAdj_ne hadj).symm
      rw [hqb] at hadj
      have ha := hb (ra, ca) (Finset.mem_insert_self _ _); have hbb := hb (rb, cb) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      dsimp only at ha hbb
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · left; exact ⟨(ra, ca), ⟨ha.1, by omega⟩, by ext ⟨r, c⟩; simp; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> exact ⟨by omega, by omega⟩⟩
      · left; exact ⟨(rb, cb), ⟨hbb.1, by omega⟩, by ext ⟨r, c⟩; simp; constructor <;> rintro (h | h) <;> [right; left; right; left] <;> exact ⟨by omega, by omega⟩⟩
      · right; exact ⟨(ra, ca), ⟨by omega, ha.2⟩, by ext ⟨r, c⟩; simp; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> exact ⟨by omega, by omega⟩⟩
      · right; exact ⟨(rb, cb), ⟨by omega, hbb.2⟩, by ext ⟨r, c⟩; simp; constructor <;> rintro (h | h) <;> [right; left; right; left] <;> exact ⟨by omega, by omega⟩⟩
    · rintro (⟨⟨r, c⟩, ⟨h1, h2⟩, rfl⟩ | ⟨⟨r, c⟩, ⟨h1, h2⟩, rfl⟩)
      · refine ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> exact ⟨by omega, by omega⟩,
          Finset.card_pair (by intro h; injection h; omega), fun q hq => ?_⟩
        simp at hq; rcases hq with rfl | rfl
        · exact ⟨(r, c + 1), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inl ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨(r, c), Finset.mem_insert_self _ _, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      · refine ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> exact ⟨by omega, by omega⟩,
          Finset.card_pair (by intro h; injection h; omega), fun q hq => ?_⟩
        simp at hq; rcases hq with rfl | rfl
        · exact ⟨(r + 1, c), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inr ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨(r, c), Finset.mem_insert_self _ _, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  have hdisj : Disjoint H V := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [H, V, Finset.mem_image] at h1 h2
    rcases h1 with ⟨⟨r1, c1⟩, _, rfl⟩; rcases h2 with ⟨⟨r2, c2⟩, _, hq⟩
    have ha := Finset.ext_iff.mp hq (r2, c2); have hb := Finset.ext_iff.mp hq (r2 + 1, c2)
    simp at ha hb; omega
  have hcH : H.card = m * (m - 1) := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    rintro ⟨r1, c1⟩ _ ⟨r2, c2⟩ _ h
    have h1 := Finset.ext_iff.mp h (r1, c1); have h2 := Finset.ext_iff.mp h (r2, c2)
    simp at h1 h2; exact Prod.ext (by omega) (by omega)
  have hcV : V.card = (m - 1) * m := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    rintro ⟨r1, c1⟩ _ ⟨r2, c2⟩ _ h
    have h1 := Finset.ext_iff.mp h (r1, c1); have h2 := Finset.ext_iff.mp h (r2, c2)
    simp at h1 h2; exact Prod.ext (by omega) (by omega)
  rw [heq, Finset.card_union_of_disjoint hdisj, hcH, hcV]; ring


def tromShape (k : Fin 6) (r c : ℕ) : Finset (ℕ × ℕ) :=
  match k with
  | 0 => {(r, c), (r, c + 1), (r, c + 2)}
  | 1 => {(r, c), (r + 1, c), (r + 2, c)}
  | 2 => {(r, c), (r, c + 1), (r + 1, c)}
  | 3 => {(r, c), (r, c + 1), (r + 1, c + 1)}
  | 4 => {(r, c), (r + 1, c), (r + 1, c + 1)}
  | 5 => {(r, c + 1), (r + 1, c), (r + 1, c + 1)}


lemma card_trom (m : ℕ) : (ConnInGrid m 3).card = 2 * m * (m - 2) + 4 * (m - 1) * (m - 1) := by
  let dom : Fin 6 → Finset (ℕ × ℕ) := fun k => match k with
    | 0 => Finset.range m ×ˢ Finset.range (m - 2)
    | 1 => Finset.range (m - 2) ×ˢ Finset.range m
    | 2 => Finset.range (m - 1) ×ˢ Finset.range (m - 1)
    | 3 => Finset.range (m - 1) ×ˢ Finset.range (m - 1)
    | 4 => Finset.range (m - 1) ×ˢ Finset.range (m - 1)
    | 5 => Finset.range (m - 1) ×ˢ Finset.range (m - 1)
  let idx : Finset (Fin 6 × ℕ × ℕ) := Finset.univ.biUnion fun k => (dom k).image fun p => (k, p.1, p.2)
  have hidx : idx.card = 2 * m * (m - 2) + 4 * (m - 1) * (m - 1) := by
    rw [Finset.card_biUnion]
    · simp only [Fin.sum_univ_six]
      have hci : ∀ k : Fin 6, ((dom k).image fun p => (k, p.1, p.2)).card = (dom k).card := fun k =>
        Finset.card_image_of_injOn fun a _ b _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2
      rw [hci 0, hci 1, hci 2, hci 3, hci 4, hci 5]
      simp only [dom, Finset.card_product, Finset.card_range]
      ring
    · intro k1 _ k2 _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2; simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; exact hne (by injection h with h'; exact h'.symm)
  rw [← hidx]; symm
  refine Finset.card_bij (fun t _ => tromShape t.1 t.2.1 t.2.2) ?_ ?_ ?_
  · intro t ht
    simp only [idx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht
    rcases ht with ⟨k, ⟨r, c⟩, hrc, rfl⟩
    rw [mem_connInGrid]
    fin_cases k <;> simp only [dom, Finset.mem_product, Finset.mem_range] at hrc
    all_goals
      refine ⟨fun p hp => by simp [tromShape] at hp; rcases hp with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩, ?_, fun p hp => ?_⟩
      · dsimp only [tromShape]
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by intro h; injection h; omega)]
      · dsimp only [tromShape] at hp ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        all_goals solve
          | refine ⟨(r, c + 1), ?_, Or.inl ⟨rfl, Or.inl rfl⟩⟩; simp
          | refine ⟨(r, c), ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩; simp
          | refine ⟨(r, c + 1), ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩; simp
          | refine ⟨(r + 1, c), ?_, Or.inr ⟨rfl, Or.inl rfl⟩⟩; simp
          | refine ⟨(r, c), ?_, Or.inr ⟨rfl, Or.inr rfl⟩⟩; simp
          | refine ⟨(r + 1, c), ?_, Or.inr ⟨rfl, Or.inr rfl⟩⟩; simp
          | refine ⟨(r + 1, c + 1), ?_, Or.inr ⟨rfl, Or.inl rfl⟩⟩; simp
          | refine ⟨(r + 1, c + 1), ?_, Or.inl ⟨rfl, Or.inl rfl⟩⟩; simp
          | refine ⟨(r, c + 1), ?_, Or.inr ⟨rfl, Or.inr rfl⟩⟩; simp
          | refine ⟨(r + 1, c), ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩; simp
  · intro ⟨k1, r1, c1⟩ _ ⟨k2, r2, c2⟩ _ heq
    have hmin : ∀ (k : Fin 6) (r c : ℕ),
        (∀ p ∈ tromShape k r c, r ≤ p.1 ∧ c ≤ p.2) ∧
        (∃ p ∈ tromShape k r c, p.1 = r) ∧ (∃ p ∈ tromShape k r c, p.2 = c) := fun k r c => by
      fin_cases k
      all_goals
        dsimp only [tromShape]
        refine ⟨fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> omega, ?_, ?_⟩
        · first | exact ⟨(r, c), Finset.mem_insert_self _ _, rfl⟩ | exact ⟨(r, c + 1), Finset.mem_insert_self _ _, rfl⟩
        · first | exact ⟨(r, c), Finset.mem_insert_self _ _, rfl⟩ | exact ⟨(r + 1, c), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
    obtain ⟨hge1, ⟨p1, hp1, hr1⟩, ⟨q1, hq1, hc1⟩⟩ := hmin k1 r1 c1
    obtain ⟨hge2, ⟨p2, hp2, hr2⟩, ⟨q2, hq2, hc2⟩⟩ := hmin k2 r2 c2
    have hr : r1 = r2 := le_antisymm (hr2 ▸ (hge1 p2 (heq ▸ hp2)).1) (hr1 ▸ (hge2 p1 (heq ▸ hp1)).1)
    have hc : c1 = c2 := le_antisymm (hc2 ▸ (hge1 q2 (heq ▸ hq2)).2) (hc1 ▸ (hge2 q1 (heq ▸ hq1)).2)
    subst hr; subst hc
    have hk : k1 = k2 := by
      fin_cases k1 <;> fin_cases k2
      all_goals first | rfl | (exfalso; have h00 := Finset.ext_iff.mp heq (r1, c1); have h01 := Finset.ext_iff.mp heq (r1, c1 + 1); have h10 := Finset.ext_iff.mp heq (r1 + 1, c1); have h11 := Finset.ext_iff.mp heq (r1 + 1, c1 + 1); dsimp only [tromShape] at h00 h01 h10 h11; simp at h00 h01 h10 h11; try omega)
    subst hk; rfl
  · intro S hS
    rw [mem_connInGrid] at hS
    rcases hS with ⟨hb, hcard, hni⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have hcenter : ∃ y x z : ℕ × ℕ, ({a, b, c} : Finset (ℕ × ℕ)) = {x, y, z} ∧ GridAdj y x ∧ GridAdj y z ∧ x ≠ z := by
      obtain ⟨qa, hqa, ha⟩ := hni a (by simp)
      obtain ⟨qb, hqb, hb'⟩ := hni b (by simp)
      obtain ⟨qc, hqc, hc'⟩ := hni c (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqa hqb hqc
      rcases hqa with hqa | hqa | hqa
      · exact absurd hqa.symm (gridAdj_ne ha)
      · rw [hqa] at ha
        rcases hqc with hqc | hqc | hqc
        · rw [hqc] at hc'; exact ⟨a, b, c, by ext p; simp; try tauto, ha, gridAdj_symm hc', hbc⟩
        · rw [hqc] at hc'; exact ⟨b, a, c, by ext p; simp; try tauto, gridAdj_symm ha, gridAdj_symm hc', hac⟩
        · exact absurd hqc.symm (gridAdj_ne hc')
      · rw [hqa] at ha
        rcases hqb with hqb | hqb | hqb
        · rw [hqb] at hb'; exact ⟨a, b, c, by ext p; simp; try tauto, gridAdj_symm hb', ha, hbc⟩
        · exact absurd hqb.symm (gridAdj_ne hb')
        · rw [hqb] at hb'; exact ⟨c, a, b, by ext p; simp; try tauto, gridAdj_symm ha, gridAdj_symm hb', hab⟩
    obtain ⟨⟨ry, cy⟩, ⟨rx, cx⟩, ⟨rz, cz⟩, hxyz, hyx, hyz, hxz⟩ := hcenter
    have hx := hb (rx, cx) (by rw [hxyz]; simp); have hy := hb (ry, cy) (by rw [hxyz]; simp); have hz := hb (rz, cz) (by rw [hxyz]; simp)
    have hmem_idx : ∀ (k : Fin 6) (r c : ℕ), (r, c) ∈ dom k → (k, r, c) ∈ idx := fun k r c h => by
      simp only [idx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]; exact ⟨k, (r, c), h, rfl⟩
    rcases hyx with ⟨hx1, hx2 | hx2⟩ | ⟨hx1, hx2 | hx2⟩ <;> rcases hyz with ⟨hz1, hz2 | hz2⟩ | ⟨hz1, hz2 | hz2⟩
    · exact absurd (Prod.ext (by omega) (by omega)) hxz
    · refine ⟨(0, ry, cz), hmem_idx 0 ry cz (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(2, ry, cy), hmem_idx 2 ry cy (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(4, rz, cy), hmem_idx 4 rz cy (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(0, ry, cx), hmem_idx 0 ry cx (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · exact absurd (Prod.ext (by omega) (by omega)) hxz
    · refine ⟨(3, ry, cx), hmem_idx 3 ry cx (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(5, rz, cx), hmem_idx 5 rz cx (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(2, ry, cy), hmem_idx 2 ry cy (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(3, ry, cz), hmem_idx 3 ry cz (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · exact absurd (Prod.ext (by omega) (by omega)) hxz
    · refine ⟨(1, rz, cy), hmem_idx 1 rz cy (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(4, rx, cy), hmem_idx 4 rx cy (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(5, rx, cz), hmem_idx 5 rx cz (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · refine ⟨(1, rx, cy), hmem_idx 1 rx cy (by simp [dom]; omega), ?_⟩; rw [hxyz]; ext ⟨r, s⟩; simp [tromShape]; constructor <;> rintro (h | h | h) <;> first | (left; exact ⟨by omega, by omega⟩) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega⟩)
    · exact absurd (Prod.ext (by omega) (by omega)) hxz

def intCoreSet {m : ℕ} (g : Fin (m + 4) → Fin (m + 4) → Bool) : Finset (ℕ × ℕ) :=
  (Finset.range (m - 2) ×ˢ Finset.range (m - 2)).filter fun p =>
    if h : p.1 + 3 < m + 4 ∧ p.2 + 3 < m + 4 then g ⟨p.1 + 3, h.1⟩ ⟨p.2 + 3, h.2⟩ = true else False


lemma mem_intCoreSet {m : ℕ} {g : Fin (m + 4) → Fin (m + 4) → Bool} {p : ℕ × ℕ} :
    p ∈ intCoreSet g ↔ p.1 < m - 2 ∧ p.2 < m - 2 ∧
      ∃ (h1 : p.1 + 3 < m + 4) (h2 : p.2 + 3 < m + 4), g ⟨p.1 + 3, h1⟩ ⟨p.2 + 3, h2⟩ = true := by
  unfold intCoreSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hg⟩
    have hlt : p.1 + 3 < m + 4 ∧ p.2 + 3 < m + 4 := by omega
    rw [dif_pos hlt] at hg
    exact ⟨h1, h2, hlt.1, hlt.2, hg⟩
  · rintro ⟨h1, h2, hlt1, hlt2, hg⟩
    exact ⟨⟨h1, h2⟩, by rw [dif_pos ⟨hlt1, hlt2⟩]; exact hg⟩


def coreBorderSum {m : ℕ} (hm : 2 ≤ m) (g : Fin (m + 4) → Fin (m + 4) → Bool) : ℕ :=
  (g ⟨2, by omega⟩ ⟨2, by omega⟩).toNat +
  (g ⟨2, by omega⟩ ⟨m + 1, by omega⟩).toNat +
  (g ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩).toNat +
  (g ⟨m + 1, by omega⟩ ⟨2, by omega⟩).toNat +
  (∑ k : Fin (m - 2), (g ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩).toNat) +
  (∑ k : Fin (m - 2), (g ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩).toNat) +
  (∑ k : Fin (m - 2), (g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩).toNat) +
  (∑ k : Fin (m - 2), (g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩).toNat)

-- Grid reconstruction from `(mask, sT, sB, sL, sR, S)`!

lemma sum_fin_add4 {m : ℕ} (f : Fin (m + 4) → ℕ) :
    (∑ i : Fin (m + 4), f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨m + 2, by omega⟩ + f ⟨m + 3, by omega⟩ +
      ∑ j : Fin m, f ⟨j.val + 2, by omega⟩ := by
  have h1 : (Finset.univ : Finset (Fin (m + 4))) =
      insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨m + 2, by omega⟩ (insert ⟨m + 3, by omega⟩
        ((Finset.univ : Finset (Fin m)).image (fun j => ⟨j.val + 2, by omega⟩))))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · by_cases h1 : i.val = 1
      · right; left; exact Fin.ext h1
      · by_cases h2 : i.val = m + 2
        · right; right; left; exact Fin.ext h2
        · by_cases h3 : i.val = m + 3
          · right; right; right; left; exact Fin.ext h3
          · right; right; right; right; exact ⟨⟨i.val - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  rw [h1, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
  · ring
  · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · simp [Fin.ext_iff]; try omega
  · simp [Fin.ext_iff]; try omega
  · simp [Fin.ext_iff]; try omega
  · simp [Fin.ext_iff]; try omega


lemma sum_fin_ge2 {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℕ) :
    (∑ j : Fin m, f j) =
      f ⟨0, by omega⟩ + f ⟨m - 1, by omega⟩ + ∑ k : Fin (m - 2), f ⟨k.val + 1, by omega⟩ := by
  have h1 : (Finset.univ : Finset (Fin m)) =
      insert ⟨0, by omega⟩ (insert ⟨m - 1, by omega⟩
        ((Finset.univ : Finset (Fin (m - 2))).image (fun k => ⟨k.val + 1, by omega⟩))) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    have hj := j.isLt
    by_cases h0 : j.val = 0
    · left; exact Fin.ext h0
    · by_cases hm1 : j.val = m - 1
      · right; left; exact Fin.ext hm1
      · right; right; exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
  rw [h1, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
  · ring
  · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · simp [Fin.ext_iff]; try omega
  · simp [Fin.ext_iff]; try omega


lemma coreSum_eq_sum_mid {m : ℕ} (g : Fin (m + 4) → Fin (m + 4) → Bool) :
    coreSum g = ∑ i : Fin m, ∑ j : Fin m, (g ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩).toNat := by
  unfold coreSum coreTrueSet
  have h1 : (Finset.univ.filter (fun p : Fin (m + 4) × Fin (m + 4) =>
      2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ g p.1 p.2 = true)).card =
      ∑ p : Fin (m + 4) × Fin (m + 4),
        if 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 then (g p.1 p.2).toNat else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2
    · cases g p.1 p.2 <;> simp [h]
    · rw [if_neg h, if_neg (fun hx => h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩)]
  rw [h1, Fintype.sum_prod_type]
  rw [sum_fin_add4]
  have h0f : ∀ j : Fin (m + 4), (if 2 ≤ (0 : ℕ) ∧ 0 < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2 then (g ⟨0, by omega⟩ j).toNat else 0) = 0 := fun j => if_neg (by omega)
  have h1f : ∀ j : Fin (m + 4), (if 2 ≤ (1 : ℕ) ∧ 1 < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2 then (g ⟨1, by omega⟩ j).toNat else 0) = 0 := fun j => if_neg (by omega)
  have h2f : ∀ j : Fin (m + 4), (if 2 ≤ m + 2 ∧ m + 2 < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2 then (g ⟨m + 2, by omega⟩ j).toNat else 0) = 0 := fun j => if_neg (by omega)
  have h3f : ∀ j : Fin (m + 4), (if 2 ≤ m + 3 ∧ m + 3 < m + 2 ∧ 2 ≤ j.val ∧ j.val < m + 2 then (g ⟨m + 3, by omega⟩ j).toNat else 0) = 0 := fun j => if_neg (by omega)
  simp only [h0f, h1f, h2f, h3f, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_add4]
  have hi := i.isLt
  rw [if_neg (by dsimp only; try omega), if_neg (by dsimp only; try omega), if_neg (by dsimp only; try omega), if_neg (by dsimp only; try omega)]
  simp only [zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  rw [if_pos (by omega)]


lemma coreSum_eq_border_add_int {m : ℕ} (hm : 2 ≤ m) (g : Fin (m + 4) → Fin (m + 4) → Bool) :
    coreSum g = coreBorderSum hm g + (intCoreSet g).card := by
  rw [coreSum_eq_sum_mid, sum_fin_ge2 hm]
  simp_rw [sum_fin_ge2 hm]
  have hint : (intCoreSet g).card =
      ∑ r : Fin (m - 2), ∑ c : Fin (m - 2), (g ⟨r.val + 3, by omega⟩ ⟨c.val + 3, by omega⟩).toNat := by
    unfold intCoreSet
    have hcard : ((Finset.range (m - 2) ×ˢ Finset.range (m - 2)).filter fun p =>
        if h : p.1 + 3 < m + 4 ∧ p.2 + 3 < m + 4 then g ⟨p.1 + 3, h.1⟩ ⟨p.2 + 3, h.2⟩ = true else False).card =
        (Finset.univ.filter fun p : Fin (m - 2) × Fin (m - 2) =>
          g ⟨p.1.val + 3, by omega⟩ ⟨p.2.val + 3, by omega⟩ = true).card := by
      refine Finset.card_bij (fun p hp => ⟨⟨p.1, (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)⟩,
          ⟨p.2, (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)⟩⟩) ?_ ?_ ?_
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_product, Finset.mem_range] at h1
        have hlt : p.1 + 3 < m + 4 ∧ p.2 + 3 < m + 4 := by omega
        rw [dif_pos hlt] at h2
        simpa using h2
      · intro p1 _ p2 _ heq
        exact Prod.ext (congrArg Fin.val (Prod.mk.inj heq).1) (congrArg Fin.val (Prod.mk.inj heq).2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.1.val, q.2.val), ?_, by ext <;> rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨q.1.isLt, q.2.isLt⟩, by rw [dif_pos (by omega)]; exact hq⟩
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    cases g ⟨r.val + 3, by omega⟩ ⟨c.val + 3, by omega⟩ <;> rfl
  rw [hint]
  simp only [Finset.sum_add_distrib]
  have hm1 : m - 1 + 2 = m + 1 := by omega
  have h02 : (⟨0 + 2, by omega⟩ : Fin (m + 4)) = ⟨2, by omega⟩ := rfl
  have hm1' : (⟨m - 1 + 2, by omega⟩ : Fin (m + 4)) = ⟨m + 1, by omega⟩ := Fin.ext hm1
  have hk : ∀ k : Fin (m - 2), (⟨k.val + 1 + 2, by omega⟩ : Fin (m + 4)) = ⟨k.val + 3, by omega⟩ :=
    fun _ => rfl
  simp only [h02, hm1', hk]
  unfold coreBorderSum
  omega


lemma adjRect_interior_iff {m : ℕ} (g : Fin (m + 4) → Fin (m + 4) → Bool)
    (i j : Fin (m + 4)) (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ m + 2)
    (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ m + 2) (v : Bool) :
    (∃ q, AdjRect (i, j) q ∧ g q.1 q.2 = v) ↔
      g ⟨i.val - 1, by omega⟩ j = v ∨ g ⟨i.val + 1, by omega⟩ j = v ∨
      g i ⟨j.val - 1, by omega⟩ = v ∨ g i ⟨j.val + 1, by omega⟩ = v := by
  constructor
  · rintro ⟨⟨qr, qc⟩, hadj, hgv⟩
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> dsimp only at h1 h2 hgv
    · right; right; right; have hq : qr = i := h1.symm; have hc : qc = ⟨j.val + 1, by omega⟩ := Fin.ext h2.symm
      rw [hq, hc] at hgv; exact hgv
    · right; right; left; have hq : qr = i := h1.symm; have hc : qc = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hq, hc] at hgv; exact hgv
    · right; left; have hq : qc = j := h1.symm; have hr : qr = ⟨i.val + 1, by omega⟩ := Fin.ext h2.symm
      rw [hq, hr] at hgv; exact hgv
    · left; have hq : qc = j := h1.symm; have hr : qr = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hq, hr] at hgv; exact hgv
  · rintro (h | h | h | h)
    · exact ⟨(⟨i.val - 1, by omega⟩, j), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, h⟩
    · exact ⟨(⟨i.val + 1, by omega⟩, j), Or.inr ⟨rfl, Or.inl rfl⟩, h⟩
    · exact ⟨(i, ⟨j.val - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, h⟩
    · exact ⟨(i, ⟨j.val + 1, by omega⟩), Or.inl ⟨rfl, Or.inl rfl⟩, h⟩


open scoped Classical in
noncomputable def validCount (m : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
  ∑ g : Fin (m + 4) → Fin (m + 4) → Bool,
    if BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ P g then 1 else 0


lemma validCount_congr {m : ℕ} (P Q : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop)
    (h : ∀ g, BlockSumsRect g → NeighborRect g → coreSum g ≤ 3 → (P g ↔ Q g)) :
    validCount m P = validCount m Q := by
  classical
  unfold validCount
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hbase : BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3
  · simp [hbase, h g hbase.1 hbase.2.1 hbase.2.2]
  · rw [if_neg (fun hx => hbase ⟨hx.1, hx.2.1, hx.2.2.1⟩), if_neg (fun hx => hbase ⟨hx.1, hx.2.1, hx.2.2.1⟩)]


lemma validCount_add_disjoint {m : ℕ} (P Q : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop)
    (hdisj : ∀ g, BlockSumsRect g → NeighborRect g → coreSum g ≤ 3 → ¬(P g ∧ Q g)) :
    validCount m (fun g => P g ∨ Q g) = validCount m P + validCount m Q := by
  classical
  unfold validCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hb : BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3
  · by_cases hP : P g <;> by_cases hQ : Q g
    · exfalso; exact hdisj g hb.1 hb.2.1 hb.2.2 ⟨hP, hQ⟩
    · simp [hb, hP, hQ]
    · simp [hb, hP, hQ]
    · simp [hb, hP, hQ]
  · rw [if_neg (fun hx => hb ⟨hx.1, hx.2.1, hx.2.2.1⟩),
        if_neg (fun hx => hb ⟨hx.1, hx.2.1, hx.2.2.1⟩),
        if_neg (fun hx => hb ⟨hx.1, hx.2.1, hx.2.2.1⟩), add_zero]


lemma validCount_sum_partition {m : ℕ} {ι : Type} [DecidableEq ι] (S : Finset ι)
    (P : ι → (Fin (m + 4) → Fin (m + 4) → Bool) → Prop)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ g, BlockSumsRect g → NeighborRect g → coreSum g ≤ 3 → ¬(P i g ∧ P j g)) :
    validCount m (fun g => ∃ i ∈ S, P i g) = ∑ i ∈ S, validCount m (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold validCount; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
      rw [← validCount_add_disjoint (P a) (fun g => ∃ i ∈ s, P i g)]
      · refine validCount_congr _ _ fun g _ _ _ => ?_
        simp only [Finset.mem_insert, exists_eq_or_imp]
      · intro g hB hN hc ⟨hPa, i, his, hPi⟩
        exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem his) (fun he => ha (he ▸ his)) g hB hN hc ⟨hPa, hPi⟩

-- D4 symmetry invariance of `validCount`!

lemma validCount_trans {m : ℕ} (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) :
    validCount m (fun g => P (fun i j => g j i)) = validCount m P := by
  classical
  unfold validCount
  let e : (Fin (m + 4) → Fin (m + 4) → Bool) ≃ (Fin (m + 4) → Fin (m + 4) → Bool) :=
    { toFun := fun g i j => g j i, invFun := fun g i j => g j i,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun g => ?_
  have hiff : (BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3) ↔
      (BlockSumsRect (e g) ∧ NeighborRect (e g) ∧ coreSum (e g) ≤ 3) := by
    have hcore : ∀ g', coreSum (e g') = coreSum g' := fun g' => by
      rw [coreSum_eq_sum_mid, coreSum_eq_sum_mid, Finset.sum_comm]; rfl
    constructor
    · rintro ⟨hB, hN, hc⟩
      have hv := (validRectTranspose ⟨g, hB, hN⟩).2
      exact ⟨hv.1, hv.2, by rw [hcore]; exact hc⟩
    · rintro ⟨hB, hN, hc⟩
      have hv := (validRectTranspose ⟨e g, hB, hN⟩).2
      exact ⟨hv.1, hv.2, by rw [← hcore]; exact hc⟩
  by_cases hP : P (e g) <;> by_cases h1 : BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3
  · rw [if_pos ⟨h1.1, h1.2.1, h1.2.2, hP⟩, if_pos ⟨(hiff.mp h1).1, (hiff.mp h1).2.1, (hiff.mp h1).2.2, hP⟩]
  · rw [if_neg (by tauto), if_neg (by intro h; exact h1 (hiff.mpr ⟨h.1, h.2.1, h.2.2.1⟩))]
  · rw [if_neg (by tauto), if_neg (by tauto)]
  · rw [if_neg (by tauto), if_neg (by tauto)]


lemma validCount_hflip {m : ℕ} (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) :
    validCount m (fun g => P (fun i j => g i j.rev)) = validCount m P := by
  classical
  unfold validCount
  let e : (Fin (m + 4) → Fin (m + 4) → Bool) ≃ (Fin (m + 4) → Fin (m + 4) → Bool) :=
    { toFun := fun g i j => g i j.rev, invFun := fun g i j => g i j.rev,
      left_inv := fun g => by funext i j; simp, right_inv := fun g => by funext i j; simp }
  refine Fintype.sum_equiv e _ _ fun g => ?_
  have hcore : ∀ g', coreSum (e g') = coreSum g' := fun g' => by
    rw [coreSum_eq_sum_mid, coreSum_eq_sum_mid]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    dsimp [e]; congr 2; ext; simp [Fin.val_rev]; have := j.isLt; omega
  have hiff : (BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3) ↔
      (BlockSumsRect (e g) ∧ NeighborRect (e g) ∧ coreSum (e g) ≤ 3) := by
    constructor
    · rintro ⟨hB, hN, hc⟩
      have hv := (validRectHFlip (by omega) ⟨g, hB, hN⟩).2
      exact ⟨hv.1, hv.2, by rw [hcore]; exact hc⟩
    · rintro ⟨hB, hN, hc⟩
      have hv := (validRectHFlip (by omega) ⟨e g, hB, hN⟩).2
      change BlockSumsRect (fun i j => e g i j.rev) ∧ NeighborRect (fun i j => e g i j.rev) at hv
      have hinv : (fun i j => e g i j.rev) = g := e.left_inv g
      rw [hinv] at hv
      exact ⟨hv.1, hv.2, by rw [← hcore]; exact hc⟩
  by_cases hP : P (e g) <;> by_cases h1 : BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3
  · rw [if_pos ⟨h1.1, h1.2.1, h1.2.2, hP⟩, if_pos ⟨(hiff.mp h1).1, (hiff.mp h1).2.1, (hiff.mp h1).2.2, hP⟩]
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩), if_neg (fun h => h1 (hiff.mpr ⟨h.1, h.2.1, h.2.2.1⟩))]
  · rw [if_neg (fun h => hP h.2.2.2), if_neg (fun h => hP h.2.2.2)]
  · rw [if_neg (fun h => hP h.2.2.2), if_neg (fun h => hP h.2.2.2)]


lemma validCount_vflip {m : ℕ} (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) :
    validCount m (fun g => P (fun i j => g i.rev j)) = validCount m P := by
  have h1 := validCount_trans (fun g => P (fun i j => g j i.rev))
  have h2 := validCount_hflip (fun g => P (fun i j => g j i))
  have h3 := validCount_trans P
  exact h1.trans (h2.trans h3)



lemma adjRect_of_intCore_gridAdj {m : ℕ} (hm : 2 ≤ m) {p q : ℕ × ℕ}
    (hp1 : p.1 < m - 2) (hp2 : p.2 < m - 2) (hq1 : q.1 < m - 2) (hq2 : q.2 < m - 2)
    (hadj : GridAdj p q) :
    AdjRect ((⟨p.1 + 3, by omega⟩ : Fin (m + 4)), (⟨p.2 + 3, by omega⟩ : Fin (m + 4)))
      ((⟨q.1 + 3, by omega⟩ : Fin (m + 4)), (⟨q.2 + 3, by omega⟩ : Fin (m + 4))) := by
  rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩
  · exact Or.inl ⟨Fin.ext (by dsimp; omega), Or.inl (by dsimp; omega)⟩
  · exact Or.inl ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩
  · exact Or.inr ⟨Fin.ext (by dsimp; omega), Or.inl (by dsimp; omega)⟩
  · exact Or.inr ⟨Fin.ext (by dsimp; omega), Or.inr (by dsimp; omega)⟩

-- Helper: any `S ∈ ConnInGrid (m - 2) k` (`k ≥ 2`) satisfies interior neighbor condition for `intCoreSet g = S`!

lemma intCore_neighbor_of_conn {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    {g : Fin (m + 4) → Fin (m + 4) → Bool} {S : Finset (ℕ × ℕ)}
    (hS : S ∈ ConnInGrid (m - 2) k) (hEq : intCoreSet g = S) :
    ∀ p (hp : p ∈ intCoreSet g), ∃ q, AdjRect (⟨p.1 + 3, by have := (mem_intCoreSet.mp hp).1; omega⟩,
      ⟨p.2 + 3, by have := (mem_intCoreSet.mp hp).2.1; omega⟩) q ∧ g q.1 q.2 = true := by
  rw [mem_connInGrid] at hS
  have hni := noIso_of_isConn_ge_two hS.2.2 (by omega)
  intro p hp
  have hpS : p ∈ S := hEq ▸ hp
  obtain ⟨q, hqS, hadj⟩ := hni p hpS
  have hpB := hS.1 p hpS; have hqB := hS.1 q hqS
  have hqt : g ⟨q.1 + 3, by omega⟩ ⟨q.2 + 3, by omega⟩ = true :=
    (mem_intCoreSet.mp (hEq.symm ▸ hqS)).2.2.2.2
  exact ⟨(⟨q.1 + 3, by omega⟩, ⟨q.2 + 3, by omega⟩),
    adjRect_of_intCore_gridAdj hm hpB.1 hpB.2 hqB.1 hqB.2 hadj, hqt⟩

-- Helper: if `coreBorderSum g = 0`, every core-border cell is `false`!

lemma coreBorder_all_false_of_zero {m : ℕ} (hm : 2 ≤ m) {g : Fin (m + 4) → Fin (m + 4) → Bool}
    (h0 : coreBorderSum (by omega) g = 0) :
    g ⟨2, by omega⟩ ⟨2, by omega⟩ = false ∧
    g ⟨2, by omega⟩ ⟨m + 1, by omega⟩ = false ∧
    g ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ = false ∧
    g ⟨m + 1, by omega⟩ ⟨2, by omega⟩ = false ∧
    (∀ k : Fin (m - 2), g ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩ = false) ∧
    (∀ k : Fin (m - 2), g ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩ = false) ∧
    (∀ k : Fin (m - 2), g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩ = false) ∧
    (∀ k : Fin (m - 2), g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩ = false) := by
  unfold coreBorderSum at h0
  have h1 : (g ⟨2, by omega⟩ ⟨2, by omega⟩).toNat = 0 := by omega
  have h2 : (g ⟨2, by omega⟩ ⟨m + 1, by omega⟩).toNat = 0 := by omega
  have h3 : (g ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩).toNat = 0 := by omega
  have h4 : (g ⟨m + 1, by omega⟩ ⟨2, by omega⟩).toNat = 0 := by omega
  have hT : ∑ k : Fin (m - 2), (g ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩).toNat = 0 := by omega
  have hB : ∑ k : Fin (m - 2), (g ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩).toNat = 0 := by omega
  have hL : ∑ k : Fin (m - 2), (g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩).toNat = 0 := by omega
  have hR : ∑ k : Fin (m - 2), (g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩).toNat = 0 := by omega
  have toF : ∀ b : Bool, b.toNat = 0 → b = false := fun b hb => by cases b <;> simp_all
  refine ⟨toF _ h1, toF _ h2, toF _ h3, toF _ h4,
    fun k => toF _ (Finset.sum_eq_zero_iff.mp hT k (Finset.mem_univ k)),
    fun k => toF _ (Finset.sum_eq_zero_iff.mp hB k (Finset.mem_univ k)),
    fun k => toF _ (Finset.sum_eq_zero_iff.mp hL k (Finset.mem_univ k)),
    fun k => toF _ (Finset.sum_eq_zero_iff.mp hR k (Finset.mem_univ k))⟩

-- Helper: any `true` core-border cell `(r, c)` has at most ONE neighbor in `IntCore`!

lemma intCore_card2_mem_dom {m : ℕ} (hm : 4 ≤ m) {g : Fin (m + 4) → Fin (m + 4) → Bool}
    (hN : NeighborRect g) (hc3 : coreSum g ≤ 3) (hcard : (intCoreSet g).card = 2) :
    intCoreSet g ∈ ConnInGrid (m - 2) 2 := by
  rw [mem_connInGrid]
  refine ⟨fun p hp => let ⟨h1, h2, _⟩ := mem_intCoreSet.mp hp; ⟨h1, h2⟩, hcard, ?_⟩
  obtain ⟨u, v, huv, hEq⟩ := Finset.card_eq_two.mp hcard
  have hu : u ∈ intCoreSet g := by rw [hEq]; simp
  have hv : v ∈ intCoreSet g := by rw [hEq]; simp
  have huM := mem_intCoreSet.mp hu
  have hvM := mem_intCoreSet.mp hv
  by_cases hadj : GridAdj u v
  · have hni : NoIsoNat (intCoreSet g) := by
      intro p hp; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨v, hv, hadj⟩
      · exact ⟨u, hu, gridAdj_symm hadj⟩
    exact isConn_of_noIso_card_le_three hni ⟨u, hu⟩ (by omega)
  · exfalso
    -- Both `u` and `v` have `true` neighbors `qu, qv` that MUST be distinct cells in `CoreBorder`!
    have hcb_nb : ∀ p (hp : p ∈ intCoreSet g), ∃ q : Fin (m + 4) × Fin (m + 4),
        AdjRect (⟨p.1 + 3, by have := (mem_intCoreSet.mp hp).1; omega⟩,
          ⟨p.2 + 3, by have := (mem_intCoreSet.mp hp).2.1; omega⟩) q ∧ g q.1 q.2 = true ∧
        2 ≤ q.1.val ∧ q.1.val < m + 2 ∧ 2 ≤ q.2.val ∧ q.2.val < m + 2 ∧
        ¬(3 ≤ q.1.val ∧ q.1.val ≤ m ∧ 3 ≤ q.2.val ∧ q.2.val ≤ m) := by
      intro p hp
      have hpM := mem_intCoreSet.mp hp
      obtain ⟨q, hqadj, hqt⟩ := hN (⟨p.1 + 3, by omega⟩, ⟨p.2 + 3, by omega⟩)
      rw [hpM.2.2.2.2] at hqt
      have hqb : 2 ≤ q.1.val ∧ q.1.val < m + 2 ∧ 2 ≤ q.2.val ∧ q.2.val < m + 2 := by
        rcases hqadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
          have := congrArg Fin.val e1 <;> dsimp at * <;> omega
      refine ⟨q, hqadj, hqt, hqb.1, hqb.2.1, hqb.2.2.1, hqb.2.2.2, ?_⟩
      rintro ⟨h1, h2, h3, h4⟩
      have hqmem : (q.1.val - 3, q.2.val - 3) ∈ intCoreSet g := by
        refine mem_intCoreSet.mpr ⟨by omega, by omega, by omega, by omega, ?_⟩
        exact (congrArg₂ g (Fin.ext (by dsimp only; try omega)) (Fin.ext (by dsimp only; try omega))).trans hqt
      have hgrid : GridAdj p (q.1.val - 3, q.2.val - 3) := by
        rcases hqadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
          have := congrArg Fin.val e1 <;> dsimp at *
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
        · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
      rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hp hqmem
      rcases hp with rfl | rfl <;> rcases hqmem with hq' | hq'
      · exact gridAdj_ne hgrid hq'.symm
      · rw [hq'] at hgrid; exact hadj hgrid
      · rw [hq'] at hgrid; exact hadj (gridAdj_symm hgrid)
      · exact gridAdj_ne hgrid hq'.symm
    obtain ⟨qu, hqu_adj, hqu_t, hqu1, hqu2, hqu3, hqu4, hqu_out⟩ := hcb_nb u hu
    obtain ⟨qv, hqv_adj, hqv_t, hqv1, hqv2, hqv3, hqv4, hqv_out⟩ := hcb_nb v hv
    have hqu_ne_qv : qu ≠ qv := by
      intro heq; subst heq
      -- `qu` is adjacent to BOTH `(u.1+3, u.2+3)` and `(v.1+3, v.2+3)` while outside `[3..m] × [3..m]`!
      rcases hqu_adj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
      rcases hqv_adj with ⟨f1, f2 | f2⟩ | ⟨f1, f2 | f2⟩ <;>
      have he1 := congrArg Fin.val e1 <;> have hf1 := congrArg Fin.val f1 <;>
      dsimp at he1 hf1 e2 f2 <;>
      first | exact hqu_out ⟨by omega, by omega, by omega, by omega⟩ | exact huv (Prod.ext (by omega) (by omega))
    -- Now `{qu, qv, (u+3), (v+3)}` are 4 distinct elements of `coreTrueSet g`, contradicting `coreSum g ≤ 3`!
    let pu : Fin (m + 4) × Fin (m + 4) := (⟨u.1 + 3, by omega⟩, ⟨u.2 + 3, by omega⟩)
    let pv : Fin (m + 4) × Fin (m + 4) := (⟨v.1 + 3, by omega⟩, ⟨v.2 + 3, by omega⟩)
    let F4 : Finset (Fin (m + 4) × Fin (m + 4)) := {qu, qv, pu, pv}
    have hsub : F4 ⊆ coreTrueSet g := by
      intro w hw; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_coreTrueSet]
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨hqu1, hqu2, hqu3, hqu4, hqu_t⟩
      · exact ⟨hqv1, hqv2, hqv3, hqv4, hqv_t⟩
      · exact ⟨by dsimp [pu]; omega, by dsimp [pu]; omega, by dsimp [pu]; omega, by dsimp [pu]; omega, huM.2.2.2.2⟩
      · exact ⟨by dsimp [pv]; omega, by dsimp [pv]; omega, by dsimp [pv]; omega, by dsimp [pv]; omega, hvM.2.2.2.2⟩
    have hpu_ne_pv : pu ≠ pv := fun h => huv (Prod.ext (by have := congrArg (fun x => x.1.val) h; dsimp [pu, pv] at this; omega)
      (by have := congrArg (fun x => x.2.val) h; dsimp [pu, pv] at this; omega))
    have hqu_ne_pu : qu ≠ pu := fun h => hqu_out (by rw [h]; dsimp [pu]; omega)
    have hqu_ne_pv : qu ≠ pv := fun h => hqu_out (by rw [h]; dsimp [pv]; omega)
    have hqv_ne_pu : qv ≠ pu := fun h => hqv_out (by rw [h]; dsimp [pu]; omega)
    have hqv_ne_pv : qv ≠ pv := fun h => hqv_out (by rw [h]; dsimp [pv]; omega)
    have hcard4 : F4.card = 4 := by
      simp only [F4]
      rw [Finset.card_insert_of_notMem (by simp [hqu_ne_qv, hqu_ne_pu, hqu_ne_pv]),
        Finset.card_insert_of_notMem (by simp [hqv_ne_pu, hqv_ne_pv]),
        Finset.card_insert_of_notMem (by simp [hpu_ne_pv]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    change F4.card ≤ coreSum g at hle
    omega

-- Helper: `intCoreSet g` of size 3 with `coreSum g ≤ 3` MUST be a tromino (`ConnInGrid (m - 2) 3`)!

lemma intCore_card3_mem_trom {m : ℕ} (hm : 4 ≤ m) {g : Fin (m + 4) → Fin (m + 4) → Bool}
    (hN : NeighborRect g) (hc3 : coreSum g ≤ 3) (hcard : (intCoreSet g).card = 3) :
    intCoreSet g ∈ ConnInGrid (m - 2) 3 := by
  have hcb0 : coreBorderSum (by omega) g = 0 := by have := coreSum_eq_border_add_int (by omega) g; omega
  have hallF := coreBorder_all_false_of_zero (by omega) hcb0
  rw [mem_connInGrid]
  refine ⟨fun p hp => let ⟨h1, h2, _⟩ := mem_intCoreSet.mp hp; ⟨h1, h2⟩, hcard, ?_⟩
  apply isConn_of_noIso_card_le_three _ (Finset.card_pos.mp (by omega)) (by omega)
  intro p hp
  have hpM := mem_intCoreSet.mp hp
  obtain ⟨q, hqadj, hqt⟩ := hN (⟨p.1 + 3, by omega⟩, ⟨p.2 + 3, by omega⟩)
  rw [hpM.2.2.2.2] at hqt
  have hqin : 3 ≤ q.1.val ∧ q.1.val ≤ m ∧ 3 ≤ q.2.val ∧ q.2.val ≤ m := by
    have hqb : 2 ≤ q.1.val ∧ q.1.val < m + 2 ∧ 2 ≤ q.2.val ∧ q.2.val < m + 2 := by
      rcases hqadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
        have := congrArg Fin.val e1 <;> dsimp at * <;> omega
    by_contra hnot
    -- Then `q` is on the core border, contradicting `hallF`!
    by_cases hr2 : q.1.val = 2
    · by_cases hc2 : q.2.val = 2
      · have : q = (⟨2, by omega⟩, ⟨2, by omega⟩) := Prod.ext (Fin.ext hr2) (Fin.ext hc2); rw [this, hallF.1] at hqt; cases hqt
      · by_cases hcm : q.2.val = m + 1
        · have : q = (⟨2, by omega⟩, ⟨m + 1, by omega⟩) := Prod.ext (Fin.ext hr2) (Fin.ext hcm); rw [this, hallF.2.1] at hqt; cases hqt
        · have hf := hallF.2.2.2.2.1 ⟨q.2.val - 3, by omega⟩
          have : q = (⟨2, by omega⟩, ⟨q.2.val - 3 + 3, by omega⟩) := Prod.ext (Fin.ext hr2) (Fin.ext (by dsimp; omega))
          rw [this, hf] at hqt; cases hqt
    · by_cases hrm : q.1.val = m + 1
      · by_cases hc2 : q.2.val = 2
        · have : q = (⟨m + 1, by omega⟩, ⟨2, by omega⟩) := Prod.ext (Fin.ext hrm) (Fin.ext hc2); rw [this, hallF.2.2.2.1] at hqt; cases hqt
        · by_cases hcm : q.2.val = m + 1
          · have : q = (⟨m + 1, by omega⟩, ⟨m + 1, by omega⟩) := Prod.ext (Fin.ext hrm) (Fin.ext hcm); rw [this, hallF.2.2.1] at hqt; cases hqt
          · have hf := hallF.2.2.2.2.2.1 ⟨q.2.val - 3, by omega⟩
            have : q = (⟨m + 1, by omega⟩, ⟨q.2.val - 3 + 3, by omega⟩) := Prod.ext (Fin.ext hrm) (Fin.ext (by dsimp; omega))
            rw [this, hf] at hqt; cases hqt
      · by_cases hc2 : q.2.val = 2
        · have hf := hallF.2.2.2.2.2.2.1 ⟨q.1.val - 3, by omega⟩
          have : q = (⟨q.1.val - 3 + 3, by omega⟩, ⟨2, by omega⟩) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hc2)
          rw [this, hf] at hqt; cases hqt
        · by_cases hcm : q.2.val = m + 1
          · have hf := hallF.2.2.2.2.2.2.2 ⟨q.1.val - 3, by omega⟩
            have : q = (⟨q.1.val - 3 + 3, by omega⟩, ⟨m + 1, by omega⟩) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hcm)
            rw [this, hf] at hqt; cases hqt
          · exact hnot ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨(q.1.val - 3, q.2.val - 3), mem_intCoreSet.mpr ⟨by omega, by omega, by omega, by omega,
      (congrArg₂ g (Fin.ext (by dsimp only; try omega)) (Fin.ext (by dsimp only; try omega))).trans hqt⟩, ?_⟩
  rcases hqadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
    have := congrArg Fin.val e1 <;> dsimp at *
  · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inr (by omega)⟩

-- Core-border plain predicate (separating Case 2a from Case 2b)!


lemma card_dom_containing_top {k j : ℕ} (hk : 2 ≤ k) (hj : j < k) :
    ((ConnInGrid k 2).filter fun S => (0, j) ∈ S).card =
      if j = 0 ∨ j = k - 1 then 2 else 3 := by
  classical
  let nbrs : Finset (ℕ × ℕ) := (Finset.range k ×ˢ Finset.range k).filter (GridAdj (0, j))
  have hbij : ((ConnInGrid k 2).filter fun S => (0, j) ∈ S).card = nbrs.card := by
    refine (Finset.card_bij (fun q _ => ({(0, j), q} : Finset (ℕ × ℕ))) ?_ ?_ ?_).symm
    · intro q hq
      simp only [nbrs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_filter, mem_connInGrid, Finset.mem_insert, true_or, and_true]
      refine ⟨fun p hp => by simp at hp; rcases hp with rfl | rfl; exact ⟨by omega, hj⟩; exact hq.1,
        Finset.card_pair (gridAdj_ne hq.2), ?_⟩
      apply isConn_of_noIso_card_le_three _ ⟨(0, j), by simp⟩ (by rw [Finset.card_pair (gridAdj_ne hq.2)]; omega)
      intro p hp; simp at hp; rcases hp with rfl | rfl
      · exact ⟨q, by simp, hq.2⟩
      · exact ⟨(0, j), by simp, gridAdj_symm hq.2⟩
    · intro q1 hq1 q2 hq2 heq
      simp only [nbrs, Finset.mem_filter] at hq1 hq2
      have h1 : q1 ∈ ({(0, j), q2} : Finset (ℕ × ℕ)) := heq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      exact h1.resolve_left (gridAdj_ne hq1.2).symm
    · intro S hS
      simp only [Finset.mem_filter, mem_connInGrid] at hS
      obtain ⟨⟨hSb, hSc, hSconn⟩, hmem⟩ := hS
      have hni := noIso_of_isConn_ge_two hSconn (by omega)
      obtain ⟨q, hqS, hadj⟩ := hni (0, j) hmem
      have hqB := hSb q hqS
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hqB.1, Finset.mem_range.mpr hqB.2⟩, hadj⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
      · rw [Finset.card_pair (gridAdj_ne hadj), hSc]
  rw [hbij]
  by_cases hj0 : j = 0
  · subst hj0; rw [if_pos (Or.inl rfl)]
    have heq : nbrs = {(1, 0), (0, 1)} := by
      ext ⟨r, c⟩; simp only [nbrs, GridAdj, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _⟩, (⟨rfl, h | h⟩ | ⟨rfl, h | h⟩)⟩ <;> omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨⟨by omega, by omega⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    rw [heq, Finset.card_pair (by decide)]
  · by_cases hjk : j = k - 1
    · subst hjk; rw [if_pos (Or.inr rfl)]
      have heq : nbrs = {(1, k - 1), (0, k - 2)} := by
        ext ⟨r, c⟩; simp only [nbrs, GridAdj, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _⟩, (⟨rfl, h | h⟩ | ⟨rfl, h | h⟩)⟩ <;> omega
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩
          · exact ⟨⟨by omega, by omega⟩, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
      rw [heq, Finset.card_pair (by intro h; simp at h)]
    · rw [if_neg (by omega)]
      have heq : nbrs = {(1, j), (0, j - 1), (0, j + 1)} := by
        ext ⟨r, c⟩; simp only [nbrs, GridAdj, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _⟩, (⟨rfl, h | h⟩ | ⟨rfl, h | h⟩)⟩ <;> omega
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩
          · exact ⟨⟨by omega, by omega⟩, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
          · exact ⟨⟨by omega, by omega⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by intro h; have := (Prod.mk.inj h).2; omega)]

lemma blockSumsRect_iff_blockSums {m : ℕ} (x : Fin (m + 4) → Fin (m + 4) → Bool) :
    BlockSumsRect x ↔ BlockSums (m + 2) 5 (fun r c => (x r c).toNat) := by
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


def plainOk (b1 b2 pb2 nb2 : Bool) : Prop :=
  b2 = true → b1 = true ∨ pb2 = true ∨ nb2 = true


def allCoreBorderPlain {m : ℕ} (hm : 2 ≤ m) (g : Fin (m + 4) → Fin (m + 4) → Bool) : Prop :=
  (∀ k : Fin (m - 2), plainOk (g ⟨1, by omega⟩ ⟨k.val + 3, by omega⟩)
    (g ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩) (g ⟨2, by omega⟩ ⟨k.val + 2, by omega⟩)
    (g ⟨2, by omega⟩ ⟨k.val + 4, by omega⟩)) ∧
  (∀ k : Fin (m - 2), plainOk (g ⟨m + 2, by omega⟩ ⟨k.val + 3, by omega⟩)
    (g ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩) (g ⟨m + 1, by omega⟩ ⟨k.val + 2, by omega⟩)
    (g ⟨m + 1, by omega⟩ ⟨k.val + 4, by omega⟩)) ∧
  (∀ k : Fin (m - 2), plainOk (g ⟨k.val + 3, by omega⟩ ⟨1, by omega⟩)
    (g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩) (g ⟨k.val + 2, by omega⟩ ⟨2, by omega⟩)
    (g ⟨k.val + 4, by omega⟩ ⟨2, by omega⟩)) ∧
  (∀ k : Fin (m - 2), plainOk (g ⟨k.val + 3, by omega⟩ ⟨m + 2, by omega⟩)
    (g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩) (g ⟨k.val + 2, by omega⟩ ⟨m + 1, by omega⟩)
    (g ⟨k.val + 4, by omega⟩ ⟨m + 1, by omega⟩))


open scoped Classical in
noncomputable def gridCount (m k s : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) : ℤ :=
  ∑ g : Fin (m + 4) → Fin (m + 4) → Bool,
    if BlockSums (m + 2) k (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ s ∧ P g then 1 else 0


lemma natCard_eq_gridCount (m k s : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) :
    (Nat.card {x : Fin (m + 4) → Fin (m + 4) → Bool //
      BlockSums (m + 2) k (fun r c => (x r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ x p.1 p.2 = true).card ≤ s ∧
      P x} : ℤ) = gridCount m k s P := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  unfold gridCount
  refine Finset.sum_congr rfl fun g _ => ?_
  have hiff : (BlockSums (m + 2) k (fun r c => (g r c).toNat) ∧
      (∀ p : Fin (m + 4) × Fin (m + 4), ∃ q, Adj p q ∧ g q.1 q.2 = g p.1 p.2) ∧
      (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
        2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 ∧ g p.1 p.2 = true).card ≤ s ∧ P g) ↔
      (BlockSums (m + 2) k (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ s ∧ P g) := Iff.rfl
  by_cases h : BlockSums (m + 2) k (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ s ∧ P g
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (mt hiff.mp h), if_neg h]; rfl


lemma validCount_eq_gridCount (m : ℕ) (P : (Fin (m + 4) → Fin (m + 4) → Bool) → Prop) :
    validCount m P = gridCount m 5 3 P := by
  classical
  unfold validCount gridCount
  refine Finset.sum_congr rfl fun g _ => ?_
  have hiff : (BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ P g) ↔
      (BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ P g) :=
    ⟨fun ⟨hB, hN, hc, hP⟩ => ⟨(blockSumsRect_iff_blockSums g).mp hB, hN, hc, hP⟩,
     fun ⟨hB, hN, hc, hP⟩ => ⟨(blockSumsRect_iff_blockSums g).mpr hB, hN, hc, hP⟩⟩
  by_cases h : BlockSumsRect g ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ P g
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]


noncomputable def hitCount (m : ℕ) (_hm : 4 ≤ m) (j : ℕ) : ℤ :=
  if hj : j < m - 2 then
    gridCount m 2 0 (fun g => g ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false)
  else 0


open scoped Classical in
noncomputable def xorCore {m : ℕ} (T : Finset (Fin (m + 4) × Fin (m + 4)))
    (g : Fin (m + 4) → Fin (m + 4) → Bool) : Fin (m + 4) → Fin (m + 4) → Bool :=
  fun r c => if (r, c) ∈ T then !g r c else g r c


lemma xorCore_invol {m : ℕ} (T : Finset (Fin (m + 4) × Fin (m + 4)))
    (g : Fin (m + 4) → Fin (m + 4) → Bool) :
    xorCore T (xorCore T g) = g := by
  funext r c; unfold xorCore; split_ifs <;> simp


lemma xorCore_of_notMem {m : ℕ} {T : Finset (Fin (m + 4) × Fin (m + 4))}
    {g : Fin (m + 4) → Fin (m + 4) → Bool} {r c : Fin (m + 4)} (h : (r, c) ∉ T) :
    xorCore T g r c = g r c := by
  unfold xorCore; exact if_neg h


lemma xorCore_of_mem {m : ℕ} {T : Finset (Fin (m + 4) × Fin (m + 4))}
    {g : Fin (m + 4) → Fin (m + 4) → Bool} {r c : Fin (m + 4)} (h : (r, c) ∈ T) :
    xorCore T g r c = !g r c := by
  unfold xorCore; exact if_pos h


lemma blockSums_xorCore_iff {m : ℕ} {T : Finset (Fin (m + 4) × Fin (m + 4))}
    (hT : ∀ p ∈ T, 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2)
    (hTc : T.card ≤ 5) {g : Fin (m + 4) → Fin (m + 4) → Bool}
    (hgT : ∀ p ∈ T, g p.1 p.2 = true) :
    BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ↔
      BlockSums (m + 2) (5 - T.card) (fun r c => (xorCore T g r c).toNat) := by
  classical
  have hsum : ∀ r c : ℕ, r + (m + 2) ≤ m + 4 → c + (m + 2) ≤ m + 4 →
      (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 4) × Fin (m + 4) =>
          r ≤ p.1.val ∧ p.1.val < r + (m + 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (m + 2)), (g p.1 p.2).toNat) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 4) × Fin (m + 4) =>
          r ≤ p.1.val ∧ p.1.val < r + (m + 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (m + 2)), (xorCore T g p.1 p.2).toNat) + T.card := by
    intro r c hr hc
    let B := Finset.univ.filter (fun p : Fin (m + 4) × Fin (m + 4) =>
      r ≤ p.1.val ∧ p.1.val < r + (m + 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (m + 2))
    have hsub : T ⊆ B := by
      intro p hp; have := hT p hp; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
    have h1 : ∑ p ∈ B \ T, (g p.1 p.2).toNat = ∑ p ∈ B \ T, (xorCore T g p.1 p.2).toNat :=
      Finset.sum_congr rfl fun p hp => by rw [xorCore_of_notMem (Finset.mem_sdiff.mp hp).2]
    have h2 : ∑ p ∈ T, (g p.1 p.2).toNat = T.card := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun p hp => by rw [hgT p hp]; rfl
    have h3 : ∑ p ∈ T, (xorCore T g p.1 p.2).toNat = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [xorCore_of_mem hp, hgT p hp]; rfl
    rw [h1, h2, h3, add_zero]
  constructor
  · intro h r c hr hc
    have h1 := h r c hr hc; dsimp only at h1 ⊢
    rw [hsum r c hr hc] at h1; omega
  · intro h r c hr hc
    have h1 := h r c hr hc; dsimp only at h1 ⊢
    rw [hsum r c hr hc, h1]; omega


lemma coreSum_xorCore {m : ℕ} {T : Finset (Fin (m + 4) × Fin (m + 4))}
    (hT : ∀ p ∈ T, 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2)
    {g : Fin (m + 4) → Fin (m + 4) → Bool} (hgT : ∀ p ∈ T, g p.1 p.2 = true) :
    coreSum g = coreSum (xorCore T g) + T.card := by
  classical
  have h1 : coreTrueSet g = coreTrueSet (xorCore T g) ∪ T := by
    ext p; simp only [mem_coreTrueSet, Finset.mem_union]
    by_cases hp : p ∈ T
    · have hTp := hT p hp
      have hgf : xorCore T g p.1 p.2 = false := by rw [xorCore_of_mem hp, hgT p hp]; rfl
      simp [hp, hTp, hgT p hp, hgf]
    · simp [hp, xorCore_of_notMem hp]
  have hdisj : Disjoint (coreTrueSet (xorCore T g)) T := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hgt := (mem_coreTrueSet.mp hp1).2.2.2.2
    rw [xorCore_of_mem hp2, hgT p hp2] at hgt; cases hgt
  change (coreTrueSet g).card = (coreTrueSet (xorCore T g)).card + T.card
  rw [h1, Finset.card_union_of_disjoint hdisj]


def shiftSet {m : ℕ} (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 < m - 2 ∧ p.2 < m - 2) :
    Finset (Fin (m + 4) × Fin (m + 4)) :=
  S.attach.image fun ⟨p, hp⟩ => (⟨p.1 + 3, by have := (hS p hp).1; omega⟩, ⟨p.2 + 3, by have := (hS p hp).2; omega⟩)


lemma mem_shiftSet {m : ℕ} {S : Finset (ℕ × ℕ)} (hS : ∀ p ∈ S, p.1 < m - 2 ∧ p.2 < m - 2)
    {q : Fin (m + 4) × Fin (m + 4)} :
    q ∈ shiftSet S hS ↔ 3 ≤ q.1.val ∧ q.1.val < m + 1 ∧ 3 ≤ q.2.val ∧ q.2.val < m + 1 ∧ (q.1.val - 3, q.2.val - 3) ∈ S := by
  unfold shiftSet
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    have := hS (a, b) hab; dsimp only at *
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    convert hab using 1; exact Prod.ext (by omega) (by omega)
  · rintro ⟨h1, h2, h3, h4, hmem⟩
    exact ⟨(q.1.val - 3, q.2.val - 3), hmem, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩


lemma shiftSet_card {m : ℕ} {S : Finset (ℕ × ℕ)} (hS : ∀ p ∈ S, p.1 < m - 2 ∧ p.2 < m - 2) :
    (shiftSet S hS).card = S.card := by
  unfold shiftSet
  rw [Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro x y heq
    rcases x with ⟨⟨a1, b1⟩, h1⟩; rcases y with ⟨⟨a2, b2⟩, h2⟩
    simp at heq
    exact Subtype.ext (Prod.ext heq.1 heq.2)


lemma intCore_false_neighbor {m : ℕ} (hm : 4 ≤ m) (g : Fin (m + 4) → Fin (m + 4) → Bool)
    (h0 : ∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → g r c = false)
    (p : Fin (m + 4) × Fin (m + 4))
    (hp : 3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1) :
    ∃ q, AdjRect p q ∧ g q.1 q.2 = g p.1 p.2 := by
  rw [h0 p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  by_cases hr : p.1.val = 3
  · refine ⟨(⟨4, by omega⟩, p.2), Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, ?_⟩
    exact h0 ⟨4, by omega⟩ p.2 (by dsimp; omega) (by dsimp; omega) hp.2.2.1 hp.2.2.2
  · refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, ?_⟩
    exact h0 ⟨p.1.val - 1, by omega⟩ p.2 (by dsimp; omega) (by dsimp; omega) hp.2.2.1 hp.2.2.2


lemma core_zero_neighbor {m : ℕ} (hm : 4 ≤ m) (g : Fin (m + 4) → Fin (m + 4) → Bool)
    (hc0 : coreSum g = 0) (p : Fin (m + 4) × Fin (m + 4))
    (hp : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2) :
    ∃ q, AdjRect p q ∧ g q.1 q.2 = g p.1 p.2 := by
  have hall : ∀ r c : Fin (m + 4), 2 ≤ r.val → r.val < m + 2 → 2 ≤ c.val → c.val < m + 2 → g r c = false := by
    intro r c h1 h2 h3 h4
    cases hg : g r c
    · rfl
    · exfalso
      have hmem : (r, c) ∈ coreTrueSet g := mem_coreTrueSet.mpr ⟨h1, h2, h3, h4, hg⟩
      have hpos : 0 < coreSum g := Finset.card_pos.mpr ⟨(r, c), hmem⟩
      omega
  rw [hall p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  by_cases hr : p.1.val = 2
  · refine ⟨(⟨3, by omega⟩, p.2), Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, ?_⟩
    exact hall ⟨3, by omega⟩ p.2 (by dsimp; omega) (by dsimp; omega) hp.2.2.1 hp.2.2.2
  · refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, ?_⟩
    exact hall ⟨p.1.val - 1, by omega⟩ p.2 (by dsimp; omega) (by dsimp; omega) hp.2.2.1 hp.2.2.2


lemma false_cell_neighbor_of_coreSum_le3 {m : ℕ} (_hm : 4 ≤ m) (g : Fin (m + 4) → Fin (m + 4) → Bool)
    (hc3 : coreSum g ≤ 3) (p : Fin (m + 4) × Fin (m + 4))
    (hp : 3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1) (hpf : g p.1 p.2 = false) :
    ∃ q, AdjRect p q ∧ g q.1 q.2 = g p.1 p.2 := by
  rw [hpf]
  let q1 : Fin (m + 4) × Fin (m + 4) := (⟨p.1.val - 1, by omega⟩, p.2)
  let q2 : Fin (m + 4) × Fin (m + 4) := (⟨p.1.val + 1, by omega⟩, p.2)
  let q3 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨p.2.val - 1, by omega⟩)
  let q4 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨p.2.val + 1, by omega⟩)
  cases h1 : g q1.1 q1.2
  · exact ⟨q1, Or.inr ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, h1⟩
  cases h2 : g q2.1 q2.2
  · exact ⟨q2, Or.inr ⟨rfl, Or.inl rfl⟩, h2⟩
  cases h3 : g q3.1 q3.2
  · exact ⟨q3, Or.inl ⟨rfl, Or.inr (by dsimp [q3]; omega)⟩, h3⟩
  cases h4 : g q4.1 q4.2
  · exact ⟨q4, Or.inl ⟨rfl, Or.inl rfl⟩, h4⟩
  exfalso
  let F4 : Finset (Fin (m + 4) × Fin (m + 4)) := {q1, q2, q3, q4}
  have hsub : F4 ⊆ coreTrueSet g := by
    intro w hw; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_coreTrueSet]
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨by dsimp [q1]; omega, by dsimp [q1]; omega, by dsimp [q1]; omega, by dsimp [q1]; omega, h1⟩
    · exact ⟨by dsimp [q2]; omega, by dsimp [q2]; omega, by dsimp [q2]; omega, by dsimp [q2]; omega, h2⟩
    · exact ⟨by dsimp [q3]; omega, by dsimp [q3]; omega, by dsimp [q3]; omega, by dsimp [q3]; omega, h3⟩
    · exact ⟨by dsimp [q4]; omega, by dsimp [q4]; omega, by dsimp [q4]; omega, by dsimp [q4]; omega, h4⟩
  have hne : q1 ≠ q2 ∧ q1 ≠ q3 ∧ q1 ≠ q4 ∧ q2 ≠ q3 ∧ q2 ≠ q4 ∧ q3 ≠ q4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; have e1 := congrArg (fun x => x.1.val) h; have e2 := congrArg (fun x => x.2.val) h; dsimp [q1, q2, q3, q4] at e1 e2; omega)
  have hcard : F4.card = 4 := by
    simp only [F4]
    rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hne.2.2.2.2.2]), Finset.card_singleton]
  have hle : F4.card ≤ coreSum g := Finset.card_le_card hsub
  omega


lemma blockSums2_top1_false_neighbor {m j : ℕ} (hm : 4 ≤ m) (hj : j < m - 2)
    (g : Fin (m + 4) → Fin (m + 4) → Bool)
    (hB : BlockSums (m + 2) 2 (fun r c => (g r c).toNat))
    (_h1f : g ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false) :
    g ⟨0, by omega⟩ ⟨j + 3, by omega⟩ = false ∨
    g ⟨1, by omega⟩ ⟨j + 2, by omega⟩ = false ∨
    g ⟨1, by omega⟩ ⟨j + 4, by omega⟩ = false := by
  cases h0 : g ⟨0, by omega⟩ ⟨j + 3, by omega⟩
  · exact Or.inl rfl
  cases hl : g ⟨1, by omega⟩ ⟨j + 2, by omega⟩
  · exact Or.inr (Or.inl rfl)
  cases hr : g ⟨1, by omega⟩ ⟨j + 4, by omega⟩
  · exact Or.inr (Or.inr rfl)
  exfalso
  let p1 : Fin (m + 4) × Fin (m + 4) := (⟨0, by omega⟩, ⟨j + 3, by omega⟩)
  let p2 : Fin (m + 4) × Fin (m + 4) := (⟨1, by omega⟩, ⟨j + 2, by omega⟩)
  let p3 : Fin (m + 4) × Fin (m + 4) := (⟨1, by omega⟩, ⟨j + 4, by omega⟩)
  let F3 : Finset (Fin (m + 4) × Fin (m + 4)) := {p1, p2, p3}
  let B0 := Finset.univ.filter (fun p : Fin (m + 4) × Fin (m + 4) =>
    0 ≤ p.1.val ∧ p.1.val < 0 + (m + 2) ∧ 0 ≤ p.2.val ∧ p.2.val < 0 + (m + 2))
  have hsub : F3 ⊆ B0 := by
    intro w hw; simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with rfl | rfl | rfl
    · exact ⟨by simp [p1], by simp [p1], by simp [p1], by simp [p1]; try omega⟩
    · exact ⟨by simp [p2], by simp [p2]; try omega, by simp [p2], by simp [p2]; try omega⟩
    · exact ⟨by simp [p3], by simp [p3]; try omega, by simp [p3], by simp [p3]; try omega⟩
  have hne : p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 := by
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; have e1 := congrArg (fun x => x.1.val) h; have e2 := congrArg (fun x => x.2.val) h; dsimp [p1, p2, p3] at e1 e2; omega)
  have hcard : F3.card = 3 := by
    simp only [F3]
    rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1]),
      Finset.card_insert_of_notMem (by simp [hne.2.2]), Finset.card_singleton]
  have hle : ∑ p ∈ F3, (g p.1 p.2).toNat ≤ ∑ p ∈ B0, (g p.1 p.2).toNat :=
    Finset.sum_le_sum_of_subset hsub
  have hF3sum : ∑ p ∈ F3, (g p.1 p.2).toNat = 3 := by
    rw [← hcard, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact congrArg Bool.toNat h0
    · exact congrArg Bool.toNat hl
    · exact congrArg Bool.toNat hr
  have hB0sum := hB 0 0 (by omega) (by omega)
  change ∑ p ∈ B0, (g p.1 p.2).toNat = 2 at hB0sum
  omega


lemma coreBorder_false_neighbor_of_le1 {m : ℕ} (hm : 4 ≤ m) (g : Fin (m + 4) → Fin (m + 4) → Bool)
    (hcb : coreBorderSum (by omega) g ≤ 1) (p : Fin (m + 4) × Fin (m + 4))
    (hp_in : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2)
    (hp_bdy : p.1.val = 2 ∨ p.1.val = m + 1 ∨ p.2.val = 2 ∨ p.2.val = m + 1)
    (_hpf : g p.1 p.2 = false) :
    ∃ q, AdjRect p q ∧ g q.1 q.2 = false ∧
      (q.1.val = 2 ∨ q.1.val = m + 1 ∨ q.2.val = 2 ∨ q.2.val = m + 1) ∧
      2 ≤ q.1.val ∧ q.1.val < m + 2 ∧ 2 ≤ q.2.val ∧ q.2.val < m + 2 := by
  have hnot_both : ∀ (q1 q2 : Fin (m + 4) × Fin (m + 4)), q1 ≠ q2 →
      (2 ≤ q1.1.val ∧ q1.1.val < m + 2 ∧ 2 ≤ q1.2.val ∧ q1.2.val < m + 2) →
      (q1.1.val = 2 ∨ q1.1.val = m + 1 ∨ q1.2.val = 2 ∨ q1.2.val = m + 1) →
      (2 ≤ q2.1.val ∧ q2.1.val < m + 2 ∧ 2 ≤ q2.2.val ∧ q2.2.val < m + 2) →
      (q2.1.val = 2 ∨ q2.1.val = m + 1 ∨ q2.2.val = 2 ∨ q2.2.val = m + 1) →
      g q1.1 q1.2 = false ∨ g q2.1 q2.2 = false := by
    intro q1 q2 hne h1in h1b h2in h2b
    cases g1 : g q1.1 q1.2; · exact Or.inl rfl
    cases g2 : g q2.1 q2.2; · exact Or.inr rfl
    exfalso
    let intF := Finset.univ.filter fun w : Fin (m + 4) × Fin (m + 4) =>
      3 ≤ w.1.val ∧ w.1.val < m + 1 ∧ 3 ≤ w.2.val ∧ w.2.val < m + 1 ∧ g w.1 w.2 = true
    have hint_card : intF.card = (intCoreSet g).card := by
      refine Finset.card_bij (fun w _ => (w.1.val - 3, w.2.val - 3)) ?_ ?_ ?_
      · intro w hw; simp only [intF, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [mem_intCoreSet]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        convert hw.2.2.2.2 using 2 <;> (ext; dsimp; omega)
      · intro a ha b hb heq
        simp only [intF, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Prod.mk.injEq] at heq; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q hq; rw [mem_intCoreSet] at hq
        refine ⟨(⟨q.1 + 3, hq.2.2.1⟩, ⟨q.2 + 3, hq.2.2.2.1⟩), ?_, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
        simp only [intF, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, by omega, by omega, hq.2.2.2.2⟩
    have hsub1 : intF ⊆ coreTrueSet g := by
      intro w hw; simp only [intF, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [mem_coreTrueSet]; exact ⟨by omega, by omega, by omega, by omega, hw.2.2.2.2⟩
    have hdisj : Disjoint ({q1, q2} : Finset _) intF := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      simp only [intF, Finset.mem_filter, Finset.mem_univ, true_and] at hw2
      rcases hw1 with rfl | rfl <;> omega
    have hsub2 : ({q1, q2} : Finset _) ∪ intF ⊆ coreTrueSet g := by
      refine Finset.union_subset ?_ hsub1
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_coreTrueSet]; rcases hw with rfl | rfl
      · exact ⟨h1in.1, h1in.2.1, h1in.2.2.1, h1in.2.2.2, g1⟩
      · exact ⟨h2in.1, h2in.2.1, h2in.2.2.1, h2in.2.2.2, g2⟩
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, hint_card] at hle
    have hcs := coreSum_eq_border_add_int (by omega) g
    change 2 + (intCoreSet g).card ≤ coreSum g at hle
    omega
  rcases hp_bdy with hr2 | hrm | hc2 | hcm
  · by_cases hc2' : p.2.val = 2
    · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨3, by omega⟩)
      let q2 : Fin (m + 4) × Fin (m + 4) := (⟨3, by omega⟩, p.2)
      rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
          (by dsimp [q1]; omega) (Or.inl hr2) (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inl hc2'))) with hf | hf
      · exact ⟨q1, Or.inl ⟨rfl, Or.inl (by dsimp [q1]; omega)⟩, hf, Or.inl hr2, by dsimp [q1]; omega⟩
      · exact ⟨q2, Or.inr ⟨rfl, Or.inl (by dsimp [q2]; omega)⟩, hf, Or.inr (Or.inr (Or.inl hc2')), by dsimp [q2]; omega⟩
    · by_cases hcm' : p.2.val = m + 1
      · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨m, by omega⟩)
        let q2 : Fin (m + 4) × Fin (m + 4) := (⟨3, by omega⟩, p.2)
        rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
            (by dsimp [q1]; omega) (Or.inl hr2) (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inr hcm'))) with hf | hf
        · exact ⟨q1, Or.inl ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, hf, Or.inl hr2, by dsimp [q1]; omega⟩
        · exact ⟨q2, Or.inr ⟨rfl, Or.inl (by dsimp [q2]; omega)⟩, hf, Or.inr (Or.inr (Or.inr hcm')), by dsimp [q2]; omega⟩
      · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨p.2.val - 1, by omega⟩)
        let q2 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨p.2.val + 1, by omega⟩)
        rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.2.val) h; dsimp [q1, q2] at this; omega)
            (by dsimp [q1]; omega) (Or.inl hr2) (by dsimp [q2]; omega) (Or.inl hr2) with hf | hf
        · exact ⟨q1, Or.inl ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, hf, Or.inl hr2, by dsimp [q1]; omega⟩
        · exact ⟨q2, Or.inl ⟨rfl, Or.inl rfl⟩, hf, Or.inl hr2, by dsimp [q2]; omega⟩
  · by_cases hc2' : p.2.val = 2
    · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨3, by omega⟩)
      let q2 : Fin (m + 4) × Fin (m + 4) := (⟨m, by omega⟩, p.2)
      rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
          (by dsimp [q1]; omega) (Or.inr (Or.inl hrm)) (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inl hc2'))) with hf | hf
      · exact ⟨q1, Or.inl ⟨rfl, Or.inl (by dsimp [q1]; omega)⟩, hf, Or.inr (Or.inl hrm), by dsimp [q1]; omega⟩
      · exact ⟨q2, Or.inr ⟨rfl, Or.inr (by dsimp [q2]; omega)⟩, hf, Or.inr (Or.inr (Or.inl hc2')), by dsimp [q2]; omega⟩
    · by_cases hcm' : p.2.val = m + 1
      · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨m, by omega⟩)
        let q2 : Fin (m + 4) × Fin (m + 4) := (⟨m, by omega⟩, p.2)
        rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
            (by dsimp [q1]; omega) (Or.inr (Or.inl hrm)) (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inr hcm'))) with hf | hf
        · exact ⟨q1, Or.inl ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, hf, Or.inr (Or.inl hrm), by dsimp [q1]; omega⟩
        · exact ⟨q2, Or.inr ⟨rfl, Or.inr (by dsimp [q2]; omega)⟩, hf, Or.inr (Or.inr (Or.inr hcm')), by dsimp [q2]; omega⟩
      · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨p.2.val - 1, by omega⟩)
        let q2 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨p.2.val + 1, by omega⟩)
        rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.2.val) h; dsimp [q1, q2] at this; omega)
            (by dsimp [q1]; omega) (Or.inr (Or.inl hrm)) (by dsimp [q2]; omega) (Or.inr (Or.inl hrm)) with hf | hf
        · exact ⟨q1, Or.inl ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, hf, Or.inr (Or.inl hrm), by dsimp [q1]; omega⟩
        · exact ⟨q2, Or.inl ⟨rfl, Or.inl rfl⟩, hf, Or.inr (Or.inl hrm), by dsimp [q2]; omega⟩
  · by_cases hr2' : p.1.val = 2
    · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨3, by omega⟩)
      let q2 : Fin (m + 4) × Fin (m + 4) := (⟨3, by omega⟩, p.2)
      rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
          (by dsimp [q1]; omega) (Or.inl hr2') (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inl hc2))) with hf | hf
      · exact ⟨q1, Or.inl ⟨rfl, Or.inl (by dsimp [q1]; omega)⟩, hf, Or.inl hr2', by dsimp [q1]; omega⟩
      · exact ⟨q2, Or.inr ⟨rfl, Or.inl (by dsimp [q2]; omega)⟩, hf, Or.inr (Or.inr (Or.inl hc2)), by dsimp [q2]; omega⟩
    · by_cases hrm' : p.1.val = m + 1
      · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨3, by omega⟩)
        let q2 : Fin (m + 4) × Fin (m + 4) := (⟨m, by omega⟩, p.2)
        rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
            (by dsimp [q1]; omega) (Or.inr (Or.inl hrm')) (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inl hc2))) with hf | hf
        · exact ⟨q1, Or.inl ⟨rfl, Or.inl (by dsimp [q1]; omega)⟩, hf, Or.inr (Or.inl hrm'), by dsimp [q1]; omega⟩
        · exact ⟨q2, Or.inr ⟨rfl, Or.inr (by dsimp [q2]; omega)⟩, hf, Or.inr (Or.inr (Or.inl hc2)), by dsimp [q2]; omega⟩
      · let q1 : Fin (m + 4) × Fin (m + 4) := (⟨p.1.val - 1, by omega⟩, p.2)
        let q2 : Fin (m + 4) × Fin (m + 4) := (⟨p.1.val + 1, by omega⟩, p.2)
        rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
            (by dsimp [q1]; omega) (Or.inr (Or.inr (Or.inl hc2))) (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inl hc2))) with hf | hf
        · exact ⟨q1, Or.inr ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, hf, Or.inr (Or.inr (Or.inl hc2)), by dsimp [q1]; omega⟩
        · exact ⟨q2, Or.inr ⟨rfl, Or.inl rfl⟩, hf, Or.inr (Or.inr (Or.inl hc2)), by dsimp [q2]; omega⟩
  · by_cases hr2' : p.1.val = 2
    · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨m, by omega⟩)
      let q2 : Fin (m + 4) × Fin (m + 4) := (⟨3, by omega⟩, p.2)
      rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
          (by dsimp [q1]; omega) (Or.inl hr2') (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inr hcm))) with hf | hf
      · exact ⟨q1, Or.inl ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, hf, Or.inl hr2', by dsimp [q1]; omega⟩
      · exact ⟨q2, Or.inr ⟨rfl, Or.inl (by dsimp [q2]; omega)⟩, hf, Or.inr (Or.inr (Or.inr hcm)), by dsimp [q2]; omega⟩
    · by_cases hrm' : p.1.val = m + 1
      · let q1 : Fin (m + 4) × Fin (m + 4) := (p.1, ⟨m, by omega⟩)
        let q2 : Fin (m + 4) × Fin (m + 4) := (⟨m, by omega⟩, p.2)
        rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
            (by dsimp [q1]; omega) (Or.inr (Or.inl hrm')) (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inr hcm))) with hf | hf
        · exact ⟨q1, Or.inl ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, hf, Or.inr (Or.inl hrm'), by dsimp [q1]; omega⟩
        · exact ⟨q2, Or.inr ⟨rfl, Or.inr (by dsimp [q2]; omega)⟩, hf, Or.inr (Or.inr (Or.inr hcm)), by dsimp [q2]; omega⟩
      · let q1 : Fin (m + 4) × Fin (m + 4) := (⟨p.1.val - 1, by omega⟩, p.2)
        let q2 : Fin (m + 4) × Fin (m + 4) := (⟨p.1.val + 1, by omega⟩, p.2)
        rcases hnot_both q1 q2 (fun h => by have := congrArg (fun x => x.1.val) h; dsimp [q1, q2] at this; omega)
            (by dsimp [q1]; omega) (Or.inr (Or.inr (Or.inr hcm))) (by dsimp [q2]; omega) (Or.inr (Or.inr (Or.inr hcm))) with hf | hf
        · exact ⟨q1, Or.inr ⟨rfl, Or.inr (by dsimp [q1]; omega)⟩, hf, Or.inr (Or.inr (Or.inr hcm)), by dsimp [q1]; omega⟩
        · exact ⟨q2, Or.inr ⟨rfl, Or.inl rfl⟩, hf, Or.inr (Or.inr (Or.inr hcm)), by dsimp [q2]; omega⟩


lemma validCount_k2a_one_grid {m : ℕ} (hm : 4 ≤ m) (S : Finset (ℕ × ℕ)) (hS : S ∈ ConnInGrid (m - 2) 2) :
    validCount m (fun g => intCoreSet g = S ∧ allCoreBorderPlain (by omega) g) =
      gridCount m 3 1 (fun g => ∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → g r c = false) := by
  classical
  have hS' := mem_connInGrid.mp hS
  let T := shiftSet S hS'.1
  have hT_core : ∀ p ∈ T, 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 := fun p hp => by
    have := (mem_shiftSet hS'.1).mp hp; omega
  have hT_int : ∀ p ∈ T, 3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 := fun p hp => by
    have := (mem_shiftSet hS'.1).mp hp; omega
  have hT_card : T.card = 2 := by rw [shiftSet_card, hS'.2.1]
  rw [validCount_eq_gridCount]
  unfold gridCount
  let e : (Fin (m + 4) → Fin (m + 4) → Bool) ≃ (Fin (m + 4) → Fin (m + 4) → Bool) :=
    ⟨xorCore T, xorCore T, xorCore_invol T, xorCore_invol T⟩
  refine Fintype.sum_equiv e _ _ fun g => ?_
  set g' := e g
  have hg'_eq : g' = xorCore T g := rfl
  have hint_iff : (intCoreSet g = S) ↔
      ((∀ p ∈ T, g p.1 p.2 = true) ∧
       (∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → g' r c = false)) := by
    constructor
    · intro hEq
      refine ⟨fun p hp => ?_, fun r c h1 h2 h3 h4 => ?_⟩
      · have hmp := (mem_shiftSet hS'.1).mp hp
        have hmem : (p.1.val - 3, p.2.val - 3) ∈ intCoreSet g := hEq.symm ▸ hmp.2.2.2.2
        have hg := (mem_intCoreSet.mp hmem).2.2.2.2
        convert hg using 2 <;> (ext; dsimp; omega)
      · by_cases hp : (r, c) ∈ T
        · have hmp := (mem_shiftSet hS'.1).mp hp
          have hmem : (r.val - 3, c.val - 3) ∈ intCoreSet g := hEq.symm ▸ hmp.2.2.2.2
          have hg : g r c = true := by convert (mem_intCoreSet.mp hmem).2.2.2.2 using 2 <;> (ext; dsimp; omega)
          rw [hg'_eq, xorCore_of_mem hp, hg]; rfl
        · rw [hg'_eq, xorCore_of_notMem hp]
          cases hgr : g r c
          · rfl
          · exfalso; apply hp; rw [mem_shiftSet]; dsimp only
            refine ⟨h1, h2, h3, h4, ?_⟩
            rw [← hEq, mem_intCoreSet]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
            convert hgr using 2 <;> (ext; dsimp; omega)
    · rintro ⟨hgT, hg'0⟩
      ext ⟨a, b⟩; simp only [mem_intCoreSet]
      constructor
      · rintro ⟨h1, h2, h3, h4, hgt⟩
        by_contra hnot
        have hp : ((⟨a + 3, h3⟩ : Fin (m + 4)), (⟨b + 3, h4⟩ : Fin (m + 4))) ∉ T := by
          intro hm'; have := (mem_shiftSet hS'.1).mp hm'; dsimp at this
          exact hnot (by convert this.2.2.2.2 using 1; exact Prod.ext (by omega) (by omega))
        have hf := hg'0 ⟨a + 3, h3⟩ ⟨b + 3, h4⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        rw [hg'_eq, xorCore_of_notMem hp, hgt] at hf; cases hf
      · intro hab
        have hB := hS'.1 (a, b) hab
        have hp : ((⟨a + 3, by omega⟩ : Fin (m + 4)), (⟨b + 3, by omega⟩ : Fin (m + 4))) ∈ T := by
          rw [mem_shiftSet]; dsimp only
          refine ⟨by omega, by omega, by omega, by omega, ?_⟩
          convert hab using 1; exact Prod.ext (by omega) (by omega)
        exact ⟨hB.1, hB.2, by omega, by omega, hgT _ hp⟩
  by_cases hgT : ∀ p ∈ T, g p.1 p.2 = true
  · have hB_iff := blockSums_xorCore_iff hT_core (by omega) hgT
    rw [hT_card, ← hg'_eq] at hB_iff
    have hcs_eq := coreSum_xorCore hT_core hgT
    rw [hT_card, ← hg'_eq] at hcs_eq
    have hiff : (BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ intCoreSet g = S ∧ allCoreBorderPlain (by omega) g) ↔
        (BlockSums (m + 2) 3 (fun r c => (g' r c).toNat) ∧ NeighborRect g' ∧ coreSum g' ≤ 1 ∧
         ∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → g' r c = false) := by
      have hsame_out : ∀ r c : Fin (m + 4), ¬(3 ≤ r.val ∧ r.val < m + 1 ∧ 3 ≤ c.val ∧ c.val < m + 1) → g' r c = g r c :=
        fun r c h => xorCore_of_notMem (fun hp => h (hT_int (r, c) hp))
      have hplain_eq : allCoreBorderPlain (by omega) g' ↔ allCoreBorderPlain (by omega) g := by
        unfold allCoreBorderPlain plainOk
        have h1 : ∀ k : Fin (m - 2), g' ⟨1, by omega⟩ ⟨k.val + 3, by omega⟩ = g ⟨1, by omega⟩ ⟨k.val + 3, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h2 : ∀ k : Fin (m - 2), g' ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩ = g ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h3 : ∀ k : Fin (m - 2), g' ⟨2, by omega⟩ ⟨k.val + 2, by omega⟩ = g ⟨2, by omega⟩ ⟨k.val + 2, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h4 : ∀ k : Fin (m - 2), g' ⟨2, by omega⟩ ⟨k.val + 4, by omega⟩ = g ⟨2, by omega⟩ ⟨k.val + 4, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h5 : ∀ k : Fin (m - 2), g' ⟨m + 2, by omega⟩ ⟨k.val + 3, by omega⟩ = g ⟨m + 2, by omega⟩ ⟨k.val + 3, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h6 : ∀ k : Fin (m - 2), g' ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩ = g ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h7 : ∀ k : Fin (m - 2), g' ⟨m + 1, by omega⟩ ⟨k.val + 2, by omega⟩ = g ⟨m + 1, by omega⟩ ⟨k.val + 2, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h8 : ∀ k : Fin (m - 2), g' ⟨m + 1, by omega⟩ ⟨k.val + 4, by omega⟩ = g ⟨m + 1, by omega⟩ ⟨k.val + 4, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h9 : ∀ k : Fin (m - 2), g' ⟨k.val + 3, by omega⟩ ⟨1, by omega⟩ = g ⟨k.val + 3, by omega⟩ ⟨1, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h10 : ∀ k : Fin (m - 2), g' ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩ = g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h11 : ∀ k : Fin (m - 2), g' ⟨k.val + 2, by omega⟩ ⟨2, by omega⟩ = g ⟨k.val + 2, by omega⟩ ⟨2, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h12 : ∀ k : Fin (m - 2), g' ⟨k.val + 4, by omega⟩ ⟨2, by omega⟩ = g ⟨k.val + 4, by omega⟩ ⟨2, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h13 : ∀ k : Fin (m - 2), g' ⟨k.val + 3, by omega⟩ ⟨m + 2, by omega⟩ = g ⟨k.val + 3, by omega⟩ ⟨m + 2, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h14 : ∀ k : Fin (m - 2), g' ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩ = g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h15 : ∀ k : Fin (m - 2), g' ⟨k.val + 2, by omega⟩ ⟨m + 1, by omega⟩ = g ⟨k.val + 2, by omega⟩ ⟨m + 1, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        have h16 : ∀ k : Fin (m - 2), g' ⟨k.val + 4, by omega⟩ ⟨m + 1, by omega⟩ = g ⟨k.val + 4, by omega⟩ ⟨m + 1, by omega⟩ := fun k => hsame_out _ _ (by intro h; simp at h)
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
      constructor
      · rintro ⟨hB, hN, hc3, hEq, hplain⟩
        have hg'0 := (hint_iff.mp hEq).2
        refine ⟨hB_iff.mp hB, ?_, by omega, hg'0⟩
        intro p
        by_cases hp_int : 3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1
        · exact intCore_false_neighbor hm g' hg'0 p hp_int
        · by_cases hp_bdy : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2
          · have hgp_eq : g' p.1 p.2 = g p.1 p.2 := hsame_out p.1 p.2 hp_int
            cases hgp : g p.1 p.2
            · rw [hgp_eq, hgp]
              have hcb1 : coreBorderSum (by omega) g' ≤ 1 := by have := coreSum_eq_border_add_int (by omega) g'; omega
              obtain ⟨q, hadj, hqf, _, _⟩ := coreBorder_false_neighbor_of_le1 hm g' hcb1 p hp_bdy (by omega) (by rw [hgp_eq, hgp])
              exact ⟨q, hadj, hqf⟩
            · rw [hgp_eq, hgp]
              by_cases hcor : (p.1.val = 2 ∨ p.1.val = m + 1) ∧ (p.2.val = 2 ∨ p.2.val = m + 1)
              · obtain ⟨q, hadj, hqt⟩ := hN p
                rw [hgp] at hqt
                have hq_not_int : ¬(3 ≤ q.1.val ∧ q.1.val < m + 1 ∧ 3 ≤ q.2.val ∧ q.2.val < m + 1) := by
                  rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
                    have he := congrArg Fin.val e1 <;> dsimp at * <;> omega
                exact ⟨q, hadj, by rw [hsame_out q.1 q.2 hq_not_int, hqt]⟩
              · have hpl' := hplain_eq.mpr hplain
                by_cases hr2 : p.1.val = 2
                · have h3 : 3 ≤ p.2.val ∧ p.2.val < m + 1 := by omega
                  have hp' := hpl'.1 ⟨p.2.val - 3, by omega⟩ (by convert (hgp_eq.trans hgp) using 2 <;> (ext; dsimp; try omega))
                  rcases hp' with a | b | c
                  · exact ⟨(⟨1, by omega⟩, p.2), Or.inr ⟨rfl, Or.inr (by simp; omega)⟩, by convert a using 2; ext; dsimp; omega⟩
                  · exact ⟨(p.1, ⟨p.2.val - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, by convert b using 2 <;> (ext; dsimp; try omega)⟩
                  · exact ⟨(p.1, ⟨p.2.val + 1, by omega⟩), Or.inl ⟨rfl, Or.inl rfl⟩, by convert c using 2 <;> (ext; dsimp; try omega)⟩
                · by_cases hrm : p.1.val = m + 1
                  · have h3 : 3 ≤ p.2.val ∧ p.2.val < m + 1 := by omega
                    have hp' := hpl'.2.1 ⟨p.2.val - 3, by omega⟩ (by convert (hgp_eq.trans hgp) using 2 <;> (ext; dsimp; try omega))
                    rcases hp' with a | b | c
                    · exact ⟨(⟨m + 2, by omega⟩, p.2), Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, by convert a using 2; ext; dsimp; omega⟩
                    · exact ⟨(p.1, ⟨p.2.val - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, by convert b using 2 <;> (ext; dsimp; try omega)⟩
                    · exact ⟨(p.1, ⟨p.2.val + 1, by omega⟩), Or.inl ⟨rfl, Or.inl rfl⟩, by convert c using 2 <;> (ext; dsimp; try omega)⟩
                  · by_cases hc2 : p.2.val = 2
                    · have h3 : 3 ≤ p.1.val ∧ p.1.val < m + 1 := by omega
                      have hp' := hpl'.2.2.1 ⟨p.1.val - 3, by omega⟩ (by convert (hgp_eq.trans hgp) using 2 <;> (ext; dsimp; try omega))
                      rcases hp' with a | b | c
                      · exact ⟨(p.1, ⟨1, by omega⟩), Or.inl ⟨rfl, Or.inr (by simp; omega)⟩, by convert a using 2; ext; dsimp; omega⟩
                      · exact ⟨(⟨p.1.val - 1, by omega⟩, p.2), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, by convert b using 2 <;> (ext; dsimp; try omega)⟩
                      · exact ⟨(⟨p.1.val + 1, by omega⟩, p.2), Or.inr ⟨rfl, Or.inl rfl⟩, by convert c using 2 <;> (ext; dsimp; try omega)⟩
                    · have hcm : p.2.val = m + 1 := by omega
                      have h3 : 3 ≤ p.1.val ∧ p.1.val < m + 1 := by omega
                      have hp' := hpl'.2.2.2 ⟨p.1.val - 3, by omega⟩ (by convert (hgp_eq.trans hgp) using 2 <;> (ext; dsimp; try omega))
                      rcases hp' with a | b | c
                      · exact ⟨(p.1, ⟨m + 2, by omega⟩), Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, by convert a using 2; ext; dsimp; omega⟩
                      · exact ⟨(⟨p.1.val - 1, by omega⟩, p.2), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, by convert b using 2 <;> (ext; dsimp; try omega)⟩
                      · exact ⟨(⟨p.1.val + 1, by omega⟩, p.2), Or.inr ⟨rfl, Or.inl rfl⟩, by convert c using 2 <;> (ext; dsimp; try omega)⟩
          · obtain ⟨q, hadj, hqt⟩ := hN p
            have hq_not_int : ¬(3 ≤ q.1.val ∧ q.1.val < m + 1 ∧ 3 ≤ q.2.val ∧ q.2.val < m + 1) := by
              rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
                have he := congrArg Fin.val e1 <;> dsimp at * <;> omega
            exact ⟨q, hadj, by rw [hsame_out q.1 q.2 hq_not_int, hsame_out p.1 p.2 hp_int, hqt]⟩
      · rintro ⟨hB', hN', hc1', hg'0⟩
        have hEq : intCoreSet g = S := hint_iff.mpr ⟨hgT, hg'0⟩
        have hc3 : coreSum g ≤ 3 := by omega
        have hplain' : allCoreBorderPlain (by omega) g' := by
          refine ⟨fun k ht => ?_, fun k ht => ?_, fun k ht => ?_, fun k ht => ?_⟩
          · obtain ⟨q, hadj, hqt⟩ := hN' (⟨2, by omega⟩, ⟨k.val + 3, by omega⟩)
            rw [ht] at hqt
            have h4 := (adjRect_interior_iff g' ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) true).mp ⟨q, hadj, hqt⟩
            rcases h4 with a | b | c | d
            · exact Or.inl (by convert a using 2; ext; dsimp)
            · exfalso; have hf := hg'0 ⟨2 + 1, by omega⟩ ⟨k.val + 3, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega); rw [hf] at b; cases b
            · exact Or.inr (Or.inl (by convert c using 2; ext; dsimp))
            · exact Or.inr (Or.inr d)
          · obtain ⟨q, hadj, hqt⟩ := hN' (⟨m + 1, by omega⟩, ⟨k.val + 3, by omega⟩)
            rw [ht] at hqt
            have h4 := (adjRect_interior_iff g' ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) true).mp ⟨q, hadj, hqt⟩
            rcases h4 with a | b | c | d
            · exfalso; have hf := hg'0 ⟨m + 1 - 1, by omega⟩ ⟨k.val + 3, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega); rw [hf] at a; cases a
            · exact Or.inl b
            · exact Or.inr (Or.inl (by convert c using 2; ext; dsimp))
            · exact Or.inr (Or.inr d)
          · obtain ⟨q, hadj, hqt⟩ := hN' (⟨k.val + 3, by omega⟩, ⟨2, by omega⟩)
            rw [ht] at hqt
            have h4 := (adjRect_interior_iff g' ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) true).mp ⟨q, hadj, hqt⟩
            rcases h4 with a | b | c | d
            · exact Or.inr (Or.inl (by convert a using 2; ext; dsimp))
            · exact Or.inr (Or.inr b)
            · exact Or.inl (by convert c using 2; ext; dsimp)
            · exfalso; have hf := hg'0 ⟨k.val + 3, by omega⟩ ⟨2 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega); rw [hf] at d; cases d
          · obtain ⟨q, hadj, hqt⟩ := hN' (⟨k.val + 3, by omega⟩, ⟨m + 1, by omega⟩)
            rw [ht] at hqt
            have h4 := (adjRect_interior_iff g' ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) true).mp ⟨q, hadj, hqt⟩
            rcases h4 with a | b | c | d
            · exact Or.inr (Or.inl (by convert a using 2; ext; dsimp))
            · exact Or.inr (Or.inr b)
            · exfalso; have hf := hg'0 ⟨k.val + 3, by omega⟩ ⟨m + 1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega); rw [hf] at c; cases c
            · exact Or.inl d
        refine ⟨hB_iff.mpr hB', ?_, hc3, hEq, hplain_eq.mp hplain'⟩
        intro p
        by_cases hp_int : 3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1
        · cases hgp : g p.1 p.2
          · rw [← hgp]; exact false_cell_neighbor_of_coreSum_le3 hm g hc3 p hp_int hgp
          · have hmem : (p.1.val - 3, p.2.val - 3) ∈ intCoreSet g := by
              rw [mem_intCoreSet]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
              convert hgp using 2 <;> (ext; dsimp; omega)
            obtain ⟨q, hadj, hqt⟩ := intCore_neighbor_of_conn (by omega) (by omega) hS hEq _ hmem
            have hpeq : ∀ h1 h2, ((⟨p.1.val - 3 + 3, h1⟩ : Fin (m + 4)), (⟨p.2.val - 3 + 3, h2⟩ : Fin (m + 4))) = p :=
              fun _ _ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
            rw [hpeq] at hadj
            exact ⟨q, hadj, hqt⟩
        · by_cases hp_bdy : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2
          · have hgp_eq : g' p.1 p.2 = g p.1 p.2 := hsame_out p.1 p.2 hp_int
            cases hgp : g p.1 p.2
            · have hcb1 : coreBorderSum (by omega) g ≤ 1 := by
                have := coreSum_eq_border_add_int (by omega) g; rw [hEq, hS'.2.1] at this; omega
              obtain ⟨q, hadj, hqf, _, _⟩ := coreBorder_false_neighbor_of_le1 hm g hcb1 p hp_bdy (by omega) hgp
              exact ⟨q, hadj, hqf⟩
            · obtain ⟨q, hadj, hqt⟩ := hN' p
              rw [hgp_eq, hgp] at hqt
              have hq_not_int : ¬(3 ≤ q.1.val ∧ q.1.val < m + 1 ∧ 3 ≤ q.2.val ∧ q.2.val < m + 1) := by
                intro hi; rw [hg'0 q.1 q.2 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2] at hqt; cases hqt
              exact ⟨q, hadj, by rw [← hsame_out q.1 q.2 hq_not_int, hqt]⟩
          · obtain ⟨q, hadj, hqt⟩ := hN' p
            have hq_not_int : ¬(3 ≤ q.1.val ∧ q.1.val < m + 1 ∧ 3 ≤ q.2.val ∧ q.2.val < m + 1) := by
              rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
                have he := congrArg Fin.val e1 <;> dsimp at * <;> omega
            exact ⟨q, hadj, by rw [← hsame_out q.1 q.2 hq_not_int, ← hsame_out p.1 p.2 hp_int, hqt]⟩
    by_cases h : BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ intCoreSet g = S ∧ allCoreBorderPlain (by omega) g
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  · have hlhs : ¬(BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ intCoreSet g = S ∧ allCoreBorderPlain (by omega) g) :=
      fun h => hgT (hint_iff.mp h.2.2.2.1).1
    have hrhs : ¬(BlockSums (m + 2) 3 (fun r c => (g' r c).toNat) ∧ NeighborRect g' ∧ coreSum g' ≤ 1 ∧
        ∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → g' r c = false) := by
      intro h; apply hgT; intro p hp
      have hi := hT_int p hp
      have hf := h.2.2.2 p.1 p.2 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
      rw [hg'_eq, xorCore_of_mem hp] at hf
      cases hv : g p.1 p.2 <;> simp_all
    rw [if_neg hlhs, if_neg hrhs]


lemma validCount_k2b_top_one_grid {m j : ℕ} (hm : 4 ≤ m) (hj : j < m - 2)
    (S : Finset (ℕ × ℕ)) (hS : S ∈ ConnInGrid (m - 2) 2) (hjS : (0, j) ∈ S) :
    validCount m (fun g => intCoreSet g = S ∧ coreBorderSum (by omega) g = 1 ∧
        g ⟨2, by omega⟩ ⟨j + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false) =
      hitCount m hm j := by
  classical
  have hS' := mem_connInGrid.mp hS
  let topPt : Fin (m + 4) × Fin (m + 4) := (⟨2, by omega⟩, ⟨j + 3, by omega⟩)
  let TS := shiftSet S hS'.1
  let T := insert topPt TS
  have htop_not : topPt ∉ TS := by
    intro h; have := (mem_shiftSet hS'.1).mp h; dsimp [topPt] at this; omega
  have hT_core : ∀ p ∈ T, 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 := by
    intro p hp; simp only [T, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · dsimp [topPt]; omega
    · have := (mem_shiftSet hS'.1).mp hp; omega
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem htop_not, shiftSet_card, hS'.2.1]
  rw [validCount_eq_gridCount, hitCount, dif_pos hj]
  unfold gridCount
  let e : (Fin (m + 4) → Fin (m + 4) → Bool) ≃ (Fin (m + 4) → Fin (m + 4) → Bool) :=
    ⟨xorCore T, xorCore T, xorCore_invol T, xorCore_invol T⟩
  refine Fintype.sum_equiv e _ _ fun g => ?_
  set g' := e g
  have hg'_eq : g' = xorCore T g := rfl
  have h1_not : ((⟨1, by omega⟩ : Fin (m + 4)), (⟨j + 3, by omega⟩ : Fin (m + 4))) ∉ T := by
    intro hp; have := hT_core _ hp; simp at this
  have h1_eq : g' ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = g ⟨1, by omega⟩ ⟨j + 3, by omega⟩ :=
    xorCore_of_notMem h1_not
  have hcore_iff : (coreSum g ≤ 3 ∧ intCoreSet g = S ∧ coreBorderSum (by omega) g = 1 ∧ g ⟨2, by omega⟩ ⟨j + 3, by omega⟩ = true) ↔
      ((∀ p ∈ T, g p.1 p.2 = true) ∧ coreSum g' ≤ 0) := by
    constructor
    · rintro ⟨hc3, hEq, hcb1, h2t⟩
      have hgT : ∀ p ∈ T, g p.1 p.2 = true := by
        intro p hp; simp only [T, Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · exact h2t
        · have hmp := (mem_shiftSet hS'.1).mp hp
          have hmem : (p.1.val - 3, p.2.val - 3) ∈ intCoreSet g := hEq.symm ▸ hmp.2.2.2.2
          convert (mem_intCoreSet.mp hmem).2.2.2.2 using 2 <;> (ext; dsimp; omega)
      have hcs := coreSum_xorCore hT_core hgT; rw [hT_card, ← hg'_eq] at hcs
      exact ⟨hgT, by omega⟩
    · rintro ⟨hgT, hc0'⟩
      have hcs := coreSum_xorCore hT_core hgT; rw [hT_card, ← hg'_eq] at hcs
      have hc0 : coreSum g' = 0 := by omega
      have hallF : ∀ r c : Fin (m + 4), 2 ≤ r.val → r.val < m + 2 → 2 ≤ c.val → c.val < m + 2 → g' r c = false := by
        intro r c h1 h2 h3 h4
        cases hv : g' r c
        · rfl
        · exfalso; have hpos : 0 < coreSum g' := Finset.card_pos.mpr ⟨(r, c), mem_coreTrueSet.mpr ⟨h1, h2, h3, h4, hv⟩⟩; omega
      have h2t : g ⟨2, by omega⟩ ⟨j + 3, by omega⟩ = true := hgT topPt (Finset.mem_insert_self _ _)
      have hEq : intCoreSet g = S := by
        ext ⟨a, b⟩; simp only [mem_intCoreSet]
        constructor
        · rintro ⟨h1, h2, h3, h4, hgt⟩
          by_contra hnot
          have hp : ((⟨a + 3, h3⟩ : Fin (m + 4)), (⟨b + 3, h4⟩ : Fin (m + 4))) ∉ T := by
            intro hm'; simp only [T, Finset.mem_insert] at hm'
            rcases hm' with he | hm'
            · have := congrArg (fun x => x.1.val) he; dsimp [topPt] at this; omega
            · have := (mem_shiftSet hS'.1).mp hm'; dsimp at this
              exact hnot (by convert this.2.2.2.2 using 1; exact Prod.ext (by omega) (by omega))
          have hf := hallF ⟨a + 3, h3⟩ ⟨b + 3, h4⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          rw [hg'_eq, xorCore_of_notMem hp, hgt] at hf; cases hf
        · intro hab
          have hB := hS'.1 (a, b) hab
          have hp : ((⟨a + 3, by omega⟩ : Fin (m + 4)), (⟨b + 3, by omega⟩ : Fin (m + 4))) ∈ T := by
            refine Finset.mem_insert_of_mem ((mem_shiftSet hS'.1).mpr ?_)
            dsimp only; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
            convert hab using 1; exact Prod.ext (by omega) (by omega)
          exact ⟨hB.1, hB.2, by omega, by omega, hgT _ hp⟩
      have hcb1 : coreBorderSum (by omega) g = 1 := by
        have := coreSum_eq_border_add_int (by omega) g; rw [hEq, hS'.2.1] at this; omega
      exact ⟨by omega, hEq, hcb1, h2t⟩
  by_cases hgT : ∀ p ∈ T, g p.1 p.2 = true
  · have hB_iff := blockSums_xorCore_iff hT_core (by omega) hgT
    rw [hT_card, ← hg'_eq] at hB_iff
    have hcs_eq := coreSum_xorCore hT_core hgT
    rw [hT_card, ← hg'_eq] at hcs_eq
    have hsame_out : ∀ r c : Fin (m + 4), ¬(2 ≤ r.val ∧ r.val < m + 2 ∧ 2 ≤ c.val ∧ c.val < m + 2) → g' r c = g r c :=
      fun r c h => xorCore_of_notMem (fun hp => h (hT_core (r, c) hp))
    have hiff : (BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧
          intCoreSet g = S ∧ coreBorderSum (by omega) g = 1 ∧
          g ⟨2, by omega⟩ ⟨j + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false) ↔
        (BlockSums (m + 2) 2 (fun r c => (g' r c).toNat) ∧ NeighborRect g' ∧ coreSum g' ≤ 0 ∧
          g' ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false) := by
      constructor
      · rintro ⟨hB, hN, hc3, hEq, hcb1, h2t, h1f⟩
        have hB' := hB_iff.mp hB
        have hc0' : coreSum g' ≤ 0 := (hcore_iff.mp ⟨hc3, hEq, hcb1, h2t⟩).2
        refine ⟨hB', ?_, hc0', by rw [h1_eq, h1f]⟩
        intro p
        by_cases hp_core : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2
        · exact core_zero_neighbor hm g' (by omega) p hp_core
        · by_cases hp1 : p.1.val = 1 ∧ p.2.val = j + 3
          · have hpeq : p = (⟨1, by omega⟩, ⟨j + 3, by omega⟩) := Prod.ext (Fin.ext hp1.1) (Fin.ext hp1.2)
            rw [hpeq, h1_eq, h1f]
            rcases blockSums2_top1_false_neighbor hm hj g' hB' (by rw [h1_eq, h1f]) with hf | hf | hf
            · exact ⟨(⟨0, by omega⟩, ⟨j + 3, by omega⟩), Or.inr ⟨rfl, Or.inr (by simp)⟩, hf⟩
            · exact ⟨(⟨1, by omega⟩, ⟨j + 2, by omega⟩), Or.inl ⟨rfl, Or.inr (by simp)⟩, hf⟩
            · exact ⟨(⟨1, by omega⟩, ⟨j + 4, by omega⟩), Or.inl ⟨rfl, Or.inl (by simp)⟩, hf⟩
          · obtain ⟨q, hadj, hqt⟩ := hN p
            have hq_notT : q ∉ T := by
              intro hqT; simp only [T, Finset.mem_insert] at hqT
              rcases hqT with rfl | hqS
              · rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
                  have he := congrArg Fin.val e1 <;> dsimp [topPt] at * <;> omega
              · have := (mem_shiftSet hS'.1).mp hqS
                rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
                  have he := congrArg Fin.val e1 <;> dsimp at * <;> omega
            exact ⟨q, hadj, by rw [hsame_out p.1 p.2 hp_core, hg'_eq, xorCore_of_notMem hq_notT, hqt]⟩
      · rintro ⟨hB', hN', hc0', h1f'⟩
        obtain ⟨hc3, hEq, hcb1, h2t⟩ := hcore_iff.mpr ⟨hgT, hc0'⟩
        have h1f : g ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false := by rwa [h1_eq] at h1f'
        refine ⟨hB_iff.mpr hB', ?_, hc3, hEq, hcb1, h2t, h1f⟩
        intro p
        by_cases hp_core : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2
        · by_cases hp_int : 3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1
          · cases hgp : g p.1 p.2
            · rw [← hgp]; exact false_cell_neighbor_of_coreSum_le3 hm g hc3 p hp_int hgp
            · have hmem : (p.1.val - 3, p.2.val - 3) ∈ intCoreSet g := by
                rw [mem_intCoreSet]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
                convert hgp using 2 <;> (ext; dsimp; omega)
              obtain ⟨q, hadj, hqt⟩ := intCore_neighbor_of_conn (by omega) (by omega) hS hEq _ hmem
              have hpeq : ∀ h1 h2, ((⟨p.1.val - 3 + 3, h1⟩ : Fin (m + 4)), (⟨p.2.val - 3 + 3, h2⟩ : Fin (m + 4))) = p :=
                fun _ _ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
              rw [hpeq] at hadj
              exact ⟨q, hadj, hqt⟩
          · by_cases htop : p = topPt
            · subst htop
              have h3t : g ⟨3, by omega⟩ ⟨j + 3, by omega⟩ = true := by
                have hmem : (0, j) ∈ intCoreSet g := hEq.symm ▸ hjS
                exact (mem_intCoreSet.mp hmem).2.2.2.2
              exact ⟨(⟨3, by omega⟩, ⟨j + 3, by omega⟩), Or.inr ⟨rfl, Or.inl rfl⟩, by rw [h3t, h2t]⟩
            · have hp_notT : p ∉ T := by
                intro hpT; simp only [T, Finset.mem_insert] at hpT
                rcases hpT with rfl | hpS
                · exact htop rfl
                · have := (mem_shiftSet hS'.1).mp hpS; exact hp_int ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
              have hpf : g p.1 p.2 = false := by
                have hf' : g' p.1 p.2 = false := by
                  cases hv : g' p.1 p.2
                  · rfl
                  · exfalso; have hpos : 0 < coreSum g' := Finset.card_pos.mpr ⟨p, mem_coreTrueSet.mpr ⟨hp_core.1, hp_core.2.1, hp_core.2.2.1, hp_core.2.2.2, hv⟩⟩; omega
                rwa [hg'_eq, xorCore_of_notMem hp_notT] at hf'
              obtain ⟨q, hadj, hqf, _, _⟩ := coreBorder_false_neighbor_of_le1 hm g (by omega) p hp_core (by omega) hpf
              exact ⟨q, hadj, by rw [hpf, hqf]⟩
        · by_cases hp1 : p.1.val = 1 ∧ p.2.val = j + 3
          · have hpeq : p = (⟨1, by omega⟩, ⟨j + 3, by omega⟩) := Prod.ext (Fin.ext hp1.1) (Fin.ext hp1.2)
            rw [hpeq, h1f]
            rcases blockSums2_top1_false_neighbor hm hj g' hB' h1f' with hf | hf | hf
            · exact ⟨(⟨0, by omega⟩, ⟨j + 3, by omega⟩), Or.inr ⟨rfl, Or.inr (by simp)⟩, by rwa [hsame_out _ _ (by intro h; simp at h)] at hf⟩
            · exact ⟨(⟨1, by omega⟩, ⟨j + 2, by omega⟩), Or.inl ⟨rfl, Or.inr (by simp)⟩, by rwa [hsame_out _ _ (by intro h; simp at h)] at hf⟩
            · exact ⟨(⟨1, by omega⟩, ⟨j + 4, by omega⟩), Or.inl ⟨rfl, Or.inl (by simp)⟩, by rwa [hsame_out _ _ (by intro h; simp at h)] at hf⟩
          · obtain ⟨q, hadj, hqt⟩ := hN' p
            have hq_notT : q ∉ T := by
              intro hqT; simp only [T, Finset.mem_insert] at hqT
              rcases hqT with rfl | hqS
              · rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
                  have he := congrArg Fin.val e1 <;> dsimp [topPt] at * <;> omega
              · have := (mem_shiftSet hS'.1).mp hqS
                rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
                  have he := congrArg Fin.val e1 <;> dsimp at * <;> omega
            have hq_eq : g' q.1 q.2 = g q.1 q.2 := xorCore_of_notMem hq_notT
            exact ⟨q, hadj, by rw [← hq_eq, hqt, hsame_out p.1 p.2 hp_core]⟩
    by_cases h : BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧
          intCoreSet g = S ∧ coreBorderSum (by omega) g = 1 ∧
          g ⟨2, by omega⟩ ⟨j + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  · have hlhs : ¬(BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧
          intCoreSet g = S ∧ coreBorderSum (by omega) g = 1 ∧
          g ⟨2, by omega⟩ ⟨j + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false) :=
      fun h => hgT (hcore_iff.mp ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩).1
    have hrhs : ¬(BlockSums (m + 2) 2 (fun r c => (g' r c).toNat) ∧ NeighborRect g' ∧ coreSum g' ≤ 0 ∧
          g' ⟨1, by omega⟩ ⟨j + 3, by omega⟩ = false) := by
      intro h; apply hgT; intro p hp
      have hpc := hT_core p hp
      have hf : g' p.1 p.2 = false := by
        cases hv : g' p.1 p.2
        · rfl
        · exfalso; have hpos : 0 < coreSum g' := Finset.card_pos.mpr ⟨p, mem_coreTrueSet.mpr ⟨hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2, hv⟩⟩; omega
      rw [hg'_eq, xorCore_of_mem hp] at hf
      cases hv : g p.1 p.2 <;> simp_all
    rw [if_neg hlhs, if_neg hrhs]


lemma validCount_k3_one_grid {m : ℕ} (hm : 4 ≤ m) (S : Finset (ℕ × ℕ)) (hS : S ∈ ConnInGrid (m - 2) 3) :
    validCount m (fun g => intCoreSet g = S) = gridCount m 2 0 (fun _ => True) := by
  classical
  have hS' := mem_connInGrid.mp hS
  let T := shiftSet S hS'.1
  have hT_core : ∀ p ∈ T, 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2 := fun p hp => by
    have := (mem_shiftSet hS'.1).mp hp; omega
  have hT_int : ∀ p ∈ T, 3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 := fun p hp => by
    have := (mem_shiftSet hS'.1).mp hp; omega
  have hT_card : T.card = 3 := by rw [shiftSet_card, hS'.2.1]
  rw [validCount_eq_gridCount]
  unfold gridCount
  let e : (Fin (m + 4) → Fin (m + 4) → Bool) ≃ (Fin (m + 4) → Fin (m + 4) → Bool) :=
    ⟨xorCore T, xorCore T, xorCore_invol T, xorCore_invol T⟩
  refine Fintype.sum_equiv e _ _ fun g => ?_
  set g' := e g
  have hg'_eq : g' = xorCore T g := rfl
  have hcore_iff : (coreSum g ≤ 3 ∧ intCoreSet g = S) ↔ ((∀ p ∈ T, g p.1 p.2 = true) ∧ coreSum g' ≤ 0) := by
    constructor
    · rintro ⟨hc3, hEq⟩
      have hgT : ∀ p ∈ T, g p.1 p.2 = true := fun p hp => by
        have hmp := (mem_shiftSet hS'.1).mp hp
        have hmem : (p.1.val - 3, p.2.val - 3) ∈ intCoreSet g := hEq.symm ▸ hmp.2.2.2.2
        convert (mem_intCoreSet.mp hmem).2.2.2.2 using 2 <;> (ext; dsimp; omega)
      have hcs := coreSum_xorCore hT_core hgT; rw [hT_card, ← hg'_eq] at hcs
      exact ⟨hgT, by omega⟩
    · rintro ⟨hgT, hc0'⟩
      have hcs := coreSum_xorCore hT_core hgT; rw [hT_card, ← hg'_eq] at hcs
      have hallF : ∀ r c : Fin (m + 4), 2 ≤ r.val → r.val < m + 2 → 2 ≤ c.val → c.val < m + 2 → g' r c = false := by
        intro r c h1 h2 h3 h4
        cases hv : g' r c
        · rfl
        · exfalso; have hpos : 0 < coreSum g' := Finset.card_pos.mpr ⟨(r, c), mem_coreTrueSet.mpr ⟨h1, h2, h3, h4, hv⟩⟩; omega
      have hEq : intCoreSet g = S := by
        ext ⟨a, b⟩; simp only [mem_intCoreSet]
        constructor
        · rintro ⟨h1, h2, h3, h4, hgt⟩
          by_contra hnot
          have hp : ((⟨a + 3, h3⟩ : Fin (m + 4)), (⟨b + 3, h4⟩ : Fin (m + 4))) ∉ T := by
            intro hm'; have := (mem_shiftSet hS'.1).mp hm'; dsimp at this
            exact hnot (by convert this.2.2.2.2 using 1; exact Prod.ext (by omega) (by omega))
          have hf := hallF ⟨a + 3, h3⟩ ⟨b + 3, h4⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          rw [hg'_eq, xorCore_of_notMem hp, hgt] at hf; cases hf
        · intro hab
          have hB := hS'.1 (a, b) hab
          have hp : ((⟨a + 3, by omega⟩ : Fin (m + 4)), (⟨b + 3, by omega⟩ : Fin (m + 4))) ∈ T := by
            rw [mem_shiftSet]; dsimp only
            refine ⟨by omega, by omega, by omega, by omega, ?_⟩
            convert hab using 1; exact Prod.ext (by omega) (by omega)
          exact ⟨hB.1, hB.2, by omega, by omega, hgT _ hp⟩
      exact ⟨by omega, hEq⟩
  by_cases hgT : ∀ p ∈ T, g p.1 p.2 = true
  · have hB_iff := blockSums_xorCore_iff hT_core (by omega) hgT
    rw [hT_card, ← hg'_eq] at hB_iff
    have hcs_eq := coreSum_xorCore hT_core hgT
    rw [hT_card, ← hg'_eq] at hcs_eq
    have hsame_out : ∀ r c : Fin (m + 4), ¬(3 ≤ r.val ∧ r.val < m + 1 ∧ 3 ≤ c.val ∧ c.val < m + 1) → g' r c = g r c :=
      fun r c h => xorCore_of_notMem (fun hp => h (hT_int (r, c) hp))
    have hiff : (BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ intCoreSet g = S) ↔
        (BlockSums (m + 2) 2 (fun r c => (g' r c).toNat) ∧ NeighborRect g' ∧ coreSum g' ≤ 0 ∧ True) := by
      constructor
      · rintro ⟨hB, hN, hc3, hEq⟩
        have hc0' : coreSum g' ≤ 0 := (hcore_iff.mp ⟨hc3, hEq⟩).2
        refine ⟨hB_iff.mp hB, ?_, hc0', trivial⟩
        intro p
        by_cases hp_core : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2
        · exact core_zero_neighbor hm g' (by omega) p hp_core
        · obtain ⟨q, hadj, hqt⟩ := hN p
          have hq_not_int : ¬(3 ≤ q.1.val ∧ q.1.val < m + 1 ∧ 3 ≤ q.2.val ∧ q.2.val < m + 1) := by
            rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
              have he := congrArg Fin.val e1 <;> dsimp at * <;> omega
          exact ⟨q, hadj, by rw [hsame_out q.1 q.2 hq_not_int, hsame_out p.1 p.2 (by omega), hqt]⟩
      · rintro ⟨hB', hN', hc0', _⟩
        obtain ⟨hc3, hEq⟩ := hcore_iff.mpr ⟨hgT, hc0'⟩
        refine ⟨hB_iff.mpr hB', ?_, hc3, hEq⟩
        intro p
        by_cases hp_core : 2 ≤ p.1.val ∧ p.1.val < m + 2 ∧ 2 ≤ p.2.val ∧ p.2.val < m + 2
        · by_cases hp_int : 3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1
          · cases hgp : g p.1 p.2
            · rw [← hgp]; exact false_cell_neighbor_of_coreSum_le3 hm g hc3 p hp_int hgp
            · have hmem : (p.1.val - 3, p.2.val - 3) ∈ intCoreSet g := by
                rw [mem_intCoreSet]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
                convert hgp using 2 <;> (ext; dsimp; omega)
              obtain ⟨q, hadj, hqt⟩ := intCore_neighbor_of_conn (by omega) (by omega) hS hEq _ hmem
              have hpeq : ∀ h1 h2, ((⟨p.1.val - 3 + 3, h1⟩ : Fin (m + 4)), (⟨p.2.val - 3 + 3, h2⟩ : Fin (m + 4))) = p :=
                fun _ _ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
              rw [hpeq] at hadj
              exact ⟨q, hadj, hqt⟩
          · have hcb0 : coreBorderSum (by omega) g = 0 := by
              have := coreSum_eq_border_add_int (by omega) g; rw [hEq, hS'.2.1] at this; omega
            have hpf : g p.1 p.2 = false := by
              have hf' : g' p.1 p.2 = false := by
                cases hv : g' p.1 p.2
                · rfl
                · exfalso; have hpos : 0 < coreSum g' := Finset.card_pos.mpr ⟨p, mem_coreTrueSet.mpr ⟨hp_core.1, hp_core.2.1, hp_core.2.2.1, hp_core.2.2.2, hv⟩⟩; omega
              rwa [hsame_out p.1 p.2 hp_int] at hf'
            obtain ⟨q, hadj, hqf, _, _⟩ := coreBorder_false_neighbor_of_le1 hm g (by omega) p hp_core (by omega) hpf
            exact ⟨q, hadj, by rw [hpf, hqf]⟩
        · obtain ⟨q, hadj, hqt⟩ := hN' p
          have hq_not_int : ¬(3 ≤ q.1.val ∧ q.1.val < m + 1 ∧ 3 ≤ q.2.val ∧ q.2.val < m + 1) := by
            rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;>
              have he := congrArg Fin.val e1 <;> dsimp at * <;> omega
          exact ⟨q, hadj, by rw [← hsame_out q.1 q.2 hq_not_int, ← hsame_out p.1 p.2 (by omega), hqt]⟩
    by_cases h : BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ intCoreSet g = S
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  · have hlhs : ¬(BlockSums (m + 2) 5 (fun r c => (g r c).toNat) ∧ NeighborRect g ∧ coreSum g ≤ 3 ∧ intCoreSet g = S) :=
      fun h => hgT (hcore_iff.mp ⟨h.2.2.1, h.2.2.2⟩).1
    have hrhs : ¬(BlockSums (m + 2) 2 (fun r c => (g' r c).toNat) ∧ NeighborRect g' ∧ coreSum g' ≤ 0 ∧ True) := by
      intro h; apply hgT; intro p hp
      have hpc := hT_core p hp
      have hf : g' p.1 p.2 = false := by
        cases hv : g' p.1 p.2
        · rfl
        · exfalso; have hpos : 0 < coreSum g' := Finset.card_pos.mpr ⟨p, mem_coreTrueSet.mpr ⟨hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2, hv⟩⟩; omega
      rw [hg'_eq, xorCore_of_mem hp] at hf
      cases hv : g p.1 p.2 <;> simp_all
    rw [if_neg hlhs, if_neg hrhs]


lemma validCount_k2_grid {m : ℕ} (hm : 4 ≤ m) :
    validCount m (fun g => (intCoreSet g).card = 2) =
      ((ConnInGrid (m - 2) 2).card : ℤ) *
        gridCount m 3 1 (fun g => ∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → g r c = false) +
      4 * (2 * (hitCount m hm 0 + hitCount m hm (m - 3)) + 3 * ∑ j ∈ Finset.Ico 1 (m - 3), hitCount m hm j) := by
  classical
  have hsplit : validCount m (fun g => (intCoreSet g).card = 2) =
      validCount m (fun g => (intCoreSet g).card = 2 ∧ allCoreBorderPlain (by omega) g) +
      validCount m (fun g => (intCoreSet g).card = 2 ∧ ¬ allCoreBorderPlain (by omega) g) := by
    rw [← validCount_add_disjoint _ _ (fun _ _ _ _ ⟨h1, h2⟩ => h2.2 h1.2)]
    refine validCount_congr _ _ fun g _ _ _ =>
      ⟨fun h => if hp : allCoreBorderPlain (by omega) g then Or.inl ⟨h, hp⟩ else Or.inr ⟨h, hp⟩,
       fun h => h.elim And.left And.left⟩
  rw [hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h2a : validCount m (fun g => (intCoreSet g).card = 2 ∧ allCoreBorderPlain (by omega) g) =
        ∑ S ∈ ConnInGrid (m - 2) 2, validCount m (fun g => intCoreSet g = S ∧ allCoreBorderPlain (by omega) g) := by
      rw [← validCount_sum_partition (ConnInGrid (m - 2) 2)]
      · refine validCount_congr _ _ fun g _ hN hc3 => ?_
        constructor
        · rintro ⟨hc2, hp⟩; exact ⟨intCoreSet g, intCore_card2_mem_dom hm hN hc3 hc2, rfl, hp⟩
        · rintro ⟨S, hS, rfl, hp⟩; exact ⟨(mem_connInGrid.mp hS).2.1, hp⟩
      · intro S1 _ S2 _ hne g _ _ _ ⟨h1, h2⟩; exact hne (h1.1.symm.trans h2.1)
    rw [h2a]
    trans (∑ _S ∈ ConnInGrid (m - 2) 2,
        gridCount m 3 1 (fun g => ∀ r c : Fin (m + 4), 3 ≤ r.val → r.val < m + 1 → 3 ≤ c.val → c.val < m + 1 → g r c = false))
    · exact Finset.sum_congr rfl fun S hS => validCount_k2a_one_grid hm S hS
    · rw [Finset.sum_const, nsmul_eq_mul]
  ·
    let PT := fun g : Fin (m + 4) → Fin (m + 4) → Bool =>
      (intCoreSet g).card = 2 ∧ coreBorderSum (by omega) g = 1 ∧
      ∃ j : Fin (m - 2), g ⟨2, by omega⟩ ⟨j.val + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j.val + 3, by omega⟩ = false
    let PB := fun g : Fin (m + 4) → Fin (m + 4) → Bool =>
      (intCoreSet g).card = 2 ∧ coreBorderSum (by omega) g = 1 ∧
      ∃ j : Fin (m - 2), g ⟨m + 1, by omega⟩ ⟨j.val + 3, by omega⟩ = true ∧ g ⟨m + 2, by omega⟩ ⟨j.val + 3, by omega⟩ = false
    let PL := fun g : Fin (m + 4) → Fin (m + 4) → Bool =>
      (intCoreSet g).card = 2 ∧ coreBorderSum (by omega) g = 1 ∧
      ∃ j : Fin (m - 2), g ⟨j.val + 3, by omega⟩ ⟨2, by omega⟩ = true ∧ g ⟨j.val + 3, by omega⟩ ⟨1, by omega⟩ = false
    let PR := fun g : Fin (m + 4) → Fin (m + 4) → Bool =>
      (intCoreSet g).card = 2 ∧ coreBorderSum (by omega) g = 1 ∧
      ∃ j : Fin (m - 2), g ⟨j.val + 3, by omega⟩ ⟨m + 1, by omega⟩ = true ∧ g ⟨j.val + 3, by omega⟩ ⟨m + 2, by omega⟩ = false
    -- Helper: if `coreBorderSum g = 1` and a cell on one side is `true`, no cell on any other side (nor any other index) is `true`!
    have hcb1_uniq : ∀ g : Fin (m + 4) → Fin (m + 4) → Bool, coreBorderSum (by omega) g = 1 →
        (∀ j : Fin (m - 2), g ⟨2, by omega⟩ ⟨j.val + 3, by omega⟩ = true →
          (∀ k : Fin (m - 2), k ≠ j → g ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩ = false) ∧
          (∀ k : Fin (m - 2), g ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩ = false) ∧
          (∀ k : Fin (m - 2), g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩ = false) ∧
          (∀ k : Fin (m - 2), g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩ = false) ∧
          g ⟨2, by omega⟩ ⟨2, by omega⟩ = false ∧ g ⟨2, by omega⟩ ⟨m + 1, by omega⟩ = false) ∧
        (∀ j : Fin (m - 2), g ⟨m + 1, by omega⟩ ⟨j.val + 3, by omega⟩ = true →
          (∀ k : Fin (m - 2), g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩ = false) ∧
          (∀ k : Fin (m - 2), g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩ = false) ∧
          (∀ k : Fin (m - 2), k ≠ j → g ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩ = false) ∧
          g ⟨m + 1, by omega⟩ ⟨2, by omega⟩ = false ∧ g ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ = false) ∧
        (∀ j : Fin (m - 2), g ⟨j.val + 3, by omega⟩ ⟨2, by omega⟩ = true →
          (∀ k : Fin (m - 2), g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩ = false) ∧
          (∀ k : Fin (m - 2), k ≠ j → g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩ = false) ∧
          g ⟨2, by omega⟩ ⟨2, by omega⟩ = false ∧ g ⟨m + 1, by omega⟩ ⟨2, by omega⟩ = false) ∧
        (∀ j : Fin (m - 2), g ⟨j.val + 3, by omega⟩ ⟨m + 1, by omega⟩ = true →
          (∀ k : Fin (m - 2), k ≠ j → g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩ = false) ∧
          g ⟨2, by omega⟩ ⟨m + 1, by omega⟩ = false ∧ g ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ = false) := by
      intro g h1
      have hle_sum : ∀ {ι : Type} [Fintype ι] (f : ι → Bool) (i : ι), f i = true → 1 ≤ ∑ x, (f x).toNat := fun f i hi => by
        have := Finset.single_le_sum (f := fun x => (f x).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simpa [hi] using this
      have hsum_eq1 : ∀ {ι : Type} [Fintype ι] (f : ι → Bool) (i : ι), f i = true → (∑ x, (f x).toNat) = 1 →
          ∀ k, k ≠ i → f k = false := fun f i hi hs k hne => by
        have hsp := Finset.add_sum_erase Finset.univ (fun x => (f x).toNat) (Finset.mem_univ i)
        rw [hi, Bool.toNat_true] at hsp
        have h0 : ∑ x ∈ Finset.univ.erase i, (f x).toNat = 0 := by omega
        have hk0 := Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
        cases hf : f k <;> simp_all
      have toF : ∀ b : Bool, b.toNat = 0 → b = false := fun b hb => by cases b <;> simp_all
      have sum0 : ∀ {ι : Type} [Fintype ι] (f : ι → Bool), (∑ x, (f x).toNat) = 0 → ∀ k, f k = false := fun f h0 k =>
        toF _ (Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_univ k))
      unfold coreBorderSum at h1
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have hge := hle_sum (fun k : Fin (m - 2) => g ⟨2, by omega⟩ ⟨k.val + 3, by omega⟩) j hj
        exact ⟨hsum_eq1 _ j hj (by omega), sum0 _ (by omega), sum0 _ (by omega), sum0 _ (by omega), toF _ (by omega), toF _ (by omega)⟩
      · have hge := hle_sum (fun k : Fin (m - 2) => g ⟨m + 1, by omega⟩ ⟨k.val + 3, by omega⟩) j hj
        exact ⟨sum0 _ (by omega), sum0 _ (by omega), hsum_eq1 _ j hj (by omega), toF _ (by omega), toF _ (by omega)⟩
      · have hge := hle_sum (fun k : Fin (m - 2) => g ⟨k.val + 3, by omega⟩ ⟨2, by omega⟩) j hj
        exact ⟨sum0 _ (by omega), hsum_eq1 _ j hj (by omega), toF _ (by omega), toF _ (by omega)⟩
      · have hge := hle_sum (fun k : Fin (m - 2) => g ⟨k.val + 3, by omega⟩ ⟨m + 1, by omega⟩) j hj
        exact ⟨hsum_eq1 _ j hj (by omega), toF _ (by omega), toF _ (by omega)⟩
    have h4split : validCount m (fun g => (intCoreSet g).card = 2 ∧ ¬ allCoreBorderPlain (by omega) g) =
        validCount m PT + validCount m PB + validCount m PL + validCount m PR := by
      rw [← validCount_add_disjoint PT PB (fun g _ _ _ ⟨h1, h2⟩ => by
        obtain ⟨j1, hj1, _⟩ := h1.2.2; obtain ⟨j2, hj2, _⟩ := h2.2.2
        have := (hcb1_uniq g h1.2.1).1 j1 hj1; rw [this.2.1 j2] at hj2; cases hj2)]
      rw [← validCount_add_disjoint _ PL (fun g _ _ _ ⟨h1, h2⟩ => by
        obtain ⟨j2, hj2, _⟩ := h2.2.2
        rcases h1 with h1 | h1
        · obtain ⟨j1, hj1, _⟩ := h1.2.2; have := (hcb1_uniq g h1.2.1).1 j1 hj1; rw [this.2.2.1 j2] at hj2; cases hj2
        · obtain ⟨j1, hj1, _⟩ := h1.2.2; have := (hcb1_uniq g h1.2.1).2.1 j1 hj1; rw [this.1 j2] at hj2; cases hj2)]
      rw [← validCount_add_disjoint _ PR (fun g _ _ _ ⟨h1, h2⟩ => by
        obtain ⟨j2, hj2, _⟩ := h2.2.2
        rcases h1 with (h1 | h1) | h1
        · obtain ⟨j1, hj1, _⟩ := h1.2.2; have := (hcb1_uniq g h1.2.1).1 j1 hj1; rw [this.2.2.2.1 j2] at hj2; cases hj2
        · obtain ⟨j1, hj1, _⟩ := h1.2.2; have := (hcb1_uniq g h1.2.1).2.1 j1 hj1; rw [this.2.1 j2] at hj2; cases hj2
        · obtain ⟨j1, hj1, _⟩ := h1.2.2; have := (hcb1_uniq g h1.2.1).2.2.1 j1 hj1; rw [this.1 j2] at hj2; cases hj2)]
      refine validCount_congr _ _ fun g _ _ hc3 => ?_
      have hcs := coreSum_eq_border_add_int (by omega) g
      constructor
      · rintro ⟨hc2, hnp⟩
        unfold allCoreBorderPlain plainOk at hnp
        have hcb_le1 : coreBorderSum (by omega) g ≤ 1 := by omega
        by_cases hcb0 : coreBorderSum (by omega) g = 0
        · exfalso; apply hnp; have hf := coreBorder_all_false_of_zero (by omega) hcb0
          exact ⟨(fun k ht => by rw [hf.2.2.2.2.1 k] at ht; cases ht),
                 (fun k ht => by rw [hf.2.2.2.2.2.1 k] at ht; cases ht),
                 (fun k ht => by rw [hf.2.2.2.2.2.2.1 k] at ht; cases ht),
                 (fun k ht => by rw [hf.2.2.2.2.2.2.2 k] at ht; cases ht)⟩
        · have hcb1 : coreBorderSum (by omega) g = 1 := by omega
          by_contra hnone; apply hnp
          have hnot : ¬ PT g ∧ ¬ PB g ∧ ¬ PL g ∧ ¬ PR g :=
            ⟨fun h => hnone (Or.inl (Or.inl (Or.inl h))),
             fun h => hnone (Or.inl (Or.inl (Or.inr h))),
             fun h => hnone (Or.inl (Or.inr h)),
             fun h => hnone (Or.inr h)⟩
          refine ⟨fun k ht => ?_, fun k ht => ?_, fun k ht => ?_, fun k ht => ?_⟩
          · cases h1 : g ⟨1, by omega⟩ ⟨k.val + 3, by omega⟩
            · exfalso; exact hnot.1 ⟨hc2, hcb1, k, ht, h1⟩
            · exact Or.inl rfl
          · cases h1 : g ⟨m + 2, by omega⟩ ⟨k.val + 3, by omega⟩
            · exfalso; exact hnot.2.1 ⟨hc2, hcb1, k, ht, h1⟩
            · exact Or.inl rfl
          · cases h1 : g ⟨k.val + 3, by omega⟩ ⟨1, by omega⟩
            · exfalso; exact hnot.2.2.1 ⟨hc2, hcb1, k, ht, h1⟩
            · exact Or.inl rfl
          · cases h1 : g ⟨k.val + 3, by omega⟩ ⟨m + 2, by omega⟩
            · exfalso; exact hnot.2.2.2 ⟨hc2, hcb1, k, ht, h1⟩
            · exact Or.inl rfl
      · intro h
        have hfalse_side : ∀ (a b c : Bool), a = false → b = false → c = false → ¬(a = true ∨ b = true ∨ c = true) := by
          intro a b c ha hb hc; simp [ha, hb, hc]
        rcases h with ((⟨hc2, hcb1, j, h2j, h1j⟩ | ⟨hc2, hcb1, j, h2j, h1j⟩) | ⟨hc2, hcb1, j, h2j, h1j⟩) | ⟨hc2, hcb1, j, h2j, h1j⟩
        · refine ⟨hc2, fun hp => ?_⟩
          have hu := (hcb1_uniq g hcb1).1 j h2j
          have hprev : g ⟨2, by omega⟩ ⟨j.val + 2, by omega⟩ = false := by
            by_cases hj0 : j.val = 0
            · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans hu.2.2.2.2.1
            · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans
                (hu.1 ⟨j.val - 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega))
          have hnext : g ⟨2, by omega⟩ ⟨j.val + 4, by omega⟩ = false := by
            by_cases hjl : j.val = m - 3
            · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans hu.2.2.2.2.2
            · exact hu.1 ⟨j.val + 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega)
          exact hfalse_side _ _ _ h1j hprev hnext (hp.1 j h2j)
        · refine ⟨hc2, fun hp => ?_⟩
          have hu := (hcb1_uniq g hcb1).2.1 j h2j
          have hprev : g ⟨m + 1, by omega⟩ ⟨j.val + 2, by omega⟩ = false := by
            by_cases hj0 : j.val = 0
            · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans hu.2.2.2.1
            · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans
                (hu.2.2.1 ⟨j.val - 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega))
          have hnext : g ⟨m + 1, by omega⟩ ⟨j.val + 4, by omega⟩ = false := by
            by_cases hjl : j.val = m - 3
            · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans hu.2.2.2.2
            · exact hu.2.2.1 ⟨j.val + 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega)
          exact hfalse_side _ _ _ h1j hprev hnext (hp.2.1 j h2j)
        · refine ⟨hc2, fun hp => ?_⟩
          have hu := (hcb1_uniq g hcb1).2.2.1 j h2j
          have hprev : g ⟨j.val + 2, by omega⟩ ⟨2, by omega⟩ = false := by
            by_cases hj0 : j.val = 0
            · exact (congrArg₂ g (Fin.ext (by dsimp only; try omega)) rfl).trans hu.2.2.1
            · exact (congrArg₂ g (Fin.ext (by dsimp only; try omega)) rfl).trans
                (hu.2.1 ⟨j.val - 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega))
          have hnext : g ⟨j.val + 4, by omega⟩ ⟨2, by omega⟩ = false := by
            by_cases hjl : j.val = m - 3
            · exact (congrArg₂ g (Fin.ext (by dsimp only; try omega)) rfl).trans hu.2.2.2
            · exact hu.2.1 ⟨j.val + 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega)
          exact hfalse_side _ _ _ h1j hprev hnext (hp.2.2.1 j h2j)
        · refine ⟨hc2, fun hp => ?_⟩
          have hu := (hcb1_uniq g hcb1).2.2.2 j h2j
          have hprev : g ⟨j.val + 2, by omega⟩ ⟨m + 1, by omega⟩ = false := by
            by_cases hj0 : j.val = 0
            · exact (congrArg₂ g (Fin.ext (by dsimp only; try omega)) rfl).trans hu.2.1
            · exact (congrArg₂ g (Fin.ext (by dsimp only; try omega)) rfl).trans
                (hu.1 ⟨j.val - 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega))
          have hnext : g ⟨j.val + 4, by omega⟩ ⟨m + 1, by omega⟩ = false := by
            by_cases hjl : j.val = m - 3
            · exact (congrArg₂ g (Fin.ext (by dsimp only; try omega)) rfl).trans hu.2.2
            · exact hu.1 ⟨j.val + 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega)
          exact hfalse_side _ _ _ h1j hprev hnext (hp.2.2.2 j h2j)
    -- Show `PB = PL = PR = PT` by D4 symmetries!
    have hcard_trans : ∀ g : Fin (m + 4) → Fin (m + 4) → Bool, (intCoreSet (fun i j => g j i)).card = (intCoreSet g).card := fun g => by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; have := mem_intCoreSet.mp hp; exact mem_intCoreSet.mpr ⟨this.2.1, this.1, this.2.2.2.1, this.2.2.1, this.2.2.2.2⟩
      · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; have := mem_intCoreSet.mp hp; exact ⟨(p.2, p.1), mem_intCoreSet.mpr ⟨this.2.1, this.1, this.2.2.2.1, this.2.2.1, this.2.2.2.2⟩, rfl⟩
    have hcard_hflip : ∀ g : Fin (m + 4) → Fin (m + 4) → Bool, (intCoreSet (fun i j => g i j.rev)).card = (intCoreSet g).card := fun g => by
      refine Finset.card_bij (fun p _ => (p.1, m - 3 - p.2)) ?_ ?_ ?_
      · intro p hp; have h := mem_intCoreSet.mp hp
        have hr : (⟨p.2 + 3, by omega⟩ : Fin (m + 4)).rev = ⟨m - 3 - p.2 + 3, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
        exact mem_intCoreSet.mpr ⟨h.1, by omega, by omega, by omega, by rw [← hr]; exact h.2.2.2.2⟩
      · intro a ha b hb h
        have haM := mem_intCoreSet.mp ha; have hbM := mem_intCoreSet.mp hb
        exact Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega)
      · intro p hp; have h := mem_intCoreSet.mp hp
        have hr : (⟨m - 3 - p.2 + 3, by omega⟩ : Fin (m + 4)).rev = ⟨p.2 + 3, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
        exact ⟨(p.1, m - 3 - p.2), mem_intCoreSet.mpr ⟨h.1, by omega, by omega, by omega, by rw [hr]; exact h.2.2.2.2⟩, Prod.ext rfl (by dsimp; omega)⟩
    have hcard_vflip : ∀ g : Fin (m + 4) → Fin (m + 4) → Bool, (intCoreSet (fun i j => g i.rev j)).card = (intCoreSet g).card := fun g => by
      have h1 := hcard_trans (fun i j => g j.rev i)
      have h2 := hcard_hflip (fun i j => g j i)
      have h3 := hcard_trans g
      exact h1.trans (h2.trans h3)
    have hcb_trans : ∀ g : Fin (m + 4) → Fin (m + 4) → Bool, coreBorderSum (by omega) (fun i j => g j i) = coreBorderSum (by omega) g := fun g => by
      have h1 := coreSum_eq_border_add_int (by omega) (fun i j => g j i)
      have h2 := coreSum_eq_border_add_int (by omega) g
      have h3 : coreSum (fun i j => g j i) = coreSum g := by rw [coreSum_eq_sum_mid, coreSum_eq_sum_mid, Finset.sum_comm]
      have h4 := hcard_trans g; omega
    have hcb_hflip : ∀ g : Fin (m + 4) → Fin (m + 4) → Bool, coreBorderSum (by omega) (fun i j => g i j.rev) = coreBorderSum (by omega) g := fun g => by
      have h1 := coreSum_eq_border_add_int (by omega) (fun i j => g i j.rev)
      have h2 := coreSum_eq_border_add_int (by omega) g
      have h3 : coreSum (fun i j => g i j.rev) = coreSum g := by
        rw [coreSum_eq_sum_mid, coreSum_eq_sum_mid]
        refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
        congr 2; ext; simp [Fin.val_rev]; have := j.isLt; omega
      have h4 := hcard_hflip g; omega
    have hcb_vflip : ∀ g : Fin (m + 4) → Fin (m + 4) → Bool, coreBorderSum (by omega) (fun i j => g i.rev j) = coreBorderSum (by omega) g := fun g => by
      have h1 := hcb_trans (fun i j => g j.rev i); have h2 := hcb_hflip (fun i j => g j i); have h3 := hcb_trans g
      exact h1.trans (h2.trans h3)
    have hPB_eq : validCount m PB = validCount m PT := by
      rw [← validCount_vflip PT]
      refine validCount_congr _ _ fun g _ _ _ => ?_
      dsimp only [PB, PT]; rw [hcard_vflip, hcb_vflip]
      have hrev2 : (⟨2, by omega⟩ : Fin (m + 4)).rev = ⟨m + 1, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
      have hrev1 : (⟨1, by omega⟩ : Fin (m + 4)).rev = ⟨m + 2, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
      simp only [hrev2, hrev1]
    have hPL_eq : validCount m PL = validCount m PT := by
      rw [← validCount_trans PT]
      refine validCount_congr _ _ fun g _ _ _ => ?_
      dsimp only [PL, PT]; rw [hcard_trans, hcb_trans]
    have hPR_eq : validCount m PR = validCount m PT := by
      rw [← hPL_eq, ← validCount_hflip PL]
      refine validCount_congr _ _ fun g _ _ _ => ?_
      dsimp only [PR, PL]; rw [hcard_hflip, hcb_hflip]
      have hrev2 : (⟨2, by omega⟩ : Fin (m + 4)).rev = ⟨m + 1, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
      have hrev1 : (⟨1, by omega⟩ : Fin (m + 4)).rev = ⟨m + 2, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
      simp only [hrev2, hrev1]
    rw [h4split, hPB_eq, hPL_eq, hPR_eq, show validCount m PT + validCount m PT + validCount m PT + validCount m PT = 4 * validCount m PT by ring]
    refine congrArg (4 * ·) ?_
    -- Partition `PT` over `j : Fin (m - 2)` and `S ∈ (ConnInGrid (m - 2) 2).filter (fun S => (0, j.val) ∈ S)`!
    have hPT_j : validCount m PT = ∑ j : Fin (m - 2),
        validCount m (fun g => (intCoreSet g).card = 2 ∧ coreBorderSum (by omega) g = 1 ∧
          g ⟨2, by omega⟩ ⟨j.val + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j.val + 3, by omega⟩ = false) := by
      rw [← validCount_sum_partition Finset.univ]
      · refine validCount_congr _ _ fun g _ _ _ => by dsimp [PT]; simp
      · intro j1 _ j2 _ hne g _ _ _ ⟨h1, h2⟩
        have hu := (hcb1_uniq g h1.2.1).1 j1 h1.2.2.1
        rw [hu.1 j2 hne.symm] at h2; cases h2.2.2.1
    rw [hPT_j]
    have hterm_j : ∀ j : Fin (m - 2),
        validCount m (fun g => (intCoreSet g).card = 2 ∧ coreBorderSum (by omega) g = 1 ∧
          g ⟨2, by omega⟩ ⟨j.val + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j.val + 3, by omega⟩ = false) =
        ((if j.val = 0 ∨ j.val = m - 3 then 2 else 3 : ℕ) : ℤ) *
          hitCount m hm (j.val) := by
      intro j
      let DS := (ConnInGrid (m - 2) 2).filter fun S => (0, j.val) ∈ S
      have hpartS : validCount m (fun g => (intCoreSet g).card = 2 ∧ coreBorderSum (by omega) g = 1 ∧
            g ⟨2, by omega⟩ ⟨j.val + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j.val + 3, by omega⟩ = false) =
          ∑ S ∈ DS, validCount m (fun g => intCoreSet g = S ∧ coreBorderSum (by omega) g = 1 ∧
            g ⟨2, by omega⟩ ⟨j.val + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j.val + 3, by omega⟩ = false) := by
        rw [← validCount_sum_partition DS]
        · refine validCount_congr _ _ fun g hB hN hc3 => ?_
          constructor
          · rintro ⟨hc2, hcb1, h2j, h1j⟩
            have hdom := intCore_card2_mem_dom hm hN hc3 hc2
            -- Cell `(2, j + 3)` has `b1 = false` and all other core-border cells `false`, so its `true` neighbor MUST be `(3, j + 3)`!
            have h0j : (0, j.val) ∈ intCoreSet g := by
              have hu := (hcb1_uniq g hcb1).1 j h2j
              have hprev : g ⟨2, by omega⟩ ⟨j.val + 2, by omega⟩ = false := by
                by_cases hj0 : j.val = 0
                · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans hu.2.2.2.2.1
                · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans
                    (hu.1 ⟨j.val - 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega))
              have hnext : g ⟨2, by omega⟩ ⟨j.val + 4, by omega⟩ = false := by
                by_cases hjl : j.val = m - 3
                · exact (congrArg₂ g rfl (Fin.ext (by dsimp only; try omega))).trans hu.2.2.2.2.2
                · exact hu.1 ⟨j.val + 1, by omega⟩ (fun he => by have := congrArg Fin.val he; dsimp at this; omega)
              have hnb : g ⟨1, by omega⟩ ⟨j.val + 3, by omega⟩ = true ∨ g ⟨2, by omega⟩ ⟨j.val + 2, by omega⟩ = true ∨ g ⟨2, by omega⟩ ⟨j.val + 4, by omega⟩ = true ∨ g ⟨3, by omega⟩ ⟨j.val + 3, by omega⟩ = true := by
                obtain ⟨q, hadj, hqt⟩ := hN (⟨2, by omega⟩, ⟨j.val + 3, by omega⟩)
                rw [h2j] at hqt
                have h4 := (adjRect_interior_iff g ⟨2, by omega⟩ ⟨j.val + 3, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) true).mp ⟨q, hadj, hqt⟩
                rcases h4 with a | b | c | d
                · exact Or.inl (by convert a using 2; ext; dsimp)
                · exact Or.inr (Or.inr (Or.inr b))
                · exact Or.inr (Or.inl (by convert c using 2; ext; dsimp))
                · exact Or.inr (Or.inr (Or.inl d))
              have h3j : g ⟨3, by omega⟩ ⟨j.val + 3, by omega⟩ = true := by
                rcases hnb with a | b | c | d
                · rw [h1j] at a; cases a
                · rw [hprev] at b; cases b
                · rw [hnext] at c; cases c
                · exact d
              exact mem_intCoreSet.mpr ⟨by omega, j.isLt, by omega, by omega, h3j⟩
            exact ⟨intCoreSet g, Finset.mem_filter.mpr ⟨hdom, h0j⟩, rfl, hcb1, h2j, h1j⟩
          · rintro ⟨S, hS, rfl, hcb1, h2j, h1j⟩
            exact ⟨(mem_connInGrid.mp (Finset.mem_filter.mp hS).1).2.1, hcb1, h2j, h1j⟩
        · intro S1 _ S2 _ hne g _ _ _ ⟨h1, h2⟩; exact hne (h1.1.symm.trans h2.1)
      rw [hpartS]
      trans (∑ _S ∈ DS, hitCount m hm (j.val))
      · exact Finset.sum_congr rfl fun S hS =>
          validCount_k2b_top_one_grid hm j.isLt S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hcd := card_dom_containing_top (k := m - 2) (j := j.val) (by omega) j.isLt
        rw [show m - 2 - 1 = m - 3 by omega] at hcd
        rw [hcd]
    have hsum_j : (∑ j : Fin (m - 2),
          validCount m (fun g => (intCoreSet g).card = 2 ∧ coreBorderSum (by omega) g = 1 ∧
            g ⟨2, by omega⟩ ⟨j.val + 3, by omega⟩ = true ∧ g ⟨1, by omega⟩ ⟨j.val + 3, by omega⟩ = false)) =
        2 * (hitCount m hm (0) +
             hitCount m hm ((m - 3))) +
        3 * ∑ j ∈ Finset.Ico 1 (m - 3),
              hitCount m hm (j) := by
      simp_rw [hterm_j]
      rw [Fin.sum_univ_eq_sum_range (fun j => ((if j = 0 ∨ j = m - 3 then 2 else 3 : ℕ) : ℤ) *
        hitCount m hm (j))]
      have hsplitR : Finset.range (m - 2) = insert 0 (insert (m - 3) (Finset.Ico 1 (m - 3))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplitR, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have hinner : (∑ j ∈ Finset.Ico 1 (m - 3),
          ((if j = 0 ∨ j = m - 3 then 2 else 3 : ℕ) : ℤ) *
          hitCount m hm (j)) =
          3 * ∑ j ∈ Finset.Ico 1 (m - 3),
            hitCount m hm (j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        rw [if_neg (by omega), Nat.cast_ofNat]
      rw [hinner, if_pos (Or.inl rfl), if_pos (Or.inr rfl), Nat.cast_ofNat]
      exact (fun c0 cm cs : ℤ => by ring : ∀ c0 cm cs : ℤ,
        2 * c0 + (2 * cm + 3 * cs) = 2 * (c0 + cm) + 3 * cs) _ _ _
    rw [hsum_j]


lemma validCount_k3_grid {m : ℕ} (hm : 4 ≤ m) :
    validCount m (fun g => (intCoreSet g).card = 3) =
      ((ConnInGrid (m - 2) 3).card : ℤ) * gridCount m 2 0 (fun _ => True) := by
  classical
  have hpart : validCount m (fun g => (intCoreSet g).card = 3) =
      ∑ S ∈ ConnInGrid (m - 2) 3, validCount m (fun g => intCoreSet g = S) := by
    rw [← validCount_sum_partition (ConnInGrid (m - 2) 3)]
    · refine validCount_congr _ _ fun g _ hN hc3 => ?_
      constructor
      · intro hc; exact ⟨intCoreSet g, intCore_card3_mem_trom hm hN hc3 hc, rfl⟩
      · rintro ⟨S, hS, rfl⟩; exact (mem_connInGrid.mp hS).2.1
    · intro S1 _ S2 _ hne g _ _ _ ⟨h1, h2⟩; exact hne (h1.symm.trans h2)
  rw [hpart]
  trans (∑ _S ∈ ConnInGrid (m - 2) 3, gridCount m 2 0 (fun _ => True))
  · exact Finset.sum_congr rfl fun S hS => validCount_k3_one_grid hm S hS
  · rw [Finset.sum_const, nsmul_eq_mul]


lemma intCoreSet_card_eq {m : ℕ} (g : Fin (m + 4) → Fin (m + 4) → Bool) :
    (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
      3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ g p.1 p.2 = true).card =
    (intCoreSet g).card := by
  refine Finset.card_bij (fun p _ => (p.1.val - 3, p.2.val - 3)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [mem_intCoreSet]; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    convert hp.2.2.2.2 using 2 <;> (ext; dsimp; omega)
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro q hq; rw [mem_intCoreSet] at hq
    refine ⟨(⟨q.1 + 3, hq.2.2.1⟩, ⟨q.2 + 3, hq.2.2.2.1⟩), ?_, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, by omega, by omega, by omega, hq.2.2.2.2⟩


private theorem solution_aux : OMA.R_oeis_a146126_R2_H4_R1.H3 := by
  intro m hm
  dsimp only
  simp only [natCard_eq_gridCount]
  rw [← validCount_eq_gridCount]
  have hL : validCount m (fun x => 2 ≤ (Finset.univ.filter fun p : Fin (m + 4) × Fin (m + 4) =>
      3 ≤ p.1.val ∧ p.1.val < m + 1 ∧ 3 ≤ p.2.val ∧ p.2.val < m + 1 ∧ x p.1 p.2 = true).card) =
    validCount m (fun x => (intCoreSet x).card = 2) + validCount m (fun x => (intCoreSet x).card = 3) := by
    rw [← validCount_add_disjoint _ _ (fun _ _ _ _ ⟨h1, h2⟩ => by omega)]
    refine validCount_congr _ _ fun g _ _ hc3 => ?_
    rw [intCoreSet_card_eq]
    have hcs := coreSum_eq_border_add_int (by omega) g
    omega
  rw [hL, validCount_k2_grid hm, validCount_k3_grid hm]
  have hdom : ((ConnInGrid (m - 2) 2).card : ℤ) = 2 * ((m : ℤ) - 2) * ((m : ℤ) - 3) := by
    rw [card_dom (m - 2), show m - 2 - 1 = m - 3 by omega]
    have h2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := Nat.cast_sub (by omega)
    have h3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := Nat.cast_sub (by omega)
    push_cast [h2, h3]; ring
  have htrom : ((ConnInGrid (m - 2) 3).card : ℤ) = 2 * ((m : ℤ) - 2) * ((m : ℤ) - 4) + 4 * ((m : ℤ) - 3) ^ 2 := by
    rw [card_trom (m - 2), show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega]
    have h2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := Nat.cast_sub (by omega)
    have h3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := Nat.cast_sub (by omega)
    have h4 : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := Nat.cast_sub (by omega)
    push_cast [h2, h3, h4]; ring
  have hh0 : hitCount m hm 0 = gridCount m 2 0 (fun x => x ⟨1, by omega⟩ ⟨3, by omega⟩ = false) := by
    unfold hitCount; rw [dif_pos (by omega)]
  have hhm : hitCount m hm (m - 3) = gridCount m 2 0 (fun x => x ⟨1, by omega⟩ ⟨m, by omega⟩ = false) := by
    unfold hitCount; rw [dif_pos (by omega)]
    unfold gridCount; refine Finset.sum_congr rfl fun g _ => ?_
    have heq : (⟨m - 3 + 3, by omega⟩ : Fin (m + 4)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
  have hhI : (∑ j ∈ Finset.Ico 1 (m - 3), hitCount m hm j) =
      ∑ j : Fin (m - 4), gridCount m 2 0 (fun x => x ⟨1, by omega⟩ ⟨j.val + 4, by omega⟩ = false) := by
    symm
    refine Finset.sum_bij (fun j _ => j.val + 1) ?_ ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_Ico]; omega
    · intro a _ b _ h; exact Fin.ext (by omega)
    · intro c hc; simp only [Finset.mem_Ico] at hc
      exact ⟨⟨c - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro j _
      unfold hitCount; rw [dif_pos (by omega)]
  rw [hdom, htrom, hh0, hhm, hhI]
end OMA.P_oeis_a146126_R2_H4_R1_H3

theorem OMA.solution : OMA.R_oeis_a146126_R2_H4_R1.H3 :=
  OMA.P_oeis_a146126_R2_H4_R1_H3.solution_aux
