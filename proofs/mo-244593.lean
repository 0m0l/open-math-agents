import OMAStatements.S_mo_244593

namespace OMA.S_mo_244593
open Finset

lemma mem_neighbors {p q : Cell} : q ∈ neighbors p ↔
    q = (p.1+1, p.2) ∨ q = (p.1-1, p.2) ∨ q = (p.1, p.2+1) ∨ q = (p.1, p.2-1) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨x, y⟩ := q
  simp only [neighbors, steps, image_insert, image_singleton, mem_insert, mem_singleton,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

lemma mem_shift {d q : Cell} {A : Shape} : q ∈ shift d A ↔ q - d ∈ A := by
  simp only [shift, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp
  · intro h; exact ⟨q - d, h, by simp⟩

lemma card_shift (d : Cell) (A : Shape) : (shift d A).card = A.card :=
  card_image_of_injective _ (add_left_injective d)

lemma shift_shift (d e : Cell) (A : Shape) : shift d (shift e A) = shift (e + d) A := by
  ext q; simp only [mem_shift]; rw [sub_sub, add_comm d e]

lemma shift_zero (A : Shape) : shift 0 A = A := by
  ext q; simp [mem_shift]

lemma shift_neg_shift (d : Cell) (A : Shape) : shift (-d) (shift d A) = A := by
  rw [shift_shift]; simp [shift_zero]

lemma shift_shift_neg (d : Cell) (A : Shape) : shift d (shift (-d) A) = A := by
  rw [shift_shift]; simp [shift_zero]

lemma mem_anchors {A : Shape} {p : Cell} : p ∈ anchors square A ↔
    p ∈ A ∧ (p.1+1, p.2) ∈ A ∧ (p.1, p.2+1) ∈ A ∧ (p.1+1, p.2+1) ∈ A := by
  obtain ⟨a, b⟩ := p
  simp only [anchors, mem_filter, square, shift, image_insert, image_singleton,
    insert_subset_iff, singleton_subset_iff, Prod.mk_add_mk]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · convert h2 using 2 <;> ring
    · convert h3 using 2 <;> ring
    · convert h1 using 2 <;> ring
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · convert h3 using 2 <;> ring
    · convert h1 using 2 <;> ring
    · convert h2 using 2 <;> ring
    · convert h0 using 2 <;> ring

lemma anchors_shift (d : Cell) (A : Shape) :
    anchors square (shift d A) = shift d (anchors square A) := by
  ext p
  simp only [mem_anchors, mem_shift, Prod.fst_sub, Prod.snd_sub]
  have e : ∀ x y : ℤ, ((x, y) : Cell) - d = (x - d.1, y - d.2) := fun _ _ => rfl
  simp only [e]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;>
    exact ⟨h0, by convert h1 using 2; ring, by convert h2 using 2; ring,
      by convert h3 using 2 <;> ring⟩

lemma card_anchors_shift (d : Cell) (A : Shape) :
    (anchors square (shift d A)).card = (anchors square A).card := by
  rw [anchors_shift, card_shift]

lemma interior_spec (A T : Shape) : interior A T ⊆ T ∧
    (∀ p ∈ interior A T, neighbors p ⊆ interior A T ∪ A) ∧
    (∀ S ⊆ T, (∀ s ∈ S, neighbors s ⊆ S ∪ A) → S ⊆ interior A T) := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rw [interior.eq_1]
    split_ifs with h
    · refine ⟨subset_rfl, ?_, fun S hS _ => hS⟩
      intro p hp
      have hp' := hp
      rw [← h] at hp'
      exact (mem_filter.1 hp').2
    · have hlt : peel A T ⊂ T := (filter_subset _ _).ssubset_of_ne h
      obtain ⟨h1, h2, h3⟩ := ih _ hlt
      refine ⟨h1.trans (filter_subset _ _), h2, fun S hS hcl => h3 S ?_ hcl⟩
      intro s hs
      simp only [peel, mem_filter]
      exact ⟨hS hs, (hcl s hs).trans (union_subset_union hS subset_rfl)⟩

lemma mem_axisRange {r : ℕ} {z : ℤ} : z ∈ axisRange r ↔ -(r:ℤ) ≤ z ∧ z ≤ r := by
  simp only [axisRange, mem_image, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨(z + r).toNat, by omega, by omega⟩

lemma le_radius {A : Shape} {p : Cell} (hp : p ∈ A) :
    p.1.natAbs + p.2.natAbs ≤ radius A :=
  le_sup (f := fun p : Cell => p.1.natAbs + p.2.natAbs) hp

lemma hole_sub_box {A S : Shape} (hcl : ∀ s ∈ S, neighbors s ⊆ S ∪ A) : S ⊆ box A := by
  intro s hs
  have hne : S.Nonempty := ⟨s, hs⟩
  obtain ⟨a, ha, hamax⟩ := S.exists_max_image (·.1) hne
  obtain ⟨b, hb, hbmin⟩ := S.exists_min_image (·.1) hne
  obtain ⟨c, hc, hcmax⟩ := S.exists_max_image (·.2) hne
  obtain ⟨e, he, hemin⟩ := S.exists_min_image (·.2) hne
  have h1 : (a.1+1, a.2) ∈ A := by
    rcases mem_union.1 (hcl a ha (mem_neighbors.2 (Or.inl rfl))) with h | h
    · have := hamax _ h; simp at this
    · exact h
  have h2 : (b.1-1, b.2) ∈ A := by
    rcases mem_union.1 (hcl b hb (mem_neighbors.2 (Or.inr (Or.inl rfl)))) with h | h
    · have := hbmin _ h; simp at this
    · exact h
  have h3 : (c.1, c.2+1) ∈ A := by
    rcases mem_union.1 (hcl c hc (mem_neighbors.2 (Or.inr (Or.inr (Or.inl rfl))))) with h | h
    · have := hcmax _ h; simp at this
    · exact h
  have h4 : (e.1, e.2-1) ∈ A := by
    rcases mem_union.1 (hcl e he (mem_neighbors.2 (Or.inr (Or.inr (Or.inr rfl))))) with h | h
    · have := hemin _ h; simp at this
    · exact h
  have r1 := le_radius h1
  have r2 := le_radius h2
  have r3 := le_radius h3
  have r4 := le_radius h4
  have := hamax s hs
  have := hbmin s hs
  have := hcmax s hs
  have := hemin s hs
  simp only at *
  simp only [box, mem_product, mem_axisRange]
  omega

def HasHole (A : Shape) : Prop :=
  ∃ S : Shape, S.Nonempty ∧ Disjoint S A ∧ ∀ s ∈ S, neighbors s ⊆ S ∪ A

lemma holeFree_iff (A : Shape) : holeFree A = true ↔ ¬ HasHole A := by
  have hb : holeFree A = true ↔ interior A (box A \ A) = ∅ := by
    simp [holeFree]
  rw [hb]
  obtain ⟨h1, h2, h3⟩ := interior_spec A (box A \ A)
  constructor
  · rintro he ⟨S, hne, hd, hcl⟩
    have : S ⊆ box A \ A := by
      intro s hs
      exact mem_sdiff.2 ⟨hole_sub_box hcl hs, disjoint_left.1 hd hs⟩
    have := h3 S this hcl
    rw [he] at this
    obtain ⟨x, hx⟩ := hne
    exact absurd (this hx) (notMem_empty x)
  · intro hn
    by_contra hne
    apply hn
    refine ⟨_, nonempty_iff_ne_empty.2 hne, ?_, h2⟩
    rw [disjoint_left]
    intro x hx
    exact (mem_sdiff.1 (h1 hx)).2

lemma mem_neighbors_shift {d p q : Cell} : q ∈ neighbors p → q + d ∈ neighbors (p + d) := by
  rw [mem_neighbors, mem_neighbors]
  obtain ⟨a, b⟩ := p; obtain ⟨x, y⟩ := q; obtain ⟨u, v⟩ := d
  simp only [Prod.mk_add_mk, Prod.ext_iff]
  omega

lemma hasHole_shift {A : Shape} (d : Cell) (h : HasHole A) : HasHole (shift d A) := by
  obtain ⟨S, ⟨x, hx⟩, hd, hcl⟩ := h
  refine ⟨shift d S, ⟨x + d, by simpa [mem_shift] using hx⟩, ?_, ?_⟩
  · rw [disjoint_left]
    intro y hy hy'
    rw [mem_shift] at hy hy'
    exact disjoint_left.1 hd hy hy'
  · intro s hs q hq
    rw [mem_shift] at hs
    have := hcl _ hs (by simpa [sub_eq_add_neg] using mem_neighbors_shift (d := -d) hq)
    rw [mem_union, mem_shift, mem_shift]
    simpa [sub_eq_add_neg] using this

lemma holeFree_shift (d : Cell) (A : Shape) : holeFree (shift d A) = holeFree A := by
  have : HasHole (shift d A) ↔ HasHole A := by
    constructor
    · intro h; have := hasHole_shift (-d) h; rwa [shift_neg_shift] at this
    · exact hasHole_shift d
  have e1 := holeFree_iff (shift d A)
  have e2 := holeFree_iff A
  cases h1 : holeFree (shift d A) <;> cases h2 : holeFree A <;> simp_all

lemma neighbors_symm {p q : Cell} : q ∈ neighbors p → p ∈ neighbors q := by
  rw [mem_neighbors, mem_neighbors]
  obtain ⟨a, b⟩ := p; obtain ⟨x, y⟩ := q
  simp only [Prod.ext_iff]
  omega

lemma mem_frontier {S : Shape} {q : Cell} : q ∈ frontier S ↔ q ∉ S ∧ ∃ s ∈ S, q ∈ neighbors s := by
  simp only [frontier, mem_sdiff, mem_biUnion]
  tauto

def Conn (B : Shape) : Prop :=
  ∀ T ⊆ B, T.Nonempty → T ≠ B → ∃ s ∈ T, ∃ q ∈ B, q ∉ T ∧ q ∈ neighbors s

lemma conn_insert {S : Shape} {q : Cell} (hS : Conn S) (hq : q ∈ frontier S) :
    Conn (insert q S) := by
  obtain ⟨hqS, s0, hs0, hqs0⟩ := mem_frontier.1 hq
  intro T hT hne hneq
  by_cases hqT : q ∈ T
  · by_cases h0 : T.erase q = ∅
    · refine ⟨q, hqT, s0, mem_insert_of_mem hs0, ?_, neighbors_symm hqs0⟩
      intro hs0T
      have : s0 ∈ T.erase q := mem_erase.2 ⟨fun h => hqS (h ▸ hs0), hs0T⟩
      rw [h0] at this; exact notMem_empty _ this
    · have hsub : T.erase q ⊆ S := by
        intro x hx
        obtain ⟨hxq, hxT⟩ := mem_erase.1 hx
        rcases mem_insert.1 (hT hxT) with h | h
        · exact absurd h hxq
        · exact h
      by_cases h1 : T.erase q = S
      · exact absurd (by rw [← h1, insert_erase hqT]) hneq
      · obtain ⟨s, hs, q', hq', hq'T, hn⟩ := hS _ hsub (nonempty_iff_ne_empty.2 h0) h1
        refine ⟨s, (mem_erase.1 hs).2, q', mem_insert_of_mem hq', ?_, hn⟩
        intro h
        exact hq'T (mem_erase.2 ⟨fun e => hqS (e ▸ hq'), h⟩)
  · have hsub : T ⊆ S := by
      intro x hx
      rcases mem_insert.1 (hT hx) with h | h
      · exact absurd (h ▸ hx) hqT
      · exact h
    by_cases h1 : T = S
    · exact ⟨s0, h1 ▸ hs0, q, mem_insert_self _ _, hqT, hqs0⟩
    · obtain ⟨s, hs, q', hq', hq'T, hn⟩ := hS _ hsub hne h1
      exact ⟨s, hs, q', mem_insert_of_mem hq', hq'T, hn⟩

lemma grow_succ_eq (k : ℕ) (S : Shape) :
    grow (k+1) S = (frontier S).biUnion (fun q => grow k (insert q S)) := rfl

lemma grow_spec {k : ℕ} : ∀ {S B : Shape}, B ∈ grow k S →
    S ⊆ B ∧ B.card = S.card + k ∧ (Conn S → Conn B) := by
  induction k with
  | zero => intro S B h; simp [grow] at h; subst h; simp
  | succ k ih =>
    intro S B h
    rw [grow_succ_eq, mem_biUnion] at h
    obtain ⟨q, hq, hB⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih hB
    have hqS := (mem_frontier.1 hq).1
    refine ⟨(subset_insert _ _).trans h1, ?_, fun hc => h3 (conn_insert hc hq)⟩
    rw [h2, card_insert_of_notMem hqS]; ring

lemma grow_of {k : ℕ} : ∀ {S B : Shape}, S.Nonempty → S ⊆ B → B.card = S.card + k →
    Conn B → B ∈ grow k S := by
  induction k with
  | zero =>
    intro S B _ hSB hc _
    simp only [grow, mem_singleton]
    exact (eq_of_subset_of_card_le hSB (by omega)).symm
  | succ k ih =>
    intro S B hne hSB hc hconn
    have hneq : S ≠ B := by rintro rfl; omega
    obtain ⟨s, hs, q, hqB, hqS, hn⟩ := hconn S hSB hne hneq
    rw [grow_succ_eq, mem_biUnion]
    refine ⟨q, mem_frontier.2 ⟨hqS, s, hs, hn⟩, ih (insert_nonempty _ _)
      (insert_subset hqB hSB) ?_ hconn⟩
    rw [card_insert_of_notMem hqS, hc]; ring

lemma grow_succ_mem {k : ℕ} : ∀ {S B : Shape} {q : Cell}, B ∈ grow k S → q ∈ frontier B →
    insert q B ∈ grow (k+1) S := by
  induction k with
  | zero =>
    intro S B q h hq
    simp only [grow, mem_singleton] at h; subst h
    rw [grow_succ_eq, mem_biUnion]
    exact ⟨q, hq, by simp [grow]⟩
  | succ k ih =>
    intro S B q h hq
    rw [grow_succ_eq, mem_biUnion] at h
    obtain ⟨q', hq', hB⟩ := h
    rw [grow_succ_eq, mem_biUnion]
    exact ⟨q', hq', ih hB hq⟩

lemma grow_trans {j : ℕ} : ∀ {S S' B : Shape} {k : ℕ}, S' ∈ grow j S → B ∈ grow k S' →
    B ∈ grow (j+k) S := by
  induction j with
  | zero => intro S S' B k h hB; simp only [grow, mem_singleton] at h; subst h; simpa using hB
  | succ j ih =>
    intro S S' B k h hB
    rw [grow_succ_eq, mem_biUnion] at h
    obtain ⟨q, hq, hS'⟩ := h
    rw [show j + 1 + k = (j + k) + 1 by ring, grow_succ_eq, mem_biUnion]
    exact ⟨q, hq, ih hS' hB⟩

lemma conn_singleton (c : Cell) : Conn {c} := by
  intro T hT hne hneq
  exact absurd ((subset_singleton_iff.1 hT).resolve_left hne.ne_empty) hneq

lemma conn_shift {B : Shape} (d : Cell) (h : Conn B) : Conn (shift d B) := by
  intro T hT hne hneq
  have hT' : shift (-d) T ⊆ B := by
    intro x hx; rw [mem_shift] at hx
    have := hT hx; rw [mem_shift] at this; simpa [sub_eq_add_neg] using this
  have hne' : (shift (-d) T).Nonempty := hne.image _
  have hneq' : shift (-d) T ≠ B := by
    intro e; apply hneq; rw [← e, shift_shift_neg]
  obtain ⟨s, hs, q, hq, hqT, hn⟩ := h _ hT' hne' hneq'
  rw [mem_shift] at hs hqT
  refine ⟨s + d, by simpa [sub_eq_add_neg] using hs, q + d, ?_, ?_, mem_neighbors_shift hn⟩
  · rw [mem_shift]; simpa using hq
  · simpa [sub_eq_add_neg] using hqT

lemma square_mem : square ∈ grow 3 {0} := by
  have e : square = insert ((1,1) : Cell) (insert (1,0) (insert (0,1) {0})) := rfl
  rw [e]
  refine grow_succ_mem (grow_succ_mem (grow_succ_mem (by simp [grow]) ?_) ?_) ?_
  · exact mem_frontier.2 ⟨by decide, (0,0), by decide, by rw [mem_neighbors]; decide⟩
  · exact mem_frontier.2 ⟨by decide, (0,0), by decide, by rw [mem_neighbors]; decide⟩
  · exact mem_frontier.2 ⟨by decide, (1,0), by decide, by rw [mem_neighbors]; decide⟩

def LexLe (p q : Cell) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

lemma canonical_iff (A : Shape) : Canonical A ↔ 0 ∈ A ∧ ∀ p ∈ A, LexLe 0 p := by
  unfold Canonical
  have : ∀ p : Cell, (0 : ℤ ×ₗ ℤ) ≤ toLex p ↔ LexLe 0 p := by
    intro p
    rw [show (0 : ℤ ×ₗ ℤ) = toLex (0 : Cell) from rfl, Prod.Lex.toLex_le_toLex]
    rfl
  simp only [this]

lemma lexLe_shift {a b d : Cell} : LexLe (a + d) (b + d) ↔ LexLe a b := by
  unfold LexLe; simp only [Prod.fst_add, Prod.snd_add]; omega

lemma exists_lexMin (B : Shape) (h : B.Nonempty) : ∃ c ∈ B, ∀ b ∈ B, LexLe c b := by
  obtain ⟨a, ha, hamin⟩ := B.exists_min_image (·.1) h
  have hne : (B.filter (fun b => b.1 = a.1)).Nonempty := ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩
  obtain ⟨c, hc, hcmin⟩ := (B.filter (fun b => b.1 = a.1)).exists_min_image (·.2) hne
  obtain ⟨hcB, hca⟩ := mem_filter.1 hc
  refine ⟨c, hcB, fun b hb => ?_⟩
  have h1 := hamin b hb
  by_cases hb1 : b.1 = a.1
  · exact Or.inr ⟨by omega, hcmin b (mem_filter.2 ⟨hb, hb1⟩)⟩
  · left; omega

noncomputable def lexMin (B : Shape) : Cell :=
  if h : B.Nonempty then (exists_lexMin B h).choose else 0

lemma lexMin_spec {B : Shape} (h : B.Nonempty) : lexMin B ∈ B ∧ ∀ b ∈ B, LexLe (lexMin B) b := by
  unfold lexMin; rw [dif_pos h]; exact (exists_lexMin B h).choose_spec

lemma lexMin_unique {B : Shape} {c : Cell} (hc : c ∈ B) (hmin : ∀ b ∈ B, LexLe c b) :
    lexMin B = c := by
  obtain ⟨h1, h2⟩ := lexMin_spec ⟨c, hc⟩
  have a1 := h2 c hc
  have a2 := hmin _ h1
  unfold LexLe at a1 a2
  exact Prod.ext (by omega) (by omega)

lemma card_square : square.card = 4 := rfl

lemma rooted_card {k : ℕ} {A : Shape} (h : A ∈ rooted k) : A.card = k + 1 := by
  have := (grow_spec h).2.1; simp at this; omega

lemma key (k : ℕ) (P : Shape → Prop) [DecidablePred P] (hP : ∀ d A, P (shift d A) ↔ P A) :
    ∑ A ∈ (fixed (k+3)).filter P, (anchors square A).card = ((grow k square).filter P).card := by
  rw [← card_sigma]
  apply card_nbij' (fun x => shift (-x.2) x.1)
    (fun B => (⟨shift (-(lexMin B)) B, -(lexMin B)⟩ : (_ : Shape) × Cell))
  · rintro ⟨A, p⟩ hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, fixed, mem_filter] at hx
    obtain ⟨⟨⟨hA, -⟩, hPA⟩, hp⟩ := hx
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨?_, (hP _ _).2 hPA⟩
    obtain ⟨-, hcard, hconn⟩ := grow_spec hA
    obtain ⟨h0, h1, h2, h3⟩ := mem_anchors.1 hp
    refine grow_of ⟨0, by decide⟩ ?_ ?_ (conn_shift _ (hconn (conn_singleton 0)))
    · intro x hx
      rw [mem_shift, sub_neg_eq_add]
      simp only [square, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · convert h3 using 1; ext <;> simp [add_comm]
      · convert h1 using 1; ext <;> simp [add_comm]
      · convert h2 using 1; ext <;> simp [add_comm]
      · convert h0 using 1; ext <;> simp
    · rw [card_shift, hcard, card_square]; simp; ring
  · intro B hB
    simp only [coe_filter, Set.mem_ofPred_eq] at hB
    obtain ⟨hB, hPB⟩ := hB
    obtain ⟨hsq, hcard, -⟩ := grow_spec hB
    have hconn := (grow_spec (grow_trans square_mem hB)).2.2 (conn_singleton 0)
    have hne : B.Nonempty := ⟨0, hsq (by decide)⟩
    obtain ⟨hc, hmin⟩ := lexMin_spec hne
    set c := lexMin B
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, fixed, mem_filter]
    refine ⟨⟨⟨?_, ?_⟩, (hP _ _).2 hPB⟩, ?_⟩
    · refine grow_of ⟨0, mem_singleton_self _⟩ ?_ ?_ (conn_shift _ hconn)
      · rw [singleton_subset_iff, mem_shift]; simpa using hc
      · rw [card_shift, hcard, card_square]; simp; ring
    · rw [canonical_iff]
      refine ⟨by rw [mem_shift]; simpa using hc, fun q hq => ?_⟩
      rw [mem_shift, sub_neg_eq_add] at hq
      have := hmin _ hq
      rw [← lexLe_shift (d := c)]; simpa [add_comm] using this
    · rw [mem_anchors]
      simp only [mem_shift, sub_neg_eq_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert hsq (show ((0,0) : Cell) ∈ square by decide) using 1; ext <;> simp
      · convert hsq (show ((1,0) : Cell) ∈ square by decide) using 1; ext <;> simp
      · convert hsq (show ((0,1) : Cell) ∈ square by decide) using 1; ext <;> simp
      · convert hsq (show ((1,1) : Cell) ∈ square by decide) using 1; ext <;> simp
  · rintro ⟨A, p⟩ hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, fixed, mem_filter] at hx
    obtain ⟨⟨⟨-, hcan⟩, -⟩, -⟩ := hx
    rw [canonical_iff] at hcan
    have hl : lexMin (shift (-p) A) = -p := by
      apply lexMin_unique
      · rw [mem_shift]; simpa using hcan.1
      · intro b hb
        rw [mem_shift, sub_neg_eq_add] at hb
        have := hcan.2 _ hb
        rw [← lexLe_shift (d := p)]; simpa using this
    simp only [hl, neg_neg, shift_shift_neg]
  · intro B _
    simp only [neg_neg, shift_shift_neg]

lemma anchors_card_zero {A : Shape} (h : A.card < 4) : (anchors square A).card = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun p hp => ?_)
  have := card_le_card (mem_filter.1 hp).2
  rw [card_shift, card_square] at this; omega

lemma part1 : ∀ k b, k < 3 → mean k b = 0 := by
  intro k b hk
  unfold mean
  rw [sum_eq_zero, zero_div]
  intro A hA
  simp only [sample, fixed, mem_filter] at hA
  rw [anchors_card_zero (by rw [rooted_card hA.1.1]; omega)]; simp

lemma part2 : ∀ k b, mean (k+3) b = (squareSeed k b).card / ((sample (k+3) b).card : ℚ) := by
  intro k b
  unfold mean
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  exact key k (fun A => (!b || holeFree A) = true) (fun d A => by rw [holeFree_shift])

lemma part3 : ∀ k t b, frequency (k+3) t b * t =
      ((squareSeed k b).filter (fun A => (anchors square A).card=t)).card := by
  intro k t b
  have h := key k (fun A => (anchors square A).card = t ∧ (!b || holeFree A) = true)
    (fun d A => by rw [holeFree_shift, card_anchors_shift])
  unfold frequency squareSeed
  rw [filter_filter]
  have e : ((grow k square).filter (fun A => (!b || holeFree A) = true ∧ (anchors square A).card = t))
      = (grow k square).filter (fun A => (anchors square A).card = t ∧ (!b || holeFree A) = true) :=
    filter_congr (fun _ _ => And.comm)
  rw [e, ← h, sum_congr rfl (g := fun _ => t), sum_const, smul_eq_mul]
  intro A hA
  exact (mem_filter.1 hA).2.1

lemma row_lemma (X : Shape) : X.card + (X.image Prod.snd).card ≤ (X ∪ shift (1,0) X).card := by
  rw [union_comm, ← card_sdiff_add_card, add_comm]
  apply Nat.add_le_add_right
  apply card_le_card_of_surjOn Prod.snd
  intro y hy
  rw [mem_coe, mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨m, hm, hmax⟩ := (X.filter (fun z => z.2 = x.2)).exists_max_image (·.1)
    ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  obtain ⟨hmX, hm2⟩ := mem_filter.1 hm
  refine ⟨(m.1 + 1, m.2), ?_, hm2⟩
  rw [mem_coe, mem_sdiff, mem_shift]
  refine ⟨by convert hmX using 1; ext <;> simp, fun h => ?_⟩
  have := hmax _ (mem_filter.2 ⟨h, hm2⟩)
  simp at this

lemma col_lemma (X : Shape) : X.card + (X.image Prod.fst).card ≤ (X ∪ shift (0,1) X).card := by
  rw [union_comm, ← card_sdiff_add_card, add_comm]
  apply Nat.add_le_add_right
  apply card_le_card_of_surjOn Prod.fst
  intro y hy
  rw [mem_coe, mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨m, hm, hmax⟩ := (X.filter (fun z => z.1 = x.1)).exists_max_image (·.2)
    ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  obtain ⟨hmX, hm2⟩ := mem_filter.1 hm
  refine ⟨(m.1, m.2 + 1), ?_, hm2⟩
  rw [mem_coe, mem_sdiff, mem_shift]
  refine ⟨by convert hmX using 1; ext <;> simp, fun h => ?_⟩
  have := hmax _ (mem_filter.2 ⟨h, hm2⟩)
  simp at this

lemma fst_lemma (S : Shape) (h : S.Nonempty) :
    (S.image Prod.fst).card + 1 ≤ ((S ∪ shift (1,0) S).image Prod.fst).card := by
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image (·.1) h
  have hn : m.1 + 1 ∉ S.image Prod.fst := by
    intro h'
    obtain ⟨x, hx, e⟩ := mem_image.1 h'
    have := hmax x hx; omega
  rw [← card_insert_of_notMem hn]
  apply card_le_card
  intro z hz
  rcases mem_insert.1 hz with rfl | hz
  · refine mem_image.2 ⟨(m.1 + 1, m.2), mem_union_right _ ?_, rfl⟩
    rw [mem_shift]; convert hm using 1; ext <;> simp
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact mem_image.2 ⟨x, mem_union_left _ hx, rfl⟩

lemma prod_lemma (S : Shape) : S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
  rw [← card_product]
  apply card_le_card
  intro x hx
  exact mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩

lemma upper (A : Shape) (h : (anchors square A).Nonempty) :
    (anchors square A).card + ((anchors square A).image Prod.snd).card
      + ((anchors square A).image Prod.fst).card + 1 ≤ A.card := by
  set S := anchors square A
  have h1 := row_lemma S
  have h2 := col_lemma (S ∪ shift (1,0) S)
  have h3 := fst_lemma S h
  have hsub : (S ∪ shift (1,0) S) ∪ shift (0,1) (S ∪ shift (1,0) S) ⊆ A := by
    have key : ∀ p ∈ S, p ∈ A ∧ p + (1,0) ∈ A ∧ p + (0,1) ∈ A ∧ p + (1,0) + (0,1) ∈ A := by
      intro p hp
      obtain ⟨a0, a1, a2, a3⟩ := mem_anchors.1 hp
      refine ⟨a0, ?_, ?_, ?_⟩
      · convert a1 using 1; ext <;> simp
      · convert a2 using 1; ext <;> simp
      · convert a3 using 1; ext <;> simp
    intro x hx
    simp only [mem_union, mem_shift] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact (key x hx).1
    · convert (key _ hx).2.1 using 1; ext <;> simp
    · convert (key _ hx).2.2.1 using 1; ext <;> simp
    · convert (key _ hx).2.2.2 using 1; ext <;> simp
  have := card_le_card hsub
  omega

def DC (A : Shape) : Prop := ∀ u ∈ A, 0 ≤ u.1 ∧ 0 ≤ u.2 ∧
  ∀ v : Cell, 0 ≤ v.1 → 0 ≤ v.2 → v.1 ≤ u.1 → v.2 ≤ u.2 → v ∈ A

lemma dc_holeFree {A : Shape} (h : DC A) : holeFree A = true := by
  rw [holeFree_iff]
  rintro ⟨S, hne, hd, hcl⟩
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun p => p.1 + p.2) hne
  have g1 : (p.1+1, p.2) ∈ A := by
    rcases mem_union.1 (hcl p hp (mem_neighbors.2 (Or.inl rfl))) with h' | h'
    · have := hmax _ h'; simp only at this; omega
    · exact h'
  have g2 : (p.1, p.2+1) ∈ A := by
    rcases mem_union.1 (hcl p hp (mem_neighbors.2 (Or.inr (Or.inr (Or.inl rfl))))) with h' | h'
    · have := hmax _ h'; simp only at this; omega
    · exact h'
  obtain ⟨a1, a2, a3⟩ := h _ g1
  obtain ⟨b1, -, -⟩ := h _ g2
  simp only at a1 a2 b1
  exact disjoint_left.1 hd hp (a3 p b1 a2 (by simp) le_rfl)

lemma dc_canonical {A : Shape} (h : DC A) (h0 : (0 : Cell) ∈ A) : Canonical A := by
  rw [canonical_iff]
  refine ⟨h0, fun p hp => ?_⟩
  obtain ⟨a1, a2, -⟩ := h p hp
  unfold LexLe; simp only [Prod.fst_zero, Prod.snd_zero]; omega

lemma dc_anchors {A : Shape} (h : DC A) :
    (anchors square A).card = (A.filter (fun q => 1 ≤ q.1 ∧ 1 ≤ q.2)).card := by
  apply card_nbij' (· + (1,1)) (· - (1,1))
  · intro p hp
    rw [mem_coe, mem_anchors] at hp
    obtain ⟨a0, -, -, a3⟩ := hp
    obtain ⟨b1, b2, -⟩ := h _ a0
    rw [mem_coe, mem_filter]
    refine ⟨by convert a3 using 1; ext <;> simp, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]; omega
  · intro q hq
    rw [mem_coe, mem_filter] at hq
    obtain ⟨hq, c1, c2⟩ := hq
    obtain ⟨-, -, hd⟩ := h _ hq
    rw [mem_coe, mem_anchors]
    simp only [Prod.fst_sub, Prod.snd_sub]
    refine ⟨hd _ ?_ ?_ ?_ ?_, hd _ ?_ ?_ ?_ ?_, hd _ ?_ ?_ ?_ ?_, hd _ ?_ ?_ ?_ ?_⟩ <;>
      simp <;> omega
  · intro p _; simp
  · intro q _; simp

lemma extend (R : Shape) (hR : DC R) : ∀ j : ℕ, ∀ A : Shape, ∀ i : ℕ, DC A → (0 : Cell) ∈ A →
    A ⊆ R → A ∈ grow i {0} → A.card + j ≤ R.card →
    ∃ A', DC A' ∧ A ⊆ A' ∧ A' ⊆ R ∧ A' ∈ grow (i+j) {0} ∧ A'.card = A.card + j := by
  intro j
  induction j with
  | zero => intro A i hA h0 hAR hg _; exact ⟨A, hA, subset_rfl, hAR, hg, rfl⟩
  | succ j ih =>
    intro A i hA h0 hAR hg hc
    have hne : (R \ A).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro he
      rw [sdiff_eq_empty_iff_subset] at he
      have := card_le_card he; omega
    obtain ⟨q, hq, hmin⟩ := (R \ A).exists_min_image (fun p => p.1 + p.2) hne
    obtain ⟨hqR, hqA⟩ := mem_sdiff.1 hq
    obtain ⟨q1, q2, hqd⟩ := hR q hqR
    have below : ∀ v : Cell, 0 ≤ v.1 → 0 ≤ v.2 → v.1 ≤ q.1 → v.2 ≤ q.2 → v ≠ q → v ∈ A := by
      intro v v1 v2 v3 v4 hvq
      by_contra hvA
      have := hmin v (mem_sdiff.2 ⟨hqd v v1 v2 v3 v4, hvA⟩)
      apply hvq; ext <;> omega
    have hfr : q ∈ frontier A := by
      rw [mem_frontier]
      refine ⟨hqA, ?_⟩
      have hq0 : q ≠ 0 := fun e => hqA (e ▸ h0)
      by_cases hx : 1 ≤ q.1
      · refine ⟨(q.1 - 1, q.2), below _ (by simp; omega) (by simpa using q2) (by simp)
          (by simp) (fun e => by rw [Prod.ext_iff] at e; simp at e), ?_⟩
        rw [mem_neighbors]; left; ext <;> simp
      · have hy : 1 ≤ q.2 := by
          by_contra hy; apply hq0; ext <;> simp <;> omega
        refine ⟨(q.1, q.2 - 1), below _ (by simpa using q1) (by simp; omega) (by simp)
          (by simp) (fun e => by rw [Prod.ext_iff] at e; simp at e), ?_⟩
        rw [mem_neighbors]; right; right; left; ext <;> simp
    have hdc : DC (insert q A) := by
      intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · refine ⟨q1, q2, fun v v1 v2 v3 v4 => ?_⟩
        by_cases hvq : v = u
        · exact hvq ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (below v v1 v2 v3 v4 hvq)
      · obtain ⟨u1, u2, hu'⟩ := hA u hu
        exact ⟨u1, u2, fun v v1 v2 v3 v4 => mem_insert_of_mem (hu' v v1 v2 v3 v4)⟩
    obtain ⟨A', h1, h2, h3, h4, h5⟩ := ih (insert q A) (i+1) hdc (mem_insert_of_mem h0)
      (insert_subset hqR hAR) (grow_succ_mem hg hfr) (by rw [card_insert_of_notMem hqA]; omega)
    refine ⟨A', h1, (subset_insert _ _).trans h2, h3, by rw [show i + (j+1) = i + 1 + j by ring]; exact h4, ?_⟩
    rw [h5, card_insert_of_notMem hqA]; ring

lemma part4_fwd (k t : ℕ) (b : Bool) (h : 0 < frequency k t b) :
    t < k+1 ∧ 4*(k+1) ≤ (k+2-t)^2 := by
  obtain ⟨A, hA⟩ := card_pos.1 h
  simp only [fixed, mem_filter] at hA
  obtain ⟨⟨hA, -⟩, ht, -⟩ := hA
  have hcard := rooted_card hA
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨by omega, ?_⟩
    simp only [Nat.sub_zero]; nlinarith
  · have hne : (anchors square A).Nonempty := card_pos.1 (by omega)
    have hu := upper A hne
    have hp := prod_lemma (anchors square A)
    rw [ht] at hu hp
    set r := ((anchors square A).image Prod.snd).card
    set c := ((anchors square A).image Prod.fst).card
    refine ⟨by omega, ?_⟩
    obtain ⟨u, hu'⟩ : ∃ u, k + 1 = t + r + c + 1 + u := ⟨k + 1 - (t + r + c + 1), by omega⟩
    have e : k + 2 - t = r + c + u + 2 := by omega
    rw [e, hu']
    nlinarith [sq_nonneg ((r:ℤ) - c), Nat.zero_le (r*u), Nat.zero_le (c*u), Nat.zero_le (u*u)]

lemma part4_bwd (k t : ℕ) (b : Bool) (h1 : t < k+1) (h2 : 4*(k+1) ≤ (k+2-t)^2) :
    0 < frequency k t b := by
  set s := k + 2 - t with hs_def
  have hs : 2 ≤ s := by
    by_contra hs
    have : s ^ 2 ≤ 1 := by interval_cases s <;> simp
    omega
  set a := s / 2
  set w := s - s / 2
  have ha : 1 ≤ a := by omega
  have hw : 1 ≤ w := by omega
  have haw : a + w = s := by omega
  have hab : k + 1 ≤ a * w := by
    rcases Nat.even_or_odd' s with ⟨m, hm | hm⟩
    · have e1 : a = m := by omega
      have e2 : w = m := by omega
      rw [e1, e2]; rw [hm] at h2; nlinarith
    · have e1 : a = m := by omega
      have e2 : w = m + 1 := by omega
      rw [e1, e2]; rw [hm] at h2; nlinarith
  set R1 : Shape := (Ico (0:ℤ) a ×ˢ {(0:ℤ)}) ∪ ({(0:ℤ)} ×ˢ Ico (1:ℤ) w) with hR1
  set Bx : Shape := Ico (0:ℤ) a ×ˢ Ico (0:ℤ) w with hBx
  have cR1 : R1.card = a + (w - 1) := by
    rw [hR1, card_union_eq_card_add_card.2, card_product, card_product, Int.card_Ico,
      Int.card_Ico]
    · simp <;> omega
    · rw [disjoint_left]
      intro x hx hx'
      simp only [mem_product, mem_Ico, mem_singleton] at hx hx'
      omega
  have cBx : Bx.card = a * w := by
    rw [hBx, card_product, Int.card_Ico, Int.card_Ico]; simp
  have dR1 : DC R1 := by
    intro u hu
    simp only [hR1, mem_union, mem_product, mem_Ico, mem_singleton] at hu ⊢
    refine ⟨by omega, by omega, fun v v1 v2 v3 v4 => by omega⟩
  have dBx : DC Bx := by
    intro u hu
    simp only [hBx, mem_product, mem_Ico] at hu ⊢
    refine ⟨by omega, by omega, fun v v1 v2 v3 v4 => by omega⟩
  have h0R1 : (0 : Cell) ∈ R1 := by
    rw [hR1]
    exact mem_union_left _ (mem_product.2 ⟨by simp only [Prod.fst_zero, mem_Ico]; omega, by simp⟩)
  have dz : DC {(0:Cell)} := by
    intro u hu
    rw [mem_singleton] at hu; subst hu
    refine ⟨le_rfl, le_rfl, fun v v1 v2 v3 v4 => ?_⟩
    rw [mem_singleton]; ext <;> simp_all <;> omega
  obtain ⟨A1, -, -, hA1R, hA1g, hA1c⟩ := extend R1 dR1 (R1.card - 1) {0} 0 dz
    (mem_singleton_self _) (singleton_subset_iff.2 h0R1) (by simp [grow]) (by rw [card_singleton]; omega)
  have hA1 : A1 = R1 := eq_of_subset_of_card_le hA1R (by rw [hA1c]; simp; omega)
  rw [hA1] at hA1g
  have hR1Bx : R1 ⊆ Bx := by
    intro x hx
    simp only [hR1, hBx, mem_union, mem_product, mem_Ico, mem_singleton] at hx ⊢
    omega
  obtain ⟨A2, hA2, hA12, hA2B, hA2g, hA2c⟩ := extend Bx dBx t R1 _ dR1 h0R1 hR1Bx hA1g
    (by rw [cR1, cBx]; omega)
  have hidx : 0 + (R1.card - 1) + t = k := by rw [cR1]; omega
  rw [hidx] at hA2g
  have hanch : (anchors square A2).card = t := by
    rw [dc_anchors hA2]
    have e : A2.filter (fun q => 1 ≤ q.1 ∧ 1 ≤ q.2) = A2 \ R1 := by
      ext x
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hx, hx1, hx2⟩
        refine ⟨hx, ?_⟩
        simp only [hR1, mem_union, mem_product, mem_Ico, mem_singleton]
        omega
      · rintro ⟨hx, hn⟩
        have := hA2B hx
        simp only [hR1, hBx, mem_union, mem_product, mem_Ico, mem_singleton] at this hn
        exact ⟨hx, by omega⟩
    rw [e]
    have := card_sdiff_add_card_eq_card hA12
    omega
  apply card_pos.2
  refine ⟨A2, mem_filter.2 ⟨mem_filter.2 ⟨hA2g, dc_canonical hA2 (hA12 h0R1)⟩, hanch, ?_⟩⟩
  rw [dc_holeFree hA2]; simp

end OMA.S_mo_244593

theorem OMA.solution : type_of% @OMA.S_mo_244593.main := by
  refine ⟨OMA.S_mo_244593.part1, OMA.S_mo_244593.part2, OMA.S_mo_244593.part3, ?_⟩
  intro k t b
  exact ⟨OMA.S_mo_244593.part4_fwd k t b, fun h => OMA.S_mo_244593.part4_bwd k t b h.1 h.2⟩
