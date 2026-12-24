import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1

/-!
Split the 3-secant through heavy-pair points with masks 12 and 48
according to whether its third point has support {0, 1} or empty support.
The five prescribed pairs through each of lines 0 and 1 exclude singleton supports.
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H4.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H4

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (e : Equiv.Perm (Fin 6)) (fixed : ∀ p, (A M (.inl p)).map e.toEmbedding = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_map.mpr ⟨a, mem_A.mpr hits.1, rfl⟩)
      (fixed q ▸ mem_map.mpr ⟨a, mem_A.mpr hits.2, rfl⟩)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have back (u : Fin 19) (hu : d ∈ D u) : e.symm d ∈ A M (.inl u) := by
        have hmem : d ∈ (A M (.inl u)).map e.toEmbedding := (fixed u).symm ▸ hu
        obtain ⟨a, ha, he⟩ := mem_map.mp hmem
        have eq : a = e.symm d := e.eq_symm_apply.mpr he
        exact eq ▸ ha
      have eq := (only (.inl (e.symm d)) ⟨mem_A.mp (back s hds), mem_A.mp (back t hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private def pattern : Finset Nat := ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat).toFinset

private def mask (S : Finset (Fin 6)) : Nat := ∑ a ∈ S, (2 : Nat)^a.val

private def support (M : Model) (e : Equiv.Perm (Fin 6)) (p : Fin 19) :=
  (A M (.inl p)).map e.toEmbedding

private def Graph (M : Model) (e : Equiv.Perm (Fin 6)) : Prop :=
  (((univ.filter fun p : Fin 19 => 2 ≤ (A M (.inl p)).card).image
    (fun p => A M (.inl p))).image (fun S => mask (S.map e.toEmbedding))) = pattern

private lemma mask_bits (S : Finset (Fin 6)) (a : Fin 6) :
    (mask S).testBit a.val = decide (a ∈ S) := by
  revert S a
  decide

private lemma mask_exists {M : Model} {e : Equiv.Perm (Fin 6)} (graph : Graph M e)
    {n : Nat} (hn : n ∈ pattern) : ∃ p, mask (support M e p) = n := by
  rw [← graph] at hn
  obtain ⟨S, hS, hmask⟩ := mem_image.mp hn
  obtain ⟨p, _, rfl⟩ := mem_image.mp hS
  exact ⟨p, hmask⟩

private lemma support_eq {M : Model} {e : Equiv.Perm (Fin 6)} {p : Fin 19}
    {S : Finset (Fin 6)} (h : mask (support M e p) = mask S) :
    support M e p = S := by
  ext a
  have bits := congrArg (fun n : Nat => n.testBit a.val) h
  simpa only [mask_bits, decide_eq_decide] using bits

private lemma saturated {M : Model} {e : Equiv.Perm (Fin 6)} (valid : Valid M)
    (graph : Graph M e) (a : Fin 6) (test : (mask {a}).testBit a.val = true)
    (count : (pattern.filter fun n => n.testBit a.val = true).card = 5)
    (absent : mask {a} ∉ pattern) (p : Fin 19) : support M e p ≠ {a} := by
  intro single
  let S := univ.filter fun q : Fin 19 => M (.inl (e.symm a)) (.inl q) = true
  have size : S.card = 5 := valid.2.2.2.2.1 _
  have hits (q : Fin 19) (hq : (mask (support M e q)).testBit a.val = true) : q ∈ S := by
    rw [mask_bits, decide_eq_true_eq] at hq
    simpa [S, support, A, Equiv.toEmbedding_apply, Equiv.eq_symm_apply] using hq
  have sub : insert (mask {a}) (pattern.filter fun n => n.testBit a.val = true) ⊆
      S.image (fun q => mask (support M e q)) := by
    intro n hn
    rcases mem_insert.mp hn with rfl | hn
    · have h := hits p (single ▸ test)
      exact mem_image.mpr ⟨p, h, congrArg mask single⟩
    · obtain ⟨q, hq⟩ := mask_exists graph (mem_filter.mp hn).1
      exact mem_image.mpr ⟨q, hits q (hq ▸ (mem_filter.mp hn).2), hq⟩
  have fresh : mask {a} ∉ pattern.filter (fun n => n.testBit a.val = true) :=
    fun h => absent (mem_filter.mp h).1
  have lower := card_le_card sub
  rw [card_insert_of_notMem fresh, count] at lower
  have upper := card_image_le (s := S) (f := fun q => mask (support M e q))
  omega

private def Case (M : Model) (e : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) : Prop :=
  ∃ p q r, support M e p = {2, 3} ∧ support M e q = {4, 5} ∧
    support M e r = S ∧ Triple M p q r

def H1 : Prop :=
  ¬ ∃ (M : Model) (e : Equiv.Perm (Fin 6)), Valid M ∧
    (∀ p : Fin 19, (A M (.inl p)).card ≤ 2) ∧ Graph M e ∧ Case M e {0, 1}

def H2 : Prop :=
  ¬ ∃ (M : Model) (e : Equiv.Perm (Fin 6)), Valid M ∧
    (∀ p : Fin 19, (A M (.inl p)).card ≤ 2) ∧ Graph M e ∧ Case M e ∅

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro hpair hempty
  rintro ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, bound, e, graph⟩
  have valid : Valid M := ⟨rows, cols, meets, joins, five, three, one, inside, outside⟩
  change Graph M e at graph
  obtain ⟨p, hp⟩ := mask_exists graph (by decide : 12 ∈ pattern)
  obtain ⟨q, hq⟩ := mask_exists graph (by decide : 48 ∈ pattern)
  have left : support M e p = {2, 3} := support_eq hp
  have right : support M e q = {4, 5} := support_eq hq
  have ne : p ≠ q := by
    intro eq
    subst q
    exact (by decide : ({2, 3} : Finset (Fin 6)) ≠ {4, 5}) (left.symm.trans right)
  obtain ⟨r, _, _, hrp, hrq, triple⟩ := triangle (D := support M e) M valid e (fun _ => rfl) p q ne (by
    rw [left, right]
    decide)
  have restrict : ∀ S : Finset (Fin 6), Disjoint S {2, 3} → Disjoint S {4, 5} →
      S = {0, 1} ∨ S = ∅ ∨ S = {0} ∨ S = {1} := by decide
  rcases restrict _ (left ▸ hrp) (right ▸ hrq) with pair | empty | single0 | single1
  · exact hpair ⟨M, e, valid, bound, graph, p, q, r, left, right, pair, triple⟩
  · exact hempty ⟨M, e, valid, bound, graph, p, q, r, left, right, empty, triple⟩
  · exact saturated valid graph 0 (by decide) (by decide) (by decide) r single0
  · exact saturated valid graph 1 (by decide) (by decide) (by decide) r single1

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
