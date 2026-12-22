import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R2

/-!
Classify the five triples through point 0, using the fixed triples through point 9
to eliminate incompatible pairs. Relabel equal columns 16 and 17 and, where allowed, exchange five-secants 2 and 3
to retain one representative per orbit.
-/
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R2_H4_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1],[0,2],[1,2],[0,3],[1,3],[0,4],[2,4],[3,4],
     [1,5],[2,3,5],[4,5],[0],[1],[2],[3],[4],[5],[5],[]] :
    List (List (Fin 6)))[p.val]!).toFinset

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

private def Join (M : Model) (x y : Fin 92) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, L M c (.inr x) = true ∧ L M c (.inr y) = true ∧ L M c (.inl p) = true

private def Exterior (M : Model) (x y : Fin 92) : Prop :=
  A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 4}

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma mem_B {M : Model} {p : Points} {b : Fin 37} :
    b ∈ B M p ↔ T M b p = true := by simp [B]

private lemma triangle (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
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
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private def Match1 (M : Model) : Prop :=
  Triple M 9 0 15 ∧ Triple M 9 5 12 ∧ Triple M 9 11 18

private def Match2 (M : Model) : Prop :=
  Triple M 9 0 15 ∧ Triple M 9 5 18 ∧ Triple M 9 11 12

private lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y,yes,only⟩ := h
  refine ⟨e.symm y,?_ ,?_⟩
  · simpa only [Equiv.apply_symm_apply] using yes
  · intro x hx
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using only (e x) hx

private def reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M ((Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))) l)
    ((Equiv.sumCongr t (Equiv.refl (Fin 92))) p)

private lemma valid_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (v : Valid M) : Valid (reindex e t M) := by
  rcases v with ⟨rowSizes, colSizes, rowPairs, colPairs, aSizes, bSizes, cSizes, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))
  let c := Equiv.sumCongr t (Equiv.refl (Fin 92))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rowSizes (r l))
  · intro p
    exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (colSizes (c p))
  · intro l m ne
    exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
  · intro p q ne
    exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
  · intro a
    exact (card_filter_relabel t (fun p => M (.inl (e a)) (.inl p) = true)).trans (aSizes (e a))
  · intro b
    exact (card_filter_relabel t (fun p => M (.inr (.inl b)) (.inl p) = true)).trans (bSizes b)
  · intro d
    exact (card_filter_relabel t (fun p => M (.inr (.inr d)) (.inl p) = true)).trans (cSizes d)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inl (t p)) = true).card = 9
    rw [card_filter_relabel e (fun a => M (.inl a) (.inl (t p)) = true)]
    exact inside (t p)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inr p) = true).card = 4
    rw [card_filter_relabel e (fun a => M (.inl a) (.inr p) = true)]
    exact outside p

private lemma fixed_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (fixed : ∀ p, A M (.inl p) = D p)
    (automorphism : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) :
    ∀ p, A (reindex e t M) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl (e a)) (.inl (t p)) = true ↔ a ∈ D p
  rw [← mem_A, fixed]
  exact (automorphism p a).symm

private def e23 : Equiv.Perm (Fin 6) := Equiv.swap 2 3
private def t23 : Equiv.Perm (Fin 19) :=
  Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 6 7 * Equiv.swap 13 14

private lemma exterior_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (x y : Fin 92) (ext : Exterior M x y)
    (preserve : ∀ a, (e a ∈ ({0,5} : Finset (Fin 6)) ↔ a ∈ ({0,5} : Finset (Fin 6))) ∧
      (e a ∈ ({1,4} : Finset (Fin 6)) ↔ a ∈ ({1,4} : Finset (Fin 6)))) :
    Exterior (reindex e t M) x y := by
  constructor
  · ext a
    rw [mem_A]
    change M (.inl (e a)) (.inr x) = true ↔ a ∈ ({0,5} : Finset (Fin 6))
    rw [← mem_A, ext.1]
    exact (preserve a).1
  · ext a
    rw [mem_A]
    change M (.inl (e a)) (.inr y) = true ↔ a ∈ ({1,4} : Finset (Fin 6))
    rw [← mem_A, ext.2]
    exact (preserve a).2

private def Base (M : Model) (x y : Fin 92) : Prop :=
  Valid M ∧ (∀ p, A M (.inl p) = D p) ∧ Exterior M x y

private lemma clash {M : Model} (v : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s)
    (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (one : Triple M p q r) (two : Triple M p q s) : False := by
  obtain ⟨b, bp, bq, br⟩ := one
  obtain ⟨c, cp, cq, cs⟩ := two
  obtain ⟨_, _, u⟩ := v.2.2.2.1 (.inl p) (.inl q) (fun h => pq (Sum.inl.inj h))
  have eq : b = c := Sum.inl.inj (Sum.inr.inj
    ((u (.inr (.inl b)) ⟨bp,bq⟩).trans (u (.inr (.inl c)) ⟨cp,cq⟩).symm))
  subst c
  let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
  have incl : ({p,q,r,s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [S, *]
  have bound := card_le_card incl
  have size : S.card = 3 := v.2.2.2.2.2.1 b
  simp [pq,pr,ps,qr,qs,rs,size] at bound

private lemma swap12 {M : Model} {p q r : Fin 19} :
    Triple M p q r → Triple M q p r := by
  rintro ⟨b,hp,hq,hr⟩
  exact ⟨b,hq,hp,hr⟩

private lemma swap23 {M : Model} {p q r : Fin 19} :
    Triple M p q r → Triple M p r q := by
  rintro ⟨b,hp,hq,hr⟩
  exact ⟨b,hp,hr,hq⟩

private abbrev t16 : Equiv.Perm (Fin 19) := Equiv.swap 16 17

private lemma choices6 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p) :
    Triple M 0 6 14 ∨ Triple M 0 6 16 ∨ Triple M 0 6 17 ∨ Triple M 0 6 18 := by
  obtain ⟨q, q0, qp, d0, dp, b, h0, hp, hq⟩ := triangle M v cols 0 6 (by decide) (by decide)
  have cases : ∀ q : Fin 19, q ≠ 0 → q ≠ 6 → Disjoint (D q) (D 0) →
      Disjoint (D q) (D 6) → q = 14 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by
    intro q
    fin_cases q <;> decide
  rcases cases q q0 qp d0 dp with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,h0,hp,hq⟩
  · exact Or.inr (Or.inl ⟨b,h0,hp,hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨b,h0,hp,hq⟩)))

private lemma choices7 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p) :
    Triple M 0 7 13 ∨ Triple M 0 7 16 ∨ Triple M 0 7 17 ∨ Triple M 0 7 18 := by
  obtain ⟨q, q0, qp, d0, dp, b, h0, hp, hq⟩ := triangle M v cols 0 7 (by decide) (by decide)
  have cases : ∀ q : Fin 19, q ≠ 0 → q ≠ 7 → Disjoint (D q) (D 0) →
      Disjoint (D q) (D 7) → q = 13 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by
    intro q
    fin_cases q <;> decide
  rcases cases q q0 qp d0 dp with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,h0,hp,hq⟩
  · exact Or.inr (Or.inl ⟨b,h0,hp,hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))
  · exact Or.inr (Or.inr (Or.inr (⟨b,h0,hp,hq⟩)))

private lemma choices10 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p) :
    Triple M 0 10 13 ∨ Triple M 0 10 14 ∨ Triple M 0 10 18 := by
  obtain ⟨q, q0, qp, d0, dp, b, h0, hp, hq⟩ := triangle M v cols 0 10 (by decide) (by decide)
  have cases : ∀ q : Fin 19, q ≠ 0 → q ≠ 10 → Disjoint (D q) (D 0) →
      Disjoint (D q) (D 10) → q = 13 ∨ q = 14 ∨ q = 18 := by
    intro q
    fin_cases q <;> decide
  rcases cases q q0 qp d0 dp with rfl | rfl | rfl
  · exact Or.inl ⟨b,h0,hp,hq⟩
  · exact Or.inr (Or.inl ⟨b,h0,hp,hq⟩)
  · exact Or.inr (Or.inr (⟨b,h0,hp,hq⟩))

private lemma choices13 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p) :
    Triple M 0 13 7 ∨ Triple M 0 13 10 ∨ Triple M 0 13 14 ∨ Triple M 0 13 15 ∨ Triple M 0 13 16 ∨ Triple M 0 13 17 ∨ Triple M 0 13 18 := by
  obtain ⟨q, q0, qp, d0, dp, b, h0, hp, hq⟩ := triangle M v cols 0 13 (by decide) (by decide)
  have cases : ∀ q : Fin 19, q ≠ 0 → q ≠ 13 → Disjoint (D q) (D 0) →
      Disjoint (D q) (D 13) → q = 7 ∨ q = 10 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by
    intro q
    fin_cases q <;> decide
  rcases cases q q0 qp d0 dp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,h0,hp,hq⟩
  · exact Or.inr (Or.inl ⟨b,h0,hp,hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b,h0,hp,hq⟩))))))

private lemma choices14 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p) :
    Triple M 0 14 6 ∨ Triple M 0 14 10 ∨ Triple M 0 14 13 ∨ Triple M 0 14 15 ∨ Triple M 0 14 16 ∨ Triple M 0 14 17 ∨ Triple M 0 14 18 := by
  obtain ⟨q, q0, qp, d0, dp, b, h0, hp, hq⟩ := triangle M v cols 0 14 (by decide) (by decide)
  have cases : ∀ q : Fin 19, q ≠ 0 → q ≠ 14 → Disjoint (D q) (D 0) →
      Disjoint (D q) (D 14) → q = 6 ∨ q = 10 ∨ q = 13 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by
    intro q
    fin_cases q <;> decide
  rcases cases q q0 qp d0 dp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,h0,hp,hq⟩
  · exact Or.inr (Or.inl ⟨b,h0,hp,hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b,h0,hp,hq⟩))))))

private lemma choices16 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p) :
    Triple M 0 16 6 ∨ Triple M 0 16 7 ∨ Triple M 0 16 13 ∨ Triple M 0 16 14 ∨ Triple M 0 16 15 ∨ Triple M 0 16 18 := by
  obtain ⟨q, q0, qp, d0, dp, b, h0, hp, hq⟩ := triangle M v cols 0 16 (by decide) (by decide)
  have cases : ∀ q : Fin 19, q ≠ 0 → q ≠ 16 → Disjoint (D q) (D 0) →
      Disjoint (D q) (D 16) → q = 6 ∨ q = 7 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 18 := by
    intro q
    fin_cases q <;> decide
  rcases cases q q0 qp d0 dp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,h0,hp,hq⟩
  · exact Or.inr (Or.inl ⟨b,h0,hp,hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b,h0,hp,hq⟩)))))

private lemma choices17 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p) :
    Triple M 0 17 6 ∨ Triple M 0 17 7 ∨ Triple M 0 17 13 ∨ Triple M 0 17 14 ∨ Triple M 0 17 15 ∨ Triple M 0 17 18 := by
  obtain ⟨q, q0, qp, d0, dp, b, h0, hp, hq⟩ := triangle M v cols 0 17 (by decide) (by decide)
  have cases : ∀ q : Fin 19, q ≠ 0 → q ≠ 17 → Disjoint (D q) (D 0) →
      Disjoint (D q) (D 17) → q = 6 ∨ q = 7 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 18 := by
    intro q
    fin_cases q <;> decide
  rcases cases q q0 qp d0 dp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,h0,hp,hq⟩
  · exact Or.inr (Or.inl ⟨b,h0,hp,hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b,h0,hp,hq⟩)))))

private lemma choices18 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p) :
    Triple M 0 18 6 ∨ Triple M 0 18 7 ∨ Triple M 0 18 9 ∨ Triple M 0 18 10 ∨ Triple M 0 18 13 ∨ Triple M 0 18 14 ∨ Triple M 0 18 15 ∨ Triple M 0 18 16 ∨ Triple M 0 18 17 := by
  obtain ⟨q, q0, qp, d0, dp, b, h0, hp, hq⟩ := triangle M v cols 0 18 (by decide) (by decide)
  have cases : ∀ q : Fin 19, q ≠ 0 → q ≠ 18 → Disjoint (D q) (D 0) →
      Disjoint (D q) (D 18) → q = 6 ∨ q = 7 ∨ q = 9 ∨ q = 10 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 := by
    intro q
    fin_cases q <;> decide
  rcases cases q q0 qp d0 dp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨b,h0,hp,hq⟩
  · exact Or.inr (Or.inl ⟨b,h0,hp,hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h0,hp,hq⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨b,h0,hp,hq⟩))))))))

private def Pattern1 (M : Model) : Prop :=
  (Triple M 0 6 14 ∧ Triple M 0 7 16 ∧ Triple M 0 10 13 ∧ Triple M 0 17 18) ∨
  (Triple M 0 6 14 ∧ Triple M 0 7 16 ∧ Triple M 0 10 18 ∧ Triple M 0 13 17)

private def Pattern2 (M : Model) : Prop :=
  (Triple M 0 6 16 ∧ Triple M 0 7 17 ∧ Triple M 0 10 13 ∧ Triple M 0 14 18) ∨
  (Triple M 0 6 16 ∧ Triple M 0 7 17 ∧ Triple M 0 10 18 ∧ Triple M 0 13 14) ∨
  (Triple M 0 6 16 ∧ Triple M 0 7 18 ∧ Triple M 0 10 13 ∧ Triple M 0 14 17) ∨
  (Triple M 0 6 16 ∧ Triple M 0 7 18 ∧ Triple M 0 10 14 ∧ Triple M 0 13 17)

def H1 : Prop := ∀ (M : Model) (x y : Fin 92),
  Base M x y → Join M x y 18 → Match2 M → Pattern1 M → False

def H2 : Prop := ∀ (M : Model) (x y : Fin 92),
  Base M x y → Join M x y 18 → Match2 M → Pattern2 M → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R2.H4 := by
  intro h1 h2 M x y base j m
  have v := base.1
  have cols := base.2.1
  let Mswap := reindex (Equiv.refl _) t16 M
  have bswap : Base Mswap x y :=
    ⟨valid_reindex (Equiv.refl _) t16 M v, fixed_reindex (Equiv.refl _) t16 M cols (by decide),
      exterior_reindex (Equiv.refl _) t16 M x y base.2.2 (by decide)⟩
  have jswap : Join Mswap x y 18 := j
  have mswap : Match2 Mswap := m
  let Mflip := reindex e23 t23 M
  have bflip : Base Mflip x y :=
    ⟨valid_reindex e23 t23 M v, fixed_reindex e23 t23 M cols (by decide),
      exterior_reindex e23 t23 M x y base.2.2 (by decide)⟩
  have jflip : Join Mflip x y 18 := j
  have mflip : Match2 Mflip := m
  let Mboth := reindex e23 (t23 * t16) M
  have bboth : Base Mboth x y :=
    ⟨valid_reindex e23 (t23 * t16) M v, fixed_reindex e23 (t23 * t16) M cols (by decide),
      exterior_reindex e23 (t23 * t16) M x y base.2.2 (by decide)⟩
  have jboth : Join Mboth x y 18 := j
  have mboth : Match2 Mboth := m
  rcases choices10 v cols with t10_13 | t10_14 | t10_18
  · rcases choices7 v cols with t7_13 | t7_16 | t7_17 | t7_18
    · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t7_13) (swap23 t10_13)
    · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
      · rcases choices18 v cols with t18_6 | t18_7 | t18_9 | t18_10 | t18_13 | t18_14 | t18_15 | t18_16 | t18_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_6) (swap23 t17_6)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_7) t7_16
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_9) (swap12 m.1)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_10) t10_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_13) (swap23 t10_13)
        · exact h2 Mswap x y bswap jswap mswap (Or.inl ⟨(swap23 t17_6), t7_16, t10_13, (swap23 t18_14)⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_16) (swap23 t7_16)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_17) t17_6
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_7) t7_16
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_13) (swap23 t10_13)
      · rcases choices18 v cols with t18_6 | t18_7 | t18_9 | t18_10 | t18_13 | t18_14 | t18_15 | t18_16 | t18_17
        · exact h2 Mflip x y bflip jflip mflip (Or.inr (Or.inr (Or.inr (⟨t7_16, (swap23 t18_6), t10_13, (swap23 t17_14)⟩))))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_7) t7_16
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_9) (swap12 m.1)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_10) t10_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_13) (swap23 t10_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_14) (swap23 t17_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_16) (swap23 t7_16)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_17) t17_14
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
      · rcases choices6 v cols with t6_14 | t6_16 | t6_17 | t6_18
        · exact h1 M x y base j m (Or.inl ⟨t6_14, t7_16, t10_13, t17_18⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t6_16) (swap23 t7_16)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t6_17) t17_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t6_18) (swap23 t17_18)
    · rcases choices16 v cols with t16_6 | t16_7 | t16_13 | t16_14 | t16_15 | t16_18
      · rcases choices18 v cols with t18_6 | t18_7 | t18_9 | t18_10 | t18_13 | t18_14 | t18_15 | t18_16 | t18_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_6) (swap23 t16_6)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_7) t7_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_9) (swap12 m.1)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_10) t10_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_13) (swap23 t10_13)
        · exact h2 M x y base j m (Or.inl ⟨(swap23 t16_6), t7_17, t10_13, (swap23 t18_14)⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_16) t16_6
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_17) (swap23 t7_17)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_7) t7_17
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_13) (swap23 t10_13)
      · rcases choices18 v cols with t18_6 | t18_7 | t18_9 | t18_10 | t18_13 | t18_14 | t18_15 | t18_16 | t18_17
        · exact h2 Mboth x y bboth jboth mboth (Or.inr (Or.inr (Or.inr (⟨t7_17, (swap23 t18_6), t10_13, (swap23 t16_14)⟩))))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_7) t7_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_9) (swap12 m.1)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_10) t10_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_13) (swap23 t10_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_14) (swap23 t16_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_16) t16_14
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_17) (swap23 t7_17)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_15) (swap23 (swap12 m.1))
      · rcases choices6 v cols with t6_14 | t6_16 | t6_17 | t6_18
        · exact h1 Mswap x y bswap jswap mswap (Or.inl ⟨t6_14, t7_17, t10_13, t16_18⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t6_16) t16_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t6_17) (swap23 t7_17)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t6_18) (swap23 t16_18)
    · rcases choices16 v cols with t16_6 | t16_7 | t16_13 | t16_14 | t16_15 | t16_18
      · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_6) (swap23 t16_6)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_7) t7_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_13) (swap23 t10_13)
        · exact h2 M x y base j m (Or.inr (Or.inr (Or.inl ⟨(swap23 t16_6), t7_18, t10_13, (swap23 t17_14)⟩)))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_18) (swap23 t7_18)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_7) t7_18
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_13) (swap23 t10_13)
      · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
        · exact h2 Mswap x y bswap jswap mswap (Or.inr (Or.inr (Or.inl ⟨(swap23 t17_6), t7_18, t10_13, (swap23 t16_14)⟩)))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_7) t7_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_13) (swap23 t10_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_14) (swap23 t16_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_18) (swap23 t7_18)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_15) (swap23 (swap12 m.1))
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_18) (swap23 t7_18)
  · rcases choices6 v cols with t6_14 | t6_16 | t6_17 | t6_18
    · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t6_14) (swap23 t10_14)
    · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_6) t6_16
      · rcases choices18 v cols with t18_6 | t18_7 | t18_9 | t18_10 | t18_13 | t18_14 | t18_15 | t18_16 | t18_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_6) t6_16
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_7) (swap23 t17_7)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_9) (swap12 m.1)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_10) t10_14
        · exact h2 Mboth x y bboth jboth mboth (Or.inl ⟨(swap23 t17_7), t6_16, t10_14, (swap23 t18_13)⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_14) (swap23 t10_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_16) (swap23 t6_16)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_17) t17_7
      · rcases choices18 v cols with t18_6 | t18_7 | t18_9 | t18_10 | t18_13 | t18_14 | t18_15 | t18_16 | t18_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_6) t6_16
        · exact h2 M x y base j m (Or.inr (Or.inr (Or.inr (⟨t6_16, (swap23 t18_7), t10_14, (swap23 t17_13)⟩))))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_9) (swap12 m.1)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_10) t10_14
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_13) (swap23 t17_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_14) (swap23 t10_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_16) (swap23 t6_16)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_17) t17_13
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_14) (swap23 t10_14)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
      · rcases choices13 v cols with t13_7 | t13_10 | t13_14 | t13_15 | t13_16 | t13_17 | t13_18
        · exact h1 Mflip x y bflip jflip mflip (Or.inl ⟨(swap23 t13_7), t6_16, t10_14, t17_18⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_10) t10_14
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_14) (swap23 t10_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_16) (swap23 t6_16)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_17) t17_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_18) (swap23 t17_18)
    · rcases choices16 v cols with t16_6 | t16_7 | t16_13 | t16_14 | t16_15 | t16_18
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_6) t6_17
      · rcases choices18 v cols with t18_6 | t18_7 | t18_9 | t18_10 | t18_13 | t18_14 | t18_15 | t18_16 | t18_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_6) t6_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_7) (swap23 t16_7)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_9) (swap12 m.1)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_10) t10_14
        · exact h2 Mflip x y bflip jflip mflip (Or.inl ⟨(swap23 t16_7), t6_17, t10_14, (swap23 t18_13)⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_14) (swap23 t10_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_16) t16_7
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_17) (swap23 t6_17)
      · rcases choices18 v cols with t18_6 | t18_7 | t18_9 | t18_10 | t18_13 | t18_14 | t18_15 | t18_16 | t18_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_6) t6_17
        · exact h2 Mswap x y bswap jswap mswap (Or.inr (Or.inr (Or.inr (⟨t6_17, (swap23 t18_7), t10_14, (swap23 t16_13)⟩))))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_9) (swap12 m.1)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_10) t10_14
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_13) (swap23 t16_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_14) (swap23 t10_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_16) t16_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t18_17) (swap23 t6_17)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_14) (swap23 t10_14)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_15) (swap23 (swap12 m.1))
      · rcases choices13 v cols with t13_7 | t13_10 | t13_14 | t13_15 | t13_16 | t13_17 | t13_18
        · exact h1 Mboth x y bboth jboth mboth (Or.inl ⟨(swap23 t13_7), t6_17, t10_14, t16_18⟩)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_10) t10_14
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_14) (swap23 t10_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_16) t16_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_17) (swap23 t6_17)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_18) (swap23 t16_18)
    · rcases choices16 v cols with t16_6 | t16_7 | t16_13 | t16_14 | t16_15 | t16_18
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_6) t6_18
      · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_6) t6_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_7) (swap23 t16_7)
        · exact h2 Mflip x y bflip jflip mflip (Or.inr (Or.inr (Or.inl ⟨(swap23 t16_7), t6_18, t10_14, (swap23 t17_13)⟩)))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_14) (swap23 t10_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_18) (swap23 t6_18)
      · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_6) t6_18
        · exact h2 Mboth x y bboth jboth mboth (Or.inr (Or.inr (Or.inl ⟨(swap23 t17_7), t6_18, t10_14, (swap23 t16_13)⟩)))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_13) (swap23 t16_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_14) (swap23 t10_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_18) (swap23 t6_18)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_14) (swap23 t10_14)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_15) (swap23 (swap12 m.1))
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_18) (swap23 t6_18)
  · rcases choices6 v cols with t6_14 | t6_16 | t6_17 | t6_18
    · rcases choices16 v cols with t16_6 | t16_7 | t16_13 | t16_14 | t16_15 | t16_18
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_6) t6_14
      · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_6) t6_14
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_7) (swap23 t16_7)
        · exact h1 M x y base j m (Or.inr (⟨t6_14, (swap23 t16_7), t10_18, (swap23 t17_13)⟩))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_14) (swap23 t6_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_18) (swap23 t10_18)
      · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_6) t6_14
        · exact h1 Mswap x y bswap jswap mswap (Or.inr (⟨t6_14, (swap23 t17_7), t10_18, (swap23 t16_13)⟩))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_13) (swap23 t16_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_14) (swap23 t6_14)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_18) (swap23 t10_18)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_14) (swap23 t6_14)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_15) (swap23 (swap12 m.1))
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_18) (swap23 t10_18)
    · rcases choices14 v cols with t14_6 | t14_10 | t14_13 | t14_15 | t14_16 | t14_17 | t14_18
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_6) t6_16
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_10) t10_18
      · rcases choices17 v cols with t17_6 | t17_7 | t17_13 | t17_14 | t17_15 | t17_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_6) t6_16
        · exact h2 M x y base j m (Or.inr (Or.inl ⟨t6_16, (swap23 t17_7), t10_18, (swap23 t14_13)⟩))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_13) (swap23 t14_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_14) t14_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t17_18) (swap23 t10_18)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_15) (swap23 (swap12 m.1))
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_16) (swap23 t6_16)
      · rcases choices13 v cols with t13_7 | t13_10 | t13_14 | t13_15 | t13_16 | t13_17 | t13_18
        · exact h1 Mflip x y bflip jflip mflip (Or.inr (⟨(swap23 t13_7), t6_16, t10_18, t14_17⟩))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_10) t10_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_14) t14_17
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_16) (swap23 t6_16)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_17) (swap23 t14_17)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_18) (swap23 t10_18)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_18) (swap23 t10_18)
    · rcases choices14 v cols with t14_6 | t14_10 | t14_13 | t14_15 | t14_16 | t14_17 | t14_18
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_6) t6_17
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_10) t10_18
      · rcases choices16 v cols with t16_6 | t16_7 | t16_13 | t16_14 | t16_15 | t16_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_6) t6_17
        · exact h2 Mswap x y bswap jswap mswap (Or.inr (Or.inl ⟨t6_17, (swap23 t16_7), t10_18, (swap23 t14_13)⟩))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_13) (swap23 t14_13)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_14) t14_13
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t16_18) (swap23 t10_18)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_15) (swap23 (swap12 m.1))
      · rcases choices13 v cols with t13_7 | t13_10 | t13_14 | t13_15 | t13_16 | t13_17 | t13_18
        · exact h1 Mboth x y bboth jboth mboth (Or.inr (⟨(swap23 t13_7), t6_17, t10_18, t14_16⟩))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_10) t10_18
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_14) t14_16
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_15) (swap23 (swap12 m.1))
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_16) (swap23 t14_16)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_17) (swap23 t6_17)
        · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t13_18) (swap23 t10_18)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_17) (swap23 t6_17)
      · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t14_18) (swap23 t10_18)
    · exact clash v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (swap23 t6_18) (swap23 t10_18)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R2_H4_R1
