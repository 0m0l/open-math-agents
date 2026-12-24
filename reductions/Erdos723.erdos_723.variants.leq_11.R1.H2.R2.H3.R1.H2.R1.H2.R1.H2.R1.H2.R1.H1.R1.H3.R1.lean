import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Normalize the matching at the column double point q13 under the involution
swapping rows 2 and 3 together with columns {0, 1} and {2, 3}, reducing the 9
derangements to 6 orbits grouped into 4 hypotheses. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open Finset

private abbrev F := Fin 4
private abbrev L := F ⊕ F
private abbrev Q := {e : F × F // e.1 < e.2}
private abbrev P := ((F × F) ⊕ (Unit ⊕ (Q ⊕ ((F × Fin 6) ⊕ (F × F))))) ⊕ Fin 48
private abbrev Line := L ⊕ Fin 72
private abbrev Inc := Line → P → Bool

private def g (a b : F) : P := .inl (.inl (a, b))
private def quad : P := .inl (.inr (.inl ()))
private def q (e : Q) : P := .inl (.inr (.inr (.inl e)))
private def q01 : P := q ⟨(0, 1), by decide⟩
private def q13 : P := q ⟨(1, 3), by decide⟩
private def q23 : P := q ⟨(2, 3), by decide⟩
private def rv (b : F) (i : Fin 6) : P := .inl (.inr (.inr (.inr (.inl (b, i)))))
private def cv (b : F) (i : F) : P := .inl (.inr (.inr (.inr (.inr (b, i)))))
private def r (a : F) : Line := .inl (.inl a)
private def c (a : F) : Line := .inl (.inr a)
private def m (i : Fin 72) : Line := .inr i
private def first (a : F) : Fin 72 := ⟨a.val, by omega⟩

private def U : Finset P := univ.filter fun p => ∃ a b : F, p = g a b
private def A (M : Inc) (p : P) := (univ.filter fun l : L => M (.inl l) p = true).card
private def B (M : Inc) (p : P) := (univ.filter fun l : Fin 72 => M (m l) p = true).card

private def Counterexample (M : Inc) (extra : Inc → Prop) : Prop :=
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ b : Fin 72, (U.filter fun p => M (m b) p = true).card = 2) ∧
    (∀ p ∈ U, A M p = 2 ∧ B M p = 9) ∧
    (∀ p ∉ U, 2 * A M p + B M p = 8) ∧
    (∀ l k, l ≠ k → ∃! p, M l p = true ∧ M k p = true) ∧
    (∀ p t, p ≠ t → ∀ l k, M l p = true → M l t = true → M k p = true → M k t = true → l = k) ∧
    (∀ a b j, M (r a) (g b j) = decide (a = b)) ∧
    (∀ a b j, M (c a) (g j b) = decide (a = b)) ∧
    (∀ a, M (r a) quad = true ∧ M (c a) quad = false) ∧
    (∀ a (e : Q), M (r a) (q e) = false ∧
      M (c a) (q e) = decide (a = e.1.1 ∨ a = e.1.2)) ∧
    (∀ a b i, M (r a) (rv b i) = decide (a = b) ∧ M (c a) (rv b i) = false) ∧
    (∀ a b i, M (r a) (cv b i) = false ∧ M (c a) (cv b i) = decide (a = b)) ∧
    (∀ a i, M (.inl a) (.inr i) = false) ∧ extra M

private def Claim (extra : Inc → Prop) : Prop :=
  ¬ ∃ M : Inc, Counterexample M extra

private def Anchor (seed : F → F) (M : Inc) : Prop :=
  ∀ a, M (m (first a)) q23 = true ∧
    M (m (first a)) (g a 0) = true ∧ M (m (first a)) (g (seed a) 1) = true

private def Opposite (perm : F → F) (M : Inc) : Prop :=
  ∀ a, ∃ b : Fin 72, M (m b) q01 = true ∧
    M (m b) (g a 2) = true ∧ M (m b) (g (perm a) 3) = true

private def Diag13 (perm : F → F) (M : Inc) : Prop :=
  ∀ a, ∃ b : Fin 72, M (m b) q13 = true ∧
    M (m b) (g a 0) = true ∧ M (m b) (g (perm a) 2) = true

private def cycle (a : F) : F := a + 1
private def opp3 : F → F := ![1, 3, 0, 2]

private theorem match_q13 {M : Inc}
    (sec : ∀ b : Fin 72, (U.filter fun p => M (m b) p = true).card = 2)
    (outside : ∀ p ∉ U, 2 * A M p + B M p = 8)
    (pairs : ∀ l k, l ≠ k → ∃! p, M l p = true ∧ M k p = true)
    (rows : ∀ a b j, M (r a) (g b j) = decide (a = b))
    (cols : ∀ a b j, M (c a) (g j b) = decide (a = b))
    (atQ : ∀ a (e : Q), M (r a) (q e) = false ∧
      M (c a) (q e) = decide (a = e.1.1 ∨ a = e.1.2)) :
    ∃ π : Equiv.Perm F, (∀ a, π a ≠ a) ∧ Diag13 π M := by
  classical
  have unique {l k : Line} (ne : l ≠ k) {p t : P}
      (hlp : M l p = true) (hkp : M k p = true)
      (hlt : M l t = true) (hkt : M k t = true) : p = t :=
    (pairs l k ne).unique ⟨hlp, hkp⟩ ⟨hlt, hkt⟩
  have ng (a b : F) : g a b ≠ q13 := by simp [g, q13, q]
  have hU : q13 ∉ U := by simp [U, ng, Ne.symm]
  have support : (univ.filter fun l : L => M (.inl l) q13 = true) =
      {Sum.inr 1, Sum.inr 3} := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    cases l with
    | inl a =>
      have h : M (r a) q13 = false := (atQ a ⟨(1, 3), by decide⟩).1
      change M (r a) q13 = true ↔ _
      simp [h]
    | inr a =>
      have h : M (c a) q13 = decide (a = 1 ∨ a = 3) := (atQ a ⟨(1, 3), by decide⟩).2
      change M (c a) q13 = true ↔ _
      simp [h]
  have hA : A M q13 = 2 := by rw [A, support, card_pair (by decide)]
  let S := univ.filter fun b : Fin 72 => M (m b) q13 = true
  have hS : S.card = 4 := by
    have h := outside q13 hU
    change 2 * A M q13 + S.card = 8 at h
    omega
  have at13 (b : ↥S) : M (m b.1) q13 = true := (mem_filter.mp b.2).2
  have endpointCol (b : ↥S) {a j : F} (on : M (m b.1) (g a j) = true) : j = 0 ∨ j = 2 := by
    have no13 (k : F) (hk : k = 1 ∨ k = 3) (eq : j = k) : False := by
      subst j
      exact ng a k (unique (by simp [c, m]) (by simp [cols]) on
        ((atQ k ⟨(1, 3), by decide⟩).2.trans (by simp [hk])) (at13 b))
    have key : ∀ j : F, (j = 1 ∨ j = 3) ∨ (j = 0 ∨ j = 2) := by decide
    rcases key j with bad | good
    · exact (no13 j bad rfl).elim
    · exact good
  have endpoints (b : ↥S) : ∃ a d : F, a ≠ d ∧
      M (m b.1) (g a 0) = true ∧ M (m b.1) (g d 2) = true := by
    obtain ⟨x, y, ne, hxy⟩ := card_eq_two.mp (sec b.1)
    have hx : x ∈ U.filter (fun p => M (m b.1) p = true) := by rw [hxy]; simp
    have hy : y ∈ U.filter (fun p => M (m b.1) p = true) := by rw [hxy]; simp
    obtain ⟨hxU, hax⟩ := mem_filter.mp hx
    obtain ⟨hyU, hdy⟩ := mem_filter.mp hy
    obtain ⟨a, j, rfl⟩ := (mem_filter.mp hxU).2
    obtain ⟨d, k, rfl⟩ := (mem_filter.mp hyU).2
    have hneRow : a ≠ d := by
      rintro rfl
      exact ne (unique (l := r a) (by simp [r, m]) (by simp [rows]) hax (by simp [rows]) hdy)
    have hneCol : j ≠ k := by
      rintro rfl
      exact ne (unique (l := c j) (by simp [c, m]) (by simp [cols]) hax (by simp [cols]) hdy)
    rcases endpointCol b hax with rfl | rfl <;> rcases endpointCol b hdy with rfl | rfl
    · exact (hneCol rfl).elim
    · exact ⟨a, d, hneRow, hax, hdy⟩
    · exact ⟨d, a, hneRow.symm, hdy, hax⟩
    · exact (hneCol rfl).elim
  choose left right ends using endpoints
  have inject (f : ↥S → F) (j : F) (on : ∀ b, M (m b.1) (g (f b) j) = true) :
      Function.Injective f := by
    intro b d eq
    apply Subtype.ext
    by_contra ne
    exact ng (f b) j (unique (fun h => ne (Sum.inr.inj h))
      (on b) (by rw [eq]; exact on d) (at13 b) (at13 d))
  have cardS : Fintype.card ↥S = Fintype.card F := by rw [Fintype.card_coe, hS, Fintype.card_fin]
  let eL := Equiv.ofBijective left ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject left 0 (fun b => (ends b).2.1), cardS⟩)
  let eR := Equiv.ofBijective right ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject right 2 (fun b => (ends b).2.2), cardS⟩)
  refine ⟨eL.symm.trans eR, ?_, ?_⟩
  · intro a h
    exact (ends (eL.symm a)).1 ((eL.apply_symm_apply a).trans h.symm)
  · intro a
    let b := eL.symm a
    exact ⟨b.1, at13 b, (eL.apply_symm_apply a) ▸ (ends b).2.1, (ends b).2.2⟩

private def colEquiv (flip : Bool) : Equiv.Perm F :=
  if flip then (Equiv.swap 0 2).trans (Equiv.swap 1 3) else Equiv.refl F

private def qEquiv (flip : Bool) : Equiv.Perm Q :=
  if flip then
    (Equiv.swap ⟨(0, 1), by decide⟩ ⟨(2, 3), by decide⟩).trans
      (Equiv.swap ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩)
  else Equiv.refl Q

private theorem col_at_q : ∀ (flip : Bool) (a : F) (e : Q),
    (colEquiv flip a = (qEquiv flip e).1.1 ∨ colEquiv flip a = (qEquiv flip e).1.2) ↔
      (a = e.1.1 ∨ a = e.1.2) := by decide

private theorem col_values : ∀ flip : Bool,
    colEquiv flip 0 = (if flip then 2 else 0) ∧
    colEquiv flip 1 = (if flip then 3 else 1) ∧
    colEquiv flip 2 = (if flip then 0 else 2) ∧
    colEquiv flip 3 = (if flip then 1 else 3) := by decide

private theorem q_values : ∀ flip : Bool,
    qEquiv flip ⟨(0, 1), by decide⟩ = (if flip then ⟨(2, 3), by decide⟩ else ⟨(0, 1), by decide⟩) ∧
    qEquiv flip ⟨(2, 3), by decide⟩ = (if flip then ⟨(0, 1), by decide⟩ else ⟨(2, 3), by decide⟩) ∧
    qEquiv flip ⟨(1, 3), by decide⟩ = ⟨(1, 3), by decide⟩ := by decide

private def lightShift (ρ : Equiv.Perm F) : Equiv.Perm (Fin 72) :=
  ((finSumFinEquiv (m := 4) (n := 68)).symm.trans
    (Equiv.sumCongr ρ (Equiv.refl (Fin 68)))).trans finSumFinEquiv

private theorem lightShift_first (ρ : Equiv.Perm F) (a : F) :
    lightShift ρ (first a) = first (ρ a) := by
  have h (x : F) : finSumFinEquiv (n := 68) (Sum.inl x) = first x := rfl
  rw [← h a, ← h (ρ a)]
  simp [lightShift]

private def swapFour (f : F → Fin 72) : Equiv.Perm (Fin 72) :=
  (Equiv.swap (first 0) (f 0)).trans
    ((Equiv.swap (first 1) (f 1)).trans
      ((Equiv.swap (first 2) (f 2)).trans (Equiv.swap (first 3) (f 3))))

private theorem swapFour_first {f : F → Fin 72} (hinj : Function.Injective f)
    (hdisj : ∀ a b : F, f a ≠ first b) (a : F) :
    swapFour f (first a) = f a := by
  have h01 : first 0 ≠ first 1 := by decide
  have h02 : first 0 ≠ first 2 := by decide
  have h03 : first 0 ≠ first 3 := by decide
  have h12 : first 1 ≠ first 2 := by decide
  have h13 : first 1 ≠ first 3 := by decide
  have h23 : first 2 ≠ first 3 := by decide
  have hf01 : f 0 ≠ f 1 := fun h => by have := hinj h; revert this; decide
  have hf02 : f 0 ≠ f 2 := fun h => by have := hinj h; revert this; decide
  have hf03 : f 0 ≠ f 3 := fun h => by have := hinj h; revert this; decide
  have hf12 : f 1 ≠ f 2 := fun h => by have := hinj h; revert this; decide
  have hf13 : f 1 ≠ f 3 := fun h => by have := hinj h; revert this; decide
  have hf23 : f 2 ≠ f 3 := fun h => by have := hinj h; revert this; decide
  fin_cases a <;>
    simp [swapFour, Equiv.swap_apply_of_ne_of_ne,
      h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
      hf01, hf02, hf03, hf12, hf13, hf23,
      hdisj, (hdisj _ _).symm]

private def heavyEquiv (ρ : Equiv.Perm F) (flip : Bool) : Equiv.Perm L :=
  Equiv.sumCongr ρ (colEquiv flip)

private def pointEquiv (ρ : Equiv.Perm F) (flip : Bool) : Equiv.Perm P :=
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.prodCongr ρ (colEquiv flip))
      (Equiv.sumCongr (Equiv.refl Unit)
        (Equiv.sumCongr (qEquiv flip)
          (Equiv.sumCongr (Equiv.prodCongr ρ (Equiv.refl (Fin 6)))
            (Equiv.prodCongr (colEquiv flip) (Equiv.refl F))))))
    (Equiv.refl (Fin 48))

private theorem grid_equiv (ρ : Equiv.Perm F) (flip : Bool) (p : P) :
    pointEquiv ρ flip p ∈ U ↔ p ∈ U := by
  simp only [U, mem_filter, mem_univ, true_and]
  cases p with
  | inl p =>
    cases p with
    | inl ab =>
      rcases ab with ⟨a, b⟩
      simp [pointEquiv, g]
    | inr p => simp [pointEquiv, g]
  | inr p => simp [pointEquiv, g]

private theorem filter_card {X : Type} [Fintype X] (e : Equiv.Perm X)
    (test : X → Prop) [DecidablePred test] :
    (univ.filter fun p => test (e p)).card = (univ.filter test).card := by
  have h := filter_map (s := univ) (p := test) (f := e.toEmbedding)
  rw [map_univ_equiv] at h
  rw [h, card_map]
  rfl

private theorem transport {M : Inc} {seed opp target : F → F} (ρ : Equiv.Perm F) (flip : Bool)
    (h1 : ∀ a, if flip then ρ (seed a) = opp (ρ a) else ρ (seed a) = seed (ρ a))
    (h2 : ∀ a, if flip then ρ (opp a) = seed (ρ a) else ρ (opp a) = opp (ρ a))
    (π : Equiv.Perm F) (hdiag : Diag13 π M)
    (align : ∀ a, if flip then π (ρ (target a)) = ρ a else π (ρ a) = ρ (target a))
    (valid : Counterexample M (fun N => Anchor seed N ∧ Opposite opp N)) :
    ∃ M' : Inc, Counterexample M' (fun N => Anchor seed N ∧ Opposite opp N ∧ Diag13 target N) := by
  classical
  obtain ⟨size, sec, inside, outside, intersect, shared, rows, cols, atQuad,
    atQ, atRow, atCol, atZero, anchor, hop⟩ := valid
  choose bOpp hbOpp using hop
  have hbOpp_inj : Function.Injective (fun a => bOpp (ρ a)) := by
    intro a₁ a₂ eq
    dsimp only at eq
    have hpt : g (ρ a₁) 2 = g (ρ a₂) 2 :=
      (intersect (c 2) (m (bOpp (ρ a₁))) (by simp [c, m])).unique
        ⟨by simp [cols], (hbOpp (ρ a₁)).2.1⟩
        ⟨by simp [cols], by rw [eq]; exact (hbOpp (ρ a₂)).2.1⟩
    have hrow : ρ a₁ = ρ a₂ := by
      simp only [g, Sum.inl.injEq, Prod.mk.injEq] at hpt
      exact hpt.1
    exact ρ.injective hrow
  have hbOpp_disj : ∀ a k : F, bOpp (ρ a) ≠ first k := by
    intro a k eq
    have h3 : ({g k 0, g (seed k) 1, g (ρ a) 2} : Finset P) ⊆
        U.filter (fun p => M (m (first k)) p = true) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, k, 0, rfl⟩, (anchor k).2.1⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, seed k, 1, rfl⟩, (anchor k).2.2⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ρ a, 2, rfl⟩, eq ▸ (hbOpp (ρ a)).2.1⟩
    have hcard3 : ({g k 0, g (seed k) 1, g (ρ a) 2} : Finset P).card = 3 := by
      rw [card_insert_of_notMem, card_pair]
      · simp [g]
      · simp [g]
    have hle := card_le_card h3
    rw [hcard3, sec (first k)] at hle
    omega
  let eLight : Equiv.Perm (Fin 72) :=
    if flip then swapFour (fun a => bOpp (ρ a)) else lightShift ρ
  let eL : Equiv.Perm Line := Equiv.sumCongr (heavyEquiv ρ flip) eLight
  let eP : Equiv.Perm P := pointEquiv ρ flip
  let N : Inc := fun l p => M (eL l) (eP p)
  have grid (p : P) : eP p ∈ U ↔ p ∈ U := grid_equiv ρ flip p
  have heavy (p : P) : A N p = A M (eP p) :=
    filter_card (heavyEquiv ρ flip) (fun l : L => M (.inl l) (eP p) = true)
  have light (p : P) : B N p = B M (eP p) :=
    filter_card eLight (fun b : Fin 72 => M (m b) (eP p) = true)
  have onGrid (a b : F) : eP (g a b) = g (ρ a) (colEquiv flip b) := rfl
  have onQ01 : eP q01 = q (qEquiv flip ⟨(0, 1), by decide⟩) := rfl
  have onQ23 : eP q23 = q (qEquiv flip ⟨(2, 3), by decide⟩) := rfl
  have onQ13 : eP q13 = q13 := congrArg q (q_values flip).2.2
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (filter_card eP fun p => M (eL l) p = true).trans (size _)
  · intro b
    have restrict (test : P → Prop) [DecidablePred test] :
        (univ.filter fun p => p ∈ U ∧ test p) = U.filter test := by ext p; simp
    have h := filter_card eP (fun p => p ∈ U ∧ M (eL (m b)) p = true)
    simp only [grid, restrict] at h
    exact h.trans (sec (eLight b))
  · intro p hp
    rw [heavy, light]
    exact inside _ ((grid p).2 hp)
  · intro p hp
    rw [heavy, light]
    exact outside _ (fun h => hp ((grid p).1 h))
  · intro l k ne
    obtain ⟨p, hp, uniq⟩ := intersect (eL l) (eL k) (fun h => ne (eL.injective h))
    refine ⟨eP.symm p, ?_, ?_⟩
    · simpa only [N, Equiv.apply_symm_apply] using hp
    · intro t ht
      exact eP.injective ((uniq _ ht).trans (eP.apply_symm_apply p).symm)
  · intro p t ne l k h₁ h₂ h₃ h₄
    exact eL.injective (shared (eP p) (eP t) (fun h => ne (eP.injective h)) _ _ h₁ h₂ h₃ h₄)
  · intro a b j
    change M (r (ρ a)) (g (ρ b) (colEquiv flip j)) = _
    simpa using rows (ρ a) (ρ b) (colEquiv flip j)
  · intro a b j
    change M (c (colEquiv flip a)) (g (ρ j) (colEquiv flip b)) = _
    simpa using cols (colEquiv flip a) (colEquiv flip b) (ρ j)
  · intro a
    exact ⟨(atQuad (ρ a)).1, (atQuad (colEquiv flip a)).2⟩
  · intro a e
    refine ⟨(atQ (ρ a) (qEquiv flip e)).1, ?_⟩
    change M (c (colEquiv flip a)) (q (qEquiv flip e)) = _
    simpa only [col_at_q] using (atQ (colEquiv flip a) (qEquiv flip e)).2
  · intro a b i
    refine ⟨?_, (atRow (colEquiv flip a) (ρ b) i).2⟩
    change M (r (ρ a)) (rv (ρ b) i) = _
    simpa using (atRow (ρ a) (ρ b) i).1
  · intro a b i
    refine ⟨(atCol (ρ a) (colEquiv flip b) i).1, ?_⟩
    change M (c (colEquiv flip a)) (cv (colEquiv flip b) i) = _
    simpa using (atCol (colEquiv flip a) (colEquiv flip b) i).2
  · intro a i
    exact atZero (heavyEquiv ρ flip a) i
  · intro a
    change M (m (eLight (first a))) (eP q23) = true ∧
      M (m (eLight (first a))) (eP (g a 0)) = true ∧
      M (m (eLight (first a))) (eP (g (seed a) 1)) = true
    rw [onQ23, (q_values flip).2.1, onGrid, onGrid, (col_values flip).1, (col_values flip).2.1]
    cases hflip : flip
    · have hlight : eLight (first a) = first (ρ a) := by
        simp [eLight, hflip, lightShift_first]
      have hs : ρ (seed a) = seed (ρ a) := by simpa [hflip] using h1 a
      rw [hlight, hs]
      exact anchor (ρ a)
    · have hlight : eLight (first a) = bOpp (ρ a) := by
        simp [eLight, hflip, swapFour_first hbOpp_inj hbOpp_disj]
      have hs : ρ (seed a) = opp (ρ a) := by simpa [hflip] using h1 a
      rw [hlight, hs]
      exact hbOpp (ρ a)
  · intro a
    cases hflip : flip
    · refine ⟨eLight.symm (bOpp (ρ a)), ?_⟩
      change M (m (eLight (eLight.symm (bOpp (ρ a))))) (eP q01) = true ∧
        M (m (eLight (eLight.symm (bOpp (ρ a))))) (eP (g a 2)) = true ∧
        M (m (eLight (eLight.symm (bOpp (ρ a))))) (eP (g (opp a) 3)) = true
      rw [Equiv.apply_symm_apply, onQ01, (q_values flip).1, onGrid, onGrid,
        (col_values flip).2.2.1, (col_values flip).2.2.2, hflip]
      have ho : ρ (opp a) = opp (ρ a) := by simpa [hflip] using h2 a
      rw [ho]
      exact hbOpp (ρ a)
    · refine ⟨eLight.symm (first (ρ a)), ?_⟩
      change M (m (eLight (eLight.symm (first (ρ a))))) (eP q01) = true ∧
        M (m (eLight (eLight.symm (first (ρ a))))) (eP (g a 2)) = true ∧
        M (m (eLight (eLight.symm (first (ρ a))))) (eP (g (opp a) 3)) = true
      rw [Equiv.apply_symm_apply, onQ01, (q_values flip).1, onGrid, onGrid,
        (col_values flip).2.2.1, (col_values flip).2.2.2, hflip]
      have ho : ρ (opp a) = seed (ρ a) := by simpa [hflip] using h2 a
      rw [ho]
      exact anchor (ρ a)
  · intro a
    cases hflip : flip
    · obtain ⟨b, hbq, hb0, hb2⟩ := hdiag (ρ a)
      refine ⟨eLight.symm b, ?_⟩
      change M (m (eLight (eLight.symm b))) (eP q13) = true ∧
        M (m (eLight (eLight.symm b))) (eP (g a 0)) = true ∧
        M (m (eLight (eLight.symm b))) (eP (g (target a) 2)) = true
      rw [Equiv.apply_symm_apply, onQ13, onGrid, onGrid,
        (col_values flip).1, (col_values flip).2.2.1, hflip]
      have eq : π (ρ a) = ρ (target a) := by simpa [hflip] using align a
      exact ⟨hbq, hb0, eq ▸ hb2⟩
    · obtain ⟨b, hbq, hb0, hb2⟩ := hdiag (ρ (target a))
      refine ⟨eLight.symm b, ?_⟩
      change M (m (eLight (eLight.symm b))) (eP q13) = true ∧
        M (m (eLight (eLight.symm b))) (eP (g a 0)) = true ∧
        M (m (eLight (eLight.symm b))) (eP (g (target a) 2)) = true
      rw [Equiv.apply_symm_apply, onQ13, onGrid, onGrid,
        (col_values flip).1, (col_values flip).2.2.1, hflip]
      have eq : π (ρ (target a)) = ρ a := by simpa [hflip] using align a
      exact ⟨hbq, eq ▸ hb2, hb0⟩

private def reps : Fin 6 → F → F
  | 0 => ![1, 2, 3, 0]
  | 1 => ![1, 3, 0, 2]
  | 2 => ![2, 3, 0, 1]
  | 3 => ![1, 0, 3, 2]
  | 4 => ![2, 3, 1, 0]
  | 5 => ![3, 2, 0, 1]

private def Covers : Prop :=
  ∀ π : Equiv.Perm F, (∀ a, π a ≠ a) →
    ∃ (ρ : Equiv.Perm F) (flip : Bool) (i : Fin 6),
      (∀ a, if flip then ρ (cycle a) = opp3 (ρ a) else ρ (cycle a) = cycle (ρ a)) ∧
      (∀ a, if flip then ρ (opp3 a) = cycle (ρ a) else ρ (opp3 a) = opp3 (ρ a)) ∧
      (∀ a, if flip then π (ρ (reps i a)) = ρ a else π (ρ a) = ρ (reps i a))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem covers_h3 : Covers := by
  unfold Covers
  decide

private def Refined (extra : Inc → Prop) : Prop :=
  Claim fun M => Anchor cycle M ∧ Opposite opp3 M ∧ extra M

/-- Refute when q13 realizes the size-2 orbit of ![1, 2, 3, 0]. -/
def H1 : Prop := Refined fun M => Diag13 (reps 0) M

/-- Refute when q13 realizes the size-2 orbit of ![1, 3, 0, 2]. -/
def H2 : Prop := Refined fun M => Diag13 (reps 1) M

/-- Refute when q13 realizes the orbit of ![2, 3, 0, 1] or ![1, 0, 3, 2]. -/
def H3 : Prop := Refined fun M => Diag13 (reps 2) M ∨ Diag13 (reps 3) M

/-- Refute when q13 realizes ![2, 3, 1, 0] or ![3, 2, 0, 1]. -/
def H4 : Prop := Refined fun M => Diag13 (reps 4) M ∨ Diag13 (reps 5) M

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  change Claim fun M => Anchor cycle M ∧ Opposite opp3 M
  rintro ⟨M, valid⟩
  have constraints := valid
  obtain ⟨_, sec, _, outside, pairs, _, rows, cols, _, atQ, _⟩ := constraints
  obtain ⟨π, hπ, hdiag⟩ := match_q13 sec outside pairs rows cols atQ
  obtain ⟨ρ, flip, i, hs1, hs2, align⟩ := covers_h3 π hπ
  obtain ⟨M', valid'⟩ := transport ρ flip hs1 hs2 π hdiag align valid
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', ha, ho, hd⟩ := valid'
  have pack {P : Inc → Prop} (hp : P M') :
      Counterexample M' (fun N => Anchor cycle N ∧ Opposite opp3 N ∧ P N) :=
    ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', ha, ho, hp⟩
  fin_cases i
  · exact h1 ⟨M', pack hd⟩
  · exact h2 ⟨M', pack hd⟩
  · exact h3 ⟨M', pack (Or.inl hd)⟩
  · exact h3 ⟨M', pack (Or.inr hd)⟩
  · exact h4 ⟨M', pack (Or.inl hd)⟩
  · exact h4 ⟨M', pack (Or.inr hd)⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
