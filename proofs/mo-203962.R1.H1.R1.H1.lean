import OMAReductions.R_mo_203962_R1_H1_R1

-- Step mo-203962.R1.H1.R1.H1: hypothesis H1 of reduction mo-203962.R1.H1.R1
-- Credit: @aren209
-- H1 := ∀ D : YoungDiagram, D.colLen 0 = 2 → 2 ≤ D.rowLen 0 →
--   ∃ N d : ℕ, ∃ profile : ℕ → ℕ,
--     0 < d ∧ Antitone profile ∧ (∀ i, N ≤ i → profile i = 0) ∧
--     (∃ w : D.cells → Fin N → ℕ,
--       (∀ a, ∑ i, w a i = d) ∧
--       (∀ r i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i ≤ d) ∧
--       (∀ s i, ∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i ≤ d) ∧
--       (∀ i, ∑ a, w a i = d * profile i.val)) ∧
--     ∀ k : ℕ, ∃ r s : ℕ, k * (r+s) +
--       ({a : D.cells | r ≤ a.val.1 ∧ s ≤ a.val.2} : Set D.cells).ncard ≤
--         ∑ i ∈ Finset.range k, profile i

namespace Mo203962_R1_H1_R1_H1

private lemma cell_row_lt_two (D : YoungDiagram) (hcol : D.colLen 0 = 2) (a : D.cells) :
    a.val.1 < 2 := by
  have ha : a.val ∈ D := a.2
  have hlt : a.val.1 < D.colLen a.val.2 := YoungDiagram.mem_iff_lt_colLen.mp ha
  have hle : D.colLen a.val.2 ≤ D.colLen 0 := D.colLen_anti 0 a.val.2 (Nat.zero_le _)
  omega

private lemma cell_col_lt_rowLen (D : YoungDiagram) (a : D.cells) :
    a.val.2 < D.rowLen a.val.1 :=
  YoungDiagram.mem_iff_lt_rowLen.mp a.2

private def cellEquiv (D : YoungDiagram) (hcol : D.colLen 0 = 2) :
    D.cells ≃ Fin (D.rowLen 0) ⊕ Fin (D.rowLen 1) where
  toFun a :=
    if h0 : a.val.1 = 0 then
      Sum.inl ⟨a.val.2, by simpa [h0] using cell_col_lt_rowLen D a⟩
    else
      Sum.inr ⟨a.val.2, by
        have hlt := cell_row_lt_two D hcol a
        have h1 : a.val.1 = 1 := by omega
        simpa [h1] using cell_col_lt_rowLen D a⟩
  invFun x :=
    match x with
    | Sum.inl s =>
        ⟨(0, s.val), YoungDiagram.mem_iff_lt_rowLen.mpr s.isLt⟩
    | Sum.inr s =>
        ⟨(1, s.val), YoungDiagram.mem_iff_lt_rowLen.mpr s.isLt⟩
  left_inv a := by
    rcases a with ⟨⟨r, s⟩, ha⟩
    have hlt : r < 2 := cell_row_lt_two D hcol ⟨(r, s), ha⟩
    dsimp
    split_ifs with h0
    · exact Subtype.ext (Prod.ext h0.symm rfl)
    · have h1 : r = 1 := by omega
      exact Subtype.ext (Prod.ext h1.symm rfl)
  right_inv x := by
    cases x with
    | inl s => dsimp
    | inr s => dsimp

private def colorCell (B r s : ℕ) : ℕ :=
  if r = 0 then
    if B = 1 then
      if s = 0 then 1 else if s = 1 then 0 else s
    else s
  else
    if B = 1 then 0 else if s + 1 < B then s + 1 else 0

private lemma colorCell_lt_A {A B r s : ℕ} (hA : 2 ≤ A) (hBA : B ≤ A)
    (hr : r = 0 ∧ s < A ∨ r = 1 ∧ s < B) :
    colorCell B r s < A := by
  dsimp [colorCell]
  rcases hr with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> split_ifs <;> omega

private lemma colorCell_row_inj {A B r s1 s2 : ℕ}
    (hr1 : r = 0 ∧ s1 < A ∨ r = 1 ∧ s1 < B)
    (hr2 : r = 0 ∧ s2 < A ∨ r = 1 ∧ s2 < B)
    (heq : colorCell B r s1 = colorCell B r s2) :
    s1 = s2 := by
  dsimp [colorCell] at heq
  rcases hr1 with ⟨rfl, hs1⟩ | ⟨rfl, hs1⟩ <;>
    rcases hr2 with ⟨hr0, hs2⟩ | ⟨hr1, hs2⟩
  · split_ifs at heq <;> omega
  · omega
  · omega
  · split_ifs at heq <;> omega

private lemma colorCell_col_ne {B s : ℕ} (hs : s < B) :
    colorCell B 0 s ≠ colorCell B 1 s := by
  dsimp [colorCell]
  intro h
  split_ifs at h <;> omega

private lemma sum_fin_eq_ite {M m : ℕ} :
    (∑ s : Fin M, if s.val = m then (1 : ℕ) else 0) = if m < M then 1 else 0 := by
  by_cases hm : m < M
  · rw [if_pos hm]
    have h := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin M)))
      (f := fun s : Fin M => if s.val = m then (1 : ℕ) else 0) ⟨m, hm⟩
      (fun b _ hb => if_neg fun heq => hb (Fin.ext heq))
      (fun hmem => absurd (Finset.mem_univ _) hmem)
    simpa using h
  · rw [if_neg hm]
    exact Finset.sum_eq_zero fun s _ => if_neg (by have := s.isLt; omega)

private lemma sum_row0 {A B i : ℕ} (hA : 2 ≤ A) :
    (∑ s : Fin A, if colorCell B 0 s.val = i then 1 else 0) = if i < A then 1 else 0 := by
  by_cases hB : B = 1
  · let p : ℕ := if i = 0 then 1 else if i = 1 then 0 else i
    have hiff : ∀ s : Fin A, (colorCell B 0 s.val = i) ↔ (s.val = p) := by
      intro s
      have hs := s.isLt
      dsimp [colorCell, p]
      split_ifs <;> omega
    have hlt : p < A ↔ i < A := by
      dsimp [p]
      split_ifs <;> omega
    calc
      (∑ s : Fin A, if colorCell B 0 s.val = i then 1 else 0)
          = ∑ s : Fin A, if s.val = p then 1 else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              simp [hiff s]
      _ = if p < A then 1 else 0 := sum_fin_eq_ite
      _ = if i < A then 1 else 0 := by simp [hlt]
  · have hval : ∀ s : Fin A, colorCell B 0 s.val = s.val := by
      intro s
      simp [colorCell, hB]
    calc
      (∑ s : Fin A, if colorCell B 0 s.val = i then 1 else 0)
          = ∑ s : Fin A, if s.val = i then 1 else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [hval s]
      _ = if i < A then 1 else 0 := sum_fin_eq_ite

private lemma sum_row1 {B i : ℕ} (hB1 : 1 ≤ B) :
    (∑ s : Fin B, if colorCell B 1 s.val = i then 1 else 0) = if i < B then 1 else 0 := by
  by_cases hB : B = 1
  · subst hB
    have hiff : ∀ s : Fin 1, (colorCell 1 1 s.val = i) ↔ (0 = i) := by
      intro s
      dsimp [colorCell]
      simp
    by_cases hi : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [colorCell]
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun s _ => if_neg (by
        rw [hiff s]
        omega)
  · by_cases hi : i < B
    · rw [if_pos hi]
      let p : ℕ := if i = 0 then B - 1 else i - 1
      have hiff : ∀ s : Fin B, (colorCell B 1 s.val = i) ↔ (s.val = p) := by
        intro s
        have hs := s.isLt
        dsimp [colorCell, p]
        split_ifs <;> omega
      have hp : p < B := by
        dsimp [p]
        split_ifs <;> omega
      calc
        (∑ s : Fin B, if colorCell B 1 s.val = i then 1 else 0)
            = ∑ s : Fin B, if s.val = p then 1 else 0 := by
                refine Finset.sum_congr rfl fun s _ => ?_
                simp [hiff s]
        _ = if p < B then 1 else 0 := sum_fin_eq_ite
        _ = 1 := if_pos hp
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun s _ => if_neg ?_
      have hs := s.isLt
      dsimp [colorCell]
      split_ifs <;> omega

private lemma sum_range_lt (k M : ℕ) :
    (∑ i ∈ Finset.range k, if i < M then 1 else 0) = min k M := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs <;> omega

end Mo203962_R1_H1_R1_H1

open Mo203962_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_203962_R1_H1_R1.H1 := by
  intro D hcol hA
  set A := D.rowLen 0
  set B := D.rowLen 1
  have hmem10 : (1, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < D.colLen 0)
  have hB1 : 1 ≤ B := YoungDiagram.mem_iff_lt_rowLen.mp hmem10
  have hBA : B ≤ A := D.rowLen_anti 0 1 (Nat.zero_le 1)
  let profile : ℕ → ℕ := fun i => (if i < A then 1 else 0) + (if i < B then 1 else 0)
  let c : D.cells → ℕ := fun a => colorCell B a.val.1 a.val.2
  let w : D.cells → Fin A → ℕ := fun a i => if c a = i.val then 1 else 0
  have hcell_spec : ∀ a : D.cells, a.val.1 = 0 ∧ a.val.2 < A ∨ a.val.1 = 1 ∧ a.val.2 < B := by
    intro a
    have hlt2 := cell_row_lt_two D hcol a
    have hltc := cell_col_lt_rowLen D a
    by_cases h0 : a.val.1 = 0
    · exact Or.inl ⟨h0, by simpa [A, h0] using hltc⟩
    · have h1 : a.val.1 = 1 := by omega
      exact Or.inr ⟨h1, by simpa [B, h1] using hltc⟩
  have hc_lt : ∀ a : D.cells, c a < A := fun a => colorCell_lt_A hA hBA (hcell_spec a)
  refine ⟨A, 1, profile, Nat.one_pos, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [profile]
    split_ifs <;> omega
  · intro i hi
    dsimp [profile]
    split_ifs <;> omega
  · refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro a
      calc
        (∑ i : Fin A, w a i)
            = ∑ i : Fin A, if i.val = c a then (1 : ℕ) else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp [w]
                split_ifs <;> omega
        _ = if c a < A then 1 else 0 := sum_fin_eq_ite
        _ = 1 := if_pos (hc_lt a)
    · intro r i
      have hcard :
          (∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.1 = r), w a i) =
            ((Finset.univ.filter (fun a : D.cells => a.val.1 = r)).filter
              (fun a : D.cells => c a = i.val)).card := by
        simp [w, Finset.sum_boole]
      rw [hcard]
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h12 : a.val.1 = b.val.1 := ha.1.trans hb.1.symm
      have hcb : colorCell B a.val.1 b.val.2 = i.val := by
        simpa [c, h12] using hb.2
      have hs : a.val.2 = b.val.2 := by
        apply colorCell_row_inj (hcell_spec a)
        · rw [h12]
          exact hcell_spec b
        · exact ha.2.trans hcb.symm
      exact Subtype.ext (Prod.ext h12 hs)
    · intro s i
      have hcard :
          (∑ a ∈ Finset.univ.filter (fun a : D.cells => a.val.2 = s), w a i) =
            ((Finset.univ.filter (fun a : D.cells => a.val.2 = s)).filter
              (fun a : D.cells => c a = i.val)).card := by
        simp [w, Finset.sum_boole]
      rw [hcard]
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h22 : a.val.2 = b.val.2 := ha.1.trans hb.1.symm
      have hr : a.val.1 = b.val.1 := by
        rcases hcell_spec a with ⟨ha0, _⟩ | ⟨ha1, has⟩ <;>
          rcases hcell_spec b with ⟨hb0, _⟩ | ⟨hb1, hbs⟩
        · exact ha0.trans hb0.symm
        · exfalso
          have hca : colorCell B 0 b.val.2 = i.val := by
            simpa [c, ha0, h22] using ha.2
          have hcb : colorCell B 1 b.val.2 = i.val := by
            simpa [c, hb1] using hb.2
          exact absurd (hca.trans hcb.symm) (colorCell_col_ne (by simpa [h22] using hbs))
        · exfalso
          have hcb : colorCell B 0 a.val.2 = i.val := by
            simpa [c, hb0, h22] using hb.2
          have hca : colorCell B 1 a.val.2 = i.val := by
            simpa [c, ha1] using ha.2
          exact absurd (hcb.trans hca.symm) (colorCell_col_ne has)
        · exact ha1.trans hb1.symm
      exact Subtype.ext (Prod.ext hr h22)
    · intro i
      rw [one_mul]
      calc
        (∑ a : D.cells, w a i)
            = ∑ x : Fin A ⊕ Fin B, w ((cellEquiv D hcol).symm x) i :=
                (Fintype.sum_equiv (cellEquiv D hcol).symm
                  (fun x => w ((cellEquiv D hcol).symm x) i)
                  (fun a => w a i) fun _ => rfl).symm
        _ = (∑ s : Fin A, w ((cellEquiv D hcol).symm (Sum.inl s)) i) +
              (∑ s : Fin B, w ((cellEquiv D hcol).symm (Sum.inr s)) i) :=
                Fintype.sum_sum_type _
        _ = (∑ s : Fin A, if colorCell B 0 s.val = i.val then 1 else 0) +
              (∑ s : Fin B, if colorCell B 1 s.val = i.val then 1 else 0) := rfl
        _ = (if i.val < A then 1 else 0) + (if i.val < B then 1 else 0) := by
              rw [sum_row0 hA, sum_row1 hB1]
  · intro k
    have hsum : (∑ i ∈ Finset.range k, profile i) = min k A + min k B := by
      dsimp [profile]
      rw [Finset.sum_add_distrib, sum_range_lt, sum_range_lt]
    rw [hsum]
    by_cases hkB : k < B
    · refine ⟨2, 0, ?_⟩
      have hemp : {a : D.cells | 2 ≤ a.val.1 ∧ 0 ≤ a.val.2} = ∅ := by
        ext a
        have hlt := cell_row_lt_two D hcol a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h2 _
        omega
      rw [hemp, Set.ncard_empty]
      omega
    · by_cases hkA : k ≤ A
      · refine ⟨1, 0, ?_⟩
        let f1 : Fin B → D.cells := fun s => (cellEquiv D hcol).symm (Sum.inr s)
        have hf1_inj : Function.Injective f1 :=
          (cellEquiv D hcol).symm.injective.comp Sum.inr_injective
        have hset1 : {a : D.cells | 1 ≤ a.val.1 ∧ 0 ≤ a.val.2} = f1 '' Set.univ := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, f1]
          constructor
          · rintro ⟨hr1, _⟩
            rcases hcell_spec a with ⟨ha0, _⟩ | ⟨ha1, has⟩
            · omega
            · refine ⟨⟨a.val.2, has⟩, Subtype.ext (Prod.ext ha1.symm rfl)⟩
          · rintro ⟨s, rfl⟩
            exact ⟨le_rfl, Nat.zero_le _⟩
        rw [hset1, Set.ncard_image_of_injective _ hf1_inj, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
        omega
      · refine ⟨0, 0, ?_⟩
        have hset0 : {a : D.cells | 0 ≤ a.val.1 ∧ 0 ≤ a.val.2} = Set.univ := by
          ext a
          simp
        rw [hset0, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_congr (cellEquiv D hcol), Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin]
        omega
