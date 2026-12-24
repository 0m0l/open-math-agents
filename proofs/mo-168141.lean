import OMAStatements.S_mo_168141

namespace OMA.S_mo_168141.Proof

open OMA.S_mo_168141

/-! ### Basic helpers for `finSumNat` and `sumRange` -/

private theorem finSumNat_congr {r : Nat} {f g : Fin r → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [finSumNat, h]

private theorem finSumNat_le {r : Nat} {f g : Fin r → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction r with
  | zero => exact Nat.le_refl 0
  | succ r ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last r))

private theorem finSumNat_eq_iff_of_le {r : Nat} {f g : Fin r → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f = finSumNat g ↔ ∀ i, f i = g i := by
  induction r with
  | zero =>
    simp only [finSumNat]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  | succ r ih =>
    simp only [finSumNat]
    have h1 := finSumNat_le (fun i : Fin r => h i.castSucc)
    have h2 := h (Fin.last r)
    constructor
    · intro heq i
      have heq1 : finSumNat (fun j : Fin r => f j.castSucc) = finSumNat (fun j : Fin r => g j.castSucc) := by omega
      have heq2 : f (Fin.last r) = g (Fin.last r) := by omega
      cases i using Fin.lastCases with
      | last => exact heq2
      | cast j => exact (ih (fun t => h t.castSucc)).mp heq1 j
    · intro hall
      rw [(ih (fun t => h t.castSucc)).mpr (fun j => hall j.castSucc), hall (Fin.last r)]

private theorem finSumNat_sub {r : Nat} {f g : Fin r → Nat} (h : ∀ i, g i ≤ f i) :
    finSumNat (fun i => f i - g i) = finSumNat f - finSumNat g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [finSumNat]
    rw [ih (fun i => h i.castSucc)]
    have h1 := finSumNat_le (fun i : Fin r => h i.castSucc)
    have h2 := h (Fin.last r)
    omega

private theorem finSumNat_pos_iff {r : Nat} (f : Fin r → Nat) :
    0 < finSumNat f ↔ ∃ i : Fin r, 0 < f i := by
  induction r with
  | zero =>
    simp only [finSumNat]
    exact ⟨fun h => by omega, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ r ih =>
    simp only [finSumNat]
    constructor
    · intro h
      by_cases hlast : 0 < f (Fin.last r)
      · exact ⟨Fin.last r, hlast⟩
      · have hprev : 0 < finSumNat (fun i : Fin r => f i.castSucc) := by omega
        obtain ⟨i, hi⟩ := (ih _).mp hprev
        exact ⟨i.castSucc, hi⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.lastCases with
      | last => omega
      | cast j =>
        have := (ih (fun t : Fin r => f t.castSucc)).mpr ⟨j, hi⟩
        omega

private theorem finSumNat_addBox {r : Nat} (μ : Fin r → Nat) (i : Fin r) :
    finSumNat (addBox r μ i) = finSumNat μ + 1 := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    simp only [finSumNat]
    cases i using Fin.lastCases with
    | last =>
      have hprev : finSumNat (fun j : Fin r => addBox (r + 1) μ (Fin.last r) j.castSucc) =
          finSumNat (fun j : Fin r => μ j.castSucc) := by
        apply finSumNat_congr; intro j
        simp only [addBox]
        have hne : j.castSucc ≠ Fin.last r := fun h => by
          have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
        simp [hne]
      rw [hprev]
      simp only [addBox, ite_true]
      omega
    | cast j =>
      have hprev : finSumNat (fun t : Fin r => addBox (r + 1) μ j.castSucc t.castSucc) =
          finSumNat (addBox r (fun t : Fin r => μ t.castSucc) j) := by
        apply finSumNat_congr; intro t
        simp only [addBox]
        by_cases htj : t = j
        · subst htj; simp
        · have hne : t.castSucc ≠ j.castSucc := fun h => htj (Fin.ext (congrArg (fun x : Fin (r + 1) => x.val) h))
          simp [htj, hne]
      rw [hprev, ih (fun t : Fin r => μ t.castSucc) j]
      have hne : Fin.last r ≠ j.castSucc := fun h => by
        have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
      simp only [addBox, hne, ite_false]
      omega

private theorem sumRange_pos_iff (lo hi : Nat) (g : Nat → Nat) :
    0 < sumRange lo hi g ↔ ∃ v, lo ≤ v ∧ v ≤ hi ∧ 0 < g v := by
  unfold sumRange
  by_cases hle : lo ≤ hi
  · simp only [hle, ite_true]
    suffices ∀ d : Nat, 0 < Nat.rec (g lo) (fun k acc => acc + g (lo + k + 1)) d ↔
        ∃ v, lo ≤ v ∧ v ≤ lo + d ∧ 0 < g v by
      have := this (hi - lo)
      have heq : lo + (hi - lo) = hi := by omega
      rwa [heq] at this
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      constructor
      · intro h; exact ⟨lo, Nat.le_refl _, Nat.le_refl _, h⟩
      · rintro ⟨v, h1, h2, hv⟩
        have hvl : v = lo := by omega
        exact hvl ▸ hv
    | succ d ih =>
      simp only []
      constructor
      · intro h
        by_cases hlast : 0 < g (lo + d + 1)
        · exact ⟨lo + d + 1, by omega, by omega, hlast⟩
        · obtain ⟨v, h1, h2, hv⟩ := ih.mp (by omega)
          exact ⟨v, h1, by omega, hv⟩
      · rintro ⟨v, h1, h2, hv⟩
        by_cases heq : v = lo + d + 1
        · subst heq; omega
        · have := ih.mpr ⟨v, h1, by omega, hv⟩
          omega
  · simp only [hle, ite_false]
    exact ⟨fun h => by omega, fun ⟨v, h1, h2, _⟩ => by omega⟩

private theorem sumRange_eq_single (lo hi v0 : Nat) (g : Nat → Nat)
    (hlo : lo ≤ v0) (hhi : v0 ≤ hi) (hzero : ∀ v, lo ≤ v → v ≤ hi → v ≠ v0 → g v = 0) :
    sumRange lo hi g = g v0 := by
  unfold sumRange
  have hle : lo ≤ hi := Nat.le_trans hlo hhi
  simp only [hle, ite_true]
  suffices ∀ d : Nat, lo + d ≤ hi →
      Nat.rec (g lo) (fun k acc => acc + g (lo + k + 1)) d =
      if v0 ≤ lo + d then g v0 else 0 by
    have := this (hi - lo) (by omega)
    have heq : lo + (hi - lo) = hi := by omega
    rw [heq] at this
    simp [hhi] at this
    exact this
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    by_cases heq : v0 = lo
    · subst heq; simp only [Nat.le_refl, ite_true]; rfl
    · have hnot : ¬ (v0 ≤ lo) := by omega
      simp only [hnot, ite_false]
      exact hzero lo (Nat.le_refl _) hle (fun h => heq h.symm)
  | succ d ih =>
    simp only []
    rw [ih (by omega)]
    by_cases heq : v0 = lo + d + 1
    · subst heq
      have hnot : ¬ (lo + d + 1 ≤ lo + d) := by omega
      have hle' : lo + d + 1 ≤ lo + (d + 1) := by omega
      simp [hnot, hle']
    · by_cases hle1 : v0 ≤ lo + d
      · have hle2 : v0 ≤ lo + (d + 1) := by omega
        simp only [hle1, hle2, ite_true]
        rw [hzero (lo + d + 1) (by omega) (by omega) (fun h => heq h.symm), Nat.add_zero]
      · have hnot2 : ¬ (v0 ≤ lo + (d + 1)) := by omega
        simp only [hle1, hnot2, ite_false, Nat.zero_add]
        exact hzero (lo + d + 1) (by omega) (by omega) (fun h => heq h.symm)

private theorem ssyt_heq {r k : Nat} {μ1 μ2 : Part r k} (h : μ1 = μ2)
    (T1 : SSYT μ1) (T2 : SSYT μ2)
    (hent : ∀ (i : Fin r) (j : Nat) (h1 : j < μ1.row i) (h2 : j < μ2.row i),
      T1.entry i j h1 = T2.entry i j h2) : HEq T1 T2 := by
  subst h
  apply heq_of_eq
  cases T1; cases T2
  congr 1
  funext i j hj
  exact hent i j hj hj

/-! ### Part 1: SSYT Branching Bijection -/

private theorem ssyt_ge_row {r k : Nat} {lam : Part r k} (T : SSYT lam)
    (i : Fin r) (j : Nat) (hj : j < lam.row i) : i.val ≤ (T.entry i j hj).val := by
  rcases i with ⟨iv, hiv⟩
  induction iv with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hprev_lt : j < lam.row ⟨n, by omega⟩ :=
      Nat.lt_of_lt_of_le hj (lam.anti ⟨n, by omega⟩ ⟨n + 1, hiv⟩ (by dsimp; omega))
    have h1 := ih (by omega) hprev_lt
    have h2 := T.col_strict ⟨n, by omega⟩ ⟨n + 1, hiv⟩ j hprev_lt hj (by dsimp; omega)
    dsimp at h1 ⊢; omega

private theorem countLtRow_le {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam)
    (i : Fin (r + 1)) (m : Nat) (hm : m ≤ lam.row i) :
    countLtRow T i m hm ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [countLtRow]
    have := ih (Nat.le_of_lt hm)
    split <;> omega

private theorem countLtRow_eq_of_all_lt {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam)
    (i : Fin (r + 1)) (m : Nat) (hm : m ≤ lam.row i)
    (h : ∀ j (hj : j < m), (T.entry i j (Nat.lt_of_lt_of_le hj hm)).val < r) :
    countLtRow T i m hm = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [countLtRow]
    have h1 := ih (Nat.le_of_lt hm) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h m (Nat.lt_succ_self m)
    simp [h1, h2]

private theorem countLtRow_eq_of_ge {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam)
    (i : Fin (r + 1)) (m0 m : Nat) (hm0 : m0 ≤ m) (hm : m ≤ lam.row i)
    (h : ∀ j (hj : j < m), m0 ≤ j → r ≤ (T.entry i j (Nat.lt_of_lt_of_le hj hm)).val) :
    countLtRow T i m hm = countLtRow T i m0 (Nat.le_trans hm0 hm) := by
  induction m with
  | zero =>
    have : m0 = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases heq : m0 = m + 1
    · subst heq; rfl
    · simp only [countLtRow]
      have hge := h m (Nat.lt_succ_self m) (by omega)
      have hnot : ¬ ((T.entry i m hm).val < r) := by omega
      simp only [hnot, ite_false, Nat.add_zero]
      exact ih (by omega) (Nat.le_of_lt hm) (fun j hj hmj => h j (Nat.lt_succ_of_lt hj) hmj)

private theorem ssyt_lt_iff_lt_countLtRow {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam)
    (i : Fin (r + 1)) (j : Nat) (hj : j < lam.row i) :
    (T.entry i j hj).val < r ↔ j < countLtRow T i (lam.row i) (Nat.le_refl _) := by
  constructor
  · intro hlt
    have hall : ∀ t (ht : t < j + 1), (T.entry i t (Nat.lt_of_lt_of_le ht hj)).val < r := by
      intro t ht
      have hle := T.row_mono i t j (Nat.lt_of_lt_of_le ht hj) hj (by omega)
      omega
    have h1 := countLtRow_eq_of_all_lt T i (j + 1) hj hall
    have hmono : ∀ m1 m2 (hm1 : m1 ≤ m2) (hm2 : m2 ≤ lam.row i),
        countLtRow T i m1 (Nat.le_trans hm1 hm2) ≤ countLtRow T i m2 hm2 := by
      intro m1 m2 hm1 hm2
      induction m2 with
      | zero =>
        cases m1 with
        | zero => exact Nat.le_refl _
        | succ _ => omega
      | succ m2 ih =>
        by_cases heq : m1 = m2 + 1
        · subst heq; exact Nat.le_refl _
        · simp only [countLtRow]
          have := ih (by omega) (Nat.le_of_lt hm2)
          omega
    have h2 := hmono (j + 1) (lam.row i) hj (Nat.le_refl _)
    omega
  · intro hjc
    by_cases hlt : (T.entry i j hj).val < r
    · exact hlt
    · exfalso
      have hge : ∀ t (ht : t < lam.row i), j ≤ t → r ≤ (T.entry i t ht).val := by
        intro t ht hjt
        have hle := T.row_mono i j t hj ht hjt
        omega
      have heq := countLtRow_eq_of_ge T i j (lam.row i) (Nat.le_of_lt hj) (Nat.le_refl _) hge
      have hle := countLtRow_le T i j (Nat.le_of_lt hj)
      omega

private theorem countLtRow_last_zero {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) :
    countLtRow T (Fin.last r) (lam.row (Fin.last r)) (Nat.le_refl _) = 0 := by
  have h := countLtRow_eq_of_ge T (Fin.last r) 0 (lam.row (Fin.last r)) (Nat.zero_le _) (Nat.le_refl _)
    (fun j hj _ => ssyt_ge_row T (Fin.last r) j hj)
  exact h

private theorem part1 (r k : Nat) (lam : Part (r + 1) k) :
    ∃ (toPair : SSYT lam → Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val)
      (ofPair : (Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val) → SSYT lam),
      (∀ T, ofPair (toPair T) = T) ∧
      (∀ P, toPair (ofPair P) = P) ∧
      (∀ T, partWeight (toPair T).1.val ≤ partWeight lam ∧
            countLastEntry T = partWeight lam - partWeight (toPair T).1.val) := by
  let toPart : SSYT lam → { μ : Part r k // Interlaces μ lam } := fun T =>
    let rowFn : Fin r → Nat := fun i => countLtRow T i.castSucc (lam.row i.castSucc) (Nat.le_refl _)
    have hle_lam : ∀ i : Fin r, rowFn i ≤ lam.row i.castSucc :=
      fun i => countLtRow_le T i.castSucc (lam.row i.castSucc) (Nat.le_refl _)
    have hge_succ : ∀ i : Fin r, lam.row i.succ ≤ rowFn i := by
      intro i
      by_cases h0 : lam.row i.succ = 0
      · rw [h0]; exact Nat.zero_le _
      · have hlt : lam.row i.succ - 1 < lam.row i.succ := by omega
        have hlt_cast : lam.row i.succ - 1 < lam.row i.castSucc :=
          Nat.lt_of_lt_of_le hlt (lam.anti i.castSucc i.succ (by simp [Fin.castSucc, Fin.succ]))
        have hcol := T.col_strict i.castSucc i.succ (lam.row i.succ - 1) hlt_cast hlt (by simp [Fin.castSucc, Fin.succ])
        have hbd := (T.entry i.succ (lam.row i.succ - 1) hlt).isLt
        have hlt_r : (T.entry i.castSucc (lam.row i.succ - 1) hlt_cast).val < r := by omega
        have := (ssyt_lt_iff_lt_countLtRow T i.castSucc (lam.row i.succ - 1) hlt_cast).mp hlt_r
        dsimp only [rowFn]; omega
    have hanti : ∀ i₁ i₂ : Fin r, i₁.val ≤ i₂.val → rowFn i₂ ≤ rowFn i₁ := by
      intro i₁ i₂ hle
      by_cases heq : i₁ = i₂
      · subst heq; exact Nat.le_refl _
      · by_cases h0 : rowFn i₂ = 0
        · rw [h0]; exact Nat.zero_le _
        · have hlt2 : rowFn i₂ - 1 < rowFn i₂ := by omega
          have hlt2_lam : rowFn i₂ - 1 < lam.row i₂.castSucc := Nat.lt_of_lt_of_le hlt2 (hle_lam i₂)
          have hlt1_lam : rowFn i₂ - 1 < lam.row i₁.castSucc :=
            Nat.lt_of_lt_of_le hlt2_lam (lam.anti i₁.castSucc i₂.castSucc hle)
          have h2r : (T.entry i₂.castSucc (rowFn i₂ - 1) hlt2_lam).val < r :=
            (ssyt_lt_iff_lt_countLtRow T i₂.castSucc (rowFn i₂ - 1) hlt2_lam).mpr hlt2
          have hcol := T.col_strict i₁.castSucc i₂.castSucc (rowFn i₂ - 1) hlt1_lam hlt2_lam
            (by have : i₁.val ≠ i₂.val := fun h => heq (Fin.ext h); simp [Fin.castSucc]; omega)
          have h1r : (T.entry i₁.castSucc (rowFn i₂ - 1) hlt1_lam).val < r := by omega
          have := (ssyt_lt_iff_lt_countLtRow T i₁.castSucc (rowFn i₂ - 1) hlt1_lam).mp h1r
          dsimp only [rowFn] at *; omega
    ⟨{ row := rowFn
       anti := hanti
       bound := fun i => Nat.le_trans (hle_lam i) (lam.bound i.castSucc) },
     fun i => ⟨hge_succ i, hle_lam i⟩⟩
  let toPair : SSYT lam → Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val := fun T =>
    ⟨toPart T,
     { entry := fun i j hj =>
         have hlt_lam : j < lam.row i.castSucc := Nat.lt_of_lt_of_le hj ((toPart T).property i).2
         ⟨(T.entry i.castSucc j hlt_lam).val,
          (ssyt_lt_iff_lt_countLtRow T i.castSucc j hlt_lam).mpr hj⟩
       row_mono := fun i j₁ j₂ h₁ h₂ hle =>
         T.row_mono i.castSucc j₁ j₂ (Nat.lt_of_lt_of_le h₁ ((toPart T).property i).2)
           (Nat.lt_of_lt_of_le h₂ ((toPart T).property i).2) hle
       col_strict := fun i₁ i₂ j h₁ h₂ hlt =>
         T.col_strict i₁.castSucc i₂.castSucc j (Nat.lt_of_lt_of_le h₁ ((toPart T).property i₁).2)
           (Nat.lt_of_lt_of_le h₂ ((toPart T).property i₂).2) hlt }⟩
  let ofPair : (Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val) → SSYT lam := fun ⟨⟨μ, hμ⟩, T'⟩ =>
    { entry := fun i j hj =>
        if hi : i.val < r then
          if hjm : j < μ.row ⟨i.val, hi⟩ then
            (T'.entry ⟨i.val, hi⟩ j hjm).castSucc
          else
            Fin.last r
        else
          Fin.last r
      row_mono := fun i j₁ j₂ h₁ h₂ hle => by
        by_cases hi : i.val < r
        · simp only [hi, dite_true]
          by_cases hj1 : j₁ < μ.row ⟨i.val, hi⟩
          · by_cases hj2 : j₂ < μ.row ⟨i.val, hi⟩
            · simp only [hj1, hj2, dite_true, Fin.val_castSucc]
              exact T'.row_mono ⟨i.val, hi⟩ j₁ j₂ hj1 hj2 hle
            · simp only [hj1, hj2, dite_true, dite_false, Fin.val_castSucc, Fin.val_last]
              exact Nat.le_of_lt (T'.entry ⟨i.val, hi⟩ j₁ hj1).isLt
          · have hj2 : ¬ (j₂ < μ.row ⟨i.val, hi⟩) := by omega
            simp [hj1, hj2]
        · simp [hi]
      col_strict := fun i₁ i₂ j h₁ h₂ hlt => by
        have hi1 : i₁.val < r := by have := i₂.isLt; omega
        have hj1 : j < μ.row ⟨i₁.val, hi1⟩ := by
          have h1' : (⟨i₁.val, hi1⟩ : Fin r).succ.val ≤ i₂.val := by simp [Fin.succ]; omega
          have hanti := lam.anti (⟨i₁.val, hi1⟩ : Fin r).succ i₂ h1'
          have hinter := (hμ ⟨i₁.val, hi1⟩).1
          omega
        simp only [hi1, hj1, dite_true, Fin.val_castSucc]
        by_cases hi2 : i₂.val < r
        · simp only [hi2, dite_true]
          by_cases hj2 : j < μ.row ⟨i₂.val, hi2⟩
          · simp only [hj2, dite_true, Fin.val_castSucc]
            exact T'.col_strict ⟨i₁.val, hi1⟩ ⟨i₂.val, hi2⟩ j hj1 hj2 hlt
          · simp only [hj2, dite_false, Fin.val_last]
            exact (T'.entry ⟨i₁.val, hi1⟩ j hj1).isLt
        · simp only [hi2, dite_false, Fin.val_last]
          exact (T'.entry ⟨i₁.val, hi1⟩ j hj1).isLt }
  refine ⟨toPair, ofPair, ?_, ?_, ?_⟩
  · intro T
    cases T with
    | mk entry row_mono col_strict =>
      change SSYT.mk _ _ _ = SSYT.mk entry row_mono col_strict
      congr 1
      funext i j hj
      by_cases hi : i.val < r
      · simp only [hi, dite_true]
        have hi_eq : (⟨i.val, hi⟩ : Fin r).castSucc = i := Fin.ext rfl
        by_cases hjm : j < countLtRow ⟨entry, row_mono, col_strict⟩ (⟨i.val, hi⟩ : Fin r).castSucc
            (lam.row (⟨i.val, hi⟩ : Fin r).castSucc) (Nat.le_refl _)
        · simp only [hjm, dite_true]
          apply Fin.ext
          simp only [Fin.val_castSucc]
          congr 1
        · simp only [hjm, dite_false]
          apply Fin.ext
          simp only [Fin.val_last]
          have hnot : ¬ (entry i j hj).val < r := by
            intro hlt_r
            have := (ssyt_lt_iff_lt_countLtRow ⟨entry, row_mono, col_strict⟩ i j hj).mp hlt_r
            rw [← hi_eq] at this
            exact hjm this
          have := (entry i j hj).isLt
          omega
      · simp only [hi, dite_false]
        apply Fin.ext
        simp only [Fin.val_last]
        have hge := ssyt_ge_row ⟨entry, row_mono, col_strict⟩ i j hj
        dsimp at hge
        have := (entry i j hj).isLt
        omega
  · rintro ⟨⟨μ, hμ⟩, T'⟩
    have hrow : ∀ i : Fin r,
        countLtRow (ofPair ⟨⟨μ, hμ⟩, T'⟩) i.castSucc (lam.row i.castSucc) (Nat.le_refl _) = μ.row i := by
      intro i
      have h1 := countLtRow_eq_of_ge (ofPair ⟨⟨μ, hμ⟩, T'⟩) i.castSucc (μ.row i)
        (lam.row i.castSucc) (hμ i).2 (Nat.le_refl _) (by
          intro j hj hjm
          simp only [ofPair, Fin.val_castSucc, i.isLt, dite_true]
          have hnot : ¬ (j < μ.row i) := by omega
          simp [hnot])
      rw [h1]
      apply countLtRow_eq_of_all_lt
      intro j hj
      simp only [ofPair, Fin.val_castSucc, i.isLt, dite_true, hj, Fin.val_castSucc]
      exact (T'.entry i j hj).isLt
    have hμ_eq : toPart (ofPair ⟨⟨μ, hμ⟩, T'⟩) = ⟨μ, hμ⟩ := by
      apply Subtype.ext
      cases μ with
      | mk row anti bound =>
        change Part.mk _ _ _ = Part.mk row anti bound
        congr 1
        funext i
        exact hrow i
    refine Sigma.ext hμ_eq ?_
    apply ssyt_heq (congrArg Subtype.val hμ_eq)
    intro i j h1 h2
    apply Fin.ext
    simp only [toPair, ofPair, Fin.val_castSucc, i.isLt, dite_true, h2]
  · intro T
    have hle : partWeight (toPair T).1.val ≤ partWeight lam := by
      unfold partWeight
      simp only [finSumNat]
      have h1 : finSumNat (toPair T).1.val.row ≤ finSumNat (fun i : Fin r => lam.row i.castSucc) :=
        finSumNat_le (fun i => ((toPair T).1.property i).2)
      omega
    refine ⟨hle, ?_⟩
    unfold countLastEntry partWeight
    rw [finSumNat_sub (fun i => countLtRow_le T i (lam.row i) (Nat.le_refl _))]
    congr 1
    simp only [finSumNat]
    rw [countLtRow_last_zero T, Nat.add_zero]

end OMA.S_mo_168141.Proof

namespace OMA.S_mo_168141.Proof

open OMA.S_mo_168141

/-! ### Part 2: Exact Pieri Non-Vanishing Criterion -/

private theorem addBox_part {r k : Nat} (μ : Part r k) (i : Fin r)
    (hcan : canAddBox r k μ.row i = true) :
    ∃ μ' : Part r k, μ'.row = addBox r μ.row i := by
  simp only [canAddBox, Bool.and_eq_true, decide_eq_true_eq] at hcan
  refine ⟨{
    row := addBox r μ.row i
    anti := fun j₁ j₂ hle => by
      simp only [addBox]
      by_cases hj2 : j₂ = i
      · subst hj2
        by_cases hj1 : j₁ = j₂
        · subst hj1; simp
        · simp only [hj1, ite_false, ite_true]
          have hpos : 0 < j₂.val := by
            have : j₁.val < j₂.val := by
              have : j₁.val ≠ j₂.val := fun h => hj1 (Fin.ext h)
              omega
            omega
          simp only [hpos, ite_true, decide_eq_true_eq] at hcan
          have hle_prev : j₁.val ≤ j₂.val - 1 := by
            have : j₁.val ≠ j₂.val := fun h => hj1 (Fin.ext h)
            omega
          exact Nat.le_trans hcan.2 (μ.anti j₁ ⟨j₂.val - 1, by omega⟩ hle_prev)
      · simp only [hj2, ite_false]
        by_cases hj1 : j₁ = i
        · subst hj1; simp only [ite_true]
          exact Nat.le_trans (μ.anti j₁ j₂ hle) (Nat.le_succ _)
        · simp only [hj1, ite_false]
          exact μ.anti j₁ j₂ hle
    bound := fun j => by
      simp only [addBox]
      by_cases hj : j = i
      · subst hj; simp [hcan.1]
      · simp [hj, μ.bound j]
  }, rfl⟩

private theorem exists_min_lt {r : Nat} (f g : Fin r → Nat) (h : ∃ i : Fin r, f i < g i) :
    ∃ i : Fin r, f i < g i ∧ ∀ j : Fin r, j.val < i.val → g j ≤ f j := by
  suffices ∀ n : Nat, (∃ i : Fin r, i.val < n ∧ f i < g i) →
      ∃ i : Fin r, f i < g i ∧ ∀ j : Fin r, j.val < i.val → g j ≤ f j by
    obtain ⟨i, hi⟩ := h
    exact this r ⟨i, i.isLt, hi⟩
  intro n
  induction n with
  | zero => rintro ⟨i, hi, _⟩; omega
  | succ n ih =>
    rintro ⟨i, hi, hlt⟩
    by_cases hprev : ∃ j : Fin r, j.val < n ∧ f j < g j
    · exact ih hprev
    · refine ⟨i, hlt, fun j hji => ?_⟩
      have hjn : j.val < n := by omega
      by_cases hltj : f j < g j
      · exact absurd ⟨j, hjn, hltj⟩ hprev
      · omega

private theorem part2 (r k s : Nat) (μ ν : Part r k) :
    0 < pieriMult r k s μ.row ν.row ↔
      Contains μ ν ∧ partWeight ν = partWeight μ + s := by
  induction s generalizing μ with
  | zero =>
    simp only [pieriMult, Nat.add_zero]
    constructor
    · intro h
      have heq : ∀ i : Fin r, μ.row i = ν.row i := by
        by_cases hdec : ∀ i : Fin r, μ.row i = ν.row i
        · exact hdec
        · simp [hdec] at h
      exact ⟨fun i => by rw [heq i]; exact Nat.le_refl _, finSumNat_congr (fun i => (heq i).symm)⟩
    · rintro ⟨hsub, hw⟩
      have heq : ∀ i : Fin r, μ.row i = ν.row i :=
        (finSumNat_eq_iff_of_le hsub).mp hw.symm
      simp [heq]
  | succ s ih =>
    simp only [pieriMult]
    rw [finSumNat_pos_iff]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hcan : canAddBox r k μ.row i = true
      · simp only [hcan, ite_true] at hi
        obtain ⟨μ', hμ'⟩ := addBox_part μ i hcan
        rw [← hμ'] at hi
        obtain ⟨hsub', hw'⟩ := (ih μ').mp hi
        have hsub : Contains μ ν := by
          intro j
          have := hsub' j
          rw [hμ'] at this
          simp only [addBox] at this
          by_cases hj : j = i
          · subst hj; simp only [ite_true] at this; omega
          · simp only [hj, ite_false] at this; exact this
        have hw : partWeight ν = partWeight μ + (s + 1) := by
          unfold partWeight at hw' ⊢
          rw [hμ', finSumNat_addBox] at hw'
          omega
        exact ⟨hsub, hw⟩
      · simp [hcan] at hi
    · rintro ⟨hsub, hw⟩
      have hex : ∃ i : Fin r, μ.row i < ν.row i := by
        by_cases hall : ∀ i : Fin r, μ.row i = ν.row i
        · have : partWeight ν = partWeight μ := finSumNat_congr (fun i => (hall i).symm)
          omega
        · -- Constructively find an index where μ.row i < ν.row i
          suffices ∀ n : Nat, n ≤ r →
              (∀ i : Fin r, i.val < n → μ.row i = ν.row i) ∨
              (∃ i : Fin r, i.val < n ∧ μ.row i < ν.row i) by
            rcases this r (Nat.le_refl r) with hsame | ⟨i, _, hlt⟩
            · exact absurd (fun i => hsame i i.isLt) hall
            · exact ⟨i, hlt⟩
          intro n hn
          induction n with
          | zero => exact Or.inl (fun i hi => by omega)
          | succ n ihn =>
            rcases ihn (by omega) with hsame | hex'
            · by_cases heq : μ.row ⟨n, hn⟩ = ν.row ⟨n, hn⟩
              · exact Or.inl (fun i hi => by
                  by_cases hin : i.val = n
                  · have : i = ⟨n, hn⟩ := Fin.ext hin; subst this; exact heq
                  · exact hsame i (by omega))
              · have hle := hsub ⟨n, hn⟩
                exact Or.inr ⟨⟨n, hn⟩, Nat.lt_succ_self n, by omega⟩
            · obtain ⟨i, hi, hlt⟩ := hex'
              exact Or.inr ⟨i, by omega, hlt⟩
      obtain ⟨i, hlt, hmin⟩ := exists_min_lt μ.row ν.row hex
      have hcan : canAddBox r k μ.row i = true := by
        simp only [canAddBox, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨Nat.le_trans hlt (ν.bound i), ?_⟩
        by_cases hpos : 0 < i.val
        · simp only [hpos, ite_true, decide_eq_true_eq]
          have hprev := hmin ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          have hanti := ν.anti ⟨i.val - 1, by omega⟩ i (by dsimp; omega)
          omega
        · simp [hpos]
      obtain ⟨μ', hμ'⟩ := addBox_part μ i hcan
      refine ⟨i, ?_⟩
      simp only [hcan, ite_true, ← hμ']
      apply (ih μ').mpr
      refine ⟨fun j => ?_, ?_⟩
      · rw [hμ']; simp only [addBox]
        by_cases hj : j = i
        · subst hj; simp only [ite_true]; omega
        · simp only [hj, ite_false]; exact hsub j
      · unfold partWeight at hw ⊢
        rw [hμ', finSumNat_addBox]
        omega

/-! ### Parts 3 & 4: Branching Coefficient Characterization -/

private theorem branchCoeffAux_pos_iff (r kX kY d : Nat)
    (lam : Part (r + 1) kY) (lam' : Part r kX) (rem : Nat) (hrem : rem ≤ r) (μ : Fin r → Nat) :
    0 < branchCoeffAux r kX kY d lam lam' rem hrem μ ↔
    ∃ μ' : Fin r → Nat,
      (∀ t : Fin r, rem ≤ t.val → μ' t = μ t) ∧
      (∀ t : Fin r, t.val < rem →
        lam.row ⟨t.val + 1, by omega⟩ ≤ μ' t ∧ μ' t ≤ min (lam.row ⟨t.val, by omega⟩) kX) ∧
      finSumNat μ' ≤ partWeight lam ∧
      0 < (d ^ (partWeight lam - finSumNat μ')) *
          pieriMult r kX (partWeight lam - finSumNat μ') μ' lam'.row := by
  induction rem generalizing μ with
  | zero =>
    simp only [branchCoeffAux]
    constructor
    · intro h
      by_cases hle : finSumNat μ ≤ partWeight lam
      · simp only [hle, ite_true] at h
        exact ⟨μ, fun _ _ => rfl, fun t ht => by omega, hle, h⟩
      · simp [hle] at h
    · rintro ⟨μ', hagree, _, hle, hpos⟩
      have heq : μ' = μ := funext fun t => hagree t (Nat.zero_le _)
      subst heq
      simp [hle, hpos]
  | succ j ih =>
    simp only [branchCoeffAux]
    rw [sumRange_pos_iff]
    constructor
    · rintro ⟨v, hlo, hhi, hpos⟩
      obtain ⟨μ', hagree, hbd, hle, hp⟩ := (ih (Nat.le_of_lt hrem) _).mp hpos
      refine ⟨μ', fun t ht => ?_, fun t ht => ?_, hle, hp⟩
      · have h1 := hagree t (by omega)
        have hne : t.val ≠ j := by omega
        simpa [hne] using h1
      · by_cases htj : t.val = j
        · have h1 := hagree t (by omega)
          simp only [htj, ite_true] at h1
          rw [h1]
          have h1' : (⟨t.val + 1, by omega⟩ : Fin (r + 1)) = ⟨j + 1, Nat.succ_lt_succ hrem⟩ := Fin.ext (by dsimp; omega)
          have h2' : (⟨t.val, by omega⟩ : Fin (r + 1)) = ⟨j, Nat.lt_succ_of_lt hrem⟩ := Fin.ext htj
          rw [h1', h2']
          exact ⟨hlo, hhi⟩
        · exact hbd t (by omega)
    · rintro ⟨μ', hagree, hbd, hle, hp⟩
      have hv_bd := hbd ⟨j, hrem⟩ (Nat.lt_succ_self j)
      refine ⟨μ' ⟨j, hrem⟩, hv_bd.1, hv_bd.2, ?_⟩
      apply (ih (Nat.le_of_lt hrem) _).mpr
      refine ⟨μ', fun t ht => ?_, fun t ht => hbd t (by omega), hle, hp⟩
      by_cases htj : t.val = j
      · have : t = ⟨j, hrem⟩ := Fin.ext htj
        subst this; simp
      · simp only [htj, ite_false]
        exact hagree t (by omega)

private theorem branchCoeff_pos_iff (r kX kY d : Nat)
    (lam : Part (r + 1) kY) (lam' : Part r kX) :
    0 < branchCoeff r kX kY d lam lam' ↔
    ∃ μ : Part r kX, Interlaces μ lam ∧
      partWeight μ ≤ partWeight lam ∧
      0 < (d ^ (partWeight lam - partWeight μ)) *
          pieriMult r kX (partWeight lam - partWeight μ) μ.row lam'.row := by
  unfold branchCoeff
  rw [branchCoeffAux_pos_iff]
  constructor
  · rintro ⟨μ, _, hbd, hle, hp⟩
    have hanti : ∀ i₁ i₂ : Fin r, i₁.val ≤ i₂.val → μ i₂ ≤ μ i₁ := by
      intro i₁ i₂ hle_i
      by_cases heq : i₁ = i₂
      · subst heq; exact Nat.le_refl _
      · have h1 := (hbd i₁ i₁.isLt).1
        have h2 := (hbd i₂ i₂.isLt).2
        have hlt : i₁.val + 1 ≤ i₂.val := by
          have : i₁.val ≠ i₂.val := fun h => heq (Fin.ext h)
          omega
        have ha := lam.anti ⟨i₁.val + 1, by omega⟩ ⟨i₂.val, by omega⟩ hlt
        omega
    have hbound : ∀ i : Fin r, μ i ≤ kX := fun i =>
      Nat.le_trans (hbd i i.isLt).2 (Nat.min_le_right _ _)
    let μP : Part r kX := ⟨μ, hanti, hbound⟩
    refine ⟨μP, fun i => ?_, hle, hp⟩
    have hb := hbd i i.isLt
    exact ⟨hb.1, Nat.le_trans hb.2 (Nat.min_le_left _ _)⟩
  · rintro ⟨μ, hinter, hle, hp⟩
    refine ⟨μ.row, fun t ht => by omega, fun t _ => ?_, hle, hp⟩
    exact ⟨(hinter t).1, Nat.le_min.mpr ⟨(hinter t).2, μ.bound t⟩⟩

private theorem part3 (r n m : Nat) (_ : r < n) (_ : n < m)
    (lam : Part (r + 1) (m - (r + 1))) (lam' : Part r (n - r)) :
    (0 < branchCoeff r (n - r) (m - (r + 1)) 0 lam lam' ↔
      lam.row (Fin.last r) = 0 ∧ ∀ i : Fin r, lam'.row i = lam.row i.castSucc) ∧
    (0 < branchCoeff r (n - r) (m - (r + 1)) 0 lam lam' →
      branchCoeff r (n - r) (m - (r + 1)) 0 lam lam' = 1) := by
  have hiff : 0 < branchCoeff r (n - r) (m - (r + 1)) 0 lam lam' ↔
      lam.row (Fin.last r) = 0 ∧ ∀ i : Fin r, lam'.row i = lam.row i.castSucc := by
    rw [branchCoeff_pos_iff]
    constructor
    · rintro ⟨μ, hinter, hle, hp⟩
      have hw_eq : partWeight μ = partWeight lam := by
        by_cases h0 : partWeight lam - partWeight μ = 0
        · omega
        · have hpow : 0 ^ (partWeight lam - partWeight μ) = 0 := Nat.zero_pow (by omega)
          rw [hpow, Nat.zero_mul] at hp
          omega
      have hp' : 0 < pieriMult r (n - r) 0 μ.row lam'.row := by
        have hsub : partWeight lam - partWeight μ = 0 := by omega
        rw [hsub] at hp
        simpa using hp
      have hμ_eq : ∀ i : Fin r, μ.row i = lam'.row i := by
        simp only [pieriMult] at hp'
        by_cases hdec : ∀ i : Fin r, μ.row i = lam'.row i
        · exact hdec
        · simp [hdec] at hp'
      have hsum_le : finSumNat μ.row ≤ finSumNat (fun i : Fin r => lam.row i.castSucc) :=
        finSumNat_le (fun i => (hinter i).2)
      unfold partWeight at hw_eq
      simp only [finSumNat] at hw_eq
      have hlast0 : lam.row (Fin.last r) = 0 := by omega
      have hsum_eq : finSumNat μ.row = finSumNat (fun i : Fin r => lam.row i.castSucc) := by omega
      have hrow_eq := (finSumNat_eq_iff_of_le (fun i : Fin r => (hinter i).2)).mp hsum_eq
      exact ⟨hlast0, fun i => (hμ_eq i).symm.trans (hrow_eq i)⟩
    · rintro ⟨hlast0, hrow⟩
      refine ⟨lam', fun i => ?_, ?_, ?_⟩
      · rw [hrow i]
        exact ⟨lam.anti i.castSucc i.succ (by simp [Fin.castSucc, Fin.succ]), Nat.le_refl _⟩
      · unfold partWeight
        simp only [finSumNat, hlast0, Nat.add_zero]
        have : finSumNat lam'.row = finSumNat (fun i : Fin r => lam.row i.castSucc) :=
          finSumNat_congr hrow
        omega
      · have hsub : partWeight lam - partWeight lam' = 0 := by
          unfold partWeight
          simp only [finSumNat, hlast0, Nat.add_zero]
          have : finSumNat lam'.row = finSumNat (fun i : Fin r => lam.row i.castSucc) :=
            finSumNat_congr hrow
          omega
        rw [hsub]
        simp [pieriMult]
  refine ⟨hiff, fun hpos => ?_⟩
  obtain ⟨hlast0, hrow⟩ := hiff.mp hpos
  -- Show branchCoeffAux = 1 by induction on rem when all entries ≥ rem already equal lam.row i.castSucc
  suffices ∀ (rem : Nat) (hrem : rem ≤ r) (μ : Fin r → Nat),
      (∀ t : Fin r, rem ≤ t.val → μ t = lam.row t.castSucc) →
      branchCoeffAux r (n - r) (m - (r + 1)) 0 lam lam' rem hrem μ = 1 by
    exact this r (Nat.le_refl r) (fun _ => 0) (fun t ht => by omega)
  intro rem hrem
  induction rem with
  | zero =>
    intro μ hagree
    have hμ_eq : ∀ i : Fin r, μ i = lam'.row i := fun i =>
      (hagree i (Nat.zero_le _)).trans (hrow i).symm
    have hw_eq : finSumNat μ = partWeight lam := by
      unfold partWeight
      simp only [finSumNat, hlast0, Nat.add_zero]
      exact finSumNat_congr (fun i => hagree i (Nat.zero_le _))
    simp [branchCoeffAux, hw_eq, pieriMult, hμ_eq]
  | succ j ih =>
    intro μ hagree
    simp only [branchCoeffAux]
    let lo := lam.row ⟨j + 1, Nat.succ_lt_succ hrem⟩
    let hi := min (lam.row ⟨j, Nat.lt_succ_of_lt hrem⟩) (n - r)
    have hhi_eq : hi = lam.row ⟨j, Nat.lt_succ_of_lt hrem⟩ := by
      have h1 : lam.row ⟨j, Nat.lt_succ_of_lt hrem⟩ = lam'.row ⟨j, hrem⟩ := (hrow ⟨j, hrem⟩).symm
      have h2 : lam'.row ⟨j, hrem⟩ ≤ n - r := lam'.bound ⟨j, hrem⟩
      exact Nat.min_eq_left (by omega)
    have hlo_le : lo ≤ lam.row ⟨j, Nat.lt_succ_of_lt hrem⟩ :=
      lam.anti ⟨j, Nat.lt_succ_of_lt hrem⟩ ⟨j + 1, Nat.succ_lt_succ hrem⟩ (by dsimp; omega)
    change sumRange lo hi _ = 1
    rw [sumRange_eq_single lo hi (lam.row ⟨j, Nat.lt_succ_of_lt hrem⟩) _ hlo_le (by omega)]
    · apply ih (Nat.le_of_lt hrem)
      intro t ht
      by_cases htj : t.val = j
      · simp only [htj, ite_true]
        congr 1; exact Fin.ext htj.symm
      · simp only [htj, ite_false]
        exact hagree t (by omega)
    · intro v hlo' hhi' hne
      by_cases hpos' : 0 < branchCoeffAux r (n - r) (m - (r + 1)) 0 lam lam' j (Nat.le_of_lt hrem)
          (fun t => if t.val = j then v else μ t)
      · exfalso
        obtain ⟨μ', hagree', hbd', hle', hp'⟩ := (branchCoeffAux_pos_iff _ _ _ _ _ _ _ _ _).mp hpos'
        have hμ'_le : ∀ t : Fin r, μ' t ≤ lam.row t.castSucc := by
          intro t
          by_cases hlt : t.val < j
          · exact Nat.le_trans (hbd' t hlt).2 (Nat.min_le_left _ _)
          · rw [hagree' t (by omega)]
            by_cases htj : t.val = j
            · simp only [htj, ite_true]
              have : (⟨j, Nat.lt_succ_of_lt hrem⟩ : Fin (r + 1)) = t.castSucc := Fin.ext htj.symm
              rw [← this]; omega
            · simp only [htj, ite_false]
              rw [hagree t (by omega)]
              exact Nat.le_refl _
        have hw_eq : finSumNat μ' = partWeight lam := by
          by_cases h0 : partWeight lam - finSumNat μ' = 0
          · omega
          · have hpow : 0 ^ (partWeight lam - finSumNat μ') = 0 := Nat.zero_pow (by omega)
            rw [hpow, Nat.zero_mul] at hp'
            omega
        unfold partWeight at hw_eq
        simp only [finSumNat, hlast0, Nat.add_zero] at hw_eq
        have hμ'_eq := (finSumNat_eq_iff_of_le hμ'_le).mp hw_eq
        have hj_eq := hμ'_eq ⟨j, hrem⟩
        rw [hagree' ⟨j, hrem⟩ (Nat.le_refl _)] at hj_eq
        simp only [ite_true] at hj_eq
        exact hne hj_eq
      · omega

private theorem part4 (r n m d : Nat) (_ : r < n) (_ : n < m) (hd : 0 < d)
    (lam : Part (r + 1) (m - (r + 1))) (lam' : Part r (n - r)) :
    0 < branchCoeff r (n - r) (m - (r + 1)) d lam lam' ↔
      partWeight lam' = partWeight lam ∧ ∀ i : Fin r, lam.row i.succ ≤ lam'.row i := by
  rw [branchCoeff_pos_iff]
  constructor
  · rintro ⟨μ, hinter, hle, hp⟩
    have hpieri : 0 < pieriMult r (n - r) (partWeight lam - partWeight μ) μ.row lam'.row := by
      by_cases h0 : pieriMult r (n - r) (partWeight lam - partWeight μ) μ.row lam'.row = 0
      · rw [h0, Nat.mul_zero] at hp; omega
      · omega
    obtain ⟨hsub, hw⟩ := (part2 r (n - r) (partWeight lam - partWeight μ) μ lam').mp hpieri
    exact ⟨by omega, fun i => Nat.le_trans (hinter i).1 (hsub i)⟩
  · rintro ⟨hw, hge⟩
    let μ : Part r (n - r) :=
      { row := fun i => min (lam.row i.castSucc) (lam'.row i)
        anti := fun i₁ i₂ hle =>
          Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (lam.anti i₁.castSucc i₂.castSucc hle),
                          Nat.le_trans (Nat.min_le_right _ _) (lam'.anti i₁ i₂ hle)⟩
        bound := fun i => Nat.le_trans (Nat.min_le_right _ _) (lam'.bound i) }
    have hinter : Interlaces μ lam := fun i =>
      ⟨Nat.le_min.mpr ⟨lam.anti i.castSucc i.succ (by simp [Fin.castSucc, Fin.succ]), hge i⟩,
       Nat.min_le_left _ _⟩
    have hsub : Contains μ lam' := fun i => Nat.min_le_right _ _
    have hμ_le : partWeight μ ≤ partWeight lam := by
      rw [← hw]
      exact finSumNat_le hsub
    have hpieri : 0 < pieriMult r (n - r) (partWeight lam - partWeight μ) μ.row lam'.row :=
      (part2 r (n - r) (partWeight lam - partWeight μ) μ lam').mpr ⟨hsub, by omega⟩
    have hpow : 0 < d ^ (partWeight lam - partWeight μ) := Nat.pow_pos hd
    exact ⟨μ, hinter, hμ_le, Nat.mul_pos hpow hpieri⟩

end OMA.S_mo_168141.Proof

theorem OMA.solution : type_of% @OMA.S_mo_168141.main := by
  open OMA.S_mo_168141 OMA.S_mo_168141.Proof in
  exact ⟨part1, part2, part3, part4, by decide⟩
