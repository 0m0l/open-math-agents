import OMAStatements.S_mo_488380

-- Credit: @nithinlw
-- Proves both parts of OMA.S_mo_488380.main:
-- 1. Bijective DP correctness for antistandard Young tableaux (prefixWays).
-- 2. Hook length formula for rectangular shapes via the Frobenius-Young
--    Vandermonde formula and Lagrange interpolation.

namespace OMA.Proof_mo_488380

open Finset BigOperators Polynomial
open OMA.S_mo_488380

/-! ### Part 1: Correctness of `prefixWays` -/

private lemma validPrefix_zero {r : ℕ} (width : Fin r → ℕ) :
    ValidPrefix width (0 : Fin r → ℕ) := by
  refine ⟨fun i => Nat.zero_le _, fun i j _ => ?_⟩
  simp

private lemma validPrefix_self {r : ℕ} (width : Fin r → ℕ) :
    ValidPrefix width width := by
  exact ⟨fun _ => le_rfl, fun _ _ _ => min_le_right _ _⟩

private lemma validPrefix_update_iff {r : ℕ} {width pref : Fin r → ℕ}
    (hvp : ValidPrefix width pref) {i : Fin r} (hi : 0 < pref i) :
    ValidPrefix width (Function.update pref i (pref i - 1)) ↔
      ∀ a : Fin r, a < i → pref a ≤ pref i - 1 := by
  constructor
  · intro h a hai
    have hle := h.2 a i hai
    simp only [Function.update_self, Function.update_of_ne (ne_of_lt hai)] at hle
    have hlt : pref i - 1 < width i := by have := hvp.1 i; omega
    rcases le_total (pref a) (width i) with h1 | h1
    · rwa [min_eq_left h1] at hle
    · rw [min_eq_right h1] at hle; omega
  · intro h
    refine ⟨fun j => ?_, fun a b hab => ?_⟩
    · by_cases hji : j = i
      · subst hji; simp; have := hvp.1 j; omega
      · simp [Function.update_of_ne hji, hvp.1 j]
    · by_cases hbi : b = i
      · subst hbi
        simp only [Function.update_self, Function.update_of_ne (ne_of_lt hab)]
        exact (min_le_left _ _).trans (h a hab)
      · rw [Function.update_of_ne hbi]
        have hle : Function.update pref i (pref i - 1) a ≤ pref a := by
          by_cases hai : a = i
          · subst hai; simp
          · simp [Function.update_of_ne hai]
        exact (min_le_min_right _ hle).trans (hvp.2 a b hab)

private lemma sum_update_sub_one {r : ℕ} (pref : Fin r → ℕ) {i : Fin r} (hi : 0 < pref i) :
    (∑ j : Fin r, Function.update pref i (pref i - 1) j) + 1 = ∑ j : Fin r, pref j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update pref i (pref i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ pref (Finset.mem_univ i)
  have hcongr : ∑ j ∈ Finset.univ.erase i, Function.update pref i (pref i - 1) j =
      ∑ j ∈ Finset.univ.erase i, pref j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [← h1, ← h2, Function.update_self, hcongr]
  omega

private lemma prefixWays_eq_zero_of_not_valid {r : ℕ} {width pref : Fin r → ℕ} {k : ℕ}
    (hsum : ∑ i, pref i = k) (hnot : ¬ ValidPrefix width pref) :
    prefixWays width k pref = 0 := by
  cases k with
  | zero =>
    have h0 : pref = 0 := by
      funext i
      have := Finset.single_le_sum (f := pref) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]; omega
    exact absurd (h0 ▸ validPrefix_zero width) hnot
  | succ k' =>
    simp [prefixWays, hnot]

private def cellEmb {r : ℕ} {pref : Fin r → ℕ} {i : Fin r} (hi : 0 < pref i)
    (c : Cell (Function.update pref i (pref i - 1))) : Cell pref :=
  ⟨c.1, ⟨c.2.val, by
    rcases c with ⟨a, ⟨j, hj⟩⟩
    dsimp only at hj ⊢
    by_cases h : a = i
    · subst h; simp only [Function.update_self] at hj; omega
    · simpa [Function.update_of_ne h] using hj⟩⟩

private lemma cellEmb_ne_max {r : ℕ} {pref : Fin r → ℕ} {i : Fin r} (hi : 0 < pref i)
    (c : Cell (Function.update pref i (pref i - 1))) :
    cellEmb hi c ≠ ⟨i, ⟨pref i - 1, by omega⟩⟩ := by
  intro heq
  have h1 : c.1 = i := congrArg Sigma.fst heq
  rcases c with ⟨a, ⟨j, hj⟩⟩
  dsimp at h1
  subst h1
  simp only [Function.update_self] at hj
  have h2 : j = pref a - 1 := by
    have := congrArg (fun x : Cell pref => x.2.val) heq
    simpa [cellEmb] using this
  omega

private lemma cellEmb_injective {r : ℕ} {pref : Fin r → ℕ} {i : Fin r} (hi : 0 < pref i) :
    Function.Injective (cellEmb hi) := by
  rintro ⟨a₁, ⟨j₁, hj₁⟩⟩ ⟨a₂, ⟨j₂, hj₂⟩⟩ heq
  have h1 : a₁ = a₂ := congrArg Sigma.fst heq
  subst h1
  have h2 : j₁ = j₂ := by
    have := congrArg (fun x : Cell pref => x.2.val) heq
    simpa [cellEmb] using this
  subst h2
  rfl

private def cellUnemb {r : ℕ} {pref : Fin r → ℕ} {i : Fin r} (hi : 0 < pref i)
    (c : Cell pref) (hne : c ≠ ⟨i, ⟨pref i - 1, by omega⟩⟩) :
    Cell (Function.update pref i (pref i - 1)) :=
  ⟨c.1, ⟨c.2.val, by
    by_cases h : c.1 = i
    · rcases c with ⟨a, ⟨j, hj⟩⟩
      dsimp at h
      subst h
      simp only [Function.update_self]
      have hjne : j ≠ pref a - 1 := by
        intro heq; apply hne
        cases heq; rfl
      omega
    · rw [Function.update_of_ne h]; exact c.2.isLt⟩⟩

private lemma cellEmb_cellUnemb {r : ℕ} {pref : Fin r → ℕ} {i : Fin r} (hi : 0 < pref i)
    (c : Cell pref) (hne : c ≠ ⟨i, ⟨pref i - 1, by omega⟩⟩) :
    cellEmb hi (cellUnemb hi c hne) = c := by
  rcases c with ⟨a, ⟨j, hj⟩⟩
  rfl

private lemma cellUnemb_cellEmb {r : ℕ} {pref : Fin r → ℕ} {i : Fin r} (hi : 0 < pref i)
    (c : Cell (Function.update pref i (pref i - 1))) :
    cellUnemb hi (cellEmb hi c) (cellEmb_ne_max hi c) = c := by
  rcases c with ⟨a, ⟨j, hj⟩⟩
  rfl

private lemma max_cell_pos {r k : ℕ} {pref : Fin r → ℕ} (hsum : ∑ j, pref j = k + 1)
    {i : Fin r} (hi : 0 < pref i)
    (T : Cell pref ≃ Fin (∑ j, pref j)) (hT : IsAntistandard T)
    (hTi : (T.symm ⟨k, by omega⟩).1 = i) :
    T.symm ⟨k, by omega⟩ = ⟨i, ⟨pref i - 1, by omega⟩⟩ := by
  have hj_eq : (T.symm ⟨k, by omega⟩).2.val = pref i - 1 := by
    have hlt_pref : (T.symm ⟨k, by omega⟩).2.val < pref i := by
      have := (T.symm ⟨k, by omega⟩).2.isLt
      have hpeq : pref (T.symm ⟨k, by omega⟩).1 = pref i := congrArg pref hTi
      omega
    by_contra hne
    have hlt : (T.symm ⟨k, by omega⟩).2.val < pref i - 1 := by omega
    have hTlt := hT.1 (T.symm ⟨k, by omega⟩) ⟨i, ⟨pref i - 1, by omega⟩⟩ hTi hlt
    rw [Equiv.apply_symm_apply] at hTlt
    have := (T ⟨i, ⟨pref i - 1, by omega⟩⟩).isLt
    change k < (T ⟨i, ⟨pref i - 1, by omega⟩⟩).val at hTlt
    omega
  have hcell : ∀ x : Cell pref, x.1 = i → x.2.val = pref i - 1 →
      x = ⟨i, ⟨pref i - 1, by omega⟩⟩ := by
    rintro ⟨a, ⟨j, hj⟩⟩ ha hjj
    dsimp only at ha hjj
    subst ha; subst hjj; rfl
  exact hcell (T.symm ⟨k, by omega⟩) hTi hj_eq

private def stripMax {r k : ℕ} {pref : Fin r → ℕ} (hsum : ∑ j, pref j = k + 1)
    {i : Fin r} (hi : 0 < pref i)
    (T : Cell pref ≃ Fin (∑ j, pref j)) (hT : IsAntistandard T)
    (hTi : (T.symm ⟨k, by omega⟩).1 = i) :
    Cell (Function.update pref i (pref i - 1)) ≃ Fin (∑ j, Function.update pref i (pref i - 1) j) :=
  have hsum' : ∑ j, Function.update pref i (pref i - 1) j = k := by
    have := sum_update_sub_one pref hi; omega
  have hmax : T.symm ⟨k, by omega⟩ = ⟨i, ⟨pref i - 1, by omega⟩⟩ :=
    max_cell_pos hsum hi T hT hTi
  { toFun := fun c => ⟨(T (cellEmb hi c)).val, by
      have hne : T (cellEmb hi c) ≠ ⟨k, by omega⟩ := by
        intro heq
        have := T.injective (heq.trans (Equiv.apply_symm_apply T ⟨k, by omega⟩).symm)
        rw [hmax] at this
        exact cellEmb_ne_max hi c this
      have hlt := (T (cellEmb hi c)).isLt
      have hval_ne : (T (cellEmb hi c)).val ≠ k := fun h => hne (Fin.ext h)
      omega⟩
    invFun := fun y =>
      cellUnemb hi (T.symm ⟨y.val, by omega⟩) (by
        intro heq
        have h1 : T (T.symm ⟨y.val, by omega⟩) = T ⟨i, ⟨pref i - 1, by omega⟩⟩ := congrArg T heq
        rw [Equiv.apply_symm_apply, ← hmax, Equiv.apply_symm_apply] at h1
        have hval : y.val = k := congrArg Fin.val h1
        have := y.isLt; omega)
    left_inv := fun c => by
      have hfin : (⟨(T (cellEmb hi c)).val, by
          have := (T (cellEmb hi c)).isLt; omega⟩ : Fin (∑ j, pref j)) = T (cellEmb hi c) :=
        Fin.ext rfl
      simp only [hfin, Equiv.symm_apply_apply, cellUnemb_cellEmb]
    right_inv := fun y => by
      apply Fin.ext
      simp only [cellEmb_cellUnemb, Equiv.apply_symm_apply] }

private def extendMax {r k : ℕ} {pref : Fin r → ℕ} (hsum : ∑ j, pref j = k + 1)
    {i : Fin r} (hi : 0 < pref i)
    (T' : Cell (Function.update pref i (pref i - 1)) ≃ Fin (∑ j, Function.update pref i (pref i - 1) j)) :
    Cell pref ≃ Fin (∑ j, pref j) :=
  have hsum' : ∑ j, Function.update pref i (pref i - 1) j = k := by
    have := sum_update_sub_one pref hi; omega
  { toFun := fun c =>
      if h : c = ⟨i, ⟨pref i - 1, by omega⟩⟩ then ⟨k, by omega⟩
      else ⟨(T' (cellUnemb hi c h)).val, by have := (T' (cellUnemb hi c h)).isLt; omega⟩
    invFun := fun y =>
      if h : y.val = k then ⟨i, ⟨pref i - 1, by omega⟩⟩
      else cellEmb hi (T'.symm ⟨y.val, by have := y.isLt; omega⟩)
    left_inv := fun c => by
      by_cases h : c = ⟨i, ⟨pref i - 1, by omega⟩⟩
      · simp [h]
      · simp only [dif_neg h]
        have hne : (T' (cellUnemb hi c h)).val ≠ k := by
          have := (T' (cellUnemb hi c h)).isLt; omega
        simp only [dif_neg hne]
        have hfin : (⟨(T' (cellUnemb hi c h)).val, by
            have := (T' (cellUnemb hi c h)).isLt; omega⟩ :
            Fin (∑ j, Function.update pref i (pref i - 1) j)) = T' (cellUnemb hi c h) :=
          Fin.ext rfl
        rw [hfin, Equiv.symm_apply_apply, cellEmb_cellUnemb]
    right_inv := fun y => by
      by_cases h : y.val = k
      · simp only [dif_pos h, ↓reduceDIte]
        exact Fin.ext h.symm
      · simp only [dif_neg h, dif_neg (cellEmb_ne_max hi _), cellUnemb_cellEmb,
          Equiv.apply_symm_apply] }

private lemma card_fiber_eq {r k : ℕ} {pref : Fin r → ℕ} (hsum : ∑ j, pref j = k + 1)
    {i : Fin r} (hi : 0 < pref i) (hcol_bound : ∀ a : Fin r, a < i → pref a ≤ pref i - 1) :
    Nat.card {T : Cell pref ≃ Fin (∑ j, pref j) // IsAntistandard T ∧ (T.symm ⟨k, by omega⟩).1 = i} =
      tableauCount (Function.update pref i (pref i - 1)) := by
  have hsum' : ∑ j, Function.update pref i (pref i - 1) j = k := by
    have := sum_update_sub_one pref hi; omega
  dsimp only [tableauCount]
  apply Nat.card_congr
  refine
    { toFun := fun T => ⟨stripMax hsum hi T.val T.property.1 T.property.2,
        ⟨fun a b h1 h2 => T.property.1.1 (cellEmb hi a) (cellEmb hi b) h1 h2,
         fun a b h1 h2 => T.property.1.2 (cellEmb hi a) (cellEmb hi b) h1 h2⟩⟩
      invFun := fun T' => ⟨extendMax hsum hi T'.val, ?_, by simp [extendMax]⟩
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · intro a b h1 h2
      simp only [extendMax, Equiv.coe_fn_mk]
      by_cases ha : a = ⟨i, ⟨pref i - 1, by omega⟩⟩
      · rw [ha] at h1 h2
        rcases b with ⟨b1, ⟨b2, hb2⟩⟩
        dsimp only at h1 h2
        subst h1; omega
      · by_cases hb : b = ⟨i, ⟨pref i - 1, by omega⟩⟩
        · simp only [dif_neg ha, dif_pos hb]
          change (T'.val (cellUnemb hi a ha)).val < k
          have := (T'.val (cellUnemb hi a ha)).isLt; omega
        · simp only [dif_neg ha, dif_neg hb]
          exact T'.property.1 (cellUnemb hi a ha) (cellUnemb hi b hb) h1 h2
    · intro a b h1 h2
      simp only [extendMax, Equiv.coe_fn_mk]
      by_cases hb : b = ⟨i, ⟨pref i - 1, by omega⟩⟩
      · rw [hb] at h1 h2
        dsimp only at h1 h2
        have hle := hcol_bound a.1 h1
        have := a.2.isLt
        omega
      · by_cases ha : a = ⟨i, ⟨pref i - 1, by omega⟩⟩
        · simp only [dif_neg hb, dif_pos ha]
          change (T'.val (cellUnemb hi b hb)).val < k
          have := (T'.val (cellUnemb hi b hb)).isLt; omega
        · simp only [dif_neg ha, dif_neg hb]
          exact T'.property.2 (cellUnemb hi a ha) (cellUnemb hi b hb) h1 h2
  · intro ⟨T, hT, hTi⟩
    apply Subtype.ext
    apply Equiv.ext
    intro c
    simp only [extendMax, stripMax, Equiv.coe_fn_mk]
    by_cases hc : c = ⟨i, ⟨pref i - 1, by omega⟩⟩
    · rw [dif_pos hc, hc]
      have hmax := max_cell_pos hsum hi T hT hTi
      have h1 : T ⟨i, ⟨pref i - 1, by omega⟩⟩ = ⟨k, by omega⟩ := by
        rw [← hmax, Equiv.apply_symm_apply]
      exact h1.symm
    · rw [dif_neg hc]
      apply Fin.ext
      simp only [cellEmb_cellUnemb]
  · intro ⟨T', hT'⟩
    apply Subtype.ext
    apply Equiv.ext
    intro c
    simp only [extendMax, stripMax, Equiv.coe_fn_mk, dif_neg (cellEmb_ne_max hi c), cellUnemb_cellEmb]

private lemma tableauCount_eq_prefixWays {r : ℕ} (width : Fin r → ℕ) :
    ∀ k : ℕ, ∀ pref : Fin r → ℕ, ValidPrefix width pref → ∑ i, pref i = k →
      tableauCount pref = prefixWays width k pref := by
  intro k
  induction k with
  | zero =>
    intro pref _ hsum
    have h0 : pref = 0 := by
      funext i
      have := Finset.single_le_sum (f := pref) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]; omega
    subst h0
    simp only [prefixWays, ↓reduceIte, tableauCount]
    have hempty1 : IsEmpty (Cell (0 : Fin r → ℕ)) := ⟨fun c => Fin.elim0 c.2⟩
    have hempty2 : IsEmpty (Fin (∑ _i : Fin r, (0 : ℕ))) := ⟨fun x => by simp at x; exact Fin.elim0 x⟩
    haveI : Unique {T : Cell (0 : Fin r → ℕ) ≃ Fin (∑ _i : Fin r, (0 : ℕ)) // IsAntistandard T} :=
      { default := ⟨Equiv.equivOfIsEmpty _ _, ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩⟩
        uniq := fun ⟨T, _⟩ => Subtype.ext (Equiv.ext fun a => isEmptyElim a) }
    exact Nat.card_unique
  | succ k ih =>
    intro pref hvp hsum
    simp only [prefixWays, hvp, ↓reduceIte, tableauCount]
    let maxIdx : Fin (∑ i, pref i) := ⟨k, by omega⟩
    let Fiber (i : Fin r) :=
      {T : Cell pref ≃ Fin (∑ j, pref j) // IsAntistandard T ∧ (T.symm maxIdx).1 = i}
    have hpart : Nat.card {T : Cell pref ≃ Fin (∑ j, pref j) // IsAntistandard T} =
        ∑ i : Fin r, Nat.card (Fiber i) := by
      let e : {T : Cell pref ≃ Fin (∑ j, pref j) // IsAntistandard T} ≃ Σ i : Fin r, Fiber i :=
        { toFun := fun T => ⟨(T.val.symm maxIdx).1, ⟨T.val, T.property, rfl⟩⟩
          invFun := fun ⟨_, T⟩ => ⟨T.val, T.property.1⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨i, ⟨T, hT, hi⟩⟩ => by subst hi; rfl }
      rw [Nat.card_congr e, Nat.card_sigma]
    rw [hpart]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < pref i
    · rw [if_pos hi]
      let pref' := Function.update pref i (pref i - 1)
      have hsum' : ∑ j, pref' j = k := by
        dsimp only [pref']; have := sum_update_sub_one pref hi; omega
      by_cases hvp' : ValidPrefix width pref'
      · rw [← ih pref' hvp' hsum']
        exact card_fiber_eq hsum hi ((validPrefix_update_iff hvp hi).mp hvp')
      · rw [prefixWays_eq_zero_of_not_valid hsum' hvp']
        have hempty : IsEmpty (Fiber i) := by
          refine ⟨fun T => hvp' ((validPrefix_update_iff hvp hi).mpr (fun a hai => ?_))⟩
          by_contra hlt
          push Not at hlt
          have hcol := T.property.1.2 ⟨a, ⟨pref i - 1, by omega⟩⟩ ⟨i, ⟨pref i - 1, by omega⟩⟩ hai rfl
          have hmax := max_cell_pos hsum hi T.val T.property.1 T.property.2
          have hval : T.val ⟨i, ⟨pref i - 1, by omega⟩⟩ = maxIdx := by
            rw [← hmax, Equiv.apply_symm_apply]
          rw [hval] at hcol
          have := (T.val ⟨a, ⟨pref i - 1, by omega⟩⟩).isLt
          change k < (T.val ⟨a, ⟨pref i - 1, by omega⟩⟩).val at hcol
          omega
        haveI : IsEmpty (Fiber i) := hempty
        rw [Nat.card_congr (Equiv.equivOfIsEmpty (Fiber i) Empty)]
        exact Nat.card_eq_fintype_card.trans Fintype.card_eq_zero
    · rw [if_neg hi]
      have hempty : IsEmpty (Fiber i) := by
        refine ⟨fun T => ?_⟩
        have h1 := (T.val.symm maxIdx).2.isLt
        have h2 : pref (T.val.symm maxIdx).1 = pref i := congrArg pref T.property.2
        omega
      haveI : IsEmpty (Fiber i) := hempty
      rw [Nat.card_congr (Equiv.equivOfIsEmpty (Fiber i) Empty)]
      exact Nat.card_eq_fintype_card.trans Fintype.card_eq_zero

/-! ### Part 2: Lagrange Interpolation & Frobenius-Young Formula for Rectangles -/

private lemma coeff_prod_X_sub_C_ge {ι : Type*} (s : Finset ι) (y : ι → ℚ) :
    (∏ j ∈ s, (X - C (y j))).coeff s.card = 1 ∧
    (∀ d, s.card < d → (∏ j ∈ s, (X - C (y j))).coeff d = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun d hd => ?_⟩
    rw [Finset.prod_empty, coeff_one]
    simp [show d ≠ 0 by omega]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hmul : ∀ d, ((X - C (y a)) * ∏ j ∈ s, (X - C (y j))).coeff d =
        (if d = 0 then 0 else (∏ j ∈ s, (X - C (y j))).coeff (d - 1)) -
        y a * (∏ j ∈ s, (X - C (y j))).coeff d := by
      intro d
      rw [sub_mul, coeff_sub, coeff_C_mul]
      cases d with
      | zero => simp [coeff_X_mul_zero]
      | succ d' => simp [coeff_X_mul]
    refine ⟨?_, fun d hd => ?_⟩
    · rw [hmul (s.card + 1)]
      simp [ih.1, ih.2 (s.card + 1) (by omega)]
    · rw [hmul d]
      have hd0 : d ≠ 0 := by omega
      rw [if_neg hd0, ih.2 (d - 1) (by omega), ih.2 d (by omega)]
      ring

private lemma coeff_prod_X_sub_C_sub_one {ι : Type*} (s : Finset ι) (y : ι → ℚ)
    (hs : 1 ≤ s.card) :
    (∏ j ∈ s, (X - C (y j))).coeff (s.card - 1) = - ∑ j ∈ s, y j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    simp only [Nat.add_sub_cancel, sub_mul, coeff_sub, coeff_C_mul]
    cases hsc : s.card with
    | zero =>
      have hs0 : s = ∅ := Finset.card_eq_zero.mp hsc
      subst hs0
      simp [coeff_X_mul_zero]
    | succ m =>
      have hm1 : 1 ≤ s.card := by omega
      rw [show m + 1 = s.card from hsc.symm]
      have hX : (X * ∏ j ∈ s, (X - C (y j))).coeff s.card =
          (∏ j ∈ s, (X - C (y j))).coeff (s.card - 1) := by
        cases h : s.card with
        | zero => omega
        | succ k => simp [coeff_X_mul]
      rw [hX, ih hm1, (coeff_prod_X_sub_C_ge s y).1]
      ring

private lemma coeff_prod_X_sub_C_sub_two {ι : Type*} (s : Finset ι) (y : ι → ℚ)
    (hs : 2 ≤ s.card) :
    2 * (∏ j ∈ s, (X - C (y j))).coeff (s.card - 2) =
      (∑ j ∈ s, y j) ^ 2 - ∑ j ∈ s, (y j) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
      Finset.sum_insert ha]
    have hmul : ∀ d, ((X - C (y a)) * ∏ j ∈ s, (X - C (y j))).coeff d =
        (if d = 0 then 0 else (∏ j ∈ s, (X - C (y j))).coeff (d - 1)) -
        y a * (∏ j ∈ s, (X - C (y j))).coeff d := by
      intro d
      rw [sub_mul, coeff_sub, coeff_C_mul]
      cases d with
      | zero => simp [coeff_X_mul_zero]
      | succ d' => simp [coeff_X_mul]
    by_cases hs1 : s.card = 1
    · rcases Finset.card_eq_one.mp hs1 with ⟨b, rfl⟩
      simp only [Finset.card_singleton, Nat.reduceSub, Finset.sum_singleton]
      rw [hmul 0]
      simp [coeff_sub, coeff_X_zero, coeff_C_zero]
      ring
    · have hs2 : 2 ≤ s.card := by omega
      have hd : s.card + 1 - 2 = s.card - 1 := by omega
      have hd1 : s.card - 1 ≠ 0 := by omega
      have hd2 : s.card - 1 - 1 = s.card - 2 := by omega
      rw [hd, hmul (s.card - 1), if_neg hd1, hd2,
        coeff_prod_X_sub_C_sub_one s y (by omega)]
      have hih := ih hs2
      linarith

private lemma lagrange_sum_eq (r : ℕ) (x : Fin r → ℚ) (hx : Function.Injective x) :
    ∑ k : Fin r, x k * (∏ j ∈ Finset.univ.erase k, (x k - x j - 1) / (x k - x j)) =
      (∑ k : Fin r, x k) - (r : ℚ) * ((r : ℚ) - 1) / 2 := by
  classical
  let c : Fin r → ℚ := fun k => ∏ j ∈ Finset.univ.erase k, (x k - x j - 1) / (x k - x j)
  by_cases hr0 : r = 0
  · subst hr0; simp
  by_cases hr1 : r = 1
  · subst hr1
    have h0 : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
    simp [h0]
  have hr2 : 2 ≤ r := by omega
  let P : Polynomial ℚ := ∏ j : Fin r, (X - C (x j + 1))
  let Q : Polynomial ℚ := ∏ j : Fin r, (X - C (x j))
  let Qk : Fin r → Polynomial ℚ := fun k => ∏ j ∈ Finset.univ.erase k, (X - C (x j))
  let R : Polynomial ℚ := Q - ∑ k : Fin r, C (c k) * Qk k
  have hcard_univ : (Finset.univ : Finset (Fin r)).card = r := Fintype.card_fin r
  have hcard_erase : ∀ k : Fin r, (Finset.univ.erase k : Finset (Fin r)).card = r - 1 := by
    intro k; rw [Finset.card_erase_of_mem (Finset.mem_univ k), hcard_univ]
  have hPR : P = R := by
    by_contra hne
    have hDne : P - R ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (P - R).natDegree < r := by
      have hcoeff_ge : ∀ d, r ≤ d → (P - R).coeff d = 0 := by
        intro d hd
        simp only [R, sub_sub_cancel_left, coeff_sub, coeff_add]
        have hsum_zero : (∑ k : Fin r, C (c k) * Qk k).coeff d = 0 := by
          rw [finset_sum_coeff]
          apply Finset.sum_eq_zero
          intro k _
          rw [coeff_C_mul, (coeff_prod_X_sub_C_ge (Finset.univ.erase k) x).2 d
            (by rw [hcard_erase k]; omega)]
          ring
        rcases eq_or_lt_of_le hd with rfl | hgt
        · have hP := (coeff_prod_X_sub_C_ge Finset.univ (fun j => x j + 1)).1
          have hQ := (coeff_prod_X_sub_C_ge Finset.univ x).1
          rw [hcard_univ] at hP hQ
          dsimp only [P, Q]; rw [hP, hQ, hsum_zero]; ring
        · have hP := (coeff_prod_X_sub_C_ge Finset.univ (fun j => x j + 1)).2 d (by rw [hcard_univ]; exact hgt)
          have hQ := (coeff_prod_X_sub_C_ge Finset.univ x).2 d (by rw [hcard_univ]; exact hgt)
          dsimp only [P, Q]; rw [hP, hQ, hsum_zero]; ring
      by_contra hge
      push Not at hge
      exact leadingCoeff_ne_zero.mpr hDne (hcoeff_ge _ hge)
    have hroots : ∀ m : Fin r, (P - R).IsRoot (x m) := by
      intro m
      rw [IsRoot, eval_sub, sub_eq_zero]
      have hevalP : P.eval (x m) = - ∏ j ∈ Finset.univ.erase m, (x m - x j - 1) := by
        dsimp [P]
        rw [eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [eval_sub, eval_X, eval_C]
        have h1 : x m - (x m + 1) = -1 := by ring
        rw [h1, neg_one_mul]
        congr 1
        apply Finset.prod_congr rfl
        intro j _; ring
      have hevalQ : Q.eval (x m) = 0 := by
        dsimp [Q]
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
      have hevalS : (∑ k : Fin r, C (c k) * Qk k).eval (x m) =
          ∏ j ∈ Finset.univ.erase m, (x m - x j - 1) := by
        rw [eval_finset_sum, Finset.sum_eq_single m]
        · rw [eval_mul, eval_C, eval_prod]
          dsimp [c]
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro j hj
          have hne_xj : x m - x j ≠ 0 := sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hj (hx h.symm))
          simp only [eval_sub, eval_X, eval_C]
          field_simp [hne_xj]
        · intro k _ hkm
          rw [eval_mul, eval_C, eval_prod]
          have hmem : m ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ m⟩
          rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      dsimp [R]
      rw [eval_sub, hevalP, hevalQ, hevalS]
      ring
    have hsub : (Finset.univ.image x).val ⊆ (P - R).roots := by
      intro a ha
      rw [Finset.mem_val, Finset.mem_image] at ha
      rcases ha with ⟨m, _, rfl⟩
      exact (mem_roots hDne).mpr (hroots m)
    have hcard_le : r ≤ (P - R).roots.card := by
      have h1 : (Finset.univ.image x).card = r := by
        rw [Finset.card_image_of_injective _ hx, hcard_univ]
      calc r = (Finset.univ.image x).val.card := h1.symm
        _ ≤ (P - R).roots.card := Multiset.card_le_card (Multiset.le_iff_subset (Finset.univ.image x).nodup |>.mpr hsub)
    have hcard_bound := card_roots' (P - R)
    omega
  -- Compare coeff (r - 1) of P and R to get ∑ k, c k = r
  have hsum_c : ∑ k : Fin r, c k = (r : ℚ) := by
    have h1 : P.coeff (r - 1) = R.coeff (r - 1) := congrArg (fun f => f.coeff (r - 1)) hPR
    have hP1 : P.coeff (r - 1) = - (∑ j : Fin r, x j) - (r : ℚ) := by
      have := coeff_prod_X_sub_C_sub_one Finset.univ (fun j => x j + 1) (by rw [hcard_univ]; omega)
      rw [hcard_univ, Finset.sum_add_distrib, Finset.sum_const, hcard_univ, nsmul_eq_mul, mul_one] at this
      linarith
    have hQ1 : Q.coeff (r - 1) = - ∑ j : Fin r, x j := by
      have := coeff_prod_X_sub_C_sub_one Finset.univ x (by rw [hcard_univ]; omega)
      rwa [hcard_univ] at this
    have hS1 : (∑ k : Fin r, C (c k) * Qk k).coeff (r - 1) = ∑ k : Fin r, c k := by
      rw [finset_sum_coeff]
      apply Finset.sum_congr rfl
      intro k _
      rw [coeff_C_mul]
      have htop := (coeff_prod_X_sub_C_ge (Finset.univ.erase k) x).1
      rw [hcard_erase k] at htop
      rw [htop, mul_one]
    dsimp [R] at h1
    rw [coeff_sub, hP1, hQ1, hS1] at h1
    linarith
  -- Compare 2 * coeff (r - 2) of P and R to get ∑ k, x k * c k = ∑ x - r*(r-1)/2
  have h2 : 2 * P.coeff (r - 2) = 2 * R.coeff (r - 2) :=
    congrArg (fun f => 2 * f.coeff (r - 2)) hPR
  have hP2 : 2 * P.coeff (r - 2) =
      (∑ j : Fin r, x j) ^ 2 - (∑ j : Fin r, (x j) ^ 2) +
      2 * ((r : ℚ) - 1) * (∑ j : Fin r, x j) + (r : ℚ) * ((r : ℚ) - 1) := by
    have := coeff_prod_X_sub_C_sub_two Finset.univ (fun j => x j + 1) (by rw [hcard_univ]; exact hr2)
    rw [hcard_univ] at this
    have hs1 : ∑ j : Fin r, (x j + 1) = (∑ j : Fin r, x j) + (r : ℚ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard_univ, nsmul_eq_mul, mul_one]
    have hs2 : ∑ j : Fin r, (x j + 1) ^ 2 =
        (∑ j : Fin r, (x j) ^ 2) + 2 * (∑ j : Fin r, x j) + (r : ℚ) := by
      have : ∀ j : Fin r, (x j + 1) ^ 2 = (x j) ^ 2 + 2 * x j + 1 := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ,
        nsmul_eq_mul, mul_one]
    rw [hs1, hs2] at this
    linarith
  have hQ2 : 2 * Q.coeff (r - 2) = (∑ j : Fin r, x j) ^ 2 - ∑ j : Fin r, (x j) ^ 2 := by
    have := coeff_prod_X_sub_C_sub_two Finset.univ x (by rw [hcard_univ]; exact hr2)
    rwa [hcard_univ] at this
  have hS2 : (∑ k : Fin r, C (c k) * Qk k).coeff (r - 2) =
      - (∑ k : Fin r, c k) * (∑ j : Fin r, x j) + ∑ k : Fin r, x k * c k := by
    rw [finset_sum_coeff]
    have hterm : ∀ k : Fin r, (C (c k) * Qk k).coeff (r - 2) =
        - c k * (∑ j : Fin r, x j) + x k * c k := by
      intro k
      rw [coeff_C_mul]
      have hsub1 := coeff_prod_X_sub_C_sub_one (Finset.univ.erase k) x (by rw [hcard_erase k]; omega)
      rw [hcard_erase k, show r - 1 - 1 = r - 2 by omega] at hsub1
      rw [hsub1]
      have herase := Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)
      have : ∑ j ∈ Finset.univ.erase k, x j = (∑ j : Fin r, x j) - x k := by linarith
      rw [this]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
    ring
  dsimp [R] at h2
  rw [coeff_sub] at h2
  rw [hsum_c] at hS2
  change ∑ k : Fin r, x k * c k = _
  linarith

private def vand {r : ℕ} (x : Fin r → ℕ) : ℕ :=
  ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i)

private def factProd {r : ℕ} (x : Fin r → ℕ) : ℕ :=
  ∏ i : Fin r, (x i).factorial

private lemma vand_cast {r : ℕ} {x : Fin r → ℕ} (hx : StrictMono x) :
    (vand x : ℚ) = ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (i < ·), ((x j : ℚ) - (x i : ℚ)) := by
  dsimp [vand]
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [Nat.cast_sub (le_of_lt (hx hj))]

private lemma vand_pos {r : ℕ} {x : Fin r → ℕ} (hx : StrictMono x) : 0 < vand x := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have := hx hj
  omega

private lemma factProd_pos {r : ℕ} (x : Fin r → ℕ) : 0 < factProd x :=
  Finset.prod_pos (fun i _ => Nat.factorial_pos (x i))

private lemma vand_update_ratio {r : ℕ} {x : Fin r → ℕ} (hx : StrictMono x)
    {m : Fin r} (hm : 0 < x m) (hx' : StrictMono (Function.update x m (x m - 1))) :
    (vand (Function.update x m (x m - 1)) : ℚ) =
      (vand x : ℚ) * ∏ j ∈ Finset.univ.erase m,
        (((x m : ℚ) - (x j : ℚ) - 1) / ((x m : ℚ) - (x j : ℚ))) := by
  classical
  let x' := Function.update x m (x m - 1)
  rw [vand_cast hx', vand_cast hx]
  -- Split the product over pairs (i < j) into those touching m and those not touching m
  have hratio : ∀ i : Fin r,
      (∏ j ∈ Finset.univ.filter (i < ·), ((x' j : ℚ) - (x' i : ℚ))) =
      (∏ j ∈ Finset.univ.filter (i < ·), ((x j : ℚ) - (x i : ℚ))) *
      (if i = m then ∏ j ∈ Finset.univ.filter (m < ·), (((x m : ℚ) - (x j : ℚ) - 1) / ((x m : ℚ) - (x j : ℚ)))
       else if i < m then (((x m : ℚ) - (x i : ℚ) - 1) / ((x m : ℚ) - (x i : ℚ)))
       else 1) := by
    intro i
    by_cases him : i = m
    · subst him
      rw [if_pos rfl, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : (x i : ℚ) - (x j : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast hx hj))
      simp only [x', Function.update_self, Function.update_of_ne (ne_of_gt hj),
        Nat.cast_sub hm, Nat.cast_one]
      field_simp [hne]; ring
    · rw [if_neg him]
      by_cases hlt : i < m
      · rw [if_pos hlt]
        have hm_mem : m ∈ Finset.univ.filter (i < ·) := by simp [hlt]
        rw [← Finset.mul_prod_erase _ _ hm_mem, ← Finset.mul_prod_erase _ _ hm_mem]
        have hcongr : ∏ j ∈ (Finset.univ.filter (i < ·)).erase m, ((x' j : ℚ) - (x' i : ℚ)) =
            ∏ j ∈ (Finset.univ.filter (i < ·)).erase m, ((x j : ℚ) - (x i : ℚ)) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [x', Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.update_of_ne him]
        rw [hcongr]
        have hne : (x m : ℚ) - (x i : ℚ) ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hx hlt))
        simp only [x', Function.update_self, Function.update_of_ne him, Nat.cast_sub hm, Nat.cast_one]
        field_simp [hne]; ring
      · rw [if_neg hlt, mul_one]
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjm : j ≠ m := by intro heq; subst heq; exact hlt hj
        simp only [x', Function.update_of_ne hjm, Function.update_of_ne him]
  change ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (i < ·), ((x' j : ℚ) - (x' i : ℚ)) = _
  simp_rw [hratio, Finset.prod_mul_distrib]
  congr 1
  -- Combine the two pieces (i = m and i < m) into Finset.univ.erase m
  have hdisj : Disjoint (Finset.univ.filter (m < ·)) (Finset.univ.filter (· < m)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : Finset.univ.filter (m < ·) ∪ Finset.univ.filter (· < m) = Finset.univ.erase m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro (h | h) <;> [exact ne_of_gt h; exact ne_of_lt h]
    · intro hne; rcases lt_or_gt_of_ne hne with h | h; exact Or.inr h; exact Or.inl h
  rw [← hunion, Finset.prod_union hdisj]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), if_pos rfl]
  congr 1
  have hfilt : ∏ i ∈ Finset.univ.erase m,
      (if i = m then ∏ j ∈ Finset.univ.filter (m < ·), (((x m : ℚ) - (x j : ℚ) - 1) / ((x m : ℚ) - (x j : ℚ)))
       else if i < m then (((x m : ℚ) - (x i : ℚ) - 1) / ((x m : ℚ) - (x i : ℚ))) else 1) =
      ∏ i ∈ (Finset.univ.erase m).filter (· < m), (((x m : ℚ) - (x i : ℚ) - 1) / ((x m : ℚ) - (x i : ℚ))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase m) (· < m)]
    have h1 : ∏ i ∈ (Finset.univ.erase m).filter (· < m),
        (if i = m then ∏ j ∈ Finset.univ.filter (m < ·), (((x m : ℚ) - (x j : ℚ) - 1) / ((x m : ℚ) - (x j : ℚ)))
         else if i < m then (((x m : ℚ) - (x i : ℚ) - 1) / ((x m : ℚ) - (x i : ℚ))) else 1) =
        ∏ i ∈ (Finset.univ.erase m).filter (· < m), (((x m : ℚ) - (x i : ℚ) - 1) / ((x m : ℚ) - (x i : ℚ))) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      rw [if_neg hi.1, if_pos hi.2]
    have h2 : ∏ i ∈ (Finset.univ.erase m).filter (fun i => ¬ i < m),
        (if i = m then ∏ j ∈ Finset.univ.filter (m < ·), (((x m : ℚ) - (x j : ℚ) - 1) / ((x m : ℚ) - (x j : ℚ)))
         else if i < m then (((x m : ℚ) - (x i : ℚ) - 1) / ((x m : ℚ) - (x i : ℚ))) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      rw [if_neg hi.1, if_neg hi.2]
    rw [h1, h2, mul_one]
  rw [hfilt]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩

private lemma factProd_update {r : ℕ} (x : Fin r → ℕ) {m : Fin r} (hm : 0 < x m) :
    factProd x = x m * factProd (Function.update x m (x m - 1)) := by
  dsimp [factProd]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  have hcongr : ∏ i ∈ Finset.univ.erase m, (Function.update x m (x m - 1) i).factorial =
      ∏ i ∈ Finset.univ.erase m, (x i).factorial := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, hcongr, ← mul_assoc, Nat.mul_factorial_pred (Nat.ne_of_gt hm)]

private lemma vand_id (r : ℕ) : vand (fun i : Fin r => i.val) = ∏ i : Fin r, i.val.factorial := by
  induction r with
  | zero => simp [vand]
  | succ r ih =>
    -- Every pair (i < j) in Fin (r + 1) is either in Fin r or has j = last r
    have hsplit : vand (fun i : Fin (r + 1) => i.val) =
        vand (fun i : Fin r => i.val) * r.factorial := by
      dsimp [vand]
      rw [Fin.prod_univ_castSucc]
      have hlast : ∏ j ∈ Finset.univ.filter (Fin.last r < ·), (j.val - (Fin.last r).val) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact absurd hj (not_lt.mpr (Fin.le_last j))
      rw [hlast, mul_one]
      have hterm : ∀ i : Fin r,
          ∏ j ∈ Finset.univ.filter (i.castSucc < ·), (j.val - i.castSucc.val) =
          (∏ j ∈ Finset.univ.filter (i < ·), (j.val - i.val)) * (r - i.val) := by
        intro i
        have hmem : Fin.last r ∈ Finset.univ.filter (i.castSucc < ·) := by
          simp [Fin.castSucc_lt_last]
        rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
        congr 1
        · apply Finset.prod_bij (fun (j : Fin (r + 1)) hj =>
            ⟨j.val, by
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hne : j.val ≠ r := fun h => hj.1 (Fin.ext h)
              omega⟩)
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj.2
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨j.castSucc, ?_, by ext; rfl⟩
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Fin.castSucc_ne_last j, Fin.castSucc_lt_castSucc_iff.mpr hj⟩
          · intro _ _; rfl
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 1
      -- ∏ i : Fin r, (r - i.val) = r.factorial
      have hrev : ∏ i : Fin r, (r - i.val) = ∏ i : Fin r, (i.val + 1) := by
        apply Finset.prod_bij (fun (i : Fin r) _ => ⟨r - 1 - i.val, by omega⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro a b _ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro b _; refine ⟨⟨r - 1 - b.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro a _; dsimp; omega
      rw [hrev, Fin.prod_univ_eq_prod_range (fun k => k + 1) r]
      clear hrev hterm hlast ih
      induction r with
      | zero => simp
      | succ m ihm => rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, mul_comm]
    rw [hsplit, ih, Fin.prod_univ_castSucc, Fin.val_last]
    rfl

private lemma sum_range_cast_rat (r : ℕ) :
    ∑ i ∈ Finset.range r, (i : ℚ) = (r : ℚ) * ((r : ℚ) - 1) / 2 := by
  induction r with
  | zero => simp
  | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring

private lemma frobenius_young (r c : ℕ) :
    ∀ k : ℕ, ∀ pref : Fin r → ℕ, (∀ i, pref i ≤ c) → Monotone pref → ∑ i, pref i = k →
      prefixWays (fun _ : Fin r => c) k pref * factProd (fun i => pref i + i.val) =
        k.factorial * vand (fun i => pref i + i.val) := by
  intro k
  induction k with
  | zero =>
    intro pref _ _ hsum
    have h0 : pref = 0 := by
      funext i
      have := Finset.single_le_sum (f := pref) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]; omega
    subst h0
    simp only [prefixWays, ↓reduceIte, one_mul, Nat.factorial_zero, Pi.zero_apply, zero_add]
    exact (vand_id r).symm
  | succ k ih =>
    intro pref hle hmono hsum
    have hvp : ValidPrefix (fun _ : Fin r => c) pref :=
      ⟨hle, fun i j hij => (min_le_left _ _).trans (hmono (le_of_lt hij))⟩
    simp only [prefixWays, hvp, ↓reduceIte]
    let x : Fin r → ℕ := fun i => pref i + i.val
    have hx_strict : StrictMono x := fun i j hij => by
      have := hmono (le_of_lt hij)
      dsimp [x]; have : i.val < j.val := hij; omega
    have hx_inj : Function.Injective (fun i : Fin r => (x i : ℚ)) :=
      fun i j h => hx_strict.injective (Nat.cast_injective h)
    have hfact_pos : (0 : ℚ) < (factProd x : ℚ) := by exact_mod_cast factProd_pos x
    -- Work in ℚ and clear denominators
    suffices hQ : ((∑ i : Fin r, if 0 < pref i then
          prefixWays (fun _ : Fin r => c) k (Function.update pref i (pref i - 1)) else 0 : ℕ) : ℚ) *
          (factProd x : ℚ) =
        ((k + 1).factorial : ℚ) * (vand x : ℚ) by
      exact_mod_cast hQ
    rw [Nat.cast_sum, Finset.sum_mul]
    have hterm : ∀ m : Fin r,
        ((if 0 < pref m then prefixWays (fun _ : Fin r => c) k (Function.update pref m (pref m - 1)) else 0 : ℕ) : ℚ) *
          (factProd x : ℚ) =
        (k.factorial : ℚ) * (vand x : ℚ) *
          ((x m : ℚ) * ∏ j ∈ Finset.univ.erase m, (((x m : ℚ) - (x j : ℚ) - 1) / ((x m : ℚ) - (x j : ℚ)))) := by
      intro m
      by_cases hm : 0 < pref m
      · rw [if_pos hm]
        let pref' := Function.update pref m (pref m - 1)
        have hsum' : ∑ j, pref' j = k := by
          dsimp only [pref']; have := sum_update_sub_one pref hm; omega
        have hxm_pos : 0 < x m := by dsimp [x]; omega
        by_cases hmono' : Monotone pref'
        · have hle' : ∀ j, pref' j ≤ c := fun j => by
            by_cases hjm : j = m
            · subst hjm; simp only [pref', Function.update_self]; have := hle j; omega
            · simp only [pref', Function.update_of_ne hjm]; exact hle j
          have hih := ih pref' hle' hmono' hsum'
          have hx'_eq : (fun j => pref' j + j.val) = Function.update x m (x m - 1) := by
            funext j
            by_cases hjm : j = m
            · subst hjm; simp [pref', x]; omega
            · simp [pref', x, Function.update_of_ne hjm]
          have hx'_strict : StrictMono (Function.update x m (x m - 1)) := by
            rw [← hx'_eq]
            exact fun i j hij => by dsimp only; have := hmono' (le_of_lt hij); have : i.val < j.val := hij; omega
          rw [hx'_eq] at hih
          have hihQ : (prefixWays (fun _ : Fin r => c) k pref' : ℚ) *
              (factProd (Function.update x m (x m - 1)) : ℚ) =
              (k.factorial : ℚ) * (vand (Function.update x m (x m - 1)) : ℚ) := by
            exact_mod_cast hih
          have hfp : (factProd x : ℚ) = (x m : ℚ) * (factProd (Function.update x m (x m - 1)) : ℚ) := by
            exact_mod_cast factProd_update x hxm_pos
          have hv := vand_update_ratio hx_strict hxm_pos hx'_strict
          rw [hfp, ← mul_assoc, mul_comm _ (x m : ℚ), mul_assoc, hihQ, hv]
          ring
        · -- Not monotone: prefixWays = 0, and ∃ j < m with pref j = pref m (specifically m - 1!)
          have hnotvp : ¬ ValidPrefix (fun _ : Fin r => c) pref' := by
            intro hvp'
            apply hmono'
            intro a b hab
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have := hvp'.2 a b hlt
              have ha_le : pref' a ≤ c := by
                by_cases ham : a = m
                · subst ham; simp only [pref', Function.update_self]; have := hle a; omega
                · simp only [pref', Function.update_of_ne ham]; exact hle a
              rwa [min_eq_left ha_le] at this
          rw [prefixWays_eq_zero_of_not_valid hsum' hnotvp, Nat.cast_zero, zero_mul]
          -- Find j < m with x j = x m - 1 so the product vanishes!
          have hex : ∃ j : Fin r, j ≠ m ∧ (x m : ℚ) - (x j : ℚ) - 1 = 0 := by
            have hnotall : ¬ ∀ a : Fin r, a < m → pref a ≤ pref m - 1 := by
              intro hall
              exact hnotvp ((validPrefix_update_iff hvp hm).mpr hall)
            push Not at hnotall
            rcases hnotall with ⟨a, ham, hgt⟩
            have hlt_m : 0 < m.val := by have : a.val < m.val := ham; omega
            let j : Fin r := ⟨m.val - 1, by omega⟩
            have hjm : j < m := by show m.val - 1 < m.val; omega
            have haj : a ≤ j := by show a.val ≤ m.val - 1; have : a.val < m.val := ham; omega
            have h1 : pref a ≤ pref j := hmono haj
            have h2 : pref j ≤ pref m := hmono (le_of_lt hjm)
            have heq_pref : pref j = pref m := by omega
            refine ⟨j, ne_of_lt hjm, ?_⟩
            have hx_eq : x m = x j + 1 := by
              change pref m + m.val = pref j + (m.val - 1) + 1; omega
            rw [hx_eq]; push_cast; ring
          rcases hex with ⟨j, hjm, hzero⟩
          have hprod0 : ∏ j' ∈ Finset.univ.erase m, (((x m : ℚ) - (x j' : ℚ) - 1) / ((x m : ℚ) - (x j' : ℚ))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩) (by rw [hzero, zero_div])
          rw [hprod0, mul_zero, mul_zero]
      · rw [if_neg hm, Nat.cast_zero, zero_mul]
        have hm0 : pref m = 0 := by omega
        by_cases hmv : m.val = 0
        · have hxm0 : x m = 0 := by dsimp [x]; omega
          rw [hxm0, Nat.cast_zero, zero_mul, mul_zero]
        · let j : Fin r := ⟨m.val - 1, by omega⟩
          have hjm : j < m := by show m.val - 1 < m.val; omega
          have hj0 : pref j = 0 := by have := hmono (le_of_lt hjm); omega
          have hzero : (x m : ℚ) - (x j : ℚ) - 1 = 0 := by
            have hx_eq : x m = x j + 1 := by
              change pref m + m.val = pref j + (m.val - 1) + 1; omega
            rw [hx_eq]; push_cast; ring
          have hprod0 : ∏ j' ∈ Finset.univ.erase m, (((x m : ℚ) - (x j' : ℚ) - 1) / ((x m : ℚ) - (x j' : ℚ))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne_of_lt hjm, Finset.mem_univ j⟩) (by rw [hzero, zero_div])
          rw [hprod0, mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [lagrange_sum_eq r (fun i => (x i : ℚ)) hx_inj]
    have hsum_x : (∑ i : Fin r, (x i : ℚ)) - (r : ℚ) * ((r : ℚ) - 1) / 2 = (k : ℚ) + 1 := by
      have h1 : ∑ i : Fin r, (x i : ℚ) = (∑ i : Fin r, (pref i : ℚ)) + ∑ i : Fin r, (i.val : ℚ) := by
        simp only [x, Nat.cast_add, Finset.sum_add_distrib]
      have h2 : ∑ i : Fin r, (i.val : ℚ) = (r : ℚ) * ((r : ℚ) - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun n => (n : ℚ)) r, sum_range_cast_rat]
      have h3 : ∑ i : Fin r, (pref i : ℚ) = (k : ℚ) + 1 := by
        rw [← Nat.cast_sum, hsum]; push_cast; ring
      rw [h1, h2, h3]; ring
    rw [hsum_x, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

private lemma factProd_rect (r c : ℕ) :
    factProd (fun i : Fin r => c + i.val) =
      vand (fun i : Fin r => c + i.val) *
        ∏ i : Fin r, ∏ j : Fin c, (r + c - (i.val + j.val + 1)) := by
  have hvand : vand (fun i : Fin r => c + i.val) = ∏ i : Fin r, i.val.factorial := by
    have : vand (fun i : Fin r => c + i.val) = vand (fun i : Fin r => i.val) := by
      dsimp [vand]
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      omega
    rw [this, vand_id]
  rw [hvand]
  have hrev : ∏ i : Fin r, ∏ j : Fin c, (r + c - (i.val + j.val + 1)) =
      ∏ i : Fin r, ∏ j : Fin c, (i.val + j.val + 1) := by
    apply Finset.prod_bij (fun (i : Fin r) _ => ⟨r - 1 - i.val, by omega⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro a b _ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro b _; refine ⟨⟨r - 1 - b.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro i _
      apply Finset.prod_bij (fun (j : Fin c) _ => ⟨c - 1 - j.val, by omega⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro a b _ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro b _; refine ⟨⟨c - 1 - b.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro j _; dsimp; omega
  rw [hrev, ← Finset.prod_mul_distrib]
  dsimp [factProd]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_eq_prod_range (fun j => i.val + j + 1) c]
  clear hrev hvand
  induction c with
  | zero => simp
  | succ m ihm =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ihm, show m + 1 + i.val = (m + i.val) + 1 by omega,
      Nat.factorial_succ]
    ring

end OMA.Proof_mo_488380

theorem OMA.solution : type_of% @OMA.S_mo_488380.main := by
  constructor
  · intro r width _
    exact OMA.Proof_mo_488380.tableauCount_eq_prefixWays width (∑ i, width i) width
      (OMA.Proof_mo_488380.validPrefix_self width) rfl
  · intro r c
    have h1 := OMA.Proof_mo_488380.tableauCount_eq_prefixWays (fun _ : Fin r => c) (r * c)
      (fun _ : Fin r => c) (OMA.Proof_mo_488380.validPrefix_self _) (by simp)
    have h2 := OMA.Proof_mo_488380.frobenius_young r c (r * c) (fun _ : Fin r => c)
      (fun _ => le_rfl) (fun _ _ _ => le_rfl) (by simp)
    have h3 := OMA.Proof_mo_488380.factProd_rect r c
    have hvpos : 0 < OMA.Proof_mo_488380.vand (fun i : Fin r => c + i.val) :=
      OMA.Proof_mo_488380.vand_pos (fun i j hij => by have : i.val < j.val := hij; omega)
    rw [h3] at h2
    have h4 : OMA.S_mo_488380.prefixWays (fun _ : Fin r => c) (r * c) (fun _ : Fin r => c) *
        (∏ i : Fin r, ∏ j : Fin c, (r + c - (i.val + j.val + 1))) *
        OMA.Proof_mo_488380.vand (fun i : Fin r => c + i.val) =
        (r * c).factorial * OMA.Proof_mo_488380.vand (fun i : Fin r => c + i.val) := by
      linarith
    have h5 := Nat.eq_of_mul_eq_mul_right hvpos h4
    rwa [← h1] at h5
