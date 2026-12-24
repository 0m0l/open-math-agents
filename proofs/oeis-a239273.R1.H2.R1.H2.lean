import OMAReductions.R_oeis_a239273_R1_H2_R1

-- Step oeis-a239273.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a239273.R1.H2.R1
-- Credit: @Stewasev
-- H2 := ∀ n : ℕ, Real.log (tilingCount (2*n) : ℝ) - 4 * Real.log (tilingCount n : ℝ) ≤ (64 * Real.log 8) * n

namespace OMA.P_oeis_a239273_R1_H2_R1_H2

open OMA.S_oeis_a239273

private abbrev Tiling (n : ℕ) :=
  {mate : Cell n → Cell n // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧
      Nat.dist (mate u).1.val u.1.val ≤ 1 ∧ Nat.dist (mate u).2.val u.2.val ≤ 1}

private def horizMate (n : ℕ) (u : Cell n) : Cell n :=
  (u.1, ⟨if u.2.val % 2 = 0 then u.2.val + 1 else u.2.val - 1, by
    have h := u.2.isLt
    split_ifs <;> omega⟩)

private def horizTiling (n : ℕ) : Tiling n :=
  ⟨horizMate n, by
    refine ⟨fun u => ?_, fun u => ?_⟩
    · refine Prod.ext rfl (Fin.ext ?_)
      simp only [horizMate]
      have h := u.2.isLt
      split_ifs <;> omega
    · refine ⟨?_, ?_, ?_⟩
      · intro heq
        have h2 := congrArg (fun p : Cell n => p.2.val) heq
        simp only [horizMate] at h2
        have h := u.2.isLt
        split_ifs at h2 <;> omega
      · simp [horizMate, Nat.dist]
      · simp only [horizMate, Nat.dist]
        have h := u.2.isLt
        split_ifs <;> omega⟩

private lemma tilingCount_pos (n : ℕ) : 0 < tilingCount n := by
  change 0 < Nat.card (Tiling n)
  have : Nonempty (Tiling n) := ⟨horizTiling n⟩
  exact Nat.card_pos

private abbrev Dir := {p : Fin 3 × Fin 3 // p ≠ (1, 1)}

private lemma card_Dir : Fintype.card Dir = 8 := by decide

private def toDir {n : ℕ} (u v : Cell n) (hne : v ≠ u)
    (h1 : Nat.dist v.1.val u.1.val ≤ 1) (h2 : Nat.dist v.2.val u.2.val ≤ 1) : Dir :=
  ⟨(⟨v.1.val + 1 - u.1.val, by simp only [Nat.dist] at h1; omega⟩,
    ⟨v.2.val + 1 - u.2.val, by simp only [Nat.dist] at h2; omega⟩), by
    intro h
    apply hne
    have h1' : v.1.val + 1 - u.1.val = 1 := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) h
    have h2' : v.2.val + 1 - u.2.val = 1 := congrArg (fun p : Fin 3 × Fin 3 => p.2.val) h
    simp only [Nat.dist] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩

private lemma toDir_inj {n : ℕ} {u v₁ v₂ : Cell n}
    {hne₁ : v₁ ≠ u} {h1₁ : Nat.dist v₁.1.val u.1.val ≤ 1} {h2₁ : Nat.dist v₁.2.val u.2.val ≤ 1}
    {hne₂ : v₂ ≠ u} {h1₂ : Nat.dist v₂.1.val u.1.val ≤ 1} {h2₂ : Nat.dist v₂.2.val u.2.val ≤ 1}
    (h : toDir u v₁ hne₁ h1₁ h2₁ = toDir u v₂ hne₂ h1₂ h2₂) : v₁ = v₂ := by
  have ha := congrArg (fun d : Dir => d.val.1.val) h
  have hb := congrArg (fun d : Dir => d.val.2.val) h
  simp only [toDir] at ha hb
  simp only [Nat.dist] at h1₁ h2₁ h1₂ h2₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma tilingCount_zero : tilingCount 0 = 1 := by
  change Nat.card (Tiling 0) = 1
  have : Nonempty (Tiling 0) := ⟨horizTiling 0⟩
  have : Subsingleton (Tiling 0) := ⟨fun a b => Subtype.ext (funext fun u => Fin.elim0 u.1)⟩
  exact Nat.card_unique

private lemma tilingCount_two_le : tilingCount 2 ≤ 8 ^ 64 * (tilingCount 1) ^ 4 := by
  have h1 : 1 ≤ tilingCount 1 := tilingCount_pos 1
  have hpow : 1 ≤ (tilingCount 1) ^ 4 := Nat.one_le_pow 4 _ h1
  let f : Tiling 2 → (Cell 2 → Dir) := fun t u =>
    toDir u (t.val u) (t.prop.2 u).1 (t.prop.2 u).2.1 (t.prop.2 u).2.2
  have hf : Function.Injective f := fun t₁ t₂ h => by
    apply Subtype.ext
    funext u
    have hu := congrFun h u
    exact toDir_inj hu
  have hcard : Nat.card (Tiling 2) ≤ Nat.card (Cell 2 → Dir) :=
    Nat.card_le_card_of_injective f hf
  have hcd : Nat.card (Cell 2 → Dir) = 8 ^ 16 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, card_Dir]
    rfl
  calc tilingCount 2 = Nat.card (Tiling 2) := rfl
    _ ≤ 8 ^ 16 := hcd ▸ hcard
    _ ≤ 8 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    _ = 8 ^ 64 * 1 := (mul_one _).symm
    _ ≤ 8 ^ 64 * (tilingCount 1) ^ 4 := Nat.mul_le_mul_left _ hpow

-- Quadrant maps for n ≥ 2
private def toQuad (n : ℕ) (q : Fin 2 × Fin 2) (u : Cell n) : Cell (2 * n) :=
  (⟨if q.1 = 0 then u.1.val else 4 * n - 1 - u.1.val, by
      have := u.1.isLt; split_ifs <;> omega⟩,
   ⟨if q.2 = 0 then u.2.val else 4 * n - 1 - u.2.val, by
      have := u.2.isLt; split_ifs <;> omega⟩)

private def quadOf (n : ℕ) (w : Cell (2 * n)) : Fin 2 × Fin 2 :=
  (if w.1.val < 2 * n then 0 else 1, if w.2.val < 2 * n then 0 else 1)

private def localOf (n : ℕ) (w : Cell (2 * n)) : Cell n :=
  (⟨if w.1.val < 2 * n then w.1.val else 4 * n - 1 - w.1.val, by
      have := w.1.isLt; split_ifs <;> omega⟩,
   ⟨if w.2.val < 2 * n then w.2.val else 4 * n - 1 - w.2.val, by
      have := w.2.isLt; split_ifs <;> omega⟩)

private lemma toQuad_quadOf_localOf (n : ℕ) (w : Cell (2 * n)) :
    toQuad n (quadOf n w) (localOf n w) = w := by
  have h1 := w.1.isLt
  have h2 := w.2.isLt
  apply Prod.ext <;> apply Fin.ext <;> simp only [toQuad, quadOf, localOf] <;> split_ifs <;> omega

private lemma toQuad_of_quadOf_eq {n : ℕ} {q : Fin 2 × Fin 2} {v : Cell (2 * n)}
    (hq : quadOf n v = q) : toQuad n q (localOf n v) = v := by
  rw [← hq, toQuad_quadOf_localOf]

private lemma quadOf_toQuad (n : ℕ) (q : Fin 2 × Fin 2) (u : Cell n) :
    quadOf n (toQuad n q u) = q := by
  rcases q with ⟨q1, q2⟩
  have h1 := u.1.isLt
  have h2 := u.2.isLt
  apply Prod.ext <;> simp only [quadOf, toQuad]
  · fin_cases q1 <;> simp <;> omega
  · fin_cases q2 <;> simp <;> omega

private lemma localOf_toQuad (n : ℕ) (q : Fin 2 × Fin 2) (u : Cell n) :
    localOf n (toQuad n q u) = u := by
  have h1 := u.1.isLt
  have h2 := u.2.isLt
  apply Prod.ext <;> apply Fin.ext <;> simp only [localOf, toQuad] <;> split_ifs <;> omega

private lemma dist_toQuad_fst (n : ℕ) (q : Fin 2 × Fin 2) (u v : Cell n) :
    Nat.dist (toQuad n q u).1.val (toQuad n q v).1.val = Nat.dist u.1.val v.1.val := by
  have hu := u.1.isLt; have hv := v.1.isLt
  simp only [toQuad, Nat.dist]
  split_ifs <;> omega

private lemma dist_toQuad_snd (n : ℕ) (q : Fin 2 × Fin 2) (u v : Cell n) :
    Nat.dist (toQuad n q u).2.val (toQuad n q v).2.val = Nat.dist u.2.val v.2.val := by
  have hu := u.2.isLt; have hv := v.2.isLt
  simp only [toQuad, Nat.dist]
  split_ifs <;> omega

-- Inner subgrid and collar parameterization for n ≥ 2
private def isInner (n : ℕ) (u : Cell n) : Bool :=
  decide (u.1.val < 2 * n - 2 ∧ u.2.val < 2 * n - 2)

private def inC (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2)) : Cell n :=
  if h1 : k.val < 2 * n - 2 then
    (⟨k.val, by omega⟩, ⟨2 * n - 2, by omega⟩)
  else if h2 : k.val = 2 * n - 2 then
    (⟨2 * n - 2, by omega⟩, ⟨2 * n - 2, by omega⟩)
  else if h3 : k.val = 2 * n - 1 then
    (⟨2 * n - 1, by omega⟩, ⟨2 * n - 1, by omega⟩)
  else
    (⟨2 * n - 2, by omega⟩, ⟨4 * n - 3 - k.val, by omega⟩)

private def outC (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2)) : Cell n :=
  if h1 : k.val < 2 * n - 2 then
    (⟨k.val, by omega⟩, ⟨2 * n - 1, by omega⟩)
  else if h2 : k.val = 2 * n - 2 then
    (⟨2 * n - 2, by omega⟩, ⟨2 * n - 1, by omega⟩)
  else if h3 : k.val = 2 * n - 1 then
    (⟨2 * n - 1, by omega⟩, ⟨2 * n - 2, by omega⟩)
  else
    (⟨2 * n - 1, by omega⟩, ⟨4 * n - 3 - k.val, by omega⟩)

private def bCell (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2)) : Option (Cell n) :=
  if h1 : k.val < 2 * n - 2 then
    some (⟨k.val, by omega⟩, ⟨2 * n - 3, by omega⟩)
  else if h2 : k.val ≤ 2 * n then
    none
  else
    some (⟨2 * n - 3, by omega⟩, ⟨4 * n - 3 - k.val, by omega⟩)

-- Inverse classification of collar cells into (k, isOut)
private def collarIdx (n : ℕ) (hn : 2 ≤ n) (u : Cell n) (_hu : isInner n u = false) :
    Fin (4 * n - 2) × Bool :=
  if h1 : u.1.val < 2 * n - 2 then
    (⟨u.1.val, by omega⟩, decide (u.2.val = 2 * n - 1))
  else if h2 : u.1.val = 2 * n - 2 then
    if h3 : u.2.val = 2 * n - 2 then (⟨2 * n - 2, by omega⟩, false)
    else if h4 : u.2.val = 2 * n - 1 then (⟨2 * n - 2, by omega⟩, true)
    else (⟨4 * n - 3 - u.2.val, by have := u.2.isLt; omega⟩, false)
  else
    if h3 : u.2.val = 2 * n - 1 then (⟨2 * n - 1, by omega⟩, false)
    else if h4 : u.2.val = 2 * n - 2 then (⟨2 * n - 1, by omega⟩, true)
    else (⟨4 * n - 3 - u.2.val, by have := u.2.isLt; omega⟩, true)

private def collarCell (n : ℕ) (hn : 2 ≤ n) (p : Fin (4 * n - 2) × Bool) : Cell n :=
  if p.2 then outC n hn p.1 else inC n hn p.1

private lemma isInner_collarCell (n : ℕ) (hn : 2 ≤ n) (p : Fin (4 * n - 2) × Bool) :
    isInner n (collarCell n hn p) = false := by
  rcases p with ⟨k, b⟩
  cases b <;> simp only [collarCell, isInner, inC, outC, Bool.false_eq_true, ↓reduceIte,
    decide_eq_false_iff_not] <;> split_ifs <;> dsimp <;> omega

private lemma collarCell_collarIdx (n : ℕ) (hn : 2 ≤ n) (u : Cell n) (hu : isInner n u = false) :
    collarCell n hn (collarIdx n hn u hu) = u := by
  simp only [isInner, decide_eq_false_iff_not] at hu
  have h1 := u.1.isLt; have h2 := u.2.isLt
  by_cases ha : u.1.val < 2 * n - 2
  · by_cases hb : u.2.val = 2 * n - 1
    · have hc : collarIdx n hn u (by simp [isInner, hu]) = (⟨u.1.val, by omega⟩, true) := by
        unfold collarIdx; rw [dif_pos ha]; simp [hb]
      rw [hc]; unfold collarCell outC; rw [if_pos rfl, dif_pos (by dsimp; omega)]
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
    · have hc : collarIdx n hn u (by simp [isInner, hu]) = (⟨u.1.val, by omega⟩, false) := by
        unfold collarIdx; rw [dif_pos ha]; simp [hb]
      rw [hc]; unfold collarCell inC; rw [if_neg Bool.false_ne_true, dif_pos (by dsimp; omega)]
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  · by_cases hb : u.1.val = 2 * n - 2
    · by_cases hc2 : u.2.val = 2 * n - 2
      · have hc : collarIdx n hn u (by simp [isInner, hu]) = (⟨2 * n - 2, by omega⟩, false) := by
          unfold collarIdx; rw [dif_neg ha, dif_pos hb, dif_pos hc2]
        rw [hc]; unfold collarCell inC
        rw [if_neg Bool.false_ne_true, dif_neg (by dsimp; omega), dif_pos rfl]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · by_cases hd2 : u.2.val = 2 * n - 1
        · have hc : collarIdx n hn u (by simp [isInner, hu]) = (⟨2 * n - 2, by omega⟩, true) := by
            unfold collarIdx; rw [dif_neg ha, dif_pos hb, dif_neg hc2, dif_pos hd2]
          rw [hc]; unfold collarCell outC
          rw [if_pos rfl, dif_neg (by dsimp; omega), dif_pos rfl]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        · have hc : collarIdx n hn u (by simp [isInner, hu]) = (⟨4 * n - 3 - u.2.val, by omega⟩, false) := by
            unfold collarIdx; rw [dif_neg ha, dif_pos hb, dif_neg hc2, dif_neg hd2]
          rw [hc]; unfold collarCell inC
          rw [if_neg Bool.false_ne_true, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · by_cases hc2 : u.2.val = 2 * n - 1
      · have hc : collarIdx n hn u (by simp [isInner, hu]) = (⟨2 * n - 1, by omega⟩, false) := by
          unfold collarIdx; rw [dif_neg ha, dif_neg hb, dif_pos hc2]
        rw [hc]; unfold collarCell inC
        rw [if_neg Bool.false_ne_true, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos rfl]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · by_cases hd2 : u.2.val = 2 * n - 2
        · have hc : collarIdx n hn u (by simp [isInner, hu]) = (⟨2 * n - 1, by omega⟩, true) := by
            unfold collarIdx; rw [dif_neg ha, dif_neg hb, dif_neg hc2, dif_pos hd2]
          rw [hc]; unfold collarCell outC
          rw [if_pos rfl, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos rfl]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        · have hc : collarIdx n hn u (by simp [isInner, hu]) = (⟨4 * n - 3 - u.2.val, by omega⟩, true) := by
            unfold collarIdx; rw [dif_neg ha, dif_neg hb, dif_neg hc2, dif_neg hd2]
          rw [hc]; unfold collarCell outC
          rw [if_pos rfl, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

private lemma collarIdx_collarCell (n : ℕ) (hn : 2 ≤ n) (p : Fin (4 * n - 2) × Bool) :
    collarIdx n hn (collarCell n hn p) (isInner_collarCell n hn p) = p := by
  rcases p with ⟨k, b⟩
  have hk := k.isLt
  cases b
  · by_cases h1 : k.val < 2 * n - 2
    · have hcc : collarCell n hn (k, false) = (⟨k.val, by omega⟩, ⟨2 * n - 2, by omega⟩) := by
        unfold collarCell inC; rw [if_neg Bool.false_ne_true, dif_pos h1]
      simp only [hcc, collarIdx, dif_pos h1]
      exact Prod.ext (Fin.ext rfl) (by dsimp; simp [show 2 * n - 2 ≠ 2 * n - 1 by omega])
    · by_cases h2 : k.val = 2 * n - 2
      · have hcc : collarCell n hn (k, false) = (⟨2 * n - 2, by omega⟩, ⟨2 * n - 2, by omega⟩) := by
          unfold collarCell inC; rw [if_neg Bool.false_ne_true, dif_neg h1, dif_pos h2]
        simp only [hcc, collarIdx, ↓reduceDIte,
          dif_neg (show ¬ (2 * n - 2 < 2 * n - 2) by omega)]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · by_cases h3 : k.val = 2 * n - 1
        · have hcc : collarCell n hn (k, false) = (⟨2 * n - 1, by omega⟩, ⟨2 * n - 1, by omega⟩) := by
            unfold collarCell inC; rw [if_neg Bool.false_ne_true, dif_neg h1, dif_neg h2, dif_pos h3]
          simp only [hcc, collarIdx, ↓reduceDIte,
            dif_neg (show ¬ (2 * n - 1 < 2 * n - 2) by omega),
            dif_neg (show ¬ (2 * n - 1 = 2 * n - 2) by omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · have hcc : collarCell n hn (k, false) = (⟨2 * n - 2, by omega⟩, ⟨4 * n - 3 - k.val, by omega⟩) := by
            unfold collarCell inC; rw [if_neg Bool.false_ne_true, dif_neg h1, dif_neg h2, dif_neg h3]
          simp only [hcc, collarIdx, ↓reduceDIte,
            dif_neg (show ¬ (2 * n - 2 < 2 * n - 2) by omega),
            dif_neg (show ¬ (4 * n - 3 - k.val = 2 * n - 2) by omega),
            dif_neg (show ¬ (4 * n - 3 - k.val = 2 * n - 1) by omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · by_cases h1 : k.val < 2 * n - 2
    · have hcc : collarCell n hn (k, true) = (⟨k.val, by omega⟩, ⟨2 * n - 1, by omega⟩) := by
        unfold collarCell outC; rw [if_pos rfl, dif_pos h1]
      simp only [hcc, collarIdx, dif_pos h1]
      exact Prod.ext (Fin.ext rfl) (by dsimp; simp)
    · by_cases h2 : k.val = 2 * n - 2
      · have hcc : collarCell n hn (k, true) = (⟨2 * n - 2, by omega⟩, ⟨2 * n - 1, by omega⟩) := by
          unfold collarCell outC; rw [if_pos rfl, dif_neg h1, dif_pos h2]
        simp only [hcc, collarIdx, ↓reduceDIte,
          dif_neg (show ¬ (2 * n - 2 < 2 * n - 2) by omega),
          dif_neg (show ¬ (2 * n - 1 = 2 * n - 2) by omega)]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · by_cases h3 : k.val = 2 * n - 1
        · have hcc : collarCell n hn (k, true) = (⟨2 * n - 1, by omega⟩, ⟨2 * n - 2, by omega⟩) := by
            unfold collarCell outC; rw [if_pos rfl, dif_neg h1, dif_neg h2, dif_pos h3]
          simp only [hcc, collarIdx, ↓reduceDIte,
            dif_neg (show ¬ (2 * n - 1 < 2 * n - 2) by omega),
            dif_neg (show ¬ (2 * n - 1 = 2 * n - 2) by omega),
            dif_neg (show ¬ (2 * n - 2 = 2 * n - 1) by omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · have hcc : collarCell n hn (k, true) = (⟨2 * n - 1, by omega⟩, ⟨4 * n - 3 - k.val, by omega⟩) := by
            unfold collarCell outC; rw [if_pos rfl, dif_neg h1, dif_neg h2, dif_neg h3]
          simp only [hcc, collarIdx, ↓reduceDIte,
            dif_neg (show ¬ (2 * n - 1 < 2 * n - 2) by omega),
            dif_neg (show ¬ (2 * n - 1 = 2 * n - 2) by omega),
            dif_neg (show ¬ (4 * n - 3 - k.val = 2 * n - 1) by omega),
            dif_neg (show ¬ (4 * n - 3 - k.val = 2 * n - 2) by omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

-- Adjacency lemmas for inC, outC, bCell
private lemma adj_inC_outC (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2)) :
    inC n hn k ≠ outC n hn k ∧
    Nat.dist (inC n hn k).1.val (outC n hn k).1.val ≤ 1 ∧
    Nat.dist (inC n hn k).2.val (outC n hn k).2.val ≤ 1 := by
  have hk := k.isLt
  unfold inC outC
  split_ifs <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (intro h; have h1 := congrArg (fun p : Cell n => p.1.val) h;
       have h2 := congrArg (fun p : Cell n => p.2.val) h; dsimp at h1 h2; omega)
    | (simp only [Nat.dist]; omega)

private lemma adj_outC_inC_succ (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2))
    (hk' : k.val + 1 < 4 * n - 2) :
    let k1 : Fin (4 * n - 2) := ⟨k.val + 1, hk'⟩
    outC n hn k ≠ inC n hn k1 ∧
    Nat.dist (outC n hn k).1.val (inC n hn k1).1.val ≤ 1 ∧
    Nat.dist (outC n hn k).2.val (inC n hn k1).2.val ≤ 1 := by
  intro k1
  have hk := k.isLt
  have hk1v : k1.val = k.val + 1 := rfl
  unfold outC inC
  simp only [hk1v]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (intro h; have h1 := congrArg (fun p : Cell n => p.1.val) h;
       have h2 := congrArg (fun p : Cell n => p.2.val) h; dsimp at h1 h2; omega)
    | (simp only [Nat.dist]; omega)

private lemma adj_outC_outC_succ (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2))
    (hk' : k.val + 1 < 4 * n - 2) :
    let k1 : Fin (4 * n - 2) := ⟨k.val + 1, hk'⟩
    outC n hn k ≠ outC n hn k1 ∧
    Nat.dist (outC n hn k).1.val (outC n hn k1).1.val ≤ 1 ∧
    Nat.dist (outC n hn k).2.val (outC n hn k1).2.val ≤ 1 := by
  intro k1
  have hk := k.isLt
  have hk1v : k1.val = k.val + 1 := rfl
  unfold outC
  simp only [hk1v]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (intro h; have h1 := congrArg (fun p : Cell n => p.1.val) h;
       have h2 := congrArg (fun p : Cell n => p.2.val) h; dsimp at h1 h2; omega)
    | (simp only [Nat.dist]; omega)

private lemma adj_bCell_inC (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2)) (u : Cell n)
    (hu : bCell n hn k = some u) :
    u ≠ inC n hn k ∧
    Nat.dist u.1.val (inC n hn k).1.val ≤ 1 ∧
    Nat.dist u.2.val (inC n hn k).2.val ≤ 1 := by
  have hk := k.isLt
  unfold bCell at hu
  unfold inC
  by_cases h1 : k.val < 2 * n - 2
  · rw [dif_pos h1] at hu; cases hu
    rw [dif_pos h1]
    refine ⟨?_, by simp [Nat.dist], by simp [Nat.dist]; omega⟩
    intro heq
    have h2' := congrArg (fun p : Cell n => p.2.val) heq
    dsimp at h2'; omega
  · by_cases h2 : k.val ≤ 2 * n
    · rw [dif_neg h1, dif_pos h2] at hu; cases hu
    · rw [dif_neg h1, dif_neg h2] at hu; cases hu
      rw [dif_neg h1, dif_neg (by omega), dif_neg (by omega)]
      refine ⟨?_, by simp [Nat.dist]; omega, by simp [Nat.dist]⟩
      intro heq
      have h1' := congrArg (fun p : Cell n => p.1.val) heq
      dsimp at h1'; omega

-- Boundary cell index for u ∈ Inner on the boundary
private def bIdx (n : ℕ) (hn : 2 ≤ n) (u : Cell n) : Option (Fin (4 * n - 2)) :=
  if h1 : u.1.val < 2 * n - 2 ∧ u.2.val = 2 * n - 3 then
    some ⟨u.1.val, by omega⟩
  else if h2 : u.1.val = 2 * n - 3 ∧ u.2.val < 2 * n - 3 then
    some ⟨4 * n - 3 - u.2.val, by omega⟩
  else
    none

private lemma bCell_bIdx (n : ℕ) (hn : 2 ≤ n) (u : Cell n) (k : Fin (4 * n - 2))
    (h : bIdx n hn u = some k) : bCell n hn k = some u := by
  unfold bIdx at h
  by_cases h1 : u.1.val < 2 * n - 2 ∧ u.2.val = 2 * n - 3
  · rw [dif_pos h1] at h; cases h
    unfold bCell
    rw [dif_pos (by dsimp; omega)]
    congr 1; exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  · by_cases h2 : u.1.val = 2 * n - 3 ∧ u.2.val < 2 * n - 3
    · rw [dif_neg h1, dif_pos h2] at h; cases h
      unfold bCell
      rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
      congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · rw [dif_neg h1, dif_neg h2] at h; cases h

private lemma bIdx_bCell (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2)) (u : Cell n)
    (h : bCell n hn k = some u) : bIdx n hn u = some k := by
  have hk := k.isLt
  unfold bCell at h
  by_cases h1 : k.val < 2 * n - 2
  · rw [dif_pos h1] at h; cases h
    unfold bIdx
    rw [dif_pos (by dsimp; omega)]
  · by_cases h2 : k.val ≤ 2 * n
    · rw [dif_neg h1, dif_pos h2] at h; cases h
    · rw [dif_neg h1, dif_neg h2] at h; cases h
      unfold bIdx
      rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma isInner_of_bCell (n : ℕ) (hn : 2 ≤ n) (k : Fin (4 * n - 2)) (u : Cell n)
    (h : bCell n hn k = some u) : isInner n u = true := by
  have hk := k.isLt
  unfold bCell at h
  by_cases h1 : k.val < 2 * n - 2
  · rw [dif_pos h1] at h; cases h
    simp only [isInner, decide_eq_true_eq]; omega
  · by_cases h2 : k.val ≤ 2 * n
    · rw [dif_neg h1, dif_pos h2] at h; cases h
    · rw [dif_neg h1, dif_neg h2] at h; cases h
      simp only [isInner, decide_eq_true_eq]; omega

-- Parity helper for a boolean predicate on Fin m
private def par (m : ℕ) (f : Fin m → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if h : k < m then xor (par m f k) (f ⟨k, h⟩) else par m f k

private lemma par_eq_mod (m : ℕ) (f : Fin m → Bool) (j : ℕ) (hj : j ≤ m) :
    par m f j = decide ((Finset.univ.filter (fun i : Fin m => i.val < j ∧ f i = true)).card % 2 = 1) := by
  induction j with
  | zero =>
    simp [par]
  | succ k ih =>
    have hk : k < m := by omega
    rw [par, dif_pos hk, ih (by omega)]
    have hsplit : Finset.univ.filter (fun i : Fin m => i.val < k + 1 ∧ f i = true) =
        (Finset.univ.filter (fun i : Fin m => i.val < k ∧ f i = true)) ∪
        (if f ⟨k, hk⟩ = true then {⟨k, hk⟩} else ∅) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hfk : f ⟨k, hk⟩ = true
      · simp only [hfk, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨hlt, hfx⟩
          by_cases hxk : x.val = k
          · right; exact Fin.ext hxk
          · left; exact ⟨by omega, hfx⟩
        · rintro (⟨hlt, hfx⟩ | rfl)
          · exact ⟨by omega, hfx⟩
          · exact ⟨Nat.lt_succ_self k, hfk⟩
      · have hfkb : f ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hfk
        simp only [hfkb, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hlt, hfx⟩
          refine ⟨?_, hfx⟩
          by_contra hge
          have hxk : x = ⟨k, hk⟩ := Fin.ext (show x.val = k by omega)
          rw [hxk] at hfx; exact hfk hfx
        · rintro ⟨hlt, hfx⟩; exact ⟨by omega, hfx⟩
    rw [hsplit]
    by_cases hfk : f ⟨k, hk⟩ = true
    · simp only [hfk, ↓reduceIte]
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < k ∧ f i = true)) {⟨k, hk⟩} := by
        simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hlt; exact absurd hlt (Nat.lt_irrefl k)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      cases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun i : Fin m => i.val < k ∧ f i = true)).card with
      | inl h0 => simp [h0, Nat.add_mod]
      | inr h1 => simp [h1, Nat.add_mod]
    · have hfkb : f ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hfk
      simp [hfkb]

-- Evenness of a Finset admitting a fixed-point-free involution
private lemma even_card_of_fpf_invol {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → α) (hg_mem : ∀ x ∈ s, g x ∈ s) (hg_inv : ∀ x ∈ s, g (g x) = x)
    (hg_ne : ∀ x ∈ s, g x ≠ x) : Even s.card := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h c ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hgx : g x ∈ s := hg_mem x hx
      have hne_x : g x ≠ x := hg_ne x hx
      let s' := (s.erase x).erase (g x)
      have hs'_card : s'.card + 2 = s.card := by
        have h1 : g x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hgx⟩
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one h1
        have h3 := Finset.card_erase_add_one hx
        omega
      have hs'_even : Even s'.card := ih s'.card (by omega) s'
        (fun y hy => by
          have hy1 := (Finset.mem_erase.mp hy).1
          have hy2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hys := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hg_mem y hys⟩⟩
          · intro h; apply hy2; have := congrArg g h; rwa [hg_inv y hys, hg_inv x hx] at this
          · intro h; apply hy1; have := congrArg g h; rwa [hg_inv y hys] at this)
        (fun y hy => hg_inv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy => hg_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        rfl
      obtain ⟨r, hr⟩ := hs'_even
      exact ⟨r + 1, by omega⟩
    · have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hne ⟨x, hx⟩
      subst hempty
      simp only [Finset.card_empty] at hcard
      exact ⟨0, by omega⟩

-- Extension of a quadrant's inner pairs to a full Tiling n
section Extend

variable (n : ℕ) (hn : 2 ≤ n) (t : Tiling (2 * n)) (q : Fin 2 × Fin 2)

private def isKept (u : Cell n) : Bool :=
  isInner n u &&
    decide (quadOf n (t.val (toQuad n q u)) = q) &&
    isInner n (localOf n (t.val (toQuad n q u)))

private def isHole (u : Cell n) : Bool :=
  isInner n u && !(isKept n t q u)

private def hasB (k : Fin (4 * n - 2)) : Bool :=
  match bCell n hn k with
  | some u => isHole n t q u
  | none => false

private lemma isHole_bIdx_some (u : Cell n) (hu : isHole n t q u = true) :
    ∃ k : Fin (4 * n - 2), bIdx n hn u = some k := by
  simp only [isHole, isKept, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hu
  rcases hu with ⟨hin, hnot⟩
  simp only [isInner, decide_eq_true_eq] at hin
  by_contra hnone
  have h1lt : u.1.val < 2 * n - 3 := by
    by_contra hge
    have heq : u.1.val = 2 * n - 3 := by omega
    by_cases h2 : u.2.val = 2 * n - 3
    · apply hnone; refine ⟨⟨u.1.val, by omega⟩, ?_⟩
      unfold bIdx; rw [dif_pos ⟨hin.1, h2⟩]
    · apply hnone; refine ⟨⟨4 * n - 3 - u.2.val, by omega⟩, ?_⟩
      unfold bIdx; rw [dif_neg (by omega), dif_pos ⟨heq, by omega⟩]
  have h2lt : u.2.val < 2 * n - 3 := by
    by_contra hge
    have heq : u.2.val = 2 * n - 3 := by omega
    apply hnone; refine ⟨⟨u.1.val, by omega⟩, ?_⟩
    unfold bIdx; rw [dif_pos ⟨hin.1, heq⟩]
  let w := toQuad n q u
  let v := t.val w
  have hd1 : Nat.dist v.1.val w.1.val ≤ 1 := (t.prop.2 w).2.1
  have hd2 : Nat.dist v.2.val w.2.val ≤ 1 := (t.prop.2 w).2.2
  simp only [Nat.dist] at hd1 hd2
  have hq : quadOf n v = q := by
    rcases q with ⟨q1, q2⟩
    apply Prod.ext <;> simp only [quadOf, w, toQuad] at *
    · fin_cases q1 <;> simp at hd1 ⊢ <;> omega
    · fin_cases q2 <;> simp at hd2 ⊢ <;> omega
  have hin' : isInner n (localOf n v) = true := by
    simp only [isInner, decide_eq_true_eq]
    rcases q with ⟨q1, q2⟩
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    simp only [w, toQuad] at hd1 hd2
    constructor
    · simp only [localOf]; fin_cases q1 <;> simp at hd1 ⊢ <;> split_ifs <;> omega
    · simp only [localOf]; fin_cases q2 <;> simp at hd2 ⊢ <;> split_ifs <;> omega
  rcases hnot with (h | h) | h
  · simp [isInner, hin] at h
  · exact h hq
  · rw [hin'] at h; cases h

private lemma par_end_false : par (4 * n - 2) (hasB n hn t q) (4 * n - 2) = false := by
  rw [par_eq_mod _ _ _ le_rfl]
  simp only [decide_eq_false_iff_not]
  let sHole : Finset (Cell n) := Finset.univ.filter (fun u => isHole n t q u = true)
  let sKept : Finset (Cell n) := Finset.univ.filter (fun u => isKept n t q u = true)
  let sInner : Finset (Cell n) := Finset.univ.filter (fun u => isInner n u = true)
  let dflt : Cell n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hcard_k : (Finset.univ.filter (fun i : Fin (4 * n - 2) => i.val < 4 * n - 2 ∧ hasB n hn t q i = true)).card =
      sHole.card := by
    refine Finset.card_bij (fun k _ => (bCell n hn k).getD dflt) ?_ ?_ ?_
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2.2
      unfold hasB at h
      simp only [sHole, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hbc : bCell n hn k with
      | none => simp [hbc] at h
      | some u => simpa [hbc] using h
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2.2
      have h2 := (Finset.mem_filter.mp hk₂).2.2
      unfold hasB at h1 h2
      cases hbc1 : bCell n hn k₁ with
      | none => simp [hbc1] at h1
      | some u₁ =>
        cases hbc2 : bCell n hn k₂ with
        | none => simp [hbc2] at h2
        | some u₂ =>
          simp only [hbc1, hbc2, Option.getD_some] at heq
          subst heq
          have hi1 := bIdx_bCell n hn k₁ u₁ hbc1
          have hi2 := bIdx_bCell n hn k₂ u₁ hbc2
          rw [hi1] at hi2; exact Option.some.inj hi2
    · intro u hu
      have hhu : isHole n t q u = true := (Finset.mem_filter.mp hu).2
      obtain ⟨k, hk⟩ := isHole_bIdx_some n hn t q u hhu
      have hbc := bCell_bIdx n hn u k hk
      refine ⟨k, ?_, by simp [hbc]⟩
      simp [hasB, hbc, hhu]
  rw [hcard_k]
  have hunion : sInner = sKept ∪ sHole := by
    ext u
    simp only [sInner, sKept, sHole, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      isHole, isKept, Bool.and_eq_true, Bool.not_eq_true']
    cases isInner n u <;> simp
  have hdisj : Disjoint sKept sHole := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [sKept, sHole, Finset.mem_filter, Finset.mem_univ, true_and, isHole,
      Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    rw [h1] at h2; exact Bool.false_ne_true h2.2.symm
  have hsum : sInner.card = sKept.card + sHole.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have heven_inner : Even sInner.card := by
    have hbij : sInner.card = (2 * n - 2) * (2 * n - 2) := by
      have h : sInner.card = Fintype.card (Fin (2 * n - 2) × Fin (2 * n - 2)) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun u hu =>
          (⟨u.1.val, by simp only [sInner, isInner, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu; exact hu.1⟩,
           ⟨u.2.val, by simp only [sInner, isInner, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu; exact hu.2⟩))
          (fun _ _ => Finset.mem_univ _)
          (fun u₁ _ u₂ _ h => by
            apply Prod.ext <;> apply Fin.ext
            · exact congrArg (fun p : Fin (2 * n - 2) × Fin (2 * n - 2) => p.1.val) h
            · exact congrArg (fun p : Fin (2 * n - 2) × Fin (2 * n - 2) => p.2.val) h)
          (fun p _ => ⟨(⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩),
            by simp only [sInner, isInner, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]; exact ⟨p.1.isLt, p.2.isLt⟩,
            by apply Prod.ext <;> apply Fin.ext <;> rfl⟩)
      simpa [Fintype.card_prod, Fintype.card_fin] using h
    rw [hbij]
    refine ⟨(n - 1) * (2 * n - 2), ?_⟩
    have h2 : 2 * n - 2 = (n - 1) + (n - 1) := by omega
    calc (2 * n - 2) * (2 * n - 2)
        = ((n - 1) + (n - 1)) * (2 * n - 2) := by rw [← h2]
      _ = (n - 1) * (2 * n - 2) + (n - 1) * (2 * n - 2) := add_mul _ _ _
  have heven_kept : Even sKept.card := by
    refine even_card_of_fpf_invol sKept (fun u => localOf n (t.val (toQuad n q u))) ?_ ?_ ?_
    · intro u hu
      simp only [sKept, Finset.mem_filter, Finset.mem_univ, true_and, isKept, Bool.and_eq_true,
        decide_eq_true_eq] at hu ⊢
      rcases hu with ⟨⟨hin, hq⟩, hin'⟩
      have hback : toQuad n q (localOf n (t.val (toQuad n q u))) = t.val (toQuad n q u) :=
        toQuad_of_quadOf_eq hq
      rw [hback, t.prop.1, quadOf_toQuad, localOf_toQuad]
      exact ⟨⟨hin', rfl⟩, hin⟩
    · intro u hu
      simp only [sKept, Finset.mem_filter, Finset.mem_univ, true_and, isKept, Bool.and_eq_true,
        decide_eq_true_eq] at hu
      have hback : toQuad n q (localOf n (t.val (toQuad n q u))) = t.val (toQuad n q u) :=
        toQuad_of_quadOf_eq hu.1.2
      rw [hback, t.prop.1, localOf_toQuad]
    · intro u hu heq
      simp only [sKept, Finset.mem_filter, Finset.mem_univ, true_and, isKept, Bool.and_eq_true,
        decide_eq_true_eq] at hu
      have hback : toQuad n q (localOf n (t.val (toQuad n q u))) = t.val (toQuad n q u) :=
        toQuad_of_quadOf_eq hu.1.2
      rw [heq] at hback
      exact (t.prop.2 (toQuad n q u)).1 hback.symm
  obtain ⟨a, ha⟩ := heven_inner
  obtain ⟨b, hb⟩ := heven_kept
  omega

private def extMate (u : Cell n) : Cell n :=
  if hu : isInner n u = true then
    if isKept n t q u then
      localOf n (t.val (toQuad n q u))
    else
      match bIdx n hn u with
      | some k => inC n hn k
      | none => u
  else
    let p := collarIdx n hn u (Bool.eq_false_iff.mpr hu)
    let k := p.1
    let P := par (4 * n - 2) (hasB n hn t q)
    if p.2 = false then
      if hasB n hn t q k then
        match bCell n hn k with
        | some b => b
        | none => u
      else if P k = false then
        outC n hn k
      else
        outC n hn ⟨k.val - 1, by omega⟩
    else
      if hP1 : P (k.val + 1) = true then
        if hk1 : k.val + 1 < 4 * n - 2 then
          if hasB n hn t q ⟨k.val + 1, hk1⟩ then
            outC n hn ⟨k.val + 1, hk1⟩
          else
            inC n hn ⟨k.val + 1, hk1⟩
        else u
      else if hasB n hn t q k = false then
        inC n hn k
      else
        outC n hn ⟨k.val - 1, by omega⟩

private lemma par_succ_lt (k : Fin (4 * n - 2)) :
    par (4 * n - 2) (hasB n hn t q) (k.val + 1) =
      xor (par (4 * n - 2) (hasB n hn t q) k.val) (hasB n hn t q k) := by
  rw [par, dif_pos k.isLt]

private lemma extMate_pos_of_par (k : Fin (4 * n - 2))
    (hp : par (4 * n - 2) (hasB n hn t q) k.val = true) : 0 < k.val := by
  by_contra h0
  have hk0 : k.val = 0 := by omega
  rw [hk0, par] at hp
  exact Bool.false_ne_true hp

private lemma extMate_lt_of_par_succ (k : Fin (4 * n - 2))
    (hp : par (4 * n - 2) (hasB n hn t q) (k.val + 1) = true) : k.val + 1 < 4 * n - 2 := by
  by_contra hge
  have heq : k.val + 1 = 4 * n - 2 := by omega
  rw [heq, par_end_false n hn t q] at hp
  exact Bool.false_ne_true hp

private lemma extMate_inC (k : Fin (4 * n - 2)) :
    extMate n hn t q (inC n hn k) =
      if hasB n hn t q k then
        match bCell n hn k with
        | some b => b
        | none => inC n hn k
      else if par (4 * n - 2) (hasB n hn t q) k.val = false then
        outC n hn k
      else
        outC n hn ⟨k.val - 1, by omega⟩ := by
  have hin : isInner n (inC n hn k) = false := isInner_collarCell n hn (k, false)
  have hidx : collarIdx n hn (inC n hn k) hin = (k, false) := collarIdx_collarCell n hn (k, false)
  unfold extMate
  rw [dif_neg (by rw [hin]; decide)]
  simp only [hidx, ↓reduceIte]

private lemma extMate_outC (k : Fin (4 * n - 2)) :
    extMate n hn t q (outC n hn k) =
      if hP1 : par (4 * n - 2) (hasB n hn t q) (k.val + 1) = true then
        if hk1 : k.val + 1 < 4 * n - 2 then
          if hasB n hn t q ⟨k.val + 1, hk1⟩ then
            outC n hn ⟨k.val + 1, hk1⟩
          else
            inC n hn ⟨k.val + 1, hk1⟩
        else outC n hn k
      else if hasB n hn t q k = false then
        inC n hn k
      else
        outC n hn ⟨k.val - 1, by omega⟩ := by
  have hin : isInner n (outC n hn k) = false := isInner_collarCell n hn (k, true)
  have hidx : collarIdx n hn (outC n hn k) hin = (k, true) := collarIdx_collarCell n hn (k, true)
  unfold extMate
  rw [dif_neg (by rw [hin]; decide)]
  simp only [hidx, Bool.true_eq_false, ↓reduceIte]

private lemma extMate_invol : Function.Involutive (extMate n hn t q) := by
  intro u
  by_cases hu : isInner n u = true
  · by_cases hk : isKept n t q u = true
    · have hk' : isInner n (localOf n (t.val (toQuad n q u))) = true ∧
          quadOf n (t.val (toQuad n q u)) = q := by
        simp only [isKept, Bool.and_eq_true, decide_eq_true_eq] at hk
        exact ⟨hk.2, hk.1.2⟩
      have hback : toQuad n q (localOf n (t.val (toQuad n q u))) = t.val (toQuad n q u) :=
        toQuad_of_quadOf_eq hk'.2
      have hk2 : isKept n t q (localOf n (t.val (toQuad n q u))) = true := by
        simp only [isKept, Bool.and_eq_true, decide_eq_true_eq]
        rw [hback, t.prop.1, quadOf_toQuad, localOf_toQuad]
        exact ⟨⟨hk'.1, rfl⟩, hu⟩
      calc extMate n hn t q (extMate n hn t q u)
          = extMate n hn t q (localOf n (t.val (toQuad n q u))) := by
              unfold extMate; rw [dif_pos hu, if_pos hk]
        _ = localOf n (t.val (toQuad n q (localOf n (t.val (toQuad n q u))))) := by
              unfold extMate; rw [dif_pos hk'.1, if_pos hk2]
        _ = u := by rw [hback, t.prop.1, localOf_toQuad]
    · have hhole : isHole n t q u = true := by
        simp [isHole, hu, Bool.eq_false_iff.mpr hk]
      obtain ⟨k, hbk⟩ := isHole_bIdx_some n hn t q u hhole
      have hbc : bCell n hn k = some u := bCell_bIdx n hn u k hbk
      have hhas : hasB n hn t q k = true := by simp [hasB, hbc, hhole]
      have hstep1 : extMate n hn t q u = inC n hn k := by
        unfold extMate; rw [dif_pos hu, if_neg hk, hbk]
      rw [hstep1, extMate_inC, if_pos hhas, hbc]
  · have huf : isInner n u = false := Bool.eq_false_iff.mpr hu
    have hcol := collarCell_collarIdx n hn u huf
    generalize hp : collarIdx n hn u huf = p at hcol
    rcases p with ⟨k, b⟩
    cases b
    · simp only [collarCell, Bool.false_eq_true, ↓reduceIte] at hcol
      rw [← hcol, extMate_inC]
      by_cases hhas : hasB n hn t q k = true
      · rw [if_pos hhas]
        cases hbc : bCell n hn k with
        | none => simp [hasB, hbc] at hhas
        | some v =>
          have hhole : isHole n t q v = true := by simpa [hasB, hbc] using hhas
          have hvin : isInner n v = true := isInner_of_bCell n hn k v hbc
          have hvkept : isKept n t q v = false := by
            simp only [isHole, hvin, Bool.true_and, Bool.not_eq_true'] at hhole; exact hhole
          have hidxv : bIdx n hn v = some k := bIdx_bCell n hn k v hbc
          unfold extMate
          rw [dif_pos hvin, if_neg (by rw [hvkept]; decide), hidxv]
      · rw [if_neg hhas]
        have hhasf : hasB n hn t q k = false := Bool.eq_false_iff.mpr hhas
        by_cases hpk : par (4 * n - 2) (hasB n hn t q) k.val = false
        · rw [if_pos hpk, extMate_outC]
          have hP1 : par (4 * n - 2) (hasB n hn t q) (k.val + 1) = false := by
            rw [par_succ_lt, hpk, hhasf]; rfl
          rw [dif_neg (by rw [hP1]; decide), if_pos hhasf]
        · rw [if_neg hpk]
          have hpkt : par (4 * n - 2) (hasB n hn t q) k.val = true := Bool.eq_true_of_not_eq_false hpk
          have hkpos : 0 < k.val := extMate_pos_of_par n hn t q k hpkt
          let k0 : Fin (4 * n - 2) := ⟨k.val - 1, by omega⟩
          change extMate n hn t q (outC n hn k0) = inC n hn k
          rw [extMate_outC]
          have hk01 : k0.val + 1 = k.val := by dsimp [k0]; omega
          have hP1 : par (4 * n - 2) (hasB n hn t q) (k0.val + 1) = true := by rw [hk01]; exact hpkt
          have hk1 : k0.val + 1 < 4 * n - 2 := by rw [hk01]; exact k.isLt
          rw [dif_pos hP1, dif_pos hk1]
          have hfin : (⟨k0.val + 1, hk1⟩ : Fin (4 * n - 2)) = k := Fin.ext hk01
          rw [hfin, if_neg hhas]
    · simp only [collarCell, ↓reduceIte] at hcol
      rw [← hcol, extMate_outC]
      by_cases hP1 : par (4 * n - 2) (hasB n hn t q) (k.val + 1) = true
      · have hk1 : k.val + 1 < 4 * n - 2 := extMate_lt_of_par_succ n hn t q k hP1
        rw [dif_pos hP1, dif_pos hk1]
        let k1 : Fin (4 * n - 2) := ⟨k.val + 1, hk1⟩
        by_cases hhas1 : hasB n hn t q k1 = true
        · rw [if_pos hhas1, extMate_outC]
          have hP2 : par (4 * n - 2) (hasB n hn t q) (k1.val + 1) = false := by
            rw [par_succ_lt, hP1, hhas1]; rfl
          rw [dif_neg (by rw [hP2]; decide), if_neg (by rw [hhas1]; decide)]
          exact congrArg (outC n hn) (Fin.ext (by dsimp))
        · rw [if_neg hhas1, extMate_inC, if_neg hhas1]
          rw [if_neg (by rw [hP1]; decide)]
          exact congrArg (outC n hn) (Fin.ext (by dsimp))
      · rw [dif_neg hP1]
        have hP1f : par (4 * n - 2) (hasB n hn t q) (k.val + 1) = false := Bool.eq_false_iff.mpr hP1
        by_cases hhasf : hasB n hn t q k = false
        · rw [if_pos hhasf, extMate_inC, if_neg (by rw [hhasf]; decide)]
          have hpk : par (4 * n - 2) (hasB n hn t q) k.val = false := by
            have hstep := par_succ_lt n hn t q k
            rw [hP1f, hhasf] at hstep
            cases h : par (4 * n - 2) (hasB n hn t q) k.val <;> simp [h] at hstep ⊢
          rw [if_pos hpk]
        · rw [if_neg hhasf]
          have hhast : hasB n hn t q k = true := Bool.eq_true_of_not_eq_false hhasf
          have hpkt : par (4 * n - 2) (hasB n hn t q) k.val = true := by
            have hstep := par_succ_lt n hn t q k
            rw [hP1f, hhast] at hstep
            cases h : par (4 * n - 2) (hasB n hn t q) k.val <;> simp [h] at hstep ⊢
          have hkpos : 0 < k.val := extMate_pos_of_par n hn t q k hpkt
          let k0 : Fin (4 * n - 2) := ⟨k.val - 1, by omega⟩
          change extMate n hn t q (outC n hn k0) = outC n hn k
          rw [extMate_outC]
          have hk01 : k0.val + 1 = k.val := by dsimp [k0]; omega
          have hP01 : par (4 * n - 2) (hasB n hn t q) (k0.val + 1) = true := by rw [hk01]; exact hpkt
          have hk1 : k0.val + 1 < 4 * n - 2 := by rw [hk01]; exact k.isLt
          rw [dif_pos hP01, dif_pos hk1]
          have hfin : (⟨k0.val + 1, hk1⟩ : Fin (4 * n - 2)) = k := Fin.ext hk01
          rw [hfin, if_pos hhast]

private lemma extMate_valid (u : Cell n) :
    extMate n hn t q u ≠ u ∧
    Nat.dist (extMate n hn t q u).1.val u.1.val ≤ 1 ∧
    Nat.dist (extMate n hn t q u).2.val u.2.val ≤ 1 := by
  by_cases hu : isInner n u = true
  · by_cases hk : isKept n t q u = true
    · have hstep : extMate n hn t q u = localOf n (t.val (toQuad n q u)) := by
        unfold extMate; rw [dif_pos hu, if_pos hk]
      rw [hstep]
      have hq : quadOf n (t.val (toQuad n q u)) = q := by
        simp only [isKept, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.2
      have hback : toQuad n q (localOf n (t.val (toQuad n q u))) = t.val (toQuad n q u) :=
        toQuad_of_quadOf_eq hq
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        apply (t.prop.2 (toQuad n q u)).1
        rw [← hback, heq]
      · rw [← dist_toQuad_fst n q, hback]; exact (t.prop.2 (toQuad n q u)).2.1
      · rw [← dist_toQuad_snd n q, hback]; exact (t.prop.2 (toQuad n q u)).2.2
    · have hhole : isHole n t q u = true := by simp [isHole, hu, Bool.eq_false_iff.mpr hk]
      obtain ⟨k, hbk⟩ := isHole_bIdx_some n hn t q u hhole
      have hbc : bCell n hn k = some u := bCell_bIdx n hn u k hbk
      have hstep : extMate n hn t q u = inC n hn k := by
        unfold extMate; rw [dif_pos hu, if_neg hk, hbk]
      rw [hstep]
      have hadj := adj_bCell_inC n hn k u hbc
      exact ⟨hadj.1.symm, by rw [Nat.dist_comm]; exact hadj.2.1, by rw [Nat.dist_comm]; exact hadj.2.2⟩
  · have huf : isInner n u = false := Bool.eq_false_iff.mpr hu
    have hcol := collarCell_collarIdx n hn u huf
    generalize hp : collarIdx n hn u huf = p at hcol
    rcases p with ⟨k, b⟩
    cases b
    · simp only [collarCell, Bool.false_eq_true, ↓reduceIte] at hcol
      rw [← hcol, extMate_inC]
      by_cases hhas : hasB n hn t q k = true
      · rw [if_pos hhas]
        cases hbc : bCell n hn k with
        | none => simp [hasB, hbc] at hhas
        | some v => exact adj_bCell_inC n hn k v hbc
      · rw [if_neg hhas]
        by_cases hpk : par (4 * n - 2) (hasB n hn t q) k.val = false
        · rw [if_pos hpk]
          have hadj := adj_inC_outC n hn k
          exact ⟨hadj.1.symm, by rw [Nat.dist_comm]; exact hadj.2.1, by rw [Nat.dist_comm]; exact hadj.2.2⟩
        · rw [if_neg hpk]
          have hpkt : par (4 * n - 2) (hasB n hn t q) k.val = true := Bool.eq_true_of_not_eq_false hpk
          have hkpos : 0 < k.val := extMate_pos_of_par n hn t q k hpkt
          let k0 : Fin (4 * n - 2) := ⟨k.val - 1, by omega⟩
          have hk01 : k0.val + 1 < 4 * n - 2 := by dsimp [k0]; omega
          have hfin : (⟨k0.val + 1, hk01⟩ : Fin (4 * n - 2)) = k := Fin.ext (by dsimp [k0]; omega)
          have hadj := adj_outC_inC_succ n hn k0 hk01
          rw [hfin] at hadj
          exact hadj
    · simp only [collarCell, ↓reduceIte] at hcol
      rw [← hcol, extMate_outC]
      by_cases hP1 : par (4 * n - 2) (hasB n hn t q) (k.val + 1) = true
      · have hk1 : k.val + 1 < 4 * n - 2 := extMate_lt_of_par_succ n hn t q k hP1
        rw [dif_pos hP1, dif_pos hk1]
        by_cases hhas1 : hasB n hn t q ⟨k.val + 1, hk1⟩ = true
        · rw [if_pos hhas1]
          have hadj := adj_outC_outC_succ n hn k hk1
          exact ⟨hadj.1.symm, by rw [Nat.dist_comm]; exact hadj.2.1, by rw [Nat.dist_comm]; exact hadj.2.2⟩
        · rw [if_neg hhas1]
          have hadj := adj_outC_inC_succ n hn k hk1
          exact ⟨hadj.1.symm, by rw [Nat.dist_comm]; exact hadj.2.1, by rw [Nat.dist_comm]; exact hadj.2.2⟩
      · rw [dif_neg hP1]
        by_cases hhasf : hasB n hn t q k = false
        · rw [if_pos hhasf]
          exact adj_inC_outC n hn k
        · rw [if_neg hhasf]
          have hhast : hasB n hn t q k = true := Bool.eq_true_of_not_eq_false hhasf
          have hP1f : par (4 * n - 2) (hasB n hn t q) (k.val + 1) = false := Bool.eq_false_iff.mpr hP1
          have hpkt : par (4 * n - 2) (hasB n hn t q) k.val = true := by
            have hstep := par_succ_lt n hn t q k
            rw [hP1f, hhast] at hstep
            cases h : par (4 * n - 2) (hasB n hn t q) k.val <;> simp [h] at hstep ⊢
          have hkpos : 0 < k.val := extMate_pos_of_par n hn t q k hpkt
          let k0 : Fin (4 * n - 2) := ⟨k.val - 1, by omega⟩
          have hk01 : k0.val + 1 < 4 * n - 2 := by dsimp [k0]; omega
          have hfin : (⟨k0.val + 1, hk01⟩ : Fin (4 * n - 2)) = k := Fin.ext (by dsimp [k0]; omega)
          have hadj := adj_outC_outC_succ n hn k0 hk01
          rw [hfin] at hadj
          exact hadj

private def extendQuad : Tiling n :=
  ⟨extMate n hn t q, extMate_invol n hn t q, extMate_valid n hn t q⟩

end Extend

-- Seam cells and main combinatorial inequality for n ≥ 2
private abbrev SeamCell (n : ℕ) := {w : Cell (2 * n) // isInner n (localOf n w) = false}

private lemma card_SeamCell_le (n : ℕ) (hn : 2 ≤ n) : Fintype.card (SeamCell n) ≤ 64 * n := by
  let f : SeamCell n → (Fin 2 × Fin 2) × (Fin (4 * n - 2) × Bool) :=
    fun w => (quadOf n w.val, collarIdx n hn (localOf n w.val) w.prop)
  have hf : Function.Injective f := by
    intro w₁ w₂ h
    have hq : quadOf n w₁.val = quadOf n w₂.val := congrArg Prod.fst h
    have hc : collarIdx n hn (localOf n w₁.val) w₁.prop = collarIdx n hn (localOf n w₂.val) w₂.prop :=
      congrArg Prod.snd h
    have hl : localOf n w₁.val = localOf n w₂.val := by
      have := congrArg (collarCell n hn) hc
      rwa [collarCell_collarIdx, collarCell_collarIdx] at this
    apply Subtype.ext
    rw [← toQuad_quadOf_localOf n w₁.val, ← toQuad_quadOf_localOf n w₂.val, hq, hl]
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
  omega

private lemma tilingCount_double_le (n : ℕ) :
    tilingCount (2 * n) ≤ 8 ^ (64 * n) * (tilingCount n) ^ 4 := by
  by_cases h0 : n = 0
  · subst h0; simp [tilingCount_zero]
  by_cases h1 : n = 1
  · subst h1; simpa using tilingCount_two_le
  have hn : 2 ≤ n := by omega
  let encode : Tiling (2 * n) → (SeamCell n → Dir) × (Fin 2 × Fin 2 → Tiling n) :=
    fun t =>
      (fun w => toDir w.val (t.val w.val) (t.prop.2 w.val).1 (t.prop.2 w.val).2.1 (t.prop.2 w.val).2.2,
       fun q => extendQuad n hn t q)
  have hinj : Function.Injective encode := by
    intro t₁ t₂ h
    have hseam : ∀ w : SeamCell n, t₁.val w.val = t₂.val w.val := fun w => by
      have hw : toDir w.val (t₁.val w.val) (t₁.prop.2 w.val).1 (t₁.prop.2 w.val).2.1 (t₁.prop.2 w.val).2.2 =
          toDir w.val (t₂.val w.val) (t₂.prop.2 w.val).1 (t₂.prop.2 w.val).2.1 (t₂.prop.2 w.val).2.2 :=
        congrFun (congrArg Prod.fst h) w
      exact toDir_inj hw
    have hquad : ∀ q : Fin 2 × Fin 2, extMate n hn t₁ q = extMate n hn t₂ q := fun q =>
      congrArg Subtype.val (congrFun (congrArg Prod.snd h) q)
    apply Subtype.ext
    funext w
    by_cases hwin : isInner n (localOf n w) = false
    · exact hseam ⟨w, hwin⟩
    · have hwinT : isInner n (localOf n w) = true := Bool.eq_true_of_not_eq_false hwin
      by_cases hv1 : isInner n (localOf n (t₁.val w)) = false
      · have heq := hseam ⟨t₁.val w, hv1⟩
        rw [t₁.prop.1] at heq
        have h2 := congrArg t₂.val heq
        rw [t₂.prop.1] at h2
        exact h2.symm
      · have hv1T : isInner n (localOf n (t₁.val w)) = true := Bool.eq_true_of_not_eq_false hv1
        have hsameQuad : ∀ (v : Cell (2 * n)), isInner n (localOf n v) = true →
            Nat.dist v.1.val w.1.val ≤ 1 → Nat.dist v.2.val w.2.val ≤ 1 →
            quadOf n v = quadOf n w := by
          intro v hv hd1 hd2
          simp only [Nat.dist] at hd1 hd2
          have hw1 := w.1.isLt; have hw2 := w.2.isLt
          have hv1a := v.1.isLt; have hv2a := v.2.isLt
          have hwi : (localOf n w).1.val < 2 * n - 2 ∧ (localOf n w).2.val < 2 * n - 2 := by
            simpa [isInner] using hwinT
          have hvi : (localOf n v).1.val < 2 * n - 2 ∧ (localOf n v).2.val < 2 * n - 2 := by
            simpa [isInner] using hv
          rcases hwi with ⟨hw1', hw2'⟩; rcases hvi with ⟨hv1', hv2'⟩
          dsimp [localOf] at hw1' hw2' hv1' hv2'
          have heq1 : (v.1.val < 2 * n) ↔ (w.1.val < 2 * n) := by
            split_ifs at hw1' hv1' <;> omega
          have heq2 : (v.2.val < 2 * n) ↔ (w.2.val < 2 * n) := by
            split_ifs at hw2' hv2' <;> omega
          apply Prod.ext <;> simp only [quadOf]
          · by_cases hlt : w.1.val < 2 * n
            · simp [hlt, heq1.mpr hlt]
            · simp [hlt, mt heq1.mp hlt]
          · by_cases hlt : w.2.val < 2 * n
            · simp [hlt, heq2.mpr hlt]
            · simp [hlt, mt heq2.mp hlt]
        have hq1 : quadOf n (t₁.val w) = quadOf n w :=
          hsameQuad (t₁.val w) hv1T (t₁.prop.2 w).2.1 (t₁.prop.2 w).2.2
        let q := quadOf n w
        let u := localOf n w
        have hw_eq : toQuad n q u = w := toQuad_quadOf_localOf n w
        have hkept1 : isKept n t₁ q u = true := by
          simp only [isKept, Bool.and_eq_true, decide_eq_true_eq, hw_eq]
          exact ⟨⟨hwinT, hq1⟩, hv1T⟩
        have hv2T : isInner n (localOf n (t₂.val w)) = true := by
          by_contra hv2
          have hv2f : isInner n (localOf n (t₂.val w)) = false := Bool.eq_false_iff.mpr hv2
          have heq := hseam ⟨t₂.val w, hv2f⟩
          rw [t₂.prop.1] at heq
          have h12 := congrArg t₁.val heq
          rw [t₁.prop.1] at h12
          rw [← h12] at hv1T
          exact Bool.false_ne_true (hv2f.symm.trans hv1T)
        have hq2 : quadOf n (t₂.val w) = q :=
          hsameQuad (t₂.val w) hv2T (t₂.prop.2 w).2.1 (t₂.prop.2 w).2.2
        have hkept2 : isKept n t₂ q u = true := by
          simp only [isKept, Bool.and_eq_true, decide_eq_true_eq, hw_eq]
          exact ⟨⟨hwinT, hq2⟩, hv2T⟩
        have hext := congrFun (hquad q) u
        unfold extMate at hext
        rw [dif_pos hwinT, if_pos hkept1, dif_pos hwinT, if_pos hkept2, hw_eq] at hext
        rw [← toQuad_quadOf_localOf n (t₁.val w), ← toQuad_quadOf_localOf n (t₂.val w), hq1, hq2, hext]
  have hcard : Nat.card (Tiling (2 * n)) ≤
      Nat.card ((SeamCell n → Dir) × (Fin 2 × Fin 2 → Tiling n)) :=
    Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := SeamCell n → Dir),
      Fintype.card_fun, card_Dir] at hcard
  have hqcard : Nat.card (Fin 2 × Fin 2 → Tiling n) = (tilingCount n) ^ 4 := by
    rw [Nat.card_fun, show Nat.card (Fin 2 × Fin 2) = 4 by rw [Nat.card_eq_fintype_card]; decide]
    rfl
  rw [hqcard] at hcard
  calc tilingCount (2 * n) = Nat.card (Tiling (2 * n)) := rfl
    _ ≤ 8 ^ Fintype.card (SeamCell n) * (tilingCount n) ^ 4 := hcard
    _ ≤ 8 ^ (64 * n) * (tilingCount n) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (card_SeamCell_le n hn))

end OMA.P_oeis_a239273_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a239273_R1_H2_R1.H2 := by
  intro n
  have hpos1 : (0 : ℝ) < (OMA.S_oeis_a239273.tilingCount n : ℝ) := by
    exact_mod_cast OMA.P_oeis_a239273_R1_H2_R1_H2.tilingCount_pos n
  have hpos2 : (0 : ℝ) < (OMA.S_oeis_a239273.tilingCount (2 * n) : ℝ) := by
    exact_mod_cast OMA.P_oeis_a239273_R1_H2_R1_H2.tilingCount_pos (2 * n)
  have hnat : (OMA.S_oeis_a239273.tilingCount (2 * n) : ℝ) ≤
      ((8 : ℝ) ^ (64 * n)) * (OMA.S_oeis_a239273.tilingCount n : ℝ) ^ 4 := by
    exact_mod_cast OMA.P_oeis_a239273_R1_H2_R1_H2.tilingCount_double_le n
  have hlog := Real.log_le_log hpos2 hnat
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith
