import OMAStatements.S_mo_241616
namespace OMA.P_mo_241616

open OMA.S_mo_241616

section BasicTangle

lemma append_assoc {a b c d : ℕ}
    (t₁ : MorseTangle a b) (t₂ : MorseTangle b c) (t₃ : MorseTangle c d) :
    (t₁.append t₂).append t₃ = t₁.append (t₂.append t₃) := by
  induction t₁ with
  | nil _ => rfl
  | cons s rest ih => simp [MorseTangle.append, ih]

lemma append_nil {a b : ℕ} (t : MorseTangle a b) : t.append (.nil b) = t := by
  induction t with
  | nil _ => rfl
  | cons s rest ih => simp [MorseTangle.append, ih]

lemma crossingCount_append {a b c : ℕ} (t₁ : MorseTangle a b) (t₂ : MorseTangle b c) :
    crossingCount (t₁.append t₂) = crossingCount t₁ + crossingCount t₂ := by
  induction t₁ with
  | nil _ => simp [MorseTangle.append, crossingCount]
  | cons s rest ih => simp [MorseTangle.append, crossingCount, ih, Nat.add_assoc]

lemma traceComponents_append {a b c : ℕ} (t₁ : MorseTangle a b) (t₂ : MorseTangle b c)
    (p : ℕ → ℕ) (k : ℕ) :
    traceComponents (t₁.append t₂) p k =
      let pc := traceComponents t₁ p k
      traceComponents t₂ pc.1 pc.2 := by
  induction t₁ generalizing p k with
  | nil _ => rfl
  | cons s rest ih => exact ih t₂ _ _

lemma reidemeisterEq_refl (D : LinkDiagram) : ReidemeisterEq D D :=
  Relation.EqvGen.refl D

lemma reidemeisterEq_symm {D₁ D₂ : LinkDiagram} (h : ReidemeisterEq D₁ D₂) :
    ReidemeisterEq D₂ D₁ :=
  Relation.EqvGen.symm D₁ D₂ h

lemma reidemeisterEq_trans {D₁ D₂ D₃ : LinkDiagram}
    (h₁ : ReidemeisterEq D₁ D₂) (h₂ : ReidemeisterEq D₂ D₃) :
    ReidemeisterEq D₁ D₃ :=
  Relation.EqvGen.trans D₁ D₂ D₃ h₁ h₂

lemma reidemeisterEq_local {a b : ℕ} (pre : MorseTangle 0 a)
    {u v : MorseTangle a b} (suf : MorseTangle b 0) (h : LocalStep u v) :
    ReidemeisterEq (pre.append (u.append suf)) (pre.append (v.append suf)) :=
  Relation.EqvGen.rel _ _ (RStep.mk pre suf h)

lemma minCrossing_le_of_eq {D D' : LinkDiagram} (h : ReidemeisterEq D D') :
    minCrossing D ≤ crossingCount D' :=
  Nat.sInf_le ⟨D', h, rfl⟩

lemma exists_minCrossing (D : LinkDiagram) :
    ∃ D' : LinkDiagram, ReidemeisterEq D D' ∧ crossingCount D' = minCrossing D :=
  Nat.sInf_mem (s := {m : ℕ | ∃ D' : LinkDiagram, ReidemeisterEq D D' ∧ crossingCount D' = m})
    ⟨crossingCount D, D, reidemeisterEq_refl D, rfl⟩

end BasicTangle

section Fox3

def delete2 (k i : ℕ) (_hi : i ≤ k) (v : Fin (k + 2) → ZMod 3) : Fin k → ZMod 3 :=
  fun x => v ⟨shiftUp2 i x.val, by unfold shiftUp2; split_ifs <;> omega⟩

def insert2 (k i : ℕ) (_hi : i ≤ k) (c : ZMod 3) (v : Fin k → ZMod 3) :
    Fin (k + 2) → ZMod 3 :=
  fun x =>
    if h1 : x.val = i then c
    else if h2 : x.val = i + 1 then c
    else v ⟨shiftDown2 i x.val, by unfold shiftDown2; split_ifs <;> omega⟩

def crossColor (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (v : Fin k → ZMod 3) :
    Fin k → ZMod 3 :=
  fun x =>
    if x.val = i then
      if pos then 2 * v ⟨i, by omega⟩ - v ⟨i + 1, by omega⟩
      else v ⟨i + 1, by omega⟩
    else if x.val = i + 1 then
      if pos then v ⟨i, by omega⟩
      else 2 * v ⟨i + 1, by omega⟩ - v ⟨i, by omega⟩
    else v x

lemma delete2_lt {k i x : ℕ} (hi : i ≤ k) (hx : x < k) (hxi : x < i)
    (v : Fin (k + 2) → ZMod 3) :
    delete2 k i hi v ⟨x, hx⟩ = v ⟨x, by omega⟩ := by
  simp [delete2, shiftUp2, hxi]

lemma delete2_ge {k i x : ℕ} (hi : i ≤ k) (hx : x < k) (hxi : i ≤ x)
    (v : Fin (k + 2) → ZMod 3) :
    delete2 k i hi v ⟨x, hx⟩ = v ⟨x + 2, by omega⟩ := by
  have h : ¬ (x < i) := by omega
  simp [delete2, shiftUp2, h]

lemma insert2_left {k i : ℕ} (hi : i ≤ k) (c : ZMod 3) (v : Fin k → ZMod 3)
    (h : i < k + 2) : insert2 k i hi c v ⟨i, h⟩ = c := by
  simp [insert2]

lemma insert2_right {k i : ℕ} (hi : i ≤ k) (c : ZMod 3) (v : Fin k → ZMod 3)
    (h : i + 1 < k + 2) : insert2 k i hi c v ⟨i + 1, h⟩ = c := by
  simp [insert2]

lemma insert2_lt {k i x : ℕ} (hi : i ≤ k) (hx : x < k + 2) (hxi : x < i)
    (c : ZMod 3) (v : Fin k → ZMod 3) :
    insert2 k i hi c v ⟨x, hx⟩ = v ⟨x, by omega⟩ := by
  have h1 : x ≠ i := by omega
  have h2 : x ≠ i + 1 := by omega
  simp [insert2, shiftDown2, h1, h2, hxi]

lemma insert2_gt {k i x : ℕ} (hi : i ≤ k) (hx : x < k + 2) (hxi : i + 2 ≤ x)
    (c : ZMod 3) (v : Fin k → ZMod 3) :
    insert2 k i hi c v ⟨x, hx⟩ = v ⟨x - 2, by omega⟩ := by
  have h1 : x ≠ i := by omega
  have h2 : x ≠ i + 1 := by omega
  have h3 : ¬ (x < i) := by omega
  simp [insert2, shiftDown2, h1, h2, h3]

lemma crossColor_true_left {k i : ℕ} (hi : i + 2 ≤ k) (v : Fin k → ZMod 3) (h : i < k) :
    crossColor true k i hi v ⟨i, h⟩ = 2 * v ⟨i, by omega⟩ - v ⟨i + 1, by omega⟩ := by
  simp [crossColor]

lemma crossColor_true_right {k i : ℕ} (hi : i + 2 ≤ k) (v : Fin k → ZMod 3) (h : i + 1 < k) :
    crossColor true k i hi v ⟨i + 1, h⟩ = v ⟨i, by omega⟩ := by
  simp [crossColor]

lemma crossColor_false_left {k i : ℕ} (hi : i + 2 ≤ k) (v : Fin k → ZMod 3) (h : i < k) :
    crossColor false k i hi v ⟨i, h⟩ = v ⟨i + 1, by omega⟩ := by
  simp [crossColor]

lemma crossColor_false_right {k i : ℕ} (hi : i + 2 ≤ k) (v : Fin k → ZMod 3) (h : i + 1 < k) :
    crossColor false k i hi v ⟨i + 1, h⟩ = 2 * v ⟨i + 1, by omega⟩ - v ⟨i, by omega⟩ := by
  simp [crossColor]

lemma crossColor_other {pos : Bool} {k i x : ℕ} (hi : i + 2 ≤ k) (hx : x < k)
    (h1 : x ≠ i) (h2 : x ≠ i + 1) (v : Fin k → ZMod 3) :
    crossColor pos k i hi v ⟨x, hx⟩ = v ⟨x, hx⟩ := by
  simp [crossColor, h1, h2]

lemma delete2_insert2 (k i : ℕ) (hi : i ≤ k) (c : ZMod 3) (v : Fin k → ZMod 3) :
    delete2 k i hi (insert2 k i hi c v) = v := by
  funext ⟨x, hx⟩
  by_cases hxi : x < i
  · rw [delete2_lt hi hx hxi, insert2_lt hi _ hxi]
  · rw [delete2_ge hi hx (by omega), insert2_gt hi _ (by omega)]
    exact congrArg _ (Fin.ext (by dsimp; omega))

lemma insert2_delete2 (k i : ℕ) (hi : i ≤ k) (v : Fin (k + 2) → ZMod 3)
    (h : v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩) :
    insert2 k i hi (v ⟨i, by omega⟩) (delete2 k i hi v) = v := by
  funext ⟨x, hx⟩
  by_cases h1 : x = i
  · subst h1; exact insert2_left hi _ _ _
  · by_cases h2 : x = i + 1
    · subst h2; rw [insert2_right hi _ _ _, h]
    · by_cases h3 : x < i
      · rw [insert2_lt hi hx h3, delete2_lt hi _ h3]
      · rw [insert2_gt hi hx (by omega), delete2_ge hi _ (by omega)]
        exact congrArg _ (Fin.ext (by dsimp; omega))

lemma crossColor_inv (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (v : Fin k → ZMod 3) :
    crossColor (!pos) k i hi (crossColor pos k i hi v) = v := by
  funext ⟨x, hx⟩
  by_cases h1 : x = i
  · subst h1
    cases pos
    · simp only [Bool.not_false, crossColor_true_left, crossColor_false_left,
        crossColor_false_right]; ring
    · simp only [Bool.not_true, crossColor_false_left, crossColor_true_right]
  · by_cases h2 : x = i + 1
    · subst h2
      cases pos
      · simp only [Bool.not_false, crossColor_true_right, crossColor_false_left]
      · simp only [Bool.not_true, crossColor_false_right, crossColor_true_left,
          crossColor_true_right]; ring
    · rw [crossColor_other hi hx h1 h2, crossColor_other hi hx h1 h2]

lemma crossColor_three_eq (k i : ℕ) (hi : i + 2 ≤ k) (v : Fin k → ZMod 3) :
    crossColor false k i hi (crossColor false k i hi (crossColor false k i hi v)) = v := by
  have h1 : ∀ a b : ZMod 3, 2 * (2 * b - a) - b = a := by decide
  have h2 : ∀ a b : ZMod 3, 2 * (2 * (2 * b - a) - b) - (2 * b - a) = b := by decide
  funext ⟨x, hx⟩
  by_cases hx0 : x = i
  · subst hx0
    simp only [crossColor_false_left, crossColor_false_right]
    exact h1 _ _
  · by_cases hx1 : x = i + 1
    · subst hx1
      simp only [crossColor_false_left, crossColor_false_right]
      exact h2 _ _
    · rw [crossColor_other hi hx hx0 hx1, crossColor_other hi hx hx0 hx1,
        crossColor_other hi hx hx0 hx1]

lemma crossColor_r3 (pos : Bool) (k i : ℕ) (hi : i + 3 ≤ k) (v : Fin k → ZMod 3) :
    crossColor pos k i (Nat.le_of_succ_le hi)
      (crossColor pos k (i + 1) hi
        (crossColor pos k i (Nat.le_of_succ_le hi) v)) =
    crossColor pos k (i + 1) hi
      (crossColor pos k i (Nat.le_of_succ_le hi)
        (crossColor pos k (i + 1) hi v)) := by
  funext ⟨x, hx⟩
  have h01 : i ≠ i + 1 := by omega
  have h02 : i ≠ i + 2 := by omega
  have h10 : i + 1 ≠ i := by omega
  have h12 : i + 1 ≠ i + 2 := by omega
  have h20 : i + 2 ≠ i := by omega
  have h21 : i + 2 ≠ i + 1 := by omega
  by_cases hx0 : x = i
  · subst hx0
    cases pos
    · rw [crossColor_false_left, crossColor_false_left, crossColor_other _ _ h20 h21,
        crossColor_other _ _ h01 h02, crossColor_false_left, crossColor_false_left]
    · rw [crossColor_true_left, crossColor_other _ _ h01 h02, crossColor_true_left,
        crossColor_true_left, crossColor_true_right, crossColor_other _ _ h20 h21,
        crossColor_other _ _ h01 h02, crossColor_true_left, crossColor_other _ _ h01 h02,
        crossColor_true_left]
      ring
  · by_cases hx1 : x = i + 1
    · subst hx1
      cases pos
      · rw [crossColor_false_right, crossColor_false_left, crossColor_other _ _ h20 h21,
          crossColor_other _ _ h01 h02, crossColor_false_left, crossColor_false_left,
          crossColor_other _ _ (by omega) (by omega), crossColor_false_right]
      · rw [crossColor_true_right, crossColor_other _ _ h01 h02, crossColor_true_left,
          crossColor_true_left, crossColor_true_right, crossColor_other _ _ h01 h02,
          crossColor_other _ _ (by omega) (by omega), crossColor_true_right]
    · by_cases hx2 : x = i + 2
      · subst hx2
        cases pos
        · rw [crossColor_other _ _ h20 h21, crossColor_false_right, crossColor_other _ _ h20 h21,
            crossColor_false_right, crossColor_false_right, crossColor_other _ _ h20 h21,
            crossColor_false_right, crossColor_false_right, crossColor_other _ _ h01 h02,
            crossColor_false_left]
          ring
        · rw [crossColor_other _ _ h20 h21, crossColor_true_right, crossColor_true_right,
            crossColor_true_right, crossColor_true_right, crossColor_other _ _ h01 h02]
      · rw [crossColor_other _ _ hx0 hx1, crossColor_other _ _ hx1 hx2,
          crossColor_other _ _ hx0 hx1, crossColor_other _ _ hx1 hx2,
          crossColor_other _ _ hx0 hx1, crossColor_other _ _ hx1 hx2]

def fox3Step : ∀ {a b : ℕ}, Slice a b → ((Fin a → ZMod 3) → ℕ) → ((Fin b → ZMod 3) → ℕ)
  | _, _, .cup k i hi, f =>
    fun v => if v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩ then f (delete2 k i hi v) else 0
  | _, _, .cap k i hi, f =>
    fun v => ∑ c : ZMod 3, f (insert2 k i hi c v)
  | _, _, .cross pos k i hi, f =>
    fun v => f (crossColor (!pos) k i hi v)

def fox3Eval : ∀ {a b : ℕ}, MorseTangle a b → ((Fin a → ZMod 3) → ℕ) → ((Fin b → ZMod 3) → ℕ)
  | _, _, .nil _, f => f
  | _, _, .cons s rest, f => fox3Eval rest (fox3Step s f)

lemma fox3Eval_append {a b c : ℕ} (t₁ : MorseTangle a b) (t₂ : MorseTangle b c)
    (f : (Fin a → ZMod 3) → ℕ) :
    fox3Eval (t₁.append t₂) f = fox3Eval t₂ (fox3Eval t₁ f) := by
  induction t₁ with
  | nil _ => rfl
  | cons s rest ih => exact ih t₂ _

def fox3Total (D : LinkDiagram) : ℕ :=
  fox3Eval D (fun _ => 1) Fin.elim0

private lemma fox3_snakeL (k i : ℕ) (hi : i + 1 ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cap k (i + 1) hi) (fox3Step (.cup k i (Nat.le_of_succ_le hi)) f) = f := by
  funext w
  simp only [fox3Step]
  have hterm : ∀ c : ZMod 3,
      (if insert2 k (i + 1) hi c w ⟨i, by omega⟩ = insert2 k (i + 1) hi c w ⟨i + 1, by omega⟩
       then f (delete2 k i (Nat.le_of_succ_le hi) (insert2 k (i + 1) hi c w)) else 0) =
      (if w ⟨i, by omega⟩ = c then f w else 0) := by
    intro c
    rw [insert2_lt hi _ (by omega), insert2_left hi]
    split_ifs with hc
    · congr 1; funext ⟨x, hx⟩
      by_cases h1 : x < i
      · rw [delete2_lt _ hx h1, insert2_lt _ _ (by omega)]
      · by_cases h2 : x = i
        · subst h2; rw [delete2_ge _ hx (by omega), insert2_right _ _ _ _, hc]
        · rw [delete2_ge _ hx (by omega), insert2_gt _ _ (by omega)]
          exact congrArg _ (Fin.ext (by dsimp; omega))
    · rfl
  simp [hterm]

private lemma fox3_snakeR (k i : ℕ) (hi : i + 1 ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cap k i (Nat.le_of_succ_le hi)) (fox3Step (.cup k (i + 1) hi) f) = f := by
  funext w
  simp only [fox3Step]
  have hterm : ∀ c : ZMod 3,
      (if insert2 k i (Nat.le_of_succ_le hi) c w ⟨i + 1, by omega⟩ =
          insert2 k i (Nat.le_of_succ_le hi) c w ⟨i + 2, by omega⟩
       then f (delete2 k (i + 1) hi (insert2 k i (Nat.le_of_succ_le hi) c w)) else 0) =
      (if c = w ⟨i, by omega⟩ then f w else 0) := by
    intro c
    rw [insert2_right _ _ _ _, insert2_gt _ _ (by omega)]
    have heq : (⟨i + 2 - 2, by omega⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    split_ifs with hc
    · congr 1; funext ⟨x, hx⟩
      by_cases h1 : x < i
      · rw [delete2_lt _ hx (by omega), insert2_lt _ _ h1]
      · by_cases h2 : x = i
        · subst h2; rw [delete2_lt _ hx (by omega), insert2_left _ _ _ _, hc]
        · rw [delete2_ge _ hx (by omega), insert2_gt _ _ (by omega)]
          exact congrArg _ (Fin.ext (by dsimp; omega))
    · rfl
  simp [hterm]

private lemma fox3_farCupCup (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k)
    (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cup (k + 2) (j + 2) (Nat.add_le_add_right hj 2))
      (fox3Step (.cup k i (Nat.le_trans hij hj)) f) =
    fox3Step (.cup (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)))
      (fox3Step (.cup k j hj) f) := by
  funext w
  simp only [fox3Step]
  rw [delete2_lt _ _ (by omega), delete2_lt _ _ (by omega),
    delete2_ge _ _ (by omega), delete2_ge _ _ (by omega)]
  by_cases ha : w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩ <;>
    by_cases hb : w ⟨j + 2, by omega⟩ = w ⟨j + 2 + 1, by omega⟩ <;>
    simp only [ha, hb, ↓reduceIte]
  congr 1; funext ⟨x, hx⟩
  by_cases h1 : x < i
  · rw [delete2_lt _ hx h1, delete2_lt _ _ (by omega), delete2_lt _ hx (by omega),
      delete2_lt _ _ h1]
  · by_cases h2 : x < j
    · rw [delete2_ge _ hx (by omega), delete2_lt _ _ (by omega), delete2_lt _ hx h2,
        delete2_ge _ _ (by omega)]
    · rw [delete2_ge _ hx (by omega), delete2_ge _ _ (by omega), delete2_ge _ hx (by omega),
        delete2_ge _ _ (by omega)]

private lemma fox3_farCapCap (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k)
    (f : (Fin (k + 4) → ZMod 3) → ℕ) :
    fox3Step (.cap k i (Nat.le_trans hij hj))
      (fox3Step (.cap (k + 2) (j + 2) (Nat.add_le_add_right hj 2)) f) =
    fox3Step (.cap k j hj)
      (fox3Step (.cap (k + 2) i (Nat.le_trans (Nat.le_trans hij hj)
        (Nat.le_add_right k 2))) f) := by
  funext w
  simp only [fox3Step]
  rw [Finset.sum_comm]
  congr 1; funext c₁; congr 1; funext c₂
  congr 1; funext ⟨x, hx⟩
  by_cases h1 : x < i
  · rw [insert2_lt _ hx (by omega), insert2_lt _ _ h1, insert2_lt _ hx h1,
      insert2_lt _ _ (by omega)]
  · by_cases h2 : x = i
    · subst h2; rw [insert2_lt _ hx (by omega), insert2_left, insert2_left]
    · by_cases h3 : x = i + 1
      · subst h3; rw [insert2_lt _ hx (by omega), insert2_right, insert2_right]
      · by_cases h4 : x < j + 2
        · rw [insert2_lt _ hx h4, insert2_gt _ _ (by omega), insert2_gt _ hx (by omega),
            insert2_lt _ _ (by omega)]
        · by_cases h5 : x = j + 2
          · subst h5; rw [insert2_left, insert2_gt _ hx (by omega)]
            have heq : (⟨j + 2 - 2, by omega⟩ : Fin (k + 2)) = ⟨j, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq, insert2_left]
          · by_cases h6 : x = j + 3
            · subst h6; rw [insert2_right, insert2_gt _ hx (by omega)]
              have heq : (⟨j + 3 - 2, by omega⟩ : Fin (k + 2)) = ⟨j + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq, insert2_right]
            · rw [insert2_gt _ hx (by omega), insert2_gt _ _ (by omega),
                insert2_gt _ hx (by omega), insert2_gt _ _ (by omega)]

private lemma fox3_farCupCapL (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k)
    (f : (Fin (k + 2) → ZMod 3) → ℕ) :
    fox3Step (.cap (k + 2) (j + 2) (Nat.add_le_add_right hj 2))
      (fox3Step (.cup (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2))) f) =
    fox3Step (.cup k i (Nat.le_trans hij hj)) (fox3Step (.cap k j hj) f) := by
  funext w
  simp only [fox3Step]
  have hins : ∀ c : ZMod 3,
      insert2 (k + 2) (j + 2) (Nat.add_le_add_right hj 2) c w ⟨i, by omega⟩ = w ⟨i, by omega⟩ ∧
      insert2 (k + 2) (j + 2) (Nat.add_le_add_right hj 2) c w ⟨i + 1, by omega⟩ =
        w ⟨i + 1, by omega⟩ := fun c =>
    ⟨insert2_lt _ _ (by omega) c w, insert2_lt _ _ (by omega) c w⟩
  by_cases hw : w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩
  · simp only [hw, ↓reduceIte]
    congr 1; funext c
    rw [(hins c).1, (hins c).2]
    simp only [hw, ↓reduceIte]
    congr 1; funext ⟨x, hx⟩
    by_cases h1 : x < i
    · rw [delete2_lt _ hx h1, insert2_lt _ _ (by omega), insert2_lt _ hx (by omega),
        delete2_lt _ _ h1]
    · by_cases h2 : x < j
      · rw [delete2_ge _ hx (by omega), insert2_lt _ _ (by omega), insert2_lt _ hx h2,
          delete2_ge _ _ (by omega)]
      · by_cases h3 : x = j
        · subst h3; rw [delete2_ge _ hx (by omega), insert2_left, insert2_left]
        · by_cases h4 : x = j + 1
          · subst h4; rw [delete2_ge _ hx (by omega), insert2_right, insert2_right]
          · rw [delete2_ge _ hx (by omega), insert2_gt _ _ (by omega), insert2_gt _ hx (by omega),
              delete2_ge _ _ (by omega)]
            exact congrArg _ (Fin.ext (by dsimp; omega))
  · simp only [hw, ↓reduceIte]
    apply Finset.sum_eq_zero; intro c _
    rw [(hins c).1, (hins c).2]
    simp [hw]

private lemma fox3_farCupCapR (k i j : ℕ) (hji : j ≤ i) (hi : i ≤ k)
    (f : (Fin (k + 2) → ZMod 3) → ℕ) :
    fox3Step (.cap (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)))
      (fox3Step (.cup (k + 2) (i + 2) (Nat.add_le_add_right hi 2)) f) =
    fox3Step (.cup k i hi) (fox3Step (.cap k j (Nat.le_trans hji hi)) f) := by
  funext w
  simp only [fox3Step]
  have hins : ∀ c : ZMod 3,
      insert2 (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2))
          c w ⟨i + 2, by omega⟩ = w ⟨i, by omega⟩ ∧
      insert2 (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2))
          c w ⟨i + 3, by omega⟩ = w ⟨i + 1, by omega⟩ := by
    intro c
    constructor
    · rw [insert2_gt _ _ (by omega)]; exact congrArg _ (Fin.ext (by dsimp; omega))
    · rw [insert2_gt _ _ (by omega)]; exact congrArg _ (Fin.ext (by dsimp; omega))
  by_cases hw : w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩
  · simp only [hw, ↓reduceIte]
    congr 1; funext c
    rw [(hins c).1, (hins c).2]
    simp only [hw, ↓reduceIte]
    congr 1; funext ⟨x, hx⟩
    by_cases h1 : x < j
    · rw [delete2_lt _ hx (by omega), insert2_lt _ _ h1, insert2_lt _ hx h1,
        delete2_lt _ _ (by omega)]
    · by_cases h2 : x = j
      · subst h2; rw [delete2_lt _ hx (by omega), insert2_left, insert2_left]
      · by_cases h3 : x = j + 1
        · subst h3; rw [delete2_lt _ hx (by omega), insert2_right, insert2_right]
        · by_cases h4 : x < i + 2
          · rw [delete2_lt _ hx h4, insert2_gt _ _ (by omega), insert2_gt _ hx (by omega),
              delete2_lt _ _ (by omega)]
          · rw [delete2_ge _ hx (by omega), insert2_gt _ _ (by omega), insert2_gt _ hx (by omega),
              delete2_ge _ _ (by omega)]
            exact congrArg _ (Fin.ext (by dsimp; omega))
  · simp only [hw, ↓reduceIte]
    apply Finset.sum_eq_zero; intro c _
    rw [(hins c).1, (hins c).2]
    simp [hw]

private lemma fox3_farCupCrossL (pos : Bool) (k i j : ℕ) (hij : i ≤ j) (hj : j + 2 ≤ k)
    (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cross pos (k + 2) (j + 2) (Nat.add_le_add_right hj 2))
      (fox3Step (.cup k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj))) f) =
    fox3Step (.cup k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
      (fox3Step (.cross pos k j hj) f) := by
  funext w
  simp only [fox3Step]
  rw [crossColor_other _ _ (by omega) (by omega), crossColor_other _ _ (by omega) (by omega)]
  split_ifs
  · congr 1; funext ⟨x, hx⟩
    by_cases h1 : x = j
    · subst h1
      cases pos <;> simp only [Bool.not_true, Bool.not_false]
      · rw [delete2_ge _ hx (by omega), crossColor_true_left, crossColor_true_left,
          delete2_ge _ _ (by omega), delete2_ge _ _ (by omega)]
      · rw [delete2_ge _ hx (by omega), crossColor_false_left, crossColor_false_left,
          delete2_ge _ _ (by omega)]
    · by_cases h2 : x = j + 1
      · subst h2
        cases pos <;> simp only [Bool.not_true, Bool.not_false]
        · rw [delete2_ge _ hx (by omega), crossColor_true_right, crossColor_true_right,
            delete2_ge _ _ (by omega)]
        · rw [delete2_ge _ hx (by omega), crossColor_false_right, crossColor_false_right,
            delete2_ge _ _ (by omega), delete2_ge _ _ (by omega)]
      · rw [crossColor_other _ hx h1 h2]
        by_cases h3 : x < i
        · rw [delete2_lt _ hx h3, crossColor_other _ _ (by omega) (by omega), delete2_lt _ hx h3]
        · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
            delete2_ge _ hx (by omega)]
  · rfl

private lemma fox3_farCupCrossR (pos : Bool) (k i j : ℕ) (hji : j + 2 ≤ i) (hi : i ≤ k)
    (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cross pos (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)))
      (fox3Step (.cup k i hi) f) =
    fox3Step (.cup k i hi) (fox3Step (.cross pos k j (Nat.le_trans hji hi)) f) := by
  funext w
  simp only [fox3Step]
  rw [crossColor_other _ _ (by omega) (by omega), crossColor_other _ _ (by omega) (by omega)]
  split_ifs
  · congr 1; funext ⟨x, hx⟩
    by_cases h1 : x = j
    · subst h1
      cases pos <;> simp only [Bool.not_true, Bool.not_false]
      · rw [delete2_lt _ hx (by omega), crossColor_true_left, crossColor_true_left,
          delete2_lt _ _ (by omega), delete2_lt _ _ (by omega)]
      · rw [delete2_lt _ hx (by omega), crossColor_false_left, crossColor_false_left,
          delete2_lt _ _ (by omega)]
    · by_cases h2 : x = j + 1
      · subst h2
        cases pos <;> simp only [Bool.not_true, Bool.not_false]
        · rw [delete2_lt _ hx (by omega), crossColor_true_right, crossColor_true_right,
            delete2_lt _ _ (by omega)]
        · rw [delete2_lt _ hx (by omega), crossColor_false_right, crossColor_false_right,
            delete2_lt _ _ (by omega), delete2_lt _ _ (by omega)]
      · rw [crossColor_other _ hx h1 h2]
        by_cases h3 : x < i
        · rw [delete2_lt _ hx h3, crossColor_other _ _ h1 h2, delete2_lt _ hx h3]
        · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
            delete2_ge _ hx (by omega)]
  · rfl

private lemma fox3_farCapCrossL (pos : Bool) (k i j : ℕ) (hij : i ≤ j) (hj : j + 2 ≤ k)
    (f : (Fin (k + 2) → ZMod 3) → ℕ) :
    fox3Step (.cap k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
      (fox3Step (.cross pos (k + 2) (j + 2) (Nat.add_le_add_right hj 2)) f) =
    fox3Step (.cross pos k j hj)
      (fox3Step (.cap k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj))) f) := by
  funext w
  simp only [fox3Step]
  congr 1; funext c; congr 1; funext ⟨x, hx⟩
  by_cases h1 : x = j + 2
  · subst h1
    cases pos <;> simp only [Bool.not_true, Bool.not_false]
    · rw [crossColor_true_left, insert2_gt _ _ (by omega), insert2_gt _ _ (by omega),
        insert2_gt _ _ (by omega)]
      have e1 : (⟨j + 2 - 2, by omega⟩ : Fin k) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
      have e2 : (⟨j + 2 + 1 - 2, by omega⟩ : Fin k) = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e1, e2, crossColor_true_left]
    · rw [crossColor_false_left, insert2_gt _ _ (by omega), insert2_gt _ _ (by omega)]
      have e1 : (⟨j + 2 - 2, by omega⟩ : Fin k) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
      have e2 : (⟨j + 2 + 1 - 2, by omega⟩ : Fin k) = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e1, e2, crossColor_false_left]
  · by_cases h2 : x = j + 3
    · subst h2
      cases pos <;> simp only [Bool.not_true, Bool.not_false]
      · rw [crossColor_true_right, insert2_gt _ _ (by omega), insert2_gt _ _ (by omega)]
        have e1 : (⟨j + 2 - 2, by omega⟩ : Fin k) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        have e2 : (⟨j + 3 - 2, by omega⟩ : Fin k) = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [e1, e2, crossColor_true_right]
      · rw [crossColor_false_right, insert2_gt _ _ (by omega), insert2_gt _ _ (by omega),
          insert2_gt _ _ (by omega)]
        have e1 : (⟨j + 2 - 2, by omega⟩ : Fin k) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        have e2 : (⟨j + 3 - 2, by omega⟩ : Fin k) = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [e1, e2, crossColor_false_right]
    · rw [crossColor_other _ hx h1 h2]
      by_cases h3 : x = i
      · subst h3; rw [insert2_left, insert2_left]
      · by_cases h4 : x = i + 1
        · subst h4; rw [insert2_right, insert2_right]
        · by_cases h5 : x < i
          · rw [insert2_lt _ hx h5, insert2_lt _ hx h5, crossColor_other _ _ (by omega) (by omega)]
          · rw [insert2_gt _ hx (by omega), insert2_gt _ hx (by omega),
              crossColor_other _ _ (by omega) (by omega)]

private lemma fox3_farCapCrossR (pos : Bool) (k i j : ℕ) (hji : j + 2 ≤ i) (hi : i ≤ k)
    (f : (Fin (k + 2) → ZMod 3) → ℕ) :
    fox3Step (.cap k i hi)
      (fox3Step (.cross pos (k + 2) j
        (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2))) f) =
    fox3Step (.cross pos k j (Nat.le_trans hji hi)) (fox3Step (.cap k i hi) f) := by
  funext w
  simp only [fox3Step]
  congr 1; funext c; congr 1; funext ⟨x, hx⟩
  by_cases h1 : x = j
  · subst h1
    cases pos <;> simp only [Bool.not_true, Bool.not_false]
    · rw [crossColor_true_left, insert2_lt _ _ (by omega), insert2_lt _ _ (by omega),
        insert2_lt _ _ (by omega), crossColor_true_left]
    · rw [crossColor_false_left, insert2_lt _ _ (by omega), insert2_lt _ _ (by omega),
        crossColor_false_left]
  · by_cases h2 : x = j + 1
    · subst h2
      cases pos <;> simp only [Bool.not_true, Bool.not_false]
      · rw [crossColor_true_right, insert2_lt _ _ (by omega), insert2_lt _ _ (by omega),
          crossColor_true_right]
      · rw [crossColor_false_right, insert2_lt _ _ (by omega), insert2_lt _ _ (by omega),
          insert2_lt _ _ (by omega), crossColor_false_right]
    · rw [crossColor_other _ hx h1 h2]
      by_cases h3 : x = i
      · subst h3; rw [insert2_left, insert2_left]
      · by_cases h4 : x = i + 1
        · subst h4; rw [insert2_right, insert2_right]
        · by_cases h5 : x < i
          · rw [insert2_lt _ hx h5, insert2_lt _ hx h5, crossColor_other _ _ h1 h2]
          · rw [insert2_gt _ hx (by omega), insert2_gt _ hx (by omega),
              crossColor_other _ _ (by omega) (by omega)]

private lemma fox3_farCrossCross (p₁ p₂ : Bool) (k i j : ℕ) (hij : i + 2 ≤ j) (hj : j + 2 ≤ k)
    (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cross p₂ k j hj)
      (fox3Step (.cross p₁ k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj))) f) =
    fox3Step (.cross p₁ k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
      (fox3Step (.cross p₂ k j hj) f) := by
  funext w
  simp only [fox3Step]
  congr 1; funext ⟨x, hx⟩
  by_cases hi0 : x = i
  · subst hi0
    cases p₁ <;> simp only [Bool.not_true, Bool.not_false]
    · rw [crossColor_true_left, crossColor_other _ _ (by omega) (by omega),
        crossColor_other _ _ (by omega) (by omega), crossColor_other _ _ (by omega) (by omega),
        crossColor_true_left]
    · rw [crossColor_false_left, crossColor_other _ _ (by omega) (by omega),
        crossColor_other _ _ (by omega) (by omega), crossColor_false_left]
  · by_cases hi1 : x = i + 1
    · subst hi1
      cases p₁ <;> simp only [Bool.not_true, Bool.not_false]
      · rw [crossColor_true_right, crossColor_other _ _ (by omega) (by omega),
          crossColor_other _ _ (by omega) (by omega), crossColor_true_right]
      · rw [crossColor_false_right, crossColor_other _ _ (by omega) (by omega),
          crossColor_other _ _ (by omega) (by omega), crossColor_other _ _ (by omega) (by omega),
          crossColor_false_right]
    · rw [crossColor_other _ hx hi0 hi1]
      by_cases hj0 : x = j
      · subst hj0
        cases p₂ <;> simp only [Bool.not_true, Bool.not_false]
        · rw [crossColor_true_left, crossColor_true_left,
            crossColor_other _ _ (by omega) (by omega), crossColor_other _ _ (by omega) (by omega)]
        · rw [crossColor_false_left, crossColor_false_left,
            crossColor_other _ _ (by omega) (by omega)]
      · by_cases hj1 : x = j + 1
        · subst hj1
          cases p₂ <;> simp only [Bool.not_true, Bool.not_false]
          · rw [crossColor_true_right, crossColor_true_right,
              crossColor_other _ _ (by omega) (by omega)]
          · rw [crossColor_false_right, crossColor_false_right,
              crossColor_other _ _ (by omega) (by omega),
              crossColor_other _ _ (by omega) (by omega)]
        · rw [crossColor_other _ hx hj0 hj1, crossColor_other _ hx hj0 hj1,
            crossColor_other _ hx hi0 hi1]

private lemma fox3_rotL (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cap k (i + 2) hi)
      (fox3Step (.cross pos (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi)))
        (fox3Step (.cup k i (Nat.le_trans (Nat.le_add_right i 2) hi)) f)) =
    fox3Step (.cross (!pos) k i hi) f := by
  funext w
  simp only [fox3Step]
  cases pos <;> simp only [Bool.not_false, Bool.not_true]
  · have hterm : ∀ c : ZMod 3,
        (if crossColor true (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
              (insert2 k (i + 2) hi c w) ⟨i, by omega⟩ =
            crossColor true (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
              (insert2 k (i + 2) hi c w) ⟨i + 1, by omega⟩
         then f (delete2 k i (Nat.le_trans (Nat.le_add_right i 2) hi)
             (crossColor true (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
               (insert2 k (i + 2) hi c w))) else 0) =
        (if c = 2 * w ⟨i + 1, by omega⟩ - w ⟨i, by omega⟩
         then f (crossColor false k i hi w) else 0) := by
      intro c
      rw [crossColor_other _ _ (by omega) (by omega), insert2_lt _ _ (by omega),
        crossColor_true_left, insert2_lt _ _ (by omega), insert2_left]
      have hiff : (w ⟨i, by omega⟩ = 2 * w ⟨i + 1, by omega⟩ - c) ↔
          (c = 2 * w ⟨i + 1, by omega⟩ - w ⟨i, by omega⟩) := by
        constructor <;> intro h <;> linear_combination h
      rw [if_congr hiff rfl rfl]
      split_ifs with hc
      · congr 1; funext ⟨x, hx⟩
        by_cases h1 : x < i
        · rw [delete2_lt _ hx h1, crossColor_other _ _ (by omega) (by omega),
            insert2_lt _ _ (by omega), crossColor_other _ hx (by omega) (by omega)]
        · by_cases h2 : x = i
          · subst h2; rw [delete2_ge _ hx (by omega), crossColor_true_right,
              insert2_lt _ _ (by omega), crossColor_false_left]
          · by_cases h3 : x = i + 1
            · subst h3; rw [delete2_ge _ hx (by omega)]
              rw [crossColor_other _ _ (by omega) (by omega), insert2_right, hc,
                crossColor_false_right]
            · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
                insert2_gt _ _ (by omega), crossColor_other _ hx h2 h3]
              exact congrArg _ (Fin.ext (by dsimp; omega))
      · rfl
    simp [hterm]
  · have hterm : ∀ c : ZMod 3,
        (if crossColor false (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
              (insert2 k (i + 2) hi c w) ⟨i, by omega⟩ =
            crossColor false (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
              (insert2 k (i + 2) hi c w) ⟨i + 1, by omega⟩
         then f (delete2 k i (Nat.le_trans (Nat.le_add_right i 2) hi)
             (crossColor false (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
               (insert2 k (i + 2) hi c w))) else 0) =
        (if w ⟨i, by omega⟩ = c then f (crossColor true k i hi w) else 0) := by
      intro c
      rw [crossColor_other _ _ (by omega) (by omega), insert2_lt _ _ (by omega),
        crossColor_false_left, insert2_left]
      split_ifs with hc
      · congr 1; funext ⟨x, hx⟩
        by_cases h1 : x < i
        · rw [delete2_lt _ hx h1, crossColor_other _ _ (by omega) (by omega),
            insert2_lt _ _ (by omega), crossColor_other _ hx (by omega) (by omega)]
        · by_cases h2 : x = i
          · subst h2; rw [delete2_ge _ hx (by omega), crossColor_false_right,
              insert2_left, insert2_lt _ _ (by omega), ← hc, crossColor_true_left]
          · by_cases h3 : x = i + 1
            · subst h3; rw [delete2_ge _ hx (by omega)]
              rw [crossColor_other _ _ (by omega) (by omega), insert2_right, ← hc,
                crossColor_true_right]
            · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
                insert2_gt _ _ (by omega), crossColor_other _ hx h2 h3]
              exact congrArg _ (Fin.ext (by dsimp; omega))
      · rfl
    simp [hterm]

private lemma fox3_rotR (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cap k i (Nat.le_trans (Nat.le_add_right i 2) hi))
      (fox3Step (.cross pos (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi)))
        (fox3Step (.cup k (i + 2) hi) f)) =
    fox3Step (.cross (!pos) k i hi) f := by
  funext w
  simp only [fox3Step]
  cases pos <;> simp only [Bool.not_false, Bool.not_true]
  · have hterm : ∀ c : ZMod 3,
        (if crossColor true (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
              (insert2 k i (Nat.le_trans (Nat.le_add_right i 2) hi) c w) ⟨i + 2, by omega⟩ =
            crossColor true (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
              (insert2 k i (Nat.le_trans (Nat.le_add_right i 2) hi) c w) ⟨i + 3, by omega⟩
         then f (delete2 k (i + 2) hi
             (crossColor true (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
               (insert2 k i (Nat.le_trans (Nat.le_add_right i 2) hi) c w))) else 0) =
        (if c = w ⟨i + 1, by omega⟩ then f (crossColor false k i hi w) else 0) := by
      intro c
      rw [crossColor_true_right, insert2_right, crossColor_other _ _ (by omega) (by omega),
        insert2_gt _ _ (by omega)]
      have heq : (⟨i + 3 - 2, by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      split_ifs with hc
      · congr 1; funext ⟨x, hx⟩
        by_cases h1 : x < i
        · rw [delete2_lt _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
            insert2_lt _ _ h1, crossColor_other _ hx (by omega) (by omega)]
        · by_cases h2 : x = i
          · subst h2; rw [delete2_lt _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
              insert2_left, hc, crossColor_false_left]
          · by_cases h3 : x = i + 1
            · subst h3; rw [delete2_lt _ hx (by omega), crossColor_true_left,
                insert2_right, insert2_gt _ _ (by omega), hc, crossColor_false_right]
              have e0 : (⟨i + 2 - 2, by omega⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [e0]
            · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
                insert2_gt _ _ (by omega), crossColor_other _ hx h2 h3]
              exact congrArg _ (Fin.ext (by dsimp; omega))
      · rfl
    simp [hterm]
  · have hterm : ∀ c : ZMod 3,
        (if crossColor false (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
              (insert2 k i (Nat.le_trans (Nat.le_add_right i 2) hi) c w) ⟨i + 2, by omega⟩ =
            crossColor false (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
              (insert2 k i (Nat.le_trans (Nat.le_add_right i 2) hi) c w) ⟨i + 3, by omega⟩
         then f (delete2 k (i + 2) hi
             (crossColor false (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
               (insert2 k i (Nat.le_trans (Nat.le_add_right i 2) hi) c w))) else 0) =
        (if c = 2 * w ⟨i, by omega⟩ - w ⟨i + 1, by omega⟩
         then f (crossColor true k i hi w) else 0) := by
      intro c
      rw [crossColor_false_right, insert2_gt _ _ (by omega), insert2_right,
        crossColor_other _ _ (by omega) (by omega), insert2_gt _ _ (by omega)]
      have e0 : (⟨i + 2 - 2, by omega⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      have e1 : (⟨i + 3 - 2, by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e0, e1]
      have hiff : (2 * w ⟨i, by omega⟩ - c = w ⟨i + 1, by omega⟩) ↔
          (c = 2 * w ⟨i, by omega⟩ - w ⟨i + 1, by omega⟩) := by
        constructor <;> intro h <;> linear_combination -h
      rw [if_congr hiff rfl rfl]
      split_ifs with hc
      · congr 1; funext ⟨x, hx⟩
        by_cases h1 : x < i
        · rw [delete2_lt _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
            insert2_lt _ _ h1, crossColor_other _ hx (by omega) (by omega)]
        · by_cases h2 : x = i
          · subst h2; rw [delete2_lt _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
              insert2_left, hc, crossColor_true_left]
          · by_cases h3 : x = i + 1
            · subst h3; rw [delete2_lt _ hx (by omega), crossColor_false_left,
                insert2_gt _ _ (by omega), e0, crossColor_true_right]
            · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
                insert2_gt _ _ (by omega), crossColor_other _ hx h2 h3]
              exact congrArg _ (Fin.ext (by dsimp; omega))
      · rfl
    simp [hterm]

private lemma fox3_r1Right (pos : Bool) (k i : ℕ) (hi : i + 1 ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cap k (i + 1) hi)
      (fox3Step (.cross pos (k + 2) i (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ (k + 1))))
        (fox3Step (.cup k (i + 1) hi) f)) = f := by
  funext w
  simp only [fox3Step]
  have hterm : ∀ c : ZMod 3,
      (if crossColor (!pos) (k + 2) i (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ (k + 1)))
            (insert2 k (i + 1) hi c w) ⟨i + 1, by omega⟩ =
          crossColor (!pos) (k + 2) i (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ (k + 1)))
            (insert2 k (i + 1) hi c w) ⟨i + 2, by omega⟩
       then f (delete2 k (i + 1) hi
           (crossColor (!pos) (k + 2) i (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ (k + 1)))
             (insert2 k (i + 1) hi c w))) else 0) =
      (if c = w ⟨i, by omega⟩ then f w else 0) := by
    intro c
    cases pos <;> simp only [Bool.not_false, Bool.not_true]
    · rw [crossColor_true_right, insert2_lt _ _ (by omega),
        crossColor_other _ _ (by omega) (by omega), insert2_right]
      rw [if_congr eq_comm rfl rfl]
      split_ifs with hc
      · congr 1; funext ⟨x, hx⟩
        by_cases h1 : x < i
        · rw [delete2_lt _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
            insert2_lt _ _ (by omega)]
        · by_cases h2 : x = i
          · subst h2; rw [delete2_lt _ hx (by omega), crossColor_true_left,
              insert2_lt _ _ (by omega), insert2_left, hc]; ring
          · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
              insert2_gt _ _ (by omega)]
            exact congrArg _ (Fin.ext (by dsimp; omega))
      · rfl
    · rw [crossColor_false_right, insert2_left, insert2_lt _ _ (by omega),
        crossColor_other _ _ (by omega) (by omega), insert2_right]
      have hiff : (2 * c - w ⟨i, by omega⟩ = c) ↔ (c = w ⟨i, by omega⟩) := by
        constructor <;> intro h <;> linear_combination h
      rw [if_congr hiff rfl rfl]
      split_ifs with hc
      · congr 1; funext ⟨x, hx⟩
        by_cases h1 : x < i
        · rw [delete2_lt _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
            insert2_lt _ _ (by omega)]
        · by_cases h2 : x = i
          · subst h2; rw [delete2_lt _ hx (by omega), crossColor_false_left, insert2_left, hc]
          · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
              insert2_gt _ _ (by omega)]
            exact congrArg _ (Fin.ext (by dsimp; omega))
      · rfl
  simp [hterm]

private lemma fox3_r1Left (pos : Bool) (k i : ℕ) (hi : i + 1 ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cap k i (Nat.le_of_succ_le hi))
      (fox3Step (.cross pos (k + 2) (i + 1) (Nat.succ_le_succ (Nat.succ_le_succ hi)))
        (fox3Step (.cup k i (Nat.le_of_succ_le hi)) f)) = f := by
  funext w
  simp only [fox3Step]
  have hterm : ∀ c : ZMod 3,
      (if crossColor (!pos) (k + 2) (i + 1) (Nat.succ_le_succ (Nat.succ_le_succ hi))
            (insert2 k i (Nat.le_of_succ_le hi) c w) ⟨i, by omega⟩ =
          crossColor (!pos) (k + 2) (i + 1) (Nat.succ_le_succ (Nat.succ_le_succ hi))
            (insert2 k i (Nat.le_of_succ_le hi) c w) ⟨i + 1, by omega⟩
       then f (delete2 k i (Nat.le_of_succ_le hi)
           (crossColor (!pos) (k + 2) (i + 1) (Nat.succ_le_succ (Nat.succ_le_succ hi))
             (insert2 k i (Nat.le_of_succ_le hi) c w))) else 0) =
      (if c = w ⟨i, by omega⟩ then f w else 0) := by
    intro c
    have e0 : (⟨i + 2 - 2, by omega⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
    cases pos <;> simp only [Bool.not_false, Bool.not_true]
    · rw [crossColor_other _ _ (by omega) (by omega), insert2_left,
        crossColor_true_left, insert2_right, insert2_gt _ _ (by omega), e0]
      have hiff : (c = 2 * c - w ⟨i, by omega⟩) ↔ (c = w ⟨i, by omega⟩) := by
        constructor <;> intro h <;> linear_combination -h
      rw [if_congr hiff rfl rfl]
      split_ifs with hc
      · congr 1; funext ⟨x, hx⟩
        by_cases h1 : x < i
        · rw [delete2_lt _ hx h1, crossColor_other _ _ (by omega) (by omega),
            insert2_lt _ _ h1]
        · by_cases h2 : x = i
          · subst h2; rw [delete2_ge _ hx (by omega), crossColor_true_right, insert2_right, hc]
          · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
              insert2_gt _ _ (by omega)]
            exact congrArg _ (Fin.ext (by dsimp; omega))
      · rfl
    · rw [crossColor_other _ _ (by omega) (by omega), insert2_left,
        crossColor_false_left, insert2_gt _ _ (by omega), e0]
      split_ifs with hc
      · congr 1; funext ⟨x, hx⟩
        by_cases h1 : x < i
        · rw [delete2_lt _ hx h1, crossColor_other _ _ (by omega) (by omega),
            insert2_lt _ _ h1]
        · by_cases h2 : x = i
          · subst h2; rw [delete2_ge _ hx (by omega), crossColor_false_right,
              insert2_gt _ _ (by omega), e0, insert2_right, hc]; ring
          · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
              insert2_gt _ _ (by omega)]
            exact congrArg _ (Fin.ext (by dsimp; omega))
      · rfl
  simp [hterm]

private lemma fox3_r1Cup (pos : Bool) (k i : ℕ) (hi : i ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    fox3Step (.cross pos (k + 2) i (Nat.add_le_add_right hi 2)) (fox3Step (.cup k i hi) f) =
    fox3Step (.cup k i hi) f := by
  funext w
  simp only [fox3Step]
  have hcond :
      (crossColor (!pos) (k + 2) i (Nat.add_le_add_right hi 2) w ⟨i, by omega⟩ =
        crossColor (!pos) (k + 2) i (Nat.add_le_add_right hi 2) w ⟨i + 1, by omega⟩) ↔
      (w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩) := by
    cases pos <;> simp only [Bool.not_false, Bool.not_true]
    · rw [crossColor_true_left, crossColor_true_right]
      constructor <;> intro h <;> linear_combination h
    · rw [crossColor_false_left, crossColor_false_right]
      constructor <;> intro h <;> linear_combination h
  rw [if_congr hcond rfl rfl]
  split_ifs
  · congr 1; funext ⟨x, hx⟩
    by_cases h1 : x < i
    · rw [delete2_lt _ hx h1, crossColor_other _ _ (by omega) (by omega), delete2_lt _ hx h1]
    · rw [delete2_ge _ hx (by omega), crossColor_other _ _ (by omega) (by omega),
        delete2_ge _ hx (by omega)]
  · rfl

private lemma fox3_r1Cap (pos : Bool) (k i : ℕ) (hi : i ≤ k) (f : (Fin (k + 2) → ZMod 3) → ℕ) :
    fox3Step (.cap k i hi) (fox3Step (.cross pos (k + 2) i (Nat.add_le_add_right hi 2)) f) =
    fox3Step (.cap k i hi) f := by
  funext w
  simp only [fox3Step]
  congr 1; funext c; congr 1; funext ⟨x, hx⟩
  by_cases h1 : x = i
  · subst h1
    cases pos <;> simp only [Bool.not_false, Bool.not_true]
    · rw [crossColor_true_left, insert2_left, insert2_right]; ring
    · rw [crossColor_false_left, insert2_left, insert2_right]
  · by_cases h2 : x = i + 1
    · subst h2
      cases pos <;> simp only [Bool.not_false, Bool.not_true]
      · rw [crossColor_true_right, insert2_left, insert2_right]
      · rw [crossColor_false_right, insert2_left, insert2_right]; ring
    · rw [crossColor_other _ hx h1 h2]

lemma fox3Eval_localStep : ∀ {a b : ℕ} {u v : MorseTangle a b}, LocalStep u v →
    ∀ f : (Fin a → ZMod 3) → ℕ, fox3Eval u f = fox3Eval v f
  | _, _, _, _, .snakeL k i hi, f => fox3_snakeL k i hi f
  | _, _, _, _, .snakeR k i hi, f => fox3_snakeR k i hi f
  | _, _, _, _, .farCupCup k i j hij hj, f => fox3_farCupCup k i j hij hj f
  | _, _, _, _, .farCapCap k i j hij hj, f => fox3_farCapCap k i j hij hj f
  | _, _, _, _, .farCupCapL k i j hij hj, f => fox3_farCupCapL k i j hij hj f
  | _, _, _, _, .farCupCapR k i j hji hi, f => fox3_farCupCapR k i j hji hi f
  | _, _, _, _, .farCupCrossL pos k i j hij hj, f => fox3_farCupCrossL pos k i j hij hj f
  | _, _, _, _, .farCupCrossR pos k i j hji hi, f => fox3_farCupCrossR pos k i j hji hi f
  | _, _, _, _, .farCapCrossL pos k i j hij hj, f => fox3_farCapCrossL pos k i j hij hj f
  | _, _, _, _, .farCapCrossR pos k i j hji hi, f => fox3_farCapCrossR pos k i j hji hi f
  | _, _, _, _, .farCrossCross p₁ p₂ k i j hij hj, f => fox3_farCrossCross p₁ p₂ k i j hij hj f
  | _, _, _, _, .rotL pos k i hi, f => fox3_rotL pos k i hi f
  | _, _, _, _, .rotR pos k i hi, f => fox3_rotR pos k i hi f
  | _, _, _, _, .r1Right pos k i hi, f => fox3_r1Right pos k i hi f
  | _, _, _, _, .r1Left pos k i hi, f => fox3_r1Left pos k i hi f
  | _, _, _, _, .r1Cup pos k i hi, f => fox3_r1Cup pos k i hi f
  | _, _, _, _, .r1Cap pos k i hi, f => fox3_r1Cap pos k i hi f
  | _, _, _, _, .r2 pos k i hi, f => by
    funext w; simp only [fox3Eval, fox3Step, Bool.not_not]; rw [crossColor_inv]
  | _, _, _, _, .r3 pos k i hi, f => by
    funext w; simp only [fox3Eval, fox3Step]; rw [crossColor_r3]

lemma fox3Total_eq_of_reidemeisterEq {D₁ D₂ : LinkDiagram} (h : ReidemeisterEq D₁ D₂) :
    fox3Total D₁ = fox3Total D₂ := by
  induction h with
  | rel _ _ hs =>
    cases hs with
    | mk pre suf hl =>
      simp only [fox3Total, fox3Eval_append, fox3Eval_localStep hl]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma sum_fox3Step_cross (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    (∑ v : Fin k → ZMod 3, fox3Step (.cross pos k i hi) f v) = ∑ v : Fin k → ZMod 3, f v := by
  simp only [fox3Step]
  let e : (Fin k → ZMod 3) ≃ (Fin k → ZMod 3) :=
    { toFun := crossColor (!pos) k i hi
      invFun := crossColor pos k i hi
      left_inv := fun v => by simpa using crossColor_inv (!pos) k i hi v
      right_inv := fun v => crossColor_inv pos k i hi v }
  exact Equiv.sum_comp e f

lemma sum_fox3Eval_braidTangleSucc (m l : ℕ) (w : Fin l → BraidGen (m + 1))
    (f : (Fin (2 * (m + 1)) → ZMod 3) → ℕ) :
    (∑ v : Fin (2 * (m + 1)) → ZMod 3, fox3Eval (braidTangleSucc m l w) f v) =
      ∑ v : Fin (2 * (m + 1)) → ZMod 3, f v := by
  induction l generalizing f with
  | zero => rfl
  | succ l' ih =>
    simp only [braidTangleSucc, fox3Eval]
    rw [ih, sum_fox3Step_cross]

lemma sum_fox3Eval_braidTangle (n l : ℕ) (w : Fin l → BraidGen n)
    (f : (Fin (2 * n) → ZMod 3) → ℕ) :
    (∑ v : Fin (2 * n) → ZMod 3, fox3Eval (braidTangle n l w) f v) =
      ∑ v : Fin (2 * n) → ZMod 3, f v := by
  cases n with
  | zero => rfl
  | succ m => exact sum_fox3Eval_braidTangleSucc m l w f

lemma sum_fox3Step_cap_le (k i : ℕ) (hi : i ≤ k) (f : (Fin (k + 2) → ZMod 3) → ℕ) :
    (∑ v : Fin k → ZMod 3, fox3Step (.cap k i hi) f v) ≤ ∑ u : Fin (k + 2) → ZMod 3, f u := by
  simp only [fox3Step]
  rw [← Fintype.sum_prod_type']
  let inj : (Fin k → ZMod 3) × ZMod 3 → (Fin (k + 2) → ZMod 3) :=
    fun p => insert2 k i hi p.2 p.1
  have hinj : Function.Injective inj := by
    rintro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ h
    have hv : v₁ = v₂ := by
      have := congrArg (delete2 k i hi) h
      simpa [inj, delete2_insert2] using this
    have hc : c₁ = c₂ := by
      have := congrFun h ⟨i, by omega⟩
      simpa [inj, insert2] using this
    exact Prod.ext hv hc
  calc (∑ p : (Fin k → ZMod 3) × ZMod 3, f (inj p))
      = ∑ u ∈ Finset.univ.image inj, f u := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑ u : Fin (k + 2) → ZMod 3, f u :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma fox3Eval_bottomCaps_le (n : ℕ) (f : (Fin (2 * n) → ZMod 3) → ℕ) :
    fox3Eval (bottomCaps n) f Fin.elim0 ≤ ∑ v : Fin (2 * n) → ZMod 3, f v := by
  induction n with
  | zero =>
    simp only [bottomCaps, fox3Eval]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  | succ m ih =>
    simp only [bottomCaps, fox3Eval]
    exact (ih _).trans (sum_fox3Step_cap_le (2 * m) (2 * m) (le_refl _) f)

lemma sum_fox3Step_cup (k i : ℕ) (hi : i ≤ k) (f : (Fin k → ZMod 3) → ℕ) :
    (∑ v : Fin (k + 2) → ZMod 3, fox3Step (.cup k i hi) f v) = 3 * ∑ u : Fin k → ZMod 3, f u := by
  simp only [fox3Step]
  rw [← Finset.sum_filter]
  let e : (Fin k → ZMod 3) × ZMod 3 → (Fin (k + 2) → ZMod 3) :=
    fun p => insert2 k i hi p.2 p.1
  have hinj : Function.Injective e := by
    rintro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ h
    have hv : v₁ = v₂ := by
      have := congrArg (delete2 k i hi) h
      simpa [e, delete2_insert2] using this
    have hc : c₁ = c₂ := by
      have := congrFun h ⟨i, by omega⟩
      simpa [e, insert2] using this
    exact Prod.ext hv hc
  have hIm : Finset.univ.image e =
      Finset.univ.filter (fun v : Fin (k + 2) → ZMod 3 => v ⟨i, by omega⟩ = v ⟨i + 1,
        by omega⟩) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, e]
    constructor
    · rintro ⟨⟨u, c⟩, rfl⟩
      simp [insert2]
    · intro hv
      exact ⟨(delete2 k i hi v, v ⟨i, by omega⟩), insert2_delete2 k i hi v hv⟩
  rw [← hIm, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hval : ∀ p : (Fin k → ZMod 3) × ZMod 3, f (delete2 k i hi (e p)) = f p.1 := by
    rintro ⟨u, c⟩; simp [e, delete2_insert2]
  simp only [hval, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul, ← Finset.mul_sum]

lemma sum_fox3Eval_topCups (n : ℕ) :
    (∑ v : Fin (2 * n) → ZMod 3, fox3Eval (topCups n) (fun _ => 1) v) = 3 ^ n := by
  induction n with
  | zero => simp [topCups, fox3Eval]
  | succ m ih =>
    simp only [topCups, fox3Eval_append, fox3Eval]
    change (∑ v : Fin (2 * m + 2) → ZMod 3,
      fox3Step (.cup (2 * m) (2 * m) (le_refl _)) (fox3Eval (topCups m) (fun _ => 1)) v) =
      3 ^ (m + 1)
    rw [sum_fox3Step_cup, ih, pow_succ']

lemma fox3Total_platClosure_le (n l : ℕ) (w : Fin l → BraidGen n) :
    fox3Total (platClosure n l w) ≤ 3 ^ n := by
  simp only [fox3Total, platClosure, fox3Eval_append]
  calc fox3Eval (bottomCaps n) (fox3Eval (braidTangle n l w) (fox3Eval (topCups n) (fun _ => 1)))
        Fin.elim0
      ≤ ∑ v : Fin (2 * n) → ZMod 3,
          fox3Eval (braidTangle n l w) (fox3Eval (topCups n) (fun _ => 1)) v :=
        fox3Eval_bottomCaps_le n _
    _ = ∑ v : Fin (2 * n) → ZMod 3, fox3Eval (topCups n) (fun _ => 1) v :=
        sum_fox3Eval_braidTangle n l w _
    _ = 3 ^ n := sum_fox3Eval_topCups n

end Fox3
section KauffmanBracket

abbrev LP := LaurentPolynomial ℤ

noncomputable def A : LP := LaurentPolynomial.T 1
noncomputable def Ainv : LP := LaurentPolynomial.T (-1)
noncomputable def delta : LP := -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)

lemma A_mul_Ainv : A * Ainv = 1 := by
  unfold A Ainv
  rw [← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

lemma Ainv_mul_A : Ainv * A = 1 := by
  rw [mul_comm, A_mul_Ainv]

lemma A_sq_add_Ainv_sq_add_delta : A * A + Ainv * Ainv + delta = 0 := by
  unfold A Ainv delta
  rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  norm_num

lemma A_mul_delta_add_Ainv : A * delta + Ainv = -LaurentPolynomial.T 3 := by
  unfold A Ainv delta
  rw [mul_sub, mul_neg, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  norm_num

lemma Ainv_mul_delta_add_A : Ainv * delta + A = -LaurentPolynomial.T (-3) := by
  unfold A Ainv delta
  rw [mul_sub, mul_neg, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  norm_num
  ring

lemma r3_coeff_pos : A * A * Ainv + A * A * Ainv + A * Ainv * Ainv * delta +
    Ainv * Ainv * Ainv = A := by
  unfold A Ainv delta
  simp only [mul_sub, mul_neg, ← LaurentPolynomial.T_add]
  norm_num
  ring

lemma r3_coeff_neg : Ainv * Ainv * A + Ainv * Ainv * A + Ainv * A * A * delta +
    A * A * A = Ainv := by
  unfold A Ainv delta
  simp only [mul_sub, mul_neg, ← LaurentPolynomial.T_add]
  norm_num

lemma shiftDown2_shiftUp2 (i x : ℕ) : shiftDown2 i (shiftUp2 i x) = x := by
  unfold shiftUp2 shiftDown2; split_ifs <;> omega

lemma shiftUp2_shiftDown2 (i x : ℕ) (h1 : x ≠ i) (h2 : x ≠ i + 1) :
    shiftUp2 i (shiftDown2 i x) = x := by
  unfold shiftUp2 shiftDown2; split_ifs <;> omega

lemma shiftUp2_ne_i (i x : ℕ) : shiftUp2 i x ≠ i := by
  unfold shiftUp2; split_ifs <;> omega

lemma shiftUp2_ne_i1 (i x : ℕ) : shiftUp2 i x ≠ i + 1 := by
  unfold shiftUp2; split_ifs <;> omega

lemma shiftUp2_inj (i : ℕ) {x y : ℕ} (h : shiftUp2 i x = shiftUp2 i y) : x = y := by
  have := congrArg (shiftDown2 i) h
  simpa [shiftDown2_shiftUp2] using this

lemma shiftUp2_lt_iff (i x k : ℕ) (hi : i ≤ k) : shiftUp2 i x < k + 2 ↔ x < k := by
  unfold shiftUp2; split_ifs <;> omega

lemma shiftDown2_lt (i x k : ℕ) (hi : i ≤ k) (h1 : x ≠ i) (h2 : x ≠ i + 1) (hx : x < k + 2) :
    shiftDown2 i x < k := by
  unfold shiftDown2; split_ifs <;> omega

lemma shiftUp2_eq_add_two (i x : ℕ) (h : i ≤ x) : shiftUp2 i x = x + 2 := by
  unfold shiftUp2; split_ifs <;> omega

lemma shiftDown2_eq_sub_two (i x : ℕ) (h : i ≤ x) : shiftDown2 i x = x - 2 := by
  unfold shiftDown2; split_ifs <;> omega

structure Pairing (k : ℕ) where
  fn : ℕ → ℕ
  invol : ∀ x < k, fn (fn x) = x
  ne : ∀ x < k, fn x ≠ x
  lt : ∀ x < k, fn x < k
  outside : ∀ x, k ≤ x → fn x = x

lemma Pairing.ext {k : ℕ} {p q : Pairing k} (h : ∀ x < k, p.fn x = q.fn x) : p = q := by
  cases p with
  | mk fp ip np lp op =>
    cases q with
    | mk fq iq nq lq oq =>
      congr 1
      funext x
      by_cases hx : x < k
      · exact h x hx
      · rw [op x (Nat.le_of_not_lt hx), oq x (Nat.le_of_not_lt hx)]

lemma Pairing.fn_invol {k : ℕ} (p : Pairing k) (x : ℕ) : p.fn (p.fn x) = x := by
  by_cases hx : x < k
  · exact p.invol x hx
  · rw [p.outside x (Nat.le_of_not_lt hx), p.outside x (Nat.le_of_not_lt hx)]

lemma Pairing.fn_inj {k : ℕ} (p : Pairing k) {x y : ℕ} (h : p.fn x = p.fn y) : x = y := by
  have := congrArg p.fn h
  simpa [p.fn_invol] using this

def Pairing.empty : Pairing 0 where
  fn := id
  invol := fun _ h => absurd h (Nat.not_lt_zero _)
  ne := fun _ h => absurd h (Nat.not_lt_zero _)
  lt := fun _ h => absurd h (Nat.not_lt_zero _)
  outside := fun _ _ => rfl

lemma Pairing.eq_empty (p : Pairing 0) : p = Pairing.empty :=
  Pairing.ext (fun _ h => absurd h (Nat.not_lt_zero _))

def stepCupP (k i : ℕ) (hi : i ≤ k) (p : Pairing k) : Pairing (k + 2) where
  fn := stepCup i p.fn
  invol := by
    intro x hx
    by_cases h1 : x = i
    · subst h1; simp [stepCup]
    · by_cases h2 : x = i + 1
      · subst h2; simp [stepCup]
      · simp only [stepCup, h1, h2, ↓reduceIte, shiftUp2_ne_i, shiftUp2_ne_i1,
          shiftDown2_shiftUp2, p.fn_invol, shiftUp2_shiftDown2 i x h1 h2]
  ne := by
    intro x hx
    by_cases h1 : x = i
    · subst h1; simp [stepCup]
    · by_cases h2 : x = i + 1
      · subst h2; simp [stepCup]
      · simp only [stepCup, h1, h2, ↓reduceIte]
        intro heq
        have hsd := congrArg (shiftDown2 i) heq
        rw [shiftDown2_shiftUp2] at hsd
        exact p.ne (shiftDown2 i x) (shiftDown2_lt i x k hi h1 h2 hx) hsd
  lt := by
    intro x hx
    by_cases h1 : x = i
    · subst h1; simp only [stepCup, ↓reduceIte]; omega
    · by_cases h2 : x = i + 1
      · subst h2; simp only [stepCup, show i + 1 ≠ i by omega, ↓reduceIte]; omega
      · simp only [stepCup, h1, h2, ↓reduceIte, shiftUp2_lt_iff i _ k hi]
        exact p.lt _ (shiftDown2_lt i x k hi h1 h2 hx)
  outside := by
    intro x hx
    have h1 : x ≠ i := by omega
    have h2 : x ≠ i + 1 := by omega
    simp only [stepCup, h1, h2, ↓reduceIte]
    have hge : k ≤ shiftDown2 i x := by unfold shiftDown2; split_ifs <;> omega
    rw [p.outside _ hge, shiftUp2_shiftDown2 i x h1 h2]

def stepCapP (k i : ℕ) (hi : i ≤ k) (p : Pairing (k + 2)) : Pairing k × Bool :=
  (⟨(stepCap i p.fn 0).1,
    by
      intro x hx
      by_cases hcl : p.fn i = i + 1
      · simp only [stepCap, hcl, ↓reduceIte]
        have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i (by omega)]
        set y := shiftUp2 i x
        have hy_ne_i : y ≠ i := shiftUp2_ne_i i x
        have hy_ne_i1 : y ≠ i + 1 := shiftUp2_ne_i1 i x
        have hpy_i : p.fn y ≠ i := fun h => hy_ne_i1 (p.fn_inj (h.trans hpi1.symm))
        have hpy_i1 : p.fn y ≠ i + 1 := fun h => hy_ne_i (p.fn_inj (h.trans hcl.symm))
        rw [shiftUp2_shiftDown2 i (p.fn y) hpy_i hpy_i1, p.fn_invol, shiftDown2_shiftUp2]
      · simp only [stepCap, hcl, ↓reduceIte]
        have ha_ne_i : p.fn i ≠ i := p.ne i (by omega)
        have hb_ne_i1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) (by omega)
        have hb_ne_i : p.fn (i + 1) ≠ i := fun h => by
          have := p.invol (i + 1) (by omega); rw [h] at this; exact hcl this
        have hab : p.fn i ≠ p.fn (i + 1) := fun h => by have := p.fn_inj h; omega
        have hpa : p.fn (p.fn i) = i := p.invol i (by omega)
        have hpb : p.fn (p.fn (i + 1)) = i + 1 := p.invol (i + 1) (by omega)
        have hy_ne_i : shiftUp2 i x ≠ i := shiftUp2_ne_i i x
        have hy_ne_i1 : shiftUp2 i x ≠ i + 1 := shiftUp2_ne_i1 i x
        by_cases hya : shiftUp2 i x = p.fn i
        · rw [if_pos hya, shiftUp2_shiftDown2 i (p.fn (i + 1)) hb_ne_i hb_ne_i1,
            if_neg hab.symm, if_pos rfl, ← hya, shiftDown2_shiftUp2]
        · by_cases hyb : shiftUp2 i x = p.fn (i + 1)
          · rw [if_neg hya, if_pos hyb, shiftUp2_shiftDown2 i (p.fn i) ha_ne_i hcl,
              if_pos rfl, ← hyb, shiftDown2_shiftUp2]
          · have hpy_i : p.fn (shiftUp2 i x) ≠ i :=
              fun h => hya (p.fn_inj (h.trans hpa.symm))
            have hpy_i1 : p.fn (shiftUp2 i x) ≠ i + 1 :=
              fun h => hyb (p.fn_inj (h.trans hpb.symm))
            have hpy_a : p.fn (shiftUp2 i x) ≠ p.fn i :=
              fun h => hy_ne_i (p.fn_inj h)
            have hpy_b : p.fn (shiftUp2 i x) ≠ p.fn (i + 1) :=
              fun h => hy_ne_i1 (p.fn_inj h)
            rw [if_neg hya, if_neg hyb,
              shiftUp2_shiftDown2 i (p.fn (shiftUp2 i x)) hpy_i hpy_i1,
              if_neg hpy_a, if_neg hpy_b, p.fn_invol, shiftDown2_shiftUp2],
    by
      intro x hx
      by_cases hcl : p.fn i = i + 1
      · simp only [stepCap, hcl, ↓reduceIte]
        have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i (by omega)]
        have hy_lt : shiftUp2 i x < k + 2 := (shiftUp2_lt_iff i x k hi).mpr hx
        have hpy_i : p.fn (shiftUp2 i x) ≠ i :=
          fun h => shiftUp2_ne_i1 i x (p.fn_inj (h.trans hpi1.symm))
        have hpy_i1 : p.fn (shiftUp2 i x) ≠ i + 1 :=
          fun h => shiftUp2_ne_i i x (p.fn_inj (h.trans hcl.symm))
        intro heq
        have hup := congrArg (shiftUp2 i) heq
        rw [shiftUp2_shiftDown2 i (p.fn (shiftUp2 i x)) hpy_i hpy_i1] at hup
        exact p.ne (shiftUp2 i x) hy_lt hup
      · simp only [stepCap, hcl, ↓reduceIte]
        have ha_ne_i : p.fn i ≠ i := p.ne i (by omega)
        have hb_ne_i1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) (by omega)
        have hb_ne_i : p.fn (i + 1) ≠ i := fun h => by
          have := p.invol (i + 1) (by omega); rw [h] at this; exact hcl this
        have hab : p.fn i ≠ p.fn (i + 1) := fun h => by have := p.fn_inj h; omega
        have hpa : p.fn (p.fn i) = i := p.invol i (by omega)
        have hpb : p.fn (p.fn (i + 1)) = i + 1 := p.invol (i + 1) (by omega)
        have hy_lt : shiftUp2 i x < k + 2 := (shiftUp2_lt_iff i x k hi).mpr hx
        intro heq
        have hup := congrArg (shiftUp2 i) heq
        by_cases hya : shiftUp2 i x = p.fn i
        · rw [if_pos hya, shiftUp2_shiftDown2 i (p.fn (i + 1)) hb_ne_i hb_ne_i1] at hup
          exact hab (hya.symm.trans hup.symm)
        · by_cases hyb : shiftUp2 i x = p.fn (i + 1)
          · rw [if_neg hya, if_pos hyb, shiftUp2_shiftDown2 i (p.fn i) ha_ne_i hcl] at hup
            exact hab (hup.trans hyb)
          · have hpy_i : p.fn (shiftUp2 i x) ≠ i :=
              fun h => hya (p.fn_inj (h.trans hpa.symm))
            have hpy_i1 : p.fn (shiftUp2 i x) ≠ i + 1 :=
              fun h => hyb (p.fn_inj (h.trans hpb.symm))
            rw [if_neg hya, if_neg hyb,
              shiftUp2_shiftDown2 i (p.fn (shiftUp2 i x)) hpy_i hpy_i1] at hup
            exact p.ne (shiftUp2 i x) hy_lt hup,
    by
      intro x hx
      by_cases hcl : p.fn i = i + 1
      · simp only [stepCap, hcl, ↓reduceIte]
        have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i (by omega)]
        have hy_lt : shiftUp2 i x < k + 2 := (shiftUp2_lt_iff i x k hi).mpr hx
        have hpy_i : p.fn (shiftUp2 i x) ≠ i :=
          fun h => shiftUp2_ne_i1 i x (p.fn_inj (h.trans hpi1.symm))
        have hpy_i1 : p.fn (shiftUp2 i x) ≠ i + 1 :=
          fun h => shiftUp2_ne_i i x (p.fn_inj (h.trans hcl.symm))
        exact shiftDown2_lt i (p.fn (shiftUp2 i x)) k hi hpy_i hpy_i1 (p.lt _ hy_lt)
      · simp only [stepCap, hcl, ↓reduceIte]
        have ha_ne_i : p.fn i ≠ i := p.ne i (by omega)
        have hb_ne_i1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) (by omega)
        have hb_ne_i : p.fn (i + 1) ≠ i := fun h => by
          have := p.invol (i + 1) (by omega); rw [h] at this; exact hcl this
        have hpa : p.fn (p.fn i) = i := p.invol i (by omega)
        have hpb : p.fn (p.fn (i + 1)) = i + 1 := p.invol (i + 1) (by omega)
        have hy_lt : shiftUp2 i x < k + 2 := (shiftUp2_lt_iff i x k hi).mpr hx
        by_cases hya : shiftUp2 i x = p.fn i
        · rw [if_pos hya]
          exact shiftDown2_lt i (p.fn (i + 1)) k hi hb_ne_i hb_ne_i1 (p.lt (i + 1) (by omega))
        · by_cases hyb : shiftUp2 i x = p.fn (i + 1)
          · rw [if_neg hya, if_pos hyb]
            exact shiftDown2_lt i (p.fn i) k hi ha_ne_i hcl (p.lt i (by omega))
          · rw [if_neg hya, if_neg hyb]
            have hpy_i : p.fn (shiftUp2 i x) ≠ i :=
              fun h => hya (p.fn_inj (h.trans hpa.symm))
            have hpy_i1 : p.fn (shiftUp2 i x) ≠ i + 1 :=
              fun h => hyb (p.fn_inj (h.trans hpb.symm))
            exact shiftDown2_lt i (p.fn (shiftUp2 i x)) k hi hpy_i hpy_i1 (p.lt _ hy_lt),
    by
      intro x hx
      by_cases hcl : p.fn i = i + 1
      · simp only [stepCap, hcl, ↓reduceIte]
        rw [shiftUp2_eq_add_two i x (by omega), p.outside (x + 2) (by omega),
          shiftDown2_eq_sub_two i (x + 2) (by omega)]
        omega
      · simp only [stepCap, hcl, ↓reduceIte]
        have ha_lt : p.fn i < k + 2 := p.lt i (by omega)
        have hb_lt : p.fn (i + 1) < k + 2 := p.lt (i + 1) (by omega)
        rw [shiftUp2_eq_add_two i x (by omega)]
        have h2 : x + 2 ≠ p.fn i := by omega
        have h3 : x + 2 ≠ p.fn (i + 1) := by omega
        simp only [h2, h3, ↓reduceIte, p.outside (x + 2) (by omega),
          shiftDown2_eq_sub_two i (x + 2) (by omega)]
        omega⟩,
   decide (p.fn i = i + 1))

def stepCapCupFn (i : ℕ) (p : ℕ → ℕ) (x : ℕ) : ℕ :=
  if p i = i + 1 then p x
  else
    let a := p i
    let b := p (i + 1)
    if x = i then i + 1
    else if x = i + 1 then i
    else if x = a then b
    else if x = b then a
    else p x

def stepCapCupP (k i : ℕ) (hi : i + 2 ≤ k) (p : Pairing k) : Pairing k × Bool :=
  (⟨stepCapCupFn i p.fn,
    by
      intro x hx
      by_cases hcl : p.fn i = i + 1
      · simp [stepCapCupFn, hcl, p.invol x hx]
      · simp only [stepCapCupFn, hcl, ↓reduceIte]
        have ha_ne_i : p.fn i ≠ i := p.ne i (by omega)
        have hb_ne_i1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) (by omega)
        have hb_ne_i : p.fn (i + 1) ≠ i := fun h => by
          have := p.invol (i + 1) (by omega); rw [h] at this; exact hcl this
        have hab : p.fn i ≠ p.fn (i + 1) := fun h => by have := p.fn_inj h; omega
        have hpa : p.fn (p.fn i) = i := p.invol i (by omega)
        have hpb : p.fn (p.fn (i + 1)) = i + 1 := p.invol (i + 1) (by omega)
        by_cases h1 : x = i
        · subst h1; simp
        · by_cases h2 : x = i + 1
          · subst h2; simp
          · by_cases h3 : x = p.fn i
            · subst h3; simp [h1, h2, hb_ne_i, hb_ne_i1, hab.symm]
            · by_cases h4 : x = p.fn (i + 1)
              · subst h4; simp [h1, h2, h3, ha_ne_i, hcl]
              · have hpx_i : p.fn x ≠ i := fun h => h3 (p.fn_inj (h.trans hpa.symm))
                have hpx_i1 : p.fn x ≠ i + 1 := fun h => h4 (p.fn_inj (h.trans hpb.symm))
                have hpx_a : p.fn x ≠ p.fn i := fun h => h1 (p.fn_inj h)
                have hpx_b : p.fn x ≠ p.fn (i + 1) := fun h => h2 (p.fn_inj h)
                simp [h1, h2, h3, h4, hpx_i, hpx_i1, hpx_a, hpx_b, p.invol x hx],
    by
      intro x hx
      by_cases hcl : p.fn i = i + 1
      · simp [stepCapCupFn, hcl, p.ne x hx]
      · simp only [stepCapCupFn, hcl, ↓reduceIte]
        have hab : p.fn i ≠ p.fn (i + 1) := fun h => by have := p.fn_inj h; omega
        split_ifs with h1 h2 h3 h4
        · omega
        · omega
        · rw [h3]; exact hab.symm
        · rw [h4]; exact hab
        · exact p.ne x hx,
    by
      intro x hx
      by_cases hcl : p.fn i = i + 1
      · simp [stepCapCupFn, hcl, p.lt x hx]
      · simp only [stepCapCupFn, hcl, ↓reduceIte]
        have ha : p.fn i < k := p.lt i (by omega)
        have hb : p.fn (i + 1) < k := p.lt (i + 1) (by omega)
        split_ifs <;> first | omega | exact p.lt x hx,
    by
      intro x hx
      by_cases hcl : p.fn i = i + 1
      · simp [stepCapCupFn, hcl, p.outside x hx]
      · simp only [stepCapCupFn, hcl, ↓reduceIte]
        have ha : p.fn i < k := p.lt i (by omega)
        have hb : p.fn (i + 1) < k := p.lt (i + 1) (by omega)
        split_ifs <;> first | omega | exact p.outside x hx⟩,
   decide (p.fn i = i + 1))

lemma stepCapCupP_eq_cup_cap (k i : ℕ) (hi : i ≤ k) (p : Pairing (k + 2)) :
    let r := stepCapP k i hi p
    (stepCupP k i hi r.1, r.2) = stepCapCupP (k + 2) i (Nat.add_le_add_right hi 2) p := by
  simp only [stepCapP, stepCupP, stepCapCupP]
  congr 1
  apply Pairing.ext
  intro x hx
  by_cases hcl : p.fn i = i + 1
  · have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i (by omega)]
    by_cases h1 : x = i
    · subst h1; simp [stepCup, stepCapCupFn, hcl]
    · by_cases h2 : x = i + 1
      · subst h2; simp [stepCup, stepCapCupFn, hcl, hpi1]
      · simp only [stepCup, stepCap, stepCapCupFn, hcl, h1, h2, ↓reduceIte,
          shiftUp2_shiftDown2 i x h1 h2]
        have hpx_i : p.fn x ≠ i := fun h => h2 (p.fn_inj (h.trans hpi1.symm))
        have hpx_i1 : p.fn x ≠ i + 1 := fun h => h1 (p.fn_inj (h.trans hcl.symm))
        exact shiftUp2_shiftDown2 i (p.fn x) hpx_i hpx_i1
  · have ha_ne_i : p.fn i ≠ i := p.ne i (by omega)
    have hb_ne_i1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) (by omega)
    have hb_ne_i : p.fn (i + 1) ≠ i := fun h => by
      have := p.invol (i + 1) (by omega); rw [h] at this; exact hcl this
    have hpa : p.fn (p.fn i) = i := p.invol i (by omega)
    have hpb : p.fn (p.fn (i + 1)) = i + 1 := p.invol (i + 1) (by omega)
    by_cases h1 : x = i
    · subst h1; simp [stepCup, stepCapCupFn, hcl]
    · by_cases h2 : x = i + 1
      · subst h2; simp [stepCup, stepCapCupFn, hcl]
      · simp only [stepCup, stepCap, stepCapCupFn, hcl, h1, h2, ↓reduceIte,
          shiftUp2_shiftDown2 i x h1 h2]
        have hab : p.fn i ≠ p.fn (i + 1) := fun h => by have := p.fn_inj h; omega
        by_cases hxa : x = p.fn i
        · simp [hxa, shiftUp2_shiftDown2 i (p.fn (i + 1)) hb_ne_i hb_ne_i1]
        · by_cases hxb : x = p.fn (i + 1)
          · simp [hxb, hab.symm, shiftUp2_shiftDown2 i (p.fn i) ha_ne_i hcl]
          · have hpx_i : p.fn x ≠ i := fun h => hxa (p.fn_inj (h.trans hpa.symm))
            have hpx_i1 : p.fn x ≠ i + 1 := fun h => hxb (p.fn_inj (h.trans hpb.symm))
            simp [hxa, hxb, shiftUp2_shiftDown2 i (p.fn x) hpx_i hpx_i1]

noncomputable def kbBasis : ∀ {a b : ℕ}, Slice a b → Pairing a → (Pairing b →₀ LP)
  | _, _, .cup k i hi, p => Finsupp.single (stepCupP k i hi p) 1
  | _, _, .cap k i hi, p =>
    let r := stepCapP k i hi p
    Finsupp.single r.1 (if r.2 then delta else 1)
  | _, _, .cross pos k i hi, p =>
    let r := stepCapCupP k i hi p
    let cId : LP := if pos then A else Ainv
    let cCC : LP := if pos then Ainv else A
    Finsupp.single p cId + Finsupp.single r.1 (cCC * (if r.2 then delta else 1))

noncomputable def kbStep {a b : ℕ} (s : Slice a b) (v : Pairing a →₀ LP) : Pairing b →₀ LP :=
  v.sum (fun p c => c • kbBasis s p)

noncomputable def kbEval : ∀ {a b : ℕ}, MorseTangle a b → (Pairing a →₀ LP) → (Pairing b →₀ LP)
  | _, _, .nil _, v => v
  | _, _, .cons s rest, v => kbEval rest (kbStep s v)

lemma kbStep_zero {a b : ℕ} (s : Slice a b) : kbStep s 0 = 0 := by
  simp [kbStep]

lemma kbStep_single {a b : ℕ} (s : Slice a b) (p : Pairing a) (c : LP) :
    kbStep s (Finsupp.single p c) = c • kbBasis s p := by
  simp [kbStep, Finsupp.sum_single_index]

lemma kbStep_add {a b : ℕ} (s : Slice a b) (u v : Pairing a →₀ LP) :
    kbStep s (u + v) = kbStep s u + kbStep s v := by
  simp only [kbStep]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)

lemma kbStep_smul {a b : ℕ} (s : Slice a b) (c : LP) (v : Pairing a →₀ LP) :
    kbStep s (c • v) = c • kbStep s v := by
  simp only [kbStep]
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  congr 1; funext p d
  simp [smul_smul]

lemma kbEval_zero {a b : ℕ} (t : MorseTangle a b) : kbEval t 0 = 0 := by
  induction t with
  | nil _ => rfl
  | cons s rest ih => simp [kbEval, kbStep_zero, ih]

lemma kbEval_add {a b : ℕ} (t : MorseTangle a b) (u v : Pairing a →₀ LP) :
    kbEval t (u + v) = kbEval t u + kbEval t v := by
  induction t with
  | nil _ => rfl
  | cons s rest ih => simp [kbEval, kbStep_add, ih]

lemma kbEval_smul {a b : ℕ} (t : MorseTangle a b) (c : LP) (v : Pairing a →₀ LP) :
    kbEval t (c • v) = c • kbEval t v := by
  induction t with
  | nil _ => rfl
  | cons s rest ih => simp [kbEval, kbStep_smul, ih]

lemma kbEval_append {a b c : ℕ} (t₁ : MorseTangle a b) (t₂ : MorseTangle b c)
    (v : Pairing a →₀ LP) :
    kbEval (t₁.append t₂) v = kbEval t₂ (kbEval t₁ v) := by
  induction t₁ with
  | nil _ => rfl
  | cons s rest ih => exact ih t₂ _

lemma kbEval_eq_of_basis {a b : ℕ} {t₁ t₂ : MorseTangle a b} {c : LP}
    (h : ∀ p : Pairing a, kbEval t₁ (Finsupp.single p 1) = c • kbEval t₂ (Finsupp.single p 1))
    (v : Pairing a →₀ LP) :
    kbEval t₁ v = c • kbEval t₂ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbEval_zero]
  | add u w ihu ihw => simp [kbEval_add, ihu, ihw, smul_add]
  | single p d =>
    have hd : Finsupp.single p d = d • Finsupp.single p (1 : LP) := by simp
    rw [hd, kbEval_smul, kbEval_smul, h p, smul_comm]

noncomputable def rawBracket (D : LinkDiagram) : LP :=
  (kbEval D (Finsupp.single Pairing.empty 1)) Pairing.empty

end KauffmanBracket
section KauffmanInvariance

def capAux (i : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if f i = i + 1 then f x
  else if x = f i then f (i + 1)
  else if x = f (i + 1) then f i
  else f x

lemma stepCap_eq_capAux (i : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (stepCap i f 0).1 x = shiftDown2 i (capAux i f (shiftUp2 i x)) := by
  unfold stepCap capAux
  by_cases h : f i = i + 1 <;> simp [h]

lemma capAux_of_closed {i : ℕ} {f : ℕ → ℕ} (h : f i = i + 1) (x : ℕ) :
    capAux i f x = f x := by
  simp [capAux, h]

lemma capAux_of_a {i : ℕ} {f : ℕ → ℕ} (h : f i ≠ i + 1) :
    capAux i f (f i) = f (i + 1) := by
  simp [capAux, h]

lemma capAux_of_b {i : ℕ} {f : ℕ → ℕ} (h : f i ≠ i + 1) (hab : f (i + 1) ≠ f i) :
    capAux i f (f (i + 1)) = f i := by
  simp [capAux, h, hab]

lemma capAux_of_other {i : ℕ} {f : ℕ → ℕ} (h : f i ≠ i + 1) {x : ℕ}
    (h1 : x ≠ f i) (h2 : x ≠ f (i + 1)) :
    capAux i f x = f x := by
  simp [capAux, h, h1, h2]

lemma capAux_ne_i {k i x : ℕ} (hi : i ≤ k) (p : Pairing (k + 2))
    (hx0 : x ≠ i) (hx1 : x ≠ i + 1) :
    capAux i p.fn x ≠ i ∧ capAux i p.fn x ≠ i + 1 := by
  by_cases hcl : p.fn i = i + 1
  · have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i (by omega)]
    rw [capAux_of_closed hcl]
    exact ⟨fun h => hx1 (p.fn_inj (h.trans hpi1.symm)),
      fun h => hx0 (p.fn_inj (h.trans hcl.symm))⟩
  · have ha0 : p.fn i ≠ i := p.ne i (by omega)
    have hb1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) (by omega)
    have hb0 : p.fn (i + 1) ≠ i := fun h => by
      have := p.invol (i + 1) (by omega); rw [h] at this; exact hcl this
    have hpa : p.fn (p.fn i) = i := p.invol i (by omega)
    have hpb : p.fn (p.fn (i + 1)) = i + 1 := p.invol (i + 1) (by omega)
    unfold capAux
    rw [if_neg hcl]
    split_ifs with h1 h2
    · exact ⟨hb0, hb1⟩
    · exact ⟨ha0, hcl⟩
    · exact ⟨fun h => h1 (p.fn_inj (h.trans hpa.symm)),
        fun h => h2 (p.fn_inj (h.trans hpb.symm))⟩

lemma shiftUp2_far {i j : ℕ} (hij : i ≤ j) (x : ℕ) :
    shiftUp2 (j + 2) (shiftUp2 i x) = shiftUp2 i (shiftUp2 j x) := by
  unfold shiftUp2; split_ifs <;> omega

lemma shiftDown2_far {i j : ℕ} (hij : i ≤ j) (x : ℕ) :
    shiftDown2 i (shiftDown2 (j + 2) x) = shiftDown2 j (shiftDown2 i x) := by
  unfold shiftDown2; split_ifs <;> omega

lemma stepCapP_stepCupP_same (k i : ℕ) (hi : i ≤ k) (p : Pairing k) :
    stepCapP k i hi (stepCupP k i hi p) = (p, true) := by
  simp only [stepCapP, stepCupP]
  have hpi : stepCup i p.fn i = i + 1 := by simp [stepCup]
  refine Prod.ext ?_ (by simp [hpi])
  apply Pairing.ext
  intro x hx
  dsimp only
  rw [stepCap_eq_capAux, capAux_of_closed hpi]
  simp [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, shiftDown2_shiftUp2]

lemma stepCapP_stepCupP_snakeL (k i : ℕ) (hi : i + 1 ≤ k) (p : Pairing k) :
    stepCapP k (i + 1) hi (stepCupP k i (Nat.le_of_succ_le hi) p) = (p, false) := by
  simp only [stepCapP, stepCupP]
  have h1 : stepCup i p.fn (i + 1) = i := by simp [stepCup]
  have hne : stepCup i p.fn (i + 1) ≠ i + 1 + 1 := by rw [h1]; omega
  refine Prod.ext ?_ (by simp [hne])
  apply Pairing.ext
  intro x hx
  have h2 : stepCup i p.fn (i + 1 + 1) = shiftUp2 i (p.fn i) := by
    simp only [stepCup, show i + 1 + 1 ≠ i by omega, show i + 1 + 1 ≠ i + 1 by omega, ↓reduceIte]
    rw [shiftDown2_eq_sub_two i (i + 1 + 1) (by omega)]
    have : i + 1 + 1 - 2 = i := by omega
    rw [this]
  dsimp only
  rw [stepCap_eq_capAux]
  by_cases hxi : x = i
  · subst hxi
    have hy : shiftUp2 (x + 1) x = stepCup x p.fn (x + 1) := by
      rw [h1]; simp [shiftUp2]
    rw [hy, capAux_of_a hne, h2]
    have hpx_ne : p.fn x ≠ x := p.ne x hx
    unfold shiftUp2 shiftDown2; split_ifs <;> omega
  · by_cases hpxi : x = p.fn i
    · subst hpxi
      have hne_i : p.fn i ≠ i := p.ne i (by omega)
      have hy : shiftUp2 (i + 1) (p.fn i) = stepCup i p.fn (i + 1 + 1) := by
        rw [h2]; unfold shiftUp2; split_ifs <;> omega
      have hab : stepCup i p.fn (i + 1 + 1) ≠ stepCup i p.fn (i + 1) := by
        rw [h1, h2]; exact shiftUp2_ne_i i _
      rw [hy, capAux_of_b hne hab, h1]
      unfold shiftDown2
      rw [if_pos (by omega), p.invol i (by omega)]
    · have hy_ne_a : shiftUp2 (i + 1) x ≠ stepCup i p.fn (i + 1) := by
        rw [h1]; unfold shiftUp2; split_ifs <;> omega
      have hy_ne_b : shiftUp2 (i + 1) x ≠ stepCup i p.fn (i + 1 + 1) := by
        rw [h2]; unfold shiftUp2; split_ifs <;> omega
      rw [capAux_of_other hne hy_ne_a hy_ne_b]
      have ha : shiftUp2 (i + 1) x ≠ i := by unfold shiftUp2; split_ifs <;> omega
      have hb : shiftUp2 (i + 1) x ≠ i + 1 := shiftUp2_ne_i (i + 1) x
      simp only [stepCup, ha, hb, ↓reduceIte]
      have hsd : shiftDown2 i (shiftUp2 (i + 1) x) = x := by
        unfold shiftUp2 shiftDown2; split_ifs <;> omega
      rw [hsd]
      have hpx_ne_i : p.fn x ≠ i := fun h => hpxi (p.fn_inj (h.trans (p.invol i (by omega)).symm))
      unfold shiftUp2 shiftDown2; split_ifs <;> omega

lemma stepCapP_stepCupP_snakeR (k i : ℕ) (hi : i + 1 ≤ k) (p : Pairing k) :
    stepCapP k i (Nat.le_of_succ_le hi) (stepCupP k (i + 1) hi p) = (p, false) := by
  simp only [stepCapP, stepCupP]
  have h1 : stepCup (i + 1) p.fn (i + 1) = i + 2 := by simp [stepCup]
  have h2 : stepCup (i + 1) p.fn i = shiftUp2 (i + 1) (p.fn i) := by
    simp only [stepCup, show i ≠ i + 1 by omega, show i ≠ i + 2 by omega, ↓reduceIte]
    have hlt : i < i + 1 := by omega
    simp [shiftDown2, hlt]
  have hne : stepCup (i + 1) p.fn i ≠ i + 1 := by rw [h2]; exact shiftUp2_ne_i (i + 1) _
  refine Prod.ext ?_ (by simp [hne])
  apply Pairing.ext
  intro x hx
  dsimp only
  rw [stepCap_eq_capAux]
  by_cases hxi : x = i
  · subst hxi
    have hy : shiftUp2 x x = stepCup (x + 1) p.fn (x + 1) := by
      rw [h1]; simp [shiftUp2]
    have hab : stepCup (x + 1) p.fn (x + 1) ≠ stepCup (x + 1) p.fn x := by
      rw [h1, h2]; exact (shiftUp2_ne_i1 (x + 1) _).symm
    rw [hy, capAux_of_b hne hab, h2]
    have := p.ne x hx; unfold shiftUp2 shiftDown2; split_ifs <;> omega
  · by_cases hpxi : x = p.fn i
    · subst hpxi
      have hne_i : p.fn i ≠ i := p.ne i (by omega)
      have hy : shiftUp2 i (p.fn i) = stepCup (i + 1) p.fn i := by
        rw [h2]; unfold shiftUp2; split_ifs <;> omega
      rw [hy, capAux_of_a hne, h1, shiftDown2_eq_sub_two i (i + 2) (by omega)]
      simp [p.invol i (by omega)]
    · have hy_ne_a : shiftUp2 i x ≠ stepCup (i + 1) p.fn i := by
        rw [h2]; unfold shiftUp2; split_ifs <;> omega
      have hy_ne_b : shiftUp2 i x ≠ stepCup (i + 1) p.fn (i + 1) := by
        rw [h1]; unfold shiftUp2; split_ifs <;> omega
      rw [capAux_of_other hne hy_ne_a hy_ne_b]
      have ha : shiftUp2 i x ≠ i + 1 := shiftUp2_ne_i1 i x
      have hb : shiftUp2 i x ≠ i + 2 := by unfold shiftUp2; split_ifs <;> omega
      simp only [stepCup, ha, hb, ↓reduceIte]
      have hsd : shiftDown2 (i + 1) (shiftUp2 i x) = x := by
        unfold shiftUp2 shiftDown2; split_ifs <;> omega
      rw [hsd]
      have hpx_ne_i : p.fn x ≠ i := fun h => hpxi (p.fn_inj (h.trans (p.invol i (by omega)).symm))
      unfold shiftUp2 shiftDown2; split_ifs <;> omega

lemma stepCapP_stepCupP_rotL (k i : ℕ) (hi : i + 2 ≤ k) (p : Pairing k) :
    stepCapP k (i + 2) hi (stepCupP k i (Nat.le_trans (Nat.le_add_right i 2) hi) p) =
      stepCapCupP k i hi p := by
  simp only [stepCapP, stepCupP, stepCapCupP]
  have h0 : stepCup i p.fn (i + 2) = shiftUp2 i (p.fn i) := by
    simp only [stepCup, show i + 2 ≠ i by omega, show i + 2 ≠ i + 1 by omega, ↓reduceIte,
      shiftDown2_eq_sub_two i (i + 2) (by omega), Nat.add_sub_cancel]
  have h1 : stepCup i p.fn (i + 2 + 1) = shiftUp2 i (p.fn (i + 1)) := by
    simp only [stepCup, show i + 2 + 1 ≠ i by omega, show i + 2 + 1 ≠ i + 1 by omega, ↓reduceIte,
      shiftDown2_eq_sub_two i (i + 2 + 1) (by omega)]
    rfl
  have hiff : (stepCup i p.fn (i + 2) = i + 2 + 1) ↔ (p.fn i = i + 1) := by
    rw [h0]; unfold shiftUp2; split_ifs <;> omega
  refine Prod.ext ?_ (by simp [hiff])
  apply Pairing.ext
  intro x hx
  dsimp only
  rw [stepCap_eq_capAux]
  by_cases hcl : p.fn i = i + 1
  · have hcl' : stepCup i p.fn (i + 2) = i + 2 + 1 := hiff.mpr hcl
    rw [capAux_of_closed hcl']
    simp only [stepCapCupFn, hcl, ↓reduceIte]
    have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i (by omega)]
    by_cases hx0 : x = i
    · subst hx0; simp [shiftUp2, shiftDown2, stepCup, hcl]
    · by_cases hx1 : x = i + 1
      · subst hx1
        have hlt : i + 1 < i + 2 := by omega
        have hlt0 : i < i + 2 := by omega
        simp [shiftUp2, shiftDown2, stepCup, hlt, hlt0, hpi1]
      · have hy : shiftUp2 (i + 2) x = shiftUp2 i x := by unfold shiftUp2; split_ifs <;> omega
        rw [hy]
        simp only [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, ↓reduceIte, shiftDown2_shiftUp2]
        have hpx_i : p.fn x ≠ i := fun h => hx1 (p.fn_inj (h.trans hpi1.symm))
        have hpx_i1 : p.fn x ≠ i + 1 := fun h => hx0 (p.fn_inj (h.trans hcl.symm))
        unfold shiftUp2 shiftDown2; split_ifs <;> omega
  · have hcl' : stepCup i p.fn (i + 2) ≠ i + 2 + 1 := fun h => hcl (hiff.mp h)
    have hab : stepCup i p.fn (i + 2 + 1) ≠ stepCup i p.fn (i + 2) := by
      rw [h0, h1]; intro h; have := p.fn_inj (shiftUp2_inj i h); omega
    simp only [stepCapCupFn, hcl, ↓reduceIte]
    have ha0 : p.fn i ≠ i := p.ne i (by omega)
    have hb1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) (by omega)
    have hb0 : p.fn (i + 1) ≠ i := fun h => by
      have := p.invol (i + 1) (by omega); rw [h] at this; exact hcl this
    by_cases hx0 : x = i
    · subst hx0
      have hy : shiftUp2 (x + 2) x = x := by simp [shiftUp2]
      have hne_a : x ≠ stepCup x p.fn (x + 2) := by rw [h0]; exact (shiftUp2_ne_i x _).symm
      have hne_b : x ≠ stepCup x p.fn (x + 2 + 1) := by rw [h1]; exact (shiftUp2_ne_i x _).symm
      rw [hy, capAux_of_other hcl' hne_a hne_b]
      simp [stepCup, shiftDown2]
    · by_cases hx1 : x = i + 1
      · subst hx1
        have hy : shiftUp2 (i + 2) (i + 1) = i + 1 := by simp [shiftUp2]
        have hne_a : i + 1 ≠ stepCup i p.fn (i + 2) := by rw [h0]; exact (shiftUp2_ne_i1 i _).symm
        have hne_b : i + 1 ≠ stepCup i p.fn (i + 2 + 1) := by
          rw [h1]; exact (shiftUp2_ne_i1 i _).symm
        rw [hy, capAux_of_other hcl' hne_a hne_b]
        simp [stepCup, shiftDown2]
      · have hy : shiftUp2 (i + 2) x = shiftUp2 i x := by unfold shiftUp2; split_ifs <;> omega
        rw [hy, if_neg hx0, if_neg hx1]
        by_cases hxa : x = p.fn i
        · subst hxa
          have hya : shiftUp2 i (p.fn i) = stepCup i p.fn (i + 2) := h0.symm
          rw [hya, capAux_of_a hcl', h1, if_pos rfl]
          unfold shiftUp2 shiftDown2; split_ifs <;> omega
        · by_cases hxb : x = p.fn (i + 1)
          · subst hxb
            have hyb : shiftUp2 i (p.fn (i + 1)) = stepCup i p.fn (i + 2 + 1) := h1.symm
            rw [hyb, capAux_of_b hcl' hab, h0, if_neg hxa, if_pos rfl]
            unfold shiftUp2 shiftDown2; split_ifs <;> omega
          · have hne_a : shiftUp2 i x ≠ stepCup i p.fn (i + 2) := by
              rw [h0]; exact fun h => hxa (shiftUp2_inj i h)
            have hne_b : shiftUp2 i x ≠ stepCup i p.fn (i + 2 + 1) := by
              rw [h1]; exact fun h => hxb (shiftUp2_inj i h)
            rw [capAux_of_other hcl' hne_a hne_b, if_neg hxa, if_neg hxb]
            simp only [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, ↓reduceIte, shiftDown2_shiftUp2]
            have hpa : p.fn (p.fn i) = i := p.invol i (by omega)
            have hpb : p.fn (p.fn (i + 1)) = i + 1 := p.invol (i + 1) (by omega)
            have hpx_i : p.fn x ≠ i := fun h => hxa (p.fn_inj (h.trans hpa.symm))
            have hpx_i1 : p.fn x ≠ i + 1 := fun h => hxb (p.fn_inj (h.trans hpb.symm))
            unfold shiftUp2 shiftDown2; split_ifs <;> omega

lemma stepCapP_stepCupP_rotR (k i : ℕ) (hi : i + 2 ≤ k) (p : Pairing k) :
    stepCapP k i (Nat.le_trans (Nat.le_add_right i 2) hi) (stepCupP k (i + 2) hi p) =
      stepCapCupP k i hi p := by
  simp only [stepCapP, stepCupP, stepCapCupP]
  have h0 : stepCup (i + 2) p.fn i = shiftUp2 (i + 2) (p.fn i) := by
    simp only [stepCup, show i ≠ i + 2 by omega, show i ≠ i + 3 by omega, ↓reduceIte]
    have : i < i + 2 := by omega
    simp [shiftDown2, this]
  have h1 : stepCup (i + 2) p.fn (i + 1) = shiftUp2 (i + 2) (p.fn (i + 1)) := by
    simp only [stepCup, show i + 1 ≠ i + 2 by omega, show i + 1 ≠ i + 3 by omega, ↓reduceIte]
    have : i + 1 < i + 2 := by omega
    simp [shiftDown2, this]
  have hiff : (stepCup (i + 2) p.fn i = i + 1) ↔ (p.fn i = i + 1) := by
    rw [h0]; unfold shiftUp2; split_ifs <;> omega
  refine Prod.ext ?_ (by simp [hiff])
  apply Pairing.ext
  intro x hx
  dsimp only
  rw [stepCap_eq_capAux]
  by_cases hcl : p.fn i = i + 1
  · have hcl' : stepCup (i + 2) p.fn i = i + 1 := hiff.mpr hcl
    rw [capAux_of_closed hcl']
    simp only [stepCapCupFn, hcl, ↓reduceIte]
    have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i (by omega)]
    by_cases hx0 : x = i
    · subst hx0
      have hlt : ¬ (x + 2 + 1 < x) := by omega
      simp [shiftUp2, shiftDown2, stepCup, hlt, hcl]
    · by_cases hx1 : x = i + 1
      · subst hx1
        have hn : ¬ (i + 2 < i) := by omega
        simp [shiftUp2, shiftDown2, stepCup, hn, hpi1]
      · have hy : shiftUp2 i x = shiftUp2 (i + 2) x := by unfold shiftUp2; split_ifs <;> omega
        rw [hy]
        simp only [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, ↓reduceIte, shiftDown2_shiftUp2]
        have hpx_i : p.fn x ≠ i := fun h => hx1 (p.fn_inj (h.trans hpi1.symm))
        have hpx_i1 : p.fn x ≠ i + 1 := fun h => hx0 (p.fn_inj (h.trans hcl.symm))
        unfold shiftUp2 shiftDown2; split_ifs <;> omega
  · have hcl' : stepCup (i + 2) p.fn i ≠ i + 1 := fun h => hcl (hiff.mp h)
    have hab : stepCup (i + 2) p.fn (i + 1) ≠ stepCup (i + 2) p.fn i := by
      rw [h0, h1]; intro h; have := p.fn_inj (shiftUp2_inj (i + 2) h); omega
    simp only [stepCapCupFn, hcl, ↓reduceIte]
    have ha0 : p.fn i ≠ i := p.ne i (by omega)
    have hb1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) (by omega)
    have hb0 : p.fn (i + 1) ≠ i := fun h => by
      have := p.invol (i + 1) (by omega); rw [h] at this; exact hcl this
    by_cases hx0 : x = i
    · subst hx0
      have hy : shiftUp2 x x = x + 2 := by simp [shiftUp2]
      have hne_a : x + 2 ≠ stepCup (x + 2) p.fn x := by rw [h0]; exact (shiftUp2_ne_i
        (x + 2) _).symm
      have hne_b : x + 2 ≠ stepCup (x + 2) p.fn (x + 1) := by
        rw [h1]; exact (shiftUp2_ne_i (x + 2) _).symm
      rw [hy, capAux_of_other hcl' hne_a hne_b]
      have hn : ¬ (x + 2 + 1 < x) := by omega
      simp [stepCup, shiftDown2, hn]
    · by_cases hx1 : x = i + 1
      · subst hx1
        have hy : shiftUp2 i (i + 1) = i + 3 := by simp [shiftUp2]
        have hne_a : i + 3 ≠ stepCup (i + 2) p.fn i := by
          rw [h0]; exact (shiftUp2_ne_i1 (i + 2) _).symm
        have hne_b : i + 3 ≠ stepCup (i + 2) p.fn (i + 1) := by
          rw [h1]; exact (shiftUp2_ne_i1 (i + 2) _).symm
        rw [hy, capAux_of_other hcl' hne_a hne_b]
        have hn : ¬ (i + 2 < i) := by omega
        simp [stepCup, shiftDown2, hn]
      · have hy : shiftUp2 i x = shiftUp2 (i + 2) x := by unfold shiftUp2; split_ifs <;> omega
        rw [hy, if_neg hx0, if_neg hx1]
        by_cases hxa : x = p.fn i
        · subst hxa
          have hya : shiftUp2 (i + 2) (p.fn i) = stepCup (i + 2) p.fn i := h0.symm
          rw [hya, capAux_of_a hcl', h1, if_pos rfl]
          unfold shiftUp2 shiftDown2; split_ifs <;> omega
        · by_cases hxb : x = p.fn (i + 1)
          · subst hxb
            have hyb : shiftUp2 (i + 2) (p.fn (i + 1)) = stepCup (i + 2) p.fn (i + 1) := h1.symm
            rw [hyb, capAux_of_b hcl' hab, h0, if_neg hxa, if_pos rfl]
            unfold shiftUp2 shiftDown2; split_ifs <;> omega
          · have hne_a : shiftUp2 (i + 2) x ≠ stepCup (i + 2) p.fn i := by
              rw [h0]; exact fun h => hxa (shiftUp2_inj (i + 2) h)
            have hne_b : shiftUp2 (i + 2) x ≠ stepCup (i + 2) p.fn (i + 1) := by
              rw [h1]; exact fun h => hxb (shiftUp2_inj (i + 2) h)
            rw [capAux_of_other hcl' hne_a hne_b, if_neg hxa, if_neg hxb]
            simp only [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, ↓reduceIte, shiftDown2_shiftUp2]
            have hpa : p.fn (p.fn i) = i := p.invol i (by omega)
            have hpb : p.fn (p.fn (i + 1)) = i + 1 := p.invol (i + 1) (by omega)
            have hpx_i : p.fn x ≠ i := fun h => hxa (p.fn_inj (h.trans hpa.symm))
            have hpx_i1 : p.fn x ≠ i + 1 := fun h => hxb (p.fn_inj (h.trans hpb.symm))
            unfold shiftUp2 shiftDown2; split_ifs <;> omega

lemma stepCupP_farCupCup (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) (p : Pairing k) :
    stepCupP (k + 2) (j + 2) (Nat.add_le_add_right hj 2)
      (stepCupP k i (Nat.le_trans hij hj) p) =
    stepCupP (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2))
      (stepCupP k j hj p) := by
  apply Pairing.ext
  intro x hx
  simp only [stepCupP]
  by_cases h1 : x = i
  · subst h1
    simp only [stepCup, shiftUp2, shiftDown2]; split_ifs <;> omega
  · by_cases h2 : x = i + 1
    · subst h2
      simp only [stepCup, shiftUp2, shiftDown2]; split_ifs <;> omega
    · by_cases h3 : x = j + 2
      · subst h3
        simp only [stepCup, shiftUp2, shiftDown2]; split_ifs <;> omega
      · by_cases h4 : x = j + 3
        · subst h4
          simp only [stepCup, shiftUp2, shiftDown2]; split_ifs <;> omega
        · have hs1 : shiftDown2 (j + 2) x ≠ i := by unfold shiftDown2; split_ifs <;> omega
          have hs2 : shiftDown2 (j + 2) x ≠ i + 1 := by unfold shiftDown2; split_ifs <;> omega
          have hs3 : shiftDown2 i x ≠ j := by unfold shiftDown2; split_ifs <;> omega
          have hs4 : shiftDown2 i x ≠ j + 1 := by unfold shiftDown2; split_ifs <;> omega
          simp only [stepCup, h1, h2, h3, h4, hs1, hs2, hs3, hs4, ↓reduceIte]
          rw [shiftUp2_far hij, shiftDown2_far hij]

lemma stepCapP_farCupCapL (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) (p : Pairing (k + 2)) :
    let r := stepCapP (k + 2) (j + 2) (Nat.add_le_add_right hj 2)
      (stepCupP (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)) p)
    let q := stepCapP k j hj p
    r.1 = stepCupP k i (Nat.le_trans hij hj) q.1 ∧ r.2 = q.2 := by
  intro r q
  have hj0 : stepCup i p.fn (j + 2) = shiftUp2 i (p.fn j) := by
    simp only [stepCup, show j + 2 ≠ i by omega, show j + 2 ≠ i + 1 by omega, ↓reduceIte,
      shiftDown2_eq_sub_two i (j + 2) (by omega), Nat.add_sub_cancel]
  have hj1 : stepCup i p.fn (j + 2 + 1) = shiftUp2 i (p.fn (j + 1)) := by
    simp only [stepCup, show j + 2 + 1 ≠ i by omega, show j + 2 + 1 ≠ i + 1 by omega, ↓reduceIte,
      shiftDown2_eq_sub_two i (j + 2 + 1) (by omega)]
    rfl
  have hiff : (stepCup i p.fn (j + 2) = j + 2 + 1) ↔ (p.fn j = j + 1) := by
    rw [hj0]; unfold shiftUp2; split_ifs <;> omega
  refine ⟨?_, by simp [r, q, stepCapP, stepCupP, hiff]⟩
  apply Pairing.ext
  intro x hx
  simp only [r, q, stepCapP, stepCupP]
  rw [stepCap_eq_capAux]
  by_cases h1 : x = i
  · subst h1
    have hy : shiftUp2 (j + 2) x = x := by simp [shiftUp2]; omega
    rw [hy]
    by_cases hcl : p.fn j = j + 1
    · rw [capAux_of_closed (hiff.mpr hcl)]
      simp [stepCup, shiftDown2, show x + 1 < j + 2 by omega]
    · have hcl' : stepCup x p.fn (j + 2) ≠ j + 2 + 1 := fun h => hcl (hiff.mp h)
      have ha : x ≠ stepCup x p.fn (j + 2) := by rw [hj0]; exact (shiftUp2_ne_i x _).symm
      have hb : x ≠ stepCup x p.fn (j + 2 + 1) := by rw [hj1]; exact (shiftUp2_ne_i x _).symm
      rw [capAux_of_other hcl' ha hb]
      simp [stepCup, shiftDown2, show x + 1 < j + 2 by omega]
  · by_cases h2 : x = i + 1
    · subst h2
      have hy : shiftUp2 (j + 2) (i + 1) = i + 1 := by simp [shiftUp2]; omega
      rw [hy]
      by_cases hcl : p.fn j = j + 1
      · rw [capAux_of_closed (hiff.mpr hcl)]
        simp [stepCup, shiftDown2, show i < j + 2 by omega]
      · have hcl' : stepCup i p.fn (j + 2) ≠ j + 2 + 1 := fun h => hcl (hiff.mp h)
        have ha : i + 1 ≠ stepCup i p.fn (j + 2) := by rw [hj0]; exact (shiftUp2_ne_i1 i _).symm
        have hb : i + 1 ≠ stepCup i p.fn (j + 2 + 1) := by
          rw [hj1]; exact (shiftUp2_ne_i1 i _).symm
        rw [capAux_of_other hcl' ha hb]
        simp [stepCup, shiftDown2, show i < j + 2 by omega]
    · simp only [stepCup, h1, h2, ↓reduceIte]
      rw [stepCap_eq_capAux]
      have hy : shiftUp2 (j + 2) x = shiftUp2 i (shiftUp2 j (shiftDown2 i x)) := by
        unfold shiftUp2 shiftDown2; split_ifs <;> omega
      rw [hy]
      have hcap : capAux (j + 2) (stepCup i p.fn) (shiftUp2 i (shiftUp2 j (shiftDown2 i x))) =
          shiftUp2 i (capAux j p.fn (shiftUp2 j (shiftDown2 i x))) := by
        by_cases hcl : p.fn j = j + 1
        · rw [capAux_of_closed (hiff.mpr hcl), capAux_of_closed hcl]
          simp [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, shiftDown2_shiftUp2]
        · have hcl' : stepCup i p.fn (j + 2) ≠ j + 2 + 1 := fun h => hcl (hiff.mp h)
          by_cases ha : shiftUp2 j (shiftDown2 i x) = p.fn j
          · rw [ha, capAux_of_a hcl, ← hj0, capAux_of_a hcl', hj1]
          · by_cases hb : shiftUp2 j (shiftDown2 i x) = p.fn (j + 1)
            · have hab : p.fn (j + 1) ≠ p.fn j := fun h => by have := p.fn_inj h; omega
              have hab' : stepCup i p.fn (j + 2 + 1) ≠ stepCup i p.fn (j + 2) := by
                rw [hj0, hj1]; exact fun h => hab (shiftUp2_inj i h)
              rw [hb, capAux_of_b hcl hab, ← hj1, capAux_of_b hcl' hab', hj0]
            · have ha' : shiftUp2 i (shiftUp2 j (shiftDown2 i x)) ≠ stepCup i p.fn (j + 2) := by
                rw [hj0]; exact fun h => ha (shiftUp2_inj i h)
              have hb' : shiftUp2 i (shiftUp2 j (shiftDown2 i x)) ≠ stepCup i p.fn (j + 2 + 1) := by
                rw [hj1]; exact fun h => hb (shiftUp2_inj i h)
              rw [capAux_of_other hcl' ha' hb', capAux_of_other hcl ha hb]
              simp [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, shiftDown2_shiftUp2]
      rw [hcap]
      have hne := capAux_ne_i hj p (shiftUp2_ne_i j (shiftDown2 i x))
        (shiftUp2_ne_i1 j (shiftDown2 i x))
      set w := capAux j p.fn (shiftUp2 j (shiftDown2 i x))
      unfold shiftUp2 shiftDown2; split_ifs <;> omega

lemma stepCapP_farCupCapR (k i j : ℕ) (hji : j ≤ i) (hi : i ≤ k) (p : Pairing (k + 2)) :
    let r := stepCapP (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2))
      (stepCupP (k + 2) (i + 2) (Nat.add_le_add_right hi 2) p)
    let q := stepCapP k j (Nat.le_trans hji hi) p
    r.1 = stepCupP k i hi q.1 ∧ r.2 = q.2 := by
  intro r q
  have hj0 : stepCup (i + 2) p.fn j = shiftUp2 (i + 2) (p.fn j) := by
    simp only [stepCup, show j ≠ i + 2 by omega, show j ≠ i + 3 by omega, ↓reduceIte]
    have : j < i + 2 := by omega
    simp [shiftDown2, this]
  have hj1 : stepCup (i + 2) p.fn (j + 1) = shiftUp2 (i + 2) (p.fn (j + 1)) := by
    simp only [stepCup, show j + 1 ≠ i + 2 by omega, show j + 1 ≠ i + 3 by omega, ↓reduceIte]
    have : j + 1 < i + 2 := by omega
    simp [shiftDown2, this]
  have hiff : (stepCup (i + 2) p.fn j = j + 1) ↔ (p.fn j = j + 1) := by
    rw [hj0]; unfold shiftUp2; split_ifs <;> omega
  refine ⟨?_, by simp [r, q, stepCapP, stepCupP, hiff]⟩
  apply Pairing.ext
  intro x hx
  simp only [r, q, stepCapP, stepCupP]
  rw [stepCap_eq_capAux]
  by_cases h1 : x = i
  · subst h1
    have hy : shiftUp2 j x = x + 2 := by simp [shiftUp2]; omega
    rw [hy]
    by_cases hcl : p.fn j = j + 1
    · rw [capAux_of_closed (hiff.mpr hcl)]
      simp [stepCup, shiftDown2, show ¬ (x + 2 + 1 < j) by omega]
    · have hcl' : stepCup (x + 2) p.fn j ≠ j + 1 := fun h => hcl (hiff.mp h)
      have ha : x + 2 ≠ stepCup (x + 2) p.fn j := by rw [hj0]; exact (shiftUp2_ne_i (x + 2) _).symm
      have hb : x + 2 ≠ stepCup (x + 2) p.fn (j + 1) := by
        rw [hj1]; exact (shiftUp2_ne_i (x + 2) _).symm
      rw [capAux_of_other hcl' ha hb]
      simp [stepCup, shiftDown2, show ¬ (x + 2 + 1 < j) by omega]
  · by_cases h2 : x = i + 1
    · subst h2
      have hy : shiftUp2 j (i + 1) = i + 3 := by simp [shiftUp2]; omega
      rw [hy]
      by_cases hcl : p.fn j = j + 1
      · rw [capAux_of_closed (hiff.mpr hcl)]
        simp [stepCup, shiftDown2, show ¬ (i + 2 < j) by omega]
      · have hcl' : stepCup (i + 2) p.fn j ≠ j + 1 := fun h => hcl (hiff.mp h)
        have ha : i + 3 ≠ stepCup (i + 2) p.fn j := by
          rw [hj0]; exact (shiftUp2_ne_i1 (i + 2) _).symm
        have hb : i + 3 ≠ stepCup (i + 2) p.fn (j + 1) := by
          rw [hj1]; exact (shiftUp2_ne_i1 (i + 2) _).symm
        rw [capAux_of_other hcl' ha hb]
        simp [stepCup, shiftDown2, show ¬ (i + 2 < j) by omega]
    · simp only [stepCup, h1, h2, ↓reduceIte]
      rw [stepCap_eq_capAux]
      have hy : shiftUp2 j x = shiftUp2 (i + 2) (shiftUp2 j (shiftDown2 i x)) := by
        unfold shiftUp2 shiftDown2; split_ifs <;> omega
      rw [hy]
      have hcap : capAux j (stepCup (i + 2) p.fn) (shiftUp2 (i + 2) (shiftUp2 j (shiftDown2 i x))) =
          shiftUp2 (i + 2) (capAux j p.fn (shiftUp2 j (shiftDown2 i x))) := by
        by_cases hcl : p.fn j = j + 1
        · rw [capAux_of_closed (hiff.mpr hcl), capAux_of_closed hcl]
          simp [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, shiftDown2_shiftUp2]
        · have hcl' : stepCup (i + 2) p.fn j ≠ j + 1 := fun h => hcl (hiff.mp h)
          by_cases ha : shiftUp2 j (shiftDown2 i x) = p.fn j
          · rw [ha, capAux_of_a hcl, ← hj0, capAux_of_a hcl', hj1]
          · by_cases hb : shiftUp2 j (shiftDown2 i x) = p.fn (j + 1)
            · have hab : p.fn (j + 1) ≠ p.fn j := fun h => by have := p.fn_inj h; omega
              have hab' : stepCup (i + 2) p.fn (j + 1) ≠ stepCup (i + 2) p.fn j := by
                rw [hj0, hj1]; exact fun h => hab (shiftUp2_inj (i + 2) h)
              rw [hb, capAux_of_b hcl hab, ← hj1, capAux_of_b hcl' hab', hj0]
            · have ha' : shiftUp2 (i + 2) (shiftUp2 j (shiftDown2 i x)) ≠
                  stepCup (i + 2) p.fn j := by
                rw [hj0]; exact fun h => ha (shiftUp2_inj (i + 2) h)
              have hb' : shiftUp2 (i + 2) (shiftUp2 j (shiftDown2 i x)) ≠
                  stepCup (i + 2) p.fn (j + 1) := by
                rw [hj1]; exact fun h => hb (shiftUp2_inj (i + 2) h)
              rw [capAux_of_other hcl' ha' hb', capAux_of_other hcl ha hb]
              simp [stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, shiftDown2_shiftUp2]
      rw [hcap]
      have hne := capAux_ne_i (Nat.le_trans hji hi) p (shiftUp2_ne_i j (shiftDown2 i x))
        (shiftUp2_ne_i1 j (shiftDown2 i x))
      set w := capAux j p.fn (shiftUp2 j (shiftDown2 i x))
      unfold shiftUp2 shiftDown2; split_ifs <;> omega

lemma capAux_comm_gen {N i m : ℕ} (him : i + 1 < m) (hm_lt : m + 1 < N) (p : Pairing N) :
    (∀ x, x ≠ i → x ≠ i + 1 → x ≠ m → x ≠ m + 1 →
      capAux i (capAux m p.fn) x = capAux m (capAux i p.fn) x) ∧
    ((if p.fn m = m + 1 then delta else 1) *
        (if capAux m p.fn i = i + 1 then delta else 1) =
      (if p.fn i = i + 1 then delta else 1) *
        (if capAux i p.fn m = m + 1 then delta else 1)) := by
  have hp_i_i1 : p.fn i ≠ p.fn (i + 1) := fun h => by have := p.fn_inj h; omega
  have hp_m_m1 : p.fn m ≠ p.fn (m + 1) := fun h => by have := p.fn_inj h; omega
  by_cases hm : p.fn m = m + 1
  · have hcm : capAux m p.fn = p.fn := funext (capAux_of_closed hm)
    have hci_m : capAux i p.fn m = m + 1 := by
      by_cases hi : p.fn i = i + 1
      · rw [capAux_of_closed hi, hm]
      · have h1 : m ≠ p.fn i := fun h => by
          have := congrArg p.fn h; rw [hm, p.invol i (by omega)] at this; omega
        have h2 : m ≠ p.fn (i + 1) := fun h => by
          have := congrArg p.fn h; rw [hm, p.invol (i + 1) (by omega)] at this; omega
        rw [capAux_of_other hi h1 h2, hm]
    refine ⟨fun x _ _ _ _ => by rw [hcm, capAux_of_closed hci_m],
      by rw [hcm, if_pos hm, if_pos hci_m, mul_comm]⟩
  · by_cases hi : p.fn i = i + 1
    · have hci : capAux i p.fn = p.fn := funext (capAux_of_closed hi)
      have hcm_i : capAux m p.fn i = i + 1 := by
        have h1 : i ≠ p.fn m := fun h => by
          have := congrArg p.fn h; rw [hi, p.invol m (by omega)] at this; omega
        have h2 : i ≠ p.fn (m + 1) := fun h => by
          have := congrArg p.fn h; rw [hi, p.invol (m + 1) (by omega)] at this; omega
        rw [capAux_of_other hm h1 h2, hi]
      refine ⟨fun x _ _ _ _ => by rw [hci, capAux_of_closed hcm_i],
        by rw [hci, if_pos hi, if_pos hcm_i, mul_comm]⟩
    · have h_i_m : p.fn i = m ↔ p.fn m = i :=
      ⟨fun h => by rw [← h, p.fn_invol], fun h => by rw [← h, p.fn_invol]⟩
      have h_i_m1 : p.fn i = m + 1 ↔ p.fn (m + 1) = i :=
        ⟨fun h => by rw [← h, p.fn_invol], fun h => by rw [← h, p.fn_invol]⟩
      have h_i1_m : p.fn (i + 1) = m ↔ p.fn m = i + 1 :=
        ⟨fun h => by rw [← h, p.fn_invol], fun h => by rw [← h, p.fn_invol]⟩
      have h_i1_m1 : p.fn (i + 1) = m + 1 ↔ p.fn (m + 1) = i + 1 :=
        ⟨fun h => by rw [← h, p.fn_invol], fun h => by rw [← h, p.fn_invol]⟩
      by_cases h1 : p.fn i = m
      · have hpm : p.fn m = i := h_i_m.mp h1
        by_cases h2 : p.fn (i + 1) = m + 1
        · have hpm1 : p.fn (m + 1) = i + 1 := h_i1_m1.mp h2
          have hcm_i : capAux m p.fn i = i + 1 := by
            have := capAux_of_a hm; rwa [hpm, hpm1] at this
          have hci_m : capAux i p.fn m = m + 1 := by
            have := capAux_of_a hi; rwa [h1, h2] at this
          refine ⟨?_, by rw [if_neg hm, if_neg hi, if_pos hcm_i, if_pos hci_m]⟩
          intro x hx0 hx1 hx2 hx3
          rw [capAux_of_closed hcm_i, capAux_of_closed hci_m,
            capAux_of_other hm (by rwa [hpm]) (by rwa [hpm1]),
            capAux_of_other hi (by rwa [h1]) (by rwa [h2])]
        · have hpm1_ne_i1 : p.fn (m + 1) ≠ i + 1 := fun h => h2 (h_i1_m1.mpr h)
          have hcm_i : capAux m p.fn i = p.fn (m + 1) := by
            have := capAux_of_a hm; rwa [hpm] at this
          have hcm_i1 : capAux m p.fn (i + 1) = p.fn (i + 1) :=
            capAux_of_other hm (by rw [hpm]; omega) hpm1_ne_i1.symm
          have hci_m : capAux i p.fn m = p.fn (i + 1) := by
            have := capAux_of_a hi; rwa [h1] at this
          have hci_m1 : capAux i p.fn (m + 1) = p.fn (m + 1) :=
            capAux_of_other hi (by rw [h1]; omega) (Ne.symm h2)
          have hcm_ne : capAux m p.fn i ≠ i + 1 := by rw [hcm_i]; exact hpm1_ne_i1
          have hci_ne : capAux i p.fn m ≠ m + 1 := by rw [hci_m]; exact h2
          have hne_bd : p.fn (i + 1) ≠ p.fn (m + 1) := fun h => by have := p.fn_inj h; omega
          refine ⟨?_, by rw [if_neg hm, if_neg hi, if_neg hcm_ne, if_neg hci_ne]⟩
          intro x hx0 hx1 hx2 hx3
          by_cases hxb : x = p.fn (i + 1)
          · subst hxb
            have hL : capAux i (capAux m p.fn) (p.fn (i + 1)) = p.fn (m + 1) := by
              rw [← hcm_i1, capAux_of_b hcm_ne (by rw [hcm_i1, hcm_i]; exact hne_bd), hcm_i]
            have hR : capAux m (capAux i p.fn) (p.fn (i + 1)) = p.fn (m + 1) := by
              rw [← hci_m, capAux_of_a hci_ne, hci_m1]
            exact hL.trans hR.symm
          · by_cases hxd : x = p.fn (m + 1)
            · subst hxd
              have hL : capAux i (capAux m p.fn) (p.fn (m + 1)) = p.fn (i + 1) := by
                rw [← hcm_i, capAux_of_a hcm_ne, hcm_i1]
              have hR : capAux m (capAux i p.fn) (p.fn (m + 1)) = p.fn (i + 1) := by
                rw [← hci_m1, capAux_of_b hci_ne (by rw [hci_m1, hci_m]; exact hne_bd.symm), hci_m]
              exact hL.trans hR.symm
            · rw [capAux_of_other hcm_ne (by rwa [hcm_i]) (by rwa [hcm_i1]),
                capAux_of_other hci_ne (by rwa [hci_m]) (by rwa [hci_m1]),
                capAux_of_other hm (by rwa [hpm]) hxd,
                capAux_of_other hi (by rwa [h1]) hxb]
      · by_cases h2 : p.fn i = m + 1
        · have hpm1 : p.fn (m + 1) = i := h_i_m1.mp h2
          by_cases h3 : p.fn (i + 1) = m
          · have hpm : p.fn m = i + 1 := h_i1_m.mp h3
            have hcm_i : capAux m p.fn i = i + 1 := by
              have := capAux_of_b hm hp_m_m1.symm; rwa [hpm1, hpm] at this
            have hci_m : capAux i p.fn m = m + 1 := by
              have := capAux_of_b hi hp_i_i1.symm; rwa [h3, h2] at this
            refine ⟨?_, by rw [if_neg hm, if_neg hi, if_pos hcm_i, if_pos hci_m]⟩
            intro x hx0 hx1 hx2 hx3
            rw [capAux_of_closed hcm_i, capAux_of_closed hci_m,
              capAux_of_other hm (by rwa [hpm]) (by rwa [hpm1]),
              capAux_of_other hi (by rwa [h2]) (by rwa [h3])]
          · have hpm_ne_i1 : p.fn m ≠ i + 1 := fun h => h3 (h_i1_m.mpr h)
            have hcm_i : capAux m p.fn i = p.fn m := by
              have := capAux_of_b hm hp_m_m1.symm; rwa [hpm1] at this
            have hcm_i1 : capAux m p.fn (i + 1) = p.fn (i + 1) :=
              capAux_of_other hm hpm_ne_i1.symm (by rw [hpm1]; omega)
            have hci_m : capAux i p.fn m = p.fn m :=
              capAux_of_other hi (by rw [h2]; omega) (Ne.symm h3)
            have hci_m1 : capAux i p.fn (m + 1) = p.fn (i + 1) := by
              have := capAux_of_a hi; rwa [h2] at this
            have hcm_ne : capAux m p.fn i ≠ i + 1 := by rw [hcm_i]; exact hpm_ne_i1
            have hci_ne : capAux i p.fn m ≠ m + 1 := by rw [hci_m]; exact hm
            have hne_bc : p.fn (i + 1) ≠ p.fn m := fun h => by have := p.fn_inj h; omega
            refine ⟨?_, by rw [if_neg hm, if_neg hi, if_neg hcm_ne, if_neg hci_ne]⟩
            intro x hx0 hx1 hx2 hx3
            by_cases hxb : x = p.fn (i + 1)
            · subst hxb
              have hL : capAux i (capAux m p.fn) (p.fn (i + 1)) = p.fn m := by
                rw [← hcm_i1, capAux_of_b hcm_ne (by rw [hcm_i1, hcm_i]; exact hne_bc), hcm_i]
              have hR : capAux m (capAux i p.fn) (p.fn (i + 1)) = p.fn m := by
                rw [← hci_m1, capAux_of_b hci_ne (by rw [hci_m1, hci_m]; exact hne_bc), hci_m]
              exact hL.trans hR.symm
            · by_cases hxc : x = p.fn m
              · subst hxc
                have hL : capAux i (capAux m p.fn) (p.fn m) = p.fn (i + 1) := by
                  rw [← hcm_i, capAux_of_a hcm_ne, hcm_i1]
                have hR : capAux m (capAux i p.fn) (p.fn m) = p.fn (i + 1) := by
                  rw [← hci_m, capAux_of_a hci_ne, hci_m1]
                exact hL.trans hR.symm
              · rw [capAux_of_other hcm_ne (by rwa [hcm_i]) (by rwa [hcm_i1]),
                  capAux_of_other hci_ne (by rwa [hci_m]) (by rwa [hci_m1]),
                  capAux_of_other hm hxc (by rwa [hpm1]),
                  capAux_of_other hi (by rwa [h2]) hxb]
        · by_cases h3 : p.fn (i + 1) = m
          · have hpm : p.fn m = i + 1 := h_i1_m.mp h3
            have hpm1_ne_i : p.fn (m + 1) ≠ i := fun h => h2 (h_i_m1.mpr h)
            have hcm_i : capAux m p.fn i = p.fn i :=
              capAux_of_other hm (by rw [hpm]; omega) hpm1_ne_i.symm
            have hcm_i1 : capAux m p.fn (i + 1) = p.fn (m + 1) := by
              have := capAux_of_a hm; rwa [hpm] at this
            have hci_m : capAux i p.fn m = p.fn i := by
              have := capAux_of_b hi hp_i_i1.symm; rwa [h3] at this
            have hci_m1 : capAux i p.fn (m + 1) = p.fn (m + 1) :=
              capAux_of_other hi (Ne.symm h2) (by rw [h3]; omega)
            have hcm_ne : capAux m p.fn i ≠ i + 1 := by rw [hcm_i]; exact hi
            have hci_ne : capAux i p.fn m ≠ m + 1 := by rw [hci_m]; exact h2
            have hne_ad : p.fn i ≠ p.fn (m + 1) := fun h => by have := p.fn_inj h; omega
            refine ⟨?_, by rw [if_neg hm, if_neg hi, if_neg hcm_ne, if_neg hci_ne]⟩
            intro x hx0 hx1 hx2 hx3
            by_cases hxa : x = p.fn i
            · subst hxa
              have hL : capAux i (capAux m p.fn) (p.fn i) = p.fn (m + 1) := by
                rw [← hcm_i, capAux_of_a hcm_ne, hcm_i1]
              have hR : capAux m (capAux i p.fn) (p.fn i) = p.fn (m + 1) := by
                rw [← hci_m, capAux_of_a hci_ne, hci_m1]
              exact hL.trans hR.symm
            · by_cases hxd : x = p.fn (m + 1)
              · subst hxd
                have hL : capAux i (capAux m p.fn) (p.fn (m + 1)) = p.fn i := by
                  rw [← hcm_i1, capAux_of_b hcm_ne (by rw [hcm_i1, hcm_i]; exact hne_ad.symm),
                    hcm_i]
                have hR : capAux m (capAux i p.fn) (p.fn (m + 1)) = p.fn i := by
                  rw [← hci_m1, capAux_of_b hci_ne (by rw [hci_m1, hci_m]; exact hne_ad.symm),
                    hci_m]
                exact hL.trans hR.symm
              · rw [capAux_of_other hcm_ne (by rwa [hcm_i]) (by rwa [hcm_i1]),
                  capAux_of_other hci_ne (by rwa [hci_m]) (by rwa [hci_m1]),
                  capAux_of_other hm (by rwa [hpm]) hxd,
                  capAux_of_other hi hxa (by rwa [h3])]
          · by_cases h4 : p.fn (i + 1) = m + 1
            · have hpm1 : p.fn (m + 1) = i + 1 := h_i1_m1.mp h4
              have hpm_ne_i : p.fn m ≠ i := fun h => h1 (h_i_m.mpr h)
              have hcm_i : capAux m p.fn i = p.fn i :=
                capAux_of_other hm hpm_ne_i.symm (by rw [hpm1]; omega)
              have hcm_i1 : capAux m p.fn (i + 1) = p.fn m := by
                have := capAux_of_b hm hp_m_m1.symm; rwa [hpm1] at this
              have hci_m : capAux i p.fn m = p.fn m :=
                capAux_of_other hi (Ne.symm h1) (Ne.symm h3)
              have hci_m1 : capAux i p.fn (m + 1) = p.fn i := by
                have := capAux_of_b hi hp_i_i1.symm; rwa [h4] at this
              have hcm_ne : capAux m p.fn i ≠ i + 1 := by rw [hcm_i]; exact hi
              have hci_ne : capAux i p.fn m ≠ m + 1 := by rw [hci_m]; exact hm
              have hne_ac : p.fn i ≠ p.fn m := fun h => by have := p.fn_inj h; omega
              refine ⟨?_, by rw [if_neg hm, if_neg hi, if_neg hcm_ne, if_neg hci_ne]⟩
              intro x hx0 hx1 hx2 hx3
              by_cases hxa : x = p.fn i
              · subst hxa
                have hL : capAux i (capAux m p.fn) (p.fn i) = p.fn m := by
                  rw [← hcm_i, capAux_of_a hcm_ne, hcm_i1]
                have hR : capAux m (capAux i p.fn) (p.fn i) = p.fn m := by
                  rw [← hci_m1, capAux_of_b hci_ne (by rw [hci_m1, hci_m]; exact hne_ac), hci_m]
                exact hL.trans hR.symm
              · by_cases hxc : x = p.fn m
                · subst hxc
                  have hL : capAux i (capAux m p.fn) (p.fn m) = p.fn i := by
                    rw [← hcm_i1, capAux_of_b hcm_ne (by rw [hcm_i1, hcm_i]; exact hne_ac.symm),
                      hcm_i]
                  have hR : capAux m (capAux i p.fn) (p.fn m) = p.fn i := by
                    rw [← hci_m, capAux_of_a hci_ne, hci_m1]
                  exact hL.trans hR.symm
                · rw [capAux_of_other hcm_ne (by rwa [hcm_i]) (by rwa [hcm_i1]),
                    capAux_of_other hci_ne (by rwa [hci_m]) (by rwa [hci_m1]),
                    capAux_of_other hm hxc (by rwa [hpm1]),
                    capAux_of_other hi hxa (by rwa [h4])]
            · have hpm_ne_i : p.fn m ≠ i := fun h => h1 (h_i_m.mpr h)
              have hpm_ne_i1 : p.fn m ≠ i + 1 := fun h => h3 (h_i1_m.mpr h)
              have hpm1_ne_i : p.fn (m + 1) ≠ i := fun h => h2 (h_i_m1.mpr h)
              have hpm1_ne_i1 : p.fn (m + 1) ≠ i + 1 := fun h => h4 (h_i1_m1.mpr h)
              have hcm_i : capAux m p.fn i = p.fn i :=
                capAux_of_other hm hpm_ne_i.symm hpm1_ne_i.symm
              have hcm_i1 : capAux m p.fn (i + 1) = p.fn (i + 1) :=
                capAux_of_other hm hpm_ne_i1.symm hpm1_ne_i1.symm
              have hci_m : capAux i p.fn m = p.fn m :=
                capAux_of_other hi (Ne.symm h1) (Ne.symm h3)
              have hci_m1 : capAux i p.fn (m + 1) = p.fn (m + 1) :=
                capAux_of_other hi (Ne.symm h2) (Ne.symm h4)
              have hcm_ne : capAux m p.fn i ≠ i + 1 := by rw [hcm_i]; exact hi
              have hci_ne : capAux i p.fn m ≠ m + 1 := by rw [hci_m]; exact hm
              have hne_ac : p.fn i ≠ p.fn m := fun h => by have := p.fn_inj h; omega
              have hne_ad : p.fn i ≠ p.fn (m + 1) := fun h => by have := p.fn_inj h; omega
              have hne_bc : p.fn (i + 1) ≠ p.fn m := fun h => by have := p.fn_inj h; omega
              have hne_bd : p.fn (i + 1) ≠ p.fn (m + 1) := fun h => by have := p.fn_inj h; omega
              refine ⟨?_, by rw [if_neg hm, if_neg hi, if_neg hcm_ne, if_neg hci_ne]⟩
              intro x hx0 hx1 hx2 hx3
              by_cases hxa : x = p.fn i
              · subst hxa
                have hL : capAux i (capAux m p.fn) (p.fn i) = p.fn (i + 1) := by
                  rw [← hcm_i, capAux_of_a hcm_ne, hcm_i1]
                have hR : capAux m (capAux i p.fn) (p.fn i) = p.fn (i + 1) := by
                  rw [capAux_of_other hci_ne (by rw [hci_m]; exact hne_ac)
                    (by rw [hci_m1]; exact hne_ad), capAux_of_a hi]
                exact hL.trans hR.symm
              · by_cases hxb : x = p.fn (i + 1)
                · subst hxb
                  have hL : capAux i (capAux m p.fn) (p.fn (i + 1)) = p.fn i := by
                    rw [← hcm_i1, capAux_of_b hcm_ne (by rw [hcm_i1, hcm_i]; exact hp_i_i1.symm),
                      hcm_i]
                  have hR : capAux m (capAux i p.fn) (p.fn (i + 1)) = p.fn i := by
                    rw [capAux_of_other hci_ne (by rw [hci_m]; exact hne_bc)
                      (by rw [hci_m1]; exact hne_bd), capAux_of_b hi hp_i_i1.symm]
                  exact hL.trans hR.symm
                · by_cases hxc : x = p.fn m
                  · subst hxc
                    have hL : capAux i (capAux m p.fn) (p.fn m) = p.fn (m + 1) := by
                      rw [capAux_of_other hcm_ne (by rw [hcm_i]; exact hne_ac.symm)
                        (by rw [hcm_i1]; exact hne_bc.symm), capAux_of_a hm]
                    have hR : capAux m (capAux i p.fn) (p.fn m) = p.fn (m + 1) := by
                      rw [← hci_m, capAux_of_a hci_ne, hci_m1]
                    exact hL.trans hR.symm
                  · by_cases hxd : x = p.fn (m + 1)
                    · subst hxd
                      have hL : capAux i (capAux m p.fn) (p.fn (m + 1)) = p.fn m := by
                        rw [capAux_of_other hcm_ne (by rw [hcm_i]; exact hne_ad.symm)
                          (by rw [hcm_i1]; exact hne_bd.symm), capAux_of_b hm hp_m_m1.symm]
                      have hR : capAux m (capAux i p.fn) (p.fn (m + 1)) = p.fn m := by
                        rw [← hci_m1,
                          capAux_of_b hci_ne (by rw [hci_m1, hci_m]; exact hp_m_m1.symm), hci_m]
                      exact hL.trans hR.symm
                    · rw [capAux_of_other hcm_ne (by rwa [hcm_i]) (by rwa [hcm_i1]),
                        capAux_of_other hci_ne (by rwa [hci_m]) (by rwa [hci_m1]),
                        capAux_of_other hm hxc hxd, capAux_of_other hi hxa hxb]

lemma capAux_shiftDown_conj {a m : ℕ} {g : ℕ → ℕ}
    (ha_eq : ∀ z, z ≠ m → z ≠ m + 1 → g z ≠ m ∧ g z ≠ m + 1)
    {a0 : ℕ} (ha0 : shiftUp2 m a0 = a) (ha1 : shiftUp2 m (a0 + 1) = a + 1)
    (z : ℕ) (hz0 : z ≠ m) (hz1 : z ≠ m + 1) :
    capAux a0 (fun y => shiftDown2 m (g (shiftUp2 m y))) (shiftDown2 m z) =
      shiftDown2 m (capAux a g z) := by
  have ha_ne0 : a ≠ m := ha0 ▸ shiftUp2_ne_i m a0
  have ha_ne1 : a ≠ m + 1 := ha0 ▸ shiftUp2_ne_i1 m a0
  have ha1_ne0 : a + 1 ≠ m := ha1 ▸ shiftUp2_ne_i m (a0 + 1)
  have ha1_ne1 : a + 1 ≠ m + 1 := ha1 ▸ shiftUp2_ne_i1 m (a0 + 1)
  have hga := ha_eq a ha_ne0 ha_ne1
  have hga1 := ha_eq (a + 1) ha1_ne0 ha1_ne1
  have hcl_iff : (shiftDown2 m (g (shiftUp2 m a0)) = a0 + 1) ↔ (g a = a + 1) := by
    rw [ha0]
    constructor
    · intro h; have := congrArg (shiftUp2 m) h
      rwa [shiftUp2_shiftDown2 m _ hga.1 hga.2, ha1] at this
    · intro h; rw [h, ← ha1, shiftDown2_shiftUp2]
  have hza_iff : (shiftDown2 m z = shiftDown2 m (g a)) ↔ (z = g a) := by
    constructor
    · intro h; have := congrArg (shiftUp2 m) h
      rwa [shiftUp2_shiftDown2 m z hz0 hz1, shiftUp2_shiftDown2 m _ hga.1 hga.2] at this
    · intro h; rw [h]
  have hzb_iff : (shiftDown2 m z = shiftDown2 m (g (a + 1))) ↔ (z = g (a + 1)) := by
    constructor
    · intro h; have := congrArg (shiftUp2 m) h
      rwa [shiftUp2_shiftDown2 m z hz0 hz1, shiftUp2_shiftDown2 m _ hga1.1 hga1.2] at this
    · intro h; rw [h]
  by_cases hcl : g a = a + 1
  · have hcl' : (fun y => shiftDown2 m (g (shiftUp2 m y))) a0 = a0 + 1 := hcl_iff.mpr hcl
    rw [capAux_of_closed hcl', capAux_of_closed hcl, shiftUp2_shiftDown2 m z hz0 hz1]
  · have hcl' : (fun y => shiftDown2 m (g (shiftUp2 m y))) a0 ≠ a0 + 1 :=
      fun h => hcl (hcl_iff.mp h)
    by_cases hza : z = g a
    · have hza' : shiftDown2 m z = (fun y => shiftDown2 m (g (shiftUp2 m y))) a0 := by
        dsimp only; rw [ha0, hza]
      rw [hza', capAux_of_a hcl', hza, capAux_of_a hcl, ha1]
    · by_cases hzb : z = g (a + 1)
      · have hab : g (a + 1) ≠ g a := fun h => hza (hzb.trans h)
        have hab' : (fun y => shiftDown2 m (g (shiftUp2 m y))) (a0 + 1) ≠
            (fun y => shiftDown2 m (g (shiftUp2 m y))) a0 := by
          dsimp only; rw [ha0, ha1]
          intro h; apply hab
          have := congrArg (shiftUp2 m) h
          rwa [shiftUp2_shiftDown2 m _ hga1.1 hga1.2, shiftUp2_shiftDown2 m _ hga.1 hga.2] at this
        have hzb' : shiftDown2 m z = (fun y => shiftDown2 m (g (shiftUp2 m y))) (a0 + 1) := by
          dsimp only; rw [ha1, hzb]
        rw [hzb', capAux_of_b hcl' hab', hzb, capAux_of_b hcl hab, ha0]
      · have hza' : shiftDown2 m z ≠ (fun y => shiftDown2 m (g (shiftUp2 m y))) a0 := by
          dsimp only; rw [ha0]; exact fun h => hza (hza_iff.mp h)
        have hzb' : shiftDown2 m z ≠ (fun y => shiftDown2 m (g (shiftUp2 m y))) (a0 + 1) := by
          dsimp only; rw [ha1]; exact fun h => hzb (hzb_iff.mp h)
        rw [capAux_of_other (i := a0) (f :=
          fun y => shiftDown2 m (g (shiftUp2 m y))) hcl' hza' hzb',
          capAux_of_other hcl hza hzb, shiftUp2_shiftDown2 m z hz0 hz1]

lemma stepCapP_farCapCap (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) (p : Pairing (k + 4)) :
    let r1 := stepCapP (k + 2) (j + 2) (Nat.add_le_add_right hj 2) p
    let r2 := stepCapP k i (Nat.le_trans hij hj) r1.1
    let q1 := stepCapP (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)) p
    let q2 := stepCapP k j hj q1.1
    r2.1 = q2.1 ∧
      (if r1.2 then delta else 1) * (if r2.2 then delta else 1) =
        (if q1.2 then delta else 1) * (if q2.2 then delta else 1) := by
  intro r1 r2 q1 q2
  have hcomm := capAux_comm_gen (N := k + 4) (i := i) (m := j + 2) (by omega) (by omega) p
  have hr1_fn : r1.1.fn = fun y => shiftDown2 (j + 2) (capAux (j + 2) p.fn (shiftUp2 (j + 2) y)) :=
    funext fun y => stepCap_eq_capAux (j + 2) p.fn y
  have hq1_fn : q1.1.fn = fun y => shiftDown2 i (capAux i p.fn (shiftUp2 i y)) :=
    funext fun y => stepCap_eq_capAux i p.fn y
  have hcl_r2 : (r1.1.fn i = i + 1) ↔ (capAux (j + 2) p.fn i = i + 1) := by
    rw [hr1_fn]
    dsimp only
    have hsi : shiftUp2 (j + 2) i = i := by simp [shiftUp2]; omega
    have hne := capAux_ne_i (Nat.add_le_add_right hj 2) p (show i ≠ j + 2 by omega)
      (show i ≠ j + 3 by omega)
    rw [hsi]; unfold shiftDown2; split_ifs <;> omega
  have hcl_q2 : (q1.1.fn j = j + 1) ↔ (capAux i p.fn (j + 2) = j + 3) := by
    rw [hq1_fn]
    dsimp only
    have hsj : shiftUp2 i j = j + 2 := shiftUp2_eq_add_two i j hij
    have hne := capAux_ne_i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)) p
      (show j + 2 ≠ i by omega) (show j + 2 ≠ i + 1 by omega)
    rw [hsj]; unfold shiftDown2; split_ifs <;> omega
  constructor
  · apply Pairing.ext
    intro x hx
    simp only [r2, q2, stepCapP]
    rw [stepCap_eq_capAux, stepCap_eq_capAux, hr1_fn, hq1_fn]
    set z := shiftUp2 (j + 2) (shiftUp2 i x)
    have hz_eq : z = shiftUp2 i (shiftUp2 j x) := shiftUp2_far hij x
    have hz0 : z ≠ i := by unfold z shiftUp2; split_ifs <;> omega
    have hz1 : z ≠ i + 1 := by unfold z shiftUp2; split_ifs <;> omega
    have hz2 : z ≠ j + 2 := shiftUp2_ne_i (j + 2) _
    have hz3 : z ≠ j + 3 := shiftUp2_ne_i1 (j + 2) _
    have hsz1 : shiftUp2 i x = shiftDown2 (j + 2) z := (shiftDown2_shiftUp2 _ _).symm
    have hsz2 : shiftUp2 j x = shiftDown2 i z := by rw [hz_eq, shiftDown2_shiftUp2]
    have hi0 : shiftUp2 (j + 2) i = i := by unfold shiftUp2; rw [if_pos (by omega)]
    have hi1 : shiftUp2 (j + 2) (i + 1) = i + 1 := by unfold shiftUp2; rw [if_pos (by omega)]
    rw [hsz1, hsz2,
      capAux_shiftDown_conj (fun y h1 h2 => capAux_ne_i (Nat.add_le_add_right hj 2) p h1 h2)
        hi0 hi1 z hz2 hz3,
      capAux_shiftDown_conj
        (fun y h1 h2 => capAux_ne_i (Nat.le_trans (Nat.le_trans hij hj)
          (Nat.le_add_right k 2)) p h1 h2)
        (shiftUp2_eq_add_two i j hij) (shiftUp2_eq_add_two i (j + 1) (by omega)) z hz0 hz1,
      shiftDown2_far hij, hcomm.1 z hz0 hz1 hz2 hz3]
  · have hr1b : (r1.2 = true) ↔ (p.fn (j + 2) = j + 3) := by simp [r1, stepCapP]
    have hr2b : (r2.2 = true) ↔ (capAux (j + 2) p.fn i = i + 1) := by
      simpa [r2, stepCapP] using hcl_r2
    have hq1b : (q1.2 = true) ↔ (p.fn i = i + 1) := by simp [q1, stepCapP]
    have hq2b : (q2.2 = true) ↔ (capAux i p.fn (j + 2) = j + 3) := by
      simpa [q2, stepCapP] using hcl_q2
    simp only [hr1b, hr2b, hq1b, hq2b]
    exact hcomm.2

noncomputable def tlGen (k i : ℕ) (hi : i + 2 ≤ k) (v : Pairing k →₀ LP) : Pairing k →₀ LP :=
  v.sum (fun p c =>
    let r := stepCapCupP k i hi p
    c • Finsupp.single r.1 (if r.2 then delta else 1))

lemma tlGen_zero (k i : ℕ) (hi : i + 2 ≤ k) : tlGen k i hi 0 = 0 := by
  simp [tlGen]

lemma tlGen_single (k i : ℕ) (hi : i + 2 ≤ k) (p : Pairing k) (c : LP) :
    tlGen k i hi (Finsupp.single p c) =
      let r := stepCapCupP k i hi p
      c • Finsupp.single r.1 (if r.2 then delta else 1) := by
  simp [tlGen, Finsupp.sum_single_index]

lemma tlGen_add (k i : ℕ) (hi : i + 2 ≤ k) (u v : Pairing k →₀ LP) :
    tlGen k i hi (u + v) = tlGen k i hi u + tlGen k i hi v := by
  simp only [tlGen]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)

lemma tlGen_smul (k i : ℕ) (hi : i + 2 ≤ k) (c : LP) (v : Pairing k →₀ LP) :
    tlGen k i hi (c • v) = c • tlGen k i hi v := by
  simp only [tlGen]
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  congr 1; funext p d
  simp only [Finsupp.smul_single, smul_eq_mul]
  split_ifs <;> simp [mul_assoc]

lemma kbStep_cross_eq (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cross pos k i hi) v =
      (if pos then A else Ainv) • v + (if pos then Ainv else A) • tlGen k i hi v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbStep_zero, tlGen_zero]
  | add u w ihu ihw =>
    simp only [kbStep_add, tlGen_add, ihu, ihw, smul_add]
    abel
  | single p c =>
    simp only [kbStep_single, kbBasis, tlGen_single, smul_add, Finsupp.smul_single, smul_eq_mul]
    congr 2 <;> ring

lemma tlGen_eq_cap_cup (k i : ℕ) (hi : i ≤ k) (v : Pairing (k + 2) →₀ LP) :
    tlGen (k + 2) i (Nat.add_le_add_right hi 2) v =
      kbStep (.cup k i hi) (kbStep (.cap k i hi) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [tlGen_zero, kbStep_zero]
  | add u w ihu ihw => simp [tlGen_add, kbStep_add, ihu, ihw]
  | single p c =>
    simp only [tlGen_single, kbStep_single, kbBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h := stepCapCupP_eq_cup_cap k i hi p
    simp only [← h]

lemma stepCapCupP_idem (k i : ℕ) (hi : i + 2 ≤ k) (p : Pairing k) :
    stepCapCupP k i hi (stepCapCupP k i hi p).1 = ((stepCapCupP k i hi p).1, true) := by
  have hpi : (stepCapCupP k i hi p).1.fn i = i + 1 := by
    simp only [stepCapCupP, stepCapCupFn]
    split_ifs with h
    · exact h
    · rfl
  have hpi' : stepCapCupFn i p.fn i = i + 1 := hpi
  refine Prod.ext ?_ (by simp [stepCapCupP, hpi'])
  apply Pairing.ext
  intro x _
  simp [stepCapCupP, stepCapCupFn]

lemma tlGen_idem (k i : ℕ) (hi : i + 2 ≤ k) (v : Pairing k →₀ LP) :
    tlGen k i hi (tlGen k i hi v) = delta • tlGen k i hi v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [tlGen_zero]
  | add u w ihu ihw => simp [tlGen_add, ihu, ihw, smul_add]
  | single p c =>
    simp only [tlGen_single, Finsupp.smul_single, smul_eq_mul]
    rw [stepCapCupP_idem]
    simp only [↓reduceIte]
    congr 1; ring

lemma stepCapCupP_braidL (k i : ℕ) (hi : i + 3 ≤ k) (p : Pairing k) :
    let r1 := stepCapCupP k i (Nat.le_of_succ_le hi) p
    let r2 := stepCapCupP k (i + 1) hi r1.1
    let r3 := stepCapCupP k i (Nat.le_of_succ_le hi) r2.1
    r2.2 = false ∧ r3.2 = false ∧ r3.1 = r1.1 := by
  intro r1 r2 r3
  have h1i : r1.1.fn i = i + 1 := by
    simp only [r1, stepCapCupP, stepCapCupFn]
    split_ifs with h
    · exact h
    · rfl
  have h1i1 : r1.1.fn (i + 1) = i := by rw [← h1i, r1.1.invol i (by omega)]
  have hr2_ne : r1.1.fn (i + 1) ≠ i + 2 := by rw [h1i1]; omega
  have hr2_f : r2.2 = false := by simp [r2, stepCapCupP, hr2_ne]
  have hc_ne_i : r1.1.fn (i + 2) ≠ i := fun h => by
    have := r1.1.fn_inj (h.trans h1i1.symm); omega
  have hc_ne_i1 : r1.1.fn (i + 2) ≠ i + 1 := fun h => by
    have := r1.1.fn_inj (h.trans h1i.symm); omega
  have hc_ne_i2 : r1.1.fn (i + 2) ≠ i + 2 := r1.1.ne (i + 2) (by omega)
  have hr2_i : r2.1.fn i = r1.1.fn (i + 2) := by
    simp [r2, stepCapCupP, stepCapCupFn, h1i1, show i ≠ i + 2 by omega]
  have hr2_i1 : r2.1.fn (i + 1) = i + 2 := by
    simp [r2, stepCapCupP, stepCapCupFn, hr2_ne]
  have hr3_ne : r2.1.fn i ≠ i + 1 := by rw [hr2_i]; exact hc_ne_i1
  have hr3_f : r3.2 = false := by simp [r3, stepCapCupP, hr3_ne]
  refine ⟨hr2_f, hr3_f, ?_⟩
  apply Pairing.ext
  intro x hx
  change stepCapCupFn i r2.1.fn x = r1.1.fn x
  unfold stepCapCupFn
  rw [if_neg hr3_ne, hr2_i, hr2_i1]
  by_cases h0 : x = i
  · rw [if_pos h0, h0, h1i]
  · by_cases h1 : x = i + 1
    · rw [if_neg h0, if_pos h1, h1, h1i1]
    · by_cases h2 : x = r1.1.fn (i + 2)
      · rw [if_neg h0, if_neg h1, if_pos h2, h2, r1.1.invol (i + 2) (by omega)]
      · by_cases h3 : x = i + 2
        · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3, h3]
        · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
          change stepCapCupFn (i + 1) r1.1.fn x = r1.1.fn x
          unfold stepCapCupFn
          rw [if_neg hr2_ne, h1i1, if_neg h1, if_neg h3, if_neg h0, if_neg h2]

lemma stepCapCupP_braidR (k i : ℕ) (hi : i + 3 ≤ k) (p : Pairing k) :
    let r1 := stepCapCupP k (i + 1) hi p
    let r2 := stepCapCupP k i (Nat.le_of_succ_le hi) r1.1
    let r3 := stepCapCupP k (i + 1) hi r2.1
    r2.2 = false ∧ r3.2 = false ∧ r3.1 = r1.1 := by
  intro r1 r2 r3
  have h1i1 : r1.1.fn (i + 1) = i + 2 := by
    simp only [r1, stepCapCupP, stepCapCupFn]
    split_ifs with h
    · exact h
    · rfl
  have h1i2 : r1.1.fn (i + 2) = i + 1 := by rw [← h1i1, r1.1.invol (i + 1) (by omega)]
  have hc_ne_i : r1.1.fn i ≠ i := r1.1.ne i (by omega)
  have hc_ne_i1 : r1.1.fn i ≠ i + 1 := fun h => by
    have := r1.1.fn_inj (h.trans h1i2.symm); omega
  have hc_ne_i2 : r1.1.fn i ≠ i + 2 := fun h => by
    have := r1.1.fn_inj (h.trans h1i1.symm); omega
  have hr2_f : r2.2 = false := by simp [r2, stepCapCupP, hc_ne_i1]
  have hr2_i1 : r2.1.fn (i + 1) = i := by
    simp [r2, stepCapCupP, stepCapCupFn, hc_ne_i1]
  have hr2_i2 : r2.1.fn (i + 2) = r1.1.fn i := by
    simp [r2, stepCapCupP, stepCapCupFn, hc_ne_i1, h1i1, Ne.symm hc_ne_i2]
  have hr3_ne : r2.1.fn (i + 1) ≠ i + 2 := by rw [hr2_i1]; omega
  have hr3_f : r3.2 = false := by simp [r3, stepCapCupP, hr3_ne]
  refine ⟨hr2_f, hr3_f, ?_⟩
  apply Pairing.ext
  intro x hx
  change stepCapCupFn (i + 1) r2.1.fn x = r1.1.fn x
  unfold stepCapCupFn
  rw [if_neg hr3_ne, hr2_i1, hr2_i2]
  by_cases h0 : x = i + 1
  · rw [if_pos h0, h0, h1i1]
  · by_cases h1 : x = i + 2
    · rw [if_neg h0, if_pos h1, h1, h1i2]
    · by_cases h2 : x = i
      · rw [if_neg h0, if_neg h1, if_pos h2, h2]
      · by_cases h3 : x = r1.1.fn i
        · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3, h3, r1.1.invol i (by omega)]
        · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
          change stepCapCupFn i r1.1.fn x = r1.1.fn x
          unfold stepCapCupFn
          rw [if_neg hc_ne_i1, h1i1, if_neg h2, if_neg h0, if_neg h3, if_neg h1]

lemma tlGen_braidL (k i : ℕ) (hi : i + 3 ≤ k) (v : Pairing k →₀ LP) :
    tlGen k i (Nat.le_of_succ_le hi)
      (tlGen k (i + 1) hi (tlGen k i (Nat.le_of_succ_le hi) v)) =
    tlGen k i (Nat.le_of_succ_le hi) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [tlGen_zero]
  | add u w ihu ihw => simp [tlGen_add, ihu, ihw]
  | single p c =>
    have hb := stepCapCupP_braidL k i hi p
    simp only [tlGen_single, Finsupp.smul_single]
    rw [hb.1, hb.2.1, hb.2.2]
    simp

lemma tlGen_braidR (k i : ℕ) (hi : i + 3 ≤ k) (v : Pairing k →₀ LP) :
    tlGen k (i + 1) hi
      (tlGen k i (Nat.le_of_succ_le hi) (tlGen k (i + 1) hi v)) =
    tlGen k (i + 1) hi v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [tlGen_zero]
  | add u w ihu ihw => simp [tlGen_add, ihu, ihw]
  | single p c =>
    have hb := stepCapCupP_braidR k i hi p
    simp only [tlGen_single, Finsupp.smul_single]
    rw [hb.1, hb.2.1, hb.2.2]
    simp

lemma kb_snakeL (k i : ℕ) (hi : i + 1 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cap k (i + 1) hi) (kbStep (.cup k i (Nat.le_of_succ_le hi)) v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbStep_zero]
  | add u w ihu ihw => simp [kbStep_add, ihu, ihw]
  | single p c =>
    simp only [kbStep_single, kbBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [stepCapP_stepCupP_snakeL]; simp

lemma kb_snakeR (k i : ℕ) (hi : i + 1 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cap k i (Nat.le_of_succ_le hi)) (kbStep (.cup k (i + 1) hi) v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbStep_zero]
  | add u w ihu ihw => simp [kbStep_add, ihu, ihw]
  | single p c =>
    simp only [kbStep_single, kbBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [stepCapP_stepCupP_snakeR]; simp

lemma kb_cup_cap_same (k i : ℕ) (hi : i ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cap k i hi) (kbStep (.cup k i hi) v) = delta • v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbStep_zero]
  | add u w ihu ihw => simp [kbStep_add, ihu, ihw, smul_add]
  | single p c =>
    simp only [kbStep_single, kbBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [stepCapP_stepCupP_same]; simp [mul_comm]

lemma kb_farCupCup (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cup (k + 2) (j + 2) (Nat.add_le_add_right hj 2))
      (kbStep (.cup k i (Nat.le_trans hij hj)) v) =
    kbStep (.cup (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)))
      (kbStep (.cup k j hj) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbStep_zero]
  | add u w ihu ihw => simp [kbStep_add, ihu, ihw]
  | single p c =>
    simp only [kbStep_single, kbBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [stepCupP_farCupCup k i j hij hj p]

lemma kb_farCapCap (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) (v : Pairing (k + 4) →₀ LP) :
    kbStep (.cap k i (Nat.le_trans hij hj))
      (kbStep (.cap (k + 2) (j + 2) (Nat.add_le_add_right hj 2)) v) =
    kbStep (.cap k j hj)
      (kbStep (.cap (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2))) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbStep_zero]
  | add u w ihu ihw => simp [kbStep_add, ihu, ihw]
  | single p c =>
    have hf := stepCapP_farCapCap k i j hij hj p
    simp only [kbStep_single, kbBasis, Finsupp.smul_single, smul_eq_mul]
    rw [hf.1, mul_assoc, mul_assoc, hf.2]

lemma kb_farCupCapL (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) (v : Pairing (k + 2) →₀ LP) :
    kbStep (.cap (k + 2) (j + 2) (Nat.add_le_add_right hj 2))
      (kbStep (.cup (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2))) v) =
    kbStep (.cup k i (Nat.le_trans hij hj)) (kbStep (.cap k j hj) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbStep_zero]
  | add u w ihu ihw => simp [kbStep_add, ihu, ihw]
  | single p c =>
    have hf := stepCapP_farCupCapL k i j hij hj p
    simp only [kbStep_single, kbBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hf.1, hf.2]

lemma kb_farCupCapR (k i j : ℕ) (hji : j ≤ i) (hi : i ≤ k) (v : Pairing (k + 2) →₀ LP) :
    kbStep (.cap (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)))
      (kbStep (.cup (k + 2) (i + 2) (Nat.add_le_add_right hi 2)) v) =
    kbStep (.cup k i hi) (kbStep (.cap k j (Nat.le_trans hji hi)) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [kbStep_zero]
  | add u w ihu ihw => simp [kbStep_add, ihu, ihw]
  | single p c =>
    have hf := stepCapP_farCupCapR k i j hji hi p
    simp only [kbStep_single, kbBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hf.1, hf.2]

lemma kb_farCupCrossL (pos : Bool) (k i j : ℕ) (hij : i ≤ j) (hj : j + 2 ≤ k)
    (v : Pairing k →₀ LP) :
    kbStep (.cross pos (k + 2) (j + 2) (Nat.add_le_add_right hj 2))
      (kbStep (.cup k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj))) v) =
    kbStep (.cup k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
      (kbStep (.cross pos k j hj) v) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hjm : j ≤ m := by omega
  simp only [kbStep_cross_eq, kbStep_add, kbStep_smul]
  congr 2
  rw [tlGen_eq_cap_cup (m + 2) (j + 2) (by omega), tlGen_eq_cap_cup m j hjm,
    kb_farCupCapL m i j hij hjm, kb_farCupCup m i j hij hjm]

lemma kb_farCupCrossR (pos : Bool) (k i j : ℕ) (hji : j + 2 ≤ i) (hi : i ≤ k)
    (v : Pairing k →₀ LP) :
    kbStep (.cross pos (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)))
      (kbStep (.cup k i hi) v) =
    kbStep (.cup k i hi) (kbStep (.cross pos k j (Nat.le_trans hji hi)) v) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
  have hji' : j ≤ i' := by omega
  have hi' : i' ≤ m := by omega
  simp only [kbStep_cross_eq, kbStep_add, kbStep_smul]
  congr 2
  rw [tlGen_eq_cap_cup (m + 2) j (by omega), tlGen_eq_cap_cup m j (by omega),
    kb_farCupCapR m i' j hji' hi', ← kb_farCupCup m j i' hji' hi']

lemma kb_farCapCrossL (pos : Bool) (k i j : ℕ) (hij : i ≤ j) (hj : j + 2 ≤ k)
    (v : Pairing (k + 2) →₀ LP) :
    kbStep (.cap k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
      (kbStep (.cross pos (k + 2) (j + 2) (Nat.add_le_add_right hj 2)) v) =
    kbStep (.cross pos k j hj)
      (kbStep (.cap k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj))) v) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hjm : j ≤ m := by omega
  simp only [kbStep_cross_eq, kbStep_add, kbStep_smul]
  congr 2
  rw [tlGen_eq_cap_cup (m + 2) (j + 2) (by omega), tlGen_eq_cap_cup m j hjm,
    kb_farCupCapR m j i hij hjm, kb_farCapCap m i j hij hjm]

lemma kb_farCapCrossR (pos : Bool) (k i j : ℕ) (hji : j + 2 ≤ i) (hi : i ≤ k)
    (v : Pairing (k + 2) →₀ LP) :
    kbStep (.cap k i hi)
      (kbStep (.cross pos (k + 2) j
        (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2))) v) =
    kbStep (.cross pos k j (Nat.le_trans hji hi)) (kbStep (.cap k i hi) v) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
  have hji' : j ≤ i' := by omega
  have hi' : i' ≤ m := by omega
  simp only [kbStep_cross_eq, kbStep_add, kbStep_smul]
  congr 2
  rw [tlGen_eq_cap_cup (m + 2) j (by omega), tlGen_eq_cap_cup m j (by omega),
    kb_farCupCapL m j i' hji' hi', ← kb_farCapCap m j i' hji' hi']

lemma kb_farCrossCross (p₁ p₂ : Bool) (k i j : ℕ) (hij : i + 2 ≤ j) (hj : j + 2 ≤ k)
    (v : Pairing k →₀ LP) :
    kbStep (.cross p₂ k j hj)
      (kbStep (.cross p₁ k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj))) v) =
    kbStep (.cross p₁ k i (Nat.le_trans hij (Nat.le_trans (Nat.le_add_right j 2) hj)))
      (kbStep (.cross p₂ k j hj) v) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  have hij' : i ≤ j' := by omega
  have hj' : j' ≤ m := by omega
  have hcomm_tl : ∀ w : Pairing (m + 4) →₀ LP,
      tlGen (m + 4) (j' + 2) (by omega) (tlGen (m + 4) i (by omega) w) =
      tlGen (m + 4) i (by omega) (tlGen (m + 4) (j' + 2) (by omega) w) := by
    intro w
    rw [tlGen_eq_cap_cup (m + 2) (j' + 2) (by omega), tlGen_eq_cap_cup (m + 2) i (by omega),
      tlGen_eq_cap_cup (m + 2) i (by omega), tlGen_eq_cap_cup (m + 2) (j' + 2) (by omega),
      kb_farCupCapL m i j' hij' hj', kb_farCupCup m i j' hij' hj',
      ← kb_farCapCap m i j' hij' hj', ← kb_farCupCapR m j' i hij' hj']
  simp only [kbStep_cross_eq, tlGen_add, tlGen_smul, smul_add, smul_smul, hcomm_tl]
  have hc1 : (if p₂ then A else Ainv) * (if p₁ then A else Ainv) =
      (if p₁ then A else Ainv) * (if p₂ then A else Ainv) := mul_comm _ _
  have hc2 : (if p₂ then A else Ainv) * (if p₁ then Ainv else A) =
      (if p₁ then Ainv else A) * (if p₂ then A else Ainv) := mul_comm _ _
  have hc3 : (if p₂ then Ainv else A) * (if p₁ then A else Ainv) =
      (if p₁ then A else Ainv) * (if p₂ then Ainv else A) := mul_comm _ _
  have hc4 : (if p₂ then Ainv else A) * (if p₁ then Ainv else A) =
      (if p₁ then Ainv else A) * (if p₂ then Ainv else A) := mul_comm _ _
  rw [hc1, hc2, hc3, hc4]; abel

lemma kb_rotL (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cap k (i + 2) hi)
      (kbStep (.cross pos (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi)))
        (kbStep (.cup k i (Nat.le_trans (Nat.le_add_right i 2) hi)) v)) =
    kbStep (.cross (!pos) k i hi) v := by
  have hterm1 : ∀ w : Pairing k →₀ LP,
      kbStep (.cap k (i + 2) hi)
        (kbStep (.cup k i (Nat.le_trans (Nat.le_add_right i 2) hi)) w) =
      tlGen k i hi w := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp [kbStep_zero, tlGen_zero]
    | add u w ihu ihw => simp [kbStep_add, tlGen_add, ihu, ihw]
    | single p c =>
      simp only [kbStep_single, kbBasis, tlGen_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [stepCapP_stepCupP_rotL]
  have hterm2 : ∀ w : Pairing k →₀ LP,
      kbStep (.cap k (i + 2) hi)
        (tlGen (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
          (kbStep (.cup k i (Nat.le_trans (Nat.le_add_right i 2) hi)) w)) = w := by
    intro w
    rw [tlGen_eq_cap_cup k (i + 1) (by omega),
      kb_snakeL k i (by omega), kb_snakeL k (i + 1) hi]
  rw [kbStep_cross_eq, kbStep_add, kbStep_smul, kbStep_smul, hterm1, hterm2, kbStep_cross_eq]
  cases pos <;> simp [add_comm]

lemma kb_rotR (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cap k i (Nat.le_trans (Nat.le_add_right i 2) hi))
      (kbStep (.cross pos (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi)))
        (kbStep (.cup k (i + 2) hi) v)) =
    kbStep (.cross (!pos) k i hi) v := by
  have hterm1 : ∀ w : Pairing k →₀ LP,
      kbStep (.cap k i (Nat.le_trans (Nat.le_add_right i 2) hi))
        (kbStep (.cup k (i + 2) hi) w) =
      tlGen k i hi w := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp [kbStep_zero, tlGen_zero]
    | add u w ihu ihw => simp [kbStep_add, tlGen_add, ihu, ihw]
    | single p c =>
      simp only [kbStep_single, kbBasis, tlGen_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [stepCapP_stepCupP_rotR]
  have hterm2 : ∀ w : Pairing k →₀ LP,
      kbStep (.cap k i (Nat.le_trans (Nat.le_add_right i 2) hi))
        (tlGen (k + 2) (i + 1) (Nat.le_succ_of_le (Nat.succ_le_succ hi))
          (kbStep (.cup k (i + 2) hi) w)) = w := by
    intro w
    rw [tlGen_eq_cap_cup k (i + 1) (by omega),
      kb_snakeR k (i + 1) hi, kb_snakeR k i (by omega)]
  rw [kbStep_cross_eq, kbStep_add, kbStep_smul, kbStep_smul, hterm1, hterm2, kbStep_cross_eq]
  cases pos <;> simp [add_comm]

lemma kb_r1Right (pos : Bool) (k i : ℕ) (hi : i + 1 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cap k (i + 1) hi)
      (kbStep (.cross pos (k + 2) i (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ (k + 1))))
        (kbStep (.cup k (i + 1) hi) v)) =
    (LaurentPolynomial.C (-1) * LaurentPolynomial.T (if pos then 3 else -3)) • v := by
  rw [kbStep_cross_eq, kbStep_add, kbStep_smul, kbStep_smul, kb_cup_cap_same,
    tlGen_eq_cap_cup k i (by omega), kb_snakeR k i hi, kb_snakeL k i hi, smul_smul, ← add_smul]
  congr 1
  cases pos
  · simp [Ainv_mul_delta_add_A]
  · simp [A_mul_delta_add_Ainv]

lemma kb_r1Left (pos : Bool) (k i : ℕ) (hi : i + 1 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cap k i (Nat.le_of_succ_le hi))
      (kbStep (.cross pos (k + 2) (i + 1) (Nat.succ_le_succ (Nat.succ_le_succ hi)))
        (kbStep (.cup k i (Nat.le_of_succ_le hi)) v)) =
    (LaurentPolynomial.C (-1) * LaurentPolynomial.T (if pos then 3 else -3)) • v := by
  rw [kbStep_cross_eq, kbStep_add, kbStep_smul, kbStep_smul, kb_cup_cap_same,
    tlGen_eq_cap_cup k (i + 1) hi, kb_snakeL k i hi, kb_snakeR k i hi, smul_smul, ← add_smul]
  congr 1
  cases pos
  · simp [Ainv_mul_delta_add_A]
  · simp [A_mul_delta_add_Ainv]

lemma kb_r1Cup (pos : Bool) (k i : ℕ) (hi : i ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cross pos (k + 2) i (Nat.add_le_add_right hi 2)) (kbStep (.cup k i hi) v) =
    (LaurentPolynomial.C (-1) * LaurentPolynomial.T (if pos then -3 else 3)) •
      kbStep (.cup k i hi) v := by
  rw [kbStep_cross_eq, tlGen_eq_cap_cup k i hi, kb_cup_cap_same, kbStep_smul, smul_smul,
    ← add_smul]
  congr 1
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_one, neg_mul, one_mul]
    rw [add_comm]; exact A_mul_delta_add_Ainv
  · simp only [↓reduceIte, map_neg, map_one, neg_mul, one_mul]
    rw [add_comm]; exact Ainv_mul_delta_add_A

lemma kb_r1Cap (pos : Bool) (k i : ℕ) (hi : i ≤ k) (v : Pairing (k + 2) →₀ LP) :
    kbStep (.cap k i hi) (kbStep (.cross pos (k + 2) i (Nat.add_le_add_right hi 2)) v) =
    (LaurentPolynomial.C (-1) * LaurentPolynomial.T (if pos then -3 else 3)) •
      kbStep (.cap k i hi) v := by
  rw [kbStep_cross_eq, kbStep_add, kbStep_smul, kbStep_smul, tlGen_eq_cap_cup k i hi,
    kb_cup_cap_same, smul_smul, ← add_smul]
  congr 1
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_one, neg_mul, one_mul]
    rw [add_comm]; exact A_mul_delta_add_Ainv
  · simp only [↓reduceIte, map_neg, map_one, neg_mul, one_mul]
    rw [add_comm]; exact Ainv_mul_delta_add_A

lemma kb_r2 (pos : Bool) (k i : ℕ) (hi : i + 2 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cross (!pos) k i hi) (kbStep (.cross pos k i hi) v) = v := by
  simp only [kbStep_cross_eq, tlGen_add, tlGen_smul, tlGen_idem, smul_add, smul_smul]
  cases pos <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · calc (A * Ainv) • v + (A * A) • tlGen k i hi v +
          ((Ainv * Ainv) • tlGen k i hi v + (Ainv * (A * delta)) • tlGen k i hi v)
        = (A * Ainv) • v + (A * A + Ainv * Ainv + Ainv * A * delta) • tlGen k i hi v := by
          simp only [add_smul, mul_assoc]; abel
      _ = v := by rw [A_mul_Ainv, Ainv_mul_A, one_mul, A_sq_add_Ainv_sq_add_delta, zero_smul,
          one_smul, add_zero]
  · calc (Ainv * A) • v + (Ainv * Ainv) • tlGen k i hi v +
          ((A * A) • tlGen k i hi v + (A * (Ainv * delta)) • tlGen k i hi v)
        = (Ainv * A) • v + (A * A + Ainv * Ainv + A * Ainv * delta) • tlGen k i hi v := by
          simp only [add_smul, mul_assoc]; abel
      _ = v := by rw [Ainv_mul_A, A_mul_Ainv, one_mul, A_sq_add_Ainv_sq_add_delta, zero_smul,
          one_smul, add_zero]

lemma r3_abstract {M : Type*} [AddCommGroup M] [Module LP M]
    (c1 c2 : LP) (hc_inv : c1 * c2 = 1) (hc_quad : c1 * c1 + c2 * c2 + delta = 0)
    (e1 e2 : M →ₗ[LP] M)
    (hi1 : ∀ x, e1 (e1 x) = delta • e1 x) (hi2 : ∀ x, e2 (e2 x) = delta • e2 x)
    (hb1 : ∀ x, e1 (e2 (e1 x)) = e1 x) (hb2 : ∀ x, e2 (e1 (e2 x)) = e2 x) (v : M) :
    let g1 := fun x => c1 • x + c2 • e1 x
    let g2 := fun x => c1 • x + c2 • e2 x
    g1 (g2 (g1 v)) = g2 (g1 (g2 v)) := by
  intro g1 g2
  have hc_sum : c1 * c1 * c2 + c2 * c1 * c1 + c2 * c1 * c2 * delta + c2 * c2 * c2 = c1 := by
    linear_combination c2 * hc_quad + (c1 + c2 * delta) * hc_inv
  have h1 : c1 * c2 * c1 = c1 := by rw [hc_inv, one_mul]
  have h2 : c1 * c2 * c2 = c2 := by rw [hc_inv, one_mul]
  have h3 : c2 * c2 * c1 = c2 := by rw [mul_assoc, mul_comm c2 c1, hc_inv, mul_one]
  simp only [g1, g2, map_add, map_smul, smul_add, smul_smul, hi1, hi2, hb1, hb2, ← mul_assoc]
  have hL : (c1 * c1 * c1) • v + (c1 * c1 * c2) • e1 v +
      ((c1 * c2 * c1) • e2 v + (c1 * c2 * c2) • e2 (e1 v)) +
      ((c2 * c1 * c1) • e1 v + (c2 * c1 * c2 * delta) • e1 v +
        ((c2 * c2 * c1) • e1 (e2 v) + (c2 * c2 * c2) • e1 v)) =
      (c1 * c1 * c1) • v +
        (c1 * c1 * c2 + c2 * c1 * c1 + c2 * c1 * c2 * delta + c2 * c2 * c2) • e1 v +
        (c1 * c2 * c1) • e2 v + (c1 * c2 * c2) • e2 (e1 v) + (c2 * c2 * c1) • e1 (e2 v) := by
    simp only [add_smul]; abel
  have hR : (c1 * c1 * c1) • v + (c1 * c1 * c2) • e2 v +
      ((c1 * c2 * c1) • e1 v + (c1 * c2 * c2) • e1 (e2 v)) +
      ((c2 * c1 * c1) • e2 v + (c2 * c1 * c2 * delta) • e2 v +
        ((c2 * c2 * c1) • e2 (e1 v) + (c2 * c2 * c2) • e2 v)) =
      (c1 * c1 * c1) • v + (c1 * c2 * c1) • e1 v +
        (c1 * c1 * c2 + c2 * c1 * c1 + c2 * c1 * c2 * delta + c2 * c2 * c2) • e2 v +
        (c2 * c2 * c1) • e2 (e1 v) + (c1 * c2 * c2) • e1 (e2 v) := by
    simp only [add_smul]; abel
  rw [hL, hR, hc_sum, h1, h2, h3]

lemma kb_r3 (pos : Bool) (k i : ℕ) (hi : i + 3 ≤ k) (v : Pairing k →₀ LP) :
    kbStep (.cross pos k i (Nat.le_of_succ_le hi))
      (kbStep (.cross pos k (i + 1) hi)
        (kbStep (.cross pos k i (Nat.le_of_succ_le hi)) v)) =
    kbStep (.cross pos k (i + 1) hi)
      (kbStep (.cross pos k i (Nat.le_of_succ_le hi))
        (kbStep (.cross pos k (i + 1) hi) v)) := by
  let e1 : (Pairing k →₀ LP) →ₗ[LP] (Pairing k →₀ LP) :=
    { toFun := tlGen k i (Nat.le_of_succ_le hi)
      map_add' := tlGen_add k i (Nat.le_of_succ_le hi)
      map_smul' := tlGen_smul k i (Nat.le_of_succ_le hi) }
  let e2 : (Pairing k →₀ LP) →ₗ[LP] (Pairing k →₀ LP) :=
    { toFun := tlGen k (i + 1) hi
      map_add' := tlGen_add k (i + 1) hi
      map_smul' := tlGen_smul k (i + 1) hi }
  have hq : ∀ b : Bool,
      (if b then A else Ainv) * (if b then A else Ainv) +
      (if b then Ainv else A) * (if b then Ainv else A) + delta = 0 := by
    intro b; cases b
    · simpa [add_comm] using A_sq_add_Ainv_sq_add_delta
    · exact A_sq_add_Ainv_sq_add_delta
  have hinv : ∀ b : Bool, (if b then A else Ainv) * (if b then Ainv else A) = 1 := by
    intro b; cases b
    · exact Ainv_mul_A
    · exact A_mul_Ainv
  simp only [kbStep_cross_eq]
  exact r3_abstract (if pos then A else Ainv) (if pos then Ainv else A)
    (hinv pos) (hq pos) e1 e2
    (tlGen_idem k i (Nat.le_of_succ_le hi)) (tlGen_idem k (i + 1) hi)
    (tlGen_braidL k i hi) (tlGen_braidR k i hi) v

lemma kbEval_localStep : ∀ {a b : ℕ} {u v : MorseTangle a b}, LocalStep u v →
    ∃ (s e : ℤ), (s = 1 ∨ s = -1) ∧
      ∀ w : Pairing a →₀ LP,
        kbEval u w = (LaurentPolynomial.C s * LaurentPolynomial.T e) • kbEval v w
  | _, _, _, _, .snakeL k i hi =>
    ⟨1, 0, Or.inl rfl, fun w => by simp [kbEval, kb_snakeL, LaurentPolynomial.T_zero]⟩
  | _, _, _, _, .snakeR k i hi =>
    ⟨1, 0, Or.inl rfl, fun w => by simp [kbEval, kb_snakeR, LaurentPolynomial.T_zero]⟩
  | _, _, _, _, .farCupCup k i j hij hj =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCupCup k i j hij hj w⟩
  | _, _, _, _, .farCapCap k i j hij hj =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCapCap k i j hij hj w⟩
  | _, _, _, _, .farCupCapL k i j hij hj =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCupCapL k i j hij hj w⟩
  | _, _, _, _, .farCupCapR k i j hji hi =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCupCapR k i j hji hi w⟩
  | _, _, _, _, .farCupCrossL pos k i j hij hj =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCupCrossL pos k i j hij hj w⟩
  | _, _, _, _, .farCupCrossR pos k i j hji hi =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCupCrossR pos k i j hji hi w⟩
  | _, _, _, _, .farCapCrossL pos k i j hij hj =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCapCrossL pos k i j hij hj w⟩
  | _, _, _, _, .farCapCrossR pos k i j hji hi =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCapCrossR pos k i j hji hi w⟩
  | _, _, _, _, .farCrossCross p₁ p₂ k i j hij hj =>
    ⟨1, 0, Or.inl rfl, fun w => by
      simp only [kbEval, map_one, LaurentPolynomial.T_zero, mul_one, one_smul]
      exact kb_farCrossCross p₁ p₂ k i j hij hj w⟩
  | _, _, _, _, .rotL pos k i hi =>
    ⟨1, 0, Or.inl rfl, fun w => by simp [kbEval, kb_rotL, LaurentPolynomial.T_zero]⟩
  | _, _, _, _, .rotR pos k i hi =>
    ⟨1, 0, Or.inl rfl, fun w => by simp [kbEval, kb_rotR, LaurentPolynomial.T_zero]⟩
  | _, _, _, _, .r1Right pos k i hi =>
    ⟨-1, if pos then 3 else -3, Or.inr rfl, fun w => kb_r1Right pos k i hi w⟩
  | _, _, _, _, .r1Left pos k i hi =>
    ⟨-1, if pos then 3 else -3, Or.inr rfl, fun w => kb_r1Left pos k i hi w⟩
  | _, _, _, _, .r1Cup pos k i hi =>
    ⟨-1, if pos then -3 else 3, Or.inr rfl, fun w => kb_r1Cup pos k i hi w⟩
  | _, _, _, _, .r1Cap pos k i hi =>
    ⟨-1, if pos then -3 else 3, Or.inr rfl, fun w => kb_r1Cap pos k i hi w⟩
  | _, _, _, _, .r2 pos k i hi =>
    ⟨1, 0, Or.inl rfl, fun w => by simp [kbEval, kb_r2, LaurentPolynomial.T_zero]⟩
  | _, _, _, _, .r3 pos k i hi =>
    ⟨1, 0, Or.inl rfl, fun w => by simp [kbEval, kb_r3, LaurentPolynomial.T_zero]⟩

noncomputable def lpSpan (p : LP) : ℕ :=
  if h : p.coeff.support.Nonempty then
    (p.coeff.support.max' h - p.coeff.support.min' h).toNat
  else 0

lemma coeff_C_mul_T_mul (s e : ℤ) (p : LP) (d : ℤ) :
    (LaurentPolynomial.C s * LaurentPolynomial.T e * p).coeff d = s * p.coeff (d - e) := by
  have h1 : LaurentPolynomial.C s * LaurentPolynomial.T e * p =
      s • (LaurentPolynomial.T e * p) := by
    rw [LaurentPolynomial.smul_eq_C_mul, mul_assoc]
  rw [h1]
  have h2 : (s • (LaurentPolynomial.T e * p)).coeff d = s * (LaurentPolynomial.T e * p).coeff d :=
    rfl
  rw [h2]
  congr 1
  change ((AddMonoidAlgebra.single e (1 : ℤ) : LP) * p).coeff d = p.coeff (d - e)
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  have : -e + d = d - e := by ring
  rw [this, one_mul]

lemma support_C_mul_T_mul (s e : ℤ) (hs : s = 1 ∨ s = -1) (p : LP) :
    (LaurentPolynomial.C s * LaurentPolynomial.T e * p).coeff.support =
      p.coeff.support.image (fun x : ℤ => x + e) := by
  ext d
  simp only [Finsupp.mem_support_iff, Finset.mem_image, coeff_C_mul_T_mul]
  have hsn : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
  constructor
  · intro h
    refine ⟨d - e, ?_, by ring⟩
    intro hz; apply h; rw [hz, mul_zero]
  · rintro ⟨a, ha, rfl⟩
    have : a + e - e = a := by ring
    rw [this]
    exact mul_ne_zero hsn ha

lemma lpSpan_C_mul_T_mul (s e : ℤ) (hs : s = 1 ∨ s = -1) (p : LP) :
    lpSpan (LaurentPolynomial.C s * LaurentPolynomial.T e * p) = lpSpan p := by
  unfold lpSpan
  rw [support_C_mul_T_mul s e hs p]
  by_cases hp : p.coeff.support.Nonempty
  · have hi : (p.coeff.support.image (fun x : ℤ => x + e)).Nonempty := hp.image _
    simp only [hp, hi, ↓reduceDIte]
    have hmax : (p.coeff.support.image (fun x : ℤ => x + e)).max' hi =
        p.coeff.support.max' hp + e := by
      apply le_antisymm
      · rw [Finset.max'_le_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        linarith [Finset.le_max' _ _ hx]
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun x : ℤ => x + e)
        (Finset.max'_mem _ hp))
    have hmin : (p.coeff.support.image (fun x : ℤ => x + e)).min' hi =
        p.coeff.support.min' hp + e := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun x : ℤ => x + e)
        (Finset.min'_mem _ hp))
      · rw [Finset.le_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        linarith [Finset.min'_le _ _ hx]
    rw [hmax, hmin]
    congr 1; ring
  · have hi : ¬ (p.coeff.support.image (fun x : ℤ => x + e)).Nonempty := by
      rintro ⟨y, hy⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, _⟩
      exact hp ⟨x, hx⟩
    simp only [hp, hi, ↓reduceDIte]

lemma lpSpan_rawBracket_eq_of_reidemeisterEq {D₁ D₂ : LinkDiagram} (h : ReidemeisterEq D₁ D₂) :
    lpSpan (rawBracket D₁) = lpSpan (rawBracket D₂) := by
  induction h with
  | rel _ _ hs =>
    cases hs with
    | @mk a b pre u v suf hl =>
      rcases kbEval_localStep hl with ⟨s, e, hs', heq⟩
      have hrb : rawBracket (pre.append (u.append suf)) =
          LaurentPolynomial.C s * LaurentPolynomial.T e *
            rawBracket (pre.append (v.append suf)) := by
        simp only [rawBracket, kbEval_append, heq, kbEval_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
      rw [hrb, lpSpan_C_mul_T_mul s e hs']
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end KauffmanInvariance
section KnotsAndEvaluation

-- Helper lemmas for LaurentPolynomial degree bounds & exact span

lemma lp_coeff_T (n d : ℤ) : (LaurentPolynomial.T n : LP).coeff d = if n = d then 1 else 0 :=
  LaurentPolynomial.T_apply d n

lemma lp_coeff_add (p q : LP) (d : ℤ) : (p + q).coeff d = p.coeff d + q.coeff d := rfl
lemma lp_coeff_sub (p q : LP) (d : ℤ) : (p - q).coeff d = p.coeff d - q.coeff d := rfl
lemma lp_coeff_neg (p : LP) (d : ℤ) : (-p).coeff d = -(p.coeff d) := rfl

lemma lp_coeff_T_mul (k : ℤ) (p : LP) (d : ℤ) :
    (LaurentPolynomial.T k * p).coeff d = p.coeff (d - k) := by
  have h := coeff_C_mul_T_mul 1 k p d
  simpa using h

lemma lp_coeff_mul_T (p : LP) (k : ℤ) (d : ℤ) :
    (p * LaurentPolynomial.T k).coeff d = p.coeff (d - k) := by
  rw [mul_comm, lp_coeff_T_mul]

lemma lp_coeff_delta_mul (p : LP) (d : ℤ) :
    (delta * p).coeff d = -(p.coeff (d - 2)) - p.coeff (d + 2) := by
  unfold delta
  rw [sub_mul, neg_mul, lp_coeff_sub, lp_coeff_neg, lp_coeff_T_mul, lp_coeff_T_mul]
  have : d - (-2 : ℤ) = d + 2 := by ring
  rw [this]

lemma lp_coeff_mul_le_of_bounds {p q : LP} {hp hq : ℤ}
    (h1 : ∀ d, hp < d → p.coeff d = 0) (h2 : ∀ d, hq < d → q.coeff d = 0)
    (d : ℤ) (hd : hp + hq < d) : (p * q).coeff d = 0 := by
  by_contra hne
  have hmem : d ∈ (p * q).coeff.support := Finsupp.mem_support_iff.mpr hne
  have hsub := AddMonoidAlgebra.support_coeff_mul_subset p q hmem
  rcases Finset.mem_add.mp hsub with ⟨a, ha, b, hb, rfl⟩
  have ha' : a ≤ hp := by
    by_contra hlt; exact Finsupp.mem_support_iff.mp ha (h1 a (lt_of_not_ge hlt))
  have hb' : b ≤ hq := by
    by_contra hlt; exact Finsupp.mem_support_iff.mp hb (h2 b (lt_of_not_ge hlt))
  omega

lemma lp_coeff_mul_ge_of_bounds {p q : LP} {lp lq : ℤ}
    (h1 : ∀ d, d < lp → p.coeff d = 0) (h2 : ∀ d, d < lq → q.coeff d = 0)
    (d : ℤ) (hd : d < lp + lq) : (p * q).coeff d = 0 := by
  by_contra hne
  have hmem : d ∈ (p * q).coeff.support := Finsupp.mem_support_iff.mpr hne
  have hsub := AddMonoidAlgebra.support_coeff_mul_subset p q hmem
  rcases Finset.mem_add.mp hsub with ⟨a, ha, b, hb, rfl⟩
  have ha' : lp ≤ a := by
    by_contra hlt; exact Finsupp.mem_support_iff.mp ha (h1 a (lt_of_not_ge hlt))
  have hb' : lq ≤ b := by
    by_contra hlt; exact Finsupp.mem_support_iff.mp hb (h2 b (lt_of_not_ge hlt))
  omega

-- Explicit coefficient formulas for multiplying by concrete Laurent polynomials

lemma lp_coeff_pw_mul (q : LP) (d : ℤ) :
    ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-3) + LaurentPolynomial.T
      (-7) : LP) * q).coeff d =
      q.coeff (d - 1) - q.coeff (d + 3) + q.coeff (d + 7) := by
  simp only [add_mul, sub_mul, lp_coeff_add, lp_coeff_sub, lp_coeff_T_mul]
  have h3 : d - (-3 : ℤ) = d + 3 := by ring
  have h7 : d - (-7 : ℤ) = d + 7 := by ring
  rw [h3, h7]

lemma lp_coeff_pq_mul (q : LP) (d : ℤ) :
    ((-LaurentPolynomial.T 5 - LaurentPolynomial.T (-3) + LaurentPolynomial.T
      (-7) : LP) * q).coeff d =
      -(q.coeff (d - 5)) - q.coeff (d + 3) + q.coeff (d + 7) := by
  simp only [add_mul, sub_mul, neg_mul, lp_coeff_add, lp_coeff_sub, lp_coeff_neg, lp_coeff_T_mul]
  have h3 : d - (-3 : ℤ) = d + 3 := by ring
  have h7 : d - (-7 : ℤ) = d + 7 := by ring
  rw [h3, h7]

lemma lp_coeff_dd_mul (q : LP) (d : ℤ) :
    ((delta * delta) * q).coeff d =
      q.coeff (d - 4) + q.coeff d + q.coeff d + q.coeff (d + 4) := by
  rw [mul_assoc, lp_coeff_delta_mul, lp_coeff_delta_mul, lp_coeff_delta_mul]
  have h1 : d - 2 - 2 = d - 4 := by ring
  have h2 : d - 2 + 2 = d := by ring
  have h3 : d + 2 - 2 = d := by ring
  have h4 : d + 2 + 2 = d + 4 := by ring
  rw [h1, h2, h3, h4]; ring

lemma lpSpan_eq_of_bounds {p : LP} {lo hi : ℤ}
    (hlo_zero : ∀ d, d < lo → p.coeff d = 0)
    (hhi_zero : ∀ d, hi < d → p.coeff d = 0)
    (hlo_ne : p.coeff lo ≠ 0) (hhi_ne : p.coeff hi ≠ 0) :
    lpSpan p = (hi - lo).toNat := by
  have hmem_lo : lo ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hlo_ne
  have hmem_hi : hi ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hhi_ne
  have hne : p.coeff.support.Nonempty := ⟨hi, hmem_hi⟩
  unfold lpSpan
  simp only [hne, ↓reduceDIte]
  have hmax : p.coeff.support.max' hne = hi := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro d hd
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hd (hhi_zero d (lt_of_not_ge hlt))
    · exact Finset.le_max' _ _ hmem_hi
  have hmin : p.coeff.support.min' hne = lo := by
    apply le_antisymm
    · exact Finset.min'_le _ _ hmem_lo
    · rw [Finset.le_min'_iff]
      intro d hd
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hd (hlo_zero d (lt_of_not_ge hlt))
  rw [hmax, hmin]

lemma lpSpan_le_of_bounds {p : LP} {lo hi : ℤ} (h : lo ≤ hi)
    (hlo : ∀ d, d < lo → p.coeff d = 0) (hhi : ∀ d, hi < d → p.coeff d = 0) :
    lpSpan p ≤ (hi - lo).toNat := by
  unfold lpSpan
  split_ifs with hne
  · have hmax : p.coeff.support.max' hne ≤ hi := by
      rw [Finset.max'_le_iff]
      intro d hd
      by_contra hlt; exact Finsupp.mem_support_iff.mp hd (hhi d (lt_of_not_ge hlt))
    have hmin : lo ≤ p.coeff.support.min' hne := by
      rw [Finset.le_min'_iff]
      intro d hd
      by_contra hlt; exact Finsupp.mem_support_iff.mp hd (hlo d (lt_of_not_ge hlt))
    omega
  · exact Nat.zero_le _

-- Two concrete pairings on 4 strands: pVert4 = {(0,1),(2,3)} and pHoriz4 = {(0,3),(1,2)}

def pVert4 : Pairing 4 where
  fn x := if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 3 else if x = 3 then 2 else x
  invol := by decide
  ne := by decide
  lt := by decide
  outside := fun x hx => by
    have h0 : x ≠ 0 := by omega
    have h1 : x ≠ 1 := by omega
    have h2 : x ≠ 2 := by omega
    have h3 : x ≠ 3 := by omega
    simp [h0, h1, h2, h3]

def pHoriz4 : Pairing 4 where
  fn x := if x = 0 then 3 else if x = 3 then 0 else if x = 1 then 2 else if x = 2 then 1 else x
  invol := by decide
  ne := by decide
  lt := by decide
  outside := fun x hx => by
    have h0 : x ≠ 0 := by omega
    have h1 : x ≠ 1 := by omega
    have h2 : x ≠ 2 := by omega
    have h3 : x ≠ 3 := by omega
    simp [h0, h1, h2, h3]

def pCross4Fn (x : ℕ) : ℕ :=
  if x = 0 then 2 else if x = 2 then 0 else if x = 1 then 3 else if x = 3 then 1 else x

-- (2, m)-torus knot T(2, m)

def posCross4 : ℕ → MorseTangle 4 4
  | 0 => .nil 4
  | m + 1 => .cons (.cross true 4 1 (by decide)) (posCross4 m)

def torus2 (m : ℕ) : LinkDiagram :=
  (topCups 2).append ((posCross4 m).append (bottomCaps 2))

lemma crossingCount_topCups (n : ℕ) : crossingCount (topCups n) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [topCups, crossingCount_append, crossingCount, Slice.crossingWeight, ih]

lemma crossingCount_bottomCaps (n : ℕ) : crossingCount (bottomCaps n) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [bottomCaps, crossingCount, Slice.crossingWeight, ih]

lemma crossingCount_posCross4 (m : ℕ) : crossingCount (posCross4 m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [posCross4, crossingCount, Slice.crossingWeight, ih, Nat.add_comm]

lemma crossingCount_torus2 (m : ℕ) : crossingCount (torus2 m) = m := by
  simp [torus2, crossingCount_append, crossingCount_topCups, crossingCount_posCross4,
    crossingCount_bottomCaps]

lemma stepSwap_pVert4 : stepSwap 1 pVert4.fn = pCross4Fn := by
  funext x
  by_cases h : x < 4
  · interval_cases x <;> decide
  · simp only [stepSwap, pVert4, pCross4Fn]
    have h0 : x ≠ 0 := by omega
    have h1 : x ≠ 1 := by omega
    have h2 : x ≠ 2 := by omega
    have h3 : x ≠ 3 := by omega
    simp [h0, h1, h2, h3]

lemma stepSwap_pCross4 : stepSwap 1 pCross4Fn = pVert4.fn := by
  funext x
  by_cases h : x < 4
  · interval_cases x <;> decide
  · simp only [stepSwap, pVert4, pCross4Fn]
    have h0 : x ≠ 0 := by omega
    have h1 : x ≠ 1 := by omega
    have h2 : x ≠ 2 := by omega
    have h3 : x ≠ 3 := by omega
    simp [h0, h1, h2, h3]

lemma traceComponents_topCups2 :
    traceComponents (topCups 2) id 0 = (pVert4.fn, 0) := by
  have hfn : stepCup 2 (stepCup 0 id) = pVert4.fn := by
    funext x
    by_cases h : x < 4
    · interval_cases x <;> decide
    · simp only [stepCup, pVert4, shiftUp2, shiftDown2, id]
      have h0 : x ≠ 0 := by omega
      have h1 : x ≠ 1 := by omega
      have h2 : x ≠ 2 := by omega
      have h3 : x ≠ 3 := by omega
      have hn2 : ¬ (x < 2) := by omega
      have h20 : x - 2 ≠ 0 := by omega
      have h21 : x - 2 ≠ 1 := by omega
      have hn0 : ¬ (x - 2 < 0) := by omega
      have hn2' : ¬ (x - 2 - 2 + 2 < 2) := by omega
      simp [h0, h1, h2, h3, hn2, h20, h21, hn0, hn2']
      omega
  simp only [topCups, MorseTangle.append, traceComponents, stepSlice]
  exact Prod.ext hfn rfl

lemma traceComponents_posCross4_odd (k : ℕ) :
    traceComponents (posCross4 (2 * k + 1)) pVert4.fn 0 = (pCross4Fn, 0) := by
  induction k with
  | zero =>
    simp [posCross4, traceComponents, stepSlice, stepSwap_pVert4]
  | succ k ih =>
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq]
    change traceComponents
      (.cons (.cross true 4 1 (by decide))
        (.cons (.cross true 4 1 (by decide)) (posCross4 (2 * k + 1)))) pVert4.fn 0 = (pCross4Fn, 0)
    simp only [traceComponents, stepSlice, stepSwap_pVert4, stepSwap_pCross4]
    exact ih

lemma isKnot_torus2_odd (k : ℕ) : IsKnot (torus2 (2 * k + 1)) := by
  unfold IsKnot componentCount torus2
  rw [traceComponents_append, traceComponents_topCups2]
  dsimp only
  rw [traceComponents_append, traceComponents_posCross4_odd]
  dsimp only
  simp only [bottomCaps, traceComponents, stepSlice]
  have h1 : (stepCap 2 pCross4Fn 0).2 = 0 := by decide
  have h2 : (stepCap 2 pCross4Fn 0).1 0 = 1 := by decide
  rw [stepCap, if_pos h2, h1]

-- Exact Kauffman bracket of torus2 m

lemma kbEval_topCups2 :
    kbEval (topCups 2) (Finsupp.single Pairing.empty 1) = Finsupp.single pVert4 1 := by
  simp only [topCups, MorseTangle.append, kbEval, kbStep_single, kbBasis, one_smul]
  congr 1
  apply Pairing.ext
  intro x hx
  interval_cases x <;> decide

lemma kbEval_bottomCaps2_pVert4 :
    kbEval (bottomCaps 2) (Finsupp.single pVert4 1) =
      Finsupp.single Pairing.empty (delta * delta) := by
  have h1 : (stepCapP 2 2 (le_refl _) pVert4).2 = true := by decide
  have h2 : ((stepCapP 0 0 (le_refl _) (stepCapP 2 2 (le_refl _) pVert4).1)).2 = true := by decide
  simp only [bottomCaps, kbEval, kbStep_single, kbBasis, one_smul, h1, h2, ↓reduceIte,
    Finsupp.smul_single, smul_eq_mul]
  exact congrArg (fun p => Finsupp.single p (delta * delta)) (Pairing.eq_empty _)

lemma kbEval_bottomCaps2_pHoriz4 :
    kbEval (bottomCaps 2) (Finsupp.single pHoriz4 1) = Finsupp.single Pairing.empty delta := by
  have h1 : (stepCapP 2 2 (le_refl _) pHoriz4).2 = false := by decide
  have h2 : ((stepCapP 0 0 (le_refl _) (stepCapP 2 2 (le_refl _) pHoriz4).1)).2 = true := by decide
  simp only [bottomCaps, kbEval, kbStep_single, kbBasis, one_smul, h1, h2, ↓reduceIte,
    Bool.false_eq_true]
  exact congrArg (fun p => Finsupp.single p delta) (Pairing.eq_empty _)

lemma kbStep_posCross4_pVert4 :
    kbStep (.cross true 4 1 (by decide)) (Finsupp.single pVert4 1) =
      Finsupp.single pVert4 A + Finsupp.single pHoriz4 Ainv := by
  have hr2 : (stepCapCupP 4 1 (by decide) pVert4).2 = false := by decide
  have hr1 : (stepCapCupP 4 1 (by decide) pVert4).1 = pHoriz4 := by
    apply Pairing.ext; intro x hx; interval_cases x <;> decide
  simp [kbStep_single, kbBasis, hr1, hr2]

lemma kbStep_posCross4_pHoriz4 :
    kbStep (.cross true 4 1 (by decide)) (Finsupp.single pHoriz4 1) =
      Finsupp.single pHoriz4 (-LaurentPolynomial.T (-3)) := by
  have hr2 : (stepCapCupP 4 1 (by decide) pHoriz4).2 = true := by decide
  have hr1 : (stepCapCupP 4 1 (by decide) pHoriz4).1 = pHoriz4 := by
    apply Pairing.ext; intro x hx; interval_cases x <;> decide
  simp only [kbStep_single, kbBasis, one_smul, hr1, hr2, ↓reduceIte, ← Finsupp.single_add]
  congr 1
  rw [add_comm]; exact Ainv_mul_delta_add_A

noncomputable def t2d : ℕ → LP
  | 0 => 0
  | m + 1 => LaurentPolynomial.T ((m : ℤ) - 1) - LaurentPolynomial.T (-3) * t2d m

lemma kbEval_posCross4 (m : ℕ) :
    kbEval (posCross4 m) (Finsupp.single pVert4 1) =
      Finsupp.single pVert4 (LaurentPolynomial.T (m : ℤ)) + Finsupp.single pHoriz4 (t2d m) := by
  induction m with
  | zero =>
    simp [posCross4, kbEval, t2d, LaurentPolynomial.T_zero]
  | succ m ih =>
    have hstep : posCross4 (m + 1) =
      (posCross4 m).append (.cons (.cross true 4 1 (by decide)) (.nil 4)) := by
      clear ih
      induction m with
      | zero => rfl
      | succ k ihk => simp [posCross4, MorseTangle.append, ← ihk]
    rw [hstep, kbEval_append, ih, kbEval_add]
    have hs1 : Finsupp.single pVert4 (LaurentPolynomial.T (m : ℤ) : LP) =
        (LaurentPolynomial.T (m : ℤ) : LP) • Finsupp.single pVert4 (1 : LP) := by
      simp [Finsupp.smul_single]
    have hs2 : Finsupp.single pHoriz4 (t2d m) = t2d m • Finsupp.single pHoriz4 (1 : LP) := by
      simp [Finsupp.smul_single]
    rw [hs1, hs2, kbEval_smul, kbEval_smul]
    simp only [kbEval, kbStep_posCross4_pVert4, kbStep_posCross4_pHoriz4,
      smul_add, Finsupp.smul_single, smul_eq_mul, add_assoc]
    congr 1
    · congr 1
      unfold A; rw [← LaurentPolynomial.T_add]; push_cast; rfl
    · rw [← Finsupp.single_add]
      congr 1
      change LaurentPolynomial.T (m : ℤ) * Ainv + t2d m * (-LaurentPolynomial.T (-3)) =
        LaurentPolynomial.T ((m : ℤ) - 1) - LaurentPolynomial.T (-3) * t2d m
      unfold Ainv
      rw [← LaurentPolynomial.T_add]
      have hsub : (m : ℤ) + (-1 : ℤ) = (m : ℤ) - 1 := by ring
      rw [hsub]; ring

lemma rawBracket_torus2 (m : ℕ) :
    rawBracket (torus2 m) = delta * delta * LaurentPolynomial.T (m : ℤ) + delta * t2d m := by
  unfold rawBracket torus2
  rw [kbEval_append, kbEval_topCups2, kbEval_append, kbEval_posCross4, kbEval_add]
  have hs1 : Finsupp.single pVert4 (LaurentPolynomial.T (m : ℤ) : LP) =
      (LaurentPolynomial.T (m : ℤ) : LP) • Finsupp.single pVert4 (1 : LP) := by
    simp [Finsupp.smul_single]
  have hs2 : Finsupp.single pHoriz4 (t2d m) = t2d m • Finsupp.single pHoriz4 (1 : LP) := by
    simp [Finsupp.smul_single]
  rw [hs1, hs2, kbEval_smul, kbEval_smul, kbEval_bottomCaps2_pVert4, kbEval_bottomCaps2_pHoriz4]
  simp only [Finsupp.smul_single, smul_eq_mul, Finsupp.add_apply, Finsupp.single_eq_same]
  ring

lemma t2d_bounds (m : ℕ) (hm : 1 ≤ m) :
    (∀ d, (m : ℤ) - 2 < d → (t2d m).coeff d = 0) ∧
    (∀ d, d < -(3 * (m : ℤ) - 2) → (t2d m).coeff d = 0) ∧
    (t2d m).coeff (-(3 * (m : ℤ) - 2)) = (-1 : ℤ) ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [t2d, Nat.cast_zero, zero_sub, mul_zero, sub_zero, Nat.sub_self, pow_zero]
      refine ⟨?_, ?_, ?_⟩
      · intro d hd; rw [lp_coeff_T]; split_ifs <;> omega
      · intro d hd; rw [lp_coeff_T]; split_ifs <;> omega
      · rw [lp_coeff_T]; norm_num
    | succ j =>
      obtain ⟨hhi, hlo, hbot⟩ := ih (by omega)
      have ht2 : t2d (j + 2) =
          LaurentPolynomial.T ((↑(j + 1) : ℤ) - 1) - LaurentPolynomial.T (-3) * t2d (j + 1) := rfl
      rw [show j + 1 + 1 = j + 2 from rfl, ht2]
      refine ⟨?_, ?_, ?_⟩
      · intro d hd
        rw [lp_coeff_sub, lp_coeff_T, lp_coeff_T_mul]
        have h1 : ¬ ((↑(j + 1) : ℤ) - 1 = d) := by push_cast at hd ⊢; omega
        have h2 : (↑(j + 1) : ℤ) - 2 < d - (-3) := by push_cast at hd ⊢; omega
        rw [if_neg h1, hhi _ h2]; ring
      · intro d hd
        rw [lp_coeff_sub, lp_coeff_T, lp_coeff_T_mul]
        have h1 : ¬ ((↑(j + 1) : ℤ) - 1 = d) := by push_cast at hd ⊢; omega
        have h2 : d - (-3) < -(3 * (↑(j + 1) : ℤ) - 2) := by push_cast at hd ⊢; omega
        rw [if_neg h1, hlo _ h2]; ring
      · rw [lp_coeff_sub, lp_coeff_T, lp_coeff_T_mul]
        have h1 : ¬ ((↑(j + 1) : ℤ) - 1 = -(3 * (↑(j + 2) : ℤ) - 2)) := by push_cast; omega
        have h2 : -(3 * (↑(j + 2) : ℤ) - 2) - (-3) = -(3 * (↑(j + 1) : ℤ) - 2) := by
          push_cast; ring
        rw [if_neg h1, h2, hbot]
        have hpow : (j + 2) - 1 = (j + 1 - 1) + 1 := by omega
        rw [hpow, pow_succ]; ring

lemma lpSpan_rawBracket_torus2 (m : ℕ) (hm : 2 ≤ m) :
    lpSpan (rawBracket (torus2 m)) = 4 * m + 4 := by
  obtain ⟨hhi, hlo, hbot⟩ := t2d_bounds m (by omega)
  have hddT : ∀ d : ℤ, (delta * delta * LaurentPolynomial.T (m : ℤ)).coeff d =
      (if (m : ℤ) + 4 = d then 1 else 0) + 2 * (if (m : ℤ) = d then 1 else 0) +
      (if (m : ℤ) - 4 = d then 1 else 0) := by
    intro d
    rw [lp_coeff_dd_mul, lp_coeff_T, lp_coeff_T, lp_coeff_T]
    have h1 : ((m : ℤ) = d - 4) ↔ ((m : ℤ) + 4 = d) := by omega
    have h2 : ((m : ℤ) = d + 4) ↔ ((m : ℤ) - 4 = d) := by omega
    simp only [h1, h2]
    split_ifs <;> ring
  have hrb := rawBracket_torus2 m
  have hspan := lpSpan_eq_of_bounds (p := rawBracket (torus2 m)) (lo := -(3 * (m : ℤ)))
    (hi := (m : ℤ) + 4)
    (by
      intro d hd
      rw [hrb, lp_coeff_add, hddT, lp_coeff_delta_mul]
      have h1 : ¬ ((m : ℤ) + 4 = d) := by omega
      have h2 : ¬ ((m : ℤ) = d) := by omega
      have h3 : ¬ ((m : ℤ) - 4 = d) := by omega
      have h4 : d - 2 < -(3 * (m : ℤ) - 2) := by omega
      have h5 : d + 2 < -(3 * (m : ℤ) - 2) := by omega
      simp [h1, h2, h3, hlo _ h4, hlo _ h5])
    (by
      intro d hd
      rw [hrb, lp_coeff_add, hddT, lp_coeff_delta_mul]
      have h1 : ¬ ((m : ℤ) + 4 = d) := by omega
      have h2 : ¬ ((m : ℤ) = d) := by omega
      have h3 : ¬ ((m : ℤ) - 4 = d) := by omega
      have h4 : (m : ℤ) - 2 < d - 2 := by omega
      have h5 : (m : ℤ) - 2 < d + 2 := by omega
      simp [h1, h2, h3, hhi _ h4, hhi _ h5])
    (by
      rw [hrb, lp_coeff_add, hddT, lp_coeff_delta_mul]
      have h1 : ¬ ((m : ℤ) + 4 = -(3 * (m : ℤ))) := by omega
      have h2 : ¬ ((m : ℤ) = -(3 * (m : ℤ))) := by omega
      have h3 : ¬ ((m : ℤ) - 4 = -(3 * (m : ℤ))) := by omega
      have h4 : -(3 * (m : ℤ)) - 2 < -(3 * (m : ℤ) - 2) := by omega
      have h5 : -(3 * (m : ℤ)) + 2 = -(3 * (m : ℤ) - 2) := by ring
      simp only [h1, h2, h3, ↓reduceIte, hlo _ h4, h5, hbot]
      intro hz
      have hpow : ((-1 : ℤ) ^ (m - 1)) ≠ 0 := by positivity
      omega)
    (by
      rw [hrb, lp_coeff_add, hddT, lp_coeff_delta_mul]
      have h2 : ¬ ((m : ℤ) = (m : ℤ) + 4) := by omega
      have h3 : ¬ ((m : ℤ) - 4 = (m : ℤ) + 4) := by omega
      have h4 : (m : ℤ) - 2 < (m : ℤ) + 4 - 2 := by omega
      have h5 : (m : ℤ) - 2 < (m : ℤ) + 4 + 2 := by omega
      simp [h2, h3, hhi _ h4, hhi _ h5])
  rw [hspan]
  omega

end KnotsAndEvaluation
section PretzelAndPlat

-- Bounded-width chain construction of the pretzel knot P(3, 3, ..., 3) with r twist regions

def pretzelRegion : MorseTangle 4 4 :=
  .cons (.cup 4 2 (by decide))
    (.cons (.cross true 6 1 (by decide))
      (.cons (.cross true 6 1 (by decide))
        (.cons (.cross true 6 1 (by decide))
          (.cons (.cap 4 0 (by decide)) (.nil 4)))))

def pretzelChain : ℕ → MorseTangle 4 4
  | 0 => .nil 4
  | r + 1 => pretzelRegion.append (pretzelChain r)

def pretzelTop : MorseTangle 0 4 :=
  .cons (.cup 0 0 (by decide)) (.cons (.cup 2 1 (by decide)) (.nil 4))

def pretzelBot : MorseTangle 4 0 :=
  .cons (.cap 2 1 (by decide)) (.cons (.cap 0 0 (by decide)) (.nil 0))

def pretzel3 (r : ℕ) : LinkDiagram :=
  pretzelTop.append ((pretzelChain r).append pretzelBot)

lemma crossingCount_pretzelRegion : crossingCount pretzelRegion = 3 := rfl

lemma crossingCount_pretzelChain (r : ℕ) : crossingCount (pretzelChain r) = 3 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [pretzelChain, crossingCount_append, crossingCount_pretzelRegion, ih]
    omega

lemma crossingCount_pretzel3 (r : ℕ) : crossingCount (pretzel3 r) = 3 * r := by
  simp [pretzel3, pretzelTop, pretzelBot, crossingCount_append, crossingCount_pretzelChain,
    crossingCount, Slice.crossingWeight]

lemma traceComponents_pretzelTop :
    traceComponents pretzelTop id 0 = (pHoriz4.fn, 0) := by
  have hfn : stepCup 1 (stepCup 0 id) = pHoriz4.fn := by
    funext x
    by_cases h : x < 4
    · interval_cases x <;> decide
    · simp only [stepCup, pHoriz4, shiftUp2, shiftDown2, id]
      have h0 : x ≠ 0 := by omega
      have h1 : x ≠ 1 := by omega
      have h2 : x ≠ 2 := by omega
      have h3 : x ≠ 3 := by omega
      have hn1 : ¬ (x < 1) := by omega
      have h20 : x - 2 ≠ 0 := by omega
      have h21 : x - 2 ≠ 1 := by omega
      have hn0 : ¬ (x - 2 < 0) := by omega
      have hn1' : ¬ (x - 2 - 2 + 2 < 1) := by omega
      simp [h0, h1, h2, h3, hn1, h20, h21, hn0, hn1']
      omega
  simp only [pretzelTop, traceComponents, stepSlice]
  exact Prod.ext hfn rfl

lemma traceComponents_pretzelRegion_pHoriz4 :
    traceComponents pretzelRegion pHoriz4.fn 0 = (pCross4Fn, 0) := by
  have hfn : (stepCap 0 (stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pHoriz4.fn)))) 0).1 =
      pCross4Fn := by
    funext x
    by_cases h : x < 4
    · interval_cases x <;> decide
    · have ha : stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pHoriz4.fn))) 0 = 5 := by decide
      have hb : stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pHoriz4.fn))) 1 = 3 := by decide
      simp only [stepCap, ha, hb, shiftUp2, shiftDown2, pCross4Fn]
      have h0 : x ≠ 0 := by omega
      have h1 : x ≠ 1 := by omega
      have h2 : x ≠ 2 := by omega
      have h3 : x ≠ 3 := by omega
      have hsw : stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pHoriz4.fn))) (x + 2) = x + 2 := by
        simp only [stepSwap, stepCup, shiftUp2, shiftDown2, pHoriz4]
        have hx1 : x + 2 ≠ 1 := by omega
        have hx3 : x + 2 ≠ 3 := by omega
        have hlt2 : ¬ (x + 2 < 2) := by omega
        have hsub : x + 2 - 2 = x := by omega
        have hlt2' : ¬ (x < 2) := by omega
        simp [hx1, hx3, hlt2, hsub, hlt2', h0, h1, h2, h3]
      simp [h0, h1, h2, h3, hsw]
  have hc : (stepCap 0 (stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pHoriz4.fn)))) 0).2 = 0 := by
    decide
  simp only [pretzelRegion, traceComponents, stepSlice]
  exact Prod.ext hfn hc

lemma traceComponents_pretzelRegion_pCross4 :
    traceComponents pretzelRegion pCross4Fn 0 = (pHoriz4.fn, 0) := by
  have hfn : (stepCap 0 (stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pCross4Fn)))) 0).1 =
      pHoriz4.fn := by
    funext x
    by_cases h : x < 4
    · interval_cases x <;> decide
    · have ha : stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pCross4Fn))) 0 = 4 := by decide
      have hb : stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pCross4Fn))) 1 = 3 := by decide
      simp only [stepCap, ha, hb, shiftUp2, shiftDown2, pHoriz4]
      have h0 : x ≠ 0 := by omega
      have h1 : x ≠ 1 := by omega
      have h2 : x ≠ 2 := by omega
      have h3 : x ≠ 3 := by omega
      have hsw : stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pCross4Fn))) (x + 2) = x + 2 := by
        simp only [stepSwap, stepCup, shiftUp2, shiftDown2, pCross4Fn]
        have hx1 : x + 2 ≠ 1 := by omega
        have hx3 : x + 2 ≠ 3 := by omega
        have hlt2 : ¬ (x + 2 < 2) := by omega
        have hsub : x + 2 - 2 = x := by omega
        have hlt2' : ¬ (x < 2) := by omega
        simp [hx1, hx3, hlt2, hsub, hlt2', h0, h1, h2, h3]
      simp [h0, h1, h2, h3, hsw]
  have hc : (stepCap 0 (stepSwap 1 (stepSwap 1 (stepSwap 1 (stepCup 2 pCross4Fn)))) 0).2 = 0 := by
    decide
  simp only [pretzelRegion, traceComponents, stepSlice]
  exact Prod.ext hfn hc

lemma pretzelChain_succ_append (r : ℕ) :
    pretzelChain (r + 1) = (pretzelChain r).append pretzelRegion := by
  induction r with
  | zero => simp [pretzelChain, MorseTangle.append, append_nil]
  | succ t iht => simp [pretzelChain, append_assoc, ← iht]

lemma traceComponents_pretzelChain_odd (k : ℕ) :
    traceComponents (pretzelChain (2 * k + 1)) pHoriz4.fn 0 = (pCross4Fn, 0) := by
  induction k with
  | zero =>
    simp [pretzelChain, traceComponents_append, traceComponents_pretzelRegion_pHoriz4,
      traceComponents]
  | succ k ih =>
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq]
    change traceComponents (pretzelRegion.append (pretzelRegion.append (pretzelChain (2 * k + 1))))
      pHoriz4.fn 0 = (pCross4Fn, 0)
    simp only [traceComponents_append, traceComponents_pretzelRegion_pHoriz4,
      traceComponents_pretzelRegion_pCross4]
    exact ih

lemma isKnot_pretzel3_odd (k : ℕ) : IsKnot (pretzel3 (2 * k + 1)) := by
  unfold IsKnot componentCount pretzel3
  rw [traceComponents_append, traceComponents_pretzelTop]
  dsimp only
  rw [traceComponents_append, traceComponents_pretzelChain_odd]
  dsimp only
  simp only [pretzelBot, traceComponents, stepSlice]
  have h1 : (stepCap 1 pCross4Fn 0).2 = 0 := by decide
  have h2 : (stepCap 1 pCross4Fn 0).1 0 = 1 := by decide
  rw [stepCap, if_pos h2, h1]

-- Fox 3-coloring count of pretzel3 r = 3 ^ r

lemma fox3Eval_pretzelTop (v : Fin 4 → ZMod 3) :
    fox3Eval pretzelTop (fun _ => 1) v = if v 0 = v 3 ∧ v 1 = v 2 then 1 else 0 := by
  simp only [pretzelTop, fox3Eval, fox3Step]
  by_cases h12 : v 1 = v 2
  · have h12' : v ⟨1, by omega⟩ = v ⟨2, by omega⟩ := h12
    simp only [h12', ↓reduceIte]
    have h0 : delete2 2 1 (by decide) v ⟨0, by omega⟩ = v 0 := delete2_lt _ _ (by omega) v
    have h1 : delete2 2 1 (by decide) v ⟨1, by omega⟩ = v 3 := delete2_ge _ _ (by omega) v
    rw [h0, h1]
    by_cases h03 : v 0 = v 3 <;> simp [h03, h12]
  · simp [h12]

lemma fox3Eval_pretzelRegion (f : (Fin 4 → ZMod 3) → ℕ) (v : Fin 4 → ZMod 3) :
    fox3Eval pretzelRegion f v =
      if v 0 = v 1 then ∑ a : ZMod 3, f (fun i =>
        if i = 0 then a else if i = 1 then a else v i) else 0 := by
  simp only [pretzelRegion, fox3Eval, fox3Step, Bool.not_true, crossColor_three_eq]
  have hterm : ∀ c : ZMod 3,
      (if insert2 4 0 (by decide) c v ⟨2, by omega⟩ = insert2 4 0 (by decide) c v ⟨3, by omega⟩
       then f (delete2 4 2 (by decide) (insert2 4 0 (by decide) c v)) else 0) =
      if v 0 = v 1 then f (fun i => if i = 0 then c else if i = 1 then c else v i) else 0 := by
    intro c
    have hi2 : insert2 4 0 (by decide) c v ⟨2, by omega⟩ = v 0 := by
      rw [insert2_gt _ _ (by omega)]; rfl
    have hi3 : insert2 4 0 (by decide) c v ⟨3, by omega⟩ = v 1 := by
      rw [insert2_gt _ _ (by omega)]; rfl
    rw [hi2, hi3]
    split_ifs
    · congr 1; funext i; fin_cases i
      · change delete2 4 2 (by decide) (insert2 4 0 (by decide) c v) ⟨0, by omega⟩ = c
        rw [delete2_lt _ _ (by omega)]; exact insert2_left _ _ _ _
      · change delete2 4 2 (by decide) (insert2 4 0 (by decide) c v) ⟨1, by omega⟩ = c
        rw [delete2_lt _ _ (by omega)]; exact insert2_right _ _ _ _
      · change delete2 4 2 (by decide) (insert2 4 0 (by decide) c v) ⟨2, by omega⟩ = v 2
        rw [delete2_ge _ _ (by omega), insert2_gt _ _ (by omega)]; rfl
      · change delete2 4 2 (by decide) (insert2 4 0 (by decide) c v) ⟨3, by omega⟩ = v 3
        rw [delete2_ge _ _ (by omega), insert2_gt _ _ (by omega)]; rfl
    · rfl
  simp only [hterm]
  split_ifs
  · rfl
  · simp

lemma fox3Eval_pretzelChain (r : ℕ) (hr : 1 ≤ r) (v : Fin 4 → ZMod 3) :
    fox3Eval (pretzelChain r) (fox3Eval pretzelTop (fun _ => 1)) v =
      if v 0 = v 1 ∧ v 2 = v 3 then 3 ^ (r - 1) else 0 := by
  induction r generalizing v with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [pretzelChain, fox3Eval_append, fox3Eval, fox3Eval_pretzelRegion,
        fox3Eval_pretzelTop]
      by_cases h01 : v 0 = v 1
      · simp only [h01, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 1 by decide, true_and]
        by_cases h23 : v 2 = v 3
        · rw [← h23]
          simp only [↓reduceIte, Nat.add_sub_cancel, pow_zero]
          have : (∑ a : ZMod 3, if a = v 2 ∧ a = v 2 then (1 : ℕ) else 0) =
              ∑ a : ZMod 3, if a = v 2 then 1 else 0 := by
            congr 1; funext a; simp
          rw [this]; simp
        · simp only [h23, ↓reduceIte]
          apply Finset.sum_eq_zero; intro a _
          have : ¬ (a = v 3 ∧ a = v 2) := fun ⟨ha3, ha2⟩ => h23 (ha2.symm.trans ha3)
          simp [this]
      · simp [h01]
    | succ j =>
      rw [pretzelChain_succ_append (j + 1), fox3Eval_append, fox3Eval_pretzelRegion]
      have ih' : ∀ u, fox3Eval (pretzelChain (j + 1)) (fox3Eval pretzelTop (fun _ => 1)) u =
          if u 0 = u 1 ∧ u 2 = u 3 then 3 ^ j else 0 := ih (by omega)
      simp only [ih']
      by_cases h01 : v 0 = v 1
      · simp only [h01, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 1 by decide, true_and, Nat.add_sub_cancel]
        by_cases h23 : v 2 = v 3
        · simp [h23, ZMod.card, pow_succ']
        · simp [h23]
      · simp [h01]

lemma fox3Total_pretzel3 (r : ℕ) (hr : 1 ≤ r) : fox3Total (pretzel3 r) = 3 ^ r := by
  unfold fox3Total pretzel3
  rw [fox3Eval_append, fox3Eval_append]
  have hfn : fox3Eval (pretzelChain r) (fox3Eval pretzelTop (fun _ => 1)) =
      fun v => if v 0 = v 1 ∧ v 2 = v 3 then 3 ^ (r - 1) else 0 :=
    funext (fox3Eval_pretzelChain r hr)
  rw [hfn]
  simp only [pretzelBot, fox3Eval, fox3Step]
  have hinner : ∀ c₁ : ZMod 3,
      (∑ c₂ : ZMod 3,
        if insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 0 =
            insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 1 ∧
          insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 2 =
            insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 3
        then 3 ^ (r - 1) else 0) = 3 ^ (r - 1) := by
    intro c₁
    have hterm : ∀ c₂ : ZMod 3,
        (if insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 0 =
            insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 1 ∧
          insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 2 =
            insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 3
        then 3 ^ (r - 1) else 0) = if c₁ = c₂ then 3 ^ (r - 1) else 0 := by
      intro c₂
      have i0 : insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 0 = c₁ := by
        change insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) ⟨0, by omega⟩ = c₁
        rw [insert2_lt _ _ (by omega), insert2_left]
      have i1 : insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 1 = c₂ :=
        insert2_left _ _ _ _
      have i2 : insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 2 = c₂ :=
        insert2_right _ _ _ _
      have i3 : insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) 3 = c₁ := by
        change insert2 2 1 (by decide) c₂ (insert2 0 0 (by decide) c₁ Fin.elim0) ⟨3, by omega⟩ = c₁
        rw [insert2_gt _ _ (by omega)]; exact insert2_right _ _ _ _
      rw [i0, i1, i2, i3]
      by_cases h : c₁ = c₂ <;> simp [h, eq_comm]
    simp [hterm]
  simp only [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [← pow_succ', Nat.sub_add_cancel hr]

-- Exact Kauffman bracket of pretzel3 r

noncomputable def pw : LP :=
  LaurentPolynomial.T 1 - LaurentPolynomial.T (-3) + LaurentPolynomial.T (-7)

noncomputable def pu : LP := LaurentPolynomial.T 3

noncomputable def pq : LP :=
  -LaurentPolynomial.T 5 - LaurentPolynomial.T (-3) + LaurentPolynomial.T (-7)

lemma kbEval_pretzelTop :
    kbEval pretzelTop (Finsupp.single Pairing.empty 1) = Finsupp.single pHoriz4 1 := by
  simp only [pretzelTop, kbEval, kbStep_single, kbBasis, one_smul]
  congr 1; apply Pairing.ext; intro x hx; interval_cases x <;> decide

lemma kbEval_pretzelBot_pHoriz4 :
    kbEval pretzelBot (Finsupp.single pHoriz4 1) =
      Finsupp.single Pairing.empty (delta * delta) := by
  have h1 : (stepCapP 2 1 (by decide) pHoriz4).2 = true := by decide
  have h2 : (stepCapP 0 0 (by decide) (stepCapP 2 1 (by decide) pHoriz4).1).2 = true := by decide
  simp only [pretzelBot, kbEval, kbStep_single, kbBasis, one_smul, h1, h2, ↓reduceIte,
    Finsupp.smul_single, smul_eq_mul]
  exact congrArg (fun p => Finsupp.single p (delta * delta)) (Pairing.eq_empty _)

lemma kbEval_pretzelBot_pVert4 :
    kbEval pretzelBot (Finsupp.single pVert4 1) = Finsupp.single Pairing.empty delta := by
  have h1 : (stepCapP 2 1 (by decide) pVert4).2 = false := by decide
  have h2 : (stepCapP 0 0 (by decide) (stepCapP 2 1 (by decide) pVert4).1).2 = true := by decide
  simp only [pretzelBot, kbEval, kbStep_single, kbBasis, one_smul, h1, h2, ↓reduceIte,
    Bool.false_eq_true]
  exact congrArg (fun p => Finsupp.single p delta) (Pairing.eq_empty _)

-- 6-strand intermediate pairings inside pretzelRegion
def p6A : Pairing 6 := stepCupP 4 2 (by decide) pHoriz4
def p6B : Pairing 6 := (stepCapCupP 6 1 (by decide) p6A).1
def p6C : Pairing 6 := stepCupP 4 2 (by decide) pVert4
def p6D : Pairing 6 := (stepCapCupP 6 1 (by decide) p6C).1

lemma kbEval_pretzelRegion_pHoriz4 :
    kbEval pretzelRegion (Finsupp.single pHoriz4 1) =
      Finsupp.single pHoriz4 pw + Finsupp.single pVert4 pu := by
  have hA1 : (stepCapCupP 6 1 (by decide) p6A).1 = p6B := rfl
  have hA2 : (stepCapCupP 6 1 (by decide) p6A).2 = false := by decide
  have hB2 : (stepCapCupP 6 1 (by decide) p6B).2 = true := by decide
  have hB1 : (stepCapCupP 6 1 (by decide) p6B).1 = p6B := by
    apply Pairing.ext; intro x hx; interval_cases x <;> decide
  have hcA2 : (stepCapP 4 0 (by decide) p6A).2 = false := by decide
  have hcA1 : (stepCapP 4 0 (by decide) p6A).1 = pVert4 := by
    apply Pairing.ext; intro x hx; interval_cases x <;> decide
  have hcB2 : (stepCapP 4 0 (by decide) p6B).2 = false := by decide
  have hcB1 : (stepCapP 4 0 (by decide) p6B).1 = pHoriz4 := by
    apply Pairing.ext; intro x hx; interval_cases x <;> decide
  have h3cross : kbEval (MorseTangle.cons (.cross true 6 1 (by decide))
      (MorseTangle.cons (.cross true 6 1 (by decide))
        (MorseTangle.cons (.cross true 6 1 (by decide)) (MorseTangle.nil 6))))
      (Finsupp.single p6A 1) =
      Finsupp.single p6A pu + Finsupp.single p6B pw := by
    simp only [kbEval, kbStep_single, kbBasis, one_smul, ↓reduceIte, hA1, hA2, Bool.false_eq_true,
      mul_one, kbStep_add, hB1, hB2, smul_add, Finsupp.smul_single, smul_eq_mul, add_assoc]
    simp only [← Finsupp.single_add]
    congr 1
    · congr 1
      unfold pu A; simp only [← LaurentPolynomial.T_add]; norm_num
    · congr 1
      unfold pw A Ainv delta
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, ← LaurentPolynomial.T_add]
      norm_num; ring
  have hpr : pretzelRegion = (MorseTangle.cons (.cup 4 2 (by decide)) (MorseTangle.nil 6)).append
      ((MorseTangle.cons (.cross true 6 1 (by decide))
        (MorseTangle.cons (.cross true 6 1 (by decide))
          (MorseTangle.cons (.cross true 6 1 (by decide)) (MorseTangle.nil 6)))).append
        (MorseTangle.cons (.cap 4 0 (by decide)) (MorseTangle.nil 4))) := rfl
  rw [hpr, kbEval_append]
  have hcup : kbEval (MorseTangle.cons (.cup 4 2 (by decide)) (MorseTangle.nil 6))
      (Finsupp.single pHoriz4 1) =
      Finsupp.single p6A 1 := by simp [kbEval, kbStep_single, kbBasis, p6A]
  rw [hcup, kbEval_append, h3cross, kbEval_add]
  simp only [kbEval, kbStep_single, kbBasis, hcA1, hcA2, hcB1, hcB2, Bool.false_eq_true,
    ↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one, add_comm]

lemma kbEval_pretzelRegion_pVert4 :
    kbEval pretzelRegion (Finsupp.single pVert4 1) = Finsupp.single pVert4 pq := by
  have hC1 : (stepCapCupP 6 1 (by decide) p6C).1 = p6D := rfl
  have hC2 : (stepCapCupP 6 1 (by decide) p6C).2 = false := by decide
  have hD2 : (stepCapCupP 6 1 (by decide) p6D).2 = true := by decide
  have hD1 : (stepCapCupP 6 1 (by decide) p6D).1 = p6D := by
    apply Pairing.ext; intro x hx; interval_cases x <;> decide
  have hcC2 : (stepCapP 4 0 (by decide) p6C).2 = true := by decide
  have hcC1 : (stepCapP 4 0 (by decide) p6C).1 = pVert4 := by
    apply Pairing.ext; intro x hx; interval_cases x <;> decide
  have hcD2 : (stepCapP 4 0 (by decide) p6D).2 = false := by decide
  have hcD1 : (stepCapP 4 0 (by decide) p6D).1 = pVert4 := by
    apply Pairing.ext; intro x hx; interval_cases x <;> decide
  have h3cross : kbEval (MorseTangle.cons (.cross true 6 1 (by decide))
      (MorseTangle.cons (.cross true 6 1 (by decide))
        (MorseTangle.cons (.cross true 6 1 (by decide)) (MorseTangle.nil 6))))
      (Finsupp.single p6C 1) =
      Finsupp.single p6C pu + Finsupp.single p6D pw := by
    simp only [kbEval, kbStep_single, kbBasis, one_smul, ↓reduceIte, hC1, hC2, Bool.false_eq_true,
      mul_one, kbStep_add, hD1, hD2, smul_add, Finsupp.smul_single, smul_eq_mul, add_assoc]
    simp only [← Finsupp.single_add]
    congr 1
    · congr 1
      unfold pu A; simp only [← LaurentPolynomial.T_add]; norm_num
    · congr 1
      unfold pw A Ainv delta
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, ← LaurentPolynomial.T_add]
      norm_num; ring
  have hpr : pretzelRegion = (MorseTangle.cons (.cup 4 2 (by decide)) (MorseTangle.nil 6)).append
      ((MorseTangle.cons (.cross true 6 1 (by decide))
        (MorseTangle.cons (.cross true 6 1 (by decide))
          (MorseTangle.cons (.cross true 6 1 (by decide)) (MorseTangle.nil 6)))).append
        (MorseTangle.cons (.cap 4 0 (by decide)) (MorseTangle.nil 4))) := rfl
  rw [hpr, kbEval_append]
  have hcup : kbEval (MorseTangle.cons (.cup 4 2 (by decide)) (MorseTangle.nil 6))
      (Finsupp.single pVert4 1) =
      Finsupp.single p6C 1 := by simp [kbEval, kbStep_single, kbBasis, p6C]
  rw [hcup, kbEval_append, h3cross, kbEval_add]
  simp only [kbEval, kbStep_single, kbBasis, hcC1, hcC2, hcD1, hcD2, Bool.false_eq_true,
    ↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.single_add]
  congr 1
  unfold pq pw pu delta
  simp only [mul_sub, mul_neg, ← LaurentPolynomial.T_add]
  norm_num; ring

noncomputable def pb : ℕ → LP
  | 0 => 0
  | r + 1 => pu * pw ^ r + pq * pb r

lemma kbEval_pretzelChain (r : ℕ) :
    kbEval (pretzelChain r) (Finsupp.single pHoriz4 1) =
      Finsupp.single pHoriz4 (pw ^ r) + Finsupp.single pVert4 (pb r) := by
  induction r with
  | zero => simp [pretzelChain, kbEval, pb]
  | succ r ih =>
    rw [pretzelChain_succ_append r, kbEval_append, ih, kbEval_add]
    have hs1 : Finsupp.single pHoriz4 (pw ^ r) = pw ^ r • Finsupp.single pHoriz4 (1 : LP) := by
      simp [Finsupp.smul_single]
    have hs2 : Finsupp.single pVert4 (pb r) = pb r • Finsupp.single pVert4 (1 : LP) := by
      simp [Finsupp.smul_single]
    rw [hs1, hs2, kbEval_smul, kbEval_smul, kbEval_pretzelRegion_pHoriz4,
      kbEval_pretzelRegion_pVert4, smul_add, Finsupp.smul_single, Finsupp.smul_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul, add_assoc, ← Finsupp.single_add,
      ← pow_succ]
    congr 1
    congr 1; change pw ^ r * pu + pb r * pq = pu * pw ^ r + pq * pb r; ring

lemma rawBracket_pretzel3 (r : ℕ) :
    rawBracket (pretzel3 r) = delta * delta * pw ^ r + delta * pb r := by
  unfold rawBracket pretzel3
  rw [kbEval_append, kbEval_pretzelTop, kbEval_append, kbEval_pretzelChain, kbEval_add]
  have hs1 : Finsupp.single pHoriz4 (pw ^ r) = pw ^ r • Finsupp.single pHoriz4 (1 : LP) := by
    simp [Finsupp.smul_single]
  have hs2 : Finsupp.single pVert4 (pb r) = pb r • Finsupp.single pVert4 (1 : LP) := by
    simp [Finsupp.smul_single]
  rw [hs1, hs2, kbEval_smul, kbEval_smul, kbEval_pretzelBot_pHoriz4, kbEval_pretzelBot_pVert4]
  simp only [Finsupp.smul_single, smul_eq_mul, Finsupp.add_apply, Finsupp.single_eq_same]
  ring

lemma coeff_pw_mul (q : LP) (d : ℤ) :
    (pw * q).coeff d = q.coeff (d - 1) - q.coeff (d + 3) + q.coeff (d + 7) :=
  lp_coeff_pw_mul q d

lemma coeff_pq_mul (q : LP) (d : ℤ) :
    (pq * q).coeff d = -(q.coeff (d - 5)) - q.coeff (d + 3) + q.coeff (d + 7) :=
  lp_coeff_pq_mul q d

lemma pw_pow_bounds (r : ℕ) :
    (∀ d, (r : ℤ) < d → (pw ^ r).coeff d = 0) ∧
    (∀ d, d < -(7 * (r : ℤ)) → (pw ^ r).coeff d = 0) ∧
    (pw ^ r).coeff (-(7 * (r : ℤ))) = 1 := by
  induction r with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, neg_zero]
    have h1 : (1 : LP) = LaurentPolynomial.T 0 := LaurentPolynomial.T_zero.symm
    rw [h1]
    refine ⟨fun d hd => by rw [lp_coeff_T]; split_ifs <;> omega,
      fun d hd => by rw [lp_coeff_T]; split_ifs <;> omega,
      by rw [lp_coeff_T]; norm_num⟩
  | succ k ih =>
    obtain ⟨hhi, hlo, hbot⟩ := ih
    rw [pow_succ']
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      rw [coeff_pw_mul, hhi _ (by push_cast at hd ⊢; omega),
        hhi _ (by push_cast at hd ⊢; omega), hhi _ (by push_cast at hd ⊢; omega)]
      ring
    · intro d hd
      rw [coeff_pw_mul, hlo _ (by push_cast at hd ⊢; omega),
        hlo _ (by push_cast at hd ⊢; omega), hlo _ (by push_cast at hd ⊢; omega)]
      ring
    · rw [coeff_pw_mul, hlo _ (by push_cast; omega), hlo _ (by push_cast; omega)]
      have hidx : -(7 * (↑(k + 1) : ℤ)) + 7 = -(7 * (k : ℤ)) := by push_cast; ring
      rw [hidx, hbot]; ring

lemma pb_bounds (r : ℕ) (hr : 1 ≤ r) :
    (∀ d, 5 * (r : ℤ) - 2 < d → (pb r).coeff d = 0) ∧
    (pb r).coeff (5 * (r : ℤ) - 2) = (-1 : ℤ) ^ (r - 1) ∧
    (∀ d, d < 3 - 7 * (r : ℤ) → (pb r).coeff d = 0) := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [pb, pow_zero, mul_one, mul_zero, add_zero, pu, Nat.sub_self]
      refine ⟨fun d hd => by rw [lp_coeff_T]; split_ifs <;> omega,
        by rw [lp_coeff_T]; norm_num,
        fun d hd => by rw [lp_coeff_T]; split_ifs <;> omega⟩
    | succ j =>
      obtain ⟨hhi, htop, hlo⟩ := ih (by omega)
      obtain ⟨hw_hi, hw_lo, _⟩ := pw_pow_bounds (j + 1)
      have hpb : pb (j + 2) = pu * pw ^ (j + 1) + pq * pb (j + 1) := rfl
      rw [show j + 1 + 1 = j + 2 from rfl, hpb]
      refine ⟨?_, ?_, ?_⟩
      · intro d hd
        rw [lp_coeff_add, pu, lp_coeff_T_mul, coeff_pq_mul,
          hw_hi _ (by push_cast at hd ⊢; omega), hhi _ (by push_cast at hd ⊢; omega),
          hhi _ (by push_cast at hd ⊢; omega), hhi _ (by push_cast at hd ⊢; omega)]
        ring
      · rw [lp_coeff_add, pu, lp_coeff_T_mul, coeff_pq_mul]
        have hidx : 5 * (↑(j + 2) : ℤ) - 2 - 5 = 5 * (↑(j + 1) : ℤ) - 2 := by push_cast; ring
        rw [hidx, htop, hw_hi _ (by push_cast; omega), hhi _ (by push_cast; omega),
          hhi _ (by push_cast; omega)]
        have hpow : j + 2 - 1 = (j + 1 - 1) + 1 := by omega
        rw [hpow, pow_succ]; ring
      · intro d hd
        rw [lp_coeff_add, pu, lp_coeff_T_mul, coeff_pq_mul,
          hw_lo _ (by push_cast at hd ⊢; omega), hlo _ (by push_cast at hd ⊢; omega),
          hlo _ (by push_cast at hd ⊢; omega), hlo _ (by push_cast at hd ⊢; omega)]
        ring

lemma lpSpan_rawBracket_pretzel3 (r : ℕ) (hr : 2 ≤ r) :
    lpSpan (rawBracket (pretzel3 r)) = 12 * r + 4 := by
  obtain ⟨hw_hi, hw_lo, hw_bot⟩ := pw_pow_bounds r
  obtain ⟨hb_hi, hb_top, hb_lo⟩ := pb_bounds r (by omega)
  have hrb := rawBracket_pretzel3 r
  have hspan := lpSpan_eq_of_bounds (p := rawBracket (pretzel3 r))
    (lo := -(7 * (r : ℤ) + 4)) (hi := 5 * (r : ℤ))
    (by
      intro d hd
      rw [hrb, lp_coeff_add, lp_coeff_dd_mul, lp_coeff_delta_mul]
      rw [hw_lo _ (by omega), hw_lo _ (by omega), hw_lo _ (by omega),
        hb_lo _ (by omega), hb_lo _ (by omega)]
      ring)
    (by
      intro d hd
      rw [hrb, lp_coeff_add, lp_coeff_dd_mul, lp_coeff_delta_mul]
      rw [hw_hi _ (by omega), hw_hi _ (by omega), hw_hi _ (by omega),
        hb_hi _ (by omega), hb_hi _ (by omega)]
      ring)
    (by
      rw [hrb, lp_coeff_add, lp_coeff_dd_mul, lp_coeff_delta_mul]
      have hidx : -(7 * (r : ℤ) + 4) + 4 = -(7 * (r : ℤ)) := by ring
      rw [hw_lo _ (by omega), hw_lo _ (by omega), hidx, hw_bot,
        hb_lo _ (by omega), hb_lo _ (by omega)]
      norm_num)
    (by
      rw [hrb, lp_coeff_add, lp_coeff_dd_mul, lp_coeff_delta_mul]
      rw [hw_hi _ (by omega), hw_hi _ (by omega), hw_hi _ (by omega),
        hb_top, hb_hi _ (by omega)]
      intro hz
      have hpow : ((-1 : ℤ) ^ (r - 1)) ≠ 0 := by positivity
      omega)
  rw [hspan]
  omega

-- Plat-closure Reidemeister reductions: prepending σ₁ and reducing n + 1 → n via σ_{2n}

lemma reidemeisterEq_prepend_sigma1 (m l : ℕ) (w : Fin l → BraidGen (m + 1)) :
    let w' : Fin (l + 1) → BraidGen (m + 1) :=
      Fin.cons (⟨0, by omega⟩, true) w
    ReidemeisterEq (platClosure (m + 1) (l + 1) w') (platClosure (m + 1) l w) := by
  intro w'
  have hbt : braidTangle (m + 1) (l + 1) w' =
      .cons (.cross true (2 * (m + 1)) 0 (by omega)) (braidTangle (m + 1) l w) := by
    simp only [braidTangle, braidTangleSucc, w', Fin.cons_zero, Fin.cons_succ]
  -- Move cross true (2*(m+1)) 0 upward past topCups (m+1) to cup 0 0, then apply r1Cup
  have hmove : ∀ (k : ℕ) (suf : MorseTangle (2 * (k + 1)) 0),
      ReidemeisterEq
        ((topCups (k + 1)).append (.cons (.cross true (2 * (k + 1)) 0 (by omega)) suf))
        ((topCups (k + 1)).append suf) := by
    intro k
    induction k with
    | zero =>
      intro suf
      have h1 : (topCups 1).append (.cons (.cross true 2 0 (by omega)) suf) =
          (MorseTangle.nil 0).append ((MorseTangle.cons (.cup 0 0 (le_refl _))
            (MorseTangle.cons (.cross true 2 0 (by omega)) (MorseTangle.nil 2))).append suf) := rfl
      have h2 : (topCups 1).append suf =
          (MorseTangle.nil 0).append
            ((MorseTangle.cons (.cup 0 0 (le_refl _)) (MorseTangle.nil 2)).append suf) := rfl
      rw [h1, h2]
      exact reidemeisterEq_local (.nil 0) suf (.r1Cup true 0 0 (le_refl _))
    | succ t ih =>
      intro suf
      have hstep1 :
          (topCups (t + 2)).append (.cons (.cross true (2 * (t + 2)) 0 (by omega)) suf) =
          (topCups (t + 1)).append
            ((MorseTangle.cons (.cup (2 * (t + 1)) (2 * (t + 1)) (le_refl _))
              (MorseTangle.cons (.cross true (2 * (t + 1) + 2) 0 (by omega))
                (MorseTangle.nil (2 * (t + 1) + 2)))).append
              suf) := by
        simp only [topCups, append_assoc, MorseTangle.append]; rfl
      have hstep2 :
          (topCups (t + 1)).append
            ((MorseTangle.cons (.cross true (2 * (t + 1)) 0 (by omega))
              (MorseTangle.cons (.cup (2 * (t + 1)) (2 * (t + 1)) (le_refl _))
                (MorseTangle.nil (2 * (t + 1) + 2)))).append
              suf) =
          (topCups (t + 1)).append
            (.cons (.cross true (2 * (t + 1)) 0 (by omega))
              (.cons (.cup (2 * (t + 1)) (2 * (t + 1)) (le_refl _)) suf)) := by
        simp [MorseTangle.append]
      have hstep3 :
          (topCups (t + 1)).append
            (.cons (.cup (2 * (t + 1)) (2 * (t + 1)) (le_refl _)) suf) =
          (topCups (t + 2)).append suf := by
        simp [topCups, append_assoc, MorseTangle.append]
      have hA : ReidemeisterEq
          ((topCups (t + 2)).append (.cons (.cross true (2 * (t + 2)) 0 (by omega)) suf))
          ((topCups (t + 1)).append (.cons (.cross true (2 * (t + 1)) 0 (by omega))
            (.cons (.cup (2 * (t + 1)) (2 * (t + 1)) (le_refl _)) suf))) := by
        rw [hstep1, ← hstep2]
        exact reidemeisterEq_local (topCups (t + 1)) suf
          (.farCupCrossR true (2 * (t + 1)) (2 * (t + 1)) 0 (by omega) (le_refl _))
      have hB : ReidemeisterEq
          ((topCups (t + 1)).append (.cons (.cross true (2 * (t + 1)) 0 (by omega))
            (.cons (.cup (2 * (t + 1)) (2 * (t + 1)) (le_refl _)) suf)))
          ((topCups (t + 2)).append suf) := by
        rw [← hstep3]
        exact ih (.cons (.cup (2 * (t + 1)) (2 * (t + 1)) (le_refl _)) suf)
      exact reidemeisterEq_trans hA hB
  unfold platClosure
  rw [hbt]
  exact hmove m ((braidTangle (m + 1) l w).append (bottomCaps (m + 1)))

def liftGen (m : ℕ) (g : BraidGen (m + 1)) : BraidGen (m + 2) :=
  (⟨g.1.val, by omega⟩, g.2)

lemma reidemeisterEq_reduce_strands (m l : ℕ) (w : Fin l → BraidGen (m + 1)) :
    let w' : Fin (l + 1) → BraidGen (m + 2) :=
      Fin.snoc (fun i => liftGen m (w i)) (⟨2 * m + 1, by omega⟩, true)
    ReidemeisterEq (platClosure (m + 2) (l + 1) w') (platClosure (m + 1) l w) := by
  intro w'
  -- Step 1: commute cup (2*(m+1)) (2*(m+1)) downward past every lifted crossing of w
  have hcomm : ∀ (len : ℕ) (u : Fin len → BraidGen (m + 1))
      (pre : MorseTangle 0 (2 * (m + 1))) (suf : MorseTangle (2 * (m + 2)) 0),
      ReidemeisterEq
        (pre.append (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
          ((braidTangleSucc (m + 1) len (fun i => liftGen m (u i))).append suf)))
        (pre.append ((braidTangleSucc m len u).append
          (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _)) suf))) := by
    intro len
    induction len with
    | zero =>
      intro u pre suf
      exact reidemeisterEq_refl _
    | succ len' ih =>
      intro u pre suf
      set g := u 0
      have hg : g.1.val + 2 ≤ 2 * (m + 1) := Nat.succ_le_of_lt (Nat.succ_lt_succ g.1.isLt)
      have h1 :
          pre.append (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
            ((braidTangleSucc (m + 1) (len' + 1) (fun i => liftGen m (u i))).append suf)) =
          pre.append ((MorseTangle.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
            (MorseTangle.cons (.cross g.2 (2 * (m + 1) + 2) g.1.val (by omega))
              (MorseTangle.nil (2 * (m + 1) + 2)))).append
            ((braidTangleSucc (m + 1) len' (fun i => liftGen m (u i.succ))).append suf)) := by
        simp only [braidTangleSucc, liftGen, MorseTangle.append, g]; rfl
      have h2 :
          pre.append ((MorseTangle.cons (.cross g.2 (2 * (m + 1)) g.1.val hg)
            (MorseTangle.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
              (MorseTangle.nil (2 * (m + 1) + 2)))).append
            ((braidTangleSucc (m + 1) len' (fun i => liftGen m (u i.succ))).append suf)) =
          (pre.append (MorseTangle.cons (.cross g.2 (2 * (m + 1)) g.1.val hg)
              (MorseTangle.nil (2 * (m + 1))))).append
            (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
              ((braidTangleSucc (m + 1) len' (fun i => liftGen m (u i.succ))).append suf)) := by
        simp [append_assoc, MorseTangle.append]
      have h3 :
          (pre.append (MorseTangle.cons (.cross g.2 (2 * (m + 1)) g.1.val hg)
              (MorseTangle.nil (2 * (m + 1))))).append
            ((braidTangleSucc m len' (fun i => u i.succ)).append
              (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _)) suf)) =
          pre.append ((braidTangleSucc m (len' + 1) u).append
            (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _)) suf)) := by
        simp [braidTangleSucc, append_assoc, MorseTangle.append, g]
      have hA : ReidemeisterEq
          (pre.append (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
            ((braidTangleSucc (m + 1) (len' + 1) (fun i => liftGen m (u i))).append suf)))
          ((pre.append (MorseTangle.cons (.cross g.2 (2 * (m + 1)) g.1.val hg)
              (MorseTangle.nil (2 * (m + 1))))).append
            (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
              ((braidTangleSucc (m + 1) len' (fun i => liftGen m (u i.succ))).append suf))) := by
        rw [h1, ← h2]
        exact reidemeisterEq_local pre _
          (.farCupCrossR g.2 (2 * (m + 1)) (2 * (m + 1)) g.1.val hg (le_refl _))
      have hB : ReidemeisterEq
          ((pre.append (MorseTangle.cons (.cross g.2 (2 * (m + 1)) g.1.val hg)
              (MorseTangle.nil (2 * (m + 1))))).append
            (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
              ((braidTangleSucc (m + 1) len' (fun i => liftGen m (u i.succ))).append suf)))
          (pre.append ((braidTangleSucc m (len' + 1) u).append
            (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _)) suf))) := by
        rw [← h3]
        exact ih (fun i => u i.succ)
          (pre.append (MorseTangle.cons (.cross g.2 (2 * (m + 1)) g.1.val hg)
            (MorseTangle.nil (2 * (m + 1))))) suf
      exact reidemeisterEq_trans hA hB
  -- Step 2: express braidTangleSucc of snoc as append of final crossing
  let gLast : BraidGen (m + 2) := (⟨2 * m + 1, by omega⟩, true)
  have hsnoc : ∀ (len : ℕ) (u : Fin len → BraidGen (m + 1)),
      braidTangleSucc (m + 1) (len + 1)
        (Fin.snoc (α := fun _ => BraidGen (m + 2)) (fun i => liftGen m (u i)) gLast) =
      (braidTangleSucc (m + 1) len (fun i => liftGen m (u i))).append
        (MorseTangle.cons (.cross true (2 * (m + 2)) (2 * m + 1) (by omega))
          (MorseTangle.nil (2 * (m + 2)))) := by
    intro len
    induction len with
    | zero =>
      intro u
      have h0 : Fin.snoc (α := fun _ => BraidGen (m + 2))
          (fun i : Fin 0 => liftGen m (u i)) gLast 0 = gLast :=
        Fin.snoc_last (α := fun _ => BraidGen (m + 2)) gLast (fun i : Fin 0 => liftGen m (u i))
      simp only [braidTangleSucc, MorseTangle.append, h0, gLast]
    | succ l' ih =>
      intro u
      have h0 : Fin.snoc (α := fun _ => BraidGen (m + 2))
          (fun i : Fin (l' + 1) => liftGen m (u i)) gLast 0 = liftGen m (u 0) := by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc (α := fun _ => BraidGen (m + 2))]
      have htail : (fun i : Fin (l' + 1) =>
          Fin.snoc (α := fun _ => BraidGen (m + 2)) (fun j : Fin (l' + 1) => liftGen m (u j))
            gLast i.succ) =
          Fin.snoc (α := fun _ => BraidGen (m + 2)) (fun i : Fin l' => liftGen m (u i.succ))
            gLast := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.succ_last, Fin.snoc_last]
        · intro j
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      change MorseTangle.cons
          (.cross (Fin.snoc (α := fun _ => BraidGen (m + 2)) (fun i => liftGen m (u i)) gLast 0).2
            (2 * (m + 2))
            (Fin.snoc (α := fun _ => BraidGen (m + 2)) (fun i => liftGen m (u i)) gLast 0).1.val
            _)
          (braidTangleSucc (m + 1) (l' + 1)
            (fun i => Fin.snoc (α := fun _ => BraidGen (m + 2)) (fun j => liftGen m (u j))
              gLast i.succ)) =
        MorseTangle.cons
          (.cross (liftGen m (u 0)).2 (2 * (m + 2)) (liftGen m (u 0)).1.val _)
          ((braidTangleSucc (m + 1) l' (fun i => liftGen m (u i.succ))).append
            (MorseTangle.cons (.cross true (2 * (m + 2)) (2 * m + 1) (by omega))
              (MorseTangle.nil (2 * (m + 2)))))
      rw [htail, ih (fun i => u i.succ)]
      simp only [h0]
  unfold platClosure
  change ReidemeisterEq
    ((topCups (m + 2)).append ((braidTangleSucc (m + 1) (l + 1) w').append (bottomCaps (m + 2))))
    ((topCups (m + 1)).append ((braidTangleSucc m l w).append (bottomCaps (m + 1))))
  rw [show w' = Fin.snoc (fun i => liftGen m (w i)) gLast from rfl, hsnoc l w]
  have htop : (topCups (m + 2)).append
      (((braidTangleSucc (m + 1) l (fun i => liftGen m (w i))).append
          (MorseTangle.cons (.cross true (2 * (m + 2)) (2 * m + 1) (by omega))
            (MorseTangle.nil (2 * (m + 2))))).append
        (bottomCaps (m + 2))) =
      (topCups (m + 1)).append
        (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
          ((braidTangleSucc (m + 1) l (fun i => liftGen m (w i))).append
            (.cons (.cross true (2 * (m + 2)) (2 * m + 1) (by omega)) (bottomCaps (m + 2))))) := by
    simp [topCups, append_assoc, MorseTangle.append]
  rw [htop]
  refine reidemeisterEq_trans
    (hcomm l w (topCups (m + 1))
      (.cons (.cross true (2 * (m + 2)) (2 * m + 1) (by omega)) (bottomCaps (m + 2)))) ?_
  -- Step 3: eliminate R1 loop `cup (2*(m+1)) (2*(m+1)); cross true (2*(m+2)) (2*m+1); cap (2*(m+1))
  -- (2*(m+1))`
  have hr1_lhs :
      (topCups (m + 1)).append ((braidTangleSucc m l w).append
        (.cons (.cup (2 * (m + 1)) (2 * (m + 1)) (le_refl _))
          (.cons (.cross true (2 * (m + 2)) (2 * m + 1) (by omega)) (bottomCaps (m + 2))))) =
      ((topCups (m + 1)).append (braidTangleSucc m l w)).append
        ((MorseTangle.cons (.cup (2 * (m + 1)) ((2 * m + 1) + 1) (le_refl _))
          (MorseTangle.cons (.cross true (2 * (m + 1) + 2) (2 * m + 1) (by omega))
            (MorseTangle.cons (.cap (2 * (m + 1)) ((2 * m + 1) + 1) (le_refl _))
              (MorseTangle.nil (2 * (m + 1)))))).append (bottomCaps (m + 1))) := by
    simp only [bottomCaps, append_assoc, MorseTangle.append]; rfl
  have hr1_rhs :
      ((topCups (m + 1)).append (braidTangleSucc m l w)).append
        ((MorseTangle.nil (2 * (m + 1))).append (bottomCaps (m + 1))) =
      (topCups (m + 1)).append ((braidTangleSucc m l w).append (bottomCaps (m + 1))) := by
    simp [append_assoc, MorseTangle.append]
  rw [hr1_lhs, ← hr1_rhs]
  exact reidemeisterEq_local ((topCups (m + 1)).append (braidTangleSucc m l w)) (bottomCaps (m + 1))
    (.r1Right true (2 * (m + 1)) (2 * m + 1) (le_refl _))

lemma exists_platWord_torus2 (n m l : ℕ) (hn : 2 ≤ n) (hl : m + (n - 2) ≤ l) :
    ∃ w : Fin l → BraidGen n, ReidemeisterEq (platClosure n l w) (torus2 m) := by
  -- First reduce l down to m + (n - 2) by prepending σ₁
  suffices hbase : ∀ k : ℕ, ∃ w : Fin (m + k) → BraidGen (k + 2),
      ReidemeisterEq (platClosure (k + 2) (m + k) w) (torus2 m) by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, l = (m + k) + d := ⟨l - (m + k), by omega⟩
    induction d with
    | zero => exact hbase k
    | succ d' ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      refine ⟨Fin.cons (⟨0, by omega⟩, true) w, ?_⟩
      exact reidemeisterEq_trans (reidemeisterEq_prepend_sigma1 (k + 1) ((m + k) + d') w) hw
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => (⟨1, by omega⟩, true), ?_⟩
    have hbt : braidTangle 2 m (fun _ => (⟨1, by omega⟩, true)) = posCross4 m := by
      show braidTangleSucc 1 m (fun _ => (⟨1, by omega⟩, true)) = posCross4 m
      clear hl
      induction m with
      | zero => rfl
      | succ t iht => simp only [braidTangleSucc, posCross4, iht]
    unfold platClosure torus2
    simp only [Nat.add_zero]
    rw [hbt]
    exact reidemeisterEq_refl _
  | succ k' ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨Fin.snoc (fun i => liftGen (k' + 1) (w i)) (⟨2 * (k' + 1) + 1, by omega⟩, true), ?_⟩
    exact reidemeisterEq_trans (reidemeisterEq_reduce_strands (k' + 1) (m + k') w) hw

end PretzelAndPlat
section KauffmanUpperBound

-- Structural state type for any Morse tangle

inductive State : ∀ {a b : ℕ}, MorseTangle a b → Type
  | nil (k : ℕ) : State (.nil k)
  | cup {k i c : ℕ} (hi : i ≤ k) {rest : MorseTangle (k + 2) c} (s : State rest) :
      State (.cons (.cup k i hi) rest)
  | cap {k i c : ℕ} (hi : i ≤ k) {rest : MorseTangle k c} (s : State rest) :
      State (.cons (.cap k i hi) rest)
  | cross {pos : Bool} {k i c : ℕ} (hi : i + 2 ≤ k) {rest : MorseTangle k c}
      (choice : Bool) (s : State rest) :
      State (.cons (.cross pos k i hi) rest)

def State.signSum : ∀ {a b : ℕ} {t : MorseTangle a b}, State t → ℤ
  | _, _, _, .nil _ => 0
  | _, _, _, .cup _ s => s.signSum
  | _, _, _, .cap _ s => s.signSum
  | _, _, _, .cross _ choice s => (if choice then 1 else -1) + s.signSum

def State.trace : ∀ {a b : ℕ} {t : MorseTangle a b}, State t → Pairing a → ℕ → Pairing b × ℕ
  | _, _, _, .nil _, p, c => (p, c)
  | _, _, _, .cup (k := k) (i := i) hi s, p, c => s.trace (stepCupP k i hi p) c
  | _, _, _, .cap (k := k) (i := i) hi s, p, c =>
    let r := stepCapP k i hi p
    s.trace r.1 (if r.2 then c + 1 else c)
  | _, _, _, .cross (pos := pos) (k := k) (i := i) hi choice s, p, c =>
    if choice == pos then s.trace p c
    else
      let r := stepCapCupP k i hi p
      s.trace r.1 (if r.2 then c + 1 else c)

def State.loops {D : LinkDiagram} (s : State D) : ℕ :=
  (s.trace Pairing.empty 0).2

def State.listStep : ∀ {a b c : ℕ} (s : Slice a b) (rest : MorseTangle b c),
    List (State rest) → List (State (.cons s rest))
  | _, _, _, .cup _ _ hi, _, L => L.map (State.cup hi)
  | _, _, _, .cap _ _ hi, _, L => L.map (State.cap hi)
  | _, _, _, .cross _ _ _ hi, _, L => L.map (State.cross hi true) ++ L.map (State.cross hi false)

def State.list : ∀ {a b : ℕ} (t : MorseTangle a b), List (State t)
  | _, _, .nil k => [.nil k]
  | _, _, .cons s rest => State.listStep s rest (State.list rest)

lemma State.trace_add {a b : ℕ} {t : MorseTangle a b} (s : State t) (p : Pairing a) (c : ℕ) :
    s.trace p c = ((s.trace p 0).1, c + (s.trace p 0).2) := by
  induction s generalizing c with
  | nil _ => simp [State.trace]
  | cup hi s ih => exact ih _ c
  | cap hi s ih =>
    simp only [State.trace]
    split_ifs
    · rw [ih _ (c + 1), ih _ 1]; (ext; dsimp; omega)
    · exact ih _ c
  | cross hi choice s ih =>
    simp only [State.trace]
    split_ifs
    · exact ih _ c
    · rw [ih _ (c + 1), ih _ 1]; (ext; dsimp; omega)
    · exact ih _ c

lemma kbEval_eq_sum_states {a b : ℕ} (t : MorseTangle a b) (p : Pairing a) :
    kbEval t (Finsupp.single p 1) =
      ((State.list t).map fun s =>
        let r := s.trace p 0
        Finsupp.single r.1 (LaurentPolynomial.T s.signSum * delta ^ r.2)).sum := by
  induction t with
  | nil k =>
    simp only [kbEval, State.list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, State.trace, State.signSum, LaurentPolynomial.T_zero, pow_zero, mul_one]
  | @cons a b d s rest ih =>
    cases s with
    | cup _ i hi =>
      simp only [kbEval, kbStep_single, kbBasis, one_smul, State.list, State.listStep, List.map_map]
      rw [ih (stepCupP a i hi p)]
      rfl
    | cap _ i hi =>
      simp only [kbEval, kbStep_single, kbBasis, one_smul, State.list, State.listStep, List.map_map]
      have hsm : Finsupp.single (stepCapP b i hi p).1 (if (stepCapP b i hi p).2 then delta else 1) =
          (if (stepCapP b i hi p).2 then delta else 1) • Finsupp.single
            (stepCapP b i hi p).1 1 := by
        split_ifs <;> simp
      rw [hsm, kbEval_smul, ih (stepCapP b i hi p).1]
      have hlist_smul : ∀ (c : LP) (L : List (Pairing d →₀ LP)),
          c • L.sum = (L.map (c • ·)).sum := by
        intro c L; induction L with
        | nil => simp
        | cons x xs ihL => simp [smul_add, ihL]
      rw [hlist_smul, List.map_map]
      congr 1; apply List.map_congr_left
      intro st _
      simp only [Function.comp_apply, State.signSum, State.trace, Finsupp.smul_single, smul_eq_mul]
      split_ifs with hcl
      · rw [State.trace_add st _ 1]
        dsimp only
        congr 1
        rw [Nat.add_comm 1, pow_succ]; ring
      · simp
    | cross pos _ i hi =>
      simp only [kbEval, kbStep_single, kbBasis, one_smul, kbEval_add, State.list, State.listStep,
        List.map_append, List.sum_append, List.map_map]
      have hlist_smul : ∀ (c : LP) (L : List (Pairing d →₀ LP)),
          c • L.sum = (L.map (c • ·)).sum := by
        intro c L; induction L with
        | nil => simp
        | cons x xs ihL => simp [smul_add, ihL]
      have h1 : Finsupp.single p (if pos then A else Ainv) =
          (if pos then A else Ainv) • Finsupp.single p (1 : LP) := by split_ifs <;> simp
      have h2 : Finsupp.single (stepCapCupP a i hi p).1
            ((if pos then Ainv else A) * (if (stepCapCupP a i hi p).2 then delta else 1)) =
          ((if pos then Ainv else A) * (if (stepCapCupP a i hi p).2 then delta else 1)) •
            Finsupp.single (stepCapCupP a i hi p).1 (1 : LP) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, h2, kbEval_smul, kbEval_smul, ih p, ih (stepCapCupP a i hi p).1,
        hlist_smul, hlist_smul, List.map_map, List.map_map]
      cases pos
      · rw [add_comm]
        congr 1 <;> (congr 1; apply List.map_congr_left; intro st _)
        · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte, State.signSum,
          State.trace,
            show (true == false) = false from rfl, Finsupp.smul_single, smul_eq_mul]
          split_ifs with hcl
          · rw [State.trace_add st _ 1]; dsimp only
            congr 1; unfold A; rw [LaurentPolynomial.T_add, Nat.add_comm 1, pow_succ]; ring
          · congr 1; unfold A; rw [LaurentPolynomial.T_add]; ring
        · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte, State.signSum,
          State.trace,
            beq_self_eq_true, Finsupp.smul_single, smul_eq_mul]
          congr 1; unfold Ainv; rw [LaurentPolynomial.T_add]; ring
      · congr 1 <;> (congr 1; apply List.map_congr_left; intro st _)
        · simp only [Function.comp_apply, ↓reduceIte, State.signSum, State.trace,
            beq_self_eq_true, Finsupp.smul_single, smul_eq_mul]
          congr 1; unfold A; rw [LaurentPolynomial.T_add]; ring
        · simp only [Function.comp_apply, ↓reduceIte, State.signSum, State.trace,
            show (false == true) = false from rfl, Bool.false_eq_true,
            Finsupp.smul_single, smul_eq_mul]
          split_ifs with hcl
          · rw [State.trace_add st _ 1]; dsimp only
            congr 1; unfold Ainv; rw [LaurentPolynomial.T_add, Nat.add_comm 1, pow_succ]; ring
          · congr 1; unfold Ainv; rw [LaurentPolynomial.T_add]; ring

lemma rawBracket_eq_sum_states (D : LinkDiagram) :
    rawBracket D =
      ((State.list D).map fun s =>
        LaurentPolynomial.T s.signSum * delta ^ s.loops).sum := by
  unfold rawBracket
  rw [kbEval_eq_sum_states D Pairing.empty]
  have happly : ∀ (L : List (Pairing 0 →₀ LP)),
      L.sum Pairing.empty = (L.map (fun f => f Pairing.empty)).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp [Finsupp.add_apply, ih]
  rw [happly, List.map_map]
  congr 1; apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, State.loops, Pairing.eq_empty (s.trace Pairing.empty 0).1,
    Finsupp.single_eq_same]

-- Finite component-count toolkit for equivalence relations on a Fintype

noncomputable def numComp {α : Type*} [Fintype α] (R : α → α → Prop) : ℕ := by
  classical
  exact Fintype.card (Quotient (Relation.EqvGen.setoid R))

lemma numComp_eq_of_eqvGen_iff {α : Type*} [Fintype α] {R₁ R₂ : α → α → Prop}
    (h : ∀ x y, Relation.EqvGen R₁ x y ↔ Relation.EqvGen R₂ x y) :
    numComp R₁ = numComp R₂ := by
  classical
  unfold numComp
  have heq : Relation.EqvGen.setoid R₁ = Relation.EqvGen.setoid R₂ := by
    ext x y; exact h x y
  rw [heq]

lemma numComp_le_of_subrel {α : Type*} [Fintype α] {R₁ R₂ : α → α → Prop}
    (h : ∀ x y, R₁ x y → Relation.EqvGen R₂ x y) :
    numComp R₂ ≤ numComp R₁ := by
  classical
  unfold numComp
  have hlift : ∀ x y, Relation.EqvGen R₁ x y → Relation.EqvGen R₂ x y := by
    intro x y hxy
    induction hxy with
    | rel a b hab => exact h a b hab
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let f : Quotient (Relation.EqvGen.setoid R₁) → Quotient (Relation.EqvGen.setoid R₂) :=
    Quotient.lift (fun x => Quotient.mk _ x) (fun a b hab => Quotient.sound (hlift a b hab))
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ x, rfl⟩
  exact Fintype.card_le_of_surjective f hsurj

def addEdge {α : Type*} (R : α → α → Prop) (u v : α) (x y : α) : Prop :=
  R x y ∨ (x = u ∧ y = v)

lemma numComp_addEdge_of_rel {α : Type*} [Fintype α] (R : α → α → Prop) {u v : α}
    (h : Relation.EqvGen R u v) :
    numComp (addEdge R u v) = numComp R := by
  apply numComp_eq_of_eqvGen_iff
  intro x y
  constructor
  · intro hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with hab | ⟨rfl, rfl⟩
      · exact Relation.EqvGen.rel a b hab
      · exact h
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro hxy
    induction hxy with
    | rel a b hab => exact Relation.EqvGen.rel a b (Or.inl hab)
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma numComp_addEdge_of_not_rel {α : Type*} [Fintype α] (R : α → α → Prop) {u v : α}
    (h : ¬ Relation.EqvGen R u v) :
    numComp (addEdge R u v) + 1 = numComp R := by
  classical
  unfold numComp
  let Q₁ := Quotient (Relation.EqvGen.setoid R)
  let Q₂ := Quotient (Relation.EqvGen.setoid (addEdge R u v))
  let qU : Q₁ := Quotient.mk _ u
  let qV : Q₁ := Quotient.mk _ v
  have hUV : qU ≠ qV := fun heq => h (Quotient.exact heq)
  let f : Q₁ → Q₂ := Quotient.lift (fun x => Quotient.mk _ x)
    (fun a b hab => Quotient.sound (by
      induction hab with
      | rel x y hxy => exact Relation.EqvGen.rel x y (Or.inl hxy)
      | refl x => exact Relation.EqvGen.refl x
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2))
  have hf_eq : f qU = f qV := Quotient.sound (Relation.EqvGen.rel u v (Or.inr ⟨rfl, rfl⟩))
  -- Exact characterization of EqvGen (addEdge R u v)
  have hchar : ∀ x y : α, Relation.EqvGen (addEdge R u v) x y ↔
      Relation.EqvGen R x y ∨
        (Relation.EqvGen R x u ∧ Relation.EqvGen R v y) ∨
        (Relation.EqvGen R x v ∧ Relation.EqvGen R u y) := by
    intro x y
    constructor
    · intro hxy
      induction hxy with
      | rel a b hab =>
        rcases hab with hab | ⟨rfl, rfl⟩
        · exact Or.inl (Relation.EqvGen.rel a b hab)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
      | refl a => exact Or.inl (Relation.EqvGen.refl a)
      | symm a b _ ih =>
        rcases ih with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h0)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with k0 | ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h0 k0)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h0 k1, k2⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h0 k1, k2⟩)
        · exact Or.inr (Or.inl ⟨h1, Relation.EqvGen.trans _ _ _ h2 k0⟩)
        · exact Or.inr (Or.inl ⟨h1, k2⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 k2)
        · exact Or.inr (Or.inr ⟨h1, Relation.EqvGen.trans _ _ _ h2 k0⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 k2)
        · exact Or.inr (Or.inr ⟨h1, k2⟩)
    · rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Quotient.exact (congrArg f (Quotient.sound h0 : Quotient.mk _ x = Quotient.mk _ y))
      · have hx : f (Quotient.mk _ x) = f qU := congrArg f (Quotient.sound h1)
        have hy : f qV = f (Quotient.mk _ y) := congrArg f (Quotient.sound h2)
        exact Quotient.exact (hx.trans (hf_eq.trans hy))
      · have hx : f (Quotient.mk _ x) = f qV := congrArg f (Quotient.sound h1)
        have hy : f qU = f (Quotient.mk _ y) := congrArg f (Quotient.sound h2)
        exact Quotient.exact (hx.trans (hf_eq.symm.trans hy))
  -- Build a bijection between {q : Q₁ // q ≠ qV} and Q₂
  have hbij : Function.Bijective (fun q : {q : Q₁ // q ≠ qV} => f q.1) := by
    constructor
    · rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q2
      have hxy := (hchar x y).mp (Quotient.exact heq)
      apply Subtype.ext
      rcases hxy with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Quotient.sound h0
      · exfalso; exact hq2 (Quotient.sound (Relation.EqvGen.symm _ _ h2))
      · exfalso; exact hq1 (Quotient.sound h1)
    · intro q2
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q2
      by_cases hx : (Quotient.mk _ x : Q₁) = qV
      · refine ⟨⟨qU, hUV⟩, ?_⟩
        change f qU = f (Quotient.mk _ x)
        rw [hx, hf_eq]
      · exact ⟨⟨Quotient.mk _ x, hx⟩, rfl⟩
  have hcard : Fintype.card {q : Q₁ // q ≠ qV} = Fintype.card Q₂ :=
    Fintype.card_of_bijective hbij
  have hsub : Fintype.card {q : Q₁ // q ≠ qV} + 1 = Fintype.card Q₁ := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 1 ≤ Fintype.card Q₁ := Fintype.card_pos_iff.mpr ⟨qV⟩
    omega
  change Fintype.card Q₂ + 1 = Fintype.card Q₁
  rw [← hcard]; exact hsub

lemma numComp_addEdge_le (R : α → α → Prop) [Fintype α] (u v : α) :
    numComp R ≤ numComp (addEdge R u v) + 1 := by
  by_cases h : Relation.EqvGen R u v
  · rw [numComp_addEdge_of_rel R h]; omega
  · rw [numComp_addEdge_of_not_rel R h]

-- Involution parity lemma: every (f, g)-closed set has an even number of g-fixed points
-- whenever f is a fixed-point-free involution and g is an involution!

lemma card_mod_two_eq_fix_mod_two {β : Type*} [DecidableEq β]
    (h : β → β) (hh : ∀ x, h (h x) = x) :
    ∀ (n : ℕ) (S : Finset β), S.card ≤ n → (∀ x ∈ S, h x ∈ S) →
      S.card % 2 = (S.filter (fun x => h x = x)).card % 2
  | 0, S, hcard, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hS; simp
  | n + 1, S, hcard, hcl => by
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      by_cases hfix : h x = x
      · let S' := S.erase x
        have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one hx
        have hS'cl : ∀ y ∈ S', h y ∈ S' := by
          intro y hy
          rw [Finset.mem_erase] at hy ⊢
          refine ⟨?_, hcl y hy.2⟩
          intro hhy; apply hy.1; have := congrArg h hhy; rw [hh, hfix] at this; exact this
        have hfil : (S.filter (fun y => h y = y)) = insert x (S'.filter (fun y => h y = y)) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_insert, S', Finset.mem_erase]
          constructor
          · intro ⟨hyS, hhy⟩
            by_cases hyx : y = x
            · exact Or.inl hyx
            · exact Or.inr ⟨⟨hyx, hyS⟩, hhy⟩
          · rintro (rfl | ⟨⟨_, hyS⟩, hhy⟩)
            · exact ⟨hx, hfix⟩
            · exact ⟨hyS, hhy⟩
        have hnotmem : x ∉ S'.filter (fun y => h y = y) := by simp [S']
        have ih := card_mod_two_eq_fix_mod_two h hh n S' (by omega) hS'cl
        rw [hfil, Finset.card_insert_of_notMem hnotmem, ← hS'card]
        omega
      · let S' := (S.erase x).erase (h x)
        have hhx : h x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfix, hcl x hx⟩
        have hS'card : S'.card + 2 = S.card := by
          have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hhx
          have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
          omega
        have hS'cl : ∀ y ∈ S', h y ∈ S' := by
          intro y hy
          rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
          refine ⟨?_, ?_, hcl y hy.2.2⟩
          · intro hhy; apply hy.2.1; have := congrArg h hhy; simpa [hh] using this
          · intro hhy; apply hy.1; have := congrArg h hhy; simpa [hh] using this
        have hfil : S.filter (fun y => h y = y) = S'.filter (fun y => h y = y) := by
          ext y; simp only [Finset.mem_filter, S', Finset.mem_erase]
          constructor
          · intro ⟨hyS, hhy⟩
            refine ⟨⟨?_, ?_, hyS⟩, hhy⟩
            · intro h1; subst h1; apply hfix; rw [hh] at hhy; exact hhy.symm
            · intro h1; subst h1; exact hfix hhy
          · intro ⟨⟨_, _, hyS⟩, hhy⟩; exact ⟨hyS, hhy⟩
        have ih := card_mod_two_eq_fix_mod_two h hh n S' (by omega) hS'cl
        rw [hfil, ← hS'card]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma even_fix_of_two_involutions {β : Type*} [Fintype β] [DecidableEq β]
    (f g : β → β) (hf : ∀ x, f (f x) = x) (hf_ne : ∀ x, f x ≠ x) (hg : ∀ x, g (g x) = x)
    (S : Finset β) (hSf : ∀ x ∈ S, f x ∈ S) (hSg : ∀ x ∈ S, g x ∈ S) :
    (S.filter (fun x => g x = x)).card % 2 = 0 := by
  have h1 := card_mod_two_eq_fix_mod_two f hf S.card S (le_refl _) hSf
  have h2 := card_mod_two_eq_fix_mod_two g hg S.card S (le_refl _) hSg
  have hempty : S.filter (fun x => f x = x) = ∅ := by
    ext x; simp [hf_ne x]
  rw [hempty, Finset.card_empty] at h1
  omega

end KauffmanUpperBound
section HalfPortGraph

-- Half-port graph for any Morse tangle ending at 0 strands (`MorseTangle a 0`).
-- Every port `q : Port t` has two halves: `(q, false)` (entering from above) and
-- `(q, true)` (exiting below). `vertInv (q, b) = (q, !b)` is ALWAYS a fixed-point-free involution.

abbrev Port : ∀ {a b : ℕ}, MorseTangle a b → Type
  | a, _, .nil _ => Fin a
  | a, _, .cons _ rest => Fin a ⊕ Port rest

instance instFintypePort : ∀ {a b : ℕ} (t : MorseTangle a b), Fintype (Port t)
  | a, _, .nil _ => inferInstanceAs (Fintype (Fin a))
  | a, _, .cons _ rest =>
    letI := instFintypePort rest
    inferInstanceAs (Fintype (Fin a ⊕ Port rest))

instance instDecidableEqPort : ∀ {a b : ℕ} (t : MorseTangle a b), DecidableEq (Port t)
  | a, _, .nil _ => inferInstanceAs (DecidableEq (Fin a))
  | a, _, .cons _ rest =>
    letI := instDecidableEqPort rest
    inferInstanceAs (DecidableEq (Fin a ⊕ Port rest))

def topPort : ∀ {a b : ℕ} (t : MorseTangle a b), Fin a → Port t
  | _, _, .nil _ => id
  | _, _, .cons _ _ => Sum.inl

def splitTop : ∀ {a b : ℕ} (t : MorseTangle a b), Port t × Bool → Fin a ⊕ (Port t × Bool)
  | _, _, .nil _ => fun u => if u.2 then Sum.inr u else Sum.inl u.1
  | _, _, .cons _ _ => fun
    | (Sum.inl x, false) => Sum.inl x
    | u => Sum.inr u

lemma splitTop_topPort_false {a b : ℕ} (t : MorseTangle a b) (x : Fin a) :
    splitTop t (topPort t x, false) = Sum.inl x := by
  cases t <;> rfl

lemma splitTop_eq_inl_iff {a b : ℕ} (t : MorseTangle a b) (u : Port t × Bool) (x : Fin a) :
    splitTop t u = Sum.inl x ↔ u = (topPort t x, false) := by
  cases t with
  | nil _ => rcases u with ⟨y, c⟩; cases c <;> simp [splitTop, topPort]
  | cons _ _ => rcases u with ⟨q, c⟩; cases q <;> cases c <;> simp [splitTop, topPort]

lemma splitTop_eq_inr_iff {a b : ℕ} (t : MorseTangle a b) (u v : Port t × Bool) :
    splitTop t u = Sum.inr v ↔ v = u ∧ ∀ x : Fin a, u ≠ (topPort t x, false) := by
  cases t with
  | nil _ => rcases u with ⟨y, c⟩; cases c <;> simp [splitTop, topPort, eq_comm]
  | cons _ _ => rcases u with ⟨q, c⟩; cases q <;> cases c <;> simp [splitTop, topPort, eq_comm]

def vertInv {α : Type*} : α × Bool → α × Bool
  | (q, b) => (q, !b)

lemma vertInv_invol {α : Type*} (u : α × Bool) : vertInv (vertInv u) = u := by
  cases u with | mk q b => cases b <;> rfl

lemma vertInv_ne {α : Type*} (u : α × Bool) : vertInv u ≠ u := by
  cases u with | mk q b => cases b <;> simp [vertInv]

-- Crossing index type and smoothing mode

inductive CrossMode : Type
  | id | cc | swap | del
  deriving DecidableEq

abbrev sliceCrossingIdx : ∀ {a b : ℕ}, Slice a b → Type → Type
  | _, _, .cup _ _ _, R => R
  | _, _, .cap _ _ _, R => R
  | _, _, .cross _ _ _ _, R => Unit ⊕ R

abbrev CrossingIdx : ∀ {a b : ℕ}, MorseTangle a b → Type
  | _, _, .nil _ => Empty
  | _, _, .cons s rest => sliceCrossingIdx s (CrossingIdx rest)

abbrev instFintypeSliceCrossingIdx :
    ∀ {a b : ℕ} (s : Slice a b) {R : Type} [Fintype R],
    Fintype (sliceCrossingIdx s R)
  | _, _, .cup _ _ _, _, hR => hR
  | _, _, .cap _ _ _, _, hR => hR
  | _, _, .cross _ _ _ _, _, _ => inferInstanceAs (Fintype (Unit ⊕ _))

instance instFintypeCrossingIdx : ∀ {a b : ℕ} (t : MorseTangle a b), Fintype (CrossingIdx t)
  | _, _, .nil _ => inferInstanceAs (Fintype Empty)
  | _, _, .cons s rest =>
    letI := instFintypeCrossingIdx rest
    instFintypeSliceCrossingIdx s

abbrev instDecidableEqSliceCrossingIdx :
    ∀ {a b : ℕ} (s : Slice a b) {R : Type} [DecidableEq R],
    DecidableEq (sliceCrossingIdx s R)
  | _, _, .cup _ _ _, _, hR => hR
  | _, _, .cap _ _ _, _, hR => hR
  | _, _, .cross _ _ _ _, _, _ => inferInstanceAs (DecidableEq (Unit ⊕ _))

instance instDecidableEqCrossingIdx : ∀ {a b : ℕ} (t : MorseTangle a b), DecidableEq (CrossingIdx t)
  | _, _, .nil _ => inferInstanceAs (DecidableEq Empty)
  | _, _, .cons s rest =>
    letI := instDecidableEqCrossingIdx rest
    instDecidableEqSliceCrossingIdx s

lemma card_crossingIdx {a b : ℕ} (t : MorseTangle a b) :
    Fintype.card (CrossingIdx t) = crossingCount t := by
  induction t with
  | nil _ => rfl
  | cons s rest ih =>
    cases s with
    | cup _ _ _ =>
      change Fintype.card (CrossingIdx rest) = 0 + crossingCount rest
      rw [zero_add, ih]
    | cap _ _ _ =>
      change Fintype.card (CrossingIdx rest) = 0 + crossingCount rest
      rw [zero_add, ih]
    | cross _ _ _ _ =>
      let _ := instFintypeCrossingIdx rest
      change Fintype.card (Unit ⊕ CrossingIdx rest) = 1 + crossingCount rest
      rw [Fintype.card_sum, Fintype.card_unit, ih]

-- Local involution of a single slice on `Fin a ⊕ Fin b`

def swapFin {k : ℕ} (i : ℕ) (hi : i + 2 ≤ k) (x : Fin k) : Fin k :=
  if x.val = i then ⟨i + 1, by omega⟩
  else if x.val = i + 1 then ⟨i, by omega⟩
  else x

lemma swapFin_invol {k : ℕ} (i : ℕ) (hi : i + 2 ≤ k) (x : Fin k) :
    swapFin i hi (swapFin i hi x) = x := by
  apply Fin.ext
  unfold swapFin
  split_ifs <;> simp_all

lemma shiftUp2_lt_add_two {k i x : ℕ} (_hi : i ≤ k) (hx : x < k) : shiftUp2 i x < k + 2 := by
  unfold shiftUp2; split_ifs <;> omega

lemma shiftDown2_lt_of_ne {k i y : ℕ} (hi : i ≤ k) (hy : y < k + 2) (h0 : y ≠ i) (h1 : y ≠ i + 1) :
    shiftDown2 i y < k := by
  unfold shiftDown2; split_ifs <;> omega

def sliceAct : ∀ {a b : ℕ}, Slice a b → CrossMode → (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b)
  | _, _, .cup k i hi, _, Sum.inl x =>
    Sum.inr ⟨shiftUp2 i x.val, shiftUp2_lt_add_two hi x.isLt⟩
  | _, _, .cup k i hi, _, Sum.inr y =>
    if h0 : y.val = i then Sum.inr ⟨i + 1, by omega⟩
    else if h1 : y.val = i + 1 then Sum.inr ⟨i, by omega⟩
    else Sum.inl ⟨shiftDown2 i y.val, shiftDown2_lt_of_ne hi y.isLt h0 h1⟩
  | _, _, .cap k i hi, _, Sum.inl x =>
    if h0 : x.val = i then Sum.inl ⟨i + 1, by omega⟩
    else if h1 : x.val = i + 1 then Sum.inl ⟨i, by omega⟩
    else Sum.inr ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩
  | _, _, .cap k i hi, _, Sum.inr y =>
    Sum.inl ⟨shiftUp2 i y.val, shiftUp2_lt_add_two hi y.isLt⟩
  | _, _, .cross _ _ _ _, .id, Sum.inl x => Sum.inr x
  | _, _, .cross _ _ _ _, .id, Sum.inr y => Sum.inl y
  | _, _, .cross _ _ i hi, .swap, Sum.inl x => Sum.inr (swapFin i hi x)
  | _, _, .cross _ _ i hi, .swap, Sum.inr y => Sum.inl (swapFin i hi y)
  | _, _, .cross _ _ i hi, .cc, Sum.inl x =>
    if x.val = i then Sum.inl ⟨i + 1, by omega⟩
    else if x.val = i + 1 then Sum.inl ⟨i, by omega⟩
    else Sum.inr x
  | _, _, .cross _ _ i hi, .cc, Sum.inr y =>
    if y.val = i then Sum.inr ⟨i + 1, by omega⟩
    else if y.val = i + 1 then Sum.inr ⟨i, by omega⟩
    else Sum.inl y
  | _, _, .cross _ _ i hi, .del, Sum.inl x =>
    if x.val = i ∨ x.val = i + 1 then Sum.inl x else Sum.inr x
  | _, _, .cross _ _ i hi, .del, Sum.inr y =>
    if y.val = i ∨ y.val = i + 1 then Sum.inr y else Sum.inl y

lemma sliceAct_invol {a b : ℕ} (s : Slice a b) (m : CrossMode) (u : Fin a ⊕ Fin b) :
    sliceAct s m (sliceAct s m u) = u := by
  cases s with
  | cup k i hi =>
    cases u with
    | inl x =>
      simp only [sliceAct, shiftUp2_ne_i, shiftUp2_ne_i1, ↓reduceDIte, shiftDown2_shiftUp2,
        Fin.eta]
    | inr y =>
      simp only [sliceAct]
      split_ifs with h0 h1
      · simp
        apply Fin.ext; exact h0.symm
      · simp
        apply Fin.ext; exact h1.symm
      · simp only [Sum.inr.injEq]
        apply Fin.ext
        exact shiftUp2_shiftDown2 i y.val h0 h1
  | cap k i hi =>
    cases u with
    | inl x =>
      simp only [sliceAct]
      split_ifs with h0 h1
      · simp
        apply Fin.ext; exact h0.symm
      · simp
        apply Fin.ext; exact h1.symm
      · simp only [Sum.inl.injEq]
        apply Fin.ext
        exact shiftUp2_shiftDown2 i x.val h0 h1
    | inr y =>
      simp only [sliceAct, shiftUp2_ne_i, shiftUp2_ne_i1, ↓reduceDIte, shiftDown2_shiftUp2,
        Fin.eta]
  | cross pos k i hi =>
    cases m with
    | id => cases u <;> rfl
    | swap => cases u <;> simp [sliceAct, swapFin_invol]
    | cc =>
      cases u with
      | inl x =>
        simp only [sliceAct]
        split_ifs with h0 h1
        · simp; apply Fin.ext; exact h0.symm
        · simp; apply Fin.ext; exact h1.symm
        · simp [h0, h1]
      | inr y =>
        simp only [sliceAct]
        split_ifs with h0 h1
        · simp; apply Fin.ext; exact h0.symm
        · simp; apply Fin.ext; exact h1.symm
        · simp [h0, h1]
    | del =>
      cases u with
      | inl x => simp only [sliceAct]; split_ifs with h <;> simp [h]
      | inr y => simp only [sliceAct]; split_ifs with h <;> simp [h]

lemma sliceAct_ne_of_ne_del {a b : ℕ} (s : Slice a b) (m : CrossMode) (hm : m ≠ .del)
    (u : Fin a ⊕ Fin b) : sliceAct s m u ≠ u := by
  cases s with
  | cup k i hi =>
    cases u with
    | inl x => simp [sliceAct]
    | inr y =>
      simp only [sliceAct]
      split_ifs with h0 h1
      · intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
      · simp
  | cap k i hi =>
    cases u with
    | inl x =>
      simp only [sliceAct]
      split_ifs with h0 h1
      · intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
      · simp
    | inr y => simp [sliceAct]
  | cross pos k i hi =>
    cases m with
    | del => exact absurd rfl hm
    | id => cases u <;> simp [sliceAct]
    | swap => cases u <;> simp [sliceAct]
    | cc =>
      cases u with
      | inl x =>
        simp only [sliceAct]
        split_ifs with h0 h1
        · intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
        · simp
      | inr y =>
        simp only [sliceAct]
        split_ifs with h0 h1
        · intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
        · simp

lemma sliceAct_del_fix_iff {pos : Bool} {k i : ℕ} (hi : i + 2 ≤ k) (u : Fin k ⊕ Fin k) :
    sliceAct (.cross pos k i hi) .del u = u ↔
      u = Sum.inl ⟨i, by omega⟩ ∨ u = Sum.inl ⟨i + 1, by omega⟩ ∨
      u = Sum.inr ⟨i, by omega⟩ ∨ u = Sum.inr ⟨i + 1, by omega⟩ := by
  cases u with
  | inl x =>
    simp only [sliceAct, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, or_false]
    split_ifs with h <;> simp [h]
  | inr y =>
    simp only [sliceAct, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq, false_or]
    split_ifs with h <;> simp [h]

-- Embedding a slice's incident half-ports into `Port (.cons s rest) × Bool`

def sliceEmb {a b c : ℕ} (s : Slice a b) (rest : MorseTangle b c) :
    Fin a ⊕ Fin b → Port (.cons s rest) × Bool
  | Sum.inl x => (Sum.inl x, true)
  | Sum.inr y => (Sum.inr (topPort rest y), false)

def headMode : ∀ {a b c : ℕ} (s : Slice a b) (rest : MorseTangle b c),
    (CrossingIdx (.cons s rest) → CrossMode) → CrossMode
  | _, _, _, .cup _ _ _, _, _ => .id
  | _, _, _, .cap _ _ _, _, _ => .id
  | _, _, _, .cross _ _ _ _, _, M => M (Sum.inl ())

def tailMode : ∀ {a b c : ℕ} (s : Slice a b) (rest : MorseTangle b c),
    (CrossingIdx (.cons s rest) → CrossMode) → (CrossingIdx rest → CrossMode)
  | _, _, _, .cup _ _ _, _, M => M
  | _, _, _, .cap _ _ _, _, M => M
  | _, _, _, .cross _ _ _ _, _, M => fun c => M (Sum.inr c)

-- Internal slice involution (fixes `(topPort t x, false)`)

def internalInv : ∀ {a b : ℕ} (t : MorseTangle a b),
    (CrossingIdx t → CrossMode) → Port t × Bool → Port t × Bool
  | _, _, .nil _ => fun _ u => u
  | _, _, .cons s rest => fun M => fun
    | (Sum.inl x, false) => (Sum.inl x, false)
    | (Sum.inl x, true) => sliceEmb s rest (sliceAct s (headMode s rest M) (Sum.inl x))
    | (Sum.inr r, c) =>
      match splitTop rest (r, c) with
      | Sum.inl y => sliceEmb s rest (sliceAct s (headMode s rest M) (Sum.inr y))
      | Sum.inr u =>
        let v := internalInv rest (tailMode s rest M) u
        (Sum.inr v.1, v.2)

lemma internalInv_topPort_false {a b : ℕ} (t : MorseTangle a b)
    (M : CrossingIdx t → CrossMode) (x : Fin a) :
    internalInv t M (topPort t x, false) = (topPort t x, false) := by
  cases t <;> rfl

lemma internalInv_sliceEmb {a b c : ℕ} (s : Slice a b) (rest : MorseTangle b c)
    (M : CrossingIdx (.cons s rest) → CrossMode) (w : Fin a ⊕ Fin b) :
    internalInv (.cons s rest) M (sliceEmb s rest w) =
      sliceEmb s rest (sliceAct s (headMode s rest M) w) := by
  cases w with
  | inl x => rfl
  | inr y =>
    simp only [sliceEmb, internalInv, splitTop_topPort_false]

lemma internalInv_cons_inr_top {a b d : ℕ} {s : Slice a b} {rest : MorseTangle b d}
    (M : CrossingIdx (.cons s rest) → CrossMode) (r : Port rest) (c : Bool) (y : Fin b)
    (hs : splitTop rest (r, c) = Sum.inl y) :
    internalInv (.cons s rest) M (Sum.inr r, c) =
      sliceEmb s rest (sliceAct s (headMode s rest M) (Sum.inr y)) := by
  simp only [internalInv, hs]

lemma internalInv_cons_inr_int {a b d : ℕ} {s : Slice a b} {rest : MorseTangle b d}
    (M : CrossingIdx (.cons s rest) → CrossMode) (r : Port rest) (c : Bool) (v : Port rest × Bool)
    (hs : splitTop rest (r, c) = Sum.inr v) :
    internalInv (.cons s rest) M (Sum.inr r, c) =
      (Sum.inr (internalInv rest (tailMode s rest M) v).1,
       (internalInv rest (tailMode s rest M) v).2) := by
  simp only [internalInv, hs]

lemma internalInv_invol {a b : ℕ} (t : MorseTangle a b) (M : CrossingIdx t → CrossMode)
    (u : Port t × Bool) : internalInv t M (internalInv t M u) = u := by
  induction t with
  | nil _ => rfl
  | cons s rest ih =>
    rcases u with ⟨q, c⟩
    cases q with
    | inl x =>
      cases c with
      | false => rfl
      | true =>
        change internalInv (.cons s rest) M
            (internalInv (.cons s rest) M (sliceEmb s rest (Sum.inl x))) =
          sliceEmb s rest (Sum.inl x)
        rw [internalInv_sliceEmb, internalInv_sliceEmb, sliceAct_invol]
    | inr r =>
      cases h : splitTop rest (r, c) with
      | inl y =>
        rw [internalInv_cons_inr_top M r c y h, internalInv_sliceEmb, sliceAct_invol]
        have hrc := Prod.mk.inj ((splitTop_eq_inl_iff rest (r, c) y).mp h)
        exact Prod.ext (congrArg Sum.inr hrc.1.symm) hrc.2.symm
      | inr w =>
        have hw := (splitTop_eq_inr_iff rest (r, c) w).mp h
        have hne : ∀ y : Fin _, internalInv rest (tailMode s rest M) w ≠ (topPort rest y,
          false) := by
          intro y heq
          have := congrArg (internalInv rest (tailMode s rest M)) heq
          rw [ih (tailMode s rest M) w, internalInv_topPort_false] at this
          exact hw.2 y (hw.1 ▸ this)
        have hsp : splitTop rest (internalInv rest (tailMode s rest M) w) =
            Sum.inr (internalInv rest (tailMode s rest M) w) :=
          (splitTop_eq_inr_iff rest _ _).mpr ⟨rfl, hne⟩
        rw [internalInv_cons_inr_int M r c w h,
          internalInv_cons_inr_int M _ _ _ hsp, ih (tailMode s rest M) w, hw.1]

-- Full horizontal involution `horizInv t p M` combining top pairing `p` with `internalInv t M`

def horizInv {a b : ℕ} (t : MorseTangle a b) (p : Pairing a) (M : CrossingIdx t → CrossMode)
    (u : Port t × Bool) : Port t × Bool :=
  match splitTop t u with
  | Sum.inl x => (topPort t ⟨p.fn x.val, p.lt x.val x.isLt⟩, false)
  | Sum.inr v => internalInv t M v

lemma horizInv_topPort_false {a b : ℕ} (t : MorseTangle a b) (p : Pairing a)
    (M : CrossingIdx t → CrossMode) (x : Fin a) :
    horizInv t p M (topPort t x, false) = (topPort t ⟨p.fn x.val, p.lt x.val x.isLt⟩, false) := by
  simp [horizInv, splitTop_topPort_false]

lemma horizInv_of_not_top {a b : ℕ} (t : MorseTangle a b) (p : Pairing a)
    (M : CrossingIdx t → CrossMode) {u : Port t × Bool}
    (hu : ∀ x : Fin a, u ≠ (topPort t x, false)) :
    horizInv t p M u = internalInv t M u := by
  unfold horizInv
  rw [(splitTop_eq_inr_iff t u u).mpr ⟨rfl, hu⟩]

lemma horizInv_invol {a b : ℕ} (t : MorseTangle a b) (p : Pairing a)
    (M : CrossingIdx t → CrossMode) (u : Port t × Bool) :
    horizInv t p M (horizInv t p M u) = u := by
  unfold horizInv
  cases h : splitTop t u with
  | inl x =>
    dsimp only
    rw [splitTop_topPort_false]
    dsimp only
    have hu := (splitTop_eq_inl_iff t u x).mp h
    rw [hu]
    congr 1; congr 1; apply Fin.ext; exact p.invol x.val x.isLt
  | inr v =>
    dsimp only
    have hv := (splitTop_eq_inr_iff t u v).mp h
    have hne : ∀ x : Fin a, internalInv t M v ≠ (topPort t x, false) := by
      intro x heq
      have := congrArg (internalInv t M) heq
      rw [internalInv_invol, internalInv_topPort_false] at this
      exact hv.2 x (hv.1 ▸ this)
    rw [(splitTop_eq_inr_iff t _ _).mpr ⟨rfl, hne⟩]
    dsimp only
    rw [internalInv_invol, hv.1]

lemma horizInv_cons_inl_false {a b d : ℕ} {s : Slice a b} {rest : MorseTangle b d}
    (p : Pairing a) (M : CrossingIdx (.cons s rest) → CrossMode) (x : Fin a) :
    horizInv (.cons s rest) p M (Sum.inl x, false) =
      (Sum.inl ⟨p.fn x.val, p.lt x.val x.isLt⟩, false) := rfl

lemma horizInv_cons_inl_true {a b d : ℕ} {s : Slice a b} {rest : MorseTangle b d}
    (p : Pairing a) (M : CrossingIdx (.cons s rest) → CrossMode) (x : Fin a) :
    horizInv (.cons s rest) p M (Sum.inl x, true) =
      sliceEmb s rest (sliceAct s (headMode s rest M) (Sum.inl x)) := rfl

lemma horizInv_cons_inr_top {a b d : ℕ} {s : Slice a b} {rest : MorseTangle b d}
    (p : Pairing a) (M : CrossingIdx (.cons s rest) → CrossMode)
    (r : Port rest) (c : Bool) (y : Fin b) (hs : splitTop rest (r, c) = Sum.inl y) :
    horizInv (.cons s rest) p M (Sum.inr r, c) =
      sliceEmb s rest (sliceAct s (headMode s rest M) (Sum.inr y)) :=
  internalInv_cons_inr_top M r c y hs

lemma horizInv_cons_inr_topPort {a b d : ℕ} {s : Slice a b} {rest : MorseTangle b d}
    (p : Pairing a) (M : CrossingIdx (.cons s rest) → CrossMode) (y : Fin b) :
    horizInv (.cons s rest) p M (Sum.inr (topPort rest y), false) =
      sliceEmb s rest (sliceAct s (headMode s rest M) (Sum.inr y)) :=
  horizInv_cons_inr_top p M _ _ y (splitTop_topPort_false rest y)

lemma horizInv_cons_inr_int {a b d : ℕ} {s : Slice a b} {rest : MorseTangle b d}
    (p : Pairing a) (M : CrossingIdx (.cons s rest) → CrossMode)
    (r : Port rest) (c : Bool) (v : Port rest × Bool) (hs : splitTop rest (r, c) = Sum.inr v) :
    horizInv (.cons s rest) p M (Sum.inr r, c) =
      (Sum.inr (internalInv rest (tailMode s rest M) v).1,
       (internalInv rest (tailMode s rest M) v).2) :=
  internalInv_cons_inr_int M r c v hs

-- The 4 half-ports of a crossing `c : CrossingIdx t`

def liftPortQuad {a b c : ℕ} {s : Slice a b} {rest : MorseTangle b c}
    (r : (Port rest × Bool) × (Port rest × Bool) × (Port rest × Bool) × (Port rest × Bool)) :
    (Port (.cons s rest) × Bool) × (Port (.cons s rest) × Bool) ×
    (Port (.cons s rest) × Bool) × (Port (.cons s rest) × Bool) :=
  ((Sum.inr r.1.1, r.1.2), (Sum.inr r.2.1.1, r.2.1.2),
    (Sum.inr r.2.2.1.1, r.2.2.1.2), (Sum.inr r.2.2.2.1, r.2.2.2.2))

def crossPortsStep : ∀ {a b d : ℕ} (s : Slice a b) (rest : MorseTangle b d),
    (CrossingIdx rest →
      (Port rest × Bool) × (Port rest × Bool) × (Port rest × Bool) × (Port rest × Bool)) →
    sliceCrossingIdx s (CrossingIdx rest) →
    (Port (.cons s rest) × Bool) × (Port (.cons s rest) × Bool) ×
    (Port (.cons s rest) × Bool) × (Port (.cons s rest) × Bool)
  | _, _, _, .cup _ _ _, _, rec => fun c => liftPortQuad (rec c)
  | _, _, _, .cap _ _ _, _, rec => fun c => liftPortQuad (rec c)
  | _, _, _, .cross _ k i hi, rest, rec => fun
    | Sum.inl () =>
      ((Sum.inl ⟨i, by omega⟩, true),
       (Sum.inl ⟨i + 1, by omega⟩, true),
       (Sum.inr (topPort rest ⟨i, by omega⟩), false),
       (Sum.inr (topPort rest ⟨i + 1, by omega⟩), false))
    | Sum.inr c => liftPortQuad (rec c)

def crossPorts : ∀ {a b : ℕ} (t : MorseTangle a b), CrossingIdx t →
    (Port t × Bool) × (Port t × Bool) × (Port t × Bool) × (Port t × Bool)
  | _, _, .nil _ => Empty.elim
  | _, _, .cons s rest => crossPortsStep s rest (crossPorts rest)

lemma topPort_inj {a b : ℕ} (t : MorseTangle a b) {x y : Fin a}
    (h : topPort t x = topPort t y) : x = y := by
  cases t with
  | nil _ => exact h
  | cons _ _ => exact Sum.inl.inj h

lemma inr_pair_inj {α β : Type*} {u v : β × Bool}
    (h : ((Sum.inr u.1 : α ⊕ β), u.2) = (Sum.inr v.1, v.2)) : u = v := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [Prod.mk.injEq, Sum.inr.injEq] at h
  exact Prod.ext h.1 h.2

lemma inr_pair_eq {α β : Type*} {u v : β × Bool} (h : u = v) :
    ((Sum.inr u.1 : α ⊕ β), u.2) = (Sum.inr v.1, v.2) := by
  cases h; rfl

lemma liftPortQuad_distinct {a b d : ℕ} {s : Slice a b} {rest : MorseTangle b d}
    (r : (Port rest × Bool) × (Port rest × Bool) × (Port rest × Bool) × (Port rest × Bool))
    (hr : r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2.1 ∧ r.1 ≠ r.2.2.2 ∧
          r.2.1 ≠ r.2.2.1 ∧ r.2.1 ≠ r.2.2.2 ∧ r.2.2.1 ≠ r.2.2.2) :
    let q := liftPortQuad (s := s) (rest := rest) r
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
    q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 :=
  ⟨fun h => hr.1 (inr_pair_inj h), fun h => hr.2.1 (inr_pair_inj h),
   fun h => hr.2.2.1 (inr_pair_inj h), fun h => hr.2.2.2.1 (inr_pair_inj h),
   fun h => hr.2.2.2.2.1 (inr_pair_inj h), fun h => hr.2.2.2.2.2 (inr_pair_inj h)⟩

lemma crossPorts_distinct {a b : ℕ} (t : MorseTangle a b) (c : CrossingIdx t) :
    let r := crossPorts t c
    r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2.1 ∧ r.1 ≠ r.2.2.2 ∧
    r.2.1 ≠ r.2.2.1 ∧ r.2.1 ≠ r.2.2.2 ∧ r.2.2.1 ≠ r.2.2.2 := by
  induction t with
  | nil _ => exact Empty.elim c
  | @cons a b d s rest ih =>
    cases s with
    | cup _ _ _ => exact liftPortQuad_distinct _ (ih c)
    | cap _ _ _ => exact liftPortQuad_distinct _ (ih c)
    | cross _ _ i hi =>
      cases c with
      | inl u =>
        cases u
        simp only [crossPorts, crossPortsStep]
        refine ⟨?_, by simp, by simp, by simp, by simp, ?_⟩
        · intro h
          have h1 : (⟨i, by omega⟩ : Fin a) = ⟨i + 1, by omega⟩ :=
            Sum.inl.inj (congrArg Prod.fst h)
          have := congrArg Fin.val h1; dsimp at this; omega
        · intro h
          have h1 : topPort rest ⟨i, by omega⟩ = topPort rest ⟨i + 1, by omega⟩ :=
            Sum.inr.inj (congrArg Prod.fst h)
          have := congrArg Fin.val (topPort_inj rest h1); dsimp at this; omega
      | inr c' => exact liftPortQuad_distinct _ (ih c')

lemma crossPorts_not_top {a b : ℕ} (t : MorseTangle a b) (c : CrossingIdx t) (x : Fin a) :
    let r := crossPorts t c
    r.1 ≠ (topPort t x, false) ∧ r.2.1 ≠ (topPort t x, false) ∧
    r.2.2.1 ≠ (topPort t x, false) ∧ r.2.2.2 ≠ (topPort t x, false) := by
  cases t with
  | nil _ => exact Empty.elim c
  | cons s rest =>
    cases s with
    | cup _ _ _ => simp [crossPorts, crossPortsStep, liftPortQuad, topPort]
    | cap _ _ _ => simp [crossPorts, crossPortsStep, liftPortQuad, topPort]
    | cross _ _ _ _ =>
      cases c with
      | inl u => cases u; simp [crossPorts, crossPortsStep, topPort]
      | inr c' => simp [crossPorts, crossPortsStep, liftPortQuad, topPort]

-- How `internalInv` behaves under updating a single crossing `c`

lemma internalInv_update_outside {a b : ℕ} (t : MorseTangle a b)
    (M : CrossingIdx t → CrossMode) (c : CrossingIdx t) (m : CrossMode) (u : Port t × Bool)
    (h1 : u ≠ (crossPorts t c).1) (h2 : u ≠ (crossPorts t c).2.1)
    (h3 : u ≠ (crossPorts t c).2.2.1) (h4 : u ≠ (crossPorts t c).2.2.2) :
    internalInv t (Function.update M c m) u = internalInv t M u := by
  induction t with
  | nil _ => exact Empty.elim c
  | @cons a b d s rest ih =>
    rcases u with ⟨q, b'⟩
    cases s with
    | cup _ i hi =>
      cases q with
      | inl x => cases b' <;> rfl
      | inr r =>
        cases hs : splitTop rest (r, b') with
        | inl y =>
          rw [internalInv_cons_inr_top _ r b' y hs, internalInv_cons_inr_top _ r b' y hs]; rfl
        | inr v =>
          have hv := (splitTop_eq_inr_iff rest (r, b') v).mp hs
          rcases hv with ⟨rfl, _⟩
          rw [internalInv_cons_inr_int _ r b' (r, b') hs,
            internalInv_cons_inr_int _ r b' (r, b') hs]
          dsimp only [tailMode]
          rw [ih M c (r, b')
            (fun h => h1 (inr_pair_eq (α := Fin a) h))
            (fun h => h2 (inr_pair_eq (α := Fin a) h))
            (fun h => h3 (inr_pair_eq (α := Fin a) h))
            (fun h => h4 (inr_pair_eq (α := Fin a) h))]
    | cap _ i hi =>
      cases q with
      | inl x => cases b' <;> rfl
      | inr r =>
        cases hs : splitTop rest (r, b') with
        | inl y =>
          rw [internalInv_cons_inr_top _ r b' y hs, internalInv_cons_inr_top _ r b' y hs]; rfl
        | inr v =>
          have hv := (splitTop_eq_inr_iff rest (r, b') v).mp hs
          rcases hv with ⟨rfl, _⟩
          rw [internalInv_cons_inr_int _ r b' (r, b') hs,
            internalInv_cons_inr_int _ r b' (r, b') hs]
          dsimp only [tailMode]
          rw [ih M c (r, b')
            (fun h => h1 (inr_pair_eq (α := Fin (b + 2)) h))
            (fun h => h2 (inr_pair_eq (α := Fin (b + 2)) h))
            (fun h => h3 (inr_pair_eq (α := Fin (b + 2)) h))
            (fun h => h4 (inr_pair_eq (α := Fin (b + 2)) h))]
    | cross pos _ i hi =>
      cases c with
      | inl unitVal =>
        cases unitVal
        cases q with
        | inl x =>
          cases b' with
          | false => rfl
          | true =>
            have hx0 : x.val ≠ i := fun h => h1 (by
              simp only [crossPorts, crossPortsStep, Prod.mk.injEq, Sum.inl.injEq, and_true]
              exact Fin.ext h)
            have hx1 : x.val ≠ i + 1 := fun h => h2 (by
              simp only [crossPorts, crossPortsStep, Prod.mk.injEq, Sum.inl.injEq, and_true]
              exact Fin.ext h)
            simp only [internalInv, headMode, Function.update_self]
            have hact : ∀ m₁ m₂ : CrossMode,
                sliceAct (.cross pos a i hi) m₁ (Sum.inl x) =
                sliceAct (.cross pos a i hi) m₂ (Sum.inl x) := by
              intro m₁ m₂
              have hsw : swapFin i hi x = x := by simp [swapFin, hx0, hx1]
              cases m₁ <;> cases m₂ <;> simp [sliceAct, hx0, hx1, hsw]
            rw [hact m (M (Sum.inl ()))]
        | inr r =>
          have htail : (fun c' : CrossingIdx rest =>
                Function.update M (Sum.inl ()) m (Sum.inr c')) =
              fun c' => M (Sum.inr c') := by
            funext c'
            exact Function.update_of_ne (show (Sum.inr c' : Unit ⊕ CrossingIdx rest) ≠ Sum.inl ()
              by simp) m M
          cases hs : splitTop rest (r, b') with
          | inr v =>
            rw [internalInv_cons_inr_int _ r b' v hs, internalInv_cons_inr_int _ r b' v hs]
            simp only [tailMode, htail]
          | inl y =>
            have hrb := (splitTop_eq_inl_iff rest (r, b') y).mp hs
            have hy0 : y.val ≠ i := fun h => h3 (by
              simp only [crossPorts, crossPortsStep]
              have hy : y = ⟨i, by omega⟩ := Fin.ext h
              rw [← hy]; exact inr_pair_eq (α := Fin a) hrb)
            have hy1 : y.val ≠ i + 1 := fun h => h4 (by
              simp only [crossPorts, crossPortsStep]
              have hy : y = ⟨i + 1, by omega⟩ := Fin.ext h
              rw [← hy]; exact inr_pair_eq (α := Fin a) hrb)
            rw [internalInv_cons_inr_top _ r b' y hs, internalInv_cons_inr_top _ r b' y hs]
            simp only [headMode, Function.update_self]
            have hact : ∀ m₁ m₂ : CrossMode,
                sliceAct (.cross pos a i hi) m₁ (Sum.inr y) =
                sliceAct (.cross pos a i hi) m₂ (Sum.inr y) := by
              intro m₁ m₂
              have hsw : swapFin i hi y = y := by simp [swapFin, hy0, hy1]
              cases m₁ <;> cases m₂ <;> simp [sliceAct, hy0, hy1, hsw]
            rw [hact m (M (Sum.inl ()))]
      | inr c' =>
        have hhead : Function.update M (Sum.inr c') m (Sum.inl ()) = M (Sum.inl ()) :=
          Function.update_of_ne (show (Sum.inl () : Unit ⊕ CrossingIdx rest) ≠ Sum.inr c' by simp)
            m M
        cases q with
        | inl x =>
          cases b' with
          | false => rfl
          | true => simp only [internalInv, headMode, hhead]
        | inr r =>
          cases hs : splitTop rest (r, b') with
          | inl y =>
            rw [internalInv_cons_inr_top _ r b' y hs, internalInv_cons_inr_top _ r b' y hs]
            simp only [headMode, hhead]
          | inr v =>
            have hv := (splitTop_eq_inr_iff rest (r, b') v).mp hs
            rcases hv with ⟨rfl, _⟩
            rw [internalInv_cons_inr_int _ r b' (r, b') hs,
              internalInv_cons_inr_int _ r b' (r, b') hs]
            dsimp only [tailMode]
            have hupd : (fun c'' : CrossingIdx rest =>
                  Function.update M (Sum.inr c') m (Sum.inr c'')) =
                Function.update (fun c'' => M (Sum.inr c'')) c' m := by
              funext c''
              by_cases h : c'' = c'
              · subst h; rw [Function.update_self, Function.update_self]
              · rw [Function.update_of_ne (show (Sum.inr c'' : Unit ⊕ CrossingIdx rest) ≠ Sum.inr c'
                  from fun he => h (Sum.inr.inj he)), Function.update_of_ne h]
            rw [hupd, ih (fun c'' => M (Sum.inr c'')) c' (r, b')
              (fun h => h1 (inr_pair_eq (α := Fin a) h))
              (fun h => h2 (inr_pair_eq (α := Fin a) h))
              (fun h => h3 (inr_pair_eq (α := Fin a) h))
              (fun h => h4 (inr_pair_eq (α := Fin a) h))]

lemma internalInv_on_crossPorts {a b : ℕ} (t : MorseTangle a b)
    (M : CrossingIdx t → CrossMode) (c : CrossingIdx t) :
    let r := crossPorts t c
    let u0 := r.1; let u1 := r.2.1; let d0 := r.2.2.1; let d1 := r.2.2.2
    match M c with
    | .id =>
      internalInv t M u0 = d0 ∧ internalInv t M d0 = u0 ∧
      internalInv t M u1 = d1 ∧ internalInv t M d1 = u1
    | .cc =>
      internalInv t M u0 = u1 ∧ internalInv t M u1 = u0 ∧
      internalInv t M d0 = d1 ∧ internalInv t M d1 = d0
    | .swap =>
      internalInv t M u0 = d1 ∧ internalInv t M d1 = u0 ∧
      internalInv t M u1 = d0 ∧ internalInv t M d0 = u1
    | .del =>
      internalInv t M u0 = u0 ∧ internalInv t M u1 = u1 ∧
      internalInv t M d0 = d0 ∧ internalInv t M d1 = d1 := by
  induction t with
  | nil _ => exact Empty.elim c
  | cons s rest ih =>
    cases s with
    | cup k i hi =>
      have hih := ih M c
      have hnt := crossPorts_not_top rest c
      have hsp1 := (splitTop_eq_inr_iff rest (crossPorts rest c).1 (crossPorts rest c).1).mpr
        ⟨rfl, fun x => (hnt x).1⟩
      have hsp2 := (splitTop_eq_inr_iff rest (crossPorts rest c).2.1 (crossPorts rest c).2.1).mpr
        ⟨rfl, fun x => (hnt x).2.1⟩
      have hsp3 :=
        (splitTop_eq_inr_iff rest (crossPorts rest c).2.2.1 (crossPorts rest c).2.2.1).mpr
        ⟨rfl, fun x => (hnt x).2.2.1⟩
      have hsp4 :=
        (splitTop_eq_inr_iff rest (crossPorts rest c).2.2.2 (crossPorts rest c).2.2.2).mpr
        ⟨rfl, fun x => (hnt x).2.2.2⟩
      cases hm : M c <;> simp only [hm] at hih ⊢ <;>
        simp only [crossPorts, crossPortsStep, liftPortQuad, internalInv, tailMode,
          hsp1, hsp2, hsp3, hsp4, hih.1, hih.2.1, hih.2.2.1, hih.2.2.2, and_self]
    | cap k i hi =>
      have hih := ih M c
      have hnt := crossPorts_not_top rest c
      have hsp1 := (splitTop_eq_inr_iff rest (crossPorts rest c).1 (crossPorts rest c).1).mpr
        ⟨rfl, fun x => (hnt x).1⟩
      have hsp2 := (splitTop_eq_inr_iff rest (crossPorts rest c).2.1 (crossPorts rest c).2.1).mpr
        ⟨rfl, fun x => (hnt x).2.1⟩
      have hsp3 :=
        (splitTop_eq_inr_iff rest (crossPorts rest c).2.2.1 (crossPorts rest c).2.2.1).mpr
        ⟨rfl, fun x => (hnt x).2.2.1⟩
      have hsp4 :=
        (splitTop_eq_inr_iff rest (crossPorts rest c).2.2.2 (crossPorts rest c).2.2.2).mpr
        ⟨rfl, fun x => (hnt x).2.2.2⟩
      cases hm : M c <;> simp only [hm] at hih ⊢ <;>
        simp only [crossPorts, crossPortsStep, liftPortQuad, internalInv, tailMode,
          hsp1, hsp2, hsp3, hsp4, hih.1, hih.2.1, hih.2.2.1, hih.2.2.2, and_self]
    | cross pos k i hi =>
      cases c with
      | inl u =>
        cases u
        cases hm : M (Sum.inl ()) <;>
          simp [crossPorts, crossPortsStep, internalInv, headMode, hm, sliceEmb, sliceAct,
            splitTop_topPort_false, swapFin]
      | inr c' =>
        have hih := ih (fun c'' => M (Sum.inr c'')) c'
        have hnt := crossPorts_not_top rest c'
        have hsp1 := (splitTop_eq_inr_iff rest (crossPorts rest c').1 (crossPorts rest c').1).mpr
          ⟨rfl, fun x => (hnt x).1⟩
        have hsp2 :=
          (splitTop_eq_inr_iff rest (crossPorts rest c').2.1 (crossPorts rest c').2.1).mpr
          ⟨rfl, fun x => (hnt x).2.1⟩
        have hsp3 :=
          (splitTop_eq_inr_iff rest (crossPorts rest c').2.2.1 (crossPorts rest c').2.2.1).mpr
          ⟨rfl, fun x => (hnt x).2.2.1⟩
        have hsp4 :=
          (splitTop_eq_inr_iff rest (crossPorts rest c').2.2.2 (crossPorts rest c').2.2.2).mpr
          ⟨rfl, fun x => (hnt x).2.2.2⟩
        cases hm : M (Sum.inr c') <;> simp only [hm] at hih ⊢ <;>
          simp only [crossPorts, crossPortsStep, liftPortQuad, internalInv, tailMode,
            hsp1, hsp2, hsp3, hsp4, hih.1, hih.2.1, hih.2.2.1, hih.2.2.2, and_self]

lemma internalInv_fix_iff_single_del_aux {a b : ℕ} (t : MorseTangle a b) (hb : b = 0)
    (M : CrossingIdx t → CrossMode) (c₀ : CrossingIdx t)
    (hdel : M c₀ = .del) (hother : ∀ c, c ≠ c₀ → M c ≠ .del) (u : Port t × Bool)
    (hnt : ∀ x : Fin a, u ≠ (topPort t x, false)) :
    internalInv t M u = u ↔
      let r := crossPorts t c₀
      u = r.1 ∨ u = r.2.1 ∨ u = r.2.2.1 ∨ u = r.2.2.2 := by
  induction t with
  | nil _ => exact Empty.elim c₀
  | @cons a b d s rest ih =>
    rcases u with ⟨q, c⟩
    cases s with
    | cup _ i hi =>
      cases q with
      | inl x =>
        cases c with
        | false => exact absurd rfl (hnt x)
        | true => simp [internalInv, sliceEmb, sliceAct, crossPorts, crossPortsStep, liftPortQuad]
      | inr r =>
        simp only [crossPorts, crossPortsStep, liftPortQuad]
        cases hs : splitTop rest (r, c) with
        | inl y =>
          rw [internalInv_cons_inr_top M r c y hs]
          have hrb := (splitTop_eq_inl_iff rest (r, c) y).mp hs
          have hne : sliceAct (.cup a i hi) .id (Sum.inr y) ≠ Sum.inr y :=
            sliceAct_ne_of_ne_del (.cup a i hi) .id (by decide) (Sum.inr y)
          have hnt' := crossPorts_not_top rest c₀ y
          have h1 : ((Sum.inr r : Fin a ⊕ Port rest), c) ≠
              (Sum.inr (crossPorts rest c₀).1.1, (crossPorts rest c₀).1.2) :=
            fun h => hnt'.1 ((inr_pair_inj h).symm.trans hrb)
          have h2 : ((Sum.inr r : Fin a ⊕ Port rest), c) ≠
              (Sum.inr (crossPorts rest c₀).2.1.1, (crossPorts rest c₀).2.1.2) :=
            fun h => hnt'.2.1 ((inr_pair_inj h).symm.trans hrb)
          have h3 : ((Sum.inr r : Fin a ⊕ Port rest), c) ≠
              (Sum.inr (crossPorts rest c₀).2.2.1.1, (crossPorts rest c₀).2.2.1.2) :=
            fun h => hnt'.2.2.1 ((inr_pair_inj h).symm.trans hrb)
          have h4 : ((Sum.inr r : Fin a ⊕ Port rest), c) ≠
              (Sum.inr (crossPorts rest c₀).2.2.2.1, (crossPorts rest c₀).2.2.2.2) :=
            fun h => hnt'.2.2.2 ((inr_pair_inj h).symm.trans hrb)
          simp only [headMode, h1, h2, h3, h4, or_self, iff_false]
          intro heq; apply hne
          cases hact : sliceAct (.cup a i hi) .id (Sum.inr y) with
          | inl x' => rw [hact] at heq; simp [sliceEmb] at heq
          | inr y' =>
            rw [hact] at heq; simp only [sliceEmb, Prod.mk.injEq, Sum.inr.injEq] at heq
            exact congrArg Sum.inr (topPort_inj rest (heq.1.trans (congrArg Prod.fst hrb)))
        | inr v =>
          have hv := (splitTop_eq_inr_iff rest (r, c) v).mp hs
          rcases hv with ⟨rfl, hv2⟩
          rw [internalInv_cons_inr_int M r c (r, c) hs]
          have hih := ih hb M c₀ hdel hother (r, c) hv2
          dsimp only [tailMode]
          rw [show ((Sum.inr (internalInv rest M (r, c)).1, (internalInv rest M (r, c)).2) =
              (Sum.inr r, c)) ↔ (internalInv rest M (r, c) = (r, c)) by
            cases internalInv rest M (r, c); simp]
          rw [hih]
          simp only [Prod.mk.injEq, Sum.inr.injEq]
          cases (crossPorts rest c₀).1; cases (crossPorts rest c₀).2.1
          cases (crossPorts rest c₀).2.2.1; cases (crossPorts rest c₀).2.2.2
          simp
    | cap _ i hi =>
      cases q with
      | inl x =>
        cases c with
        | false => exact absurd rfl (hnt x)
        | true =>
          have hne := sliceAct_ne_of_ne_del (.cap b i hi) .id (by decide) (Sum.inl x)
          simp only [internalInv, headMode, crossPorts, crossPortsStep, liftPortQuad, Prod.mk.injEq,
            reduceCtorEq, false_and, or_self, iff_false]
          intro heq; apply hne
          cases hact : sliceAct (.cap b i hi) .id (Sum.inl x) with
          | inr y' => rw [hact] at heq; simp [sliceEmb] at heq
          | inl x' =>
            rw [hact] at heq; simp only [sliceEmb, Prod.mk.injEq, Sum.inl.injEq] at heq
            exact congrArg Sum.inl heq.1
      | inr r =>
        simp only [crossPorts, crossPortsStep, liftPortQuad]
        cases hs : splitTop rest (r, c) with
        | inl y =>
          rw [internalInv_cons_inr_top M r c y hs]
          have hrb := (splitTop_eq_inl_iff rest (r, c) y).mp hs
          have hnt' := crossPorts_not_top rest c₀ y
          have h1 : ((Sum.inr r : Fin (b + 2) ⊕ Port rest), c) ≠
              (Sum.inr (crossPorts rest c₀).1.1, (crossPorts rest c₀).1.2) :=
            fun h => hnt'.1 ((inr_pair_inj h).symm.trans hrb)
          have h2 : ((Sum.inr r : Fin (b + 2) ⊕ Port rest), c) ≠
              (Sum.inr (crossPorts rest c₀).2.1.1, (crossPorts rest c₀).2.1.2) :=
            fun h => hnt'.2.1 ((inr_pair_inj h).symm.trans hrb)
          have h3 : ((Sum.inr r : Fin (b + 2) ⊕ Port rest), c) ≠
              (Sum.inr (crossPorts rest c₀).2.2.1.1, (crossPorts rest c₀).2.2.1.2) :=
            fun h => hnt'.2.2.1 ((inr_pair_inj h).symm.trans hrb)
          have h4 : ((Sum.inr r : Fin (b + 2) ⊕ Port rest), c) ≠
              (Sum.inr (crossPorts rest c₀).2.2.2.1, (crossPorts rest c₀).2.2.2.2) :=
            fun h => hnt'.2.2.2 ((inr_pair_inj h).symm.trans hrb)
          simp [sliceAct, sliceEmb, h1, h2, h3, h4]
        | inr v =>
          have hv := (splitTop_eq_inr_iff rest (r, c) v).mp hs
          rcases hv with ⟨rfl, hv2⟩
          rw [internalInv_cons_inr_int M r c (r, c) hs]
          have hih := ih hb M c₀ hdel hother (r, c) hv2
          dsimp only [tailMode]
          rw [show ((Sum.inr (internalInv rest M (r, c)).1, (internalInv rest M (r, c)).2) =
              (Sum.inr r, c)) ↔ (internalInv rest M (r, c) = (r, c)) by
            cases internalInv rest M (r, c); simp]
          rw [hih]
          simp only [Prod.mk.injEq, Sum.inr.injEq]
          cases (crossPorts rest c₀).1; cases (crossPorts rest c₀).2.1
          cases (crossPorts rest c₀).2.2.1; cases (crossPorts rest c₀).2.2.2
          simp
    | cross pos _ i hi =>
      cases c₀ with
      | inl unitVal =>
        cases unitVal
        cases q with
        | inl x =>
          cases c with
          | false => exact absurd rfl (hnt x)
          | true =>
            simp only [internalInv, headMode, hdel, crossPorts, crossPortsStep, sliceAct, sliceEmb]
            split_ifs with h <;> simp [h, Fin.ext_iff]
        | inr r =>
          simp only [crossPorts, crossPortsStep]
          cases hs : splitTop rest (r, c) with
          | inl y =>
            rw [internalInv_cons_inr_top M r c y hs]
            have hrb := (splitTop_eq_inl_iff rest (r, c) y).mp hs
            simp only [headMode, hdel, sliceAct, sliceEmb]
            split_ifs with h
            · have heq : ((Sum.inr (topPort rest y) : Fin a ⊕ Port rest), false) = (Sum.inr r, c) :=
                inr_pair_eq hrb.symm
              simp only [heq, true_iff]
              rcases h with h0 | h1
              · right; right; left
                have hy : y = ⟨i, by omega⟩ := Fin.ext h0
                rw [← hy]; exact heq.symm
              · right; right; right
                have hy : y = ⟨i + 1, by omega⟩ := Fin.ext h1
                rw [← hy]; exact heq.symm
            · simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_iff, not_or]
              refine ⟨by simp, by simp, ?_, ?_⟩
              · intro heq; apply h; left
                have htp : topPort rest y = topPort rest ⟨i, by omega⟩ :=
                  (congrArg Prod.fst hrb).symm.trans (Sum.inr.inj heq.1)
                exact congrArg Fin.val (topPort_inj rest htp)
              · intro heq; apply h; right
                have htp : topPort rest y = topPort rest ⟨i + 1, by omega⟩ :=
                  (congrArg Prod.fst hrb).symm.trans (Sum.inr.inj heq.1)
                exact congrArg Fin.val (topPort_inj rest htp)
          | inr v =>
            have hv := (splitTop_eq_inr_iff rest (r, c) v).mp hs
            rcases hv with ⟨rfl, hv2⟩
            rw [internalInv_cons_inr_int M r c (r, c) hs]
            have hno : ∀ {a' b' : ℕ} (t' : MorseTangle a' b'), b' = 0 →
                ∀ (M' : CrossingIdx t' → CrossMode),
                  (∀ c', M' c' ≠ .del) → ∀ w : Port t' × Bool,
                    (∀ x, w ≠ (topPort t' x, false)) → internalInv t' M' w ≠ w := by
              intro a' b' t'
              induction t' with
              | nil _ => intro hb' _ _ w _; subst hb'; exact Fin.elim0 w.1
              | @cons a'' b'' d'' s' rest' ih' =>
                intro hb' M' hM' w hw
                cases w with | mk p' b' =>
                cases p' with
                | inl x' =>
                  cases b' with
                  | false => exact absurd rfl (hw x')
                  | true =>
                    have hne : sliceAct s' (headMode s' rest' M') (Sum.inl x') ≠ Sum.inl x' :=
                      sliceAct_ne_of_ne_del s' _ (by
                        cases s' <;> simp [headMode]
                        · exact hM' (Sum.inl ())) (Sum.inl x')
                    simp only [internalInv]
                    intro heq; apply hne
                    cases hact : sliceAct s' (headMode s' rest' M') (Sum.inl x') with
                    | inr y' => rw [hact] at heq; simp [sliceEmb] at heq
                    | inl x'' =>
                      rw [hact] at heq; simp only [sliceEmb, Prod.mk.injEq, Sum.inl.injEq] at heq
                      exact congrArg Sum.inl heq.1
                | inr r' =>
                  cases hsp : splitTop rest' (r', b') with
                  | inl y' =>
                    rw [internalInv_cons_inr_top M' r' b' y' hsp]
                    have hr' := (splitTop_eq_inl_iff rest' (r', b') y').mp hsp
                    have hne : sliceAct s' (headMode s' rest' M') (Sum.inr y') ≠ Sum.inr y' :=
                      sliceAct_ne_of_ne_del s' _ (by
                        cases s' <;> simp [headMode]
                        · exact hM' (Sum.inl ())) (Sum.inr y')
                    intro heq; apply hne
                    cases hact : sliceAct s' (headMode s' rest' M') (Sum.inr y') with
                    | inl x'' => rw [hact] at heq; simp [sliceEmb] at heq
                    | inr y'' =>
                      rw [hact] at heq; simp only [sliceEmb, Prod.mk.injEq, Sum.inr.injEq] at heq
                      exact congrArg Sum.inr (topPort_inj rest' (heq.1.trans
                        (congrArg Prod.fst hr')))
                  | inr v' =>
                    have hv' := (splitTop_eq_inr_iff rest' (r', b') v').mp hsp
                    rcases hv' with ⟨rfl, hv'2⟩
                    rw [internalInv_cons_inr_int M' r' b' (r', b') hsp]
                    intro heq
                    have htail_ne : ∀ c', tailMode s' rest' M' c' ≠ .del := by
                      intro c'; cases s' <;> simp [tailMode]
                      · exact hM' c'
                      · exact hM' c'
                      · exact hM' (Sum.inr c')
                    apply ih' hb' (tailMode s' rest' M') htail_ne (r', b') hv'2
                    exact inr_pair_inj heq
            have hne_fix := hno rest hb (tailMode _ rest M)
              (fun c' => hother (Sum.inr c') (by simp)) (r, c) hv2
            apply iff_of_false
            · intro heq; apply hne_fix; exact inr_pair_inj heq
            · simp only [not_or]
              refine ⟨by simp, by simp, ?_, ?_⟩
              · intro heq; exact hv2 ⟨i, by omega⟩ (inr_pair_inj heq)
              · intro heq; exact hv2 ⟨i + 1, by omega⟩ (inr_pair_inj heq)
      | inr c₀' =>
        cases q with
        | inl x =>
          cases c with
          | false => exact absurd rfl (hnt x)
          | true =>
            have hne := sliceAct_ne_of_ne_del (.cross pos a i hi) (M (Sum.inl ()))
              (hother (Sum.inl ()) (by simp)) (Sum.inl x)
            simp only [internalInv, headMode, crossPorts, crossPortsStep, liftPortQuad,
              Prod.mk.injEq, reduceCtorEq, false_and, or_self, iff_false]
            intro heq; apply hne
            cases hact : sliceAct (.cross pos a i hi) (M (Sum.inl ())) (Sum.inl x) with
            | inr y' => rw [hact] at heq; simp [sliceEmb] at heq
            | inl x' =>
              rw [hact] at heq; simp only [sliceEmb, Prod.mk.injEq, Sum.inl.injEq] at heq
              exact congrArg Sum.inl heq.1
        | inr r =>
          simp only [crossPorts, crossPortsStep, liftPortQuad]
          cases hs : splitTop rest (r, c) with
          | inl y =>
            rw [internalInv_cons_inr_top M r c y hs]
            have hrb := (splitTop_eq_inl_iff rest (r, c) y).mp hs
            have hne := sliceAct_ne_of_ne_del (.cross pos a i hi) (M (Sum.inl ()))
              (hother (Sum.inl ()) (by simp)) (Sum.inr y)
            have hnt' := crossPorts_not_top rest c₀' y
            have h1 : ((Sum.inr r : Fin a ⊕ Port rest), c) ≠
                (Sum.inr (crossPorts rest c₀').1.1, (crossPorts rest c₀').1.2) :=
              fun h => hnt'.1 ((inr_pair_inj h).symm.trans hrb)
            have h2 : ((Sum.inr r : Fin a ⊕ Port rest), c) ≠
                (Sum.inr (crossPorts rest c₀').2.1.1, (crossPorts rest c₀').2.1.2) :=
              fun h => hnt'.2.1 ((inr_pair_inj h).symm.trans hrb)
            have h3 : ((Sum.inr r : Fin a ⊕ Port rest), c) ≠
                (Sum.inr (crossPorts rest c₀').2.2.1.1, (crossPorts rest c₀').2.2.1.2) :=
              fun h => hnt'.2.2.1 ((inr_pair_inj h).symm.trans hrb)
            have h4 : ((Sum.inr r : Fin a ⊕ Port rest), c) ≠
                (Sum.inr (crossPorts rest c₀').2.2.2.1, (crossPorts rest c₀').2.2.2.2) :=
              fun h => hnt'.2.2.2 ((inr_pair_inj h).symm.trans hrb)
            simp only [headMode, h1, h2, h3, h4, or_self, iff_false]
            intro heq; apply hne
            cases hact : sliceAct (.cross pos a i hi) (M (Sum.inl ())) (Sum.inr y) with
            | inl x' => rw [hact] at heq; simp [sliceEmb] at heq
            | inr y' =>
              rw [hact] at heq; simp only [sliceEmb, Prod.mk.injEq, Sum.inr.injEq] at heq
              exact congrArg Sum.inr (topPort_inj rest (heq.1.trans (congrArg Prod.fst hrb)))
          | inr v =>
            have hv := (splitTop_eq_inr_iff rest (r, c) v).mp hs
            rcases hv with ⟨rfl, hv2⟩
            rw [internalInv_cons_inr_int M r c (r, c) hs]
            dsimp only [tailMode]
            have hih := ih hb (fun c' => M (Sum.inr c')) c₀' hdel
              (fun c' hc => hother (Sum.inr c') (fun h => hc (Sum.inr.inj h))) (r, c) hv2
            rw [show ((Sum.inr (internalInv rest (fun c' => M (Sum.inr c')) (r, c)).1,
                  (internalInv rest (fun c' => M (Sum.inr c')) (r, c)).2) = (Sum.inr r, c)) ↔
                (internalInv rest (fun c' => M (Sum.inr c')) (r, c) = (r, c)) by
              cases internalInv rest (fun c' => M (Sum.inr c')) (r, c); simp]
            rw [hih]
            simp only [Prod.mk.injEq, Sum.inr.injEq]
            cases (crossPorts rest c₀').1; cases (crossPorts rest c₀').2.1
            cases (crossPorts rest c₀').2.2.1; cases (crossPorts rest c₀').2.2.2
            simp

lemma internalInv_fix_iff_single_del {a : ℕ} (t : MorseTangle a 0)
    (M : CrossingIdx t → CrossMode) (c₀ : CrossingIdx t)
    (hdel : M c₀ = .del) (hother : ∀ c, c ≠ c₀ → M c ≠ .del) (u : Port t × Bool)
    (hnt : ∀ x : Fin a, u ≠ (topPort t x, false)) :
    internalInv t M u = u ↔
      let r := crossPorts t c₀
      u = r.1 ∨ u = r.2.1 ∨ u = r.2.2.1 ∨ u = r.2.2.2 :=
  internalInv_fix_iff_single_del_aux t rfl M c₀ hdel hother u hnt

-- Graph relation of a tangle with top pairing `p` and crossing modes `M`

def graphRel {a b : ℕ} (t : MorseTangle a b) (p : Pairing a) (M : CrossingIdx t → CrossMode)
    (u v : Port t × Bool) : Prop :=
  v = vertInv u ∨ v = horizInv t p M u

-- Two general component-count retraction lemmas

lemma numComp_eq_of_retract {α β : Type*} [Fintype α] [Fintype β]
    {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (emb : β → α) (φ : α → β)
    (h1 : ∀ b, φ (emb b) = b)
    (h2 : ∀ x, Relation.EqvGen R₁ x (emb (φ x)))
    (h3 : ∀ x y, R₁ x y → Relation.EqvGen R₂ (φ x) (φ y))
    (h4 : ∀ u v, R₂ u v → Relation.EqvGen R₁ (emb u) (emb v)) :
    numComp R₁ = numComp R₂ := by
  classical
  unfold numComp
  have h3' : ∀ x y, Relation.EqvGen R₁ x y → Relation.EqvGen R₂ (φ x) (φ y) := by
    intro x y hxy
    induction hxy with
    | rel a b hab => exact h3 a b hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have h4' : ∀ u v, Relation.EqvGen R₂ u v → Relation.EqvGen R₁ (emb u) (emb v) := by
    intro u v huv
    induction huv with
    | rel a b hab => exact h4 a b hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let Φ : Quotient (Relation.EqvGen.setoid R₁) → Quotient (Relation.EqvGen.setoid R₂) :=
    Quotient.lift (fun x => Quotient.mk _ (φ x)) (fun a b hab => Quotient.sound (h3' a b hab))
  let Ψ : Quotient (Relation.EqvGen.setoid R₂) → Quotient (Relation.EqvGen.setoid R₁) :=
    Quotient.lift (fun b => Quotient.mk _ (emb b)) (fun a b hab => Quotient.sound (h4' a b hab))
  apply Fintype.card_congr
  refine
    { toFun := Φ
      invFun := Ψ
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact Quotient.sound (Relation.EqvGen.symm _ _ (h2 x))
      right_inv := fun q => by
        obtain ⟨b, rfl⟩ := Quotient.exists_rep q
        change Quotient.mk _ (φ (emb b)) = Quotient.mk _ b
        rw [h1 b] }

def OptEqv {β : Type*} (R₂ : β → β → Prop) : Option β → Option β → Prop
  | some b₁, some b₂ => Relation.EqvGen R₂ b₁ b₂
  | none, none => True
  | _, _ => False

lemma numComp_eq_succ_of_retract {α β : Type*} [Fintype α] [Fintype β]
    {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (emb : β → α) (φ : α → Option β) (w : α)
    (h1 : ∀ b, φ (emb b) = some b)
    (h2 : φ w = none)
    (h3s : ∀ x b, φ x = some b → Relation.EqvGen R₁ x (emb b))
    (h3n : ∀ x, φ x = none → Relation.EqvGen R₁ x w)
    (h4 : ∀ x y, R₁ x y → OptEqv R₂ (φ x) (φ y))
    (h5 : ∀ u v, R₂ u v → Relation.EqvGen R₁ (emb u) (emb v)) :
    numComp R₁ = numComp R₂ + 1 := by
  classical
  unfold numComp
  have h4' : ∀ x y, Relation.EqvGen R₁ x y → OptEqv R₂ (φ x) (φ y) := by
    intro x y hxy
    induction hxy with
    | rel a b hab => exact h4 a b hab
    | refl a => cases φ a <;> simp [OptEqv, Relation.EqvGen.refl]
    | symm a b _ ih =>
      cases hfa : φ a <;> cases hfb : φ b <;> simp [OptEqv, hfa, hfb] at ih ⊢
      exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 =>
      cases hfa : φ a <;> cases hfb : φ b <;> cases hfc : φ c <;>
        simp [OptEqv, hfa, hfb, hfc] at ih1 ih2 ⊢
      exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have h5' : ∀ u v, Relation.EqvGen R₂ u v → Relation.EqvGen R₁ (emb u) (emb v) := by
    intro u v huv
    induction huv with
    | rel a b hab => exact h5 a b hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let Φ : Quotient (Relation.EqvGen.setoid R₁) →
      Option (Quotient (Relation.EqvGen.setoid R₂)) :=
    Quotient.lift (fun x => (φ x).map (Quotient.mk _)) (fun a b hab => by
      have ho := h4' a b hab
      cases hfa : φ a <;> cases hfb : φ b <;> simp [OptEqv, hfa, hfb] at ho ⊢
      exact Quotient.sound ho)
  let Ψ : Option (Quotient (Relation.EqvGen.setoid R₂)) →
      Quotient (Relation.EqvGen.setoid R₁)
    | none => Quotient.mk _ w
    | some q => Quotient.lift (fun b => Quotient.mk _ (emb b))
        (fun a b hab => Quotient.sound (h5' a b hab)) q
  have hcard := Fintype.card_congr
    { toFun := Φ
      invFun := Ψ
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change Ψ ((φ x).map (Quotient.mk _)) = Quotient.mk _ x
        cases hfx : φ x with
        | none => exact Quotient.sound (Relation.EqvGen.symm _ _ (h3n x hfx))
        | some b => exact Quotient.sound (Relation.EqvGen.symm _ _ (h3s x b hfx))
      right_inv := fun q => by
        cases q with
        | none => change (φ w).map (Quotient.mk _) = none; rw [h2]; rfl
        | some q' =>
          obtain ⟨b, rfl⟩ := Quotient.exists_rep q'
          change (φ (emb b)).map (Quotient.mk _) = some (Quotient.mk _ b)
          rw [h1 b]; rfl }
  rw [hcard, Fintype.card_option]

-- Helper to chain steps in `graphRel`

lemma eqv_vert {a b : ℕ} {t : MorseTangle a b} {p : Pairing a} {M : CrossingIdx t → CrossMode}
    (u : Port t × Bool) : Relation.EqvGen (graphRel t p M) u (vertInv u) :=
  Relation.EqvGen.rel u (vertInv u) (Or.inl rfl)

lemma eqv_horiz {a b : ℕ} {t : MorseTangle a b} {p : Pairing a} {M : CrossingIdx t → CrossMode}
    (u : Port t × Bool) : Relation.EqvGen (graphRel t p M) u (horizInv t p M u) :=
  Relation.EqvGen.rel u (horizInv t p M u) (Or.inr rfl)

-- Step-by-step `numComp (graphRel (.cons s rest) p M)` reduction lemmas

lemma numComp_graphRel_cup {k i : ℕ} (hi : i ≤ k) (rest : MorseTangle (k + 2) 0)
    (p : Pairing k) (M : CrossingIdx rest → CrossMode) :
    numComp (graphRel (.cons (.cup k i hi) rest) p M) =
      numComp (graphRel rest (stepCupP k i hi p) M) := by
  let t := MorseTangle.cons (.cup k i hi) rest
  let emb : Port rest × Bool → Port (.cons (.cup k i hi) rest) × Bool :=
    fun (r, c) => (Sum.inr r, c)
  let φ : Port (.cons (.cup k i hi) rest) × Bool → Port rest × Bool
    | (Sum.inr r, c) => (r, c)
    | (Sum.inl x, _) => (topPort rest ⟨shiftUp2 i x.val, shiftUp2_lt_add_two hi x.isLt⟩, false)
  apply numComp_eq_of_retract emb φ (fun _ => rfl)
  · intro u
    cases u with
    | mk q c =>
      cases q with
      | inr r => exact Relation.EqvGen.refl _
      | inl x =>
        have hstep : horizInv t p M (Sum.inl x, true) =
            emb (topPort rest ⟨shiftUp2 i x.val, shiftUp2_lt_add_two hi x.isLt⟩, false) := rfl
        cases c with
        | true => dsimp only [φ]; rw [← hstep]; exact eqv_horiz _
        | false =>
          dsimp only [φ]
          exact Relation.EqvGen.trans _ _ _ (eqv_vert (t := t) (p := p) (M := M) (Sum.inl x, false))
            (by change Relation.EqvGen _ (Sum.inl x, true) _; rw [← hstep]; exact eqv_horiz _)
  · intro u v huv
    rcases huv with rfl | rfl
    · cases u with
      | mk q c =>
        cases q with
        | inr r => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        | inl x => cases c <;> exact Relation.EqvGen.refl _
    · cases u with
      | mk q c =>
        cases q with
        | inl x =>
          cases c with
          | false =>
            have hstep : horizInv rest (stepCupP k i hi p) M (φ (Sum.inl x, false)) =
                φ (horizInv t p M (Sum.inl x, false)) := by
              dsimp only [t, φ]
              rw [horizInv_cons_inl_false, horizInv_topPort_false]
              congr 1; congr 1; apply Fin.ext
              simp [stepCupP, stepCup, shiftUp2_ne_i, shiftUp2_ne_i1, shiftDown2_shiftUp2]
            rw [← hstep]; exact eqv_horiz _
          | true =>
            have : φ (horizInv t p M (Sum.inl x, true)) = φ (Sum.inl x, true) := rfl
            rw [this]; exact Relation.EqvGen.refl _
        | inr r =>
          cases hs : splitTop rest (r, c) with
          | inl y =>
            rw [horizInv_cons_inr_top (s := .cup k i hi) p M r c y hs]
            have hrc := (splitTop_eq_inl_iff rest (r, c) y).mp hs
            simp only [sliceAct]
            split_ifs with h0 h1
            · dsimp only [φ]; rw [hrc]
              have hstep : horizInv rest (stepCupP k i hi p) M (topPort rest y, false) =
                  (topPort rest ⟨i + 1, by omega⟩, false) := by
                rw [horizInv_topPort_false]
                congr 1; congr 1; apply Fin.ext; simp [stepCupP, stepCup, h0]
              simpa [sliceEmb, φ, ← hstep] using eqv_horiz (t := rest) (p := stepCupP k i hi p)
                (M := M) (topPort rest y, false)
            · dsimp only [φ]; rw [hrc]
              have hstep : horizInv rest (stepCupP k i hi p) M (topPort rest y, false) =
                  (topPort rest ⟨i, by omega⟩, false) := by
                rw [horizInv_topPort_false]
                congr 1; congr 1; apply Fin.ext
                simp [stepCupP, stepCup, h1]
              simpa [sliceEmb, φ, ← hstep] using eqv_horiz (t := rest) (p := stepCupP k i hi p)
                (M := M) (topPort rest y, false)
            · simp only [sliceEmb, φ, hrc]
              have heq : (⟨shiftUp2 i (shiftDown2 i y.val),
                  shiftUp2_lt_add_two hi (shiftDown2_lt_of_ne hi y.isLt h0 h1)⟩ : Fin (k + 2)) =
                    y :=
                Fin.ext (shiftUp2_shiftDown2 i y.val h0 h1)
              rw [heq]; exact Relation.EqvGen.refl _
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, c) w).mp hs
            rcases hw with ⟨rfl, hw2⟩
            rw [horizInv_cons_inr_int (s := .cup k i hi) p M r c (r, c) hs]
            have hrest : horizInv rest (stepCupP k i hi p) M (r, c) = internalInv rest M (r, c) :=
              horizInv_of_not_top rest (stepCupP k i hi p) M hw2
            simpa [φ, tailMode, ← hrest] using eqv_horiz (t := rest) (p := stepCupP k i hi p)
              (M := M) (r, c)
  · intro u v huv
    rcases huv with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · cases hs : splitTop rest u with
      | inl y =>
        have hu := (splitTop_eq_inl_iff rest u y).mp hs
        rw [hu, horizInv_topPort_false]
        by_cases h0 : y.val = i
        · have h1 : horizInv t p M (emb (topPort rest y, false)) =
              emb (topPort rest ⟨(stepCupP k i hi p).fn y.val,
                (stepCupP k i hi p).lt y.val y.isLt⟩, false) := by
            dsimp only [t, emb]
            rw [horizInv_cons_inr_topPort]
            simp only [sliceAct, h0, ↓reduceDIte, sliceEmb, Prod.mk.injEq, Sum.inr.injEq,
              and_true]
            congr 1; apply Fin.ext; simp [stepCupP, stepCup]
          rw [← h1]; exact eqv_horiz _
        · by_cases h1 : y.val = i + 1
          · have h2 : horizInv t p M (emb (topPort rest y, false)) =
                emb (topPort rest ⟨(stepCupP k i hi p).fn y.val,
                  (stepCupP k i hi p).lt y.val y.isLt⟩, false) := by
              dsimp only [t, emb]
              rw [horizInv_cons_inr_topPort]
              simp only [sliceAct, h1, show i + 1 ≠ i by omega, ↓reduceDIte, sliceEmb,
                Prod.mk.injEq, Sum.inr.injEq, and_true]
              congr 1; apply Fin.ext; simp [stepCupP, stepCup]
            rw [← h2]; exact eqv_horiz _
          · let x : Fin k := ⟨shiftDown2 i y.val, shiftDown2_lt_of_ne hi y.isLt h0 h1⟩
            let px : Fin k := ⟨p.fn x.val, p.lt x.val x.isLt⟩
            have ha : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl x, true) := by
              dsimp only [t, emb]
              rw [horizInv_cons_inr_topPort]
              simp [sliceAct, h0, h1, sliceEmb, x]
            have hb : vertInv ((Sum.inl x : Port t), true) = (Sum.inl x, false) := rfl
            have hc : horizInv t p M (Sum.inl x, false) = (Sum.inl px, false) := rfl
            have hd : vertInv ((Sum.inl px : Port t), false) = (Sum.inl px, true) := rfl
            have he : horizInv t p M (Sum.inl px, true) =
                emb (topPort rest ⟨stepCup i p.fn y.val, (stepCupP k i hi p).lt y.val y.isLt⟩,
                  false) := by
              dsimp only [t, emb]
              rw [horizInv_cons_inl_true]
              simp only [sliceAct, sliceEmb, Prod.mk.injEq, Sum.inr.injEq, and_true]
              congr 1; apply Fin.ext; simp [stepCup, h0, h1, px, x]
            exact Relation.EqvGen.trans _ _ _ (ha ▸ eqv_horiz _)
              (Relation.EqvGen.trans _ _ _ (hb ▸ eqv_vert _)
                (Relation.EqvGen.trans _ _ _ (hc ▸ eqv_horiz _)
                  (Relation.EqvGen.trans _ _ _ (hd ▸ eqv_vert _) (he ▸ eqv_horiz _))))
      | inr w =>
        have hw := (splitTop_eq_inr_iff rest u w).mp hs
        rcases hw with ⟨hweq, hw2⟩; subst w
        have h1 : horizInv t p M (emb u) = emb (horizInv rest (stepCupP k i hi p) M u) := by
          rw [horizInv_of_not_top rest _ _ hw2]
          cases u with | mk r c =>
            dsimp only [t, emb]
            rw [horizInv_cons_inr_int (s := .cup k i hi) p M r c (r, c) hs]; rfl
        rw [← h1]; exact eqv_horiz _

lemma numComp_graphRel_cap {k i : ℕ} (hi : i ≤ k) (rest : MorseTangle k 0)
    (p : Pairing (k + 2)) (M : CrossingIdx rest → CrossMode) :
    numComp (graphRel (.cons (.cap k i hi) rest) p M) =
      let r := stepCapP k i hi p
      numComp (graphRel rest r.1 M) + if r.2 then 1 else 0 := by
  let t := MorseTangle.cons (.cap k i hi) rest
  let emb : Port rest × Bool → Port (.cons (.cap k i hi) rest) × Bool :=
    fun (r, c) => (Sum.inr r, c)
  have hi0 : i < k + 2 := by omega
  have hi1 : i + 1 < k + 2 := by omega
  by_cases hcl : p.fn i = i + 1
  · have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i hi0]
    have hr2 : (stepCapP k i hi p).2 = true := by simp [stepCapP, hcl]
    simp only [hr2, ↓reduceIte]
    let φ : Port (.cons (.cap k i hi) rest) × Bool → Option (Port rest × Bool)
      | (Sum.inr r, c) => some (r, c)
      | (Sum.inl x, _) =>
        if h0 : x.val = i then none
        else if h1 : x.val = i + 1 then none
        else some (topPort rest ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩, false)
    apply numComp_eq_succ_of_retract emb φ (Sum.inl ⟨i, hi0⟩, false)
      (fun _ => rfl) (by simp [φ])
    · intro u b hub
      cases u with | mk q c =>
      cases q with
      | inr r => simp only [φ, Option.some.injEq] at hub; subst hub; exact Relation.EqvGen.refl _
      | inl x =>
        simp only [φ] at hub
        split_ifs at hub with h0 h1
        simp only [Option.some.injEq] at hub; subst hub
        have hstep : horizInv t p M (Sum.inl x, true) =
            emb (topPort rest ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩,
              false) := by
          dsimp only [t, emb]; rw [horizInv_cons_inl_true]
          simp [sliceAct, h0, h1, sliceEmb]
        cases c with
        | true => rw [← hstep]; exact eqv_horiz _
        | false =>
          exact Relation.EqvGen.trans _ _ _ (eqv_vert (t := t) (p := p) (M := M) (Sum.inl x, false))
            (by change Relation.EqvGen _ (Sum.inl x, true) _; rw [← hstep]; exact eqv_horiz _)
    · intro u hu
      cases u with | mk q c =>
      cases q with
      | inr r => simp [φ] at hu
      | inl x =>
        simp only [φ] at hu
        split_ifs at hu with h0 h1
        · have hx : x = ⟨i, hi0⟩ := Fin.ext h0
          subst hx
          cases c with
          | false => exact Relation.EqvGen.refl _
          | true => exact eqv_vert (t := t) (p := p) (M := M) (Sum.inl ⟨i, hi0⟩, true)
        · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1
          subst hx
          have hhoriz : horizInv t p M (Sum.inl ⟨i + 1, hi1⟩, false) =
              (Sum.inl ⟨i, hi0⟩, false) := by
            dsimp only [t]; rw [horizInv_cons_inl_false]
            congr 1; congr 1; exact Fin.ext hpi1
          cases c with
          | false => rw [← hhoriz]; exact eqv_horiz _
          | true =>
            exact Relation.EqvGen.trans _ _ _
              (eqv_vert (t := t) (p := p) (M := M) (Sum.inl ⟨i + 1, hi1⟩, true))
              (by change Relation.EqvGen _ (Sum.inl (⟨i + 1, hi1⟩ : Fin (k + 2)), false) _
                  rw [← hhoriz]; exact eqv_horiz _)
    · intro u v huv
      rcases huv with rfl | rfl
      · cases u with | mk q c =>
        cases q with
        | inr r => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        | inl x =>
          simp only [vertInv, φ]
          split_ifs <;> simp [OptEqv, Relation.EqvGen.refl]
      · cases u with | mk q c =>
        cases q with
        | inl x =>
          cases c with
          | false =>
            rw [horizInv_cons_inl_false]
            by_cases h0 : x.val = i
            · simp [φ, h0, hcl, OptEqv]
            · by_cases h1 : x.val = i + 1
              · simp [φ, h1, hpi1, OptEqv]
              · have hpx0 : p.fn x.val ≠ i := fun h => h1 (p.fn_inj (h.trans hpi1.symm))
                have hpx1 : p.fn x.val ≠ i + 1 := fun h => h0 (p.fn_inj (h.trans hcl.symm))
                simp only [φ, h0, h1, hpx0, hpx1, ↓reduceDIte, OptEqv]
                have hstep : horizInv rest (stepCapP k i hi p).1 M
                    (topPort rest ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩,
                      false) =
                    (topPort rest ⟨shiftDown2 i (p.fn x.val),
                      shiftDown2_lt_of_ne hi (p.lt x.val x.isLt) hpx0 hpx1⟩, false) := by
                  rw [horizInv_topPort_false]
                  congr 1; congr 1; apply Fin.ext
                  simp only [stepCapP, stepCap_eq_capAux, capAux_of_closed hcl,
                    shiftUp2_shiftDown2 i x.val h0 h1]
                rw [← hstep]; exact eqv_horiz _
          | true =>
            rw [horizInv_cons_inl_true]
            by_cases h0 : x.val = i
            · simp [sliceAct, sliceEmb, φ, h0, OptEqv]
            · by_cases h1 : x.val = i + 1
              · simp [sliceAct, sliceEmb, φ, h1, OptEqv]
              · simp [sliceAct, sliceEmb, φ, h0, h1, OptEqv, Relation.EqvGen.refl]
        | inr r =>
          cases hs : splitTop rest (r, c) with
          | inl y =>
            rw [horizInv_cons_inr_top (s := .cap k i hi) p M r c y hs]
            have hrc := (splitTop_eq_inl_iff rest (r, c) y).mp hs
            simp only [sliceAct, sliceEmb, φ, shiftUp2_ne_i, shiftUp2_ne_i1, ↓reduceDIte,
              shiftDown2_shiftUp2, Fin.eta, OptEqv, hrc]
            exact Relation.EqvGen.refl _
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, c) w).mp hs
            rcases hw with ⟨rfl, hw2⟩
            rw [horizInv_cons_inr_int (s := .cap k i hi) p M r c (r, c) hs]
            have hrest : horizInv rest (stepCapP k i hi p).1 M (r, c) = internalInv rest M (r, c) :=
              horizInv_of_not_top rest _ M hw2
            simpa [φ, tailMode, OptEqv, ← hrest] using eqv_horiz (t := rest)
              (p := (stepCapP k i hi p).1) (M := M) (r, c)
    · intro u v huv
      rcases huv with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · cases hs : splitTop rest u with
        | inl y =>
          have hu := (splitTop_eq_inl_iff rest u y).mp hs
          rw [hu, horizInv_topPort_false]
          let x : Fin (k + 2) := ⟨shiftUp2 i y.val, shiftUp2_lt_add_two hi y.isLt⟩
          let px : Fin (k + 2) := ⟨p.fn x.val, p.lt x.val x.isLt⟩
          have hpx := capAux_ne_i hi p (shiftUp2_ne_i i y.val) (shiftUp2_ne_i1 i y.val)
          rw [capAux_of_closed hcl] at hpx
          have ha : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl x, true) := by
            dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]; rfl
          have hb : vertInv ((Sum.inl x : Port t), true) = (Sum.inl x, false) := rfl
          have hc : horizInv t p M (Sum.inl x, false) = (Sum.inl px, false) := rfl
          have hd : vertInv ((Sum.inl px : Port t), false) = (Sum.inl px, true) := rfl
          have he : horizInv t p M (Sum.inl px, true) =
              emb (topPort rest ⟨(stepCapP k i hi p).1.fn y.val,
                (stepCapP k i hi p).1.lt y.val y.isLt⟩, false) := by
            dsimp only [t, emb]; rw [horizInv_cons_inl_true]
            simp only [sliceAct, px, x, hpx.1, hpx.2, ↓reduceDIte, sliceEmb, Prod.mk.injEq,
              Sum.inr.injEq, and_true]
            congr 1; apply Fin.ext
            simp only [stepCapP, stepCap_eq_capAux, capAux_of_closed hcl]
          exact Relation.EqvGen.trans _ _ _ (ha ▸ eqv_horiz _)
            (Relation.EqvGen.trans _ _ _ (hb ▸ eqv_vert _)
              (Relation.EqvGen.trans _ _ _ (hc ▸ eqv_horiz _)
                (Relation.EqvGen.trans _ _ _ (hd ▸ eqv_vert _) (he ▸ eqv_horiz _))))
        | inr w =>
          have hw := (splitTop_eq_inr_iff rest u w).mp hs
          rcases hw with ⟨hweq, hw2⟩; subst w
          have h1 : horizInv t p M (emb u) = emb (horizInv rest (stepCapP k i hi p).1 M u) := by
            rw [horizInv_of_not_top rest _ _ hw2]
            cases u with | mk r c =>
              dsimp only [t, emb]
              rw [horizInv_cons_inr_int (s := .cap k i hi) p M r c (r, c) hs]; rfl
          rw [← h1]; exact eqv_horiz _
  · -- Case `p.fn i ≠ i + 1` (no closed loop)
    have hr2 : (stepCapP k i hi p).2 = false := by simp [stepCapP, hcl]
    simp only [hr2, Bool.false_eq_true, ↓reduceIte, add_zero]
    have ha0 : p.fn i ≠ i := p.ne i hi0
    have hb1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) hi1
    have hb0 : p.fn (i + 1) ≠ i := fun h => by
      have := p.invol (i + 1) hi1; rw [h] at this; exact hcl this
    have hab : p.fn (i + 1) ≠ p.fn i := fun h => by have := p.fn_inj h; omega
    let aFin : Fin k := ⟨shiftDown2 i (p.fn i),
      shiftDown2_lt_of_ne hi (p.lt i hi0) ha0 hcl⟩
    let bFin : Fin k := ⟨shiftDown2 i (p.fn (i + 1)),
      shiftDown2_lt_of_ne hi (p.lt (i + 1) hi1) hb0 hb1⟩
    let φ : Port (.cons (.cap k i hi) rest) × Bool → Port rest × Bool
      | (Sum.inr r, c) => (r, c)
      | (Sum.inl x, _) =>
        if h0 : x.val = i then (topPort rest aFin, false)
        else if h1 : x.val = i + 1 then (topPort rest bFin, false)
        else (topPort rest ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩, false)
    apply numComp_eq_of_retract emb φ (fun _ => rfl)
    · intro u
      cases u with | mk q c =>
      cases q with
      | inr r => exact Relation.EqvGen.refl _
      | inl x =>
        have hfrom_false : Relation.EqvGen (graphRel t p M) (Sum.inl x, false) (emb (φ (Sum.inl x,
          false))) := by
          simp only [φ]
          split_ifs with h0 h1
          · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
            let pa : Fin (k + 2) := ⟨p.fn i, p.lt i hi0⟩
            have h1' : horizInv t p M (Sum.inl ⟨i, hi0⟩, false) = (Sum.inl pa, false) := rfl
            have h2' : vertInv ((Sum.inl pa : Port t), false) = (Sum.inl pa, true) := rfl
            have h3' : horizInv t p M (Sum.inl pa, true) = emb (topPort rest aFin, false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inl_true]
              simp [sliceAct, ha0, hcl, sliceEmb, aFin, pa]
            exact Relation.EqvGen.trans _ _ _ (h1' ▸ eqv_horiz _)
              (Relation.EqvGen.trans _ _ _ (h2' ▸ eqv_vert _) (h3' ▸ eqv_horiz _))
          · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
            let pb : Fin (k + 2) := ⟨p.fn (i + 1), p.lt (i + 1) hi1⟩
            have h1' : horizInv t p M (Sum.inl ⟨i + 1, hi1⟩, false) = (Sum.inl pb, false) := rfl
            have h2' : vertInv ((Sum.inl pb : Port t), false) = (Sum.inl pb, true) := rfl
            have h3' : horizInv t p M (Sum.inl pb, true) = emb (topPort rest bFin, false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inl_true]
              simp [sliceAct, hb0, hb1, sliceEmb, bFin, pb]
            exact Relation.EqvGen.trans _ _ _ (h1' ▸ eqv_horiz _)
              (Relation.EqvGen.trans _ _ _ (h2' ▸ eqv_vert _) (h3' ▸ eqv_horiz _))
          · have h1' : vertInv ((Sum.inl x : Port t), false) = (Sum.inl x, true) := rfl
            have h2' : horizInv t p M (Sum.inl x, true) =
                emb (topPort rest ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩,
                  false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inl_true]
              simp [sliceAct, h0, h1, sliceEmb]
            exact Relation.EqvGen.trans _ _ _ (h1' ▸ eqv_vert _) (h2' ▸ eqv_horiz _)
        cases c with
        | false => exact hfrom_false
        | true =>
          exact Relation.EqvGen.trans _ _ _
            (eqv_vert (t := t) (p := p) (M := M) (Sum.inl x, true)) hfrom_false
    · intro u v huv
      rcases huv with rfl | rfl
      · cases u with | mk q c =>
        cases q with
        | inr r => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        | inl x => cases c <;> exact Relation.EqvGen.refl _
      · cases u with | mk q c =>
        cases q with
        | inl x =>
          cases c with
          | false =>
            rw [horizInv_cons_inl_false]
            by_cases h0 : x.val = i
            · simp [φ, h0, ha0, hcl, aFin, Relation.EqvGen.refl]
            · by_cases h1 : x.val = i + 1
              · simp [φ, h1, hb0, hb1, bFin, Relation.EqvGen.refl]
              · by_cases hxa : x.val = p.fn i
                · have hpx : p.fn x.val = i := by rw [hxa, p.invol i hi0]
                  simp [φ, hxa, ha0, hcl, p.invol i hi0, aFin, Relation.EqvGen.refl]
                · by_cases hxb : x.val = p.fn (i + 1)
                  · have hpx : p.fn x.val = i + 1 := by rw [hxb, p.invol (i + 1) hi1]
                    simp [φ, hxb, hb0, hb1, p.invol (i + 1) hi1, bFin,
                      Relation.EqvGen.refl]
                  · have hpx0 : p.fn x.val ≠ i :=
                    fun h => hxa (p.fn_inj (h.trans (p.invol i hi0).symm))
                    have hpx1 : p.fn x.val ≠ i + 1 := fun h =>
                      hxb (p.fn_inj (h.trans (p.invol (i + 1) hi1).symm))
                    simp only [φ, h0, h1, hpx0, hpx1, ↓reduceDIte]
                    have hstep : horizInv rest (stepCapP k i hi p).1 M
                        (topPort rest ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩,
                          false) =
                        (topPort rest ⟨shiftDown2 i (p.fn x.val),
                          shiftDown2_lt_of_ne hi (p.lt x.val x.isLt) hpx0 hpx1⟩, false) := by
                      rw [horizInv_topPort_false]
                      congr 1; congr 1; apply Fin.ext
                      simp only [stepCapP, stepCap_eq_capAux, shiftUp2_shiftDown2 i x.val h0 h1,
                        capAux_of_other hcl hxa hxb]
                    rw [← hstep]; exact eqv_horiz _
          | true =>
            rw [horizInv_cons_inl_true]
            by_cases h0 : x.val = i
            · simp only [sliceAct, sliceEmb, φ, h0, show i + 1 ≠ i by omega, ↓reduceDIte]
              have hstep : horizInv rest (stepCapP k i hi p).1 M (topPort rest aFin, false) =
                  (topPort rest bFin, false) := by
                rw [horizInv_topPort_false]
                congr 1; congr 1; apply Fin.ext
                simp only [stepCapP, stepCap_eq_capAux, aFin, bFin,
                  shiftUp2_shiftDown2 i (p.fn i) ha0 hcl, capAux_of_a hcl]
              rw [← hstep]; exact eqv_horiz _
            · by_cases h1 : x.val = i + 1
              · simp only [sliceAct, sliceEmb, φ, h1, show i + 1 ≠ i by omega, ↓reduceDIte]
                have hstep : horizInv rest (stepCapP k i hi p).1 M (topPort rest bFin, false) =
                    (topPort rest aFin, false) := by
                  rw [horizInv_topPort_false]
                  congr 1; congr 1; apply Fin.ext
                  simp only [stepCapP, stepCap_eq_capAux, aFin, bFin,
                    shiftUp2_shiftDown2 i (p.fn (i + 1)) hb0 hb1, capAux_of_b hcl hab]
                rw [← hstep]; exact eqv_horiz _
              · simp [sliceAct, sliceEmb, φ, h0, h1, Relation.EqvGen.refl]
        | inr r =>
          cases hs : splitTop rest (r, c) with
          | inl y =>
            rw [horizInv_cons_inr_top (s := .cap k i hi) p M r c y hs]
            have hrc := (splitTop_eq_inl_iff rest (r, c) y).mp hs
            simp only [sliceAct, sliceEmb, φ, shiftUp2_ne_i, shiftUp2_ne_i1, ↓reduceDIte,
              shiftDown2_shiftUp2, Fin.eta, hrc]
            exact Relation.EqvGen.refl _
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, c) w).mp hs
            rcases hw with ⟨rfl, hw2⟩
            rw [horizInv_cons_inr_int (s := .cap k i hi) p M r c (r, c) hs]
            have hrest : horizInv rest (stepCapP k i hi p).1 M (r, c) = internalInv rest M (r, c) :=
              horizInv_of_not_top rest _ M hw2
            simpa [φ, tailMode, ← hrest] using eqv_horiz (t := rest)
              (p := (stepCapP k i hi p).1) (M := M) (r, c)
    · intro u v huv
      rcases huv with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · cases hs : splitTop rest u with
        | inl y =>
          have hu := (splitTop_eq_inl_iff rest u y).mp hs
          rw [hu, horizInv_topPort_false]
          let x : Fin (k + 2) := ⟨shiftUp2 i y.val, shiftUp2_lt_add_two hi y.isLt⟩
          by_cases hxa : x.val = p.fn i
          · let pb : Fin (k + 2) := ⟨p.fn (i + 1), p.lt (i + 1) hi1⟩
            have h1 : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl x, true) := by
              dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]; rfl
            have h2 : vertInv ((Sum.inl x : Port t), true) = (Sum.inl x, false) := rfl
            have h3 : horizInv t p M (Sum.inl x, false) = (Sum.inl ⟨i, hi0⟩, false) := by
              dsimp only [t]; rw [horizInv_cons_inl_false]
              congr 1; congr 1; exact Fin.ext (by simp [hxa, p.invol i hi0])
            have h4 : vertInv ((Sum.inl ⟨i, hi0⟩ : Port t), false) = (Sum.inl ⟨i, hi0⟩, true) := rfl
            have h5 : horizInv t p M (Sum.inl ⟨i, hi0⟩, true) =
                (Sum.inl ⟨i + 1, hi1⟩, true) := by
              dsimp only [t]; rw [horizInv_cons_inl_true]; simp [sliceAct, sliceEmb]
            have h6 : vertInv ((Sum.inl ⟨i + 1, hi1⟩ : Port t), true) =
                (Sum.inl ⟨i + 1, hi1⟩, false) := rfl
            have h7 : horizInv t p M (Sum.inl ⟨i + 1, hi1⟩, false) = (Sum.inl pb, false) := rfl
            have h8 : vertInv ((Sum.inl pb : Port t), false) = (Sum.inl pb, true) := rfl
            have h9 : horizInv t p M (Sum.inl pb, true) =
                emb (topPort rest ⟨(stepCapP k i hi p).1.fn y.val,
                  (stepCapP k i hi p).1.lt y.val y.isLt⟩, false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inl_true]
              simp only [sliceAct, hb0, hb1, ↓reduceDIte, sliceEmb, Prod.mk.injEq,
                Sum.inr.injEq, and_true, pb]
              congr 1; apply Fin.ext
              simp only [stepCapP, stepCap_eq_capAux, show shiftUp2 i y.val = p.fn i from hxa,
                capAux_of_a hcl]
            exact Relation.EqvGen.trans _ _ _ (h1 ▸ eqv_horiz _)
              (Relation.EqvGen.trans _ _ _ (h2 ▸ eqv_vert _)
                (Relation.EqvGen.trans _ _ _ (h3 ▸ eqv_horiz _)
                  (Relation.EqvGen.trans _ _ _ (h4 ▸ eqv_vert _)
                    (Relation.EqvGen.trans _ _ _ (h5 ▸ eqv_horiz _)
                      (Relation.EqvGen.trans _ _ _ (h6 ▸ eqv_vert _)
                        (Relation.EqvGen.trans _ _ _ (h7 ▸ eqv_horiz _)
                          (Relation.EqvGen.trans _ _ _ (h8 ▸ eqv_vert _) (h9 ▸ eqv_horiz _))))))))
          · by_cases hxb : x.val = p.fn (i + 1)
            · let pa : Fin (k + 2) := ⟨p.fn i, p.lt i hi0⟩
              have h1 : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl x, true) := by
                dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]; rfl
              have h2 : vertInv ((Sum.inl x : Port t), true) = (Sum.inl x, false) := rfl
              have h3 : horizInv t p M (Sum.inl x, false) = (Sum.inl ⟨i + 1, hi1⟩, false) := by
                dsimp only [t]; rw [horizInv_cons_inl_false]
                congr 1; congr 1; exact Fin.ext (by simp [hxb, p.invol (i + 1) hi1])
              have h4 : vertInv ((Sum.inl ⟨i + 1, hi1⟩ : Port t), false) =
                  (Sum.inl ⟨i + 1, hi1⟩, true) := rfl
              have h5 : horizInv t p M (Sum.inl ⟨i + 1, hi1⟩, true) =
                  (Sum.inl ⟨i, hi0⟩, true) := by
                dsimp only [t]; rw [horizInv_cons_inl_true]
                simp [sliceAct, sliceEmb]
              have h6 : vertInv ((Sum.inl ⟨i, hi0⟩ : Port t), true) =
                  (Sum.inl ⟨i, hi0⟩, false) := rfl
              have h7 : horizInv t p M (Sum.inl ⟨i, hi0⟩, false) = (Sum.inl pa, false) := rfl
              have h8 : vertInv ((Sum.inl pa : Port t), false) = (Sum.inl pa, true) := rfl
              have h9 : horizInv t p M (Sum.inl pa, true) =
                  emb (topPort rest ⟨(stepCapP k i hi p).1.fn y.val,
                    (stepCapP k i hi p).1.lt y.val y.isLt⟩, false) := by
                dsimp only [t, emb]; rw [horizInv_cons_inl_true]
                simp only [sliceAct, ha0, hcl, ↓reduceDIte, sliceEmb, Prod.mk.injEq,
                  Sum.inr.injEq, and_true, pa]
                congr 1; apply Fin.ext
                simp only [stepCapP, stepCap_eq_capAux,
                  show shiftUp2 i y.val = p.fn (i + 1) from hxb, capAux_of_b hcl hab]
              exact Relation.EqvGen.trans _ _ _ (h1 ▸ eqv_horiz _)
                (Relation.EqvGen.trans _ _ _ (h2 ▸ eqv_vert _)
                  (Relation.EqvGen.trans _ _ _ (h3 ▸ eqv_horiz _)
                    (Relation.EqvGen.trans _ _ _ (h4 ▸ eqv_vert _)
                      (Relation.EqvGen.trans _ _ _ (h5 ▸ eqv_horiz _)
                        (Relation.EqvGen.trans _ _ _ (h6 ▸ eqv_vert _)
                          (Relation.EqvGen.trans _ _ _ (h7 ▸ eqv_horiz _)
                            (Relation.EqvGen.trans _ _ _ (h8 ▸ eqv_vert _) (h9 ▸ eqv_horiz _))))))))
            · let px : Fin (k + 2) := ⟨p.fn x.val, p.lt x.val x.isLt⟩
              have hpx0 : p.fn x.val ≠ i := fun h =>
                hxa (p.fn_inj (h.trans (p.invol i hi0).symm))
              have hpx1 : p.fn x.val ≠ i + 1 := fun h =>
                hxb (p.fn_inj (h.trans (p.invol (i + 1) hi1).symm))
              have h1 : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl x, true) := by
                dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]; rfl
              have h2 : vertInv ((Sum.inl x : Port t), true) = (Sum.inl x, false) := rfl
              have h3 : horizInv t p M (Sum.inl x, false) = (Sum.inl px, false) := rfl
              have h4 : vertInv ((Sum.inl px : Port t), false) = (Sum.inl px, true) := rfl
              have h5 : horizInv t p M (Sum.inl px, true) =
                  emb (topPort rest ⟨(stepCapP k i hi p).1.fn y.val,
                    (stepCapP k i hi p).1.lt y.val y.isLt⟩, false) := by
                dsimp only [t, emb]; rw [horizInv_cons_inl_true]
                simp only [sliceAct, hpx0, hpx1, ↓reduceDIte, sliceEmb, Prod.mk.injEq,
                  Sum.inr.injEq, and_true, px]
                congr 1; apply Fin.ext
                simp only [stepCapP, stepCap_eq_capAux,
                  capAux_of_other hcl (show shiftUp2 i y.val ≠ p.fn i from hxa)
                    (show shiftUp2 i y.val ≠ p.fn (i + 1) from hxb)]
                rfl
              exact Relation.EqvGen.trans _ _ _ (h1 ▸ eqv_horiz _)
                (Relation.EqvGen.trans _ _ _ (h2 ▸ eqv_vert _)
                  (Relation.EqvGen.trans _ _ _ (h3 ▸ eqv_horiz _)
                    (Relation.EqvGen.trans _ _ _ (h4 ▸ eqv_vert _) (h5 ▸ eqv_horiz _))))
        | inr w =>
          have hw := (splitTop_eq_inr_iff rest u w).mp hs
          rcases hw with ⟨hweq, hw2⟩; subst w
          have h1 : horizInv t p M (emb u) = emb (horizInv rest (stepCapP k i hi p).1 M u) := by
            rw [horizInv_of_not_top rest _ _ hw2]
            cases u with | mk r c =>
              dsimp only [t, emb]; rw [horizInv_cons_inr_int (s := .cap k i hi) p M r c (r, c) hs]
              rfl
          rw [← h1]; exact eqv_horiz _

def stepSwapP (k i : ℕ) (hi : i + 2 ≤ k) (p : Pairing k) : Pairing k where
  fn := stepSwap i p.fn
  invol := fun x hx => by
    unfold stepSwap
    dsimp only
    have hsw_lt : ∀ y, y < k → (if y = i then i + 1 else if y = i + 1 then i else y) < k := by
      intro y hy; split_ifs <;> omega
    have hsw_invol : ∀ y,
        (if (if y = i then i + 1 else if y = i + 1 then i else y) = i then i + 1
         else if (if y = i then i + 1 else if y = i + 1 then i else y) = i + 1 then i
         else (if y = i then i + 1 else if y = i + 1 then i else y)) = y := by
      intro y; split_ifs <;> omega
    simp only [hsw_invol, p.invol _ (hsw_lt x hx)]
  ne := fun x hx => by
    unfold stepSwap
    dsimp only
    have hsw_lt : ∀ y, y < k → (if y = i then i + 1 else if y = i + 1 then i else y) < k := by
      intro y hy; split_ifs <;> omega
    have hsw_inj : ∀ a b,
        (if a = i then i + 1 else if a = i + 1 then i else a) =
        (if b = i then i + 1 else if b = i + 1 then i else b) → a = b := by
      intro a b h; split_ifs at h <;> omega
    intro h
    have h1 := hsw_inj _ _ (h.trans (by split_ifs <;> omega :
      x = if (if x = i then i + 1 else if x = i + 1 then i else x) = i then i + 1
          else if (if x = i then i + 1 else if x = i + 1 then i else x) = i + 1 then i
          else (if x = i then i + 1 else if x = i + 1 then i else x)))
    exact p.ne _ (hsw_lt x hx) h1
  lt := fun x hx => by
    unfold stepSwap; dsimp only
    have hsw_lt : ∀ y, y < k → (if y = i then i + 1 else if y = i + 1 then i else y) < k := by
      intro y hy; split_ifs <;> omega
    exact hsw_lt _ (p.lt _ (hsw_lt x hx))
  outside := fun x hx => by
    unfold stepSwap; dsimp only
    have h0 : x ≠ i := by omega
    have h1 : x ≠ i + 1 := by omega
    simp only [h0, h1, ↓reduceIte, p.outside x hx]

lemma numComp_graphRel_cross_id {pos : Bool} {k i : ℕ} (hi : i + 2 ≤ k) (rest : MorseTangle k 0)
    (p : Pairing k) (M : CrossingIdx (.cons (.cross pos k i hi) rest) → CrossMode)
    (hm : M (Sum.inl ()) = .id) :
    numComp (graphRel (.cons (.cross pos k i hi) rest) p M) =
      numComp (graphRel rest p (fun c => M (Sum.inr c))) := by
  let t := MorseTangle.cons (.cross pos k i hi) rest
  let M' := fun c => M (Sum.inr c)
  let emb : Port rest × Bool → Port (.cons (.cross pos k i hi) rest) × Bool :=
    fun (r, c) => (Sum.inr r, c)
  let φ : Port (.cons (.cross pos k i hi) rest) × Bool → Port rest × Bool
    | (Sum.inr r, c) => (r, c)
    | (Sum.inl x, _) => (topPort rest x, false)
  apply numComp_eq_of_retract emb φ (fun _ => rfl)
  · intro u
    cases u with | mk q c =>
    cases q with
    | inr r => exact Relation.EqvGen.refl _
    | inl x =>
      have hstep : horizInv t p M (Sum.inl x, true) = emb (topPort rest x, false) := by
        dsimp only [t, emb]; rw [horizInv_cons_inl_true]; simp [headMode, hm, sliceAct, sliceEmb]
      cases c with
      | true => dsimp only [φ]; rw [← hstep]; exact eqv_horiz _
      | false =>
        dsimp only [φ]
        exact Relation.EqvGen.trans _ _ _ (eqv_vert (t := t) (p := p) (M := M) (Sum.inl x, false))
          (by change Relation.EqvGen _ (Sum.inl x, true) _; rw [← hstep]; exact eqv_horiz _)
  · intro u v huv
    rcases huv with rfl | rfl
    · cases u with | mk q c =>
      cases q with
      | inr r => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      | inl x => cases c <;> exact Relation.EqvGen.refl _
    · cases u with | mk q c =>
      cases q with
      | inl x =>
        cases c with
        | false =>
          have hstep : horizInv rest p M' (φ (Sum.inl x, false)) =
              φ (horizInv t p M (Sum.inl x, false)) := by
            dsimp only [t, φ]; rw [horizInv_cons_inl_false, horizInv_topPort_false]
          rw [← hstep]; exact eqv_horiz _
        | true =>
          rw [horizInv_cons_inl_true]
          simp [headMode, hm, sliceAct, sliceEmb, φ, Relation.EqvGen.refl]
      | inr r =>
        cases hs : splitTop rest (r, c) with
        | inl y =>
          rw [horizInv_cons_inr_top p M r c y hs]
          have hrc := (splitTop_eq_inl_iff rest (r, c) y).mp hs
          simp [headMode, hm, sliceAct, sliceEmb, φ, hrc, Relation.EqvGen.refl]
        | inr w =>
          have hw := (splitTop_eq_inr_iff rest (r, c) w).mp hs
          rcases hw with ⟨rfl, hw2⟩
          rw [horizInv_cons_inr_int p M r c (r, c) hs]
          have hrest : horizInv rest p M' (r, c) = internalInv rest M' (r, c) :=
            horizInv_of_not_top rest p M' hw2
          simpa [φ, tailMode, M', ← hrest] using eqv_horiz (t := rest) (p := p) (M := M') (r, c)
  · intro u v huv
    rcases huv with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · cases hs : splitTop rest u with
      | inl y =>
        have hu := (splitTop_eq_inl_iff rest u y).mp hs
        rw [hu, horizInv_topPort_false]
        let py : Fin k := ⟨p.fn y.val, p.lt y.val y.isLt⟩
        have h1 : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl y, true) := by
          dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]; simp [headMode, hm, sliceAct,
            sliceEmb]
        have h2 : vertInv ((Sum.inl y : Port t), true) = (Sum.inl y, false) := rfl
        have h3 : horizInv t p M (Sum.inl y, false) = (Sum.inl py, false) := rfl
        have h4 : vertInv ((Sum.inl py : Port t), false) = (Sum.inl py, true) := rfl
        have h5 : horizInv t p M (Sum.inl py, true) = emb (topPort rest py, false) := by
          dsimp only [t, emb]; rw [horizInv_cons_inl_true]; simp [headMode, hm, sliceAct, sliceEmb]
        exact Relation.EqvGen.trans _ _ _ (h1 ▸ eqv_horiz _)
          (Relation.EqvGen.trans _ _ _ (h2 ▸ eqv_vert _)
            (Relation.EqvGen.trans _ _ _ (h3 ▸ eqv_horiz _)
              (Relation.EqvGen.trans _ _ _ (h4 ▸ eqv_vert _) (h5 ▸ eqv_horiz _))))
      | inr w =>
        have hw := (splitTop_eq_inr_iff rest u w).mp hs
        rcases hw with ⟨hweq, hw2⟩; subst w
        have h1 : horizInv t p M (emb u) = emb (horizInv rest p M' u) := by
          rw [horizInv_of_not_top rest p M' hw2]
          cases u with | mk r c =>
            dsimp only [t, emb]
            rw [horizInv_cons_inr_int p M r c (r, c) hs]; rfl
        rw [← h1]; exact eqv_horiz _

lemma numComp_graphRel_cross_swap {pos : Bool} {k i : ℕ} (hi : i + 2 ≤ k) (rest : MorseTangle k 0)
    (p : Pairing k) (M : CrossingIdx (.cons (.cross pos k i hi) rest) → CrossMode)
    (hm : M (Sum.inl ()) = .swap) :
    numComp (graphRel (.cons (.cross pos k i hi) rest) p M) =
      numComp (graphRel rest (stepSwapP k i hi p) (fun c => M (Sum.inr c))) := by
  let t := MorseTangle.cons (.cross pos k i hi) rest
  let M' := fun c => M (Sum.inr c)
  let emb : Port rest × Bool → Port (.cons (.cross pos k i hi) rest) × Bool :=
    fun (r, c) => (Sum.inr r, c)
  let φ : Port (.cons (.cross pos k i hi) rest) × Bool → Port rest × Bool
    | (Sum.inr r, c) => (r, c)
    | (Sum.inl x, _) => (topPort rest (swapFin i hi x), false)
  apply numComp_eq_of_retract emb φ (fun _ => rfl)
  · intro u
    cases u with | mk q c =>
    cases q with
    | inr r => exact Relation.EqvGen.refl _
    | inl x =>
      have hstep : horizInv t p M (Sum.inl x, true) =
        emb (topPort rest (swapFin i hi x), false) := by
        dsimp only [t, emb]; rw [horizInv_cons_inl_true]; simp [headMode, hm, sliceAct, sliceEmb]
      cases c with
      | true => dsimp only [φ]; rw [← hstep]; exact eqv_horiz _
      | false =>
        dsimp only [φ]
        exact Relation.EqvGen.trans _ _ _ (eqv_vert (t := t) (p := p) (M := M) (Sum.inl x, false))
          (by change Relation.EqvGen _ (Sum.inl x, true) _; rw [← hstep]; exact eqv_horiz _)
  · intro u v huv
    rcases huv with rfl | rfl
    · cases u with | mk q c =>
      cases q with
      | inr r => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      | inl x => cases c <;> exact Relation.EqvGen.refl _
    · cases u with | mk q c =>
      cases q with
      | inl x =>
        cases c with
        | false =>
          have hstep : horizInv rest (stepSwapP k i hi p) M' (φ (Sum.inl x, false)) =
              φ (horizInv t p M (Sum.inl x, false)) := by
            dsimp only [t, φ]; rw [horizInv_cons_inl_false, horizInv_topPort_false]
            congr 1; congr 1; apply Fin.ext
            have hsw : (swapFin i hi x).val =
                if x.val = i then i + 1 else if x.val = i + 1 then i else x.val := by
              unfold swapFin; split_ifs <;> rfl
            have hsw2 : (swapFin i hi ⟨p.fn x.val, p.lt x.val x.isLt⟩).val =
                if p.fn x.val = i then i + 1 else if p.fn x.val = i + 1 then i else p.fn x.val := by
              unfold swapFin; split_ifs <;> rfl
            simp only [stepSwapP, stepSwap, hsw, hsw2]
            have hinv : (if (if x.val = i then i + 1 else if x.val = i + 1 then i else x.val) = i
                then i + 1
                else if (if x.val = i then i + 1 else if x.val = i + 1 then i else x.val) = i + 1
                then i
                else (if x.val = i then i + 1 else if x.val = i + 1 then i else x.val)) =
                  x.val := by
              split_ifs <;> omega
            rw [hinv]
          rw [← hstep]; exact eqv_horiz _
        | true =>
          rw [horizInv_cons_inl_true]
          simp [headMode, hm, sliceAct, sliceEmb, φ, Relation.EqvGen.refl]
      | inr r =>
        cases hs : splitTop rest (r, c) with
        | inl y =>
          rw [horizInv_cons_inr_top p M r c y hs]
          have hrc := (splitTop_eq_inl_iff rest (r, c) y).mp hs
          simp [headMode, hm, sliceAct, sliceEmb, φ, swapFin_invol, hrc, Relation.EqvGen.refl]
        | inr w =>
          have hw := (splitTop_eq_inr_iff rest (r, c) w).mp hs
          rcases hw with ⟨rfl, hw2⟩
          rw [horizInv_cons_inr_int p M r c (r, c) hs]
          have hrest : horizInv rest (stepSwapP k i hi p) M' (r, c) = internalInv rest M' (r, c) :=
            horizInv_of_not_top rest _ M' hw2
          simpa [φ, tailMode, M', ← hrest] using eqv_horiz (t := rest) (p := stepSwapP k i hi p)
            (M := M') (r, c)
  · intro u v huv
    rcases huv with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · cases hs : splitTop rest u with
      | inl y =>
        have hu := (splitTop_eq_inl_iff rest u y).mp hs
        rw [hu, horizInv_topPort_false]
        let x : Fin k := swapFin i hi y
        let px : Fin k := ⟨p.fn x.val, p.lt x.val x.isLt⟩
        have h1 : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl x, true) := by
          dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
          simp [headMode, hm, sliceAct, sliceEmb, x]
        have h2 : vertInv ((Sum.inl x : Port t), true) = (Sum.inl x, false) := rfl
        have h3 : horizInv t p M (Sum.inl x, false) = (Sum.inl px, false) := rfl
        have h4 : vertInv ((Sum.inl px : Port t), false) = (Sum.inl px, true) := rfl
        have h5 : horizInv t p M (Sum.inl px, true) =
            emb (topPort rest ⟨(stepSwapP k i hi p).fn y.val,
              (stepSwapP k i hi p).lt y.val y.isLt⟩, false) := by
          dsimp only [t, emb]; rw [horizInv_cons_inl_true]
          simp only [headMode, hm, sliceAct, sliceEmb, Prod.mk.injEq, Sum.inr.injEq, and_true]
          congr 1; apply Fin.ext
          have hsw1 : x.val =
              if y.val = i then i + 1 else if y.val = i + 1 then i else y.val := by
            unfold x swapFin; split_ifs <;> rfl
          have hsw2 : (swapFin i hi px).val =
              if px.val = i then i + 1 else if px.val = i + 1 then i else px.val := by
            unfold swapFin; split_ifs <;> rfl
          rw [hsw2]
          simp only [stepSwapP, stepSwap, px, hsw1]
        exact Relation.EqvGen.trans _ _ _ (h1 ▸ eqv_horiz _)
          (Relation.EqvGen.trans _ _ _ (h2 ▸ eqv_vert _)
            (Relation.EqvGen.trans _ _ _ (h3 ▸ eqv_horiz _)
              (Relation.EqvGen.trans _ _ _ (h4 ▸ eqv_vert _) (h5 ▸ eqv_horiz _))))
      | inr w =>
        have hw := (splitTop_eq_inr_iff rest u w).mp hs
        rcases hw with ⟨hweq, hw2⟩; subst w
        have h1 : horizInv t p M (emb u) = emb (horizInv rest (stepSwapP k i hi p) M' u) := by
          rw [horizInv_of_not_top rest _ M' hw2]
          cases u with | mk r c =>
            dsimp only [t, emb]
            rw [horizInv_cons_inr_int p M r c (r, c) hs]; rfl
        rw [← h1]; exact eqv_horiz _

lemma numComp_graphRel_cross_cc {pos : Bool} {k i : ℕ} (hi : i + 2 ≤ k) (rest : MorseTangle k 0)
    (p : Pairing k) (M : CrossingIdx (.cons (.cross pos k i hi) rest) → CrossMode)
    (hm : M (Sum.inl ()) = .cc) :
    numComp (graphRel (.cons (.cross pos k i hi) rest) p M) =
      let r := stepCapCupP k i hi p
      numComp (graphRel rest r.1 (fun c => M (Sum.inr c))) + if r.2 then 1 else 0 := by
  let t := MorseTangle.cons (.cross pos k i hi) rest
  let M' := fun c => M (Sum.inr c)
  let emb : Port rest × Bool → Port (.cons (.cross pos k i hi) rest) × Bool :=
    fun (r, c) => (Sum.inr r, c)
  have hi0 : i < k := by omega
  have hi1 : i + 1 < k := by omega
  by_cases hcl : p.fn i = i + 1
  · have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i hi0]
    have hr2 : (stepCapCupP k i hi p).2 = true := by simp [stepCapCupP, hcl]
    have hr1 : (stepCapCupP k i hi p).1 = p := by
      apply Pairing.ext; intro x _; simp [stepCapCupP, stepCapCupFn, hcl]
    simp only [hr2, hr1, ↓reduceIte]
    let φ : Port (.cons (.cross pos k i hi) rest) × Bool → Option (Port rest × Bool)
      | (Sum.inr r, c) => some (r, c)
      | (Sum.inl x, _) => if x.val = i ∨ x.val = i + 1 then none else some (topPort rest x, false)
    apply numComp_eq_succ_of_retract emb φ (Sum.inl ⟨i, hi0⟩, false)
      (fun _ => rfl) (by simp [φ])
    · intro u b hub
      cases u with | mk q c =>
      cases q with
      | inr r => simp only [φ, Option.some.injEq] at hub; subst hub; exact Relation.EqvGen.refl _
      | inl x =>
        simp only [φ] at hub
        split_ifs at hub with h01
        simp only [Option.some.injEq] at hub; subst hub
        push Not at h01
        have hstep : horizInv t p M (Sum.inl x, true) = emb (topPort rest x, false) := by
          dsimp only [t, emb]; rw [horizInv_cons_inl_true]
          simp [headMode, hm, sliceAct, h01.1, h01.2, sliceEmb]
        cases c with
        | true => rw [← hstep]; exact eqv_horiz _
        | false =>
          exact Relation.EqvGen.trans _ _ _ (eqv_vert (t := t) (p := p) (M := M) (Sum.inl x, false))
            (by change Relation.EqvGen _ (Sum.inl x, true) _; rw [← hstep]; exact eqv_horiz _)
    · intro u hu
      cases u with | mk q c =>
      cases q with
      | inr r => simp [φ] at hu
      | inl x =>
        simp only [φ] at hu
        split_ifs at hu with h01
        rcases h01 with h0 | h1
        · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
          cases c with
          | false => exact Relation.EqvGen.refl _
          | true => exact eqv_vert (t := t) (p := p) (M := M) (Sum.inl ⟨i, hi0⟩, true)
        · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
          have hhoriz : horizInv t p M (Sum.inl ⟨i + 1, hi1⟩, false) =
              (Sum.inl ⟨i, hi0⟩, false) := by
            dsimp only [t]; rw [horizInv_cons_inl_false]
            congr 1; congr 1; exact Fin.ext hpi1
          cases c with
          | false => rw [← hhoriz]; exact eqv_horiz _
          | true =>
            exact Relation.EqvGen.trans _ _ _
              (eqv_vert (t := t) (p := p) (M := M) (Sum.inl ⟨i + 1, hi1⟩, true))
              (by change Relation.EqvGen _ (Sum.inl (⟨i + 1, hi1⟩ : Fin k), false) _
                  rw [← hhoriz]; exact eqv_horiz _)
    · intro u v huv
      rcases huv with rfl | rfl
      · cases u with | mk q c =>
        cases q with
        | inr r => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        | inl x => simp only [vertInv, φ]; split_ifs <;> simp [OptEqv, Relation.EqvGen.refl]
      · cases u with | mk q c =>
        cases q with
        | inl x =>
          cases c with
          | false =>
            rw [horizInv_cons_inl_false]
            by_cases h0 : x.val = i
            · simp [φ, h0, hcl, OptEqv]
            · by_cases h1 : x.val = i + 1
              · simp [φ, h1, hpi1, OptEqv]
              · have hpx0 : p.fn x.val ≠ i := fun h => h1 (p.fn_inj (h.trans hpi1.symm))
                have hpx1 : p.fn x.val ≠ i + 1 := fun h => h0 (p.fn_inj (h.trans hcl.symm))
                simp only [φ, h0, h1, hpx0, hpx1, or_self, ↓reduceIte, OptEqv]
                have hstep : horizInv rest p M' (topPort rest x, false) =
                    (topPort rest ⟨p.fn x.val, p.lt x.val x.isLt⟩, false) :=
                  horizInv_topPort_false rest p M' x
                rw [← hstep]; exact eqv_horiz _
          | true =>
            rw [horizInv_cons_inl_true]
            by_cases h0 : x.val = i
            · simp [headMode, hm, sliceAct, sliceEmb, φ, h0, OptEqv]
            · by_cases h1 : x.val = i + 1
              · simp [headMode, hm, sliceAct, sliceEmb, φ, h1, OptEqv]
              · simp [headMode, hm, sliceAct, sliceEmb, φ, h0, h1, OptEqv, Relation.EqvGen.refl]
        | inr r =>
          cases hs : splitTop rest (r, c) with
          | inl y =>
            rw [horizInv_cons_inr_top p M r c y hs]
            have hrc := (splitTop_eq_inl_iff rest (r, c) y).mp hs
            simp only [headMode, hm, sliceAct]
            split_ifs with h0 h1
            · dsimp only [φ]; rw [hrc]
              have hstep : horizInv rest p M' (topPort rest y, false) =
                  (topPort rest ⟨i + 1, hi1⟩, false) := by
                rw [horizInv_topPort_false]; congr 1; congr 1; apply Fin.ext; simp [h0, hcl]
              simpa [sliceEmb, φ, OptEqv, ← hstep] using eqv_horiz (t := rest) (p := p) (M := M')
                (topPort rest y, false)
            · dsimp only [φ]; rw [hrc]
              have hstep : horizInv rest p M' (topPort rest y, false) =
                  (topPort rest ⟨i, hi0⟩, false) := by
                rw [horizInv_topPort_false]; congr 1; congr 1; apply Fin.ext; simp [h1, hpi1]
              simpa [sliceEmb, φ, OptEqv, ← hstep] using eqv_horiz (t := rest) (p := p) (M := M')
                (topPort rest y, false)
            · simp [sliceEmb, φ, h0, h1, hrc, OptEqv, Relation.EqvGen.refl]
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, c) w).mp hs
            rcases hw with ⟨rfl, hw2⟩
            rw [horizInv_cons_inr_int p M r c (r, c) hs]
            have hrest : horizInv rest p M' (r, c) = internalInv rest M' (r, c) :=
              horizInv_of_not_top rest p M' hw2
            simpa [φ, tailMode, M', OptEqv, ← hrest] using eqv_horiz (t := rest) (p := p)
              (M := M') (r, c)
    · intro u v huv
      rcases huv with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · cases hs : splitTop rest u with
        | inl y =>
          have hu := (splitTop_eq_inl_iff rest u y).mp hs
          rw [hu, horizInv_topPort_false]
          by_cases h0 : y.val = i
          · have h1 : horizInv t p M (emb (topPort rest y, false)) =
                emb (topPort rest ⟨p.fn y.val, p.lt y.val y.isLt⟩, false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
              simp only [headMode, hm, sliceAct, h0, ↓reduceIte, sliceEmb, Prod.mk.injEq,
                Sum.inr.injEq, and_true]
              congr 1; apply Fin.ext; simp [hcl]
            rw [← h1]; exact eqv_horiz _
          · by_cases h1 : y.val = i + 1
            · have h2 : horizInv t p M (emb (topPort rest y, false)) =
                  emb (topPort rest ⟨p.fn y.val, p.lt y.val y.isLt⟩, false) := by
                dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
                simp only [headMode, hm, sliceAct, h1, show i + 1 ≠ i by omega, ↓reduceIte,
                  sliceEmb, Prod.mk.injEq, Sum.inr.injEq, and_true]
                congr 1; apply Fin.ext; simp [hpi1]
              rw [← h2]; exact eqv_horiz _
            · let py : Fin k := ⟨p.fn y.val, p.lt y.val y.isLt⟩
              have hpy0 : p.fn y.val ≠ i := fun h => h1 (p.fn_inj (h.trans hpi1.symm))
              have hpy1 : p.fn y.val ≠ i + 1 := fun h => h0 (p.fn_inj (h.trans hcl.symm))
              have ha : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl y, true) := by
                dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
                simp [headMode, hm, sliceAct, h0, h1, sliceEmb]
              have hb : vertInv ((Sum.inl y : Port t), true) = (Sum.inl y, false) := rfl
              have hc : horizInv t p M (Sum.inl y, false) = (Sum.inl py, false) := rfl
              have hd : vertInv ((Sum.inl py : Port t), false) = (Sum.inl py, true) := rfl
              have he : horizInv t p M (Sum.inl py, true) = emb (topPort rest py, false) := by
                dsimp only [t, emb]; rw [horizInv_cons_inl_true]
                simp [headMode, hm, sliceAct, hpy0, hpy1, sliceEmb, py]
              exact Relation.EqvGen.trans _ _ _ (ha ▸ eqv_horiz _)
                (Relation.EqvGen.trans _ _ _ (hb ▸ eqv_vert _)
                  (Relation.EqvGen.trans _ _ _ (hc ▸ eqv_horiz _)
                    (Relation.EqvGen.trans _ _ _ (hd ▸ eqv_vert _) (he ▸ eqv_horiz _))))
        | inr w =>
          have hw := (splitTop_eq_inr_iff rest u w).mp hs
          rcases hw with ⟨hweq, hw2⟩; subst w
          have h1 : horizInv t p M (emb u) = emb (horizInv rest p M' u) := by
            rw [horizInv_of_not_top rest p M' hw2]
            cases u with | mk r c =>
              dsimp only [t, emb]
              rw [horizInv_cons_inr_int p M r c (r, c) hs]; rfl
          rw [← h1]; exact eqv_horiz _
  · -- Case `p.fn i ≠ i + 1` (no closed loop)
    have hr2 : (stepCapCupP k i hi p).2 = false := by simp [stepCapCupP, hcl]
    simp only [hr2, Bool.false_eq_true, ↓reduceIte, add_zero]
    have ha0 : p.fn i ≠ i := p.ne i hi0
    have hb1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) hi1
    have hb0 : p.fn (i + 1) ≠ i := fun h => by
      have := p.invol (i + 1) hi1; rw [h] at this; exact hcl this
    have hab : p.fn (i + 1) ≠ p.fn i := fun h => by have := p.fn_inj h; omega
    let aFin : Fin k := ⟨p.fn i, p.lt i hi0⟩
    let bFin : Fin k := ⟨p.fn (i + 1), p.lt (i + 1) hi1⟩
    let φ : Port (.cons (.cross pos k i hi) rest) × Bool → Port rest × Bool
      | (Sum.inr r, c) => (r, c)
      | (Sum.inl x, _) =>
        if x.val = i then (topPort rest aFin, false)
        else if x.val = i + 1 then (topPort rest bFin, false)
        else (topPort rest x, false)
    apply numComp_eq_of_retract emb φ (fun _ => rfl)
    · intro u
      cases u with | mk q c =>
      cases q with
      | inr r => exact Relation.EqvGen.refl _
      | inl x =>
        have hfrom_false : Relation.EqvGen (graphRel t p M) (Sum.inl x, false) (emb (φ (Sum.inl x,
          false))) := by
          simp only [φ]
          split_ifs with h0 h1
          · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
            have h1' : horizInv t p M (Sum.inl ⟨i, hi0⟩, false) = (Sum.inl aFin, false) := rfl
            have h2' : vertInv ((Sum.inl aFin : Port t), false) = (Sum.inl aFin, true) := rfl
            have h3' : horizInv t p M (Sum.inl aFin, true) = emb (topPort rest aFin, false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inl_true]
              simp [headMode, hm, sliceAct, ha0, hcl, sliceEmb, aFin]
            exact Relation.EqvGen.trans _ _ _ (h1' ▸ eqv_horiz _)
              (Relation.EqvGen.trans _ _ _ (h2' ▸ eqv_vert _) (h3' ▸ eqv_horiz _))
          · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
            have h1' : horizInv t p M (Sum.inl ⟨i + 1, hi1⟩, false) = (Sum.inl bFin, false) := rfl
            have h2' : vertInv ((Sum.inl bFin : Port t), false) = (Sum.inl bFin, true) := rfl
            have h3' : horizInv t p M (Sum.inl bFin, true) = emb (topPort rest bFin, false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inl_true]
              simp [headMode, hm, sliceAct, hb0, hb1, sliceEmb, bFin]
            exact Relation.EqvGen.trans _ _ _ (h1' ▸ eqv_horiz _)
              (Relation.EqvGen.trans _ _ _ (h2' ▸ eqv_vert _) (h3' ▸ eqv_horiz _))
          · have h1' : vertInv ((Sum.inl x : Port t), false) = (Sum.inl x, true) := rfl
            have h2' : horizInv t p M (Sum.inl x, true) = emb (topPort rest x, false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inl_true]
              simp [headMode, hm, sliceAct, h0, h1, sliceEmb]
            exact Relation.EqvGen.trans _ _ _ (h1' ▸ eqv_vert _) (h2' ▸ eqv_horiz _)
        cases c with
        | false => exact hfrom_false
        | true =>
          exact Relation.EqvGen.trans _ _ _
            (eqv_vert (t := t) (p := p) (M := M) (Sum.inl x, true)) hfrom_false
    · intro u v huv
      rcases huv with rfl | rfl
      · cases u with | mk q c =>
        cases q with
        | inr r => exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        | inl x => cases c <;> exact Relation.EqvGen.refl _
      · cases u with | mk q c =>
        cases q with
        | inl x =>
          cases c with
          | false =>
            rw [horizInv_cons_inl_false]
            by_cases h0 : x.val = i
            · simp [φ, h0, ha0, hcl, aFin, Relation.EqvGen.refl]
            · by_cases h1 : x.val = i + 1
              · simp [φ, h1, hb0, hb1, bFin, Relation.EqvGen.refl]
              · by_cases hxa : x.val = p.fn i
                · have hx_eq : x = aFin := Fin.ext hxa
                  simp [φ, hx_eq, aFin, ha0, hcl, p.invol i hi0, Relation.EqvGen.refl]
                · by_cases hxb : x.val = p.fn (i + 1)
                  · have hx_eq : x = bFin := Fin.ext hxb
                    simp [φ, hx_eq, bFin, hb0, hb1, p.invol (i + 1) hi1,
                      Relation.EqvGen.refl]
                  · have hpx0 : p.fn x.val ≠ i :=
                    fun h => hxa (p.fn_inj (h.trans (p.invol i hi0).symm))
                    have hpx1 : p.fn x.val ≠ i + 1 := fun h =>
                      hxb (p.fn_inj (h.trans (p.invol (i + 1) hi1).symm))
                    simp only [φ, h0, h1, hpx0, hpx1, ↓reduceIte]
                    have hstep : horizInv rest (stepCapCupP k i hi p).1 M' (topPort rest x, false) =
                        (topPort rest ⟨p.fn x.val, p.lt x.val x.isLt⟩, false) := by
                      rw [horizInv_topPort_false]
                      congr 1; congr 1; apply Fin.ext
                      simp [stepCapCupP, stepCapCupFn, hcl, h0, h1, hxa, hxb]
                    rw [← hstep]; exact eqv_horiz _
          | true =>
            rw [horizInv_cons_inl_true]
            by_cases h0 : x.val = i
            · simp only [headMode, hm, sliceAct, sliceEmb, φ, h0, show i + 1 ≠ i by omega,
                ↓reduceIte]
              have hstep : horizInv rest (stepCapCupP k i hi p).1 M' (topPort rest aFin, false) =
                  (topPort rest bFin, false) := by
                rw [horizInv_topPort_false]
                congr 1; congr 1; apply Fin.ext
                simp [stepCapCupP, stepCapCupFn, hcl, ha0, aFin, bFin]
              rw [← hstep]; exact eqv_horiz _
            · by_cases h1 : x.val = i + 1
              · simp only [headMode, hm, sliceAct, sliceEmb, φ, h1, show i + 1 ≠ i by omega,
                  ↓reduceIte]
                have hstep : horizInv rest (stepCapCupP k i hi p).1 M' (topPort rest bFin, false) =
                    (topPort rest aFin, false) := by
                  rw [horizInv_topPort_false]
                  congr 1; congr 1; apply Fin.ext
                  simp [stepCapCupP, stepCapCupFn, hcl, hb0, hb1, hab, aFin, bFin]
                rw [← hstep]; exact eqv_horiz _
              · simp [headMode, hm, sliceAct, sliceEmb, φ, h0, h1, Relation.EqvGen.refl]
        | inr r =>
          cases hs : splitTop rest (r, c) with
          | inl y =>
            rw [horizInv_cons_inr_top p M r c y hs]
            have hrc := (splitTop_eq_inl_iff rest (r, c) y).mp hs
            simp only [headMode, hm, sliceAct]
            split_ifs with h0 h1
            · dsimp only [φ]; rw [hrc]
              have hstep : horizInv rest (stepCapCupP k i hi p).1 M' (topPort rest y, false) =
                  (topPort rest ⟨i + 1, hi1⟩, false) := by
                rw [horizInv_topPort_false]; congr 1; congr 1; apply Fin.ext
                simp [stepCapCupP, stepCapCupFn, hcl, h0]
              simpa [sliceEmb, φ, ← hstep] using eqv_horiz (t := rest)
                (p := (stepCapCupP k i hi p).1) (M := M') (topPort rest y, false)
            · dsimp only [φ]; rw [hrc]
              have hstep : horizInv rest (stepCapCupP k i hi p).1 M' (topPort rest y, false) =
                  (topPort rest ⟨i, hi0⟩, false) := by
                rw [horizInv_topPort_false]; congr 1; congr 1; apply Fin.ext
                simp [stepCapCupP, stepCapCupFn, hcl, h1]
              simpa [sliceEmb, φ, ← hstep] using eqv_horiz (t := rest)
                (p := (stepCapCupP k i hi p).1) (M := M') (topPort rest y, false)
            · simp [sliceEmb, φ, h0, h1, hrc, Relation.EqvGen.refl]
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, c) w).mp hs
            rcases hw with ⟨rfl, hw2⟩
            rw [horizInv_cons_inr_int p M r c (r, c) hs]
            have hrest : horizInv rest (stepCapCupP k i hi p).1 M' (r, c) =
              internalInv rest M' (r, c) :=
              horizInv_of_not_top rest _ M' hw2
            simpa [φ, tailMode, M', ← hrest] using eqv_horiz (t := rest) (p :=
              (stepCapCupP k i hi p).1)
              (M := M') (r, c)
    · intro u v huv
      rcases huv with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · cases hs : splitTop rest u with
        | inl y =>
          have hu := (splitTop_eq_inl_iff rest u y).mp hs
          rw [hu, horizInv_topPort_false]
          by_cases h0 : y.val = i
          · have h1 : horizInv t p M (emb (topPort rest y, false)) =
                emb (topPort rest ⟨(stepCapCupP k i hi p).1.fn y.val,
                  (stepCapCupP k i hi p).1.lt y.val y.isLt⟩, false) := by
              dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
              simp only [headMode, hm, sliceAct, h0, ↓reduceIte, sliceEmb, Prod.mk.injEq,
                Sum.inr.injEq, and_true]
              congr 1; apply Fin.ext; simp [stepCapCupP, stepCapCupFn, hcl]
            rw [← h1]; exact eqv_horiz _
          · by_cases h1 : y.val = i + 1
            · have h2 : horizInv t p M (emb (topPort rest y, false)) =
                  emb (topPort rest ⟨(stepCapCupP k i hi p).1.fn y.val,
                    (stepCapCupP k i hi p).1.lt y.val y.isLt⟩, false) := by
                dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
                simp only [headMode, hm, sliceAct, h1, show i + 1 ≠ i by omega, ↓reduceIte,
                  sliceEmb, Prod.mk.injEq, Sum.inr.injEq, and_true]
                congr 1; apply Fin.ext; simp [stepCapCupP, stepCapCupFn, hcl]
              rw [← h2]; exact eqv_horiz _
            · by_cases hya : y.val = p.fn i
              · have ha : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl y, true) := by
                  dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
                  simp [headMode, hm, sliceAct, h0, h1, sliceEmb]
                have hb : vertInv ((Sum.inl y : Port t), true) = (Sum.inl y, false) := rfl
                have hc : horizInv t p M (Sum.inl y, false) = (Sum.inl ⟨i, hi0⟩, false) := by
                  dsimp only [t]; rw [horizInv_cons_inl_false]
                  congr 1; congr 1; exact Fin.ext (by simp [hya, p.invol i hi0])
                have hd : vertInv ((Sum.inl ⟨i, hi0⟩ : Port t), false) =
                  (Sum.inl ⟨i, hi0⟩, true) := rfl
                have he : horizInv t p M (Sum.inl ⟨i, hi0⟩, true) =
                    (Sum.inl ⟨i + 1, hi1⟩, true) := by
                  dsimp only [t]; rw [horizInv_cons_inl_true]
                  simp [headMode, hm, sliceAct, sliceEmb]
                have hf : vertInv ((Sum.inl ⟨i + 1, hi1⟩ : Port t), true) =
                    (Sum.inl ⟨i + 1, hi1⟩, false) := rfl
                have hg : horizInv t p M (Sum.inl ⟨i + 1, hi1⟩, false) =
                    (Sum.inl bFin, false) := rfl
                have hh : vertInv ((Sum.inl bFin : Port t), false) = (Sum.inl bFin, true) := rfl
                have hk : horizInv t p M (Sum.inl bFin, true) =
                    emb (topPort rest ⟨(stepCapCupP k i hi p).1.fn y.val,
                      (stepCapCupP k i hi p).1.lt y.val y.isLt⟩, false) := by
                  dsimp only [t, emb]; rw [horizInv_cons_inl_true]
                  simp only [headMode, hm, sliceAct, hb0, hb1, ↓reduceIte, sliceEmb, Prod.mk.injEq,
                    Sum.inr.injEq, and_true, bFin]
                  congr 1; apply Fin.ext
                  dsimp only [stepCapCupP, stepCapCupFn]
                  rw [if_neg hcl, if_neg h0, if_neg h1, if_pos hya]
                exact Relation.EqvGen.trans _ _ _ (ha ▸ eqv_horiz _)
                  (Relation.EqvGen.trans _ _ _ (hb ▸ eqv_vert _)
                    (Relation.EqvGen.trans _ _ _ (hc ▸ eqv_horiz _)
                      (Relation.EqvGen.trans _ _ _ (hd ▸ eqv_vert _)
                        (Relation.EqvGen.trans _ _ _ (he ▸ eqv_horiz _)
                          (Relation.EqvGen.trans _ _ _ (hf ▸ eqv_vert _)
                            (Relation.EqvGen.trans _ _ _ (hg ▸ eqv_horiz _)
                              (Relation.EqvGen.trans _ _ _ (hh ▸ eqv_vert _)
                                (hk ▸ eqv_horiz _))))))))
              · by_cases hyb : y.val = p.fn (i + 1)
                · have ha : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl y, true) := by
                    dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
                    simp [headMode, hm, sliceAct, h0, h1, sliceEmb]
                  have hb : vertInv ((Sum.inl y : Port t), true) = (Sum.inl y, false) := rfl
                  have hc : horizInv t p M (Sum.inl y, false) = (Sum.inl ⟨i + 1, hi1⟩, false) := by
                    dsimp only [t]; rw [horizInv_cons_inl_false]
                    congr 1; congr 1; exact Fin.ext (by simp [hyb, p.invol (i + 1) hi1])
                  have hd : vertInv ((Sum.inl ⟨i + 1, hi1⟩ : Port t), false) =
                      (Sum.inl ⟨i + 1, hi1⟩, true) := rfl
                  have he : horizInv t p M (Sum.inl ⟨i + 1, hi1⟩, true) =
                      (Sum.inl ⟨i, hi0⟩, true) := by
                    dsimp only [t]; rw [horizInv_cons_inl_true]
                    simp [headMode, hm, sliceAct, sliceEmb]
                  have hf : vertInv ((Sum.inl ⟨i, hi0⟩ : Port t), true) =
                      (Sum.inl ⟨i, hi0⟩, false) := rfl
                  have hg : horizInv t p M (Sum.inl ⟨i, hi0⟩, false) =
                      (Sum.inl aFin, false) := rfl
                  have hh : vertInv ((Sum.inl aFin : Port t), false) = (Sum.inl aFin, true) := rfl
                  have hk : horizInv t p M (Sum.inl aFin, true) =
                      emb (topPort rest ⟨(stepCapCupP k i hi p).1.fn y.val,
                        (stepCapCupP k i hi p).1.lt y.val y.isLt⟩, false) := by
                    dsimp only [t, emb]; rw [horizInv_cons_inl_true]
                    simp only [headMode, hm, sliceAct, ha0, hcl, ↓reduceIte, sliceEmb,
                      Prod.mk.injEq,
                      Sum.inr.injEq, and_true, aFin]
                    congr 1; apply Fin.ext
                    dsimp only [stepCapCupP, stepCapCupFn]
                    rw [if_neg hcl, if_neg h0, if_neg h1, if_neg hya, if_pos hyb]
                  exact Relation.EqvGen.trans _ _ _ (ha ▸ eqv_horiz _)
                    (Relation.EqvGen.trans _ _ _ (hb ▸ eqv_vert _)
                      (Relation.EqvGen.trans _ _ _ (hc ▸ eqv_horiz _)
                        (Relation.EqvGen.trans _ _ _ (hd ▸ eqv_vert _)
                          (Relation.EqvGen.trans _ _ _ (he ▸ eqv_horiz _)
                            (Relation.EqvGen.trans _ _ _ (hf ▸ eqv_vert _)
                              (Relation.EqvGen.trans _ _ _ (hg ▸ eqv_horiz _)
                                (Relation.EqvGen.trans _ _ _ (hh ▸ eqv_vert _)
                                  (hk ▸ eqv_horiz _))))))))
                · let py : Fin k := ⟨p.fn y.val, p.lt y.val y.isLt⟩
                  have hpy0 : p.fn y.val ≠ i := fun h =>
                    hya (p.fn_inj (h.trans (p.invol i hi0).symm))
                  have hpy1 : p.fn y.val ≠ i + 1 := fun h =>
                    hyb (p.fn_inj (h.trans (p.invol (i + 1) hi1).symm))
                  have ha : horizInv t p M (emb (topPort rest y, false)) = (Sum.inl y, true) := by
                    dsimp only [t, emb]; rw [horizInv_cons_inr_topPort]
                    simp [headMode, hm, sliceAct, h0, h1, sliceEmb]
                  have hb : vertInv ((Sum.inl y : Port t), true) = (Sum.inl y, false) := rfl
                  have hc : horizInv t p M (Sum.inl y, false) = (Sum.inl py, false) := rfl
                  have hd : vertInv ((Sum.inl py : Port t), false) = (Sum.inl py, true) := rfl
                  have he : horizInv t p M (Sum.inl py, true) =
                      emb (topPort rest ⟨(stepCapCupP k i hi p).1.fn y.val,
                        (stepCapCupP k i hi p).1.lt y.val y.isLt⟩, false) := by
                    dsimp only [t, emb]; rw [horizInv_cons_inl_true]
                    simp only [headMode, hm, sliceAct, hpy0, hpy1, ↓reduceIte, sliceEmb,
                      Prod.mk.injEq, Sum.inr.injEq, and_true, py]
                    congr 1; apply Fin.ext
                    dsimp only [stepCapCupP, stepCapCupFn]
                    rw [if_neg hcl, if_neg h0, if_neg h1, if_neg hya, if_neg hyb]
                  exact Relation.EqvGen.trans _ _ _ (ha ▸ eqv_horiz _)
                    (Relation.EqvGen.trans _ _ _ (hb ▸ eqv_vert _)
                      (Relation.EqvGen.trans _ _ _ (hc ▸ eqv_horiz _)
                        (Relation.EqvGen.trans _ _ _ (hd ▸ eqv_vert _) (he ▸ eqv_horiz _))))
        | inr w =>
          have hw := (splitTop_eq_inr_iff rest u w).mp hs
          rcases hw with ⟨hweq, hw2⟩; subst w
          have h1 : horizInv t p M (emb u) = emb (horizInv rest (stepCapCupP k i hi p).1 M' u) := by
            rw [horizInv_of_not_top rest _ M' hw2]
            cases u with | mk r c =>
              dsimp only [t, emb]
              rw [horizInv_cons_inr_int p M r c (r, c) hs]; rfl
          rw [← h1]; exact eqv_horiz _

-- Exact match between `State.trace` / `traceComponents` and `numComp (graphRel ...)`

def stateMode : ∀ {a b : ℕ} {t : MorseTangle a b}, State t → (CrossingIdx t → CrossMode)
  | _, _, _, .nil _ => Empty.elim
  | _, _, _, .cup (rest := rest) _ s => @stateMode _ _ rest s
  | _, _, _, .cap (rest := rest) _ s => @stateMode _ _ rest s
  | _, _, _, .cross (pos := pos) (rest := rest) _ choice s =>
    fun
    | Sum.inl () => if choice == pos then .id else .cc
    | Sum.inr c => @stateMode _ _ rest s c

lemma stateTrace_eq_numComp_aux {a b : ℕ} {t : MorseTangle a b} (hb : b = 0)
    (s : State t) (p : Pairing a) (c : ℕ) :
    (s.trace p c).2 = c + numComp (graphRel t p (stateMode s)) := by
  induction s generalizing c with
  | nil k =>
    subst hb
    have h0 : numComp (graphRel (.nil 0) p (stateMode (.nil 0))) = 0 := by
      classical
      unfold numComp
      have : IsEmpty (Quotient (Relation.EqvGen.setoid (graphRel (.nil 0) p (stateMode
        (.nil 0))))) :=
        ⟨fun q => by obtain ⟨⟨x, _⟩, rfl⟩ := Quotient.exists_rep q; exact Fin.elim0 x⟩
      exact Fintype.card_eq_zero
    simp [State.trace, h0]
  | @cup k i d hi rest s ih =>
    subst hb
    simp only [State.trace]
    rw [ih rfl (stepCupP k i hi p) c, numComp_graphRel_cup]; rfl
  | @cap k i d hi rest s ih =>
    subst hb
    simp only [State.trace]
    rw [ih rfl (stepCapP k i hi p).1, numComp_graphRel_cap]
    dsimp only
    change (if (stepCapP k i hi p).2 = true then c + 1 else c) +
        numComp (graphRel rest (stepCapP k i hi p).1 (stateMode s)) =
      c + (numComp (graphRel rest (stepCapP k i hi p).1 (stateMode s)) +
        if (stepCapP k i hi p).2 = true then 1 else 0)
    split_ifs <;> omega
  | @cross pos k i d hi rest choice s ih =>
    subst hb
    simp only [State.trace]
    by_cases h : (choice == pos) = true
    · simp only [h, ↓reduceIte]
      rw [ih rfl p c,
        numComp_graphRel_cross_id hi _ p (stateMode (.cross hi choice s)) (by simp [stateMode, h])]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih rfl (stepCapCupP k i hi p).1,
        numComp_graphRel_cross_cc hi _ p (stateMode (.cross hi choice s)) (by simp [stateMode, h])]
      dsimp only
      change (if (stepCapCupP k i hi p).2 = true then c + 1 else c) +
          numComp (graphRel rest (stepCapCupP k i hi p).1 (stateMode s)) =
        c + (numComp (graphRel rest (stepCapCupP k i hi p).1 (stateMode s)) +
          if (stepCapCupP k i hi p).2 = true then 1 else 0)
      split_ifs <;> omega

lemma stateLoops_eq_numComp {D : LinkDiagram} (s : State D) :
    s.loops = numComp (graphRel D Pairing.empty (stateMode s)) := by
  unfold State.loops
  rw [stateTrace_eq_numComp_aux rfl s Pairing.empty 0, zero_add]

lemma traceComponents_eq_numComp_aux {a b : ℕ} (t : MorseTangle a b) (hb : b = 0)
    (p : Pairing a) (c : ℕ) :
    (traceComponents t p.fn c).2 = c + numComp (graphRel t p (fun _ => .swap)) := by
  induction t generalizing c with
  | nil _ =>
    subst hb
    have h0 : numComp (graphRel (.nil 0) p (fun _ => .swap)) = 0 := by
      classical
      unfold numComp
      have : IsEmpty (Quotient (Relation.EqvGen.setoid (graphRel (.nil 0) p (fun _ => .swap)))) :=
        ⟨fun q => by obtain ⟨⟨x, _⟩, rfl⟩ := Quotient.exists_rep q; exact Fin.elim0 x⟩
      exact Fintype.card_eq_zero
    simp [traceComponents, h0]
  | @cons a b d s rest ih =>
    subst hb
    cases s with
    | cup _ i hi =>
      simp only [traceComponents, stepSlice]
      rw [numComp_graphRel_cup]
      exact ih rfl (stepCupP a i hi p) c
    | cap _ i hi =>
      simp only [traceComponents, stepSlice]
      have hfn : (stepCap i p.fn c).1 = (stepCapP b i hi p).1.fn := by
        funext x
        by_cases hcl : p.fn i = i + 1 <;>
          simp [stepCap, stepCapP, hcl]
      have hc : (stepCap i p.fn c).2 = if (stepCapP b i hi p).2 then c + 1 else c := by
        by_cases hcl : p.fn i = i + 1 <;> simp [stepCap, stepCapP, hcl]
      rw [hfn, hc, ih rfl (stepCapP b i hi p).1, numComp_graphRel_cap]
      dsimp only
      change (if (stepCapP b i hi p).2 = true then c + 1 else c) +
          numComp (graphRel rest (stepCapP b i hi p).1 (fun _ => .swap)) =
        c + (numComp (graphRel rest (stepCapP b i hi p).1 (fun _ => .swap)) +
          if (stepCapP b i hi p).2 = true then 1 else 0)
      split_ifs <;> omega
    | cross pos _ i hi =>
      simp only [traceComponents, stepSlice]
      rw [numComp_graphRel_cross_swap hi rest p (fun _ => .swap) rfl]
      exact ih rfl (stepSwapP a i hi p) c

lemma componentCount_eq_numComp (D : LinkDiagram) :
    componentCount D = numComp (graphRel D Pairing.empty (fun _ => .swap)) := by
  unfold componentCount
  have : id = Pairing.empty.fn := rfl
  rw [this, traceComponents_eq_numComp_aux D rfl Pairing.empty 0, zero_add]

end HalfPortGraph
section KauffmanSpanBound

-- Single-crossing flip lemmas on closed link diagrams `D : LinkDiagram`

lemma horizInv_empty_eq_internal (D : LinkDiagram) (M : CrossingIdx D → CrossMode)
    (u : Port D × Bool) : horizInv D Pairing.empty M u = internalInv D M u :=
  horizInv_of_not_top D Pairing.empty M (fun x => Fin.elim0 x)

lemma eqvGen_graphRel_update_id (D : LinkDiagram) (M : CrossingIdx D → CrossMode)
    (c : CrossingIdx D) (hdel : M c = .del) (u v : Port D × Bool) :
    let r := crossPorts D c
    Relation.EqvGen (graphRel D Pairing.empty (Function.update M c .id)) u v ↔
      Relation.EqvGen (addEdge (addEdge
        (graphRel D Pairing.empty M) r.1 r.2.2.1) r.2.1 r.2.2.2) u v := by
  intro r
  have h1 := internalInv_on_crossPorts D (Function.update M c .id) c
  simp only [Function.update_self] at h1
  have h0 := internalInv_on_crossPorts D M c
  simp only [hdel] at h0
  constructor
  · intro huv
    induction huv with
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Or.inl rfl)))
      · rw [horizInv_empty_eq_internal]
        by_cases ha1 : a = r.1
        · subst ha1; rw [h1.1]
          exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · by_cases ha2 : a = r.2.1
          · subst ha2; rw [h1.2.2.1]
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
          · by_cases ha3 : a = r.2.2.1
            · subst ha3; rw [h1.2.1]
              exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
            · by_cases ha4 : a = r.2.2.2
              · subst ha4; rw [h1.2.2.2]
                exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
              · rw [internalInv_update_outside D M c .id a ha1 ha2 ha3 ha4,
                  ← horizInv_empty_eq_internal]
                exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Or.inr rfl)))
  · intro huv
    induction huv with
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel a b hab =>
      rcases hab with (hab | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · rcases hab with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · rw [horizInv_empty_eq_internal]
          by_cases ha1 : a = r.1
          · subst ha1; rw [h0.1]; exact Relation.EqvGen.refl _
          · by_cases ha2 : a = r.2.1
            · subst ha2; rw [h0.2.1]; exact Relation.EqvGen.refl _
            · by_cases ha3 : a = r.2.2.1
              · subst ha3; rw [h0.2.2.1]; exact Relation.EqvGen.refl _
              · by_cases ha4 : a = r.2.2.2
                · subst ha4; rw [h0.2.2.2]; exact Relation.EqvGen.refl _
                · rw [← internalInv_update_outside D M c .id a ha1 ha2 ha3 ha4,
                    ← horizInv_empty_eq_internal]
                  exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · have : horizInv D Pairing.empty (Function.update M c .id) r.1 = r.2.2.1 := by
          rw [horizInv_empty_eq_internal]; exact h1.1
        rw [← this]; exact eqv_horiz _
      · have : horizInv D Pairing.empty (Function.update M c .id) r.2.1 = r.2.2.2 := by
          rw [horizInv_empty_eq_internal]; exact h1.2.2.1
        rw [← this]; exact eqv_horiz _

lemma eqvGen_graphRel_update_cc (D : LinkDiagram) (M : CrossingIdx D → CrossMode)
    (c : CrossingIdx D) (hdel : M c = .del) (u v : Port D × Bool) :
    let r := crossPorts D c
    Relation.EqvGen (graphRel D Pairing.empty (Function.update M c .cc)) u v ↔
      Relation.EqvGen (addEdge (addEdge
        (graphRel D Pairing.empty M) r.1 r.2.1) r.2.2.1 r.2.2.2) u v := by
  intro r
  have h1 := internalInv_on_crossPorts D (Function.update M c .cc) c
  simp only [Function.update_self] at h1
  have h0 := internalInv_on_crossPorts D M c
  simp only [hdel] at h0
  constructor
  · intro huv
    induction huv with
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Or.inl rfl)))
      · rw [horizInv_empty_eq_internal]
        by_cases ha1 : a = r.1
        · subst ha1; rw [h1.1]
          exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · by_cases ha2 : a = r.2.1
          · subst ha2; rw [h1.2.1]
            exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
          · by_cases ha3 : a = r.2.2.1
            · subst ha3; rw [h1.2.2.1]
              exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
            · by_cases ha4 : a = r.2.2.2
              · subst ha4; rw [h1.2.2.2]
                exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
              · rw [internalInv_update_outside D M c .cc a ha1 ha2 ha3 ha4,
                  ← horizInv_empty_eq_internal]
                exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Or.inr rfl)))
  · intro huv
    induction huv with
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel a b hab =>
      rcases hab with (hab | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · rcases hab with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · rw [horizInv_empty_eq_internal]
          by_cases ha1 : a = r.1
          · subst ha1; rw [h0.1]; exact Relation.EqvGen.refl _
          · by_cases ha2 : a = r.2.1
            · subst ha2; rw [h0.2.1]; exact Relation.EqvGen.refl _
            · by_cases ha3 : a = r.2.2.1
              · subst ha3; rw [h0.2.2.1]; exact Relation.EqvGen.refl _
              · by_cases ha4 : a = r.2.2.2
                · subst ha4; rw [h0.2.2.2]; exact Relation.EqvGen.refl _
                · rw [← internalInv_update_outside D M c .cc a ha1 ha2 ha3 ha4,
                    ← horizInv_empty_eq_internal]
                  exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · have : horizInv D Pairing.empty (Function.update M c .cc) r.1 = r.2.1 := by
          rw [horizInv_empty_eq_internal]; exact h1.1
        rw [← this]; exact eqv_horiz _
      · have : horizInv D Pairing.empty (Function.update M c .cc) r.2.2.1 = r.2.2.2 := by
          rw [horizInv_empty_eq_internal]; exact h1.2.2.1
        rw [← this]; exact eqv_horiz _

lemma eqvGen_mono {α : Type*} {R₁ R₂ : α → α → Prop}
    (h : ∀ x y, R₁ x y → Relation.EqvGen R₂ x y) {a b : α} (hab : Relation.EqvGen R₁ a b) :
    Relation.EqvGen R₂ a b := by
  induction hab with
  | rel x y hxy => exact h x y hxy
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma eqvGen_addEdge_inl {α : Type*} {R : α → α → Prop} {u v a b : α}
    (hab : Relation.EqvGen R a b) : Relation.EqvGen (addEdge R u v) a b :=
  eqvGen_mono (fun x y hxy => Relation.EqvGen.rel x y (Or.inl hxy)) hab

-- Universal 1-flip bound: flipping a crossing between `id` and `cc` changes `numComp` by ≤ 1

lemma one_flip_bound_id_cc (D : LinkDiagram) (M : CrossingIdx D → CrossMode) (c : CrossingIdx D) :
    let M_id := Function.update M c .id
    let M_cc := Function.update M c .cc
    numComp (graphRel D Pairing.empty M_id) ≤ numComp (graphRel D Pairing.empty M_cc) + 1 ∧
    numComp (graphRel D Pairing.empty M_cc) ≤ numComp (graphRel D Pairing.empty M_id) + 1 := by
  intro M_id M_cc
  let M₀ := Function.update M c .del
  have hM_id : M_id = Function.update M₀ c .id := by
    funext x; by_cases hx : x = c <;> simp [M_id, M₀, hx]
  have hM_cc : M_cc = Function.update M₀ c .cc := by
    funext x; by_cases hx : x = c <;> simp [M_cc, M₀, hx]
  let r := crossPorts D c
  let R_id := graphRel D Pairing.empty M_id
  let R_cc := graphRel D Pairing.empty M_cc
  let R_both := addEdge R_id r.1 r.2.1
  have hboth : ∀ u v, Relation.EqvGen R_both u v ↔
      Relation.EqvGen (addEdge R_cc r.1 r.2.2.1) u v := by
    intro u v
    have hid_iff : ∀ x y, Relation.EqvGen R_id x y ↔
        Relation.EqvGen (addEdge (addEdge
          (graphRel D Pairing.empty M₀) r.1 r.2.2.1) r.2.1 r.2.2.2) x y := by
      intro x y; dsimp only [R_id, r]; rw [hM_id]
      exact eqvGen_graphRel_update_id D M₀ c (by simp [M₀]) x y
    have hcc_iff : ∀ x y, Relation.EqvGen R_cc x y ↔
        Relation.EqvGen (addEdge (addEdge
          (graphRel D Pairing.empty M₀) r.1 r.2.1) r.2.2.1 r.2.2.2) x y := by
      intro x y; dsimp only [R_cc, r]; rw [hM_cc]
      exact eqvGen_graphRel_update_cc D M₀ c (by simp [M₀]) x y
    have h1 : Relation.EqvGen R_id r.1 r.2.2.1 :=
      (hid_iff _ _).mpr (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
    have h2 : Relation.EqvGen R_id r.2.1 r.2.2.2 :=
      (hid_iff _ _).mpr (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    have h3 : Relation.EqvGen R_cc r.1 r.2.1 :=
      (hcc_iff _ _).mpr (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
    have h4 : Relation.EqvGen R_cc r.2.2.1 r.2.2.2 :=
      (hcc_iff _ _).mpr (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    have hsub_id_to_cc : ∀ x y, R_id x y → Relation.EqvGen (addEdge R_cc r.1 r.2.2.1) x y := by
      intro x y hxy
      apply eqvGen_mono _ ((hid_iff x y).mp (Relation.EqvGen.rel x y hxy))
      intro a b hab
      rcases hab with (hab | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact eqvGen_addEdge_inl ((hcc_iff a b).mpr (Relation.EqvGen.rel a b (Or.inl (Or.inl hab))))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
      · exact Relation.EqvGen.trans _ _ _ (eqvGen_addEdge_inl (Relation.EqvGen.symm _ _ h3))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
            (eqvGen_addEdge_inl h4))
    have hsub_cc_to_id : ∀ x y, R_cc x y → Relation.EqvGen R_both x y := by
      intro x y hxy
      apply eqvGen_mono _ ((hcc_iff x y).mp (Relation.EqvGen.rel x y hxy))
      intro a b hab
      rcases hab with (hab | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact eqvGen_addEdge_inl ((hid_iff a b).mpr (Relation.EqvGen.rel a b (Or.inl (Or.inl hab))))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
      · exact Relation.EqvGen.trans _ _ _ (eqvGen_addEdge_inl (Relation.EqvGen.symm _ _ h1))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
            (eqvGen_addEdge_inl h2))
    constructor
    · exact eqvGen_mono (fun a b hab => by
        rcases hab with hab | ⟨rfl, rfl⟩
        · exact hsub_id_to_cc a b hab
        · exact eqvGen_addEdge_inl h3)
    · exact eqvGen_mono (fun a b hab => by
        rcases hab with hab | ⟨rfl, rfl⟩
        · exact hsub_cc_to_id a b hab
        · exact eqvGen_addEdge_inl h1)
  have h1 : numComp R_id ≤ numComp R_both + 1 := numComp_addEdge_le R_id r.1 r.2.1
  have h2 : numComp R_both ≤ numComp R_id :=
    numComp_le_of_subrel (fun x y hxy => Relation.EqvGen.rel x y (Or.inl hxy))
  have h3 : numComp R_both = numComp (addEdge R_cc r.1 r.2.2.1) :=
    numComp_eq_of_eqvGen_iff hboth
  have h4 : numComp R_cc ≤ numComp (addEdge R_cc r.1 r.2.2.1) + 1 :=
    numComp_addEdge_le R_cc r.1 r.2.2.1
  have h5 : numComp (addEdge R_cc r.1 r.2.2.1) ≤ numComp R_cc :=
    numComp_le_of_subrel (fun x y hxy => Relation.EqvGen.rel x y (Or.inl hxy))
  dsimp only [R_id, R_cc] at h1 h2 h3 h4 h5
  omega

-- Merge-Flip Lemma (using `even_fix_of_two_involutions`!):
-- If a crossing `c` currently has its two smoothing arcs in DIFFERENT components of `M`
-- (and all crossings in `M` are non-`del`), then flipping `c` between `id` and `cc`:
--   1. decreases `numComp` by EXACTLY 1,
--   2. strictly coarsens `EqvGen` (`EqvGen R ⊆ EqvGen R'`), and
--   3. connects ALL 4 half-ports of `c` in `R'`.

def allFourEquiv (D : LinkDiagram) (R : (Port D × Bool) → (Port D × Bool) → Prop)
    (c : CrossingIdx D) : Prop :=
  let r := crossPorts D c
  Relation.EqvGen R r.1 r.2.1 ∧ Relation.EqvGen R r.1 r.2.2.1 ∧ Relation.EqvGen R r.1 r.2.2.2

def flipIdCc : CrossMode → CrossMode
  | .id => .cc
  | .cc => .id
  | m => m

lemma merge_flip_lemma (D : LinkDiagram) (M : CrossingIdx D → CrossMode) (c : CrossingIdx D)
    (hM : ∀ c', M c' = .id ∨ M c' = .cc)
    (hnot4 : ¬ allFourEquiv D (graphRel D Pairing.empty M) c) :
    let M' := Function.update M c (flipIdCc (M c))
    numComp (graphRel D Pairing.empty M') + 1 = numComp (graphRel D Pairing.empty M) ∧
    (∀ u v, Relation.EqvGen (graphRel D Pairing.empty M) u v →
      Relation.EqvGen (graphRel D Pairing.empty M') u v) ∧
    allFourEquiv D (graphRel D Pairing.empty M') c := by
  classical
  intro M'
  let M₀ := Function.update M c .del
  let R := graphRel D Pairing.empty M
  let R' := graphRel D Pairing.empty M'
  let R₀ := graphRel D Pairing.empty M₀
  let r := crossPorts D c
  have hdist := crossPorts_distinct D c
  have hfix : ∀ u : Port D × Bool, horizInv D Pairing.empty M₀ u = u ↔
      u = r.1 ∨ u = r.2.1 ∨ u = r.2.2.1 ∨ u = r.2.2.2 := by
    intro u
    rw [horizInv_empty_eq_internal]
    exact internalInv_fix_iff_single_del D M₀ c (by simp [M₀])
      (fun c' hc' => by
        dsimp only [M₀]; rw [Function.update_of_ne hc']
        rcases hM c' with h | h <;> simp [h])
      u (fun x => Fin.elim0 x)
  have hpair_in_R0 : ∀ (a b x y : Port D × Bool),
      (a = r.1 ∧ b = r.2.2.1 ∧ x = r.2.1 ∧ y = r.2.2.2 ∨
       a = r.2.1 ∧ b = r.2.2.2 ∧ x = r.1 ∧ y = r.2.2.1 ∨
       a = r.1 ∧ b = r.2.1 ∧ x = r.2.2.1 ∧ y = r.2.2.2 ∨
       a = r.2.2.1 ∧ b = r.2.2.2 ∧ x = r.1 ∧ y = r.2.1) →
      ¬ Relation.EqvGen R a x → ¬ Relation.EqvGen R a y →
      Relation.EqvGen R₀ a b := by
    intro a b x y hperm hax hay
    have hR0_sub_R : ∀ u v, Relation.EqvGen R₀ u v → Relation.EqvGen R u v := by
      intro u v huv
      have hupd : M = Function.update M₀ c (M c) := by
        funext z; by_cases hz : z = c <;> simp [M₀, hz]
      rcases hM c with hmc | hmc
      · have hiff := eqvGen_graphRel_update_id D M₀ c (by simp [M₀]) u v
        rw [← hmc, ← hupd] at hiff
        exact hiff.mpr (eqvGen_addEdge_inl (eqvGen_addEdge_inl huv))
      · have hiff := eqvGen_graphRel_update_cc D M₀ c (by simp [M₀]) u v
        rw [← hmc, ← hupd] at hiff
        exact hiff.mpr (eqvGen_addEdge_inl (eqvGen_addEdge_inl huv))
    let S : Finset (Port D × Bool) := Finset.univ.filter (fun z => Relation.EqvGen R₀ a z)
    have hSf : ∀ z ∈ S, vertInv z ∈ S := by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact Relation.EqvGen.trans _ _ _ hz (eqv_vert z)
    have hSg : ∀ z ∈ S, horizInv D Pairing.empty M₀ z ∈ S := by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact Relation.EqvGen.trans _ _ _ hz (eqv_horiz z)
    have heven := even_fix_of_two_involutions vertInv (horizInv D Pairing.empty M₀)
      vertInv_invol vertInv_ne (horizInv_invol D Pairing.empty M₀) S hSf hSg
    by_contra hnab
    have hfil : S.filter (fun z => horizInv D Pairing.empty M₀ z = z) = {a} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton, S, Finset.mem_univ, true_and, hfix]
      constructor
      · intro ⟨haz, hz4⟩
        have hax' : ¬ Relation.EqvGen R₀ a x := fun h => hax (hR0_sub_R a x h)
        have hay' : ¬ Relation.EqvGen R₀ a y := fun h => hay (hR0_sub_R a y h)
        rcases hperm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          rcases hz4 with rfl | rfl | rfl | rfl <;> simp_all
      · rintro rfl
        refine ⟨Relation.EqvGen.refl _, ?_⟩
        rcases hperm with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;>
          simp
    rw [hfil, Finset.card_singleton] at heven
    omega
  -- Now split on `M c = .id` vs `M c = .cc`
  have hupd_M : M = Function.update M₀ c (M c) := by
    funext z; by_cases hz : z = c <;> simp [M₀, hz]
  have hupd_M' : M' = Function.update M₀ c (flipIdCc (M c)) := by
    funext z; by_cases hz : z = c <;> simp [M', M₀, hz]
  rcases hM c with hmc | hmc
  · -- Case `M c = .id`, `M' c = .cc`
    have hM_id : M = Function.update M₀ c .id := by rw [← hmc]; exact hupd_M
    have hM'_cc : M' = Function.update M₀ c .cc := by
      have : flipIdCc (M c) = .cc := by rw [hmc]; rfl
      rw [← this]; exact hupd_M'
    have hiff_R : ∀ u v, Relation.EqvGen R u v ↔
        Relation.EqvGen (addEdge (addEdge R₀ r.1 r.2.2.1) r.2.1 r.2.2.2) u v := by
      intro u v; simp only [R,
        R₀]; rw [hM_id]; exact eqvGen_graphRel_update_id D M₀ c (by simp [M₀]) u v
    have hiff_R' : ∀ u v, Relation.EqvGen R' u v ↔
        Relation.EqvGen (addEdge (addEdge R₀ r.1 r.2.1) r.2.2.1 r.2.2.2) u v := by
      intro u v; simp only [R',
        R₀]; rw [hM'_cc]; exact eqvGen_graphRel_update_cc D M₀ c (by simp [M₀]) u v
    have hr_13 : Relation.EqvGen R r.1 r.2.2.1 :=
      (hiff_R _ _).mpr (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
    have hr_24 : Relation.EqvGen R r.2.1 r.2.2.2 :=
      (hiff_R _ _).mpr (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    have hnot12 : ¬ Relation.EqvGen R r.1 r.2.1 := fun h12 =>
      hnot4 ⟨h12, hr_13, Relation.EqvGen.trans _ _ _ h12 hr_24⟩
    have hnot14 : ¬ Relation.EqvGen R r.1 r.2.2.2 := fun h14 =>
      hnot12 (Relation.EqvGen.trans _ _ _ h14 (Relation.EqvGen.symm _ _ hr_24))
    have hnot21 : ¬ Relation.EqvGen R r.2.1 r.1 := fun h => hnot12 (Relation.EqvGen.symm _ _ h)
    have hnot23 : ¬ Relation.EqvGen R r.2.1 r.2.2.1 := fun h23 =>
      hnot12 (Relation.EqvGen.trans _ _ _ hr_13 (Relation.EqvGen.symm _ _ h23))
    have h0_13 : Relation.EqvGen R₀ r.1 r.2.2.1 :=
      hpair_in_R0 r.1 r.2.2.1 r.2.1 r.2.2.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hnot12 hnot14
    have h0_24 : Relation.EqvGen R₀ r.2.1 r.2.2.2 :=
      hpair_in_R0 r.2.1 r.2.2.2 r.1 r.2.2.1 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hnot21 hnot23
    -- Hence `EqvGen R = EqvGen R₀`!
    have hR_eq_R0 : ∀ u v, Relation.EqvGen R u v ↔ Relation.EqvGen R₀ u v := by
      intro u v; rw [hiff_R]
      constructor
      · intro h
        induction h with
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel a b hab =>
          rcases hab with (hab | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
          · exact Relation.EqvGen.rel a b hab
          · exact h0_13
          · exact h0_24
      · intro h
        induction h with
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel a b hab => exact Relation.EqvGen.rel a b (Or.inl (Or.inl hab))
    have hnot12_0 : ¬ Relation.EqvGen R₀ r.1 r.2.1 := fun h => hnot12 ((hR_eq_R0 _ _).mpr h)
    have h34_step : Relation.EqvGen (addEdge R₀ r.1 r.2.1) r.2.2.1 r.2.2.2 :=
      Relation.EqvGen.trans _ _ _ (eqvGen_addEdge_inl (Relation.EqvGen.symm _ _ h0_13))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
          (eqvGen_addEdge_inl h0_24))
    have hR_sub_R' : ∀ u v, Relation.EqvGen R u v → Relation.EqvGen R' u v := fun u v huv =>
      (hiff_R' u v).mpr (eqvGen_addEdge_inl (eqvGen_addEdge_inl ((hR_eq_R0 u v).mp huv)))
    refine ⟨?_, hR_sub_R', ?_⟩
    · rw [numComp_eq_of_eqvGen_iff hiff_R', numComp_addEdge_of_rel _ h34_step,
        numComp_addEdge_of_not_rel _ hnot12_0, numComp_eq_of_eqvGen_iff hR_eq_R0]
    · have h12' : Relation.EqvGen R' r.1 r.2.1 :=
        (hiff_R' _ _).mpr (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
      exact ⟨h12', hR_sub_R' _ _ hr_13, Relation.EqvGen.trans _ _ _ h12' (hR_sub_R' _ _ hr_24)⟩
  · -- Case `M c = .cc`, `M' c = .id`
    have hM_cc : M = Function.update M₀ c .cc := by rw [← hmc]; exact hupd_M
    have hM'_id : M' = Function.update M₀ c .id := by
      have : flipIdCc (M c) = .id := by rw [hmc]; rfl
      rw [← this]; exact hupd_M'
    have hiff_R : ∀ u v, Relation.EqvGen R u v ↔
        Relation.EqvGen (addEdge (addEdge R₀ r.1 r.2.1) r.2.2.1 r.2.2.2) u v := by
      intro u v; simp only [R,
        R₀]; rw [hM_cc]; exact eqvGen_graphRel_update_cc D M₀ c (by simp [M₀]) u v
    have hiff_R' : ∀ u v, Relation.EqvGen R' u v ↔
        Relation.EqvGen (addEdge (addEdge R₀ r.1 r.2.2.1) r.2.1 r.2.2.2) u v := by
      intro u v; simp only [R',
        R₀]; rw [hM'_id]; exact eqvGen_graphRel_update_id D M₀ c (by simp [M₀]) u v
    have hr_12 : Relation.EqvGen R r.1 r.2.1 :=
      (hiff_R _ _).mpr (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
    have hr_34 : Relation.EqvGen R r.2.2.1 r.2.2.2 :=
      (hiff_R _ _).mpr (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    have hnot13 : ¬ Relation.EqvGen R r.1 r.2.2.1 := fun h13 =>
      hnot4 ⟨hr_12, h13, Relation.EqvGen.trans _ _ _ h13 hr_34⟩
    have hnot14 : ¬ Relation.EqvGen R r.1 r.2.2.2 := fun h14 =>
      hnot13 (Relation.EqvGen.trans _ _ _ h14 (Relation.EqvGen.symm _ _ hr_34))
    have hnot31 : ¬ Relation.EqvGen R r.2.2.1 r.1 := fun h => hnot13 (Relation.EqvGen.symm _ _ h)
    have hnot32 : ¬ Relation.EqvGen R r.2.2.1 r.2.1 := fun h32 =>
      hnot13 (Relation.EqvGen.trans _ _ _ hr_12 (Relation.EqvGen.symm _ _ h32))
    have h0_12 : Relation.EqvGen R₀ r.1 r.2.1 :=
      hpair_in_R0 r.1 r.2.1 r.2.2.1 r.2.2.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
        hnot13 hnot14
    have h0_34 : Relation.EqvGen R₀ r.2.2.1 r.2.2.2 :=
      hpair_in_R0 r.2.2.1 r.2.2.2 r.1 r.2.1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
        hnot31 hnot32
    have hR_eq_R0 : ∀ u v, Relation.EqvGen R u v ↔ Relation.EqvGen R₀ u v := by
      intro u v; rw [hiff_R]
      constructor
      · intro h
        induction h with
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel a b hab =>
          rcases hab with (hab | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
          · exact Relation.EqvGen.rel a b hab
          · exact h0_12
          · exact h0_34
      · intro h
        induction h with
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel a b hab => exact Relation.EqvGen.rel a b (Or.inl (Or.inl hab))
    have hnot13_0 : ¬ Relation.EqvGen R₀ r.1 r.2.2.1 := fun h => hnot13 ((hR_eq_R0 _ _).mpr h)
    have h24_step : Relation.EqvGen (addEdge R₀ r.1 r.2.2.1) r.2.1 r.2.2.2 :=
      Relation.EqvGen.trans _ _ _ (eqvGen_addEdge_inl (Relation.EqvGen.symm _ _ h0_12))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
          (eqvGen_addEdge_inl h0_34))
    have hR_sub_R' : ∀ u v, Relation.EqvGen R u v → Relation.EqvGen R' u v := fun u v huv =>
      (hiff_R' u v).mpr (eqvGen_addEdge_inl (eqvGen_addEdge_inl ((hR_eq_R0 u v).mp huv)))
    refine ⟨?_, hR_sub_R', ?_⟩
    · rw [numComp_eq_of_eqvGen_iff hiff_R', numComp_addEdge_of_rel _ h24_step,
        numComp_addEdge_of_not_rel _ hnot13_0, numComp_eq_of_eqvGen_iff hR_eq_R0]
    · have h13' : Relation.EqvGen R' r.1 r.2.2.1 :=
        (hiff_R' _ _).mpr (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
      exact ⟨hR_sub_R' _ _ hr_12, h13', Relation.EqvGen.trans _ _ _ h13' (hR_sub_R' _ _ hr_34)⟩

-- Merging all 4 half-ports at every crossing (coarser than `swap` AND every smoothing!)

def mergeRel (D : LinkDiagram) (u v : Port D × Bool) : Prop :=
  graphRel D Pairing.empty (fun _ => .del) u v ∨
  ∃ c : CrossingIdx D,
    let r := crossPorts D c
    (u = r.1 ∨ u = r.2.1 ∨ u = r.2.2.1 ∨ u = r.2.2.2) ∧
    (v = r.1 ∨ v = r.2.1 ∨ v = r.2.2.1 ∨ v = r.2.2.2)

lemma graphRel_sub_mergeRel (D : LinkDiagram) (M : CrossingIdx D → CrossMode) :
    ∀ u v, graphRel D Pairing.empty M u v → Relation.EqvGen (mergeRel D) u v := by
  have haux : ∀ {a b : ℕ} (t : MorseTangle a b) (M₁ M₂ : CrossingIdx t → CrossMode)
      (u : Port t × Bool),
      internalInv t M₁ u = internalInv t M₂ u ∨
      ∃ c : CrossingIdx t,
        let r := crossPorts t c
        (u = r.1 ∨ u = r.2.1 ∨ u = r.2.2.1 ∨ u = r.2.2.2) ∧
        (internalInv t M₁ u = r.1 ∨ internalInv t M₁ u = r.2.1 ∨
         internalInv t M₁ u = r.2.2.1 ∨ internalInv t M₁ u = r.2.2.2) := by
    intro a b t
    induction t with
    | nil _ => intro _ _ _; left; rfl
    | @cons a b d s rest ih =>
      intro M₁ M₂ u
      cases s with
      | cup _ i hi =>
        cases u with | mk q b' =>
        cases q with
        | inl x => left; cases b' <;> rfl
        | inr r =>
          cases hs : splitTop rest (r, b') with
          | inl y =>
            left
            rw [internalInv_cons_inr_top M₁ r b' y hs, internalInv_cons_inr_top M₂ r b' y hs]; rfl
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, b') w).mp hs
            rcases hw with ⟨rfl, _⟩
            rw [internalInv_cons_inr_int M₁ r b' (r, b') hs,
              internalInv_cons_inr_int M₂ r b' (r, b') hs]
            dsimp only [tailMode]
            rcases ih M₁ M₂ (r, b') with heq | ⟨c, hu, hv⟩
            · left; rw [heq]
            · right; refine ⟨c, ?_, ?_⟩
              · simp only [crossPorts, crossPortsStep, liftPortQuad]
                rcases hu with h | h | h | h
                · exact Or.inl (inr_pair_eq h)
                · exact Or.inr (Or.inl (inr_pair_eq h))
                · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
                · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
              · simp only [crossPorts, crossPortsStep, liftPortQuad]
                rcases hv with h | h | h | h
                · exact Or.inl (inr_pair_eq h)
                · exact Or.inr (Or.inl (inr_pair_eq h))
                · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
                · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
      | cap _ i hi =>
        cases u with | mk q b' =>
        cases q with
        | inl x => left; cases b' <;> rfl
        | inr r =>
          cases hs : splitTop rest (r, b') with
          | inl y =>
            left
            rw [internalInv_cons_inr_top M₁ r b' y hs, internalInv_cons_inr_top M₂ r b' y hs]; rfl
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, b') w).mp hs
            rcases hw with ⟨rfl, _⟩
            rw [internalInv_cons_inr_int M₁ r b' (r, b') hs,
              internalInv_cons_inr_int M₂ r b' (r, b') hs]
            dsimp only [tailMode]
            rcases ih M₁ M₂ (r, b') with heq | ⟨c, hu, hv⟩
            · left; rw [heq]
            · right; refine ⟨c, ?_, ?_⟩
              · simp only [crossPorts, crossPortsStep, liftPortQuad]
                rcases hu with h | h | h | h
                · exact Or.inl (inr_pair_eq h)
                · exact Or.inr (Or.inl (inr_pair_eq h))
                · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
                · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
              · simp only [crossPorts, crossPortsStep, liftPortQuad]
                rcases hv with h | h | h | h
                · exact Or.inl (inr_pair_eq h)
                · exact Or.inr (Or.inl (inr_pair_eq h))
                · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
                · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
      | cross pos _ i hi =>
        have hi0 : i < a := by omega
        have hi1 : i + 1 < a := by omega
        cases u with | mk q b' =>
        cases q with
        | inl x =>
          cases b' with
          | false => left; rfl
          | true =>
            by_cases h0 : x.val = i
            · right; refine ⟨Sum.inl (), ?_, ?_⟩
              · left; simp [crossPorts, crossPortsStep]; exact Fin.ext h0
              · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
                cases hm1 : M₁ (Sum.inl ()) <;>
                  simp [internalInv, headMode, hm1, sliceAct, sliceEmb, swapFin, crossPorts,
                    crossPortsStep]
            · by_cases h1 : x.val = i + 1
              · right; refine ⟨Sum.inl (), ?_, ?_⟩
                · right; left; simp [crossPorts, crossPortsStep]; exact Fin.ext h1
                · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
                  cases hm1 : M₁ (Sum.inl ()) <;>
                    simp [internalInv, headMode, hm1, sliceAct, sliceEmb, swapFin, crossPorts,
                      crossPortsStep]
              · left
                have hsw : swapFin i hi x = x := by simp [swapFin, h0, h1]
                cases hm1 : M₁ (Sum.inl ()) <;> cases hm2 : M₂ (Sum.inl ()) <;>
                  simp [internalInv, headMode, hm1, hm2, sliceAct, h0, h1, hsw]
        | inr r =>
          cases hs : splitTop rest (r, b') with
          | inl y =>
            rw [internalInv_cons_inr_top M₁ r b' y hs, internalInv_cons_inr_top M₂ r b' y hs]
            have hrb := (splitTop_eq_inl_iff rest (r, b') y).mp hs
            by_cases h0 : y.val = i
            · right; refine ⟨Sum.inl (), ?_, ?_⟩
              · right; right; left
                simp only [crossPorts, crossPortsStep]
                have hy : y = ⟨i, hi0⟩ := Fin.ext h0
                rw [← hy]; exact inr_pair_eq (α := Fin a) hrb
              · have hy : y = ⟨i, hi0⟩ := Fin.ext h0; subst hy
                cases hm1 : M₁ (Sum.inl ()) <;>
                  simp [headMode, hm1, sliceAct, sliceEmb, swapFin, crossPorts, crossPortsStep]
            · by_cases h1 : y.val = i + 1
              · right; refine ⟨Sum.inl (), ?_, ?_⟩
                · right; right; right
                  simp only [crossPorts, crossPortsStep]
                  have hy : y = ⟨i + 1, hi1⟩ := Fin.ext h1
                  rw [← hy]; exact inr_pair_eq (α := Fin a) hrb
                · have hy : y = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hy
                  cases hm1 : M₁ (Sum.inl ()) <;>
                    simp [headMode, hm1, sliceAct, sliceEmb, swapFin, crossPorts, crossPortsStep]
              · left
                have hsw : swapFin i hi y = y := by simp [swapFin, h0, h1]
                cases hm1 : M₁ (Sum.inl ()) <;> cases hm2 : M₂ (Sum.inl ()) <;>
                  simp [headMode, hm1, hm2, sliceAct, h0, h1, hsw]
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, b') w).mp hs
            rcases hw with ⟨rfl, _⟩
            rw [internalInv_cons_inr_int M₁ r b' (r, b') hs,
              internalInv_cons_inr_int M₂ r b' (r, b') hs]
            dsimp only [tailMode]
            rcases ih (fun c => M₁ (Sum.inr c)) (fun c => M₂ (Sum.inr c)) (r, b') with
              heq | ⟨c, hu, hv⟩
            · left; rw [heq]
            · right; refine ⟨Sum.inr c, ?_, ?_⟩
              · simp only [crossPorts, crossPortsStep, liftPortQuad]
                rcases hu with h | h | h | h
                · exact Or.inl (inr_pair_eq h)
                · exact Or.inr (Or.inl (inr_pair_eq h))
                · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
                · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
              · simp only [crossPorts, crossPortsStep, liftPortQuad]
                rcases hv with h | h | h | h
                · exact Or.inl (inr_pair_eq h)
                · exact Or.inr (Or.inl (inr_pair_eq h))
                · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
                · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
  intro u v huv
  rcases huv with rfl | rfl
  · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
  · rw [horizInv_empty_eq_internal]
    rcases haux D M (fun _ => .del) u with heq | ⟨c, hu, hv⟩
    · rw [heq, ← horizInv_empty_eq_internal]
      exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨c, hu, hv⟩)

lemma mergeRel_sub_of_allFour (D : LinkDiagram) (M : CrossingIdx D → CrossMode)
    (h4 : ∀ c : CrossingIdx D, allFourEquiv D (graphRel D Pairing.empty M) c) :
    ∀ u v, mergeRel D u v → Relation.EqvGen (graphRel D Pairing.empty M) u v := by
  have haux : ∀ {a b : ℕ} (t : MorseTangle a b) (M₁ : CrossingIdx t → CrossMode)
    (u : Port t × Bool),
      internalInv t (fun _ => .del) u = internalInv t M₁ u ∨
      ∃ c : CrossingIdx t,
        let r := crossPorts t c
        u = r.1 ∨ u = r.2.1 ∨ u = r.2.2.1 ∨ u = r.2.2.2 := by
    intro a b t
    induction t with
    | nil _ => intro _ _; left; rfl
    | @cons a b d s rest ih =>
      intro M₁ u
      cases s with
      | cup _ i hi =>
        cases u with | mk q b' =>
        cases q with
        | inl x => left; cases b' <;> rfl
        | inr r =>
          cases hs : splitTop rest (r, b') with
          | inl y =>
            left
            rw [internalInv_cons_inr_top _ r b' y hs, internalInv_cons_inr_top _ r b' y hs]; rfl
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, b') w).mp hs; rcases hw with ⟨rfl, _⟩
            rw [internalInv_cons_inr_int _ r b' (r, b') hs,
              internalInv_cons_inr_int _ r b' (r, b') hs]
            dsimp only [tailMode]
            rcases ih M₁ (r, b') with heq | ⟨c, hc⟩
            · left; rw [heq]
            · right; refine ⟨c, ?_⟩
              simp only [crossPorts, crossPortsStep, liftPortQuad]
              rcases hc with h | h | h | h
              · exact Or.inl (inr_pair_eq h)
              · exact Or.inr (Or.inl (inr_pair_eq h))
              · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
              · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
      | cap _ i hi =>
        cases u with | mk q b' =>
        cases q with
        | inl x => left; cases b' <;> rfl
        | inr r =>
          cases hs : splitTop rest (r, b') with
          | inl y =>
            left
            rw [internalInv_cons_inr_top _ r b' y hs, internalInv_cons_inr_top _ r b' y hs]; rfl
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, b') w).mp hs; rcases hw with ⟨rfl, _⟩
            rw [internalInv_cons_inr_int _ r b' (r, b') hs,
              internalInv_cons_inr_int _ r b' (r, b') hs]
            dsimp only [tailMode]
            rcases ih M₁ (r, b') with heq | ⟨c, hc⟩
            · left; rw [heq]
            · right; refine ⟨c, ?_⟩
              simp only [crossPorts, crossPortsStep, liftPortQuad]
              rcases hc with h | h | h | h
              · exact Or.inl (inr_pair_eq h)
              · exact Or.inr (Or.inl (inr_pair_eq h))
              · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
              · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
      | cross pos _ i hi =>
        have hi0 : i < a := by omega
        have hi1 : i + 1 < a := by omega
        cases u with | mk q b' =>
        cases q with
        | inl x =>
          cases b' with
          | false => left; rfl
          | true =>
            by_cases h0 : x.val = i
            · right; refine ⟨Sum.inl (), Or.inl ?_⟩; simp [crossPorts,
              crossPortsStep]; exact Fin.ext h0
            · by_cases h1 : x.val = i + 1
              · right; refine ⟨Sum.inl (), Or.inr (Or.inl ?_)⟩; simp [crossPorts,
                crossPortsStep]; exact Fin.ext h1
              · left
                have hsw : swapFin i hi x = x := by simp [swapFin, h0, h1]
                cases hm1 : M₁ (Sum.inl ()) <;> simp [internalInv, headMode, hm1, sliceAct, h0, h1,
                  hsw]
        | inr r =>
          cases hs : splitTop rest (r, b') with
          | inl y =>
            rw [internalInv_cons_inr_top _ r b' y hs, internalInv_cons_inr_top _ r b' y hs]
            have hrb := (splitTop_eq_inl_iff rest (r, b') y).mp hs
            by_cases h0 : y.val = i
            · right; refine ⟨Sum.inl (), Or.inr (Or.inr (Or.inl ?_))⟩
              simp only [crossPorts, crossPortsStep]
              have hy : y = ⟨i, hi0⟩ := Fin.ext h0; rw [← hy]; exact inr_pair_eq (α := Fin a) hrb
            · by_cases h1 : y.val = i + 1
              · right; refine ⟨Sum.inl (), Or.inr (Or.inr (Or.inr ?_))⟩
                simp only [crossPorts, crossPortsStep]
                have hy : y = ⟨i + 1, hi1⟩ := Fin.ext h1; rw [← hy]; exact inr_pair_eq (α :=
                  Fin a) hrb
              · left
                have hsw : swapFin i hi y = y := by simp [swapFin, h0, h1]
                cases hm1 : M₁ (Sum.inl ()) <;> simp [headMode, hm1, sliceAct, h0, h1, hsw]
          | inr w =>
            have hw := (splitTop_eq_inr_iff rest (r, b') w).mp hs; rcases hw with ⟨rfl, _⟩
            rw [internalInv_cons_inr_int _ r b' (r, b') hs,
              internalInv_cons_inr_int _ r b' (r, b') hs]
            dsimp only [tailMode]
            rcases ih (fun c => M₁ (Sum.inr c)) (r, b') with heq | ⟨c, hc⟩
            · left; rw [heq]
            · right; refine ⟨Sum.inr c, ?_⟩
              simp only [crossPorts, crossPortsStep, liftPortQuad]
              rcases hc with h | h | h | h
              · exact Or.inl (inr_pair_eq h)
              · exact Or.inr (Or.inl (inr_pair_eq h))
              · exact Or.inr (Or.inr (Or.inl (inr_pair_eq h)))
              · exact Or.inr (Or.inr (Or.inr (inr_pair_eq h)))
  intro u v huv
  rcases huv with hdel | ⟨c, hu, hv⟩
  · rcases hdel with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · rw [horizInv_empty_eq_internal]
      rcases haux D M u with heq | ⟨c, hc⟩
      · rw [heq, ← horizInv_empty_eq_internal]
        exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · have hfix := internalInv_on_crossPorts D (fun _ => .del) c
        dsimp only at hfix
        rcases hc with rfl | rfl | rfl | rfl
        · rw [hfix.1]; exact Relation.EqvGen.refl _
        · rw [hfix.2.1]; exact Relation.EqvGen.refl _
        · rw [hfix.2.2.1]; exact Relation.EqvGen.refl _
        · rw [hfix.2.2.2]; exact Relation.EqvGen.refl _
  · have hc := h4 c
    have hto1 : ∀ w, (w = (crossPorts D c).1 ∨ w = (crossPorts D c).2.1 ∨
        w = (crossPorts D c).2.2.1 ∨ w = (crossPorts D c).2.2.2) →
        Relation.EqvGen (graphRel D Pairing.empty M) (crossPorts D c).1 w := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact Relation.EqvGen.refl _
      · exact hc.1
      · exact hc.2.1
      · exact hc.2.2
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hto1 u hu)) (hto1 v hv)

-- Multi-flip bound: flipping a Finset `S` of crossings changes `numComp` by ≤ `S.card`

def flipSet {a b : ℕ} {t : MorseTangle a b} (M : CrossingIdx t → CrossMode)
    (S : Finset (CrossingIdx t)) : CrossingIdx t → CrossMode :=
  fun c => if c ∈ S then flipIdCc (M c) else M c

lemma flipSet_empty {a b : ℕ} {t : MorseTangle a b} (M : CrossingIdx t → CrossMode) :
    flipSet M ∅ = M := by
  funext c; simp [flipSet]

lemma numComp_flipSet_le (D : LinkDiagram) (M : CrossingIdx D → CrossMode)
    (hM : ∀ c, M c = .id ∨ M c = .cc) (S : Finset (CrossingIdx D)) :
    numComp (graphRel D Pairing.empty (flipSet M S)) ≤
      numComp (graphRel D Pairing.empty M) + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [flipSet_empty]
  | insert c S hc ih =>
    have hupd : flipSet M (insert c S) = Function.update (flipSet M S) c (flipIdCc (M c)) := by
      funext x
      by_cases hx : x = c
      · subst hx; simp [flipSet]
      · simp [flipSet, hx, Function.update_of_ne]
    have hcur : flipSet M S c = M c := by simp [flipSet, hc]
    have hstep : numComp (graphRel D Pairing.empty (flipSet M (insert c S))) ≤
        numComp (graphRel D Pairing.empty (flipSet M S)) + 1 := by
      rw [hupd]
      have hb := one_flip_bound_id_cc D (flipSet M S) c
      rcases hM c with hmc | hmc
      · have h1 : Function.update (flipSet M S) c (flipIdCc (M c)) =
            Function.update (flipSet M S) c .cc := by rw [hmc]; rfl
        have h2 : flipSet M S = Function.update (flipSet M S) c .id := by
          funext x; by_cases hx : x = c
          · subst hx; simp [hcur, hmc]
          · simp [Function.update_of_ne hx]
        rw [h1]; (conv_rhs => rw [h2]); exact hb.2
      · have h1 : Function.update (flipSet M S) c (flipIdCc (M c)) =
            Function.update (flipSet M S) c .id := by rw [hmc]; rfl
        have h2 : flipSet M S = Function.update (flipSet M S) c .cc := by
          funext x; by_cases hx : x = c
          · subst hx; simp [hcur, hmc]
          · simp [Function.update_of_ne hx]
        rw [h1]; (conv_rhs => rw [h2]); exact hb.1
    rw [Finset.card_insert_of_notMem hc]
    omega

-- Canonical all-positive and all-negative states

def allStateStep (b : Bool) : ∀ {a c d : ℕ} (s : Slice a c) {rest : MorseTangle c d},
    State rest → State (.cons s rest)
  | _, _, _, .cup _ _ hi, _, st => .cup hi st
  | _, _, _, .cap _ _ hi, _, st => .cap hi st
  | _, _, _, .cross _ _ _ hi, _, st => .cross hi b st

def allPosState : ∀ {a b : ℕ} (t : MorseTangle a b), State t
  | _, _, .nil k => .nil k
  | _, _, .cons s rest => allStateStep true s (allPosState rest)

def allNegState : ∀ {a b : ℕ} (t : MorseTangle a b), State t
  | _, _, .nil k => .nil k
  | _, _, .cons s rest => allStateStep false s (allNegState rest)

lemma stateMode_id_or_cc {a b : ℕ} {t : MorseTangle a b} (s : State t) (c : CrossingIdx t) :
    stateMode s c = .id ∨ stateMode s c = .cc := by
  induction s with
  | nil _ => exact Empty.elim c
  | cup _ s ih => exact ih c
  | cap _ s ih => exact ih c
  | cross _ choice s ih =>
    cases c with
    | inl u => cases u; simp only [stateMode]; split_ifs <;> simp
    | inr c' => exact ih c'

lemma stateMode_allNeg_eq_flip {a b : ℕ} (t : MorseTangle a b) (c : CrossingIdx t) :
    stateMode (allNegState t) c = flipIdCc (stateMode (allPosState t) c) := by
  induction t with
  | nil _ => exact Empty.elim c
  | cons s rest ih =>
    cases s with
    | cup _ _ _ => exact ih c
    | cap _ _ _ => exact ih c
    | cross pos _ _ _ =>
      cases c with
      | inl u => cases u; cases pos <;> rfl
      | inr c' => exact ih c'

-- Key Kauffman inequality: `allPos.loops + allNeg.loops ≤ crossingCount D + 2 * numComp (mergeRel
-- D)`

lemma allPos_add_allNeg_le (D : LinkDiagram) :
    (allPosState D).loops + (allNegState D).loops ≤
      crossingCount D + 2 * numComp (mergeRel D) := by
  classical
  let Mpos := stateMode (allPosState D)
  let Mneg := stateMode (allNegState D)
  have hMpos : ∀ c, Mpos c = .id ∨ Mpos c = .cc := stateMode_id_or_cc (allPosState D)
  have haux : ∀ (k : ℕ) (F : Finset (CrossingIdx D)),
      numComp (graphRel D Pairing.empty (flipSet Mpos F)) ≤ k →
      numComp (graphRel D Pairing.empty (flipSet Mpos F)) + F.card =
        numComp (graphRel D Pairing.empty Mpos) →
      (∀ c ∈ F, allFourEquiv D (graphRel D Pairing.empty (flipSet Mpos F)) c) →
      numComp (graphRel D Pairing.empty Mpos) + numComp (graphRel D Pairing.empty Mneg) ≤
        crossingCount D + 2 * numComp (mergeRel D) := by
    intro k
    induction k with
    | zero =>
      intro F hk hsum hF
      -- Either `Port D` is empty or `numComp ≥ 1`
      by_cases hall : ∀ c : CrossingIdx D,
          allFourEquiv D (graphRel D Pairing.empty (flipSet Mpos F)) c
      · have hmerge_eq : numComp (graphRel D Pairing.empty (flipSet Mpos F)) =
            numComp (mergeRel D) := by
          apply le_antisymm
          · exact numComp_le_of_subrel (mergeRel_sub_of_allFour D (flipSet Mpos F) hall)
          · exact numComp_le_of_subrel (graphRel_sub_mergeRel D (flipSet Mpos F))
        have hMneg_eq : Mneg = flipSet (flipSet Mpos F) (Finset.univ \ F) := by
          funext c
          by_cases hc : c ∈ F <;> simp [Mneg, Mpos, flipSet, hc, stateMode_allNeg_eq_flip]
        have hM_F : ∀ c, flipSet Mpos F c = .id ∨ flipSet Mpos F c = .cc := by
          intro c; simp only [flipSet]
          rcases hMpos c with h | h <;> split_ifs <;> simp [h, flipIdCc]
        have hneg_le : numComp (graphRel D Pairing.empty Mneg) ≤
            numComp (graphRel D Pairing.empty (flipSet Mpos F)) + (Finset.univ \ F).card := by
          rw [hMneg_eq]; exact numComp_flipSet_le D (flipSet Mpos F) hM_F (Finset.univ \ F)
        have hcard : F.card + (Finset.univ \ F).card = crossingCount D := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_crossingIdx]
          have : F.card ≤ crossingCount D := by
            rw [← card_crossingIdx]; exact Finset.card_le_univ F
          omega
        omega
      · push Not at hall
        obtain ⟨c, hc⟩ := hall
        have hc_notF : c ∉ F := fun h => hc (hF c h)
        have hM_F : ∀ c', flipSet Mpos F c' = .id ∨ flipSet Mpos F c' = .cc := by
          intro c'; simp only [flipSet]
          rcases hMpos c' with h | h <;> split_ifs <;> simp [h, flipIdCc]
        have hm := merge_flip_lemma D (flipSet Mpos F) c hM_F hc
        omega
    | succ k' ih =>
      intro F hk hsum hF
      by_cases hall : ∀ c : CrossingIdx D,
          allFourEquiv D (graphRel D Pairing.empty (flipSet Mpos F)) c
      · have hmerge_eq : numComp (graphRel D Pairing.empty (flipSet Mpos F)) =
            numComp (mergeRel D) := by
          apply le_antisymm
          · exact numComp_le_of_subrel (mergeRel_sub_of_allFour D (flipSet Mpos F) hall)
          · exact numComp_le_of_subrel (graphRel_sub_mergeRel D (flipSet Mpos F))
        have hMneg_eq : Mneg = flipSet (flipSet Mpos F) (Finset.univ \ F) := by
          funext c
          by_cases hc : c ∈ F <;> simp [Mneg, Mpos, flipSet, hc, stateMode_allNeg_eq_flip]
        have hM_F : ∀ c, flipSet Mpos F c = .id ∨ flipSet Mpos F c = .cc := by
          intro c; simp only [flipSet]
          rcases hMpos c with h | h <;> split_ifs <;> simp [h, flipIdCc]
        have hneg_le : numComp (graphRel D Pairing.empty Mneg) ≤
            numComp (graphRel D Pairing.empty (flipSet Mpos F)) + (Finset.univ \ F).card := by
          rw [hMneg_eq]; exact numComp_flipSet_le D (flipSet Mpos F) hM_F (Finset.univ \ F)
        have hcard : F.card + (Finset.univ \ F).card = crossingCount D := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_crossingIdx]
          have : F.card ≤ crossingCount D := by
            rw [← card_crossingIdx]; exact Finset.card_le_univ F
          omega
        omega
      · push Not at hall
        obtain ⟨c, hc⟩ := hall
        have hc_notF : c ∉ F := fun h => hc (hF c h)
        have hM_F : ∀ c', flipSet Mpos F c' = .id ∨ flipSet Mpos F c' = .cc := by
          intro c'; simp only [flipSet]
          rcases hMpos c' with h | h <;> split_ifs <;> simp [h, flipIdCc]
        have hm := merge_flip_lemma D (flipSet Mpos F) c hM_F hc
        have hupd : Function.update (flipSet Mpos F) c (flipIdCc (flipSet Mpos F c)) =
            flipSet Mpos (insert c F) := by
          funext x
          by_cases hx : x = c
          · subst hx; simp [flipSet, hc_notF]
          · simp [flipSet, hx, Function.update_of_ne]
        rw [hupd] at hm
        apply ih (insert c F) (by omega)
        · rw [Finset.card_insert_of_notMem hc_notF]; omega
        · intro c' hc'
          rcases Finset.mem_insert.mp hc' with rfl | hc'F
          · exact hm.2.2
          · have h4 := hF c' hc'F
            exact ⟨hm.2.1 _ _ h4.1, hm.2.1 _ _ h4.2.1, hm.2.1 _ _ h4.2.2⟩
  rw [stateLoops_eq_numComp, stateLoops_eq_numComp]
  exact haux (numComp (graphRel D Pairing.empty Mpos)) ∅ (by rw [flipSet_empty])
    (by simp [flipSet_empty]) (by simp)

-- Bound EVERY state's degree `(signSum + 2 * loops)` and `(signSum - 2 * loops)` by
-- `allPos`/`allNeg`

def diffPos : ∀ {a b : ℕ} {t : MorseTangle a b}, State t → Finset (CrossingIdx t)
  | _, _, _, .nil _ => ∅
  | _, _, _, .cup (rest := rest) _ s => @diffPos _ _ rest s
  | _, _, _, .cap (rest := rest) _ s => @diffPos _ _ rest s
  | _, _, _, .cross (rest := rest) _ choice s =>
    let tail := (@diffPos _ _ rest s).map ⟨Sum.inr, Sum.inr_injective⟩
    if choice then tail else insert (Sum.inl ()) tail

lemma stateMode_eq_flipSet_allPos {a b : ℕ} {t : MorseTangle a b} (s : State t) :
    stateMode s = flipSet (stateMode (allPosState t)) (diffPos s) := by
  induction s with
  | nil _ => funext c; exact Empty.elim c
  | cup _ s ih => exact ih
  | cap _ s ih => exact ih
  | @cross pos k i d hi rest choice s ih =>
    funext c
    cases c with
    | inl u =>
      cases u; cases choice <;> cases pos <;>
        simp [stateMode, flipSet, diffPos, allPosState, allStateStep, flipIdCc]
    | inr c' =>
      have h := congrFun ih c'
      cases choice <;> simp [stateMode, flipSet, diffPos, allPosState,
        allStateStep] at h ⊢ <;> exact h

lemma signSum_eq_crossingCount_sub_two_diffPos {a b : ℕ} {t : MorseTangle a b} (s : State t) :
    s.signSum = (crossingCount t : ℤ) - 2 * ((diffPos s).card : ℤ) := by
  induction s with
  | nil _ => simp [State.signSum, crossingCount, diffPos]
  | cup _ s ih =>
    simpa [State.signSum, crossingCount, Slice.crossingWeight, diffPos] using ih
  | cap _ s ih =>
    simpa [State.signSum, crossingCount, Slice.crossingWeight, diffPos] using ih
  | @cross pos k i d hi rest choice s ih =>
    simp only [State.signSum, crossingCount, Slice.crossingWeight, diffPos]
    cases choice
    · have hnm : (Sum.inl () : Unit ⊕ CrossingIdx rest) ∉
          (@diffPos _ _ rest s).map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem hnm, Finset.card_map]
      push_cast; omega
    · simp only [↓reduceIte, Finset.card_map]
      push_cast; omega

lemma state_degree_bounds (D : LinkDiagram) (s : State D) :
    s.signSum + 2 * (s.loops : ℤ) ≤ (crossingCount D : ℤ) + 2 * ((allPosState D).loops : ℤ) ∧
    -(crossingCount D : ℤ) - 2 * ((allNegState D).loops : ℤ) ≤ s.signSum - 2 * (s.loops : ℤ) := by
  classical
  have hsign := signSum_eq_crossingCount_sub_two_diffPos s
  have hmode := stateMode_eq_flipSet_allPos s
  have hMpos : ∀ c, stateMode (allPosState D) c = .id ∨ stateMode (allPosState D) c = .cc :=
    stateMode_id_or_cc (allPosState D)
  have hMneg : ∀ c, stateMode (allNegState D) c = .id ∨ stateMode (allNegState D) c = .cc :=
    stateMode_id_or_cc (allNegState D)
  have hup : s.loops ≤ (allPosState D).loops + (diffPos s).card := by
    rw [stateLoops_eq_numComp, stateLoops_eq_numComp, hmode]
    exact numComp_flipSet_le D (stateMode (allPosState D)) hMpos (diffPos s)
  have hmode_neg : stateMode s = flipSet (stateMode (allNegState D)) (Finset.univ \ diffPos s) := by
    rw [hmode]; funext c
    by_cases hc : c ∈ diffPos s
    · simp [flipSet, hc, stateMode_allNeg_eq_flip]
    · simp only [flipSet, hc, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, not_false_eq_true,
        and_self, stateMode_allNeg_eq_flip]
      rcases hMpos c with h | h <;> simp [h, flipIdCc]
  have hdn : s.loops ≤ (allNegState D).loops + (Finset.univ \ diffPos s).card := by
    rw [stateLoops_eq_numComp, stateLoops_eq_numComp, hmode_neg]
    exact numComp_flipSet_le D (stateMode (allNegState D)) hMneg (Finset.univ \ diffPos s)
  have hcard : (diffPos s).card + (Finset.univ \ diffPos s).card = crossingCount D := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_crossingIdx]
    have : (diffPos s).card ≤ crossingCount D := by
      rw [← card_crossingIdx]; exact Finset.card_le_univ _
    omega
  omega

-- Coefficient bounds of `T e * delta ^ k` and final Kauffman span upper bound for knots!

lemma coeff_delta_pow_zero (k : ℕ) (d : ℤ) :
    (2 * (k : ℤ) < d → (delta ^ k).coeff d = 0) ∧
    (d < -(2 * (k : ℤ)) → (delta ^ k).coeff d = 0) := by
  induction k generalizing d with
  | zero =>
    have h1 : (delta ^ 0 : LP) = LaurentPolynomial.T 0 := LaurentPolynomial.T_zero.symm
    rw [h1]
    exact ⟨fun hd => by rw [lp_coeff_T]; split_ifs <;> omega,
      fun hd => by rw [lp_coeff_T]; split_ifs <;> omega⟩
  | succ k ih =>
    rw [pow_succ', lp_coeff_delta_mul]
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [(ih (d - 2)).1 (by push_cast at hd ⊢; omega),
        (ih (d + 2)).1 (by push_cast at hd ⊢; omega)]; ring
    · rw [(ih (d - 2)).2 (by push_cast at hd ⊢; omega),
        (ih (d + 2)).2 (by push_cast at hd ⊢; omega)]; ring

lemma lp_coeff_list_sum (L : List LP) (d : ℤ) :
    L.sum.coeff d = (L.map (fun p => p.coeff d)).sum := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp [ih]

theorem lpSpan_rawBracket_le_of_isKnot (D : LinkDiagram) (hK : IsKnot D) :
    lpSpan (rawBracket D) ≤ 4 * crossingCount D + 4 := by
  have hmerge_le_one : numComp (mergeRel D) ≤ 1 := by
    have h1 : numComp (mergeRel D) ≤ numComp (graphRel D Pairing.empty (fun _ => .swap)) :=
      numComp_le_of_subrel (graphRel_sub_mergeRel D (fun _ => .swap))
    rw [← componentCount_eq_numComp D] at h1
    rw [hK] at h1
    exact h1
  have hsum_loops : (allPosState D).loops + (allNegState D).loops ≤ crossingCount D + 2 := by
    have := allPos_add_allNeg_le D
    omega
  let hi : ℤ := (crossingCount D : ℤ) + 2 * ((allPosState D).loops : ℤ)
  let lo : ℤ := -(crossingCount D : ℤ) - 2 * ((allNegState D).loops : ℤ)
  have hle : lpSpan (rawBracket D) ≤ (hi - lo).toNat := by
    apply lpSpan_le_of_bounds (by omega)
    · intro d hd
      rw [rawBracket_eq_sum_states, lp_coeff_list_sum, List.map_map]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
      dsimp only [Function.comp_apply]
      rw [lp_coeff_T_mul]
      have hsb := (state_degree_bounds D s).2
      exact (coeff_delta_pow_zero s.loops (d - s.signSum)).2 (by omega)
    · intro d hd
      rw [rawBracket_eq_sum_states, lp_coeff_list_sum, List.map_map]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
      dsimp only [Function.comp_apply]
      rw [lp_coeff_T_mul]
      have hsb := (state_degree_bounds D s).1
      exact (coeff_delta_pow_zero s.loops (d - s.signSum)).1 (by omega)
  have hspan_le : (hi - lo).toNat ≤ 4 * crossingCount D + 4 := by
    simp only [hi, lo]
    omega
  exact le_trans hle hspan_le

end KauffmanSpanBound
section ComponentCountInvariance

-- `Bool`-coloring count `boolColorTotal D = 2 ^ componentCount D`, proved invariant under all
-- 19 `LocalStep` moves so `ReidemeisterEq D₁ D₂ → componentCount D₁ = componentCount D₂`.

def delete2B (k i : ℕ) (hi : i ≤ k) (v : Fin (k + 2) → Bool) : Fin k → Bool :=
  fun x => v ⟨shiftUp2 i x.val, shiftUp2_lt_add_two hi x.isLt⟩

def insert2B (k i : ℕ) (hi : i ≤ k) (c : Bool) (v : Fin k → Bool) : Fin (k + 2) → Bool :=
  fun x =>
    if h0 : x.val = i then c
    else if h1 : x.val = i + 1 then c
    else v ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩

def swapB (k i : ℕ) (hi : i + 2 ≤ k) (v : Fin k → Bool) : Fin k → Bool :=
  fun x => v (swapFin i hi x)

lemma delete2B_lt {k i : ℕ} {hi : i ≤ k} (x : Fin k) (hx : x.val < i) (v : Fin (k + 2) → Bool) :
    delete2B k i hi v x = v ⟨x.val, by omega⟩ := by
  simp [delete2B, shiftUp2, hx]

lemma delete2B_ge {k i : ℕ} {hi : i ≤ k} (x : Fin k) (hx : i ≤ x.val) (v : Fin (k + 2) → Bool) :
    delete2B k i hi v x = v ⟨x.val + 2, by omega⟩ := by
  have h : ¬ (x.val < i) := by omega
  simp [delete2B, shiftUp2, h]

lemma insert2B_left (k i : ℕ) (hi : i ≤ k) (c : Bool) (v : Fin k → Bool) :
    insert2B k i hi c v ⟨i, by omega⟩ = c := by
  simp [insert2B]

lemma insert2B_right (k i : ℕ) (hi : i ≤ k) (c : Bool) (v : Fin k → Bool) :
    insert2B k i hi c v ⟨i + 1, by omega⟩ = c := by
  simp [insert2B]

lemma insert2B_lt {k i : ℕ} {hi : i ≤ k} (x : Fin (k + 2)) (hx : x.val < i) (c : Bool)
    (v : Fin k → Bool) : insert2B k i hi c v x = v ⟨x.val, by omega⟩ := by
  have h0 : x.val ≠ i := by omega
  have h1 : x.val ≠ i + 1 := by omega
  simp [insert2B, h0, h1, shiftDown2, hx]

lemma insert2B_gt {k i : ℕ} {hi : i ≤ k} (x : Fin (k + 2)) (hx : i + 2 ≤ x.val) (c : Bool)
    (v : Fin k → Bool) : insert2B k i hi c v x = v ⟨x.val - 2, by omega⟩ := by
  have h0 : x.val ≠ i := by omega
  have h1 : x.val ≠ i + 1 := by omega
  have hlt : ¬ (x.val < i) := by omega
  simp [insert2B, h0, h1, shiftDown2, hlt]

lemma swapB_left {k i : ℕ} {hi : i + 2 ≤ k} (v : Fin k → Bool) :
    swapB k i hi v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩ := by
  simp [swapB, swapFin]

lemma swapB_right {k i : ℕ} {hi : i + 2 ≤ k} (v : Fin k → Bool) :
    swapB k i hi v ⟨i + 1, by omega⟩ = v ⟨i, by omega⟩ := by
  simp [swapB, swapFin]

lemma swapB_other {k i : ℕ} {hi : i + 2 ≤ k} (v : Fin k → Bool) (x : Fin k)
    (h0 : x.val ≠ i) (h1 : x.val ≠ i + 1) : swapB k i hi v x = v x := by
  simp [swapB, swapFin, h0, h1]

lemma insert2B_eq_left {k i : ℕ} {hi : i ≤ k} (x : Fin (k + 2)) (hx : x.val = i) (c : Bool)
    (v : Fin k → Bool) : insert2B k i hi c v x = c := by
  simp [insert2B, hx]

lemma insert2B_eq_right {k i : ℕ} {hi : i ≤ k} (x : Fin (k + 2)) (hx : x.val = i + 1) (c : Bool)
    (v : Fin k → Bool) : insert2B k i hi c v x = c := by
  simp [insert2B, hx]

lemma swapB_eq_left {k i : ℕ} {hi : i + 2 ≤ k} (x : Fin k) (hx : x.val = i)
    (v : Fin k → Bool) : swapB k i hi v x = v ⟨i + 1, by omega⟩ := by
  simp [swapB, swapFin, hx]

lemma swapB_eq_right {k i : ℕ} {hi : i + 2 ≤ k} (x : Fin k) (hx : x.val = i + 1)
    (v : Fin k → Bool) : swapB k i hi v x = v ⟨i, by omega⟩ := by
  simp [swapB, swapFin, hx]

lemma swapB_invol (k i : ℕ) (hi : i + 2 ≤ k) (v : Fin k → Bool) :
    swapB k i hi (swapB k i hi v) = v := by
  funext x; simp [swapB, swapFin_invol]

def boolColorStep : ∀ {a b : ℕ}, Slice a b → ((Fin a → Bool) → ℕ) → ((Fin b → Bool) → ℕ)
  | _, _, .cup k i hi, f, v =>
    if v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩ then f (delete2B k i hi v) else 0
  | _, _, .cap k i hi, f, v =>
    ∑ c : Bool, f (insert2B k i hi c v)
  | _, _, .cross _ k i hi, f, v =>
    f (swapB k i hi v)

def boolColorEval : ∀ {a b : ℕ}, MorseTangle a b → ((Fin a → Bool) → ℕ) → ((Fin b → Bool) → ℕ)
  | _, _, .nil _, f => f
  | _, _, .cons s rest, f => boolColorEval rest (boolColorStep s f)

lemma boolColorEval_append : ∀ {a b c : ℕ} (t₁ : MorseTangle a b) (t₂ : MorseTangle b c)
    (f : (Fin a → Bool) → ℕ),
    boolColorEval (t₁.append t₂) f = boolColorEval t₂ (boolColorEval t₁ f)
  | _, _, _, .nil _, _, _ => rfl
  | _, _, _, .cons _ rest, t₂, _ => boolColorEval_append rest t₂ _

def boolColorTotal (D : LinkDiagram) : ℕ :=
  boolColorEval D (fun _ => 1) Fin.elim0

-- Compact proof of `boolColorEval` invariance under all 19 `LocalStep`s

lemma boolColorEval_localStep : ∀ {a b : ℕ} {u v : MorseTangle a b}, LocalStep u v →
    ∀ f : (Fin a → Bool) → ℕ, boolColorEval u f = boolColorEval v f
  | _, _, _, _, .snakeL k i hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have hterm : ∀ c : Bool,
        (if insert2B k (i + 1) hi c v ⟨i, by omega⟩ = insert2B k (i + 1) hi c v ⟨i + 1, by omega⟩
         then f (delete2B k i (Nat.le_of_succ_le hi) (insert2B k (i + 1) hi c v)) else 0) =
        if c = v ⟨i, by omega⟩ then f v else 0 := by
      intro c
      rw [insert2B_lt ⟨i, by omega⟩ (by dsimp; omega), insert2B_left]
      by_cases hc : c = v ⟨i, by omega⟩
      · subst hc
        simp only [↓reduceIte]
        congr 1; funext x
        by_cases hlt : x.val < i
        · rw [delete2B_lt x hlt, insert2B_lt _ (by dsimp; omega)]
        · by_cases heq : x.val = i
          · rw [delete2B_ge x (by omega)]
            rw [show (⟨x.val + 2, by omega⟩ : Fin (k + 2)) = ⟨(i + 1) + 1, by omega⟩ from
              Fin.ext (by dsimp; omega), insert2B_right]
            congr 1; exact Fin.ext heq.symm
          · rw [delete2B_ge x (by omega), insert2B_gt _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by dsimp; omega))
      · simp [hc, eq_comm]
    simp [hterm]
  | _, _, _, _, .snakeR k i hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have hterm : ∀ c : Bool,
        (if insert2B k i (Nat.le_of_succ_le hi) c v ⟨i + 1, by omega⟩ =
            insert2B k i (Nat.le_of_succ_le hi) c v ⟨i + 2, by omega⟩
         then f (delete2B k (i + 1) hi (insert2B k i (Nat.le_of_succ_le hi) c v)) else 0) =
        if c = v ⟨i, by omega⟩ then f v else 0 := by
      intro c
      rw [insert2B_right, insert2B_gt ⟨i + 2, by omega⟩ (by dsimp; omega)]
      have hsub : (⟨i + 2 - 2, by omega⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsub]
      by_cases hc : c = v ⟨i, by omega⟩
      · subst hc
        simp only [↓reduceIte]
        congr 1; funext x
        by_cases hlt : x.val < i
        · rw [delete2B_lt x (by omega), insert2B_lt _ (by dsimp; omega)]
        · by_cases heq : x.val = i
          · rw [delete2B_lt x (by omega)]
            rw [show (⟨x.val, by omega⟩ : Fin (k + 2)) = ⟨i, by omega⟩ from
              Fin.ext (by dsimp; omega), insert2B_left]
            congr 1; exact Fin.ext heq.symm
          · rw [delete2B_ge x (by omega), insert2B_gt _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by dsimp; omega))
      · simp [hc]
    simp [hterm]
  | _, _, _, _, .farCupCup k i j hij hj, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have h1 : delete2B (k + 2) (j + 2) (Nat.add_le_add_right hj 2) v ⟨i, by omega⟩ =
        v ⟨i, by omega⟩ := delete2B_lt _ (by dsimp; omega) v
    have h2 : delete2B (k + 2) (j + 2) (Nat.add_le_add_right hj 2) v ⟨i + 1, by omega⟩ =
        v ⟨i + 1, by omega⟩ := delete2B_lt _ (by dsimp; omega) v
    have h3 : delete2B (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)) v
        ⟨j, by omega⟩ = v ⟨j + 2, by omega⟩ := delete2B_ge _ (by dsimp; omega) v
    have h4 : delete2B (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)) v
        ⟨j + 1, by omega⟩ = v ⟨j + 3, by omega⟩ := delete2B_ge _ (by dsimp; omega) v
    rw [h1, h2, h3, h4]
    have hdel : delete2B k i (Nat.le_trans hij hj)
        (delete2B (k + 2) (j + 2) (Nat.add_le_add_right hj 2) v) =
        delete2B k j hj (delete2B (k + 2) i
          (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2)) v) := by
      funext x; simp only [delete2B]; congr 1; apply Fin.ext; exact shiftUp2_far hij x.val
    rw [hdel]; split_ifs <;> rfl
  | _, _, _, _, .farCapCap k i j hij hj, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    rw [Finset.sum_comm]
    congr 1; funext c₁; congr 1; funext c₂
    congr 1; funext x
    by_cases h1 : x.val < i
    · rw [insert2B_lt _ (by omega), insert2B_lt _ (by dsimp; omega),
        insert2B_lt _ h1, insert2B_lt _ (by dsimp; omega)]
    · by_cases h2 : x.val = i
      · rw [insert2B_lt _ (by omega), insert2B_eq_left _ (by dsimp; omega), insert2B_eq_left _ h2]
      · by_cases h3 : x.val = i + 1
        · rw [insert2B_lt _ (by omega), insert2B_eq_right _ (by dsimp; omega),
            insert2B_eq_right _ h3]
        · by_cases h4 : x.val < j + 2
          · rw [insert2B_lt _ h4, insert2B_gt _ (by dsimp; omega),
              insert2B_gt _ (by omega), insert2B_lt _ (by dsimp; omega)]
          · by_cases h5 : x.val = j + 2
            · rw [insert2B_eq_left _ h5, insert2B_gt _ (by omega),
                insert2B_eq_left _ (by dsimp; omega)]
            · by_cases h6 : x.val = j + 3
              · rw [insert2B_eq_right _ (by omega), insert2B_gt _ (by omega),
                  insert2B_eq_right _ (by dsimp; omega)]
              · rw [insert2B_gt _ (by omega), insert2B_gt _ (by dsimp; omega),
                  insert2B_gt _ (by omega), insert2B_gt _ (by dsimp; omega)]
  | _, _, _, _, .farCupCapL k i j hij hj, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have hterm : ∀ c : Bool,
        (if insert2B (k + 2) (j + 2) (Nat.add_le_add_right hj 2) c v ⟨i, by omega⟩ =
            insert2B (k + 2) (j + 2) (Nat.add_le_add_right hj 2) c v ⟨i + 1, by omega⟩
         then f (delete2B (k + 2) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_add_right k 2))
           (insert2B (k + 2) (j + 2) (Nat.add_le_add_right hj 2) c v)) else 0) =
        if v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩
        then f (insert2B k j hj c (delete2B k i (Nat.le_trans hij hj) v)) else 0 := by
      intro c
      rw [insert2B_lt _ (by dsimp; omega), insert2B_lt _ (by dsimp; omega)]
      split_ifs
      · congr 1; funext x
        by_cases h1 : x.val < i
        · rw [delete2B_lt _ h1, insert2B_lt _ (by dsimp; omega),
            insert2B_lt _ (by omega), delete2B_lt _ (by dsimp; omega)]
        · by_cases h2 : x.val < j
          · rw [delete2B_ge _ (by omega), insert2B_lt _ (by dsimp; omega),
              insert2B_lt _ h2, delete2B_ge _ (by dsimp; omega)]
          · by_cases h3 : x.val = j
            · rw [delete2B_ge _ (by omega), insert2B_eq_left _ (by dsimp; omega),
                insert2B_eq_left _ h3]
            · by_cases h4 : x.val = j + 1
              · rw [delete2B_ge _ (by omega), insert2B_eq_right _ (by dsimp; omega),
                  insert2B_eq_right _ h4]
              · rw [delete2B_ge _ (by omega), insert2B_gt _ (by dsimp; omega),
                  insert2B_gt _ (by omega), delete2B_ge _ (by dsimp; omega)]
                exact congrArg v (Fin.ext (by dsimp; omega))
      · rfl
    simp only [hterm]; split_ifs <;> simp
  | _, _, _, _, .farCupCapR k i j hji hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have hterm : ∀ c : Bool,
        (if insert2B (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)) c v
              ⟨i + 2, by omega⟩ =
            insert2B (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)) c v
              ⟨i + 2 + 1, by omega⟩
         then f (delete2B (k + 2) (i + 2) (Nat.add_le_add_right hi 2)
           (insert2B (k + 2) j (Nat.le_trans (Nat.le_trans hji hi) (Nat.le_add_right k 2)) c v))
         else 0) =
        if v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩
        then f (insert2B k j (Nat.le_trans hji hi) c (delete2B k i hi v)) else 0 := by
      intro c
      rw [insert2B_gt _ (by dsimp; omega), insert2B_gt _ (by dsimp; omega)]
      have h0 : (⟨i + 2 - 2, by omega⟩ : Fin (k + 2)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      have h1 : (⟨i + 2 + 1 - 2, by omega⟩ : Fin (k + 2)) = ⟨i + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h0, h1]
      split_ifs
      · congr 1; funext x
        by_cases h1 : x.val < j
        · rw [delete2B_lt _ (by omega), insert2B_lt _ (by dsimp; omega),
            insert2B_lt _ h1, delete2B_lt _ (by dsimp; omega)]
        · by_cases h2 : x.val = j
          · rw [delete2B_lt _ (by omega), insert2B_eq_left _ (by dsimp; omega),
              insert2B_eq_left _ h2]
          · by_cases h3 : x.val = j + 1
            · rw [delete2B_lt _ (by omega), insert2B_eq_right _ (by dsimp; omega),
                insert2B_eq_right _ h3]
            · by_cases h4 : x.val < i + 2
              · rw [delete2B_lt _ h4, insert2B_gt _ (by dsimp; omega),
                  insert2B_gt _ (by omega), delete2B_lt _ (by dsimp; omega)]
              · rw [delete2B_ge _ (by omega), insert2B_gt _ (by dsimp; omega),
                  insert2B_gt _ (by omega), delete2B_ge _ (by dsimp; omega)]
                exact congrArg v (Fin.ext (by dsimp; omega))
      · rfl
    rw [Finset.sum_congr rfl (fun c _ => hterm c)]; split_ifs <;> simp
  | _, _, _, _, .farCupCrossL pos k i j hij hj, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    rw [swapB_other v ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      swapB_other v ⟨i + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    split_ifs
    · congr 1; funext x
      by_cases h1 : x.val < i
      · rw [delete2B_lt _ h1, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
          swapB_other _ _ (by omega) (by omega), delete2B_lt _ h1]
      · by_cases h2 : x.val = j
        · rw [delete2B_ge _ (by omega), swapB_eq_left _ (by dsimp; omega),
            swapB_eq_left _ h2, delete2B_ge _ (by dsimp; omega)]
        · by_cases h3 : x.val = j + 1
          · rw [delete2B_ge _ (by omega), swapB_eq_right _ (by dsimp; omega),
              swapB_eq_right _ h3, delete2B_ge _ (by dsimp; omega)]
          · rw [delete2B_ge _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
              swapB_other _ _ h2 h3, delete2B_ge _ (by omega)]
    · rfl
  | _, _, _, _, .farCupCrossR pos k i j hji hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    rw [swapB_other v ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      swapB_other v ⟨i + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    split_ifs
    · congr 1; funext x
      by_cases h1 : x.val = j
      · rw [delete2B_lt _ (by omega), swapB_eq_left _ (by dsimp; omega),
          swapB_eq_left _ h1, delete2B_lt _ (by dsimp; omega)]
      · by_cases h2 : x.val = j + 1
        · rw [delete2B_lt _ (by omega), swapB_eq_right _ (by dsimp; omega),
            swapB_eq_right _ h2, delete2B_lt _ (by dsimp; omega)]
        · by_cases h3 : x.val < i
          · rw [delete2B_lt _ h3, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
              swapB_other _ _ h1 h2, delete2B_lt _ h3]
          · rw [delete2B_ge _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
              swapB_other _ _ h1 h2, delete2B_ge _ (by omega)]
    · rfl
  | _, _, _, _, .farCapCrossL pos k i j hij hj, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    congr 1; funext c; congr 1; funext x
    by_cases h1 : x.val < i
    · rw [swapB_other _ _ (by omega) (by omega), insert2B_lt _ h1,
        insert2B_lt _ h1, swapB_other _ _ (by dsimp; omega) (by dsimp; omega)]
    · by_cases h2 : x.val = i
      · rw [swapB_other _ _ (by omega) (by omega), insert2B_eq_left _ h2, insert2B_eq_left _ h2]
      · by_cases h3 : x.val = i + 1
        · rw [swapB_other _ _ (by omega) (by omega), insert2B_eq_right _ h3,
            insert2B_eq_right _ h3]
        · by_cases h4 : x.val = j + 2
          · rw [swapB_eq_left _ h4, insert2B_gt _ (by dsimp; omega),
              insert2B_gt _ (by omega), swapB_eq_left _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by dsimp; omega))
          · by_cases h5 : x.val = j + 3
            · rw [swapB_eq_right _ (by omega), insert2B_gt _ (by dsimp; omega),
                insert2B_gt _ (by omega), swapB_eq_right _ (by dsimp; omega)]
              exact congrArg v (Fin.ext (by dsimp; omega))
            · rw [swapB_other _ _ h4 (by omega), insert2B_gt _ (by omega),
                insert2B_gt _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega)]
  | _, _, _, _, .farCapCrossR pos k i j hji hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    congr 1; funext c; congr 1; funext x
    by_cases h1 : x.val = j
    · rw [swapB_eq_left _ h1, insert2B_lt _ (by dsimp; omega),
        insert2B_lt _ (by omega), swapB_eq_left _ (by dsimp; omega)]
    · by_cases h2 : x.val = j + 1
      · rw [swapB_eq_right _ h2, insert2B_lt _ (by dsimp; omega),
          insert2B_lt _ (by omega), swapB_eq_right _ (by dsimp; omega)]
      · by_cases h3 : x.val < i
        · rw [swapB_other _ _ h1 h2, insert2B_lt _ h3,
            insert2B_lt _ h3, swapB_other _ _ (by dsimp; omega) (by dsimp; omega)]
        · by_cases h4 : x.val = i
          · rw [swapB_other _ _ h1 h2, insert2B_eq_left _ h4, insert2B_eq_left _ h4]
          · by_cases h5 : x.val = i + 1
            · rw [swapB_other _ _ h1 h2, insert2B_eq_right _ h5, insert2B_eq_right _ h5]
            · rw [swapB_other _ _ h1 h2, insert2B_gt _ (by omega),
                insert2B_gt _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega)]
  | _, _, _, _, .farCrossCross p₁ p₂ k i j hij hj, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    congr 1; funext x
    by_cases h1 : x.val = i
    · rw [swapB_eq_left _ h1, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
        swapB_other _ _ (by omega) (by omega), swapB_eq_left _ h1]
    · by_cases h2 : x.val = i + 1
      · rw [swapB_eq_right _ h2, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
          swapB_other _ _ (by omega) (by omega), swapB_eq_right _ h2]
      · by_cases h3 : x.val = j
        · rw [swapB_other _ _ h1 h2, swapB_eq_left _ h3, swapB_eq_left _ h3,
            swapB_other _ _ (by dsimp; omega) (by dsimp; omega)]
        · by_cases h4 : x.val = j + 1
          · rw [swapB_other _ _ h1 h2, swapB_eq_right _ h4, swapB_eq_right _ h4,
              swapB_other _ _ (by dsimp; omega) (by dsimp; omega)]
          · rw [swapB_other _ _ h1 h2, swapB_other _ _ h3 h4,
              swapB_other _ _ h3 h4, swapB_other _ _ h1 h2]
  | _, _, _, _, .rotL pos k i hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have hterm : ∀ c : Bool,
        (if swapB (k + 2) (i + 1) (by omega) (insert2B k (i + 2) hi c v) ⟨i, by omega⟩ =
            swapB (k + 2) (i + 1) (by omega) (insert2B k (i + 2) hi c v) ⟨i + 1, by omega⟩
         then f (delete2B k i (Nat.le_trans (Nat.le_add_right i 2) hi)
           (swapB (k + 2) (i + 1) (by omega) (insert2B k (i + 2) hi c v))) else 0) =
        if c = v ⟨i, by omega⟩ then f (swapB k i hi v) else 0 := by
      intro c
      rw [swapB_other _ _ (by dsimp; omega) (by dsimp; omega), swapB_left,
        insert2B_lt _ (by dsimp; omega), insert2B_left]
      by_cases hc : c = v ⟨i, by omega⟩
      · subst hc; simp only [↓reduceIte]
        have hi0 : i < k := by omega
        have hi1 : i + 1 < k := by omega
        congr 1; funext x
        by_cases h0 : x.val = i
        · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
          rw [delete2B_ge _ (by dsimp; omega), swapB_right, insert2B_lt _ (by dsimp; omega),
            swapB_left]
        · by_cases h1 : x.val = i + 1
          · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
            rw [delete2B_ge _ (by dsimp; omega),
              swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
              show (⟨i + 1 + 2, by omega⟩ : Fin (k + 2)) = ⟨(i + 2) + 1, by omega⟩ from rfl,
              insert2B_right, swapB_right]
          · rw [swapB_other _ _ h0 h1]
            by_cases hlt : x.val < i
            · rw [delete2B_lt _ hlt, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
                insert2B_lt _ (by dsimp; omega)]
            · rw [delete2B_ge _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
                insert2B_gt _ (by dsimp; omega)]
              exact congrArg v (Fin.ext (by dsimp; omega))
      · simp [hc, eq_comm]
    rw [Finset.sum_congr rfl (fun c _ => hterm c)]; simp
  | _, _, _, _, .rotR pos k i hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have hterm : ∀ c : Bool,
        (if swapB (k + 2) (i + 1) (by omega)
              (insert2B k i (Nat.le_trans (Nat.le_add_right i 2) hi) c v) ⟨i + 2, by omega⟩ =
            swapB (k + 2) (i + 1) (by omega)
              (insert2B k i (Nat.le_trans (Nat.le_add_right i 2) hi) c v) ⟨i + 2 + 1, by omega⟩
         then f (delete2B k (i + 2) hi
           (swapB (k + 2) (i + 1) (by omega)
             (insert2B k i (Nat.le_trans (Nat.le_add_right i 2) hi) c v)))
         else 0) =
        if c = v ⟨i + 1, by omega⟩ then f (swapB k i hi v) else 0 := by
      intro c
      rw [swapB_right, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
        insert2B_right, insert2B_gt _ (by dsimp; omega)]
      have hsub : (⟨i + 2 + 1 - 2, by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub]
      by_cases hc : c = v ⟨i + 1, by omega⟩
      · subst hc; simp only [↓reduceIte]
        have hi0 : i < k := by omega
        have hi1 : i + 1 < k := by omega
        congr 1; funext x
        by_cases h0 : x.val = i
        · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
          rw [delete2B_lt _ (by dsimp; omega),
            swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
            insert2B_left, swapB_left]
        · by_cases h1 : x.val = i + 1
          · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
            rw [delete2B_lt _ (by dsimp; omega), swapB_left,
              insert2B_gt _ (by dsimp; omega), swapB_right]
            exact congrArg v (Fin.ext (by dsimp; omega))
          · rw [swapB_other _ _ h0 h1]
            by_cases hlt : x.val < i
            · rw [delete2B_lt _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
                insert2B_lt _ (by dsimp; omega)]
            · rw [delete2B_ge _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
                insert2B_gt _ (by dsimp; omega)]
              exact congrArg v (Fin.ext (by dsimp; omega))
      · simp [hc]
    rw [Finset.sum_congr rfl (fun c _ => hterm c)]; simp
  | _, _, _, _, .r1Right pos k i hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have hterm : ∀ c : Bool,
        (if swapB (k + 2) i (by omega) (insert2B k (i + 1) hi c v) ⟨i + 1, by omega⟩ =
            swapB (k + 2) i (by omega) (insert2B k (i + 1) hi c v) ⟨i + 1 + 1, by omega⟩
         then f (delete2B k (i + 1) hi
           (swapB (k + 2) i (by omega) (insert2B k (i + 1) hi c v))) else 0) =
        if c = v ⟨i, by omega⟩ then f v else 0 := by
      intro c
      rw [swapB_right, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
        insert2B_lt _ (by dsimp; omega), insert2B_right]
      by_cases hc : c = v ⟨i, by omega⟩
      · subst hc; simp only [↓reduceIte]
        have hi0 : i < k := by omega
        congr 1; funext x
        by_cases hlt : x.val < i
        · rw [delete2B_lt _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
            insert2B_lt _ (by dsimp; omega)]
        · by_cases heq : x.val = i
          · have hx : x = ⟨i, hi0⟩ := Fin.ext heq; subst hx
            rw [delete2B_lt _ (by dsimp; omega), swapB_left, insert2B_left]
          · rw [delete2B_ge _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
              insert2B_gt _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by dsimp; omega))
      · simp [hc, eq_comm]
    rw [Finset.sum_congr rfl (fun c _ => hterm c)]; simp
  | _, _, _, _, .r1Left pos k i hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    have hterm : ∀ c : Bool,
        (if swapB (k + 2) (i + 1) (by omega)
              (insert2B k i (Nat.le_of_succ_le hi) c v) ⟨i, by omega⟩ =
            swapB (k + 2) (i + 1) (by omega)
              (insert2B k i (Nat.le_of_succ_le hi) c v) ⟨i + 1, by omega⟩
         then f (delete2B k i (Nat.le_of_succ_le hi)
           (swapB (k + 2) (i + 1) (by omega) (insert2B k i (Nat.le_of_succ_le hi) c v))) else 0) =
        if c = v ⟨i, by omega⟩ then f v else 0 := by
      intro c
      rw [swapB_other _ _ (by dsimp; omega) (by dsimp; omega), swapB_left,
        insert2B_left, insert2B_gt _ (by dsimp; omega)]
      have hsub : (⟨i + 2 - 2, by omega⟩ : Fin k) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsub]
      by_cases hc : c = v ⟨i, by omega⟩
      · subst hc; simp only [↓reduceIte]
        have hi0 : i < k := by omega
        congr 1; funext x
        by_cases hlt : x.val < i
        · rw [delete2B_lt _ hlt, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
            insert2B_lt _ (by dsimp; omega)]
        · by_cases heq : x.val = i
          · have hx : x = ⟨i, hi0⟩ := Fin.ext heq; subst hx
            rw [delete2B_ge _ (by dsimp; omega), swapB_right, insert2B_right]
          · rw [delete2B_ge _ (by omega), swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
              insert2B_gt _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by dsimp; omega))
      · simp [hc]
    rw [Finset.sum_congr rfl (fun c _ => hterm c)]; simp
  | _, _, _, _, .r1Cup pos k i hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep, swapB_left, swapB_right]
    have hdel : delete2B k i hi (swapB (k + 2) i (Nat.add_le_add_right hi 2) v) =
        delete2B k i hi v := by
      funext x
      simp only [delete2B]
      exact swapB_other v _ (shiftUp2_ne_i i x.val) (shiftUp2_ne_i1 i x.val)
    rw [hdel]; by_cases h : v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩ <;> simp [h, eq_comm]
  | _, _, _, _, .r1Cap pos k i hi, f => by
    funext v
    have hi0 : i < k + 2 := by omega
    have hi1 : i + 1 < k + 2 := by omega
    simp only [boolColorEval, boolColorStep]
    congr 1; funext c; congr 1; funext x
    by_cases h0 : x.val = i
    · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
      rw [swapB_left, insert2B_right, insert2B_left]
    · by_cases h1 : x.val = i + 1
      · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
        rw [swapB_right, insert2B_left, insert2B_right]
      · exact swapB_other _ x h0 h1
  | _, _, _, _, .r2 pos k i hi, f => by
    funext v; simp [boolColorEval, boolColorStep, swapB_invol]
  | _, _, _, _, .r3 pos k i hi, f => by
    funext v
    simp only [boolColorEval, boolColorStep]
    congr 1; funext x
    by_cases h0 : x.val = i
    · rw [swapB_eq_left _ h0, swapB_left,
        swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
        swapB_other _ _ (by omega) (by omega), swapB_eq_left _ h0, swapB_left]
    · by_cases h1 : x.val = i + 1
      · rw [swapB_eq_right _ h1, swapB_other _ _ (by dsimp; omega) (by dsimp; omega),
          swapB_left, swapB_eq_left _ h1,
          swapB_other _ _ (by dsimp; omega) (by dsimp; omega), swapB_right]
      · by_cases h2 : x.val = i + 2
        · rw [swapB_other _ _ h0 h1, swapB_eq_right _ (by omega), swapB_right,
            swapB_eq_right _ (by omega), swapB_right,
            swapB_other _ _ (by dsimp; omega) (by dsimp; omega)]
        · rw [swapB_other _ _ h0 h1, swapB_other _ _ h1 (by omega),
            swapB_other _ _ h0 h1, swapB_other _ _ h1 (by omega),
            swapB_other _ _ h0 h1, swapB_other _ _ h1 (by omega)]

lemma boolColorTotal_eq_of_reidemeisterEq {D₁ D₂ : LinkDiagram} (h : ReidemeisterEq D₁ D₂) :
    boolColorTotal D₁ = boolColorTotal D₂ := by
  induction h with
  | rel _ _ hs =>
    cases hs with
    | @mk a b pre u v suf hl =>
      simp only [boolColorTotal, boolColorEval_append, boolColorEval_localStep hl]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

-- Exact formula `boolColorTotal D = 2 ^ componentCount D`

def pairingCompat {k : ℕ} (p : Pairing k) (v : Fin k → Bool) : Prop :=
  ∀ x : Fin k, v x = v ⟨p.fn x.val, p.lt x.val x.isLt⟩

instance instDecidablePairingCompat {k : ℕ} (p : Pairing k) (v : Fin k → Bool) :
    Decidable (pairingCompat p v) :=
  Fintype.decidableForallFintype

lemma boolColorEval_pairing {a b : ℕ} (t : MorseTangle a b) (p : Pairing a) (c : ℕ) :
    ∃ q : Pairing b, q.fn = (traceComponents t p.fn c).1 ∧
      ∀ v : Fin b → Bool,
        boolColorEval t (fun w => if pairingCompat p w then 2 ^ c else 0) v =
          if pairingCompat q v then 2 ^ (traceComponents t p.fn c).2 else 0 := by
  induction t generalizing c with
  | nil k => exact ⟨p, rfl, fun _ => rfl⟩
  | @cons a b d s rest ih =>
    cases s with
    | cup _ i hi =>
      have hi0 : i < a + 2 := by omega
      have hi1 : i + 1 < a + 2 := by omega
      obtain ⟨q, hq_fn, hq_ev⟩ := ih (stepCupP a i hi p) c
      refine ⟨q, hq_fn, fun v => ?_⟩
      simp only [boolColorEval]
      have hstep : boolColorStep (.cup a i hi) (fun w => if pairingCompat p w then 2 ^ c else 0) =
          fun w => if pairingCompat (stepCupP a i hi p) w then 2 ^ c else 0 := by
        funext w
        simp only [boolColorStep]
        have hiff : (w ⟨i, hi0⟩ = w ⟨i + 1, hi1⟩ ∧
            pairingCompat p (delete2B a i hi w)) ↔ pairingCompat (stepCupP a i hi p) w := by
          constructor
          · rintro ⟨heq, hcomp⟩ x
            by_cases h0 : x.val = i
            · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
              simpa [stepCupP, stepCup] using heq
            · by_cases h1 : x.val = i + 1
              · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
                simpa [stepCupP, stepCup, show i + 1 ≠ i by omega] using heq.symm
              · have h := hcomp ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩
                simp only [delete2B, shiftUp2_shiftDown2 i x.val h0 h1, Fin.eta] at h
                convert h using 2
                apply Fin.ext; simp [stepCupP, stepCup, h0, h1]
          · intro hcomp
            refine ⟨?_, fun y => ?_⟩
            · simpa [stepCupP, stepCup] using hcomp ⟨i, hi0⟩
            · have h := hcomp ⟨shiftUp2 i y.val, shiftUp2_lt_add_two hi y.isLt⟩
              simp only [delete2B]
              convert h using 2
              apply Fin.ext; simp [stepCupP, stepCup, shiftUp2_ne_i, shiftUp2_ne_i1,
                shiftDown2_shiftUp2]
        by_cases h : pairingCompat (stepCupP a i hi p) w
        · have ⟨h1, h2⟩ := hiff.mpr h; simp [h, h1, h2]
        · simp only [h, ↓reduceIte]
          split_ifs with h1 h2
          · exact absurd (hiff.mp ⟨h1, h2⟩) h
          · rfl
          · rfl
      rw [hstep]; exact hq_ev v
    | cross pos _ i hi =>
      obtain ⟨q, hq_fn, hq_ev⟩ := ih (stepSwapP a i hi p) c
      refine ⟨q, hq_fn, fun v => ?_⟩
      simp only [boolColorEval]
      have hstep : boolColorStep (.cross pos a i hi)
            (fun w => if pairingCompat p w then 2 ^ c else 0) =
          fun w => if pairingCompat (stepSwapP a i hi p) w then 2 ^ c else 0 := by
        funext w
        simp only [boolColorStep]
        have hiff : pairingCompat p (swapB a i hi w) ↔ pairingCompat (stepSwapP a i hi p) w := by
          have hsw_val : ∀ x : Fin a, (swapFin i hi x).val =
              if x.val = i then i + 1 else if x.val = i + 1 then i else x.val := by
            intro x; unfold swapFin; split_ifs <;> rfl
          constructor
          · intro hcomp x
            have h := hcomp (swapFin i hi x)
            simp only [swapB, swapFin_invol] at h
            convert h using 2
            apply Fin.ext; simp [stepSwapP, stepSwap, hsw_val]
          · intro hcomp x
            have h := hcomp (swapFin i hi x)
            simp only [swapB]
            convert h using 2
            apply Fin.ext
            have h1 := hsw_val ⟨p.fn x.val, p.lt x.val x.isLt⟩
            have h2 := hsw_val x
            simp only [stepSwapP, stepSwap, h1, h2]
            have hinv : (if (if x.val = i then i + 1 else if x.val = i + 1 then i else x.val) = i
                then i + 1
                else if (if x.val = i then i + 1 else if x.val = i + 1 then i else x.val) = i + 1
                then i
                else (if x.val = i then i + 1 else if x.val = i + 1 then i else x.val)) =
                  x.val := by
              split_ifs <;> omega
            rw [hinv]
        by_cases h : pairingCompat (stepSwapP a i hi p) w
        · simp [h, hiff.mpr h]
        · simp [h, show ¬ pairingCompat p (swapB a i hi w) from fun h' => h (hiff.mp h')]
      rw [hstep]; exact hq_ev v
    | cap _ i hi =>
      have hi0 : i < b + 2 := by omega
      have hi1 : i + 1 < b + 2 := by omega
      have hfn : (stepCap i p.fn c).1 = (stepCapP b i hi p).1.fn := by
        funext x; by_cases hcl : p.fn i = i + 1 <;> simp [stepCap, stepCapP, hcl]
      have hc : (stepCap i p.fn c).2 = if (stepCapP b i hi p).2 then c + 1 else c := by
        by_cases hcl : p.fn i = i + 1 <;> simp [stepCap, stepCapP, hcl]
      obtain ⟨q, hq_fn, hq_ev⟩ := ih (stepCapP b i hi p).1
        (if (stepCapP b i hi p).2 then c + 1 else c)
      refine ⟨q, by simp only [traceComponents, stepSlice, hfn, hc]; exact hq_fn, fun v => ?_⟩
      simp only [boolColorEval, traceComponents, stepSlice, hfn, hc]
      have hstep : boolColorStep (.cap b i hi) (fun w => if pairingCompat p w then 2 ^ c else 0) =
          fun w => if pairingCompat (stepCapP b i hi p).1 w
            then 2 ^ (if (stepCapP b i hi p).2 then c + 1 else c) else 0 := by
        funext w
        simp only [boolColorStep]
        by_cases hcl : p.fn i = i + 1
        · have hpi1 : p.fn (i + 1) = i := by rw [← hcl, p.invol i hi0]
          have hr2 : (stepCapP b i hi p).2 = true := by simp [stepCapP, hcl]
          simp only [hr2, ↓reduceIte]
          have hiff : ∀ col : Bool,
              pairingCompat p (insert2B b i hi col w) ↔ pairingCompat (stepCapP b i hi p).1 w := by
            intro col
            constructor
            · intro hcomp y
              have h := hcomp ⟨shiftUp2 i y.val, shiftUp2_lt_add_two hi y.isLt⟩
              have hne := capAux_ne_i hi p (shiftUp2_ne_i i y.val) (shiftUp2_ne_i1 i y.val)
              rw [capAux_of_closed hcl] at hne
              simp only [insert2B, shiftUp2_ne_i, shiftUp2_ne_i1, hne.1, hne.2, ↓reduceDIte,
                shiftDown2_shiftUp2, Fin.eta] at h
              convert h using 2
              apply Fin.ext; simp [stepCapP, stepCap_eq_capAux, capAux_of_closed hcl]
            · intro hcomp x
              by_cases h0 : x.val = i
              · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
                have hpx : (⟨p.fn i, p.lt i hi0⟩ : Fin (b + 2)) = ⟨i + 1, hi1⟩ := Fin.ext hcl
                rw [hpx, insert2B_left, insert2B_right]
              · by_cases h1 : x.val = i + 1
                · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
                  have hpx : (⟨p.fn (i + 1), p.lt (i + 1) hi1⟩ : Fin (b + 2)) =
                      ⟨i, hi0⟩ := Fin.ext hpi1
                  rw [hpx, insert2B_right, insert2B_left]
                · have hpx0 : p.fn x.val ≠ i := fun h => h1 (p.fn_inj (h.trans hpi1.symm))
                  have hpx1 : p.fn x.val ≠ i + 1 := fun h => h0 (p.fn_inj (h.trans hcl.symm))
                  have h := hcomp ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩
                  simp only [insert2B, h0, h1, hpx0, hpx1, ↓reduceDIte]
                  convert h using 2
                  apply Fin.ext
                  simp [stepCapP, stepCap_eq_capAux, capAux_of_closed hcl,
                    shiftUp2_shiftDown2 i x.val h0 h1]
          simp only [hiff]
          by_cases h : pairingCompat (stepCapP b i hi p).1 w
          · simp [h, pow_succ']
          · simp [h]
        · have hr2 : (stepCapP b i hi p).2 = false := by simp [stepCapP, hcl]
          simp only [hr2, Bool.false_eq_true, ↓reduceIte]
          have ha0 : p.fn i ≠ i := p.ne i hi0
          have hb1 : p.fn (i + 1) ≠ i + 1 := p.ne (i + 1) hi1
          have hb0 : p.fn (i + 1) ≠ i := fun h => by
            have := p.invol (i + 1) hi1; rw [h] at this; exact hcl this
          have hab : p.fn (i + 1) ≠ p.fn i := fun h => by have := p.fn_inj h; omega
          let aFin : Fin b := ⟨shiftDown2 i (p.fn i),
            shiftDown2_lt_of_ne hi (p.lt i hi0) ha0 hcl⟩
          let bFin : Fin b := ⟨shiftDown2 i (p.fn (i + 1)),
            shiftDown2_lt_of_ne hi (p.lt (i + 1) hi1) hb0 hb1⟩
          have hiff : ∀ col : Bool,
              pairingCompat p (insert2B b i hi col w) ↔
                (col = w aFin ∧ pairingCompat (stepCapP b i hi p).1 w) := by
            intro col
            constructor
            · intro hcomp
              have hca : col = w aFin := by
                have h := hcomp ⟨i, hi0⟩
                simp only [insert2B_left] at h
                simpa [insert2B, ha0, hcl, aFin] using h
              have hcb : col = w bFin := by
                have h := hcomp ⟨i + 1, hi1⟩
                simp only [insert2B_right] at h
                simpa [insert2B, hb0, hb1, bFin] using h
              refine ⟨hca, fun y => ?_⟩
              by_cases hya : shiftUp2 i y.val = p.fn i
              · have hy : y = aFin := Fin.ext (by dsimp [aFin]; rw [← hya, shiftDown2_shiftUp2])
                have htarget : (⟨(stepCapP b i hi p).1.fn y.val,
                    (stepCapP b i hi p).1.lt y.val y.isLt⟩ : Fin b) = bFin :=
                  Fin.ext (by simp [stepCapP, stepCap_eq_capAux, hya, capAux_of_a hcl, bFin])
                rw [htarget, hy, ← hca, hcb]
              · by_cases hyb : shiftUp2 i y.val = p.fn (i + 1)
                · have hy : y = bFin := Fin.ext (by dsimp [bFin]; rw [← hyb, shiftDown2_shiftUp2])
                  have htarget : (⟨(stepCapP b i hi p).1.fn y.val,
                      (stepCapP b i hi p).1.lt y.val y.isLt⟩ : Fin b) = aFin :=
                    Fin.ext (by simp [stepCapP, stepCap_eq_capAux, hyb, capAux_of_b hcl hab, aFin])
                  rw [htarget, hy, ← hcb, hca]
                · have h := hcomp ⟨shiftUp2 i y.val, shiftUp2_lt_add_two hi y.isLt⟩
                  have hne := capAux_ne_i hi p (shiftUp2_ne_i i y.val) (shiftUp2_ne_i1 i y.val)
                  rw [capAux_of_other hcl hya hyb] at hne
                  simp only [insert2B, shiftUp2_ne_i, shiftUp2_ne_i1, hne.1, hne.2, ↓reduceDIte,
                    shiftDown2_shiftUp2, Fin.eta] at h
                  convert h using 2
                  apply Fin.ext
                  simp [stepCapP, stepCap_eq_capAux, capAux_of_other hcl hya hyb]
            · rintro ⟨hca, hcomp⟩ x
              have hcb : col = w bFin := by
                have h := hcomp aFin
                have htarget : (⟨(stepCapP b i hi p).1.fn aFin.val,
                    (stepCapP b i hi p).1.lt aFin.val aFin.isLt⟩ : Fin b) = bFin :=
                  Fin.ext (by
                    simp [stepCapP, stepCap_eq_capAux, aFin, bFin,
                      shiftUp2_shiftDown2 i (p.fn i) ha0 hcl, capAux_of_a hcl])
                rw [htarget] at h; exact hca.trans h
              by_cases h0 : x.val = i
              · have hx : x = ⟨i, hi0⟩ := Fin.ext h0; subst hx
                simp [insert2B, ha0, hcl, aFin, hca]
              · by_cases h1 : x.val = i + 1
                · have hx : x = ⟨i + 1, hi1⟩ := Fin.ext h1; subst hx
                  simp [insert2B, hb0, hb1, bFin, hcb]
                · by_cases hxa : x.val = p.fn i
                  · have hpx : (⟨p.fn x.val, p.lt x.val x.isLt⟩ : Fin (b + 2)) = ⟨i, hi0⟩ :=
                      Fin.ext (by simp [hxa, p.invol i hi0])
                    rw [hpx, insert2B_left]
                    simp [insert2B, hxa, ha0, hcl, aFin, hca]
                  · by_cases hxb : x.val = p.fn (i + 1)
                    · have hpx : (⟨p.fn x.val, p.lt x.val x.isLt⟩ : Fin (b + 2)) =
                          ⟨i + 1, hi1⟩ :=
                        Fin.ext (by simp [hxb, p.invol (i + 1) hi1])
                      rw [hpx, insert2B_right]
                      simp [insert2B, hxb, hb0, hb1, bFin, hcb]
                    · have hpx0 : p.fn x.val ≠ i := fun h =>
                        hxa (p.fn_inj (h.trans (p.invol i hi0).symm))
                      have hpx1 : p.fn x.val ≠ i + 1 := fun h =>
                        hxb (p.fn_inj (h.trans (p.invol (i + 1) hi1).symm))
                      have h := hcomp ⟨shiftDown2 i x.val, shiftDown2_lt_of_ne hi x.isLt h0 h1⟩
                      simp only [insert2B, h0, h1, hpx0, hpx1, ↓reduceDIte]
                      convert h using 2
                      apply Fin.ext
                      simp [stepCapP, stepCap_eq_capAux, shiftUp2_shiftDown2 i x.val h0 h1,
                        capAux_of_other hcl hxa hxb]
          simp only [hiff]
          by_cases h : pairingCompat (stepCapP b i hi p).1 w
          · simp [h]
          · simp [h]
      rw [hstep]; exact hq_ev v

lemma boolColorTotal_eq_two_pow (D : LinkDiagram) : boolColorTotal D = 2 ^ componentCount D := by
  obtain ⟨q, _, hq_ev⟩ := boolColorEval_pairing D Pairing.empty 0
  have h1 : (fun w : Fin 0 → Bool => if pairingCompat Pairing.empty w then 2 ^ 0 else 0) =
      fun _ => 1 := by
    funext w
    have hcomp : pairingCompat Pairing.empty w := fun x => Fin.elim0 x
    simp [hcomp]
  have h2 : pairingCompat q Fin.elim0 := fun x => Fin.elim0 x
  have h := hq_ev Fin.elim0
  rw [h1] at h
  simpa [boolColorTotal, componentCount, Pairing.empty, h2] using h

lemma componentCount_eq_of_reidemeisterEq {D₁ D₂ : LinkDiagram} (h : ReidemeisterEq D₁ D₂) :
    componentCount D₁ = componentCount D₂ := by
  have hpow : 2 ^ componentCount D₁ = 2 ^ componentCount D₂ := by
    rw [← boolColorTotal_eq_two_pow D₁, ← boolColorTotal_eq_two_pow D₂]
    exact boolColorTotal_eq_of_reidemeisterEq h
  exact Nat.pow_right_injective (by omega : 1 < 2) hpow

lemma isKnot_of_reidemeisterEq {D₁ D₂ : LinkDiagram} (h : ReidemeisterEq D₁ D₂) (hK : IsKnot D₁) :
    IsKnot D₂ := by
  unfold IsKnot at hK ⊢
  rw [← componentCount_eq_of_reidemeisterEq h, hK]

end ComponentCountInvariance

section FinalDisproof

lemma minCrossing_torus2_odd (k : ℕ) (hk : 1 ≤ k) :
    minCrossing (torus2 (2 * k + 1)) = 2 * k + 1 := by
  apply le_antisymm
  · exact (minCrossing_le_of_eq (reidemeisterEq_refl (torus2 (2 * k + 1)))).trans
      (le_of_eq (crossingCount_torus2 (2 * k + 1)))
  · obtain ⟨D', hreq, hcc⟩ := exists_minCrossing (torus2 (2 * k + 1))
    have hK' : IsKnot D' := isKnot_of_reidemeisterEq hreq (isKnot_torus2_odd k)
    have hspan_eq : lpSpan (rawBracket D') = 4 * (2 * k + 1) + 4 := by
      rw [← lpSpan_rawBracket_eq_of_reidemeisterEq hreq]
      exact lpSpan_rawBracket_torus2 (2 * k + 1) (by omega)
    have hspan_le : lpSpan (rawBracket D') ≤ 4 * crossingCount D' + 4 :=
      lpSpan_rawBracket_le_of_isKnot D' hK'
    omega

lemma minCrossing_pretzel3_odd (k : ℕ) (hk : 1 ≤ k) :
    minCrossing (pretzel3 (2 * k + 1)) = 3 * (2 * k + 1) := by
  apply le_antisymm
  · exact (minCrossing_le_of_eq (reidemeisterEq_refl (pretzel3 (2 * k + 1)))).trans
      (le_of_eq (crossingCount_pretzel3 (2 * k + 1)))
  · obtain ⟨D', hreq, hcc⟩ := exists_minCrossing (pretzel3 (2 * k + 1))
    have hK' : IsKnot D' := isKnot_of_reidemeisterEq hreq (isKnot_pretzel3_odd k)
    have hspan_eq : lpSpan (rawBracket D') = 12 * (2 * k + 1) + 4 := by
      rw [← lpSpan_rawBracket_eq_of_reidemeisterEq hreq]
      exact lpSpan_rawBracket_pretzel3 (2 * k + 1) (by omega)
    have hspan_le : lpSpan (rawBracket D') ≤ 4 * crossingCount D' + 4 :=
      lpSpan_rawBracket_le_of_isKnot D' hK'
    omega

lemma platProb_pretzel3_eq_zero (n l : ℕ) (hn : 2 ≤ n) :
    platProb n l (pretzel3 (2 * n + 1)) = 0 := by
  have hno : ∀ w : Fin l → BraidGen n,
      ¬ ReidemeisterEq (platClosure n l w) (pretzel3 (2 * n + 1)) := by
    intro w hreq
    have hfox_eq := fox3Total_eq_of_reidemeisterEq hreq
    have hfox_le := fox3Total_platClosure_le n l w
    have hfox_pr := fox3Total_pretzel3 (2 * n + 1) (by omega)
    have hlt : 3 ^ n < 3 ^ (2 * n + 1) :=
      Nat.pow_lt_pow_right (by omega : 1 < 3) (by omega)
    omega
  unfold platProb platCount
  have hempty : (letI := Classical.propDecidable;
      Finset.univ.filter (fun w : Fin l → BraidGen n =>
        ReidemeisterEq (platClosure n l w) (pretzel3 (2 * n + 1)))) = ∅ := by
    let := Classical.propDecidable
    rw [Finset.filter_eq_empty_iff]
    intro w _
    exact hno w
  simp [hempty]

lemma platProb_torus2_pos (n m l : ℕ) (hn : 2 ≤ n) (hl : m + (n - 2) ≤ l) :
    0 < platProb n l (torus2 m) := by
  unfold platProb platCount
  obtain ⟨w, hw⟩ := exists_platWord_torus2 n m l hn hl
  have hcnt_pos : 0 < (letI := Classical.propDecidable;
      (Finset.univ.filter (fun u : Fin l → BraidGen n =>
        ReidemeisterEq (platClosure n l u) (torus2 m))).card) := by
    let := Classical.propDecidable
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  have hden_pos : 0 < Fintype.card (Fin l → BraidGen n) :=
    Fintype.card_pos_iff.mpr ⟨w⟩
  exact div_pos (Nat.cast_pos.mpr hcnt_pos) (Nat.cast_pos.mpr hden_pos)

lemma not_main :
    ¬ (∃ n : ℕ, 2 ≤ n ∧ ∃ L₀ : ℕ, ∀ l : ℕ, L₀ ≤ l →
      (∀ K₁ K₂ : LinkDiagram, IsKnot K₁ → IsKnot K₂ →
        minCrossing K₁ = minCrossing K₂ → platProb n l K₁ = platProb n l K₂) ∨
      (∀ K₁ K₂ : LinkDiagram, IsKnot K₁ → IsKnot K₂ →
        minCrossing K₁ < minCrossing K₂ → platProb n l K₂ ≤ platProb n l K₁)) := by
  rintro ⟨n, hn, L₀, hL⟩
  let r := 2 * n + 1
  let m := 3 * r
  let l := max L₀ (m + 2 + (n - 2))
  have hl0 : L₀ ≤ l := le_max_left _ _
  have hlm : m + (n - 2) ≤ l := le_trans (by omega) (le_max_right _ _)
  have hlm2 : (m + 2) + (n - 2) ≤ l := le_max_right _ _
  have hK_pr : IsKnot (pretzel3 r) := isKnot_pretzel3_odd n
  have hK_t1 : IsKnot (torus2 m) := by
    have : m = 2 * (3 * n + 1) + 1 := by omega
    rw [this]; exact isKnot_torus2_odd (3 * n + 1)
  have hK_t2 : IsKnot (torus2 (m + 2)) := by
    have : m + 2 = 2 * (3 * n + 2) + 1 := by omega
    rw [this]; exact isKnot_torus2_odd (3 * n + 2)
  have hmc_pr : minCrossing (pretzel3 r) = m := minCrossing_pretzel3_odd n (by omega)
  have hmc_t1 : minCrossing (torus2 m) = m := by
    have : m = 2 * (3 * n + 1) + 1 := by omega
    rw [this]; exact minCrossing_torus2_odd (3 * n + 1) (by omega)
  have hmc_t2 : minCrossing (torus2 (m + 2)) = m + 2 := by
    have : m + 2 = 2 * (3 * n + 2) + 1 := by omega
    rw [this]; exact minCrossing_torus2_odd (3 * n + 2) (by omega)
  have hp_pr : platProb n l (pretzel3 r) = 0 := platProb_pretzel3_eq_zero n l hn
  have hp_t1 : 0 < platProb n l (torus2 m) := platProb_torus2_pos n m l hn hlm
  have hp_t2 : 0 < platProb n l (torus2 (m + 2)) := platProb_torus2_pos n (m + 2) l hn hlm2
  rcases hL l hl0 with hunif | hmono
  · have heq := hunif (torus2 m) (pretzel3 r) hK_t1 hK_pr (hmc_t1.trans hmc_pr.symm)
    linarith
  · have hle := hmono (pretzel3 r) (torus2 (m + 2)) hK_pr hK_t2 (by omega)
    linarith

end FinalDisproof
end OMA.P_mo_241616

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241616.main) :=
  OMA.P_mo_241616.not_main
