import Mathlib.Data.Finset.Card

/-!
# Operation `L_d` on Stanley Diagrams for Jack Littlewood-Richardson Coefficients

Formalizes the combinatorial operation `L_d` on Stanley diagrams (assignments of upper
or lower Jack hooks to the boxes of a Young diagram) when moving a single box from an
inner corner `a` to an outer corner `b` with pivot `d = (b.1, a.2)` (MathOverflow 496347).

Working in French coordinates `(i, j)` (row `i`, column `j`, zero-indexed), for any
Young diagrams `Y₁, Y₂` differing by moving an inner corner `a` of `Y₁` to an outer
corner `b` of `Y₁` with `b.1 < a.1` and `a.2 < b.2`, we define from first principles:
- the conjugate diagram `conj`, arm length `armLen`, leg length `legLen`, and Jack hook
  polynomials `jackHook` (represented by `(A, B)` for `α · A + B`);
- the piecewise box map `ldMap` and hook-flip indicator `ldFlip` specifying `L_d` on
  the denominator diagram, together with the induced action `ldAction` on labelings.

The main theorem establishes:
1. Existence of `Y₂` obtained by moving `a → b` and the pivot Jack hook identity
   `h^U_{Y₁}(d) = h^L_{Y₂}(d)`.
2. Exact invariance of non-highlighted boxes (fixed by `ldMap`, unflipped, and with
   unchanged arm and leg lengths).
3. Bijectivity of `ldMap : Y₁ → Y₂` and exact conjugate-duality inversion: conjugating
   `L_d` gives the inverse operation on `(Y₂', Y₁')` moving `swap b → swap a`, with
   identical flip indicators, and `ldAction` is inverted by its conjugate dual.
4. Exact preservation of `(armLen, legLen)` for every unflipped box outside the
   left-row and below-column swap zones (including shifted boxes above and right of `d`).
5. The boundary-step flip-count identity `kUp = kRight + 1`, showing that the total
   number of flipped boxes in `L_d` is `2 * kRight + 2` (always even).
6. Explicit verification of the example `λ₁ = (2, 2, 2) → λ₂ = (3, 2, 1)` from the
   problem statement.
-/

namespace OMA.S_mo_496347

/-- A Young diagram in French notation, given by a non-increasing row-length sequence
vanishing from `bound` onward. -/
structure YoungDiag where
  rowLen : ℕ → ℕ
  anti : ∀ i, rowLen (i + 1) ≤ rowLen i
  bound : ℕ
  zero_ge : ∀ i, bound ≤ i → rowLen i = 0

/-- Membership of box `(i, j)` (row `i`, column `j`) in `Y`. -/
def YoungDiag.mem (Y : YoungDiag) (p : ℕ × ℕ) : Prop :=
  p.2 < Y.rowLen p.1

instance (Y : YoungDiag) (p : ℕ × ℕ) : Decidable (Y.mem p) :=
  inferInstanceAs (Decidable (p.2 < Y.rowLen p.1))

/-- Height of column `j` in `Y`. -/
def YoungDiag.colLen (Y : YoungDiag) (j : ℕ) : ℕ :=
  ((List.range Y.bound).filter (fun i => decide (j < Y.rowLen i))).length

/-- The conjugate (transposed) Young diagram `Y'`. -/
def YoungDiag.conj (Y : YoungDiag) : YoungDiag where
  rowLen := Y.colLen
  anti j := by
    unfold YoungDiag.colLen
    have hsub : ∀ l : List ℕ,
        (l.filter (fun i => decide (j + 1 < Y.rowLen i))).length ≤
        (l.filter (fun i => decide (j < Y.rowLen i))).length := by
      intro l
      induction l with
      | nil => exact Nat.le_refl 0
      | cons a t ih =>
        by_cases h1 : j + 1 < Y.rowLen a
        · have h0 : j < Y.rowLen a := Nat.lt_of_succ_lt h1
          simp [List.filter, h1, h0, ih]
        · by_cases h0 : j < Y.rowLen a
          · simp [List.filter, h1, h0]
            exact Nat.le_succ_of_le ih
          · simp [List.filter, h1, h0, ih]
    exact hsub (List.range Y.bound)
  bound := Y.rowLen 0
  zero_ge j hj := by
    unfold YoungDiag.colLen
    have hanti : ∀ i, Y.rowLen i ≤ Y.rowLen 0 := by
      intro i
      induction i with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans (Y.anti k) ih
    have hnil : ∀ l : List ℕ, l.filter (fun i => decide (j < Y.rowLen i)) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        have hnot : ¬ j < Y.rowLen a := Nat.not_lt.mpr (Nat.le_trans (hanti a) hj)
        simp [List.filter, hnot, ih]
    rw [hnil]
    rfl

/-- Arm length of box `p = (i, j)` in `Y`. -/
def armLen (Y : YoungDiag) (p : ℕ × ℕ) : ℕ :=
  Y.rowLen p.1 - p.2 - 1

/-- Leg length of box `p = (i, j)` in `Y`. -/
def legLen (Y : YoungDiag) (p : ℕ × ℕ) : ℕ :=
  Y.colLen p.2 - p.1 - 1

/-- Choice of upper or lower Jack hook for a box in a Stanley diagram. -/
inductive HookKind where
  | upper
  | lower
  deriving DecidableEq

/-- Flip between upper and lower hook choices. -/
def HookKind.flip : HookKind → HookKind
  | .upper => .lower
  | .lower => .upper

/-- Jack hook `(A, B)` representing the linear polynomial `α · A + B`:
upper hook `h^U = (a + 1, ℓ)` and lower hook `h^L = (a, ℓ + 1)`. -/
def jackHook (Y : YoungDiag) (k : HookKind) (p : ℕ × ℕ) : ℕ × ℕ :=
  match k with
  | .upper => (armLen Y p + 1, legLen Y p)
  | .lower => (armLen Y p, legLen Y p + 1)

/-- Removable (inner) corner of `Y`. -/
def isInnerCorner (Y : YoungDiag) (a : ℕ × ℕ) : Prop :=
  Y.mem a ∧ ¬ Y.mem (a.1 + 1, a.2) ∧ ¬ Y.mem (a.1, a.2 + 1)

/-- Addable (outer) corner of `Y`. -/
def isOuterCorner (Y : YoungDiag) (b : ℕ × ℕ) : Prop :=
  ¬ Y.mem b ∧ (b.1 = 0 ∨ Y.mem (b.1 - 1, b.2)) ∧ (b.2 = 0 ∨ Y.mem (b.1, b.2 - 1))

/-- Coordinate transposition `(i, j) ↦ (j, i)`. -/
def swapBox (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, p.1)

/-- Whether box `p` lies in the highlighted region affected by `L_d` for moving `a → b`
with pivot `d = (b.1, a.2)`. -/
def isHighlighted (a b p : ℕ × ℕ) : Prop :=
  p = (b.1, a.2) ∨
  ((p.1 = a.1 ∨ p.1 = b.1) ∧ p.2 < a.2) ∨
  ((p.2 = a.2 ∨ p.2 = b.2) ∧ p.1 < b.1) ∨
  (p.2 = a.2 ∧ b.1 < p.1 ∧ p.1 ≤ a.1) ∨
  (p.1 = b.1 ∧ a.2 < p.2 ∧ p.2 < b.2)

/-- The box bijection `Φ_d : Y₁ → Y₂` underlying the operation `L_d`. -/
def ldMap (Y₁ Y₂ : YoungDiag) (a b p : ℕ × ℕ) : ℕ × ℕ :=
  if p = (b.1, a.2) then (b.1, a.2)
  else if p.1 = a.1 ∧ p.2 < a.2 then (b.1, p.2)
  else if p.1 = b.1 ∧ p.2 < a.2 then (a.1, p.2)
  else if p.2 = a.2 ∧ p.1 < b.1 then (p.1, b.2)
  else if p.2 = b.2 ∧ p.1 < b.1 then (p.1, a.2)
  else if p.2 = a.2 ∧ b.1 < p.1 ∧ p.1 ≤ a.1 then
    if Y₁.rowLen p.1 < Y₂.rowLen (p.1 - 1) then (b.1, Y₁.rowLen p.1)
    else (p.1 - 1, a.2)
  else if p.1 = b.1 ∧ a.2 < p.2 ∧ p.2 < b.2 then
    if Y₂.colLen (p.2 + 1) < Y₁.colLen p.2 then (Y₁.colLen p.2 - 1, a.2)
    else (b.1, p.2 + 1)
  else p

/-- Whether `L_d` flips the hook assignment (`upper ↔ lower`) of box `p ∈ Y₁`. -/
def ldFlip (Y₁ Y₂ : YoungDiag) (a b p : ℕ × ℕ) : Bool :=
  if p = (b.1, a.2) then true
  else if p.2 = a.2 ∧ b.1 < p.1 ∧ p.1 ≤ a.1 then
    decide (Y₁.rowLen p.1 < Y₂.rowLen (p.1 - 1))
  else if p.1 = b.1 ∧ a.2 < p.2 ∧ p.2 < b.2 then
    decide (Y₂.colLen (p.2 + 1) < Y₁.colLen p.2)
  else false

/-- Action of `L_d` on a Stanley diagram labeling `L : ℕ × ℕ → HookKind` of `Y₁`,
producing a labeling of `Y₂` via the conjugate-dual preimage map. -/
def ldAction (Y₁ Y₂ : YoungDiag) (a b : ℕ × ℕ) (L : ℕ × ℕ → HookKind) (q : ℕ × ℕ) : HookKind :=
  let pre := swapBox (ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox q))
  if ldFlip Y₁ Y₂ a b pre then (L pre).flip else L pre

/-- Number of flipped boxes strictly above `d` in column `a.2`. -/
def countFlipsUp (Y₁ Y₂ : YoungDiag) (a b : ℕ × ℕ) : ℕ :=
  ((List.range (a.1 + 1)).filter (fun i =>
    decide (b.1 < i) && ldFlip Y₁ Y₂ a b (i, a.2))).length

/-- Number of flipped boxes strictly to the right of `d` in row `b.1`. -/
def countFlipsRight (Y₁ Y₂ : YoungDiag) (a b : ℕ × ℕ) : ℕ :=
  ((List.range b.2).filter (fun j =>
    decide (a.2 < j) && ldFlip Y₁ Y₂ a b (b.1, j))).length

/-- Concrete partition `(2, 2, 2)` from the problem statement example. -/
def diag222 : YoungDiag where
  rowLen i := if i < 3 then 2 else 0
  anti i := by
    by_cases h1 : i + 1 < 3
    · have h0 : i < 3 := Nat.lt_of_succ_lt h1
      simp [h1, h0]
    · simp [h1]
  bound := 3
  zero_ge i hi := by
    have : ¬ i < 3 := Nat.not_lt.mpr hi
    simp [this]

/-- Concrete partition `(3, 2, 1)` from the problem statement example. -/
def diag321 : YoungDiag where
  rowLen i := if i < 3 then 3 - i else 0
  anti i := by
    by_cases h1 : i + 1 < 3
    · have h0 : i < 3 := Nat.lt_of_succ_lt h1
      simp only [h1, h0, ↓reduceIte]
      exact Nat.sub_le_sub_left (Nat.le_succ i) 3
    · simp [h1]
  bound := 3
  zero_ge i hi := by
    have : ¬ i < 3 := Nat.not_lt.mpr hi
    simp [this]

/-- Initial denominator labeling of `(2, 2, 2)` in the example (`L` on row 2, `U` on rows 0, 1). -/
def exampleLabel222 (p : ℕ × ℕ) : HookKind :=
  if p.1 = 2 then .lower else .upper

/-- Expected denominator labeling of `(3, 2, 1)` after `L_d` at `a = (2, 1), b = (0, 2)`. -/
def exampleLabel321 (p : ℕ × ℕ) : HookKind :=
  if p.1 = 0 then .lower
  else if p = (1, 1) then .lower
  else .upper

/-- Main theorem: complete structural characterization of the Stanley diagram operation `L_d`. -/
theorem main :
    (∀ (Y₁ : YoungDiag) (a b : ℕ × ℕ),
      isInnerCorner Y₁ a → isOuterCorner Y₁ b → b.1 < a.1 → a.2 < b.2 →
      (∃ Y₂ : YoungDiag, ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) ∧
      (∀ Y₂ : YoungDiag, (∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) →
        -- (1) Pivot Jack hook identity h^U_{Y₁}(d) = h^L_{Y₂}(d)
        jackHook Y₁ .upper (b.1, a.2) = jackHook Y₂ .lower (b.1, a.2) ∧
        -- (2) Non-highlighted boxes are fixed, unflipped, and keep exact (arm, leg)
        (∀ p, Y₁.mem p → ¬ isHighlighted a b p →
          ldMap Y₁ Y₂ a b p = p ∧
          ldFlip Y₁ Y₂ a b p = false ∧
          armLen Y₂ p = armLen Y₁ p ∧
          legLen Y₂ p = legLen Y₁ p) ∧
        -- (3) Exact bijection and conjugate-duality inversion
        (∀ p, Y₁.mem p →
          Y₂.mem (ldMap Y₁ Y₂ a b p) ∧
          ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox (ldMap Y₁ Y₂ a b p)) =
            swapBox p ∧
          ldFlip Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox (ldMap Y₁ Y₂ a b p)) =
            ldFlip Y₁ Y₂ a b p) ∧
        (∀ q, Y₂.mem q →
          let pre := swapBox (ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox q))
          Y₁.mem pre ∧ ldMap Y₁ Y₂ a b pre = q) ∧
        -- (4) Action on Stanley labelings and conjugate-dual involution
        (∀ (L : ℕ × ℕ → HookKind) (p : ℕ × ℕ), Y₁.mem p →
          ldAction Y₁ Y₂ a b L (ldMap Y₁ Y₂ a b p) =
            (if ldFlip Y₁ Y₂ a b p then (L p).flip else L p) ∧
          ldAction Y₂.conj Y₁.conj (swapBox b) (swapBox a)
            (fun q => ldAction Y₁ Y₂ a b L (swapBox q)) (swapBox p) = L p) ∧
        -- (5) Unflipped non-swap boxes preserve (arm, leg) exactly
        (∀ p, Y₁.mem p → ldFlip Y₁ Y₂ a b p = false →
          ¬ ((p.1 = a.1 ∨ p.1 = b.1) ∧ p.2 < a.2) →
          ¬ ((p.2 = a.2 ∨ p.2 = b.2) ∧ p.1 < b.1) →
          armLen Y₂ (ldMap Y₁ Y₂ a b p) = armLen Y₁ p ∧
          legLen Y₂ (ldMap Y₁ Y₂ a b p) = legLen Y₁ p) ∧
        -- (6) Boundary-step flip-count identity kUp = kRight + 1 (even total flips)
        countFlipsUp Y₁ Y₂ a b = countFlipsRight Y₁ Y₂ a b + 1)) ∧
    -- (7) Explicit verification of the problem's (2,2,2) → (3,2,1) example
    (∀ q, diag321.mem q →
      ldAction diag222 diag321 (2, 1) (0, 2) exampleLabel222 q = exampleLabel321 q) := by
  sorry

end OMA.S_mo_496347
