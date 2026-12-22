import OMAReductions.R_oeis_a279144_R1_H2_R3_H1_R1

/-!
The four needed values are `cell 137 13 3 1`, `cell 137 15 3 1`,
`cell 137 17 3 1` and `cell 137 17 5 1` (the other cases have a false premise).
We compute them with a shrinking box. At step `k` the table holds the cells
within radius `R - k` of a centre `(cx, cy)`. One step reads the five
neighbours from the previous table. `inv` proves by induction on `k` that the
table agrees with `cell`, and the kernel evaluates the small final tables.
-/

open OMA.S_oeis_a279144

namespace OMA.Sol_oeis_a279144_R1_H2_R3_H1_R1_H1

def rule (c e w n s : Bool) : Bool :=
  (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

def get (tab : List (List Bool)) (a b : ℕ) : Bool := (tab.getD a []).getD b false

def grid (r : ℕ) (f : ℕ → ℕ → Bool) : List (List Bool) :=
  (List.range (2 * r + 1)).map fun a => (List.range (2 * r + 1)).map fun b => f a b

theorem get_grid (r : ℕ) (f : ℕ → ℕ → Bool) (a b : ℕ) (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) :
    get (grid r f) a b = f a b := by
  have ha' : a < 2 * r + 1 := by omega
  have hb' : b < 2 * r + 1 := by omega
  simp [get, grid, List.getD_eq_getElem?_getD, ha', hb']

def init (cx cy : ℤ) (R : ℕ) : List (List Bool) :=
  grid R fun a b => decide (cx - (R : ℤ) + (a : ℤ) = 0 ∧ cy - (R : ℤ) + (b : ℤ) = 0)

def step (tab : List (List Bool)) (r : ℕ) : List (List Bool) :=
  grid r fun a b => rule (get tab (a + 1) (b + 1)) (get tab (a + 2) (b + 1)) (get tab a (b + 1))
    (get tab (a + 1) (b + 2)) (get tab (a + 1) b)

def tabs (cx cy : ℤ) (R : ℕ) : ℕ → List (List Bool)
  | 0 => init cx cy R
  | k + 1 => step (tabs cx cy R k) (R - (k + 1))

theorem cell_succ (k : ℕ) (i j : ℤ) :
    cell 137 (k + 1) i j = rule (cell 137 k i j) (cell 137 k (i + 1) j) (cell 137 k (i - 1) j)
      (cell 137 k i (j + 1)) (cell 137 k i (j - 1)) := rfl

theorem inv (cx cy : ℤ) (R : ℕ) : ∀ k, k ≤ R → ∀ a b, a ≤ 2 * (R - k) → b ≤ 2 * (R - k) →
    get (tabs cx cy R k) a b =
      cell 137 k (cx - ((R - k : ℕ) : ℤ) + (a : ℤ)) (cy - ((R - k : ℕ) : ℤ) + (b : ℤ)) := by
  intro k
  induction k with
  | zero =>
    intro _ a b ha hb
    simp only [tabs, init, Nat.sub_zero] at ha hb ⊢
    rw [get_grid _ _ _ _ ha hb]
    rfl
  | succ k ih =>
    intro hk a b ha hb
    simp only [tabs, step]
    rw [get_grid _ _ _ _ ha hb]
    rw [ih (by omega) (a + 1) (b + 1) (by omega) (by omega),
      ih (by omega) (a + 2) (b + 1) (by omega) (by omega),
      ih (by omega) a (b + 1) (by omega) (by omega),
      ih (by omega) (a + 1) (b + 2) (by omega) (by omega),
      ih (by omega) (a + 1) b (by omega) (by omega), cell_succ]
    congr 2 <;> push_cast <;> omega

theorem c13 : cell 137 13 3 1 = true := by
  have h := inv 3 1 14 13 (by norm_num) 1 1 (by norm_num) (by norm_num)
  have e : cell 137 13 (3 - ((14 - 13 : ℕ) : ℤ) + ((1 : ℕ) : ℤ))
      (1 - ((14 - 13 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) = cell 137 13 3 1 := by norm_num
  rw [← e, ← h]
  decide +kernel

theorem c15 : cell 137 15 3 1 = true := by
  have h := inv 3 1 16 15 (by norm_num) 1 1 (by norm_num) (by norm_num)
  have e : cell 137 15 (3 - ((16 - 15 : ℕ) : ℤ) + ((1 : ℕ) : ℤ))
      (1 - ((16 - 15 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) = cell 137 15 3 1 := by norm_num
  rw [← e, ← h]
  decide +kernel

theorem c17 : cell 137 17 3 1 = true := by
  have h := inv 4 1 18 17 (by norm_num) 0 1 (by norm_num) (by norm_num)
  have e : cell 137 17 (4 - ((18 - 17 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))
      (1 - ((18 - 17 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) = cell 137 17 3 1 := by norm_num
  rw [← e, ← h]
  decide +kernel

theorem c17b : cell 137 17 5 1 = true := by
  have h := inv 4 1 18 17 (by norm_num) 2 1 (by norm_num) (by norm_num)
  have e : cell 137 17 (4 - ((18 - 17 : ℕ) : ℤ) + ((2 : ℕ) : ℤ))
      (1 - ((18 - 17 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) = cell 137 17 5 1 := by norm_num
  rw [← e, ← h]
  decide +kernel

end OMA.Sol_oeis_a279144_R1_H2_R3_H1_R1_H1

open OMA.Sol_oeis_a279144_R1_H2_R3_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R3_H1_R1.H1 := by
  intro t ht1 ht2
  interval_cases t
  · exact ⟨fun h => by omega, fun h => by omega⟩
  · exact ⟨fun _ => c13, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩
  · exact ⟨fun _ => c15, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩
  · exact ⟨fun _ => c17, fun _ => c17b⟩
