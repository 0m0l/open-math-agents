import OMAStatements.S_mo_379524

open OMA.S_mo_379524

namespace OMA.P_mo_379524

lemma cell (i j : ℕ) : (i,j) ∈ diagram ↔ i < 4 ∧ j < 3 := by
  simp only [diagram, YoungDiagram.mem_ofRowLens, List.length_replicate, List.getElem_replicate]
  exact ⟨fun ⟨h,hj⟩ => ⟨h,hj⟩, fun ⟨h,hj⟩ => ⟨h,hj⟩⟩

def makeTable (p : Grid) (hp : Ordered p) : SemistandardYoungTableau diagram where
  entry i j := if h : i < 4 ∧ j < 3 then p ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
  row_weak' := by
    intro i j1 j2 hj hc
    have h := (cell i j2).mp hc
    have h1 : i < 4 ∧ j1 < 3 := ⟨h.1, lt_trans hj h.2⟩
    simp only [dif_pos h, dif_pos h1]
    exact hp.1 ⟨i,h.1⟩ ⟨j1,h1.2⟩ ⟨j2,h.2⟩ hj
  col_strict' := by
    intro i1 i2 j hi hc
    have h := (cell i2 j).mp hc
    have h1 : i1 < 4 ∧ j < 3 := ⟨lt_trans hi h.1,h.2⟩
    simp only [dif_pos h, dif_pos h1]
    exact hp.2 ⟨i1,h1.1⟩ ⟨i2,h.1⟩ ⟨j,h.2⟩ hi
  zeros' := by
    intro i j h
    exact dif_neg (mt (cell i j).mpr h)

lemma makeDisplay (p : Grid) (hp : Ordered p) : display (makeTable p hp) = p := by
  funext i j
  change (if h : i.val < 4 ∧ j.val < 3 then p ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else 0) = p i j
  rw [dif_pos ⟨i.isLt,j.isLt⟩]

lemma orderEquiv (p : Grid) : Ordered p ↔ ∃ T : SemistandardYoungTableau diagram, display T = p := by
  constructor
  · intro hp
    exact ⟨makeTable p hp, makeDisplay p hp⟩
  · rintro ⟨T, rfl⟩
    constructor
    · intro i j j' h
      exact T.row_weak h ((cell _ _).mpr ⟨i.isLt,j'.isLt⟩)
    · intro i i' j h
      exact T.col_strict h ((cell _ _).mpr ⟨i'.isLt,j.isLt⟩)

lemma displayInj : Function.Injective display := by
  intro T U h
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i,j) ∈ diagram
  · have h' := (cell i j).mp hc
    exact congrFun (congrFun h (⟨i,h'.1⟩ : Fin 4)) (⟨j,h'.2⟩ : Fin 3)
  · rw [T.zeros hc,U.zeros hc]

lemma insertEq (x : ℕ) (l : List ℕ) :
    insertAscending x l = List.orderedInsert (· ≤ ·) x l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [insertAscending, List.orderedInsert_cons, ih]

lemma sortEq (l : List ℕ) : sortAscending l = List.insertionSort (· ≤ ·) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortAscending, insertEq, ih]

lemma gridEq (p q : Grid) (h : ∀ i j, p i j = q i j) : p = q := funext fun i => funext (h i)

set_option maxHeartbeats 0 in
lemma profileStep : ∀ k : Fin 9, profile (k + 1) = rotate 1 (profile k) := by
  intro k
  apply gridEq
  fin_cases k <;> decide

set_option maxHeartbeats 0 in
lemma targetStep : ∀ k : Fin 9, promote (target k) = target (k + 1) := by
  intro k
  fin_cases k
  · change promote (target 0) = target (0 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 0) = ![![1, 2, 4], ![2, 3, 7], ![4, 5, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 2, 4], ![2, 3, 7], ![4, 5, 8], ![6, 8, 9]]) = ![![1, 2, 4], ![2, 3, 7], ![4, 5, 8], ![6, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 2, 4], ![2, 3, 7], ![4, 5, 8], ![6, 7, 9]]) = ![![1, 2, 4], ![2, 3, 6], ![4, 5, 8], ![6, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 2, 4], ![2, 3, 6], ![4, 5, 8], ![6, 7, 9]]) = ![![1, 2, 4], ![2, 3, 5], ![4, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 2, 4], ![2, 3, 5], ![4, 6, 8], ![5, 7, 9]]) = ![![1, 2, 4], ![2, 3, 5], ![4, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 2, 4], ![2, 3, 5], ![4, 6, 8], ![5, 7, 9]]) = ![![1, 2, 3], ![2, 4, 5], ![3, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 2, 3], ![2, 4, 5], ![3, 6, 8], ![5, 7, 9]]) = ![![1, 2, 3], ![2, 4, 5], ![3, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 2, 3], ![2, 4, 5], ![3, 6, 8], ![5, 7, 9]]) = target (0 + 1) by apply gridEq; decide]
  · change promote (target 1) = target (1 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 1) = ![![1, 1, 3], ![2, 4, 5], ![3, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 1, 3], ![2, 4, 5], ![3, 6, 8], ![5, 7, 9]]) = ![![1, 1, 3], ![2, 4, 5], ![3, 6, 7], ![5, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 1, 3], ![2, 4, 5], ![3, 6, 7], ![5, 8, 9]]) = ![![1, 1, 3], ![2, 4, 5], ![3, 6, 7], ![5, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 1, 3], ![2, 4, 5], ![3, 6, 7], ![5, 8, 9]]) = ![![1, 1, 3], ![2, 4, 6], ![3, 5, 7], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 1, 3], ![2, 4, 6], ![3, 5, 7], ![6, 8, 9]]) = ![![1, 1, 3], ![2, 4, 6], ![3, 5, 7], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 1, 3], ![2, 4, 6], ![3, 5, 7], ![6, 8, 9]]) = ![![1, 1, 4], ![2, 3, 6], ![4, 5, 7], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 1, 4], ![2, 3, 6], ![4, 5, 7], ![6, 8, 9]]) = ![![1, 1, 4], ![2, 3, 6], ![4, 5, 7], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 1, 4], ![2, 3, 6], ![4, 5, 7], ![6, 8, 9]]) = target (1 + 1) by apply gridEq; decide]
  · change promote (target 2) = target (2 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 2) = ![![1, 2, 4], ![2, 3, 6], ![4, 5, 7], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 2, 4], ![2, 3, 6], ![4, 5, 7], ![6, 8, 9]]) = ![![1, 2, 4], ![2, 3, 6], ![4, 5, 8], ![6, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 2, 4], ![2, 3, 6], ![4, 5, 8], ![6, 7, 9]]) = ![![1, 2, 4], ![2, 3, 7], ![4, 5, 8], ![6, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 2, 4], ![2, 3, 7], ![4, 5, 8], ![6, 7, 9]]) = ![![1, 2, 4], ![2, 3, 7], ![4, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 2, 4], ![2, 3, 7], ![4, 6, 8], ![5, 7, 9]]) = ![![1, 2, 5], ![2, 3, 7], ![4, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 2, 5], ![2, 3, 7], ![4, 6, 8], ![5, 7, 9]]) = ![![1, 2, 5], ![2, 4, 7], ![3, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 2, 5], ![2, 4, 7], ![3, 6, 8], ![5, 7, 9]]) = ![![1, 3, 5], ![2, 4, 7], ![3, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 3, 5], ![2, 4, 7], ![3, 6, 8], ![5, 7, 9]]) = target (2 + 1) by apply gridEq; decide]
  · change promote (target 3) = target (3 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 3) = ![![1, 3, 5], ![2, 4, 7], ![3, 6, 8], ![5, 7, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 3, 5], ![2, 4, 7], ![3, 6, 8], ![5, 7, 9]]) = ![![1, 3, 5], ![2, 4, 7], ![3, 6, 8], ![5, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 3, 5], ![2, 4, 7], ![3, 6, 8], ![5, 8, 9]]) = ![![1, 3, 5], ![2, 4, 6], ![3, 7, 8], ![5, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 3, 5], ![2, 4, 6], ![3, 7, 8], ![5, 8, 9]]) = ![![1, 3, 5], ![2, 4, 6], ![3, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 3, 5], ![2, 4, 6], ![3, 7, 8], ![6, 8, 9]]) = ![![1, 3, 4], ![2, 5, 6], ![3, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 3, 4], ![2, 5, 6], ![3, 7, 8], ![6, 8, 9]]) = ![![1, 3, 4], ![2, 5, 6], ![4, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 3, 4], ![2, 5, 6], ![4, 7, 8], ![6, 8, 9]]) = ![![1, 2, 4], ![3, 5, 6], ![4, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 2, 4], ![3, 5, 6], ![4, 7, 8], ![6, 8, 9]]) = target (3 + 1) by apply gridEq; decide]
  · change promote (target 4) = target (4 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 4) = ![![1, 2, 4], ![3, 5, 6], ![4, 7, 8], ![6, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 2, 4], ![3, 5, 6], ![4, 7, 8], ![6, 9, 9]]) = ![![1, 2, 4], ![3, 5, 6], ![4, 7, 8], ![6, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 2, 4], ![3, 5, 6], ![4, 7, 8], ![6, 9, 9]]) = ![![1, 2, 4], ![3, 5, 7], ![4, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 2, 4], ![3, 5, 7], ![4, 6, 8], ![7, 9, 9]]) = ![![1, 2, 4], ![3, 5, 7], ![4, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 2, 4], ![3, 5, 7], ![4, 6, 8], ![7, 9, 9]]) = ![![1, 2, 5], ![3, 4, 7], ![5, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 2, 5], ![3, 4, 7], ![5, 6, 8], ![7, 9, 9]]) = ![![1, 2, 5], ![3, 4, 7], ![5, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 2, 5], ![3, 4, 7], ![5, 6, 8], ![7, 9, 9]]) = ![![1, 3, 5], ![2, 4, 7], ![5, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 3, 5], ![2, 4, 7], ![5, 6, 8], ![7, 9, 9]]) = target (4 + 1) by apply gridEq; decide]
  · change promote (target 5) = target (5 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 5) = ![![1, 3, 5], ![2, 4, 7], ![5, 6, 8], ![7, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 3, 5], ![2, 4, 7], ![5, 6, 8], ![7, 8, 9]]) = ![![1, 3, 5], ![2, 4, 7], ![5, 6, 8], ![7, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 3, 5], ![2, 4, 7], ![5, 6, 8], ![7, 8, 9]]) = ![![1, 3, 5], ![2, 4, 6], ![5, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 3, 5], ![2, 4, 6], ![5, 7, 8], ![6, 8, 9]]) = ![![1, 3, 5], ![2, 4, 6], ![5, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 3, 5], ![2, 4, 6], ![5, 7, 8], ![6, 8, 9]]) = ![![1, 3, 4], ![2, 5, 6], ![4, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 3, 4], ![2, 5, 6], ![4, 7, 8], ![6, 8, 9]]) = ![![1, 3, 4], ![2, 5, 6], ![3, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 3, 4], ![2, 5, 6], ![3, 7, 8], ![6, 8, 9]]) = ![![1, 2, 4], ![2, 5, 6], ![3, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 2, 4], ![2, 5, 6], ![3, 7, 8], ![6, 8, 9]]) = target (5 + 1) by apply gridEq; decide]
  · change promote (target 6) = target (6 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 6) = ![![1, 1, 4], ![2, 5, 6], ![3, 7, 8], ![6, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 1, 4], ![2, 5, 6], ![3, 7, 8], ![6, 9, 9]]) = ![![1, 1, 4], ![2, 5, 6], ![3, 7, 8], ![6, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 1, 4], ![2, 5, 6], ![3, 7, 8], ![6, 9, 9]]) = ![![1, 1, 4], ![2, 5, 7], ![3, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 1, 4], ![2, 5, 7], ![3, 6, 8], ![7, 9, 9]]) = ![![1, 1, 4], ![2, 5, 7], ![3, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 1, 4], ![2, 5, 7], ![3, 6, 8], ![7, 9, 9]]) = ![![1, 1, 5], ![2, 4, 7], ![3, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 1, 5], ![2, 4, 7], ![3, 6, 8], ![7, 9, 9]]) = ![![1, 1, 5], ![2, 3, 7], ![4, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 1, 5], ![2, 3, 7], ![4, 6, 8], ![7, 9, 9]]) = ![![1, 1, 5], ![2, 3, 7], ![4, 6, 8], ![7, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 1, 5], ![2, 3, 7], ![4, 6, 8], ![7, 9, 9]]) = target (6 + 1) by apply gridEq; decide]
  · change promote (target 7) = target (7 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 7) = ![![1, 2, 5], ![2, 3, 7], ![4, 6, 8], ![7, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 2, 5], ![2, 3, 7], ![4, 6, 8], ![7, 8, 9]]) = ![![1, 2, 5], ![2, 3, 7], ![4, 6, 8], ![7, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 2, 5], ![2, 3, 7], ![4, 6, 8], ![7, 8, 9]]) = ![![1, 2, 5], ![2, 3, 6], ![4, 7, 8], ![6, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 2, 5], ![2, 3, 6], ![4, 7, 8], ![6, 8, 9]]) = ![![1, 2, 5], ![2, 3, 6], ![4, 7, 8], ![5, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 2, 5], ![2, 3, 6], ![4, 7, 8], ![5, 8, 9]]) = ![![1, 2, 4], ![2, 3, 6], ![4, 7, 8], ![5, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 2, 4], ![2, 3, 6], ![4, 7, 8], ![5, 8, 9]]) = ![![1, 2, 3], ![2, 4, 6], ![3, 7, 8], ![5, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 2, 3], ![2, 4, 6], ![3, 7, 8], ![5, 8, 9]]) = ![![1, 2, 3], ![2, 4, 6], ![3, 7, 8], ![5, 8, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 2, 3], ![2, 4, 6], ![3, 7, 8], ![5, 8, 9]]) = target (7 + 1) by apply gridEq; decide]
  · change promote (target 8) = target (8 + 1)
    simp only [promote, List.foldl_cons, List.foldl_nil]
    rw [show benderKnuth 8 (target 8) = ![![1, 1, 3], ![2, 4, 6], ![3, 7, 8], ![5, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 7 (![![1, 1, 3], ![2, 4, 6], ![3, 7, 8], ![5, 9, 9]]) = ![![1, 1, 3], ![2, 4, 6], ![3, 7, 8], ![5, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 6 (![![1, 1, 3], ![2, 4, 6], ![3, 7, 8], ![5, 9, 9]]) = ![![1, 1, 3], ![2, 4, 7], ![3, 6, 8], ![5, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 5 (![![1, 1, 3], ![2, 4, 7], ![3, 6, 8], ![5, 9, 9]]) = ![![1, 1, 3], ![2, 4, 7], ![3, 5, 8], ![6, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 4 (![![1, 1, 3], ![2, 4, 7], ![3, 5, 8], ![6, 9, 9]]) = ![![1, 1, 3], ![2, 4, 7], ![3, 5, 8], ![6, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 3 (![![1, 1, 3], ![2, 4, 7], ![3, 5, 8], ![6, 9, 9]]) = ![![1, 1, 4], ![2, 3, 7], ![4, 5, 8], ![6, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 2 (![![1, 1, 4], ![2, 3, 7], ![4, 5, 8], ![6, 9, 9]]) = ![![1, 1, 4], ![2, 3, 7], ![4, 5, 8], ![6, 9, 9]] by apply gridEq; decide]
    rw [show benderKnuth 1 (![![1, 1, 4], ![2, 3, 7], ![4, 5, 8], ![6, 9, 9]]) = target (8 + 1) by apply gridEq; decide]

set_option maxHeartbeats 0 in
lemma balances : ∀ k : Fin 9, balancedRotations (profile k) = [3 - k] := by
  intro k
  fin_cases k <;> decide

set_option maxHeartbeats 0 in
lemma base : ∀ k : Fin 9, sortedColumns (sortedRows (rotate (3-k) (profile k))) = target 3 := by
  intro k
  apply gridEq
  fin_cases k <;> decide

lemma promoIter (n : ℕ) : repeatedPromotion n (target 3) = target (3 + Fin.ofNat 9 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatedPromotion, ih, targetStep]
    congr 1
    rw [add_assoc, Fin.ofNat_add]
    rfl

lemma transferEq (k : Fin 9) : transfer (profile k) = some (target k) := by
  rw [transfer, balances]
  change some (repeatedPromotion ((9 - (3-k : Fin 9).val) % 9)
    (sortedColumns (sortedRows (rotate (3-k) (profile k))))) = some (target k)
  rw [base, promoIter]
  congr 2
  fin_cases k <;> decide

set_option maxHeartbeats 0 in
lemma targetOrdered (k : Fin 9) : Ordered (target k) := by
  fin_cases k <;> unfold Ordered <;> decide

set_option maxHeartbeats 0 in
lemma targetBounds (k : Fin 9) : ∀ (i : Fin 4) (j : Fin 3), 1 ≤ target k i j ∧ target k i j ≤ 9 := by
  fin_cases k <;> decide

set_option maxHeartbeats 0 in
lemma targetContents (k : Fin 9) : ∀ x : Fin 9, contents (target k) (x.val + 1) = contents (profile k) (x.val + 1) := by
  fin_cases k <;> decide

end OMA.P_mo_379524

open OMA.P_mo_379524

theorem OMA.solution : type_of% @OMA.S_mo_379524.main := by
  refine ⟨orderEquiv, displayInj, ?_, profileStep, targetStep, balances, ?_⟩
  · intro l
    rw [sortEq]
    exact ⟨List.pairwise_insertionSort (· ≤ ·) l, List.perm_insertionSort (· ≤ ·) l⟩
  · intro k
    let T := makeTable (target k) (targetOrdered k)
    have h : display T = target k := makeDisplay _ _
    refine ⟨T, ?_, h, ?_, ?_⟩
    · rw [h, transferEq]
    · intro i j
      change 1 ≤ display T i j ∧ display T i j ≤ 9
      rw [h]
      exact targetBounds k i j
    · rw [h]
      exact targetContents k
