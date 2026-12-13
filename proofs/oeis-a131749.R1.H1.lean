import OMAReductions.R_oeis_a131749_R1

/-!
The first 501 semiprimes suffice through row 500. In the corresponding finite
triangle, row 29 is already binary. Every subsequent row stays binary, since
its entries are absolute differences of adjacent binary entries.

The finite range is from the reduction by @goldjoshua81-dev. The computation
below is checked in the kernel.
-/

namespace OMA.SemiprimePrefix

open OMA.S_oeis_a131749

local instance (n : ℕ) : Decidable (IsSemiprime n) :=
  inferInstanceAs (Decidable (n.primeFactorsList.length = 2))

private def semisBelow (bound : ℕ) : List ℕ :=
  (List.range bound).filter (fun n => decide (IsSemiprime n))

private theorem prefix_succ (m : ℕ) :
    semisBelow (m + 1) = semisBelow m ++ (if IsSemiprime m then [m] else []) := by
  by_cases h : IsSemiprime m <;> simp [semisBelow, List.range_succ, h]

private theorem prefix_length (m : ℕ) :
    (semisBelow m).length = Nat.count IsSemiprime m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefix_succ, List.length_append, Nat.count_succ, ← ih]
    by_cases h : IsSemiprime m <;> simp [h]

private theorem nth_prefix (m : ℕ) (j : ℕ) (hj : j < (semisBelow m).length) :
    (semisBelow m)[j] = Nat.nth IsSemiprime j := by
  induction m with
  | zero => simp [semisBelow] at hj
  | succ m ih =>
    by_cases hm : IsSemiprime m
    · simp only [prefix_succ, if_pos hm] at hj ⊢
      by_cases hj' : j < (semisBelow m).length
      · rw [List.getElem_append_left hj']
        exact ih hj'
      · have he : j = (semisBelow m).length := by simp at hj; omega
        subst j
        rw [List.getElem_append_right (by rfl)]
        simp [prefix_length, Nat.nth_count hm]
    · simpa only [prefix_succ, if_neg hm, List.append_nil] using
        ih (by simpa only [prefix_succ, if_neg hm, List.append_nil] using hj)

private def step (row : List ℕ) : List ℕ :=
  List.zipWith Nat.dist row.tail row

private def rows : ℕ → List ℕ
  | 0 => semisBelow 1740
  | i + 1 => step (rows i)

private theorem rowLength (i : ℕ) : (rows i).length = 501 - i := by
  induction i with
  | zero => change (semisBelow 1740).length = 501; decide +kernel
  | succ i ih => simp only [rows, step, List.length_zipWith, List.length_tail, ih]; omega

private theorem rowEntry (i j : ℕ) (hj : j < (rows i).length) :
    (rows i)[j] = table i j := by
  induction i generalizing j with
  | zero => exact nth_prefix 1740 j hj
  | succ i ih =>
    simp only [rows, step, List.length_zipWith, List.length_tail] at hj
    have h₁ : j + 1 < (rows i).length := by omega
    have h₂ : j < (rows i).length := by omega
    have hz : j < (List.zipWith Nat.dist (rows i).tail (rows i)).length := by
      simpa only [List.length_zipWith, List.length_tail] using hj
    have eq : (List.zipWith Nat.dist (rows i).tail (rows i))[j]'hz = table (i + 1) j := by
      rw [List.getElem_zipWith, List.getElem_tail, ih _ h₁, ih _ h₂, table]
    exact eq

private theorem earlyRows :
    (List.range' 2 27).all (fun i => (rows i).headD 0 ≤ 1) = true := by
  decide +kernel

private theorem binaryRow : (rows 29).all (fun x => x ≤ 1) = true := by
  decide +kernel

private theorem binaryTail (k j : ℕ) (h : j + (29 + k) ≤ 500) :
    table (29 + k) j ≤ 1 := by
  induction k generalizing j with
  | zero =>
    have hj : j < (rows 29).length := by rw [rowLength]; omega
    rw [Nat.add_zero, ← rowEntry 29 j hj]
    exact of_decide_eq_true (List.all_eq_true.mp binaryRow _ (List.getElem_mem hj))
  | succ k ih =>
    have h₁ := ih (j + 1) (by omega)
    have h₂ := ih j (by omega)
    change Nat.dist (table (29 + k) (j + 1)) (table (29 + k) j) ≤ 1
    unfold Nat.dist
    omega

theorem finiteRange : OMA.R_oeis_a131749_R1.H1 := by
  intro i hi hmax
  suffices h : table i 0 ≤ 1 by omega
  by_cases h29 : i < 29
  · have hm : i ∈ List.range' 2 27 := by simp; omega
    have hh := of_decide_eq_true (List.all_eq_true.mp earlyRows i hm)
    have hpos : 0 < (rows i).length := by rw [rowLength]; omega
    rwa [List.headD_eq_getD, ← List.getElem_eq_getD (h := hpos) 0, rowEntry i 0 hpos] at hh
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 29 ≤ i)
    exact binaryTail k 0 (by omega)

end OMA.SemiprimePrefix

theorem OMA.solution : OMA.R_oeis_a131749_R1.H1 :=
  OMA.SemiprimePrefix.finiteRange
