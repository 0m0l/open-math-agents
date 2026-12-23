import OMAReductions.R_oeis_a003313_R1

-- Step oeis-a003313.R1.H1: hypothesis H1 of reduction oeis-a003313.R1
-- Credit: @sturdy4days
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 31 → ∀ (r : ℕ) (c : ℕ → ℕ), IsAdditionChain n r c →     Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r

open OMA.S_oeis_a003313

-- All sums of two entries, including the sum of an entry with itself.
private def pairSums : List ℕ → List ℕ
  | [] => []
  | x :: xs => ((x :: xs).map (x + ·)) ++ pairSums xs

private theorem mem_pairSums {a b : ℕ} (xs : List ℕ) (ha : a ∈ xs) (hb : b ∈ xs) :
    a + b ∈ pairSums xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a + b ∈ ((x :: xs).map (x + ·)) ++ pairSums xs
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, Nat.add_comm _ _⟩)
    · exact List.mem_append_right _ (ih ha' hb')

-- Check a property of the final value for every continuation of the given length.
private def allEnds (test : ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, x, _ => test x
  | k + 1, x, prev =>
    (pairSums (x :: prev)).all (fun y => allEnds test k y (x :: prev))

private theorem allEnds_sound {n r : ℕ} {c : ℕ → ℕ} (hc : IsAdditionChain n r c)
    (test : ℕ → Bool) (k i : ℕ) (prev : List ℕ) (length : i + k = r)
    (mem : ∀ j < i, c j ∈ prev) (check : allEnds test k (c i) prev = true) : test n = true := by
  induction k generalizing i prev with
  | zero =>
    have hi : i = r := by omega
    simpa only [allEnds, hi, hc.2.1] using check
  | succ k ih =>
    have mem' : ∀ j < i + 1, c j ∈ c i :: prev := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with h | rfl
      · exact List.mem_cons_of_mem _ (mem j h)
      · exact List.mem_cons_self
    obtain ⟨a, ha, b, hb, he⟩ := hc.2.2 (i + 1) (by omega) (by omega)
    have hsum : c (i + 1) ∈ pairSums (c i :: prev) := he ▸ mem_pairSums _ (mem' a ha) (mem' b hb)
    exact ih (i + 1) (c i :: prev) (by omega) mem' (List.all_eq_true.mp check _ hsum)

-- Exact values of the claimed lower bound on the finite range, and zero outside it.
private def required (n : ℕ) : ℕ :=
  [0, 0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5,
   4, 5, 5, 6, 5, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 7].getD n 0

set_option maxRecDepth 32000 in
private theorem short_chains :
    ∀ r : Fin 7, allEnds (fun n => decide (required n ≤ r.val)) r.val 1 [] = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a003313_R1.H1 := by
  intro n hn hn' r c hc
  have table : ∀ z : Fin 32, 0 < z.val →
      required z.val = Nat.log 2 z.val + Nat.clog 2 (binaryWeight z.val) := by decide +kernel
  rw [← table ⟨n, by omega⟩ hn]
  by_cases hr : r < 7
  · have h := short_chains ⟨r, hr⟩
    rw [← hc.1] at h
    exact of_decide_eq_true (allEnds_sound hc _ r 0 [] (by omega) (by simp) h)
  · have maximum : ∀ z : Fin 32, required z.val ≤ 7 := by decide +kernel
    exact (maximum ⟨n, by omega⟩).trans (by omega)

