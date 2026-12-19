import OMAStatements.S_oeis_a186447

-- Use the forbidden word from the original proof. Comparing adjacent tables suffices:
-- a zero at 6m-1 and another at 6m force identical XOR inputs at 6m and 6m+1.
open OMA.S_oeis_a186447 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a186447.main) := by
  intro h
  have len (k : ℕ) : (tbl k).length = k+2 := by induction k <;> simp_all [tbl]
  have drop (k r : ℕ) (b : r < k+2) :
      (tbl (k+1)).getD r false = (tbl k).getD r false := by
    rw [tbl, List.getD_append _ _ _ _ (by rwa [len])]
  have bit (k : ℕ) (z : a (k+1) = false) :
      a (k+2) = xor ((tbl k).getD ((k+2)/3) false) ((tbl k).getD ((k+2)/2) false) := by
    unfold a at z ⊢
    rw [drop k _ (by omega)] at z
    rw [drop (k+1) _ (by omega), tbl, List.getD_append_right _ _ _ _ (by rw [len]),
      len, Nat.sub_self]
    change step (k+2) (tbl k) = _
    rw [step, show k+2-1 = k+1 by rfl, z]
    rfl
  obtain ⟨i, hi⟩ := (h (List.ofFn fun r : Fin 30 => decide (r.val % 5 = 4))).nonempty
  let t := (i+3)%6
  let k := i+5*t+1
  have b (d : ℕ) (hd : d ≤ 3) : a (k+d) = decide (d = 3) := by
    have e := hi ⟨5*t+1+d, by simp; unfold t; omega⟩
    rw [List.get_ofFn, Fin.val_cast, show (5*t+1+d)%5 = 1+d by omega] at e
    simpa [k, Nat.add_assoc, show 1+d = 4 ↔ d = 3 by omega] using e
  have m : k % 6 = 4 := by unfold k t; omega
  have e := bit (k+1) (b 2 (by decide))
  rw [drop k _ (by omega), drop k _ (by omega),
    show (k+1+2)/3 = (k+2)/3 by omega, show (k+1+2)/2 = (k+2)/2 by omega,
    ← bit k (b 1 (by decide))] at e
  exact (by decide : true ≠ false) ((b 3 (by decide)).symm.trans (e.trans (b 2 (by decide))))
