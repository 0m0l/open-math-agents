import OMAStatements.S_mo_163665

open OMA.S_mo_163665

-- Inserting p+1 (not in A) lowers the heights after p by 2, so p+1 is the first minimum of the
-- new walk iff p is the last minimum of the old one; omega does the bookkeeping.
theorem OMA.solution : type_of% @OMA.S_mo_163665.main := by
  intro k i M hM _ j A _ _
  have Sh (p u : ℕ) (ha : p + 1 ∉ A) : height (insert (p + 1) A) u + 2 * (min 1 (u - p) : ℕ) =
      height A u ∧ height A (p + 1) = height A p + 1 := by
    induction u with
    | zero => simp [height, ha]
    | succ u ih => by_cases h : u = p <;> by_cases h' : u + 1 ∈ A <;> simp_all [height] <;> omega
  have hL (n : ℕ) : lastMinimum A n ≤ n ∧
      ∀ u ≤ n, height A (lastMinimum A n) + (min 1 (u - lastMinimum A n) : ℕ) ≤ height A u := by
    induction n with
    | zero => simp [lastMinimum]
    | succ n ih =>
      rw [lastMinimum]
      split_ifs <;> refine ⟨by omega, fun u hu => ?_⟩ <;> have := ih.2 u <;>
        obtain hu | rfl := hu.lt_or_eq <;> omega
  obtain ⟨h0, hL⟩ := hL (2 * k + 1)
  generalize lastMinimum A (2 * k + 1) = L at *
  refine not_congr ⟨fun ⟨p, hm, ha, _, h1, h2⟩ => ?_, fun hm => ?_⟩
  · have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨h1 L, h2 L, hL p, Sh p L ha, Sh p (p + 1) ha⟩
    exact (by omega : L = p) ▸ hm
  · obtain ⟨-, hf⟩ := Finset.mem_Icc.1 (hM hm)
    have ha : L + 1 ∉ A := fun h => by simpa [height, h] using hL (L + 1) hf
    refine ⟨L, hm, ha, hf, fun u hu => ?_, fun u hu => ?_⟩ <;>
      have : _ ∧ _ ∧ _ := ⟨hL u, Sh L u ha, Sh L (L + 1) ha⟩ <;> omega
