import OMAStatements.S_oeis_a362559

/- Gus Wiseman's partition conjecture, OEIS A362559.
   First Lean proof and complementary-weight identity: PR #10094.
   Reindexing by reflection gives the identity for arbitrary complementary weights. -/
open OMA.S_oeis_a362559

private def weighted (w : ℕ → ℕ) (y : List ℕ) :=
  ∑ i : Fin y.length, w i.val * y[i.val]

private theorem complementary (y : List ℕ) (w : ℕ → ℕ) (c : ℕ)
    (hc : ∀ i : Fin y.length, w i.val + w i.rev.val = c) :
    weighted w y + weighted w y.reverse = c * y.sum := by
  let e := Fin.revPerm.trans (finCongr y.length_reverse.symm)
  have reflect (i : Fin y.length) : y.reverse[(e i).val] = y[i.val] := by
    rw [List.getElem_reverse]
    congr 1
    change y.length - 1 - (y.length - (i.val + 1)) = i.val
    omega
  have total : ∑ i : Fin y.length, y[i.val] = y.sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem (xs := y)]
  unfold weighted
  rw [← e.sum_comp (fun j : Fin y.reverse.length => w j.val * y.reverse[j.val]),
    ← Finset.sum_add_distrib, ← total, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [reflect]
  change w i.val * y[i.val] + w i.rev.val * y[i.val] = c * y[i.val]
  rw [← Nat.add_mul, hc]

theorem OMA.solution : type_of% @OMA.S_oeis_a362559.main := by
  intro n y _ hy
  have h : weightedSum y + weightedSum y.reverse = (y.length + 1) * n := by
    rw [← hy.2.2]
    exact complementary y (· + 1) _ (fun i => by simp only [Fin.val_rev]; omega)
  have hd : n ∣ weightedSum y + weightedSum y.reverse := h ▸ dvd_mul_left _ _
  exact ⟨fun h₁ => (Nat.dvd_add_right h₁).mp hd, fun h₂ => (Nat.dvd_add_left h₂).mp hd⟩
