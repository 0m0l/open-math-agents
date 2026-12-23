import OMAReductions.R_oeis_a336893_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a336893

private def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * ones n

private theorem ones_digits (n : ℕ) : Nat.digits 10 (ones n) = List.replicate n 1 := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, Nat.digits_add 10 (by decide) 1 (ones n) (by decide) (Or.inl (by decide)), ih]
    rfl

private theorem ones_ge (n : ℕ) : n ≤ ones n := by
  induction n with
  | zero => simp [ones]
  | succ n ih => simp only [ones]; omega

private theorem next_spec (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  let s := digSum l
  let k := s + l.sum + 2
  let t := 2 ^ k - s
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have ht : l.sum < t := by dsimp [t, k] at *; omega
  have he : s + t = 2 ^ k := by dsimp [t]; omega
  have htpos : 0 < t := by omega
  have hmem : ones t ∉ l := by
    intro h
    have h' := List.single_le_sum (fun x _ => Nat.zero_le x) _ h
    have := ones_ge t
    omega
  have hsum : digSum (l ++ [ones t]) = 2 ^ k := by
    simp [digSum, List.map_append, List.sum_append, ones_digits, ← he, s]
  have hcat : cat (l ++ [ones t]) = cat l * 10 ^ t + ones t := by
    simp [cat, List.foldl_append, ones_digits]
  have ho : Odd (cat (l ++ [ones t])) := by
    obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hcat, hu, pow_succ, ones]
    refine ⟨cat l * (5 * 10 ^ u) + 5 * ones u, ?_⟩
    ring
  have hc : Nat.Coprime (digSum (l ++ [ones t])) (cat (l ++ [ones t])) := by
    rw [hsum]
    exact (Nat.coprime_two_left.mpr ho).pow_left _
  have hn : {x : ℕ | 0 < x ∧ x ∉ l ∧ Nat.Coprime (digSum (l ++ [x])) (cat (l ++ [x]))}.Nonempty :=
    ⟨ones t, lt_of_lt_of_le htpos (ones_ge _), hmem, hc⟩
  exact ⟨(Nat.sInf_mem hn).1, (Nat.sInf_mem hn).2.1⟩

private theorem L_next (n : ℕ) : L (n + 1) = L n ++ [next (L n)] := rfl


private theorem L_prefix {i j : ℕ} (h : i ≤ j) : L i <+: L j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j h ih => exact ih.trans (by rw [L_next]; exact List.prefix_append _ _)

private theorem a_mem {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : a i ∈ L j := by
  have hi' : i - 1 + 1 ≤ j := by omega
  apply (L_prefix hi').subset
  rw [L_next]
  exact List.mem_append_right _ (by simp [a])

theorem OMA.solution : OMA.R_oeis_a336893_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have hlt : ∀ u v : ℕ, 0 < u → u < v → a u ≠ a v := by
    intro u v hu huv heq
    have hm := a_mem hu (show u ≤ v - 1 by omega)
    change a u = next (L (v - 1)) at heq
    exact (next_spec _).2 (heq ▸ hm)
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact hlt i j (by omega) h he
  · exact hlt j i (by omega) h he.symm

