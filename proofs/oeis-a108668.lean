import OMAStatements.S_oeis_a108668

open OMA.S_oeis_a108668

private lemma eraseAt_eq_of_filter (D : Finset ℕ) (s d : ℕ) (hd : digit s = d)
    (hfilter :
      (List.range' (s + 1) (d + 1)).filter (fun j => j ∉ D) =
        List.range' (s + 1) (d + 1)) :
    eraseAt D s = s + d + 1 := by
  simp only [eraseAt, hd, List.filter_append, hfilter]
  have hlt : d < (List.range' (s + 1) (d + 1)).length := by simp
  rw [List.getElem?_append_left hlt]
  have hget : (List.range' (s + 1) (d + 1))[d]? = some (s + 1 + d) := by
    simp
  rw [hget]
  simp only [Option.getD_some]
  omega

private lemma survivor_length_le {n : ℕ} (hn : survivor n) :
    (decimal n).length ≤ 10 := by
  by_contra h
  have hlen : 11 ≤ (decimal n).length := by omega
  set s := begins n with hs
  set d := digit s with hddef
  have hd : d < 10 := by
    rw [hddef]
    unfold digit
    exact Nat.mod_lt _ (by norm_num)
  have hsnot : s ∉ erasures s := by
    intro hmem
    exact hn.1 s (by omega) (by omega) ⟨s, hmem⟩
  have hprefix : ∀ a ∈ List.range' (s + 1) (d + 1), a ∉ erasures s := by
    intro a ha haD
    have ha' := (List.mem_range').mp ha
    exact hn.1 a (by omega) (by omega) ⟨s, haD⟩
  have hfilter :
      (List.range' (s + 1) (d + 1)).filter (fun j => j ∉ erasures s) =
        List.range' (s + 1) (d + 1) := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true (hprefix a ha)
  have herase : eraseAt (erasures s) s = s + d + 1 :=
    eraseAt_eq_of_filter (erasures s) s d hddef.symm hfilter
  have hins : s + d + 1 ∈ erasures (s + 1) := by
    simp [erasures, hsnot, herase]
  exact hn.1 (s + d + 1) (by omega) (by omega) ⟨s + 1, hins⟩

private lemma survivor_lt (n : ℕ) (hn : survivor n) : n < 10 ^ 10 := by
  have hlen := survivor_length_le hn
  by_cases h0 : n = 0
  · norm_num [h0]
  · have hpow : n < 10 ^ (decimal n).length := by
      simp only [decimal, if_neg h0, List.length_reverse]
      exact Nat.lt_base_pow_length_digits (by norm_num)
    exact lt_of_lt_of_le hpow (pow_le_pow_right₀ (by norm_num) hlen)

theorem OMA.solution : type_of% @OMA.S_oeis_a108668.main := by
  refine (Set.finite_Iio (10 ^ 10)).subset ?_
  intro n hn
  exact survivor_lt n hn
