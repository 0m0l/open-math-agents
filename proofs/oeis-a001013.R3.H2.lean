import OMAReductions.R_oeis_a001013_R3

open OMA.S_oeis_a001013

private theorem remove_factor {n p : ℕ} (hn : IsJordanPolya n) (hp : p.Prime)
    (hpn : p ∣ n) : ∃ j r : ℕ, p ≤ j ∧ IsJordanPolya r ∧ j.factorial * r = n := by
  obtain ⟨s, hs, rfl⟩ := hn
  obtain ⟨j, hj, hpj⟩ := hp.prime.exists_mem_multiset_map_dvd hpn
  refine ⟨j, ((s.erase j).map Nat.factorial).prod, hp.dvd_factorial.mp hpj, ?_, ?_⟩
  · exact ⟨s.erase j, fun i hi => hs i (Multiset.mem_of_mem_erase hi), rfl⟩
  · exact Multiset.prod_map_erase (f := Nat.factorial) hj

-- When 12! does not divide n, every possible factorial factor has index below 12.
private def passes : ℕ → ℕ → Bool
  | 0, _ => true
  | d + 1, n =>
    decide ((12 : ℕ).factorial ∣ n) ||
      [11, 7, 5, 3].all (fun p => decide (¬p ∣ n) ||
        (List.range 12).any (fun j =>
          decide (p ≤ j ∧ j.factorial ∣ n) && passes d (n / j.factorial)))

private theorem passes_of_product (d n : ℕ) (hn : IsJordanPolya n) : passes d n = true := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [passes, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, Bool.and_eq_true, List.mem_range]
    by_cases hb : (12 : ℕ).factorial ∣ n
    · exact Or.inl hb
    right
    intro p hp
    by_cases hpn : p ∣ n
    · right
      have hprime : p.Prime := by fin_cases hp <;> decide
      obtain ⟨j, r, hpj, hr, heq⟩ := remove_factor hn hprime hpn
      have hdvd : j.factorial ∣ n := ⟨r, heq.symm⟩
      have hj : j < 12 := by
        by_contra! hj
        exact hb ((Nat.factorial_dvd_factorial hj).trans hdvd)
      refine ⟨j, hj, ⟨hpj, hdvd⟩, ?_⟩
      simpa [← heq, Nat.factorial_pos] using ih r hr
    · exact Or.inl hpn

theorem OMA.solution : OMA.R_oeis_a001013_R3.H2 := by
  intro n hmem hn
  have h := List.mem_filter.mpr ⟨hmem, passes_of_product 3 n hn⟩
  have htable : List.filter (passes 3)
      [72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
       50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
       2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
       85765680, 96049800, 153153000, 15178363200, 37822664880,
       401392571580] = [72, 240, 720] := by decide +kernel
  rw [htable] at h
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
