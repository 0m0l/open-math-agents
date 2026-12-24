import OMAReductions.R_oeis_a185091_R1_H2_R1

open OMA.S_oeis_a185091

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else
    let rec go (d : ℕ) (fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go (d + 1) f
    go 2 n

private theorem isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases hn : n < 2
  · simp [hn] at h
  · simp [hn] at h
    rw [Nat.prime_def_lt']
    refine ⟨by omega, ?_⟩
    have hgo : ∀ (d fuel : ℕ), 2 ≤ d → n < (d + fuel) * (d + fuel) →
        isPrimeBool.go n d fuel = true →
        ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
      intro d fuel
      induction fuel generalizing d with
      | zero =>
        intro hd hlt _ m hm hsq
        rw [Nat.add_zero] at hlt
        have h1 : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      | succ f ih =>
        intro hd hlt hg m hm hsq
        unfold isPrimeBool.go at hg
        split at hg
        · have h1 : d * d ≤ m * m := Nat.mul_le_mul hm hm
          omega
        · split at hg
          · simp at hg
          · rename_i hlt_d hmod
            by_cases heq : m = d
            · subst heq
              intro hdiv
              have hz : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
              simp [hz] at hmod
            · exact ih (d + 1) (by omega) (by convert hlt using 2 <;> ring) hg m (by omega) hsq
    intro m hm2 hmlt hdiv
    have hstep := hgo 2 n (le_refl 2) (by nlinarith) h
    by_cases hsq : m * m ≤ n
    · exact hstep m hm2 hsq hdiv
    · obtain ⟨q, hq⟩ := hdiv
      have hq2 : 2 ≤ q := by nlinarith
      have hqsq : q * q ≤ n := by nlinarith
      exact hstep q hq2 hqsq ⟨m, by linarith⟩

private def ncBool (m : ℕ) : Bool := (m == 1) || isPrimeBool m
private theorem ncBool_sound (m : ℕ) (h : ncBool m = true) : noncomposite m := by
  simp only [ncBool, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hp
  · exact Or.inl rfl
  · exact Or.inr (isPrimeBool_sound _ hp)

private def W : Array (ℕ × ℕ) := #[(2, 797), (3, 797), (31, 743), (5, 797), (11, 787), (7, 797), (2, 809), (2, 811), (3, 811), (5, 809), (5, 811), (7, 809), (2, 821), (2, 823), (3, 823), (2, 827), (2, 829), (3, 829), (5, 827), (5, 829), (7, 827), (2, 839), (3, 839), (13, 821), (5, 839), (11, 829), (7, 839), (13, 829), (2, 853), (3, 853), (2, 857), (2, 859), (3, 859), (2, 863), (3, 863), (7, 857), (5, 863), (11, 853), (7, 863), (11, 857), (2, 877), (3, 877), (2, 881), (2, 883), (3, 883), (2, 887), (3, 887), (7, 881), (5, 887), (11, 877), (7, 887), (11, 881), (11, 883), (13, 881), (11, 887), (2, 907), (3, 907), (2, 911), (3, 911), (19, 881), (5, 911), (2, 919), (3, 919), (23, 881), (5, 919), (37, 857), (2, 929), (3, 929), (13, 911), (5, 929), (2, 937), (3, 937), (2, 941), (3, 941), (19, 911), (2, 947), (3, 947), (7, 941), (2, 953), (3, 953), (7, 947), (5, 953), (23, 919), (7, 953), (11, 947), (2, 967), (3, 967), (2, 971), (3, 971), (13, 953), (2, 977), (3, 977), (7, 971), (2, 983), (3, 983), (7, 977), (5, 983), (2, 991), (3, 991), (11, 977), (2, 997), (3, 997), (7, 991), (5, 997), (13, 983), (7, 997), (2, 1009), (3, 1009), (2, 1013), (3, 1013), (19, 983), (2, 1019), (2, 1021), (3, 1021), (5, 1019), (5, 1021), (7, 1019), (2, 1031), (2, 1033), (3, 1033), (5, 1031), (2, 1039), (3, 1039), (7, 1033), (5, 1039), (19, 1013), (2, 1049), (2, 1051), (3, 1051), (5, 1049), (5, 1051), (7, 1049), (2, 1061), (2, 1063), (3, 1063), (5, 1061), (2, 1069), (3, 1069), (7, 1063), (5, 1069), (31, 1019), (7, 1069), (11, 1063), (13, 1061), (13, 1063), (2, 1087), (3, 1087), (2, 1091), (2, 1093), (3, 1093), (2, 1097), (3, 1097), (7, 1091), (2, 1103), (3, 1103), (7, 1097), (2, 1109), (3, 1109), (7, 1103), (5, 1109), (2, 1117), (3, 1117), (11, 1103), (2, 1123), (3, 1123), (7, 1117), (2, 1129), (3, 1129), (7, 1123), (5, 1129), (19, 1103), (7, 1129), (11, 1123), (19, 1109), (13, 1123), (11, 1129), (31, 1091), (2, 1151), (2, 1153), (3, 1153), (5, 1151), (5, 1153), (7, 1151), (2, 1163), (3, 1163), (31, 1109), (5, 1163), (2, 1171), (3, 1171), (13, 1153), (5, 1171), (37, 1109), (2, 1181), (3, 1181), (13, 1163), (2, 1187), (3, 1187), (7, 1181), (2, 1193), (3, 1193)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 401
  let p := (W.getD idx (0, 0)).1
  let q := (W.getD idx (0, 0)).2
  ncBool p && ncBool q && 2 * n - 1 == 2 * p + q

private def checkAll : Bool := (List.range 200).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a185091_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 401
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 401 = n by omega] at he
  set p := (W.getD idx (0, 0)).1
  set q := (W.getD idx (0, 0)).2
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨hp, hq⟩, heq⟩ := he
  exact ⟨p, q, ncBool_sound _ hp, ncBool_sound _ hq, heq⟩
