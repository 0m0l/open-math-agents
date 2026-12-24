import OMAReductions.R_oeis_a187785_R1_H2_R1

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

private def W : Array (ℕ × ℕ) := #[(99748, 22), (98777, 49), (99568, 29), (99913, 13), (99990, 5), (99775, 21), (98732, 50), (99837, 18), (80308, 198), (99545, 30), (99990, 6), (100012, 0), (100012, 1), (97998, 63), (100012, 2), (99950, 11), (99197, 40), (100012, 3), (99788, 21), (97170, 75), (99160, 41), (100012, 4), (99698, 25), (99748, 23), (98255, 59), (99990, 8), (100012, 5), (100028, 0), (100028, 1), (99327, 37), (100028, 2), (99822, 20), (100012, 6), (100028, 3), (99990, 9), (98908, 47), (99047, 44), (100028, 4), (98443, 56), (100040, 0), (100040, 1), (99052, 44), (100040, 2), (98868, 48), (99990, 10), (100040, 3), (99837, 20), (100012, 8), (100028, 6), (100040, 4), (99775, 23), (99587, 30), (100053, 0), (100053, 1), (100040, 5), (100053, 2), (100012, 9), (99197, 41), (100053, 3), (100060, 0), (100060, 1), (99242, 40), (100060, 2), (100028, 8), (99285, 39), (100060, 3), (100067, 0), (100067, 1), (96583, 83), (100067, 2), (99125, 43), (99477, 34), (100067, 3), (100053, 6), (100075, 0), (100075, 1), (100067, 4), (100075, 2), (91823, 128), (98310, 59), (100075, 3), (100067, 5), (100028, 10), (99913, 18), (100075, 4), (99950, 16), (99052, 45), (100067, 6), (100053, 8), (100075, 5), (99230, 41), (95627, 94), (99628, 30), (100028, 11), (100067, 7), (100075, 6), (98872, 49), (100053, 9), (99748, 26), (99775, 25), (99155, 43), (99067, 45), (100075, 7), (99698, 28), (100060, 9), (100040, 11), (99477, 35), (100053, 10), (99613, 31), (99990, 15), (100075, 8), (100067, 9), (99837, 23), (98938, 48), (100060, 10), (95930, 91), (100117, 0), (100117, 1), (100053, 11), (100117, 2), (99950, 18), (100067, 10), (100117, 3), (99628, 31), (98900, 49), (100060, 11), (100117, 4), (99138, 44), (99568, 33), (100075, 10), (100053, 12), (100117, 5), (100067, 11), (99858, 23), (97507, 72), (99190, 43), (99837, 24), (100117, 6), (99788, 26), (99950, 19), (100075, 11), (97727, 69), (99990, 17), (100053, 13), (100117, 7), (99650, 31), (100147, 0), (100147, 1), (98718, 53), (100147, 2)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 100001
  let x := (W.getD idx (0, 0)).1
  let t := (W.getD idx (0, 0)).2
  isPrimeBool (6 * x - 1) && isPrimeBool (6 * x + 1) &&
  x + t * (t + 1) / 2 == n

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a187785_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 100001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 100001 = n by omega] at he
  set x := (W.getD idx (0, 0)).1
  set t := (W.getD idx (0, 0)).2
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨h1, h2⟩, heq⟩ := he
  exact ⟨x, t, isPrimeBool_sound _ h1, isPrimeBool_sound _ h2, heq⟩
