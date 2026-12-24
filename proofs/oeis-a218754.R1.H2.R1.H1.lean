import OMAReductions.R_oeis_a218754_R1_H2_R1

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

private def W : Array (ℕ × ℕ) := #[(2543, 229), (2803, 199), (2969, 17), (3001, 3), (3001, 2), (2969, 37), (3001, 3), (2851, 157), (2971, 19), (2999, 11), (2953, 29), (2953, 59), (2699, 157), (2971, 43), (2953, 31), (2819, 197), (2803, 107), (3011, 7), (2741, 139), (2791, 229), (2999, 11), (3019, 3), (2917, 53), (2963, 61), (3019, 3), (2917, 109), (2633, 197), (3023, 5), (2011, 509), (3019, 11), (2909, 61), (2953, 79), (3023, 5), (3023, 11), (2677, 179), (2957, 79), (2843, 97), (3001, 37), (2861, 89), (2861, 179), (3019, 11), (3037, 5), (2969, 37), (2293, 751), (3023, 11), (3041, 5), (3037, 5), (3041, 7), (3011, 19), (2857, 193), (3041, 5), (2969, 83), (3049, 2), (3049, 5), (3041, 7), (3049, 7), (3011, 23), (3041, 17), (3049, 5), (3049, 11), (2699, 181), (2833, 229), (3049, 7), (3011, 53), (3061, 2), (2927, 139), (2861, 103), (2521, 547), (2927, 71), (2969, 101), (3049, 11), (2999, 73), (2879, 97), (2851, 223), (3041, 17), (2609, 467), (2803, 137), (3067, 11), (2417, 331), (3067, 13), (2699, 191), (3023, 59), (3079, 2), (3023, 61), (3023, 31), (3067, 19), (2753, 167), (3083, 5), (3067, 11), (3037, 53), (2693, 199), (3019, 73), (3083, 5), (3089, 5), (2713, 191), (3049, 47), (3023, 37), (2791, 307), (3089, 5), (3041, 59), (2203, 449), (3089, 13), (2909, 97), (2833, 271), (3067, 19), (3089, 17), (2521, 293), (3067, 41), (2267, 421), (3049, 61), (3049, 31), (2939, 173), (2767, 173), (2851, 263), (3089, 13), (2617, 499), (3011, 53), (2237, 881), (2857, 131), (3109, 11), (2843, 139), (3079, 43), (3089, 17), (3121, 3), (3121, 2), (3089, 37), (3121, 3), (3121, 7), (3119, 5), (3023, 107), (3109, 11), (3049, 83), (2939, 97), (3121, 13), (3121, 7), (2999, 137), (2203, 467), (3121, 17), (1997, 571), (2917, 223), (3023, 59), (3089, 53), (3049, 47), (3041, 103), (3023, 61), (3067, 79), (3121, 13), (2837, 311), (3067, 41), (3137, 13)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 3001
  let p := (W.getD idx (0, 0)).1
  let q := (W.getD idx (0, 0)).2
  isPrimeBool p && isPrimeBool q &&
  n == p + OMA.S_oeis_a218754.c n * q && 2 * q ≤ n &&
  isPrimeBool (p * p + 3 * p * q + q * q)

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a218754_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 3001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 3001 = n by omega] at he
  set p := (W.getD idx (0, 0)).1
  set q := (W.getD idx (0, 0)).2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hp, hq⟩, heq⟩, hle⟩, hquad⟩ := he
  exact ⟨p, q, isPrimeBool_sound _ hp, isPrimeBool_sound _ hq, heq, hle,
    by simpa only [sq] using isPrimeBool_sound _ hquad⟩
