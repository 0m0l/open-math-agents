import OMAReductions.R_oeis_a258811_R1_H1_R1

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

private def W : Array (ℕ × ℕ) := #[(3, 3), (5, 11), (3, 11), (17, 71), (5, 29), (11, 71), (5, 41), (29, 239), (11, 107), (5, 59), (17, 197), (5, 71), (149, 1949), (29, 419), (3, 59), (11, 191), (5, 101), (3, 71), (11, 227), (11, 239), (41, 881), (29, 659), (5, 137), (17, 431), (5, 149), (11, 311), (3, 107), (269, 7559), (11, 347), (5, 179), (41, 1301), (5, 191), (5, 197), (29, 1019), (11, 419), (11, 431), (179, 6659), (5, 227), (59, 2339), (5, 239), (29, 1229), (149, 6299), (29, 1289), (29, 1319), (3, 179), (17, 827), (5, 281), (3, 191), (17, 881), (11, 599), (41, 2141), (5, 311), (149, 7949), (29, 1619), (11, 659), (59, 3359), (3, 227), (5, 347), (17, 1061), (3, 239), (461, 28181), (179, 11159), (1229, 77489), (17, 1151), (29, 1949), (107, 7127), (59, 4019), (179, 12239), (11, 827), (5, 419), (17, 1277), (5, 431), (569, 41609), (101, 7547), (461, 34649), (179, 13679), (5, 461), (3, 311), (197, 15641), (41, 3359), (521, 42281), (599, 49199), (1049, 87149), (41, 3527), (11, 1019), (11, 1031), (3, 347), (59, 5279), (431, 38447), (17, 1619), (11, 1091), (59, 5519), (29, 2789), (59, 5639), (5, 569), (11, 1151), (149, 14549), (59, 5879), (29, 2969), (5, 599), (41, 4241), (269, 27539), (5, 617), (17, 1871), (3, 419), (59, 6359), (5, 641), (3, 431), (101, 11117), (5, 659), (17, 1997), (29, 3359), (29, 3389), (41, 4787), (821, 94529), (17, 2087), (179, 21059), (29, 3539), (11, 1427), (101, 12239), (11, 1451), (269, 32939), (1949, 239849), (11, 1487), (71, 8999), (17, 2267), (179, 22859), (179, 23039), (41, 5417), (17, 2339), (29, 3929), (419, 55439), (1619, 215459), (11, 1607), (5, 809), (191, 26111), (5, 821), (5, 827), (11, 1667), (41, 5879), (29, 4229), (29, 4259), (5, 857), (17, 2591), (41, 6089), (41, 6131), (5, 881), (599, 88799), (11, 1787), (3, 599)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 1
  let p := (W.getD idx (0, 0)).1
  let q := (W.getD idx (0, 0)).2
  isPrimeBool p && isPrimeBool (p + 2) &&
  isPrimeBool q && isPrimeBool (q + 2) &&
  q + 1 == n * (p + 1) && p + n ≤ n * n + 5

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a258811_R1_H1_R1.H1 := by
  intro n hlo hhi
  let idx := n - 1
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he
  dsimp only at he
  rw [show idx + 1 = n by omega] at he
  set p := (W.getD idx (0, 0)).1
  set q := (W.getD idx (0, 0)).2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hp1, hp2⟩, hq1⟩, hq2⟩, heq⟩, hle⟩ := he
  exact ⟨p, q, isPrimeBool_sound _ hp1, isPrimeBool_sound _ hp2,
    isPrimeBool_sound _ hq1, isPrimeBool_sound _ hq2, heq, by simpa [sq] using hle⟩
