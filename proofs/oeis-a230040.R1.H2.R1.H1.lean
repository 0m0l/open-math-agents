import OMAReductions.R_oeis_a230040_R1_H2_R1

open OMA.S_oeis_a230040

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

private def isSGBool (p : ℕ) : Bool := isPrimeBool p && isPrimeBool (2 * p + 1)

private theorem isSGBool_sound (p : ℕ) (h : isSGBool p = true) : IsSophieGermain p := by
  simp only [isSGBool, Bool.and_eq_true] at h
  exact ⟨isPrimeBool_sound _ h.1, isPrimeBool_sound _ h.2⟩

private def W : Array (ℕ × ℕ × ℕ) := #[(1, 15, 135), (1, 42, 109), (1, 32, 120), (1, 1, 152), (1, 2, 152), (1, 70, 85), (1, 4, 152), (1, 5, 152), (1, 49, 109), (1, 7, 152), (1, 1, 159), (1, 2, 159), (1, 42, 120), (1, 4, 159), (1, 5, 159), (1, 30, 135), (1, 7, 159), (1, 15, 152), (1, 9, 159), (1, 42, 127), (1, 1, 169), (1, 1, 170), (1, 2, 170), (1, 1, 172), (1, 2, 172), (1, 5, 170), (1, 1, 175), (1, 2, 175), (1, 9, 169), (1, 4, 175), (1, 5, 175), (1, 9, 172), (1, 7, 175), (1, 14, 169), (1, 9, 175), (1, 1, 184), (1, 2, 184), (1, 15, 172), (1, 4, 184), (1, 5, 184), (1, 15, 175), (1, 7, 184), (1, 22, 170), (1, 9, 184), (1, 19, 175), (1, 60, 135), (1, 72, 124), (1, 22, 175), (1, 14, 184), (1, 15, 184), (1, 30, 170), (1, 29, 172), (1, 30, 172), (1, 19, 184), (1, 29, 175), (1, 1, 204), (1, 1, 205), (1, 2, 205), (1, 4, 204), (1, 4, 205), (1, 5, 205), (1, 7, 204), (1, 7, 205), (1, 9, 204), (1, 9, 205), (1, 40, 175), (1, 1, 215), (1, 2, 215), (1, 14, 204), (1, 4, 215), (1, 5, 215), (1, 49, 172), (1, 7, 215), (1, 19, 204), (1, 9, 215), (175, 22, 29), (1, 22, 204), (1, 22, 205), (1, 114, 114), (1, 14, 215), (1, 15, 215), (1, 47, 184), (1, 60, 172), (1, 29, 204), (1, 19, 215), (1, 30, 205), (1, 1, 235), (1, 2, 235), (1, 114, 124), (1, 4, 235), (1, 5, 235), (1, 1, 240), (1, 2, 240), (1, 1, 242), (1, 2, 242), (1, 5, 240), (1, 4, 242), (1, 5, 242), (1, 1, 247), (1, 2, 247), (1, 15, 235), (1, 1, 250), (1, 2, 250), (1, 1, 252), (1, 2, 252), (1, 5, 250), (1, 4, 252), (1, 5, 252), (1, 74, 184), (1, 7, 252), (1, 85, 175), (1, 1, 260), (1, 2, 260), (2, 15, 247), (1, 4, 260), (1, 1, 264), (1, 2, 264), (1, 7, 260), (1, 1, 267), (1, 2, 267), (1, 30, 240), (1, 4, 267), (1, 5, 267), (1, 9, 264), (1, 7, 267), (1, 15, 260), (1, 9, 267), (1, 30, 247), (1, 14, 264), (1, 15, 264), (1, 30, 250), (1, 14, 267), (1, 15, 267), (1, 19, 264), (1, 32, 252), (1, 70, 215), (1, 19, 267), (1, 40, 247), (175, 7, 107), (1, 22, 267), (1, 1, 289), (1, 2, 289), (1, 32, 260), (1, 4, 289), (1, 5, 289), (1, 60, 235), (1, 7, 289), (1, 30, 267), (1, 9, 289), (1, 32, 267)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 151
  let e := W.getD idx (0, 0, 0)
  let x := e.1
  let y := e.2.1
  let z := e.2.2
  x + y + z == n && y ≤ z &&
  isSGBool (6 * x - 1) && isSGBool (6 * y - 1) && isSGBool (6 * z - 1) &&
  isSGBool (6 * x * y - 1) && isSGBool (6 * x * z - 1)

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a230040_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 151
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he
  dsimp only at he
  rw [show idx + 151 = n by omega] at he
  set x := (W.getD idx (0, 0, 0)).1
  set y := (W.getD idx (0, 0, 0)).2.1
  set z := (W.getD idx (0, 0, 0)).2.2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨hsum, hyz⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := he
  exact ⟨x, y, z, hsum, hyz, isSGBool_sound _ h1, isSGBool_sound _ h2,
    isSGBool_sound _ h3, isSGBool_sound _ h4, isSGBool_sound _ h5⟩
