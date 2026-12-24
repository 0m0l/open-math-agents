-- Credit: @Qwer2077
import OMAReductions.R_oeis_a375204_R1_H2_R1

open OMA.S_oeis_a375204

private def checkA (n : ℕ) : Bool :=
  (List.range 3).any (fun x =>
    (List.range 7).any (fun y =>
      (List.range 7).any (fun z => decide (x ^ 2 + y ^ 2 + z ^ 2 = n)))) ||
  (List.range 7).all (fun x =>
    (List.range 7).all (fun y =>
      (List.range 7).all (fun z => decide (x ^ 2 + y ^ 2 + z ^ 2 ≠ n))))

private lemma checkA_all : (List.range 43).all checkA = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a375204_R1_H2_R1.H1 := by
  classical
  intro n hn
  have hc : checkA n = true := (List.all_eq_true.mp checkA_all) n (List.mem_range.mpr hn)
  unfold checkA at hc
  rw [Bool.or_eq_true] at hc
  unfold a
  rcases hc with hrep | hnone
  · simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hrep
    rcases hrep with ⟨x, hx, y, _, z, _, hxyz⟩
    have hz : (n : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by exact_mod_cast hxyz.symm
    have hex : ∃ x' : ℕ, ∃ y' z' : ℤ, (n : ℤ) = (x' : ℤ) ^ 2 + y' ^ 2 + z' ^ 2 := ⟨x, y, z, hz⟩
    rw [dif_pos hex]
    have hle : Nat.find hex ≤ x := Nat.find_min' hex ⟨y, z, hz⟩
    omega
  · split_ifs with hex
    · exfalso
      rcases hex with ⟨x, y, z, h⟩
      have hn' : x ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = n := by
        have : ((x ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [sq_abs, sq_abs]; linarith
        exact_mod_cast this
      have hx7 : x < 7 := by nlinarith
      have hy7 : y.natAbs < 7 := by nlinarith
      have hz7 : z.natAbs < 7 := by nlinarith
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hnone
      exact hnone x hx7 y.natAbs hy7 z.natAbs hz7 hn'
    · norm_num
