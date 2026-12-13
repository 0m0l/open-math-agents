import OMAReductions.R_oeis_a360930_R1

open OMA.S_oeis_a360930

private def divisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 47, 59, 73, 107, 131, 139, 163, 193, 239, 293, 421, 727]

private def countercheck (q : ℕ) : Bool :=
  let p := 772277 - q * (q - 1)
  q < 2 || divisors.any (fun d => decide (1 < d ∧
    ((d < q ∧ q % d = 0) ∨ (d < p ∧ p % d = 0))))

set_option maxRecDepth 100000 in
private theorem computed : (List.range 880).all countercheck = true := by decide +kernel

private theorem excluded (q : ℕ) (hq : q < 880) (primeQ : q.Prime) :
    ¬ (772277 - q * (q - 1)).Prime := by
  intro primeP
  have hh := List.all_eq_true.mp computed q (List.mem_range.mpr hq)
  simp only [countercheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hh
  rcases hh with hs | ⟨d, _, hd, h | h⟩
  · have := primeQ.two_le
    omega
  · rcases (Nat.dvd_prime primeQ).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega
  · rcases (Nat.dvd_prime primeP).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem OMA.solution : OMA.R_oeis_a360930_R1.H1 := by
  constructor
  · rintro ⟨p, q, hp, hq, heq⟩
    have hlt : q < 880 := by
      by_contra! h
      have hb := Nat.mul_le_mul h (show 879 ≤ q - 1 by omega)
      omega
    exact excluded q hlt hq (by convert hp using 1; omega)
  · intro n hn hlow hhigh
    interval_cases n <;> norm_num at hn
    · exact ⟨772273, 3, by norm_num, by decide, by decide⟩
    · exact ⟨772279, 2, by norm_num, by decide, by decide⟩
    · exact ⟨772127, 13, by norm_num, by decide, by decide⟩
    · exact ⟨772279, 3, by norm_num, by decide, by decide⟩
    · exact ⟨771781, 23, by norm_num, by decide, by decide⟩
    · exact ⟨771359, 31, by norm_num, by decide, by decide⟩
    · exact ⟨772181, 11, by norm_num, by decide, by decide⟩
    · exact ⟨772273, 5, by norm_num, by decide, by decide⟩
    · exact ⟨772139, 13, by norm_num, by decide, by decide⟩
    · exact ⟨770657, 41, by norm_num, by decide, by decide⟩
    · exact ⟨772297, 2, by norm_num, by decide, by decide⟩
