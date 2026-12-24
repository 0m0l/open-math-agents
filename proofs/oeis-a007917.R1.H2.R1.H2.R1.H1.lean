import OMAReductions.R_oeis_a007917_R1_H2_R1_H2_R1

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

private def W : Array ℕ := #[23117, 23417, 23719, 24029, 24337, 24659, 24967, 25301, 25601, 25931, 26249, 26573, 26903, 27239, 27581, 27893, 28229, 28571, 28901, 29243, 29587, 29947, 30293, 30631, 30977, 31333, 31687, 32051, 32401, 32771, 33149, 33493, 33857, 34231, 34603, 34981, 35353, 35729, 36107, 36493, 36871, 37253, 37643, 38039, 38431, 38821, 39209, 39607, 40009, 40423, 40813, 41213, 41617, 42043, 42437, 42853, 43271, 43691, 44101, 44531, 44953, 45377, 45817, 46229, 46663, 47093, 47527, 47963, 48407, 48847, 49297, 49739, 50177, 50627, 51109, 51539, 51991, 52453, 52901, 53377, 53831, 54293, 54767, 55229, 55697, 56171, 56659, 57131, 57601, 58099, 58567, 59051, 59539, 60029, 60521, 61027, 61507, 62003, 62501, 63029, 63521, 64013, 64553, 65027, 65537, 66067, 66569, 67103, 67601, 68141, 68659, 69191, 69697, 70229, 70769, 71293, 71837, 72367, 72901, 73453, 73999, 74531, 75079, 75629, 76207, 76733, 77291, 77849, 78401, 78977, 79531, 80107, 80657, 81233, 81799, 82373, 82963, 83537, 84121, 84691, 85297, 85853, 86441, 87037, 87623, 88211, 88807, 89413, 90001, 90617]

private def checkAll : Bool :=
  (List.range 150).all fun idx =>
    let m := idx + 152
    let r := W.getD idx 0
    m * m < r && r < m * (m + 1) && isPrimeBool r

private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a007917_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  let idx := m - 152
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  dsimp only at he
  rw [show idx + 152 = m by omega] at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  refine ⟨W.getD idx 0, Finset.mem_Ioo.mpr ⟨by simpa [sq] using he.1.1, he.1.2⟩, isPrimeBool_sound _ he.2⟩
