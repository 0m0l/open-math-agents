import OMAReductions.R_oeis_a263267_R1

theorem OMA.card_div_le_aux (r m : ℕ) (hm : 0 < m) : m.divisors.card ≤ r + m/(r+1) := by
  classical
  have hsub : m.divisors ⊆ Finset.Icc 1 r ∪ (Finset.Icc 1 (m/(r+1))).image (fun e => m / e) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdm, -⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    by_cases h : d ≤ r
    · left; omega
    · right
      refine ⟨m / d, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · exact Nat.div_pos (Nat.le_of_dvd hm hdm) hd0
        · exact Nat.div_le_div_left (by omega) (by omega)
      · exact Nat.div_div_self hdm hm.ne'
  have hA : (Finset.Icc 1 r).card = r := by simp
  have hB : ((Finset.Icc 1 (m/(r+1))).image (fun e => m / e)).card ≤ m/(r+1) := by
    refine Finset.card_image_le.trans ?_
    simp
  calc m.divisors.card ≤ (Finset.Icc 1 r ∪ (Finset.Icc 1 (m/(r+1))).image (fun e => m / e)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 r).card + ((Finset.Icc 1 (m/(r+1))).image (fun e => m / e)).card :=
        Finset.card_union_le _ _
    _ ≤ r + m/(r+1) := Nat.add_le_add hA.le hB

theorem OMA.solution : OMA.R_oeis_a263267_R1.H1 := by
  intro r m hm
  have hpos : 0 < m := by
    have : 0 < (r+1)^2 := by positivity
    omega
  have hc := OMA.card_div_le_aux r m hpos
  have h1 : m / (r+1) * (r+1) ≤ m := Nat.div_mul_le_self m (r+1)
  have h2 : r + 1 ≤ m / (r+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have h3 : m / (r+1) + r^2 + r ≤ m := by
    nlinarith [Nat.mul_le_mul_right r h2]
  show r^2 ≤ m - m.divisors.card
  generalize m.divisors.card = c at hc ⊢
  generalize m/(r+1) = q at hc h3
  generalize r^2 = s at h3 ⊢
  omega
