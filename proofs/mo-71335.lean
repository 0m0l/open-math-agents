import OMAStatements.S_mo_71335

theorem OMA.solution : type_of% @OMA.S_mo_71335.main := by
  intro m n hm hn
  constructor
  · rintro ⟨x, hx0, hxm, hdvd⟩ hcop
    have hmx : m ∣ x := hcop.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd hx0 hmx
    omega
  · intro hnc
    have hg : Nat.gcd m n ≠ 1 := hnc
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left m n
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right m n
    have hg0 : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have hg2 : 2 ≤ Nat.gcd m n := by omega
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h, mul_zero] at ha; omega
      · exact h
    refine ⟨a, ha0, ?_, ⟨b, ?_⟩⟩
    · rw [ha]; nlinarith
    · rw [show n * a = Nat.gcd m n * b * a by rw [← hb], show m * b = Nat.gcd m n * a * b by rw [← ha]]
      ring
