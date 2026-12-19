import OMAReductions.R_mo_181683_R1_H2_R1

/-! Structure theorem for MathOverflow 181683. With d = r - s odd, d = 2 m + 1 and
w = 2 m (m + 1), the hypothesis reads r^2 s ∣ w (w + 1). Take a = gcd r w, b = gcd r (w + 1),
then u = gcd s (w / a^2), v = gcd s ((w + 1) / b^2). The cross divisibilities come from
(a^2 - v B) b^2 = u (v (u v + 2 d) + a^2 A) and its mirror image. -/

theorem OMA.solution : OMA.R_mo_181683_R1_H2_R1.H1 := by
  intro r s hs hsr hc _ h
  obtain ⟨d, rfl⟩ : ∃ d, r = s + d := ⟨r - s, by omega⟩
  have hd : s + d - s = d := by omega
  rw [hd]
  have hcast : ((s + d : ℕ) : ℤ) - s = d := by push_cast; ring
  rw [hcast] at h
  obtain ⟨m, e | e⟩ := Nat.even_or_odd' d
  · exfalso
    have h4 : (4 : ℤ) ∣ (d : ℤ) ^ 4 - 1 := (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans h)
    have h2 : (4 : ℤ) ∣ 4 * (4 * (m : ℤ) ^ 4) := Dvd.intro _ rfl
    have h3 := Int.dvd_sub h2 h4
    have e5 : 4 * (4 * (m : ℤ) ^ 4) - ((d : ℤ) ^ 4 - 1) = 1 := by rw [e]; push_cast; ring
    rw [e5] at h3
    omega
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * m * (m + 1) := ⟨_, rfl⟩
  have hN : (s + d) ^ 2 * s ∣ w * (w + 1) := by
    have e4 : (d : ℤ) ^ 4 - 1 = 4 * ((w : ℤ) * (w + 1)) := by rw [e, hw]; push_cast; ring
    have e5 : (4 : ℤ) * (((s + d : ℕ) : ℤ) ^ 2 * s) = 4 * ((s + d : ℕ) : ℤ) ^ 2 * s := by ring
    have h' : (4 : ℤ) * (((s + d : ℕ) : ℤ) ^ 2 * s) ∣ 4 * ((w : ℤ) * (w + 1)) := by
      rw [e5, ← e4]; exact h
    exact_mod_cast (mul_dvd_mul_iff_left (four_ne_zero : (4 : ℤ) ≠ 0)).1 h'
  have cw : Nat.Coprime w (w + 1) := by simp
  have hR2 : (s + d) ^ 2 ∣ w * (w + 1) := (Dvd.intro _ rfl).trans hN
  have hRw : s + d ∣ w * (w + 1) := (dvd_pow_self (s + d) two_ne_zero).trans hR2
  obtain ⟨a, ha⟩ : ∃ a, a = Nat.gcd (s + d) w := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Nat.gcd (s + d) (w + 1) := ⟨_, rfl⟩
  have hab : a * b = s + d := by
    rw [ha, hb, ← Nat.Coprime.gcd_mul _ cw]; exact Nat.gcd_eq_left hRw
  have haw : a ∣ w := by rw [ha]; exact Nat.gcd_dvd_right _ _
  have hbw : b ∣ w + 1 := by rw [hb]; exact Nat.gcd_dvd_right _ _
  have haR : a ∣ s + d := by rw [ha]; exact Nat.gcd_dvd_left _ _
  have hbR : b ∣ s + d := by rw [hb]; exact Nat.gcd_dvd_left _ _
  have ha2 : a ^ 2 ∣ w :=
    ((cw.coprime_dvd_left haw).pow_left 2).dvd_of_dvd_mul_right
      ((pow_dvd_pow_of_dvd haR 2).trans hR2)
  have hb2 : b ^ 2 ∣ w + 1 :=
    ((cw.symm.coprime_dvd_left hbw).pow_left 2).dvd_of_dvd_mul_left
      ((pow_dvd_pow_of_dvd hbR 2).trans hR2)
  obtain ⟨A0, hA0⟩ := ha2
  obtain ⟨B0, hB0⟩ := hb2
  have hRpos : 0 < (s + d) ^ 2 := pow_pos (by omega) 2
  have hsAB : s ∣ A0 * B0 := by
    have e6 : w * (w + 1) = (s + d) ^ 2 * (A0 * B0) := by
      calc w * (w + 1) = (a ^ 2 * A0) * (b ^ 2 * B0) := by rw [← hA0, ← hB0]
        _ = (a * b) ^ 2 * (A0 * B0) := by ring
        _ = (s + d) ^ 2 * (A0 * B0) := by rw [hab]
    rw [e6] at hN
    exact Nat.dvd_of_mul_dvd_mul_left hRpos hN
  have cAB : Nat.Coprime A0 B0 :=
    (cw.coprime_dvd_left (Dvd.intro_left _ hA0.symm)).coprime_dvd_right
      (Dvd.intro_left _ hB0.symm)
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.gcd s A0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Nat.gcd s B0 := ⟨_, rfl⟩
  have huv : u * v = s := by
    rw [hu, hv, ← Nat.Coprime.gcd_mul _ cAB]; exact Nat.gcd_eq_left hsAB
  have huA : u ∣ A0 := by rw [hu]; exact Nat.gcd_dvd_right _ _
  have hvB : v ∣ B0 := by rw [hv]; exact Nat.gcd_dvd_right _ _
  have hus : u ∣ s := by rw [hu]; exact Nat.gcd_dvd_left _ _
  have hvs : v ∣ s := by rw [hv]; exact Nat.gcd_dvd_left _ _
  obtain ⟨A, hA⟩ := huA
  obtain ⟨B, hB⟩ := hvB
  have P1 : d ^ 2 = 2 * a ^ 2 * (u * A) + 1 := by
    have e7 : a ^ 2 * (u * A) = w := by rw [← hA, ← hA0]
    rw [mul_assoc, e7, hw, e]; ring
  have P2 : d ^ 2 + 1 = 2 * b ^ 2 * (v * B) := by
    have e8 : b ^ 2 * (v * B) = w + 1 := by rw [← hB, ← hB0]
    rw [mul_assoc, e8, hw, e]; ring
  have E1n : a * b = u * v + d := by rw [huv]; exact hab
  have E1 : (a : ℤ) * b = u * v + d := by exact_mod_cast E1n
  have P1z : (d : ℤ) ^ 2 = 2 * (a : ℤ) ^ 2 * (u * A) + 1 := by exact_mod_cast P1
  have P2z : (d : ℤ) ^ 2 + 1 = 2 * (b : ℤ) ^ 2 * (v * B) := by exact_mod_cast P2
  have E2 : (d : ℤ) ^ 2 = (a : ℤ) ^ 2 * (u * A) + (b : ℤ) ^ 2 * (v * B) := by linarith
  have cub : IsCoprime (u : ℤ) ((b : ℤ) ^ 2) := by
    have c1 : Nat.Coprime u b :=
      Nat.Coprime.coprime_dvd_left hus (Nat.Coprime.coprime_dvd_right hbR hc.symm)
    exact (Nat.isCoprime_iff_coprime.mpr c1).pow_right
  have cva : IsCoprime (v : ℤ) ((a : ℤ) ^ 2) := by
    have c2 : Nat.Coprime v a :=
      Nat.Coprime.coprime_dvd_left hvs (Nat.Coprime.coprime_dvd_right haR hc.symm)
    exact (Nat.isCoprime_iff_coprime.mpr c2).pow_right
  have D1 : (u : ℤ) ∣ (a : ℤ) ^ 2 - v * B := by
    refine cub.dvd_of_dvd_mul_right ?_
    refine ⟨(v : ℤ) * (u * v + 2 * d) + (a : ℤ) ^ 2 * A, ?_⟩
    linear_combination ((a : ℤ) * b + u * v + d) * E1 + E2
  have D2 : (v : ℤ) ∣ (b : ℤ) ^ 2 - u * A := by
    refine cva.dvd_of_dvd_mul_right ?_
    refine ⟨(u : ℤ) * (u * v + 2 * d) + (b : ℤ) ^ 2 * B, ?_⟩
    linear_combination ((a : ℤ) * b + u * v + d) * E1 + E2
  exact ⟨a, b, u, v, A, B, hab.symm, huv.symm, P1, P2, D1, D2⟩
