import OMAReductions.R_ABC_abc_R1_H2_R2_H3_R1

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R2_H3_R1.H1 := by
  intro u v _hu huv hcop
  dsimp only
  have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv.le 2
  have h1 : Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2) ∣ 2 * u * v := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2) ∣ v ^ 2 - u ^ 2 := Nat.gcd_dvd_right _ _
  generalize Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2) = g at h1 h2 ⊢
  have cu : Nat.Coprime g u := by
    have da : Nat.gcd g u ∣ v ^ 2 - u ^ 2 := (Nat.gcd_dvd_left g u).trans h2
    have db : Nat.gcd g u ∣ u ^ 2 := (Nat.gcd_dvd_right g u).trans (Dvd.intro_left _ (pow_two u).symm)
    have dv : Nat.gcd g u ∣ v ^ 2 := by
      have := Nat.dvd_add da db
      rwa [Nat.sub_add_cancel hle] at this
    have hc : Nat.Coprime u (v ^ 2) := hcop.pow_right 2
    have := Nat.dvd_gcd (Nat.gcd_dvd_right g u) dv
    rw [hc] at this
    exact Nat.dvd_one.mp this
  have cv : Nat.Coprime g v := by
    have da : Nat.gcd g v ∣ v ^ 2 - u ^ 2 := (Nat.gcd_dvd_left g v).trans h2
    have db : Nat.gcd g v ∣ v ^ 2 := (Nat.gcd_dvd_right g v).trans (Dvd.intro_left _ (pow_two v).symm)
    have du : Nat.gcd g v ∣ u ^ 2 := by
      have := Nat.dvd_sub db da
      rwa [Nat.sub_sub_self hle] at this
    have hc : Nat.Coprime (u ^ 2) v := hcop.pow_left 2
    have := Nat.dvd_gcd du (Nat.gcd_dvd_right g v)
    rw [hc] at this
    exact Nat.dvd_one.mp this
  have g2 : g ∣ 2 := by
    have huv' : g ∣ 2 * (u * v) := by rwa [← mul_assoc]
    exact (Nat.Coprime.mul_right cu cv).dvd_of_dvd_mul_right huv'
  refine ⟨g2, ?_⟩
  have e : v ^ 2 + u ^ 2 = (v ^ 2 - u ^ 2) + 2 * u ^ 2 := by omega
  rw [e]
  exact Nat.dvd_add h2 (Dvd.dvd.mul_right g2 _)
