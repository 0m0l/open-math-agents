import OMAReductions.R_mo_262802_R2_H3_R1

-- The gap argument in R2.H3.R1, using the common valuation theorem of R2.
private lemma powerGap {X Z g d : ℕ} (hd : 0 < d) (h : X < Z)
    (hx : g ∣ X) (hz : g ∣ Z) :
    X ^ d + g * Z ^ (d - 1) ≤ Z ^ d := by
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hz hx)
  have a : X + g ≤ Z := by omega
  have b := Nat.pow_le_pow_left h.le (d-1)
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hd, pow_succ']
  calc
    _ ≤ X * Z^(d-1) + g * Z^(d-1) := Nat.add_le_add_right (Nat.mul_le_mul_left X b) _
    _ = (X+g) * Z^(d-1) := (add_mul _ _ _).symm
    _ ≤ Z * Z^(d-1) := Nat.mul_le_mul_right _ a
    _ = Z^d := by rw [← pow_succ', Nat.sub_add_cancel hd]

theorem OMA.solution : OMA.R_mo_262802_R2_H3_R1.H1 := by
  intro x z b c hx xz hb bc nc eq
  have hz := hx.trans xz
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd x z ≠ 1 from nc)
  let : Fact p.Prime := ⟨hp⟩
  have px := dvd_trans hg (Nat.gcd_dvd_left x z)
  have pz := dvd_trans hg (Nat.gcd_dvd_right x z)
  obtain ⟨same,ratio⟩ := OMA.R_mo_262802_R2.common_valuation hx hz hb bc px pz eq
  let v := padicValNat p x
  let A := p^v
  have hv : 0 < v := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero hx.ne').mp px)
  have ax : A ∣ x := (padicValNat_dvd_iff_le hx.ne').mpr le_rfl
  have az : A ∣ z := (padicValNat_dvd_iff_le hz.ne').mpr same.le
  have bd : b ∣ (c-b)*v := by
    rw [Nat.sub_mul]
    exact Nat.dvd_sub ⟨_,ratio.symm⟩ (dvd_mul_right _ _)
  have amp : 2^b ≤ A^(c-b) := by
    have ha := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt bc) hv) bd
    rw [show A = p^v from rfl, ← pow_mul, mul_comm v]
    exact (Nat.pow_le_pow_left hp.two_le b).trans (Nat.pow_le_pow_right hp.pos ha)
  let d := Nat.gcd b c
  let q := c / d
  let r := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left c hb
  have cq : q*d=c := Nat.div_mul_cancel (Nat.gcd_dvd_right b c)
  have br : r*d=b := Nat.div_mul_cancel (Nat.gcd_dvd_left b c)
  have xd : (x^(r+q))^d=x^(b+c) := by rw [← pow_mul,add_mul,br,cq]
  have zd : (z^q)^d=z^c := by rw [← pow_mul,cq]
  have lt : x^(r+q) < z^q := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h d
    rw [xd,zd] at h'
    have : 0 < (x+z)^b := by positivity
    omega
  have dx : A^q ∣ x^(r+q) := by
    rw [pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ax q) _
  have gap := powerGap hd lt dx (pow_dvd_pow_of_dvd az q)
  have sub : q*(d-1) = c-q := by rw [Nat.mul_sub,mul_one,cq]
  rw [xd,zd,← pow_mul z q (d-1),sub] at gap
  by_contra! bad
  change q ≤ c-b at bad
  have bound : (2*z)^b ≤ A^q*z^(c-q) := by
    rw [mul_pow]
    calc
      _ ≤ A^(c-b)*z^b := Nat.mul_le_mul_right _ amp
      _ = A^q * (A^(c-b-q)*z^b) := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le bad]
      _ ≤ A^q * (z^(c-b-q)*z^b) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_dvd hz az) _))
      _ = _ := by rw [← pow_add, show c-b-q+b=c-q by omega]
  have strict := Nat.pow_lt_pow_left (show x+z < 2*z by omega) hb.ne'
  omega
