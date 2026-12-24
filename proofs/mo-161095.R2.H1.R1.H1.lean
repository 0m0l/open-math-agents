import OMAReductions.R_mo_161095_R2_H1_R1

-- Credit: @Cameron-Lyons
/-!
# The translated factors in the Hikorski triple reduction
Source https://mathoverflow.net/questions/161095 and @Falcury's divisor test.
Take the gcds of the original entries with n. Their product is n and
each square must divide the corresponding translated entry.
-/

theorem OMA.solution : OMA.R_mo_161095_R2_H1_R1.H1 := by
  intro a b n L hn hab ha hb hprod
  let d := n.gcd a
  let e := n.gcd b
  have dn : d ∣ n := Nat.gcd_dvd_left _ _
  have en : e ∣ n := Nat.gcd_dvd_left _ _
  have cop : d.Coprime e := hab.gcd_both n n
  have div : n^2 ∣ (a+n)*(b+n) := by rw [hprod]; exact dvd_mul_left _ _
  have div' := dvd_trans (dvd_pow_self n (by decide : 2 ≠ 0)) div
  have nab : n ∣ a*b := by
    rw [show (a+n)*(b+n) = a*b + n*(a+b+n) by ring] at div'
    exact (Nat.dvd_add_left (dvd_mul_right n _)).mp div'
  have split : d*e = n := by
    unfold d e
    rw [← hab.gcd_mul, Nat.gcd_eq_left nab]
  have dclean : d.Coprime (b+n) :=
    (Nat.coprime_add_iff_left dn).mpr (hab.gcd_left n)
  have eclean : e.Coprime (a+n) :=
    (Nat.coprime_add_iff_left en).mpr (hab.symm.gcd_left n)
  have hd := (dclean.pow_left 2).dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd dn 2).trans div)
  have he := (eclean.pow_left 2).dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd en 2).trans div)
  have dp : 1 < d := by
    have hp := Nat.pos_of_dvd_of_pos dn hn
    by_contra! h
    rw [show d = 1 by omega, one_mul] at split
    rw [split] at he
    exact hb.not_ge (Nat.le_of_dvd (by omega) he)
  have ep : 1 < e := by
    have hp := Nat.pos_of_dvd_of_pos en hn
    by_contra! h
    rw [show e = 1 by omega, mul_one] at split
    rw [split] at hd
    exact ha.not_ge (Nat.le_of_dvd (by omega) hd)
  obtain ⟨U,hU⟩ := hd
  obtain ⟨V,hV⟩ := he
  refine ⟨d,e,U,V,dp,ep,cop,split,?_,hU,hV⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < n^2 by positivity)
  calc
    U*V*n^2 = U*V*(d*e)^2 := by rw [split]
    _ = (a+n)*(b+n) := by rw [hU,hV];ring
    _ = _ := hprod
