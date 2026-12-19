import OMAReductions.R_mo_304310_R1

/- Credit: @bigdegenenergy. The support lies below the invariant projection, so
   a coisometry extends by the identity on the complementary projection. -/

open OMA.S_mo_304310

theorem OMA.solution : OMA.R_mo_304310_R1.H1 := by
  intro A _ _ p x q hp hq hk hx
  have hps : star p = p := hp.1.isSelfAdjoint
  have hqs : star q = q := hq.isSelfAdjoint
  have hqq : q * q = q := hq.isIdempotentElem
  have hy : p * (x * p) = x * p := by
    simpa only [mul_assoc] using hx.symm
  have hys : star (x * p) * p = star (x * p) := by
    simpa only [star_mul, hps] using congrArg star hy
  have hqp : q * p = q := by
    have h := (hk (p - 1)).mp (by rw [mul_sub, mul_one, hys, sub_self])
    exact sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using h)
  have hpq : p * q = q := by
    simpa only [star_mul, hps, hqs] using congrArg star hqp
  let d := p - q
  have hd : IsStarProjection d := hq.sub_of_mul_eq_left hp.1 hqp
  have hds : star d = d := hd.isSelfAdjoint
  have hdd : d * d = d := hd.isIdempotentElem
  have hpd : p * d = d := by
    have hpp : p * p = p := hp.1.isIdempotentElem
    simp only [d, mul_sub, hpp, hpq]
  have hdp : d * p = d := by
    simpa only [star_mul, hds, hps] using congrArg star hpd
  have hsum : q + d = p := by
    dsimp [d]
    abel
  refine ⟨hq, ?_⟩
  intro a ha
  obtain ⟨hac, haa⟩ := ha
  have hqa : q * a = a := by
    conv_lhs => rw [← hac]
    rw [← mul_assoc, ← mul_assoc, hqq, hac]
  have haq : a * q = a := by
    conv_lhs => rw [← hac]
    rw [mul_assoc (q * a) q q, hqq, hac]
  have hpa : p * a = a :=
    calc
      p * a = p * (q * a) := by rw [hqa]
      _ = a := by rw [← mul_assoc, hpq, hqa]
  have hap : a * p = a :=
    calc
      a * p = (a * q) * p := by rw [haq]
      _ = a := by rw [mul_assoc, hqp, haq]
  have hda : d * a = 0 := by simp only [d, sub_mul, hpa, hqa, sub_self]
  have had : a * d = 0 := by simp only [d, mul_sub, hap, haq, sub_self]
  have hsad : star a * d = 0 := by
    simpa only [star_mul, hds, star_zero] using congrArg star hda
  have hdsa : d * star a = 0 := by
    simpa only [star_mul, hds, star_zero] using congrArg star had
  have hbc : p * (a + d) * p = a + d := by
    simp only [mul_add, add_mul, hpa, hap, hpd, hdp]
  have hbb : (a + d) * star (a + d) = p := by
    simp only [star_add, hds, add_mul, mul_add, haa, had, hdsa, hdd, add_zero, zero_add, hsum]
  have hb := hp.2 (a + d) ⟨hbc, hbb⟩
  have hb' : star a * a + d = p := by
    simpa only [star_add, hds, add_mul, mul_add, hsad, hda, hdd, add_zero, zero_add] using hb
  exact add_right_cancel (hb'.trans hsum.symm)
