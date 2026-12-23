import OMAReductions.R_oeis_a000166_R1_H3_R1

-- Credit: @Deldor14. The signed-period identity is from A000166.signed_mod_reduce.
namespace DerangementCofactor

private theorem signed_recurrence (n : ℕ) :
    (-1 : ℤ)^n * numDerangements n = Nat.rec (motive := fun _ => ℤ) 1
      (fun (i : ℕ) (a : ℤ) => 1 - (i+1 : ℕ)*a) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [A000166.signedDerangements_succ, ih]

private theorem cofactor_test {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (hdiv : t ∣ m) :
    t ∣ (numDerangements (m-1) + numDerangements m) ↔ (t : ℤ) ∣ 1 - Nat.rec (motive := fun _ => ℤ) 1
      (fun (i : ℕ) (a : ℤ) => 1 - (i+1 : ℕ)*a) (t-1) := by
  have h0 := Nat.mod_eq_zero_of_dvd hdiv
  have hlast : (m-1)%t = t-1 := by
    obtain ⟨u,hu⟩ := hdiv
    have hu0 : 0 < u := by cases u <;> simp_all
    obtain ⟨v,hv⟩ : ∃ v, u=v+1 := ⟨u-1,by omega⟩
    rw [hu,hv,Nat.mul_succ,show t*v+t-1=t-1+t*v by omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have a := A000166.signed_mod_reduce t m
  have b := A000166.signed_mod_reduce t (m-1)
  rw [h0, A000166.signedDerangements_zero] at a
  rw [hlast, signed_recurrence (t-1)] at b
  have eq := a.sub b
  have hj : (-1 : ℤ)^m*numDerangements m - (-1 : ℤ)^(m-1)*numDerangements (m-1) =
      (-1 : ℤ)^m * (numDerangements (m-1) + numDerangements m) := by
    obtain ⟨v,rfl⟩ : ∃ v, m = v+1 := ⟨m-1, by omega⟩
    simp only [Nat.add_sub_cancel,pow_succ]
    ring
  rw [hj] at eq
  have dd : (t : ℤ) ∣ (-1 : ℤ)^m * (numDerangements (m-1) + numDerangements m) ↔ t ∣ (numDerangements (m-1) + numDerangements m) := by
    rcases Nat.even_or_odd m with h | h
    · rw [h.neg_one_pow,one_mul]
      exact_mod_cast (Iff.rfl : t ∣ numDerangements (m-1)+numDerangements m ↔ _)
    · rw [h.neg_one_pow,neg_one_mul,dvd_neg]
      exact_mod_cast (Iff.rfl : t ∣ numDerangements (m-1)+numDerangements m ↔ _)
  rw [← dd, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩

private theorem exact_factor {p w v : ℕ} (hp : p.Prime) (lo : p^v ∣ w)
    (hi : ¬ p^(v+1) ∣ w) : w.factorization p = v := by
  have nz : w ≠ 0 := by rintro rfl; exact hi (dvd_zero _)
  have hlo := (hp.pow_dvd_iff_le_factorization nz).mp lo
  have hhi := mt (hp.pow_dvd_iff_le_factorization nz).mpr hi
  omega

theorem at_three {m : ℕ} (hm : 0 < m) (h : 27 ∣ m) :
    (numDerangements (m-1) + numDerangements m).factorization 3 = 2 := by
  apply exact_factor Nat.prime_three
  · exact (cofactor_test hm (by decide : 0 < 9) ((by decide : 9 ∣ 27).trans h)).mpr (by decide)
  · exact mt (cofactor_test hm (by decide : 0 < 27) h).mp (by decide)

set_option maxRecDepth 8000 in
theorem at_eleven {m : ℕ} (hm : 0 < m) (h : 121 ∣ m) :
    (numDerangements (m-1) + numDerangements m).factorization 11 = 1 := by
  apply exact_factor (by decide : Nat.Prime 11)
  · exact (cofactor_test hm (by decide : 0 < 11) ((by decide : 11 ∣ 121).trans h)).mpr (by decide)
  · exact mt (cofactor_test hm (by decide : 0 < 121) h).mp (by decide)

private theorem force_exponent {p d c e v q k : ℕ} (dv : d.factorization p = e)
    (cv : c.factorization p = v) (hv : 0 < v) (hd : d ≠ 0) (bound : e+v < 2*k)
    (power : d*c = q^k) : e+v = k := by
  have hc : c ≠ 0 := by rintro rfl; simp at cv; omega
  have h := congrArg (fun z : ℕ => z.factorization p) power
  change (d*c).factorization p = (q^k).factorization p at h
  rw [Nat.factorization_mul hd hc,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
    smul_eq_mul,dv,cv] at h
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) ⟨_,h⟩ bound

theorem constraints {k r s b q : ℕ} (hk : k.Prime) (odd : Odd k) (hr : r < k)
    (hs : s < k) (hb : 0 < b)
    (power : (3^r*11^s) * (let m := 3^r*11^s*b^k; numDerangements (m-1) + numDerangements m) = q^k) :
    (27 ∣ 3^r*11^s*b^k → r+2=k) ∧ (121 ∣ 3^r*11^s*b^k → s+1=k) := by
  have h3 : 3 ≤ k := by have := hk.two_le; have := Nat.odd_iff.mp odd; omega
  have h11 : Nat.Prime 11 := by decide
  have f3 : (3^r*11^s).factorization 3 = r := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.prime_three.factorization_pow,h11.factorization_pow]
    simp
  have f11 : (3^r*11^s).factorization 11 = s := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.prime_three.factorization_pow,h11.factorization_pow]
    simp
  exact ⟨fun h => force_exponent f3 (at_three (by positivity) h) (by decide)
    (by positivity) (by omega) power,
    fun h => force_exponent f11 (at_eleven (by positivity) h) (by decide)
    (by positivity) (by omega) power⟩

/-- If the free kth-power factor is prime to three, exponent one in the
kernel gives valuation two for the derangement number itself. -/
theorem one_three_impossible {k s b q : ℕ} (hk : k.Prime) (odd : Odd k)
    (hb : 0 < b) (hb3 : ¬3 ∣ b)
    (power : (3^1*11^s) * (let m := 3^1*11^s*b^k; numDerangements (m-1) + numDerangements m) = q^k) : False := by
  let m := 3^1*11^s*b^k
  have hm : 0 < m := by dsimp [m]; positivity
  have n3 : ¬3 ∣ 11^s*b^k := Nat.prime_three.not_dvd_mul
    (fun h => (by decide : ¬3 ∣ 11) (Nat.prime_three.dvd_of_dvd_pow h))
    (fun h => hb3 (Nat.prime_three.dvd_of_dvd_pow h))
  have h9 : ¬9 ∣ m := by
    change ¬3*3 ∣ 3^1*11^s*b^k
    rw [pow_one, Nat.mul_assoc]
    exact fun h => n3 (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
  have h3 : 3 ∣ m := by
    change 3 ∣ 3^1*11^s*b^k
    rw [pow_one, Nat.mul_assoc]
    exact dvd_mul_right _ _
  have md := Nat.mod_eq_zero_of_dvd h3
  have md9 : m%9 ≠ 0 := fun h => h9 (Nat.dvd_of_mod_eq_zero h)
  have hrec : numDerangements (m+1) = m * (numDerangements (m-1) + numDerangements m) := by
    have eq := numDerangements_add_two (m-1)
    simpa only [show m-1+2=m+1 by omega,show m-1+1=m by omega] using eq
  have hpower : numDerangements (m+1) = (b*q)^k := by
    rw [hrec,mul_pow,← power]
    change ((3^1*11^s)*b^k)*(numDerangements (m-1) + numDerangements m) = b^k*((3^1*11^s)*(numDerangements (m-1) + numDerangements m))
    rw [mul_comm (3^1*11^s) (b^k),mul_assoc]
  have := A000166.exponent_eq_two_mod_nine (by omega) hk.one_lt hpower
  have := Nat.odd_iff.mp odd
  omega

end DerangementCofactor

namespace OMA.R_oeis_a000166_R1_H3_R1_H2_R1

open DerangementCofactor

/-- Neither exceptional prime divides the shift to the precision at which
the cofactor valuation stabilizes. The power-free kernel has at most four options. -/
def H1 : Prop := ∀ k r s b : ℕ, k.Prime → Odd k → r < k → s < k → 0 < b →
    (r=0 ∨ r=2) → s ≤ 1 → ¬ 3 ∣ b → ¬ 11 ∣ b →
    let d := 3^r*11^s
    let m := d*b^k
    10000 < m+1 →
    (k=3 → (m+1)%7 ∉ ({3,4,5} : Finset ℕ) ∧ (m+1)%13 ∉ ({3,4,10,11,12} : Finset ℕ)) →
    (k=5 → (m+1)%11 ∉ ({3,4,7,8} : Finset ℕ)) →
    ∀ q : ℕ, d * (numDerangements (m-1) + numDerangements m) ≠ q^k

/-- At high precision each affected exponent is prescribed by k. In particular
one exponent is prescribed, and the other is prescribed or in the short list. -/
def H2 : Prop := ∀ k r s b : ℕ, k.Prime → Odd k → r < k → s < k → 0 < b →
    (r+2=k ∨ s+1=k) → (r=0 ∨ r=2 ∨ r+2=k) → (s ≤ 1 ∨ s+1=k) →
    (3 ∣ b → r+2=k) → (11 ∣ b → s+1=k) →
    let d := 3^r*11^s
    let m := d*b^k
    10000 < m+1 →
    (k=3 → (m+1)%7 ∉ ({3,4,5} : Finset ℕ) ∧ (m+1)%13 ∉ ({3,4,10,11,12} : Finset ℕ)) →
    (k=5 → (m+1)%11 ∉ ({3,4,7,8} : Finset ℕ)) →
    ∀ q : ℕ, d * (numDerangements (m-1) + numDerangements m) ≠ q^k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1_H3_R1.H2 := by
  intro small large k r s b hk odd hr hs hb
  dsimp only
  intro hn hcube hfifth q heq
  have ⟨fa,fb⟩ := constraints hk odd hr hs hb heq
  have k3 : 3 ≤ k := by have := hk.two_le; have := Nat.odd_iff.mp odd; omega
  have a : 3 ≤ r → r+2=k := fun h =>
    fa (((pow_dvd_pow 3 h).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have c : 2 ≤ s → s+1=k := fun h =>
    fb (((pow_dvd_pow 11 h).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
  have pb3 : 3 ∣ b → r+2=k := fun h =>
    fa (((pow_dvd_pow_of_dvd h 3).trans (pow_dvd_pow b k3)).trans (dvd_mul_left _ _))
  have pb11 : 11 ∣ b → s+1=k := fun h =>
    fb (((pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow b (by omega))).trans (dvd_mul_left _ _))
  have one : r=1 → r+2=k := by
    rintro rfl
    by_cases h : 3 ∣ b
    · exact pb3 h
    · exact False.elim (one_three_impossible hk odd hb h heq)
  by_cases fixed : r+2=k ∨ s+1=k
  · exact large k r s b hk odd hr hs hb fixed (by omega) (by omega) pb3 pb11 hn hcube hfifth q heq
  · have not3 : ¬3 ∣ b := fun h => fixed (Or.inl (pb3 h))
    exact small k r s b hk odd hr hs hb (by omega) (by omega)
      not3 (fun h => fixed (Or.inr (pb11 h))) hn hcube hfifth q heq

end OMA.R_oeis_a000166_R1_H3_R1_H2_R1
