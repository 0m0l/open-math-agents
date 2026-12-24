import OMAReductions.R_mo_146589_R2

/-!
# A bounded quotient test at an odd prime of odd multiplicity

Write n = m * p^e with p coprime to m. Set A = m * φ(m), c = p-1,
S = σ(p^e), U = p^(e+1). A putative solution gives

    A*c*U^2 ≡ 2*p^3   modulo σ(m)*S.

Since U = 1 + S*c, the cube case is impossible and for e ≥ 5 there
is a positive integer t with A*c = 2*p^3 + S*t. Cancel the factor
S in the original congruence *before* reducing modulo σ(m). This
gives σ(m) ∣ t + A*c^2*(U+1), and hence the exponent-free test

    (t + A*c^2)^2 ≡ 2*A*p^3*c^3   modulo t*σ(m).

In addition t is prescribed modulo p^3 and (e+1)*t ≡ -2 modulo c.
These restrictions bound p^e by 2*A*(e+1), or even A if p divides
φ(m). For fixed m this leaves a finite search with at most one
quotient per pair (p,e). The two remaining nonexistence assertions
are open. The argument concerns H2 of @RobVanProd's reduction.

Source: https://mathoverflow.net/questions/146589
-/

namespace OMA.R_mo_146589_R2_H2_R2
open ArithmeticFunction Finset

theorem geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    1 + sigma 1 (p^e)*(p-1) = p^(e+1) := by
  rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le]
  have := Nat.one_le_pow (e+1) p hp.pos
  omega

theorem lower {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p^e ≤ sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ]
  omega

theorem scaled {m p e : ℕ} (hp : p.Prime) (hc : m.Coprime p) (he : 0 < e)
    (test : (m*p^e)*(m*p^e).totient ≡ 2 [MOD sigma 1 (m*p^e)]) :
    m*m.totient*(p-1)*(p^(e+1))^2 ≡ 2*p^3 [MOD sigma 1 m * sigma 1 (p^e)] := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e),
    Nat.totient_mul (hc.pow_right e), Nat.totient_prime_pow hp he] at test
  have H := test.mul_right (p^3)
  have h : e+(e-1)+3 = (e+1)*2 := by omega
  rw [show m*p^e*(m.totient*(p^(e-1)*(p-1)))*p^3 =
      m*m.totient*(p-1)*(p^e*p^(e-1)*p^3) by ring, ← pow_add, ← pow_add, h, pow_mul] at H
  exact H

theorem contract {m p e : ℕ} (hp : p.Prime) (hc : m.Coprime p) (he : 0 < e)
    (test : (m*p^e)*(m*p^e).totient ≡ 2 [MOD sigma 1 (m*p^e)]) :
    m*m.totient*(p-1) ≡ 2*p^3 [MOD sigma 1 (p^e)] := by
  have h : 1 ≡ p^(e+1) [MOD sigma 1 (p^e)] := by
    rw [← geom_eq hp e, add_comm]
    exact Nat.ModEq.modulus_mul_add.symm
  simpa only [one_pow,mul_one] using ((h.pow 2).mul_left
    (m*m.totient*(p-1))).trans ((scaled hp hc he test).of_mul_left _)

theorem even_or_one (m : ℕ) : Even (m*m.totient) ∨ m*m.totient = 1 := by
  by_cases h : 2 < m
  · exact Or.inl ((Nat.totient_even h).mul_left _)
  interval_cases m <;> decide

theorem no_zero {A p : ℕ} (hp : 3 ≤ p) (hA : Even A ∨ A = 1) :
    A*(p-1) ≠ 2*p^3 := by
  intro h
  have hs : (2*p^3) ≡ 2 [MOD p-1] := by
    simpa using ((Nat.modEq_sub (show 1 ≤ p by omega)).pow 3).mul_left 2
  rw [←h] at hs
  have hd : p-1 ∣ 2 := (hs.dvd_iff dvd_rfl).mp (dvd_mul_left _ _)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hp3 : p = 3 := by omega
  subst p
  rw [Nat.even_iff] at hA
  omega

theorem quotient {m p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hc : m.Coprime p)
    (he : 4 ≤ e) (test : (m*p^e)*(m*p^e).totient ≡ 2 [MOD sigma 1 (m*p^e)]) :
    ∃ t : ℕ, 0 < t ∧ m*m.totient*(p-1) = 2*p^3 + sigma 1 (p^e)*t := by
  have h : 2*p^3 < sigma 1 (p^e) := by
    apply lt_of_lt_of_le _ (lower hp e)
    calc
      _ < p*p^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = p^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp.pos he
  have hm := contract hp hc (by omega) test
  have hne := no_zero hp3 (even_or_one m)
  have hgt : 2*p^3 < m*m.totient*(p-1) := by
    by_contra! hle
    exact hne (hm.eq_of_lt_of_lt (hle.trans_lt h) h)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hgt.le).mp hm.symm
  refine ⟨t,?_,by omega⟩
  by_contra! hle
  rw [show t = 0 by omega, mul_zero] at ht
  omega

/-- Dividing before reducing modulo the cofactor avoids any assumption
that the two divisor sums are relatively prime. -/
theorem shrink {A c S U L t N : ℕ}
    (hs : 0 < S) (hg : 1+S*c = U)
    (ha : A*c = 2*L+S*t)
    (ht : A*c*U^2 ≡ 2*L [MOD N*S]) :
    N ∣ t + A*c^2*(U+1) := by
  have eq : A*c*U^2 = 2*L + (t + A*c^2*(U+1))*S := by
    calc
      _ = A*c + A*c*(S*c)*(U+1) := by rw [←hg]; ring
      _ = 2*L+S*t + A*c*(S*c)*(U+1) := by rw [←ha]
      _ = _ := by ring
  rw [eq] at ht
  have hd := (Nat.modEq_iff_dvd' (by omega : 2*L ≤ 2*L+(t + A*c^2*(U+1))*S)).mp ht.symm
  rw [Nat.add_sub_cancel_left] at hd
  exact Nat.dvd_of_mul_dvd_mul_right hs hd

theorem square_test {A c S U L t N : ℕ}
    (hs : 0 < S) (hg : 1+S*c = U)
    (ha : A*c = 2*L+S*t)
    (ht : A*c*U^2 ≡ 2*L [MOD N*S]) :
    (t+A*c^2)^2 ≡ 2*A*L*c^3 [MOD t*N] := by
  obtain ⟨k,hk⟩ := shrink hs hg ha ht
  have eq : (t+A*c^2)^2 = 2*A*L*c^3 + t*N*k := by
    rw [mul_assoc t N k, ←hk, ←hg]
    linear_combination (norm := ring) A*c^3 * ha
  rw [eq, add_comm]
  exact Nat.ModEq.modulus_mul_add

theorem congruent {A p e t : ℕ} (hp : p.Prime)
    (ha : A*(p-1) = 2*p^3 + sigma 1 (p^e)*t) :
    p-1 ∣ 2 + (e+1)*t := by
  have h := Nat.modEq_sub hp.one_le
  have hs : sigma 1 (p^e) ≡ e+1 [MOD p-1] := by
    rw [sigma_one_apply_prime_pow hp]
    simpa using (Nat.ModEq.sum (s := range (e+1)) (fun i _ => h.pow i))
  have he := ((h.pow 3).mul_left 2).add (hs.mul_right t)
  rw [← ha, one_pow, mul_one] at he
  exact (he.dvd_iff dvd_rfl).mp (dvd_mul_left _ _)

theorem p_test {A p e t : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (ha : A*(p-1) = 2*p^3 + sigma 1 (p^e)*t) :
    p ∣ A ↔ p ∣ t := by
  have hu : p ∣ p^(e+1) := dvd_pow_self p (by omega)
  have h3 : p ∣ 2*p^3 := dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) _
  have hns : ¬ p ∣ sigma 1 (p^e) := by
    intro h
    rw [← geom_eq hp e] at hu
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h _)).mpr hu)
  have hnp : ¬ p ∣ p-1 := by
    intro h
    have := hp.two_le
    have := Nat.le_of_dvd (by omega : 0 < p-1) h
    omega
  calc
    _ ↔ p ∣ A*(p-1) := by simp [hp.dvd_mul, hnp]
    _ ↔ p ∣ t := by rw [ha, ← Nat.dvd_add_iff_right h3]; simp [hp.dvd_mul,hns]

theorem exclude_cube {m p : ℕ} (hp : p.Prime) (ho : Odd p) (hc : m.Coprime p)
    (test : (m*p^3)*(m*p^3).totient ≡ 2 [MOD sigma 1 (m*p^3)]) : False := by
  have h := contract hp hc (by decide : 0 < 3) test
  have hs : sigma 1 (p^3) = 1+p+p^2+p^3 := by
    rw [sigma_one_apply_prime_pow hp]
    norm_num [sum_range_succ]
  have hp3 : 3 ≤ p := by obtain ⟨x,hx⟩ := ho; have := hp.two_le; omega
  rcases even_or_one m with hA | hA
  · have he : 2 ∣ p-1 := by obtain ⟨x,hx⟩ := ho; exact ⟨x,by omega⟩
    have hs4 : 4 ∣ sigma 1 (p^3) := by
      rw [hs,show 1+p+p^2+p^3=(p+1)*(p^2+1) by ring]
      have h1 : 2 ∣ p+1 := by obtain ⟨x,hx⟩ := ho; exact ⟨x+1,by omega⟩
      have h2 : 2 ∣ p^2+1 := by
        obtain ⟨x,hx⟩ := (show Odd (p^2) from ho.pow)
        exact ⟨x+1,by omega⟩
      exact Nat.mul_dvd_mul h1 h2
    have hd : 4 ∣ 2*p^3 := (h.dvd_iff hs4).mp (Nat.mul_dvd_mul (even_iff_two_dvd.mp hA) he)
    obtain ⟨x,hx⟩ := (show Odd (p^3) from ho.pow)
    omega
  rw [hA,one_mul,hs] at h
  have h1 : p-1+(1+p+p^2+p^3) < 2*p^3 := by
    have : p^2+2*p < p^3 := by nlinarith [Nat.mul_le_mul_left (p^2) hp3]
    omega
  have h2 : 2*p^3 < p-1+2*(1+p+p^2+p^3) := by omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show p-1 ≤ 2*p^3 by omega)).mp h
  by_cases hle : j ≤ 1
  · have := Nat.mul_le_mul_left (1+p+p^2+p^3) hle
    omega
  have := Nat.mul_le_mul_left (1+p+p^2+p^3) (show 2 ≤ j by omega)
  omega

/-- The quotient forces a bound linear in the exponent, with no
power of the prime on the right side. -/
theorem height {A p e t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t)
    (ha : A*(p-1) = 2*p^3 + sigma 1 (p^e)*t) :
    p^e < 2*A*(e+1) := by
  have hc := congruent hp ha
  have hd := Nat.le_of_dvd (show 0 < 2+(e+1)*t by omega) hc
  have he : p-1 ≤ 2*((e+1)*t) := by
    have h0 : 1 ≤ (e+1)*t := Nat.mul_pos (by omega) ht
    by_cases h : (e+1)*t=1
    · rw [h] at hc
      have hp4 : p ≠ 4 := by intro heq; subst p; revert hp; decide
      omega
    omega
  have hs : p^e*t < A*(p-1) := by
    have := Nat.mul_le_mul_right t (lower hp e)
    have : 0 < p^3 := Nat.pow_pos hp.pos
    omega
  apply lt_of_mul_lt_mul_right (a := p-1)
  calc
    p^e*(p-1) ≤ p^e*(2*((e+1)*t)) := Nat.mul_le_mul_left _ he
    _ = p^e*t*(2*(e+1)) := by ring
    _ < A*(p-1)*(2*(e+1)) := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = 2*A*(e+1)*(p-1) := by ring
  exact Nat.zero_le _

theorem tail {A p e t : ℕ} (hp : p.Prime) (he : 3 ≤ e)
    (ha : A*(p-1) = 2*p^3 + sigma 1 (p^e)*t) :
    p^3 ∣ t+A*(p-1)^2 := by
  rw [show t+A*(p-1)^2 = t+(A*(p-1))*(p-1) by ring, ha,
    show t+(2*p^3 + sigma 1 (p^e)*t)*(p-1) =
      t*(1+sigma 1 (p^e)*(p-1)) + 2*(p-1)*p^3 by ring, geom_eq hp e]
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _) (dvd_mul_left _ _)

/-- When p divides the totient of m, the search for the distinguished prime power
stops strictly below the cofactor times its totient. -/
def H1 : Prop :=
  ∀ m p e t : ℕ, 0 < m → (∃ b s : ℕ, (b=1 ∨ b=2) ∧ m=b*s^2) →
    p.Prime → Odd p → m.Coprime p → Odd e → 5 ≤ e →
    let A := m*m.totient
    p ∣ m.totient → 0 < t → p ∣ t → p^e < A →
    p-1 ∣ 2+(e+1)*t → p^3 ∣ t+A*(p-1)^2 →
    A*(p-1) = 2*p^3 + sigma 1 (p^e)*t →
    ¬ ((t+A*(p-1)^2)^2 ≡ 2*A*p^3*(p-1)^3 [MOD t*sigma 1 m])

/-- When p does not divide that totient, the exponent enters only the size and quotient tests. -/
def H2 : Prop :=
  ∀ m p e t : ℕ, 0 < m → (∃ b s : ℕ, (b=1 ∨ b=2) ∧ m=b*s^2) →
    p.Prime → Odd p → m.Coprime p → Odd e → 5 ≤ e →
    let A := m*m.totient
    ¬ p ∣ m.totient → 0 < t → ¬ p ∣ t → p^e < 2*A*(e+1) →
    p-1 ∣ 2+(e+1)*t → p^3 ∣ t+A*(p-1)^2 →
    A*(p-1) = 2*p^3 + sigma 1 (p^e)*t →
    ¬ ((t+A*(p-1)^2)^2 ≡ 2*A*p^3*(p-1)^3 [MOD t*sigma 1 m])

theorem main : H1 → H2 → OMA.R_mo_146589_R2.H2 := by
  intro h₁ h₂ r b p hr hb hp ho hpr hn test
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := ho; have := hp.two_le; omega
  have hr0 : r ≠ 0 := by omega
  let f := r.factorization p
  let s := r / p^f
  have hf : 1 ≤ f := (hp.dvd_iff_one_le_factorization hr0).mp hpr
  have hsf : p^f*s = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
  let m := b*s^2
  let e := 2*f+1
  have ho' : Odd e := ⟨f,rfl⟩
  have he : 3 ≤ e := by dsimp [e]; omega
  have hc : m.Coprime p := by
    have hb' : b.Coprime p := by
      rcases hb with rfl | rfl
      · simp
      · exact (Nat.coprime_two_left.mpr ho)
    exact hb'.mul_left ((Nat.coprime_ordCompl hp hr0).symm.pow_left 2)
  have hm : ∃ b s : ℕ, (b=1 ∨ b=2) ∧ m=b*s^2 := ⟨b,s,hb,rfl⟩
  have eq : b*r^2*p = m*p^e := by
    change b*r^2*p = b*s^2*p^(2*f+1)
    rw [pow_succ p (2*f), pow_mul' p 2 f, ←hsf]
    ring
  rw [eq] at test hn
  have hm0 : 0 < m := by by_contra! h; rw [show m=0 by omega, zero_mul] at hn; omega
  have he5 : 5 ≤ e := by
    by_contra! h
    have he3 : e = 3 := by dsimp [e] at *; omega
    rw [he3] at test
    exact exclude_cube hp ho hc test
  obtain ⟨t,ht,ha⟩ := quotient hp hp3 hc (by omega) test
  have hq := congruent hp ha
  have hs : 0 < sigma 1 (p^e) := lt_of_lt_of_le (Nat.pow_pos hp.pos) (lower hp e)
  have hsq := square_test hs (geom_eq hp e) ha (scaled hp hc (by omega) test)
  have htail := tail hp he ha
  have hp' : p ∣ m.totient ↔ p ∣ t := by
    have hnmp : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hc.symm
    simpa only [hp.dvd_mul, hnmp, false_or] using p_test hp (by omega) ha
  by_cases h : p ∣ m.totient
  · have hpt := hp'.mp h
    have hgt : p^e < m*m.totient := by
      have hle := Nat.mul_le_mul (lower hp e) (Nat.le_of_dvd ht hpt)
      have hp' : 0 < p^3 := Nat.pow_pos hp.pos
      have hle' := Nat.mul_le_mul_left (p^e) (Nat.sub_le p 1)
      exact lt_of_mul_lt_mul_right (a := p-1) (by omega) (by omega)
    exact h₁ m p e t hm0 hm hp ho hc ho' he5 h ht hpt hgt hq htail ha hsq
  exact h₂ m p e t hm0 hm hp ho hc ho' he5 h ht (mt hp'.mpr h)
    (height hp hp3 ht ha) hq htail ha hsq

end OMA.R_mo_146589_R2_H2_R2
