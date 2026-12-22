import OMAReductions.R_mo_432432_R2

-- Reduction mo-432432.R2.H1.R1 of step mo-432432.R2.H1
-- Credit: @NotAnonymous33

namespace OMA.R_mo_432432_R2_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-432432.R1.lean#L108-L177 (via LTS Wiki)
lemma powerful_nat_eq_sq_mul_cube (n : ℕ) (hn : 0 < n)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨1, 1, by omega, by omega, squarefree_one, by ring⟩
    · set p := n.minFac with hp_def
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp2n : p ^ 2 ∣ n := hpow p hp hpn
      set m := n / p ^ 2 with hm_def
      have hnm : n = p ^ 2 * m := (Nat.mul_div_cancel' hp2n).symm
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hnm; omega
      have hm_lt : m < n := by
        have hp2_gt : 1 < p ^ 2 := by
          have := hp.two_le
          nlinarith
        nlinarith
      by_cases hpm : p ∣ m ∧ ¬ p ^ 2 ∣ m
      · set m' := m / p with hm'_def
        have hmm' : m = p * m' := (Nat.mul_div_cancel' hpm.1).symm
        have hnm' : n = p ^ 3 * m' := by rw [hnm, hmm']; ring
        have hm'_pos : 0 < m' :=
          Nat.pos_of_ne_zero fun hm'0 => by rw [hm'0, mul_zero] at hmm'; omega
        have hm'_lt : m' < n := by
          have hp3_gt : 1 < p ^ 3 := by
            have := hp.two_le
            nlinarith
          nlinarith
        have hnotpm' : ¬ p ∣ m' := by
          intro hd
          apply hpm.2
          rcases hd with ⟨t, ht⟩
          exact ⟨t, by rw [hmm', ht]; ring⟩
        have hm'_pow : ∀ q : ℕ, q.Prime → q ∣ m' → q ^ 2 ∣ m' := by
          intro q hq hqm'
          have hqp : q ≠ p := fun h => hnotpm' (h ▸ hqm')
          have hqn : q ∣ n := dvd_trans hqm' ⟨p ^ 3, by rw [hnm']; ring⟩
          have hq2n : q ^ 2 ∣ p ^ 3 * m' := by rw [← hnm']; exact hpow q hq hqn
          have hcop : Nat.Coprime (q ^ 2) (p ^ 3) :=
            ((Nat.coprime_primes hq hp).mpr hqp).pow 2 3
          exact hcop.dvd_of_dvd_mul_left hq2n
        obtain ⟨a, b, ha, hb, hbsqf, hm'_eq⟩ := ih m' hm'_lt hm'_pos hm'_pow
        have hnotpb : ¬ p ∣ b := by
          intro hpb
          apply hnotpm'
          rw [hm'_eq]
          exact dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) _
        have hcop_pb : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hnotpb
        have hsqf_pb : Squarefree (p * b) :=
          Nat.squarefree_mul_iff.mpr ⟨hcop_pb, hp.squarefree, hbsqf⟩
        refine ⟨a, p * b, ha, Nat.mul_pos hp.pos hb, hsqf_pb, ?_⟩
        rw [hnm', hm'_eq]; ring
      · have hm_pow : ∀ q : ℕ, q.Prime → q ∣ m → q ^ 2 ∣ m := by
          intro q hq hqm
          by_cases hqp : q = p
          · subst hqp
            by_contra hnot
            exact hpm ⟨hqm, hnot⟩
          · have hqn : q ∣ n := dvd_trans hqm ⟨p ^ 2, by rw [hnm]; ring⟩
            have hq2n : q ^ 2 ∣ p ^ 2 * m := by rw [← hnm]; exact hpow q hq hqn
            have hcop : Nat.Coprime (q ^ 2) (p ^ 2) :=
              ((Nat.coprime_primes hq hp).mpr hqp).pow 2 2
            exact hcop.dvd_of_dvd_mul_left hq2n
        obtain ⟨a, b, ha, hb, hbsqf, hm_eq⟩ := ih m hm_lt hm_pos hm_pow
        refine ⟨p * a, b, Nat.mul_pos hp.pos ha, hb, hbsqf, ?_⟩
        rw [hnm, hm_eq]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-432432.R1.lean#L272-L287 (via LTS Wiki)
lemma quad_eq_sq_iff (z : ℤ) (u : ℕ) (h : z ^ 2 - z + 1 = (u : ℤ) ^ 2) :
    z = 0 ∨ z = 1 := by
  by_contra hne
  push Not at hne
  by_cases hpos : 2 ≤ z
  · have hlo : (z - 1) ^ 2 < (u : ℤ) ^ 2 := by nlinarith
    have hhi : (u : ℤ) ^ 2 < z ^ 2 := by nlinarith
    have hu1 : z - 1 < (u : ℤ) := by nlinarith
    have hu2 : (u : ℤ) < z := by nlinarith
    omega
  · have hneg : z ≤ -1 := by omega
    have hlo : (-z) ^ 2 < (u : ℤ) ^ 2 := by nlinarith
    have hhi : (u : ℤ) ^ 2 < (-z + 1) ^ 2 := by nlinarith
    have hu1 : -z < (u : ℤ) := by nlinarith
    have hu2 : (u : ℤ) < -z + 1 := by nlinarith
    omega

/-- Move the possible common factor 3 into the linear factor. This
produces two coprime integers and loses no prime at the prime 3. -/
lemma separate (z : ℕ) (hz : 24 < z) :
    ∃ d M : ℕ, (d = 1 ∨ d = 3) ∧ 0 < M ∧ M*d + z = z^2+1 ∧
      z^3+1 = ((z+1)*d)*M ∧ Nat.Coprime ((z+1)*d) M := by
  by_cases h : 3 ∣ z+1
  · obtain ⟨w,hw⟩ := h
    obtain ⟨k,rfl⟩ : ∃ k, z = 3*k+2 := ⟨w-1,by omega⟩
    refine ⟨3,3*k*(k+1)+1,.inr rfl,by positivity,by ring,by ring,?_⟩
    rw [show 3*k+2+1 = 3*(k+1) by ring, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_left]
    have h3 : Nat.Coprime 3 (3*k*(k+1)+1) := by
      rw [mul_assoc, Nat.coprime_mul_left_add_right]
      simp
    have hk : Nat.Coprime (k+1) (3*k*(k+1)+1) := by
      rw [Nat.coprime_mul_right_add_right]
      simp
    exact ⟨⟨h3,hk⟩,h3⟩
  · have hc : Nat.Coprime (z+1) 3 :=
      ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h).symm
    obtain ⟨k,rfl⟩ : ∃ k, z = k+2 := ⟨z-2, by omega⟩
    refine ⟨1,(k+2+1)*k+3,.inl rfl,by positivity,by ring,by ring,?_⟩
    rw [mul_one,Nat.coprime_mul_left_add_right]
    exact hc

lemma inherit_powerful {R M : ℕ} (hc : Nat.Coprime R M)
    (h : ∀ p : ℕ, p.Prime → p ∣ R*M → p^2 ∣ R*M) :
    ∀ p : ℕ, p.Prime → p ∣ R → p^2 ∣ R := by
  intro p hp hd
  exact ((hc.coprime_dvd_left hd).pow_left 2).dvd_of_dvd_mul_right
    (h p hp (dvd_mul_of_dvd_left hd M))

/-- Strip all powers of primes whose fifth power does not exceed the
fixed bound B. The two factors have disjoint prime support. -/
lemma strip (B n : ℕ) (hn : 0 < n) :
    ∃ s w, n = s*w ∧ (∀ p : ℕ, p.Prime → p ∣ s → p^5 ≤ B) ∧
      (∀ p : ℕ, p.Prime → p ∣ w → B < p^5) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p^5 ≤ B
    · obtain ⟨p,hp,⟨k,hk⟩,hb⟩ := small
      have hpos : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk; omega
      have hlt : k < n := by nlinarith [hp.one_lt]
      obtain ⟨s,w,hs,hsmall,hlarge⟩ := ih k hlt hpos
      refine ⟨p*s,w,by rw [hk,hs,mul_assoc],?_,hlarge⟩
      intro q hq hqs
      rcases hq.dvd_mul.mp hqs with hd | hd
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
        exact hb
      · exact hsmall q hq hd
    · refine ⟨1,n,(one_mul n).symm,?_,?_⟩
      · exact fun p hp hd => (hp.ne_one (Nat.dvd_one.mp hd)).elim
      · exact fun p hp hd => lt_of_not_ge fun he => small ⟨p,hp,hd,he⟩

/-- A powerful number with only primes above the fifth-root cutoff is
either a square or a prime cube. In the square-times-cube representation,
two nontrivial pieces would already cost at least five prime factors. -/
lemma rough_shape {w B : ℕ} (hw : 0 < w) (hle : w ≤ B)
    (high : ∀ p : ℕ, p.Prime → p ∣ w → B < p^5)
    (pow : ∀ p : ℕ, p.Prime → p ∣ w → p^2 ∣ w) :
    (∃ t : ℕ, w = t^2) ∨ (∃ p : ℕ, p.Prime ∧ w = p^3) := by
  obtain ⟨u,v,hu,hv,_,he⟩ := powerful_nat_eq_sq_mul_cube w hw pow
  by_cases h1 : v = 1
  · exact .inl ⟨u,by simpa [h1] using he⟩
  have hvp := Nat.minFac_prime h1
  have hvd : v.minFac ∣ w := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.minFac_dvd v) (by decide : 3 ≠ 0)) _
  have hbig := high _ hvp hvd
  by_cases h2 : u = 1
  · have hwv : w = v^3 := by simpa [h2] using he
    refine .inr ⟨v,?_,hwv⟩
    by_contra hnp
    have hs := Nat.minFac_sq_le_self hv hnp
    have hbad : v.minFac^5 ≤ B := calc
      _ ≤ v.minFac^6 := Nat.pow_le_pow_right hvp.pos (by decide)
      _ = (v.minFac^2)^3 := by ring
      _ ≤ v^3 := Nat.pow_le_pow_left hs _
      _ = w := hwv.symm
      _ ≤ B := hle
    omega
  have hup := Nat.minFac_prime h2
  have hud : u.minFac ∣ w := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_pow (Nat.minFac_dvd u) (by decide : 2 ≠ 0)) _
  let m := min u.minFac v.minFac
  have hml : B < m^5 := by
    unfold m
    rcases min_choice u.minFac v.minFac with e | e
    · rw [e]; exact high _ hup hud
    · rw [e]; exact hbig
  have hmu : m ≤ u := (min_le_left _ _).trans (Nat.le_of_dvd hu (Nat.minFac_dvd _))
  have hmv : m ≤ v := (min_le_right _ _).trans (Nat.le_of_dvd hv (Nat.minFac_dvd _))
  have bad : m^5 ≤ B := calc
    _ = m^2*m^3 := by ring
    _ ≤ u^2*v^3 := Nat.mul_le_mul (Nat.pow_le_pow_left hmu _) (Nat.pow_le_pow_left hmv _)
    _ = w := he.symm
    _ ≤ B := hle
  omega

/-- All prime factors of the quadratic part are small. -/
def H1 : Prop :=
  ∀ z d a b M : ℕ, 24 < z → (d = 1 ∨ d = 3) →
    0 < a → 0 < b → Squarefree b → (z+1)*d = a^2*b^3 →
    M*d+z = z^2+1 → Nat.Coprime ((z+1)*d) M →
    (∀ q : ℕ, q.Prime → q ∣ M → q^5 ≤ M) →
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ ¬ q^2 ∣ M

/-- The part above the cutoff is a nontrivial square. Only primes
in the complementary small part s need be tested. -/
def H2 : Prop :=
  ∀ z d a b M : ℕ, 24 < z → (d = 1 ∨ d = 3) →
    0 < a → 0 < b → Squarefree b → (z+1)*d = a^2*b^3 →
    M*d+z = z^2+1 → Nat.Coprime ((z+1)*d) M →
    ∀ s t : ℕ, 1 < t → M = s*t^2 → (d = 3 ∨ 1 < s) →
    (∀ q : ℕ, q.Prime → q ∣ s → q^5 ≤ M) →
    (∀ q : ℕ, q.Prime → q ∣ t → M < q^5) →
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ ¬ q^2 ∣ s

/-- The part above the cutoff is a prime cube, leaving a cofactor
strictly smaller than the square of this prime. -/
def H3 : Prop :=
  ∀ z d a b M : ℕ, 24 < z → (d = 1 ∨ d = 3) →
    0 < a → 0 < b → Squarefree b → (z+1)*d = a^2*b^3 →
    M*d+z = z^2+1 → Nat.Coprime ((z+1)*d) M →
    ∀ s p : ℕ, p.Prime → M = s*p^3 → s < p^2 →
    (∀ q : ℕ, q.Prime → q ∣ s → q^5 ≤ M) →
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ ¬ q^2 ∣ s

theorem main : H1 → H2 → H3 → OMA.R_mo_432432_R2.H1 := by
  intro h₁ h₂ h₃ z hz h
  exfalso
  lift z to ℕ using by omega
  have hz' : 24 < z := by omega
  obtain ⟨d,M,hd,hm,hq,he,hcop⟩ := separate z hz'
  have hp : ∀ p : ℕ, p.Prime → p ∣ (z+1)*d*M → p^2 ∣ (z+1)*d*M := by
    rw [← he]
    intro p hpr hdv
    exact_mod_cast h p hpr (by exact_mod_cast hdv)
  have hR : 0 < (z+1)*d := by rcases hd with rfl | rfl <;> positivity
  obtain ⟨a,b,ha,hb,hsq,hab⟩ :=
    powerful_nat_eq_sq_mul_cube _ hR (inherit_powerful hcop hp)
  have hmP := inherit_powerful hcop.symm (by rw [mul_comm M]; exact hp)
  obtain ⟨s,w,hsw,small,large⟩ := strip M M hm
  have hswc : Nat.Coprime s w := Nat.coprime_of_dvd fun p hp' hps hpw =>
    (not_lt.mpr (small p hp' hps)) (large p hp' hpw)
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => by simp [e] at hsw; omega
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at hsw; omega
  have hsP := inherit_powerful hswc (by rw [← hsw]; exact hmP)
  have hwP := inherit_powerful hswc.symm (by rw [mul_comm w,← hsw]; exact hmP)
  have hle : w ≤ M := Nat.le_of_dvd hm ⟨s,by rw [hsw,mul_comm]⟩
  by_cases h1 : w = 1
  · rw [h1,mul_one] at hsw
    obtain ⟨q,hpr,hdiv,hnot⟩ := h₁ z d a b M hz' hd ha hb hsq hab hq hcop
      (by rw [hsw] at small ⊢; exact small)
    exact hnot (hmP q hpr hdiv)
  rcases rough_shape hw hle large hwP with ⟨t,ht⟩ | ⟨p,hpr,hp3⟩
  · have ht1 : 1 < t := by
      by_contra! hsmall
      interval_cases t <;> norm_num at ht <;> omega
    have extra : d = 3 ∨ 1 < s := by
      rcases hd with hd | hd
      · right
        by_contra! hn
        have he' : z^2 + 1 = t^2 + z := by
          rw [← hq,hsw,ht,hd,show s = 1 by omega,one_mul,mul_one]
        have he'' : (z:ℤ)^2+1 = (t:ℤ)^2+z := by exact_mod_cast he'
        have := quad_eq_sq_iff (z:ℤ) t (by linarith)
        omega
      · exact .inl hd
    rw [ht] at hsw
    obtain ⟨q,hpr,hdiv,hnot⟩ := h₂ z d a b M hz' hd ha hb hsq hab hq hcop
      s t ht1 hsw extra small (fun q hpr hqt =>
        large q hpr (by rw [ht]; exact dvd_pow hqt (by decide : 2 ≠ 0)))
    exact hnot (hsP q hpr hdiv)
  · rw [hp3] at hsw
    have hbig := large p hpr (by rw [hp3]; exact dvd_pow_self _ (by decide : 3 ≠ 0))
    have hlt : s < p^2 := by
      by_contra! hn
      have bad : p^5 ≤ M := calc
        _ = p^2*p^3 := by ring
        _ ≤ s*p^3 := Nat.mul_le_mul_right _ hn
        _ = M := hsw.symm
      omega
    obtain ⟨q,hq',hdiv,hnot⟩ := h₃ z d a b M hz' hd ha hb hsq hab hq hcop
      s p hpr hsw hlt small
    exact hnot (hsP q hq' hdiv)

end OMA.R_mo_432432_R2_H1_R1
