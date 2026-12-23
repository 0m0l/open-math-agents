import OMAReductions.R_oeis_a373560_R2

-- Credit: @RoaringRagnar
namespace RunFive

/-- Lift an inverse square root of two, controlling the next digit too. -/
lemma exact_lift (p : ℕ) (hp : p.Prime) (hg : 5 < p)
    (hs : p % 8 = 1 ∨ p % 8 = 7) :
    ∃ y a : ℕ, 2 * y^2 = 1 + p^2 * a ∧ ¬ p ∣ a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨w, hw⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr hs
  let x := (w⁻¹).val
  have hx : 1 ≡ 2 * x^2 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [x, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [inv_pow, pow_two, ← hw, mul_inv_cancel₀ two]
  have xpos : 0 < x := by
    by_contra! h
    have z : x = 0 := by omega
    rw [z, zero_pow (by decide : 2 ≠ 0), mul_zero] at hx
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hx)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add (by nlinarith : 1 ≤ 2*x^2)).mp hx
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  let y := x * (1+j*(p*k))
  let a := k + (2*j+j^2)*k^2 + p*j^2*k^3
  have h : 2*y^2 = 1 + p^2*a := by
    unfold y a
    rw [mul_pow, ← mul_assoc, hk, hj]
    ring
  by_cases ha : p ∣ a
  · have hy : ¬ p ∣ y := by
      intro hd
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left
        (dvd_pow_self p (by decide : 2 ≠ 0)) a)).mpr
        (h ▸ (dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) 2 : p ∣ 2*y^2)))
    refine ⟨y+p^2, a+4*y+2*p^2, ?_, ?_⟩
    · nlinarith only [h]
    · intro hd
      have hd' : p ∣ 4*y := (Nat.dvd_add_iff_right ha).mpr
        ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0)) 2)).mpr hd)
      exact hy ((hp.dvd_mul.mp hd').resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  · exact ⟨y,a,h,ha⟩

/-- For an auxiliary prime above five, the residues of 2t² are 1 at p
and 2 at all other primes. Thus the last three numerators are units. -/
lemma large_units {r t b c d : ℕ} (hg : 5 < r)
    (hb : 2*t^2+1 = 9*b) (hc : t^2+1 = 2*c) (hd : 2*t^2+3 = 25*d)
    (z : ℕ) (hz : 1 ≤ z) (hu : z ≤ 2) (ht : 2*t^2 ≡ z [MOD r]) :
    (¬ r ∣ t) ∧ (¬ r ∣ b) ∧ (¬ r ∣ c) ∧ (¬ r ∣ d) := by
  have hn (i : ℕ) (hi : i ≤ 3) : ¬ r ∣ 2*t^2+i := by
    rw [(ht.add_right i).dvd_iff (dvd_refl _)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact hn 0 (by decide) (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) 2)
  · exact hn 1 (by decide) (hb.symm ▸ (dvd_mul_of_dvd_right h 9 : r ∣ 9*b))
  · have hh : 2*t^2+2 = 4*c := by omega
    exact hn 2 (by decide) (hh.symm ▸ (dvd_mul_of_dvd_right h 4 : r ∣ 4*c))
  · exact hn 3 (by decide) (hd.symm ▸ (dvd_mul_of_dvd_right h 25 : r ∣ 25*d))

lemma regular {p : ℕ} (hp : p.Prime) (hg : 5 < p) : p.Coprime 13500 := by
  rw [hp.coprime_iff_not_dvd, show (13500 : ℕ) = 2^2*3^3*5^3 by decide,
    hp.dvd_mul, hp.dvd_mul]
  have h (k : ℕ) (hk : 0 < k) (hle : k ≤ 5) : ¬ p ∣ k :=
    Nat.not_dvd_of_pos_of_lt hk (by omega)
  rintro ((h2 | h3) | h5)
  · exact h 2 (by decide) (by decide) (hp.dvd_of_dvd_pow h2)
  · exact h 3 (by decide) (by decide) (hp.dvd_of_dvd_pow h3)
  · exact h 5 (by decide) (by decide) (hp.dvd_of_dvd_pow h5)

-- 13500 = 4 · 27 · 125. One fixed residue certifies all three small primes.
lemma small_units {r t a b c d e : ℕ} (hr : r.Prime) (hle : r ≤ 5)
    (ht : t ≡ 6131 [MOD 13500]) (ha : 2*t^2 = 1+e*a)
    (hb : 2*t^2+1 = 9*b) (hc : t^2+1 = 2*c) (hd : 2*t^2+3 = 25*d) :
    ¬ r ∣ t*a*b*c*d := by
  have htt := ht.pow 2
  have h0 : t ≡ 11 [MOD 30] :=
    (ht.of_dvd (by decide : 30 ∣ 13500)).trans (by decide)
  have he := (htt.mul_left 2)
  have h1 : e*a ≡ 1 [MOD 30] := by
    apply Nat.ModEq.add_left_cancel' 1
    rw [← ha]
    exact (he.of_dvd (by decide : 30 ∣ 13500)).trans (by decide)
  have h2 : b ≡ 7 [MOD 30] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 9 ≠ 0)
    rw [← hb]
    exact ((he.add_right 1).of_dvd (by decide : 9*30 ∣ 13500)).trans (by decide)
  have h3 : c ≡ 1 [MOD 30] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    rw [← hc]
    exact ((htt.add_right 1).of_dvd (by decide : 2*30 ∣ 13500)).trans (by decide)
  have h4 : d ≡ 23 [MOD 30] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 25 ≠ 0)
    rw [← hd]
    exact ((he.add_right 3).of_dvd (by decide : 25*30 ∣ 13500)).trans (by decide)
  have hh := (((h0.mul h1).mul h2).mul h3).mul h4
  have hr' : r ∣ 30 := by
    interval_cases r <;> first | decide | norm_num at hr
  intro hdv
  have bad := (hh.dvd_iff hr').mp (by
    rw [show t*(e*a)*b*c*d = e*(t*a*b*c*d) by ring]
    exact dvd_mul_of_dvd_right hdv e)
  interval_cases r <;> norm_num at hr <;> norm_num at bad

lemma pick {p : ℕ} (hp : p.Prime) (A r : ℕ) (hr : r.Prime) :
    ∃ t : ℕ, t ≡ A [MOD 13500*p^3] ∧ (5 < r → r ≠ p → t ≡ 1 [MOD r]) := by
  by_cases h : 5 < r ∧ r ≠ p
  · have co : r.Coprime (13500*p^3) :=
      (regular hr h.1).mul_right (((Nat.coprime_primes hr hp).mpr h.2).pow_right 3)
    obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder co 1 A
    exact ⟨t,ht',fun _ _ => ht⟩
  · exact ⟨A,.rfl,fun x y => (h ⟨x,y⟩).elim⟩

end RunFive

open RunFive

theorem OMA.solution : OMA.R_oeis_a373560_R2.H1 := by
  intro p hp h8
  have hg : 5 < p := by have := hp.two_le; omega
  obtain ⟨y,u,hy,hu⟩ := exact_lift p hp hg h8
  obtain ⟨A,hAy,hAs⟩ := Nat.chineseRemainder ((regular hp hg).pow_left 3) y 6131
  refine ⟨A, ?_⟩
  intro r hr
  obtain ⟨t,ht,ht'⟩ := pick hp A r hr
  have hs := (ht.of_dvd (dvd_mul_right 13500 (p^3))).trans hAs
  have hy' := (ht.of_dvd (dvd_mul_left (p^3) 13500)).trans hAy
  have ht2 := (hy'.pow 2).mul_left 2
  rw [hy] at ht2
  have e : 2*t^2 ≡ 1 [MOD p^2] :=
    (ht2.of_dvd (pow_dvd_pow p (by decide : 2 ≤ 3))).trans
      (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
  have hs2 := hs.pow 2
  change t % 13500 = 6131 at hs
  change t^2 % 13500 = 5161 at hs2
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ 2*t^2)).mp e.symm
  obtain ⟨b,hb⟩ := (show 9 ∣ 2*t^2+1 by omega)
  obtain ⟨c,hc⟩ := (show 2 ∣ t^2+1 by omega)
  obtain ⟨d,hd⟩ := (show 25 ∣ 2*t^2+3 by omega)
  refine ⟨t,a,b,c,d,ht,ha,hb,hc,hd,?_⟩
  by_cases small : r ≤ 5
  · exact small_units hr small hs ha hb hc hd
  have big := Nat.lt_of_not_ge small
  by_cases same : r = p
  · subst r
    rw [ha, show p^3 = p^2*p by ring] at ht2
    have hau : a ≡ u [MOD p] := Nat.ModEq.mul_left_cancel' (pow_ne_zero 2 hp.ne_zero)
      (Nat.ModEq.add_left_cancel' 1 ht2)
    have hna := (hau.dvd_iff (dvd_refl _)).not.mpr hu
    obtain ⟨h0,h1,h2,h3⟩ := large_units big hb hc hd 1 (by decide) (by decide)
      (e.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0)))
    simp only [hp.dvd_mul, hna, h0, h1, h2, h3, or_self, not_false_eq_true]
  · have he : 2*t^2 ≡ 2 [MOD r] := by simpa using ((ht' big same).pow 2).mul_left 2
    have hna : ¬ r ∣ a := by
      intro h
      rw [ha] at he
      have h21 : 1 ≡ 2 [MOD r] := (Nat.add_modEq_left_iff.mpr
        (dvd_mul_of_dvd_right h (p^2))).symm.trans he
      exact hr.not_dvd_one (by simpa using h21.dvd')
    obtain ⟨h0,h1,h2,h3⟩ := large_units big hb hc hd 2 (by decide) (by decide) he
    simp only [hr.dvd_mul, hna, h0, h1, h2, h3, or_self, not_false_eq_true]
