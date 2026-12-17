import OMAReductions.R_oeis_a215343_R1
open Nat

private theorem reducePow {a d k r : ℕ} (period : a^k ≡ 1 [MOD d]) :
    a^r ≡ a^(r%k) [MOD d] := by
  have h : r = k * (r/k) + r%k := (Nat.div_add_mod r k).symm
  conv_lhs => rw [h, pow_add, pow_mul]
  simpa only [one_pow, one_mul] using (period.pow (r/k)).mul_right (a^(r%k))

private theorem primePowMod {r : ℕ} (h : r.Prime) (a : ℕ) : a^r ≡ a [MOD r] := by
  let : Fact r.Prime := ⟨h⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow] using ZMod.pow_card (a : ZMod r)

private theorem psp_from_order {m e : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (hd : m ∣ 2^e - 1) (he : e ∣ m-1) : Nat.FermatPsp m 2 := by
  refine ⟨?_, hc, hm⟩
  obtain ⟨k,hk⟩ := he
  rw [Nat.ProbablePrime, hk, pow_mul]
  exact hd.trans (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2^e) 1 k)

private def geom5 (x : ℕ) := 1 + x + x^2 + x^3 + x^4

private theorem geom5Mod {a b d : ℕ} (h : a ≡ b [MOD d]) : geom5 a ≡ geom5 b [MOD d] :=
  (((Nat.ModEq.refl 1).add h).add (h.pow 2)).add (h.pow 3) |>.add (h.pow 4)

private theorem powTwoFive {r : ℕ} : 2^(10*r) = (4^r)^5 := by
  rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_mul]
  congr 1; omega

private theorem family (B : ℕ) : ∃ m > B, Nat.FermatPsp m 2 ∧
    ∃ n p : ℕ, 1 ≤ n ∧ Nat.FermatPsp p 2 ∧ m = (n+1)*p^2-n*p := by
  obtain ⟨r, hrB, hpR, hr2⟩ := Nat.forall_exists_prime_gt_and_modEq (3*B+1024)
    (q := 5) (a := 2) (by decide) (by decide)
  have r5 : r%5=2 := hr2
  have rOdd : r%2=1 := Nat.odd_iff.mp (hpR.odd_of_ne_two (by omega))
  let T := 4^r
  have tBig : 3*B+1024 < T := by
    apply hrB.trans
    exact (Nat.lt_two_pow_self (n := r)).trans_le (pow_le_pow_left' (by decide : (2:ℕ) ≤ 4) r)
  have t3 : T ≡ 1 [MOD 3] := by simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow r
  let p := (T-1)/3
  have ep : 3*p+1=T := by
    have h := Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (show 1 ≤ T by omega)).mp t3.symm)
    dsimp [p]; omega
  have pBig : B < p := by omega
  have pgt : 1 < p := by omega
  have t341 : T ≡ 16 [MOD 341] := by
    simpa [r5, T] using reducePow (r:=r) (show (4:ℕ)^5 ≡ 1 [MOD 341] by decide)
  have pgcd : Nat.Coprime (p-1) 341 := by
    have h : 3*p+1 ≡ 3*5+1 [MOD 341] := by rw [ep]; exact t341
    have h' : 3*p ≡ 3*5 [MOD 341] := Nat.ModEq.add_right_cancel' 1 h
    have hp5 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 341 3 = 1) h'
    have hp4 : p-1 ≡ 4 [MOD 341] := by
      apply Nat.ModEq.add_right_cancel' 1
      simpa only [Nat.sub_add_cancel pgt.le] using hp5
    change (p-1).gcd 341 = 1
    rw [hp4.gcd_eq]; decide
  let Q := geom5 T / 341
  have eQ : 341*Q = geom5 T := by
    have hh : geom5 T ≡ 0 [MOD 341] := (geom5Mod t341).trans (by decide)
    simpa [Q, Nat.mul_comm] using Nat.div_mul_cancel (Nat.modEq_zero_iff_dvd.mp hh)
  have qgt : 1 < Q := by
    have h : T ≤ geom5 T := by simp [geom5]; omega
    omega
  have eResid : Q ≡ 1 [MOD p-1] := by
    have hp1 : p ≡ 1 [MOD p-1] := ((Nat.modEq_iff_dvd' pgt.le).mpr dvd_rfl).symm
    have t4 : T ≡ 4 [MOD p-1] := ep ▸ (hp1.mul_left 3).add (Nat.ModEq.refl 1)
    have eh : 341*Q ≡ 341*1 [MOD p-1] := by rw [eQ]; exact geom5Mod t4
    exact Nat.ModEq.cancel_left_of_coprime pgcd eh
  let m := p*Q
  have em : 1023*m+1=T^5 := by
    have h : T^5 + geom5 T = T*geom5 T+1 := by unfold geom5; ring
    have h' : T * geom5 T = 1023*m + geom5 T := by
      calc
        T * geom5 T = (3*p+1) * geom5 T := congrArg (· * geom5 T) ep.symm
        _ = 1023*m+geom5 T := by rw [←eQ]; dsimp [m]; ring
    omega
  have mp : 1 < m := pgt.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have mB : B < m := pBig.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have m_comp : ¬ m.Prime := Nat.not_prime_mul (by omega) (by omega)
  have p_comp : ¬ p.Prime := by
    let U := 2^r
    have uBig : 2 < U := by apply lt_of_lt_of_le (b:=2^2) (by decide); exact pow_le_pow_right' (by decide) (by omega)
    have h2u : U ≡ 2 [MOD 3] := by
      simpa [rOdd,U] using reducePow (r:=r) (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide)
    have h3u : 3 ∣ U+1 := Nat.modEq_zero_iff_dvd.mp ((h2u.add (Nat.ModEq.refl 1)).trans (by decide))
    let V := (U+1)/3
    have hV : 3*V=U+1 := by simpa [V,Nat.mul_comm] using Nat.div_mul_cancel h3u
    have hT : T = U^2 := by simp only [T,U,show (4:ℕ)=2^2 by decide,←pow_mul,mul_comm]
    have ec : p = (U-1)*V := by
      have hh : 3*((U-1)*V)+1=U^2 := by
        rw [show 3*((U-1)*V)=(U-1)*(3*V) by ring,hV]
        have hh := congrArg (· * (U+1)) (Nat.sub_add_cancel (show 1 ≤ U by omega))
        rw [add_mul, one_mul] at hh
        nlinarith only [hh]
      omega
    rw [ec]; exact Nat.not_prime_mul (by omega) (by omega)
  have pow_m : 2^(10*r) = T^5 := powTwoFive
  have pow_p : 2^(2*r) = T := by simp [T,pow_mul]
  have cop_r_3 : Nat.Coprime r 3 := hpR.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have cop_r_1023 : Nat.Coprime r 1023 := hpR.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have pr : p ≡ 1 [MOD r] := by
    apply Nat.ModEq.cancel_left_of_coprime cop_r_3
    apply Nat.ModEq.add_right_cancel' 1
    rw [ep]; exact primePowMod hpR 4
  have mr : m ≡ 1 [MOD r] := by
    apply Nat.ModEq.cancel_left_of_coprime cop_r_1023
    have ht : T^5 ≡ 1024 [MOD r] := by
      rw [show T^5=1024^r by dsimp [T]; rw [←pow_mul,mul_comm,pow_mul]; norm_num]
      exact primePowMod hpR 1024
    apply Nat.ModEq.add_right_cancel' 1
    rw [em]; exact ht
  have T2 : T ≡ 0 [MOD 2] := by
    simpa only [Nat.zero_pow hpR.pos] using (show 4 ≡ 0 [MOD 2] by decide).pow r
  have pm2 : p ≡ 1 [MOD 2] := by
    have h := T2
    have hh : 3*p+1 ≡ 0 [MOD 2] := ep ▸ h
    unfold Nat.ModEq at hh ⊢; omega
  have mm2 : m ≡ 1 [MOD 2] := by
    have h : T^5 ≡ 0 [MOD 2] := T2.pow 5
    have hh : 1023*m+1 ≡ 0 [MOD 2] := em ▸ h
    unfold Nat.ModEq at hh ⊢; omega
  have mm5 : m ≡ 1 [MOD 5] := by
    have t4 : T ≡ 4 [MOD 5] := by
      simpa [T,rOdd] using reducePow (r:=r) (show (4:ℕ)^2 ≡ 1 [MOD 5] by decide)
    have h : T^5 ≡ 1024 [MOD 5] := t4.pow 5
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5 1023 = 1)
    apply Nat.ModEq.add_right_cancel' 1
    rw [em]; exact h
  have r2 : Nat.Coprime r 2 := hpR.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have r10 : Nat.Coprime r 10 := hpR.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hp_order : 2*r ∣ p-1 := r2.symm.mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' pgt.le).mp pm2.symm) ((Nat.modEq_iff_dvd' pgt.le).mp pr.symm)
  have hm_order : 10*r ∣ m-1 := r10.symm.mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' mp.le).mp mm2.symm) ((Nat.modEq_iff_dvd' mp.le).mp mm5.symm))
    ((Nat.modEq_iff_dvd' mp.le).mp mr.symm)
  have ptest : Nat.FermatPsp p 2 := psp_from_order pgt p_comp (by rw [pow_p, ← ep]; exact ⟨3, by omega⟩) hp_order
  have mtest : Nat.FermatPsp m 2 := psp_from_order mp m_comp (by rw [pow_m, ← em]; exact ⟨1023, by omega⟩) hm_order
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' qgt.le).mp eResid.symm
  have k2 : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at hk; omega
    · simp at hk
      have hQ : Q = p := by omega
      have ht : 341*Q ≥ T^2 := by rw [eQ]; unfold geom5; omega
      rw [hQ] at ht
      nlinarith [Nat.zero_le ((T-341)^2), Nat.sub_add_cancel (show 341 ≤ T by omega)]
  refine ⟨m, mB, mtest, k-1, p, by omega, ptest, ?_⟩
  have hQ : Q = 1+(p-1)*k := by omega
  have hk' : k-1+1=k := Nat.sub_add_cancel (by omega)
  have hp' : p-1+1=p := Nat.sub_add_cancel pgt.le
  rw [hk']
  have he : m + (k-1)*p = k*p^2 := by
    dsimp [m]
    rw [hQ, mul_add, mul_one]
    have hpp := congrArg (fun x : ℕ => p*k*x) hp'
    have hkk := congrArg (fun x : ℕ => p*x) hk'
    nlinarith only [hpp, hkk]
  omega

theorem OMA.solution : OMA.R_oeis_a215343_R1.H1 := by
  refine Set.infinite_iff_exists_gt.mpr (fun B => ?_)
  obtain ⟨m, hm, hp, hn⟩ := family B
  exact ⟨m, ⟨hp, hn⟩, hm⟩
