import OMAStatements.S_oeis_a215343
namespace OMA.R_oeis_a215343_R1

open OMA.S_oeis_a215343

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Set.Infinite {m : ℕ | Poulet m ∧ ∃ n p : ℕ, 1 ≤ n ∧ Poulet p ∧ m = (n + 1) * p ^ 2 - n * p}

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ p : ℕ, Poulet p → Set.Infinite {m : ℕ | Poulet m ∧ ∃ n : ℕ, 1 ≤ n ∧ m = (n + 1) * p ^ 2 - n * p}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215343.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a215343_R1
namespace Sol_0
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

theorem solution : OMA.R_oeis_a215343_R1.H1 := by
  refine Set.infinite_iff_exists_gt.mpr (fun B => ?_)
  obtain ⟨m, hm, hp, hn⟩ := family B
  exact ⟨m, ⟨hp, hn⟩, hm⟩
end Sol_0
namespace Sol_1
open Polynomial
private noncomputable def cv (h x : ℕ) := ((cyclotomic h ℤ).eval (x:ℤ)).natAbs
private theorem root_cv {h r : ℕ} (d : r ∣ cv h 2) : (cyclotomic h (ZMod r)).IsRoot 2 := by
  rw [IsRoot.def, ← map_cyclotomic_int, eval_map]
  rw [show (2 : ZMod r) = (Int.castRingHom (ZMod r)) (2:ℤ) by norm_num]
  rw [eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_natAbs.1
  exact_mod_cast d
private theorem cv_dvd {h : ℕ} : cv h 2 ∣ 2^h-1 := by
  have t := eval_dvd (cyclotomic.dvd_X_pow_sub_one h ℤ) (x := (2:ℤ))
  have eqn : (eval (2:ℤ) (X^h - 1 : ℤ[X])) = ((2^h-1 : ℕ):ℤ) := by
    rw [Nat.cast_sub ((show 1 ≤ 2^h by exact Nat.one_le_two_pow))]; simp
  rw [eqn] at t
  unfold cv
  norm_num only [Nat.cast_ofNat] at *
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr t
private theorem good_prime {h r : ℕ} (hh : h ≠ 0) (hp : r.Prime) (d : r ∣ cv h 2) (nd : ¬r ∣ h) : h ∣ r-1 := by
  letI : Fact r.Prime := ⟨hp⟩
  letI : NeZero (h : ZMod r) := NeZero.of_not_dvd _ nd
  have w := (isRoot_cyclotomic_iff.mp (root_cv d))
  rw [w.eq_orderOf]
  apply ZMod.orderOf_dvd_card_sub_one
  exact w.ne_zero hh
private theorem bad_prime {h r : ℕ} (hh : h ≠ 0) (hp : r.Prime) (d : r ∣ cv h 2) (bad : r ∣ h) :
    ∃ k m : ℕ, ¬r ∣ m ∧ h = r^(k+1)*m ∧ 0 < m ∧ m ∣ r-1 ∧ m ≠ 1 := by
  letI : Fact r.Prime := ⟨hp⟩
  obtain ⟨a,m,hn,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh r hp.ne_one
  cases a with
  | zero => simp_all
  | succ k =>
    have hm : 0 < m := by by_contra! hz; simp_all
    letI : NeZero (m : ZMod r) := NeZero.of_not_dvd _ hn
    have w := root_cv d
    rw [he] at w
    have v := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp w
    refine ⟨k,m,hn,he,hm, ?_, ?_⟩
    · rw [v.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one (v.ne_zero hm.ne')
    · rintro rfl
      have a : (2 : ZMod r) = 1 := by simpa using v.pow_eq_one
      have b : (1 : ZMod r) = 0 := by linear_combination a
      exact one_ne_zero b
private theorem large_cv {h r k m : ℕ} (H : 6 < h) (hr : r.Prime) (hr2 : r ≠ 2) (hm : 1 < m) (hmr : m < r) (nd : ¬r ∣ m) (eqn : h = r^(k+1)*m) : r < cv h 2 := by
  have h3 := hr.two_le
  have h3' : 3 ≤ r := by omega
  let t := r^k*m
  have ht : 1 < t := by dsimp [t]; nlinarith [Nat.one_le_pow k r hr.pos]
  have he : h = t*r := by rw [eqn]; dsimp [t]; ring
  have powlb : ∀ a : ℕ, a+1 ≤ 2^a := by intro a; induction a with | zero => decide | succ a ih => rw [pow_succ]; omega
  by_cases rt : r ∣ t
  · have eq := congrArg (fun P : ℤ[X] => (P.eval 2).natAbs) (cyclotomic_expand_eq_cyclotomic hr rt ℤ)
    have e : cv h 2 = cv t (2^r) := by simpa [he,cv,expand_eval] using eq.symm
    rw [e]; have lb := sub_one_lt_natAbs_cyclotomic_eval ht (q := 2^r) (by have := powlb r; omega); exact lt_of_le_of_lt (by have := powlb r; omega) lb
  · have hk : k = 0 := by by_contra hn; exact rt (dvd_mul_of_dvd_left (dvd_pow_self _ hn) _)
    subst k; have hmr' : h = m*r := by simpa [mul_comm] using eqn
    have eq := congrArg (fun P : ℤ[X] => (P.eval 2).natAbs) (cyclotomic_expand_eq_cyclotomic_mul hr nd ℤ)
    have e : cv m (2^r) = cv h 2 * cv m 2 := by simpa [hmr',cv,expand_eval, Int.natAbs_mul] using eq
    by_cases hm2 : m = 2
    · subst m
      have b : cv 2 (2^r) = 2^r+1 := by
        unfold cv; rw [cyclotomic_two]; simp only [eval_add,eval_X,eval_one]; exact_mod_cast Int.natAbs_natCast (2^r+1)
      have c : cv 2 2 = 3 := by norm_num [cv,cyclotomic_two]
      have r4 : 4 ≤ r := by omega
      have exp : ∀ a : ℕ, 4 ≤ a → 3*a < 2^a := by intro a ha; induction a,ha using Nat.le_induction with | base => decide | succ a ha ih => rw [pow_succ]; omega
      have := exp r r4; rw [b,c] at e; omega
    · have htot : 2 ≤ m.totient := by by_contra! h'; have := Nat.le_of_dvd (by decide : 0 < 2) (Nat.dvd_two_of_totient_le_one (show 0 < m by omega) (by omega)); omega
      have lb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hm (q := 2^r) (by have := powlb r; omega)
      have mpos : 0 < 2^m-1 := by have := powlb m; omega
      have ub := Nat.le_of_dvd mpos (cv_dvd (h := m))
      have mono : 2^m ≤ 2^r := Nat.pow_le_pow_right (by decide) hmr.le
      have pm : 2^r-1 ≥ r := by have := powlb r; omega
      have sq : (2^r-1)^2 ≤ (2^r-1)^m.totient := Nat.pow_le_pow_right (by omega) htot
      change _ < cv m (2^r) at lb
      by_contra! contra
      have cap : cv h 2 * cv m 2 ≤ r * (2^r-1) := Nat.mul_le_mul contra (by omega)
      rw [← e] at cap
      nlinarith [Nat.mul_le_mul_right (2^r-1) pm]
private theorem divcap {h r t : ℕ} (ht : 0 < t) (hp : r.Prime) (hr : r ≠ 2) (he : h=t*r) (d : r ∣ cv h 2) : ¬r^2 ∣ cv h 2 := by
  letI : Fact r.Prime := ⟨hp⟩
  have rp := hp.one_lt
  have tlt : t < h := by rw [he]; nlinarith
  have H := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (n := h) (d := t) (Nat.mem_properDivisors.mpr ⟨he ▸ dvd_mul_right t r,tlt⟩)
  have ed := eval_dvd H (x := (2:ℤ))
  have zz (a : ℕ) : eval (2:ℤ) (X^a - 1 : ℤ[X]) = ((2^a - 1 : ℕ):ℤ) := by rw [Nat.cast_sub Nat.one_le_two_pow]; simp
  rw [eval_mul,zz,zz] at ed
  have prod : (2^t - 1) * cv h 2 ∣ 2^h-1 := by
    unfold cv; norm_num only [Nat.cast_ofNat]; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ed
  have h2 : r ∣ 2^t-1 := by
    have div := d.trans (cv_dvd (h := h))
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow] at div ⊢
    simpa [he,pow_mul,ZMod.pow_card] using div
  have tw : 1 < 2^t := Nat.one_lt_pow ht.ne' (by decide)
  have vp := padicValNat.pow_sub_pow (hp.odd_of_ne_two hr) tw h2 (fun dm : r ∣ 2^t => hr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dm))) hp.ne_zero
  rw [one_pow, ← pow_mul, ← he, padicValNat_self] at vp
  intro sq
  let a := padicValNat r (2^t-1)
  have z : r^a ∣ 2^t-1 := pow_padicValNat_dvd
  have v := ((Nat.mul_dvd_mul z sq).trans prod)
  rw [← pow_add] at v
  have bound := (padicValNat_dvd_iff_le (by have := Nat.one_lt_pow (show h≠0 by omega) (by decide : 1<2); omega : 2^h-1≠0)).mp v
  dsimp [a] at bound; omega
private theorem biggest {h r s : ℕ} (H : 6 < h) (hr : r.Prime) (d : r ∣ cv h 2) (bh : r ∣ h) (hs : s.Prime) (sh : s ∣ h) : s ≤ r := by
  obtain ⟨k,m,_,eqn,hm,div,_⟩ := bad_prime (by omega) hr d bh
  rw [eqn] at sh
  rcases hs.dvd_mul.mp sh with a | b
  · exact ((Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow a)).le
  · exact (Nat.le_of_dvd hm b).trans ((Nat.le_of_dvd (by have := hr.one_lt; omega) div).trans (Nat.sub_le _ _))
private theorem grow_prime {h : ℕ} (H : 6 < h) : ∃ q : ℕ, q.Prime ∧ q ∣ 2^h-1 ∧ h ∣ q-1 := by
  have one : 1 < cv h 2 := by simpa [cv] using sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<h) (by decide : (2:ℕ)≠1)
  by_contra! contra
  have allbad (r : ℕ) (hp : r.Prime) (d : r ∣ cv h 2) : r ∣ h := by
    by_contra hd; exact contra r hp (d.trans cv_dvd) (good_prime (by omega) hp d hd)
  let r := (cv h 2).minFac
  have hp : r.Prime := Nat.minFac_prime (by omega)
  have d : r ∣ cv h 2 := Nat.minFac_dvd _
  have hb := allbad r hp d
  obtain ⟨k,m,nd,eqn,hm,dm,nm⟩ := bad_prime (by omega) hp d hb
  have mr := Nat.le_of_dvd (show 0<r-1 by have := hp.one_lt; omega) dm
  have hr2 : r ≠ 2 := by omega
  have big := large_cv H hp hr2 (by omega) (by omega) nd eqn
  obtain ⟨a,ha⟩ := d
  have ag : 1<a := by by_contra! c; interval_cases a <;> simp_all
  let s := a.minFac
  have sp : s.Prime := Nat.minFac_prime (by omega)
  have da : s ∣ a := Nat.minFac_dvd _
  have sd : s ∣ cv h 2 := ha ▸ dvd_mul_of_dvd_right da r
  have sb := allbad s sp sd
  have sr := biggest H hp (show r∣cv h 2 from Nat.minFac_dvd _) hb sp sb
  have rs := biggest H sp sd sb hp hb
  have sa : r ∣ a := le_antisymm sr rs ▸ da
  have sq : r^2 ∣ cv h 2 := by rw [ha,pow_two]; exact Nat.mul_dvd_mul_left _ sa
  have rt : 0 < r^k*m := Nat.mul_pos (pow_pos hp.pos _) hm
  exact divcap rt hp hr2 (by rw [eqn]; ring) (show r∣cv h 2 from Nat.minFac_dvd _) sq
private theorem step_psp {x : ℕ} (X : Nat.FermatPsp x 2) : ∃ q a : ℕ, x < x*q ∧ q = 1+(x-1)*a ∧ Nat.FermatPsp (x*q) 2 := by
  have small : 7 < x := by
    by_contra! h
    have no : ∀ i : Fin 8, ¬ Nat.FermatPsp i.val 2 := by decide
    exact no ⟨x, by omega⟩ X
  obtain ⟨q,hq,d,hh⟩ := grow_prime (h := x-1) (by omega)
  obtain ⟨a,ha⟩ := hh
  have qp := hq.one_lt
  have qe : q = 1+(x-1)*a := by omega
  have ap : 0 < a := by by_contra! h; simp_all
  have qx : x ≤ q := by
    have m : (x-1)*1 ≤ (x-1)*a := Nat.mul_le_mul_left _ ap
    simp only [mul_one] at m; omega
  have neq : q ≠ x := fun e => X.2.1 (e ▸ hq)
  have cp := (hq.coprime_iff_not_dvd.mpr (fun bad => (not_le_of_gt (lt_of_le_of_ne qx (Ne.symm neq))) (Nat.le_of_dvd (by omega) bad))).symm
  have xpos : 0 < x := by omega
  have grow : x < x*q := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left qp xpos
  have ex : x*q-1 = (x-1)*(1+x*a) := by
    have xp : x = (x-1)+1 := by omega
    calc x*q-1 = x*(1+(x-1)*a)-1 := by rw [← qe]
         _ = (x-1)*(1+x*a) := by rw [Nat.sub_eq_iff_eq_add (Nat.mul_pos xpos (by omega))]; nlinarith [show x-1+1=x by omega]
  refine ⟨q,a,grow,qe, ?_,Nat.not_prime_mul X.2.2.ne' hq.one_lt.ne',lt_trans X.2.2 grow⟩
  exact (cp.mul_dvd_of_dvd_of_dvd X.1 d).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ⟨_,ex⟩)
private theorem unbounded_psp (p : ℕ) (P : Nat.FermatPsp p 2) (B : ℕ) : ∃ x k : ℕ, B ≤ x ∧ Nat.FermatPsp x 2 ∧ x = p*(1+(p-1)*k) := by
  induction B with
  | zero => exact ⟨p,0,by omega,P,by simp⟩
  | succ B ih =>
    obtain ⟨x,k,le,X,he⟩ := ih
    obtain ⟨q,a,gt,qe,Y⟩ := step_psp X
    have hp : p = p-1+1 := by have := P.2.2; omega
    have e : x-1 = (p-1)*(1+p*k) := by
      rw [he,Nat.sub_eq_iff_eq_add (by have := P.2.2; nlinarith)]
      nlinarith
    refine ⟨x*q, k+(1+(p-1)*k)*(1+p*k)*a, by omega,Y,?_⟩
    rw [qe,e,he]; ring
private theorem target_psp (p : ℕ) (P : Nat.FermatPsp p 2) : Set.Infinite {m : ℕ | Nat.FermatPsp m 2 ∧ ∃ n : ℕ, 1 ≤ n ∧ m = (n+1)*p^2-n*p} := by
  rw [Set.infinite_iff_exists_gt]; intro B
  obtain ⟨x,k,lb,X,e⟩ := unbounded_psp p P (B+p^2+1)
  have h : p = p-1+1 := by have := P.2.2; omega
  have hk : 1 < k := by
    by_contra! c; interval_cases k <;> simp only [mul_zero,mul_one,add_zero] at e <;> nlinarith
  obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  refine ⟨x, ⟨X,j+1,by omega,?_⟩,by omega⟩
  rw [e,ej]; symm
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
  rw [hu]; simp only [Nat.add_sub_cancel_left]
  have alg : (j+1+1)*(1+u)^2 = (1+u)*(1+u*(2+j))+(j+1)*(1+u) := by ring
  rw [alg,Nat.add_sub_cancel]

theorem solution : OMA.R_oeis_a215343_R1.H2 := target_psp
end Sol_1
theorem OMA.solution : type_of% @OMA.S_oeis_a215343.main :=
  OMA.R_oeis_a215343_R1.main Sol_0.solution Sol_1.solution
