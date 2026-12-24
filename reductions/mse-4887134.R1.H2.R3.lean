import OMAReductions.R_mse_4887134_R1

/-!
For a composite N = 3*2^k+1 passing the base-2 Fermat test, let 2^j
be the order of 8 modulo a prime factor. If j >= 3, the supplementary
law for 2 gives p = 1 mod 2^(j+1). The cofactor has the same residue.
Writing both factors as 1 plus a positive multiple of B = 2^(j+1)
shows 3*(j+1) <= k+1: once B^2 divides N-1, the sum of the two
multipliers is a positive multiple of B, forcing N-1 >= B^3.
The case with B^2 not dividing N-1 is ruled out directly.

Once k >= 8, the reduced exponent 3*2^((k+1)/3-1) works modulo
every prime factor and hence modulo N, by descending through the
remaining powers of two. This includes repeated prime factors.
A kernel-checked modular squaring screen closes k <= 256.
The remaining branches follow from the coprime factorization of x^3-1.
This is an independent reduction of @Stackcalw's H2. The parent
credits @noaholland.
-/

namespace ProthFermat

theorem cofactor_congruence {k l p m : ℕ} (hlk : l ≤ k) (hm : 1 < m)
    (hp : 2^l ∣ p-1) (hp1 : 1 < p) (hN : 3*2^k+1=p*m) : 2^l ∣ m-1 := by
  have hp' : 1 ≡ p [MOD 2^l] := Nat.modEq_of_dvd' hp1.le hp
  have hN' : 1 ≡ 3*2^k+1 [MOD 2^l] :=
    Nat.modEq_of_dvd' (by omega) (by
      simp only [Nat.add_sub_cancel]
      exact (pow_dvd_pow 2 hlk).trans (dvd_mul_left _ _))
  have hm' : m ≡ p*m [MOD 2^l] := by simpa using hp'.mul_right m
  rw [hN] at hN'
  exact (Nat.modEq_iff_dvd' hm.le).mp (hN'.trans hm'.symm)

private theorem add_le_mul_add_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a+b ≤ a*b+1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤a by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  nlinarith only [Nat.zero_le (a*b)]

theorem factor_gap {k l p m : ℕ} (hl : 4 ≤ l) (hlk : l ≤ k) (hp : 1 < p) (hm : 1 < m)
    (hp2 : 2^l ∣ p-1) (hN : 3*2^k+1=p*m) : 3*l ≤ k+1 := by
  have hmd := cofactor_congruence hlk hm hp2 hp hN
  obtain ⟨a,ha⟩ := hp2
  obtain ⟨b,hb⟩ := hmd
  let B := 2^l
  let s := k-l
  have hB : 16 ≤ B := Nat.pow_le_pow_right (by decide : 0<2) hl
  have ha0 : 0 < a := by
    change p-1=B*a at ha
    by_contra! h
    simp [show a=0 by omega] at ha
    omega
  have hb0 : 0 < b := by
    change m-1=B*b at hb
    by_contra! h
    simp [show b=0 by omega] at hb
    omega
  have hp' : p=1+B*a := by
    change p-1=B*a at ha
    omega
  have hm' : m=1+B*b := by
    change m-1=B*b at hb
    omega
  have hPow : 2^k=B*2^s := by
    change 2^k=2^l*2^(k-l)
    rw [← pow_add, Nat.add_sub_of_le hlk]
  have h : B*(B*(a*b)+(a+b))=B*(3*2^s) := by
    rw [hp',hm',hPow] at hN
    nlinarith only [hN]
  have h' : B*(a*b)+(a+b)=3*2^s := Nat.eq_of_mul_eq_mul_left (by omega) h
  have hls : l ≤ s := by
    by_contra! hs
    have hpow : 2*2^s ≤ B := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have hab : a*b=1 := by
      have hpos := Nat.mul_pos ha0 hb0
      by_contra! hne
      have hmul := Nat.mul_le_mul_left B (show 2≤a*b by omega)
      have hh := Nat.mul_le_mul_left 2 hpow
      omega
    have ha1 : a=1 := Nat.dvd_one.mp ⟨b,hab.symm⟩
    have hb1 : b=1 := by simpa [ha1] using hab
    subst a
    subst b
    norm_num at h'
    have hB4 : 4 ∣ B := pow_dvd_pow 2 (by omega : 2≤l)
    have hs2 : s < 2 := by
      by_contra! hs2
      have hs4 : 4 ∣ 2^s := pow_dvd_pow 2 hs2
      have hd : 4 ∣ B+2 := h'.symm ▸ (hs4.trans (dvd_mul_left _ _))
      exact (by decide : ¬ 4 ∣ 2) ((Nat.dvd_add_iff_right hB4).mpr hd)
    have hsmall : 2^s ≤ 2 := by
      exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : s≤1)
    omega
  have hsum : B ∣ a+b := by
    have hAll : B ∣ B*(a*b)+(a+b) :=
      h'.symm ▸ ((pow_dvd_pow 2 hls).trans (dvd_mul_left _ _))
    exact (Nat.dvd_add_iff_right (dvd_mul_right B (a*b))).mpr hAll
  have hsum_large : B ≤ a+b := Nat.le_of_dvd (by omega) hsum
  have hab := add_le_mul_add_one ha0 hb0
  have hB2 : B^2 ≤ 3*2^s := by
    have hBB := Nat.mul_le_mul_left B (hsum_large.trans hab)
    rw [mul_add,mul_one,← pow_two B] at hBB
    omega
  have hstrict : 2^(l+l) < 2^(s+2) := by
    rw [pow_add,← pow_two]
    exact hB2.trans_lt (by
      rw [pow_add]
      norm_num
      have hp : 0 < 2^s := by positivity
      omega)
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hstrict
  dsimp [s] at he
  omega


end ProthFermat

namespace ProthFermat

theorem target_odd {k : ℕ} (hk : 1 ≤ k) : Odd (3*2^k+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]
  exact ⟨3*2^t,by ring⟩

private theorem order_dvd_half_of_eight {p j : ℕ} (hp : p.Prime) (hp2 : p≠2) (hj : 3≤j)
    (hjdiv : 2^j ∣ p-1) (hord : orderOf ((2 : ZMod p)^3)=2^j) :
    2^(j+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp8 : p%8=1 := by
    have hh : 8 ∣ p-1 := (pow_dvd_pow 2 hj).trans hjdiv
    exact Nat.ModEq.symm (Nat.modEq_of_dvd' hp.one_le hh)
  have he : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, hp8]
    have hh := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    simp [show p % 2 ≠ 0 by omega]
  have hpow : (2 : ZMod p)^(p/2)=1 := by
    have hh := legendreSym.eq_pow p 2
    rw [he] at hh
    simpa using hh.symm
  have hz : ((2 : ZMod p)^3)^(p/2)=1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, one_pow]
  have hhalf := orderOf_dvd_of_pow_eq_one hz
  rw [hord] at hhalf
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hdiff : p-1=2*(p/2) := by omega
  rw [hdiff, pow_succ']
  exact Nat.mul_dvd_mul_left 2 hhalf

private theorem order_exponent_lt {j k p m : ℕ} (hj : j≤k) (hk : 1≤k) (hp : 1 < p) (hm : 1 < m)
    (hd : 2^j ∣ p-1) (hN : 3*2^k+1=p*m) : j<k := by
  by_contra! hge
  have hEq : j=k := by omega
  subst j
  have hq := cofactor_congruence (le_refl k) hm hd hp hN
  have hpmin := Nat.le_of_dvd (by omega : 0<p-1) hd
  have hmmin := Nat.le_of_dvd (by omega : 0 < m-1) hq
  have hple : 2^k+1 ≤ p := by omega
  have hmle : 2^k+1 ≤ m := by omega
  have hprod := Nat.mul_le_mul hple hmle
  have hb : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have hs := Nat.mul_le_mul_left (2^k) hb
  nlinarith only [hprod,hN,hs,hb]

theorem reduced_prime_exponent {k p : ℕ} (hk : 8≤k) (hp : p.Prime) (hd : p∣3*2^k+1)
    (hn : ¬ (3*2^k+1).Prime) (h : 2^(3*2^k) ≡ 1 [MOD 3*2^k+1]) :
    2^(3*2^((k+1)/3-1)) ≡ 1 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := hd
  have hm' : 1 < m := by
    by_contra! hlt
    interval_cases m <;> simp_all
  have hp2 : p≠2 := by
    rintro rfl
    exact (target_odd (by omega : 1≤k)).not_two_dvd_nat ⟨m,hm⟩
  have h₂ : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff 2 p).not.mpr (fun bad => hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp bad))
  have hfp : (2 : ZMod p)^(3*2^k)=1 := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd (show p∣3*2^k+1 from ⟨m,hm⟩))
    simpa using hh
  have h1 : ((2 : ZMod p)^3)^(2^k)=1 := by rwa [← pow_mul]
  have hp1 : ((2 : ZMod p)^3)^(p-1)=1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,ZMod.pow_card_sub_one_eq_one h₂,one_pow]
  obtain ⟨j,hjk,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h1)
  have hjdiv := orderOf_dvd_of_pow_eq_one hp1
  rw [hj] at hjdiv
  have hsmall : j≤(k+1)/3-1 := by
    by_cases hj3 : 3≤j
    · have hlt := order_exponent_lt hjk (by omega) hp.one_lt hm' hjdiv hm
      have hh := factor_gap (show 4≤j+1 by omega) (show j+1≤k by omega) hp.one_lt hm'
        (order_dvd_half_of_eight hp hp2 hj3 hjdiv hj) hm
      omega
    · omega
  have horder : orderOf ((2 : ZMod p)^3) ∣ 2^((k+1)/3-1) := by
    rw [hj]
    exact pow_dvd_pow 2 hsmall
  have hh := orderOf_dvd_iff_pow_eq_one.mp horder
  rw [← pow_mul] at hh
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using hh


end ProthFermat

namespace ProthFermat

private theorem coprime_next_of_prime_congruence {n x : ℕ} (hn : Odd n) (hx : 1≤x)
    (h : ∀ p : ℕ, p.Prime → p∣n → x≡1 [MOD p]) : n.Coprime (x+1) := by
  refine Nat.coprime_of_dvd fun p hp hpn hpx => ?_
  have hminus : p ∣ x-1 := (Nat.modEq_iff_dvd' hx).mp (h p hp hpn).symm
  have hd : p ∣ (x+1)-(x-1) := Nat.dvd_sub hpx hminus
  have h2 : p ∣ 2 := by simpa only [show x+1-(x-1)=2 by omega] using hd
  exact hn.not_two_dvd_nat (((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h2) ▸ hpn)

private theorem unsquare_of_prime_congruence {n x : ℕ} (hn : Odd n) (hx : 1≤x)
    (hlocal : ∀ p : ℕ, p.Prime → p∣n → x≡1 [MOD p]) (h : x^2≡1 [MOD n]) :
    x≡1 [MOD n] := by
  have hcop := coprime_next_of_prime_congruence hn hx hlocal
  have hd : n ∣ x^2-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mp h.symm
  have hprod : x^2-1=(x-1)*(x+1) := by
    have hs : 1≤x^2 := Nat.one_le_pow _ _ hx
    zify [hx,hs]
    ring
  rw [hprod] at hd
  exact (Nat.modEq_of_dvd' hx (hcop.dvd_mul_right.mp hd)).symm

theorem descend_square_power {n : ℕ} (hn : Odd n) (t : ℕ) {x : ℕ} (hx : 1≤x)
    (hlocal : ∀ p : ℕ, p.Prime → p∣n → x≡1 [MOD p]) (h : x^(2^t)≡1 [MOD n]) :
    x≡1 [MOD n] := by
  induction t generalizing x with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ',pow_mul] at h
    have hx2 := Nat.one_le_pow 2 x hx
    have hlocal2 (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : x^2≡1 [MOD p] := by
      simpa using (hlocal p hp hd).pow 2
    exact unsquare_of_prime_congruence hn hx hlocal (ih hx2 hlocal2 h)

theorem composite_order_bound {k : ℕ} (hk : 8≤k) (hn : ¬ (3*2^k+1).Prime)
    (h : 2^(3*2^k)≡1 [MOD 3*2^k+1]) :
    2^(3*2^((k+1)/3-1))≡1 [MOD 3*2^k+1] := by
  let j := (k+1)/3-1
  have hj : j≤k := by dsimp [j]; omega
  have hgle : 3*2^k=(3*2^j)*2^(k-j) := by
    rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hj]
  have hfull : (2^(3*2^j))^(2^(k-j))≡1 [MOD 3*2^k+1] := by
    rwa [← pow_mul,← hgle]
  have hx : 1 ≤ 2^(3*2^j) := Nat.one_le_pow _ _ (by decide)
  exact descend_square_power (target_odd (by omega)) (k-j) hx
    (fun p hp hd => reduced_prime_exponent hk hp hd hn h) hfull


end ProthFermat

namespace ProthFermat

private theorem residue_by_squaring (n j : ℕ) :
    (List.replicate j ()).foldr (fun (_ : Unit) (x : ℕ) => x^2 % n) (8 % n) =
      2^(3*2^j)%n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.foldr_cons, ih, ← Nat.pow_mod, ← pow_mul, pow_succ, Nat.mul_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem small_residues :
    ∀ k : Fin 257, 8≤k.val →
      let n := 3*2^k.val+1
      (List.replicate ((k.val+1)/3-1) ()).foldr (fun (_ : Unit) (x : ℕ) => x^2 % n) (8 % n) ≠ 1 := by
  decide +kernel

theorem small_order_obstruction {k : ℕ} (hlo : 8≤k) (hhi : k≤256) :
    ¬ 2^(3*2^((k+1)/3-1))≡1 [MOD 3*2^k+1] := by
  have hh := small_residues ⟨k,by omega⟩ hlo
  dsimp only at hh
  rw [residue_by_squaring] at hh
  intro hs
  have hn : 0 < 3*2^k := by positivity
  have he : 1 % (3*2^k+1)=1 := Nat.mod_eq_of_lt (by omega)
  change _ % (3*2^k+1)=1 % (3*2^k+1) at hs
  exact hh (hs.trans he)

set_option maxHeartbeats 0 in
private theorem first_exponents :
    ∀ k : Fin 8, 1≤k.val → 2^(3*2^k.val)≡1 [MOD 3*2^k.val+1] →
      (3*2^k.val+1).Prime := by decide +kernel

theorem first_fermat {k : ℕ} (hlo : 1≤k) (hhi : k<8)
    (h : 2^(3*2^k)≡1 [MOD 3*2^k+1]) : (3*2^k+1).Prime :=
  first_exponents ⟨k,hhi⟩ hlo h


end ProthFermat

namespace OMA.R_mse_4887134_R1_H2_R3

open ProthFermat

private theorem cubic_split {n x : ℕ} (hx : 1 ≤ x) (h : x^3≡1 [MOD n]) :
    ∃ a b : ℕ, a ∣ x-1 ∧ b ∣ x^2+x+1 ∧ n=a*b := by
  have hx3 : 1 ≤ x^3 := Nat.one_le_pow 3 x hx
  have hid : x^3-1=(x-1)*(x^2+x+1) := by
    zify [hx,hx3]
    ring
  have hd := (Nat.modEq_iff_dvd' hx3).mp h.symm
  rw [hid] at hd
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hd
  exact ⟨a,b,ha,hb,hab.symm⟩

private theorem cubic_divisors_coprime {k a b x : ℕ} (hx : 1 ≤ x)
    (ha : a ∣ x-1) (hb : b ∣ x^2+x+1) (hN : 3*2^k+1=a*b) :
    a.Coprime b := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
  have hpx : 1≡x [MOD p] := Nat.modEq_of_dvd' hx (hpa.trans ha)
  have hc : 3≡x^2+x+1 [MOD p] := by
    simpa using (((hpx.pow 2).add hpx).add (Nat.ModEq.refl 1))
  have hz : x^2+x+1≡0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (hpb.trans hb)
  have hp3 : p=3 := (Nat.dvd_prime_two_le Nat.prime_three hp.two_le).mp
    (Nat.modEq_zero_iff_dvd.mp (hc.trans hz))
  have hdiv : 3 ∣ 3*2^k+1 := by rw [hN]; exact (hp3 ▸ hpa).trans (dvd_mul_right _ _)
  have hbase : 3 ∣ 3*2^k := dvd_mul_right _ _
  exact (by decide : ¬ 3∣1) ((Nat.dvd_add_iff_right hbase).mpr hdiv)

def H1 : Prop := ∀ k : ℕ, 256<k →
    let n := 3*2^k+1
    let x := 2^(2^((k+1)/3-1))
    x≡1 [MOD n] → n.Prime

def H2 : Prop := ∀ k : ℕ, 256<k →
    let n := 3*2^k+1
    let x := 2^(2^((k+1)/3-1))
    n ∣ x^2+x+1 → n.Prime

def H3 : Prop := ∀ k a b : ℕ, 256<k → 1<a → 1<b →
    let x := 2^(2^((k+1)/3-1))
    a.Coprime b → a ∣ x-1 → b ∣ x^2+x+1 → 3*2^k+1 ≠ a*b

theorem main : H1 → H2 → H3 → OMA.R_mse_4887134_R1.H2 := by
  intro hone hcubic hmixed k hk h
  by_cases hs : k<8
  · exact first_fermat hk hs h
  by_contra hn
  have hsmall := composite_order_bound (by omega) hn h
  by_cases hfin : k≤256
  · exact small_order_obstruction (by omega) hfin hsmall
  let x := 2^(2^((k+1)/3-1))
  have hx : 1≤x := by
    dsimp [x]
    have hp : 0 < 2^(2^((k+1)/3-1)) := by positivity
    omega
  have hcube : x^3≡1 [MOD 3*2^k+1] := by
    dsimp [x]
    rw [← pow_mul,Nat.mul_comm (2^((k+1)/3-1)) 3]
    exact hsmall
  obtain ⟨a,b,ha,hb,hab⟩ := cubic_split hx hcube
  have ha0 : a≠0 := by rintro rfl; simp at hab
  have hb0 : b≠0 := by rintro rfl; simp at hab
  by_cases ha1 : a=1
  · subst a
    exact hn (hcubic k (by omega) (by simpa [hab] using hb))
  by_cases hb1 : b=1
  · subst b
    have hd : 3*2^k+1 ∣ x-1 := by simpa [hab] using ha
    exact hn (hone k (by omega) (Nat.modEq_of_dvd' hx hd).symm)
  exact hmixed k a b (by omega) (by omega) (by omega)
    (cubic_divisors_coprime hx ha hb hab) ha hb hab

end OMA.R_mse_4887134_R1_H2_R3
