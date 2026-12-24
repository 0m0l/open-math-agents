import OMAReductions.R_oeis_a268597_R1

-- Credit: @Deldor14
namespace OMA.R_oeis_a268597_R1_H2_R1
open Nat

/-- An odd witness y together with enough room in its totient for every
dyadic multiple of the requested odd part u. -/
private def Seed (u y : ℕ) : Prop :=
  Odd y ∧ 0 < u ∧ 2*u ≤ y.totient ∧ ∃ k : ℕ, y=k*y.totient+u

private theorem residue_eq {x u f k : ℕ} (h : x=k*f+u) (hu : 0 < u) (hb : u ≤ f) :
    (x-1)%f=u-1 := by
  rw [show x-1=k*f+(u-1) by omega,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]

private theorem totient_dyadic (a y : ℕ) (hy : Odd y) :
    (2^(a+1)*y).totient=2^a*y.totient := by
  induction a with
  | zero => change (2*y).totient=1*y.totient; simpa only [one_mul] using Nat.totient_two_mul_of_odd hy
  | succ a ih =>
    have even : Even (2^(a+1)*y) := ⟨2^a*y,by ring⟩
    rw [show 2^(a+1+1)*y=2*(2^(a+1)*y) by ring,Nat.totient_two_mul_of_even even,ih]
    ring

/-- One odd seed gives an explicit witness for every n+1=2^a*u. -/
theorem dyadic {u y : ℕ} (hs : Seed u y) (a : ℕ) :
    0 < 2^a*y ∧ (2^a*y-1)%(2^a*y).totient=2^a*u-1 := by
  obtain ⟨hy,hu,hb,k,he⟩ := hs
  have ypos : 0 < y := by omega
  refine ⟨Nat.mul_pos (by positivity) ypos,?_⟩
  cases a with
  | zero =>
    simp only [pow_zero,one_mul]
    exact residue_eq he hu (by omega)
  | succ a =>
    rw [totient_dyadic a y hy]
    apply residue_eq (k:=2*k)
    · calc
        _ = 2^(a+1)*(k*y.totient+u) := congrArg (fun z => 2^(a+1)*z) he
        _ = _ := by ring
    · positivity
    · simpa only [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_left (2^a) hb

/-- Prime factors already present in y may multiply both the seed and its
witness, any number of times. -/
theorem multiply_prime {u y p : ℕ} (h : Seed u y) (hp : p.Prime) (hd : p∣y) : Seed (p*u) (p*y) := by
  obtain ⟨hy,hu,hb,k,he⟩ := h
  have hodd := hp.odd_of_ne_two (by rintro rfl;exact hy.not_two_dvd_nat hd)
  refine ⟨hodd.mul hy,mul_pos hp.pos hu,?_,k,?_⟩
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
    calc
      2*(p*u)=p*(2*u) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
    calc
      p*y=p*(k*y.totient+u) := congrArg (fun z => p*z) he
      _ = _ := by ring

theorem multiply_power {u y p : ℕ} (h : Seed u y) (hp : p.Prime) (hd : p∣y) (b : ℕ) :
    Seed (p^b*u) (p^b*y) := by
  induction b with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ b ih =>
    have d : p∣p^b*y := hd.trans (dvd_mul_left y (p^b))
    simpa only [pow_succ',Nat.mul_assoc] using multiply_prime ih hp d

theorem prime_powers {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (e : ℕ) :
    Seed (p^e) (p^(e+1)) := by
  have base : Seed 1 p := by
    refine ⟨hp.odd_of_ne_two (by omega),by decide,?_,1,?_⟩ <;> rw [Nat.totient_prime hp] <;> omega
  simpa only [mul_one,pow_succ] using multiply_power base hp (dvd_refl _) e

/-- A Goldbach representation of u+1 by distinct primes at least five
supplies a common odd seed for the entire dyadic family. -/
theorem goldbach_seed {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (hpq : p < q) :
    Seed (p+q-1) (p*q) := by
  have ht := Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq.ne)
  rw [Nat.totient_prime hp,Nat.totient_prime hq] at ht
  have hodd := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  refine ⟨hodd,by omega,?_,1,?_⟩
  · rw [ht]
    have ep : p-1=(p-5)+4 := by omega
    have eq : q-1=(q-6)+5 := by omega
    have ee : p+q-1=(p-5)+(q-6)+10 := by omega
    rw [ep,eq,ee]
    nlinarith only [Nat.zero_le ((p-5)*(q-6))]
  · rw [ht,one_mul]
    have pp : p=p-1+1 := by omega
    have qq : q=q-1+1 := by omega
    have ee : p+q-1=(p-1)+(q-1)+1 := by omega
    rw [ee]
    conv_lhs => rw [pp,qq]
    ring


private def packed : Array ℕ := #[
  0x51307050d070507050507050b0705050d070507050507050500050000000000,
  0x130d0b0d070507050507050507050b1307050d070507050b07050507050b0705,
  0xb0b0705051307050d070507051107050b0705050d0b0b0705050d0705070511,
  0x50d0b0b0705050d070507050507051d0d0b170705110d0b0b0705050705050d,
  0x705050705111f0d0b1307050d0b0b07050507050b0705051f07052507051307,
  0x51707051107050b1307050d07050705050d0b1d070517070511130d0b0d0705,
  0x507050b0705050d0b0b0705050d0b1107050b0d070507050b1307050d070507,
  0xd070507050b0d070507050b1f0705130d0b0d070507050507050b1307050d07,
  0x5051f07051307050d0b2f07051d0705171311110d0b0b070505250d0b130705,
  0x170705110d0b0b07050507051107050b0705051f07051307050d0b1107050b07,
  0xd0b1107050b1307050d07050705110d0b0b0705051307050d07050705050d0b,
  0x70507051107050b0d070507051707051107050b1307050d0b1107050b130705,
  0x50705050d0b0b0705052b0d0b1307050d0b17070511130d0b0d070507050b0d,
  0xd0705070505070511130d0b0d07050705050705111f0d0b1307050d0b0b0705,
  0x7051307050d070507050b1307050d0b1107050b0d07050705171f1311130d0b,
  0x50d070507051d0d0b1707051107050b4907051307050d07050705111f0d0b2b,
  0x1311170d0b1107050b0705050d0b0b0705050d0b1107050b0705050d0b0b0705,
  0x17291311290d0b1d07051707051107050b1f07051307050d070507050507051d,
  0x170d0b1107050b1f07052b07051307050d0b1107050b1307050d0b0b0705051f,
  0x1f1311250d0b1307050d0b1d0705170d0b1107050b0705051307050d07050705,
  0x11170d0b1107050b070505130d0b0d070507050507050b0705050d0705070505,
  0x2907051d1311170d0b1107050b3d07054907052b07052529291f1d2f1f171d13,
  0xd0b1107050b07050507050b1307050d07050705050705112b0d0b1307050d0b,
  0x50b2b0705250d0b1f07051f0d0b1307050d07050705050705050d0b1d070517,
  0x11130d0b0d070507050b0d070507050b1307050d070507051d0705170d0b1107,
  0x705171f13111f0d0b1307050d0b1107050b0705050d07050705050d07050705,
  0x5051f0d0b1307050d0b0b07050507051d1f17171311110d0b0b07050507051d,
  0x507053507052f1311290d0b2f07051d07051707051107050b1307050d0b0b07,
  0x4307051311170d0b1107050b1f0705250d0b1307050d0b170705110d0b0b0705,
  0x7052507051f07051f0d0b1307050d0b0b0705050705050705170705111f0d0b,
  0x51f07052b17171311110d0b0b0705051311110d0b0b0705053d13113d0d0b2b,
  0x1307050d0b0b0705050d0b1707051107050b0d070507050507051107050b2507,
  0xd0b1307050d0b0b0705050705051f0d0b3d07051307050d0b17070511250d0b,
  0x170d0b1107050b1307050d0b0b07050507050b0705051311110d0b0b0705051f,
  0x1311170d0b1107050b1307050d07050705352b172f1311290d0b2f07051d1311,
  0x70507051707051107050b0d07050705051311170d0b1107050b0d0705070505,
  0xb1307050d070507050b0705051f07052b17171311110d0b0b070505130d0b0d,
  0x2b07052507051f07051f0d0b1307050d070507050b0705050705170705111f0d,
  0x1311130d0b0d070507051107050b1f0705490d0b1307050d07050705113d0d0b,
  0xb0705050d070507050b1307050d0b3507052f1311290d0b3507051d1f1d171f,
  0x7050b3d07051311110d0b0b070505250d0b1f07051f171d1311170d0b110705,
  0x51707051107050b0d07050705050d0b170705111f0d0b670705130d0b0d0705,
  0xb1307050d0b0b0705050d0b1107050b07050507050b1307050d070507050507,
  0xd0b0b07050507050b0705052b0d0b1307050d0b17070511130d0b0d07050705,
  0x1311130d0b0d070507051107050b1307050d07050705111f0d0b1f0705131111,
  0x56d0d0b1307050d0b1107050b1f07053d07051307050d0b1107050b1f07051f,
  0x705051f1d1d2b17171311110d0b0b0705051307050d0705070511250d0b1f07,
  0x51d0705170d0b1107050b0d0705070511130d0b0d070507050b1307050d0b0b,
  0x110d0b0b0705050d0b1d0705171f1311250d0b1307050d07050705290d0b3507,
  0xd07050705170705110d0b0b07050507051d2b29172513111f0d0b2507051311,
  0x50507050525171d1311170d0b1107050b0d070507050b1f07051f0705130d0b,
  0x507051707051107050b0705051f1d2925172913111d0d0b170705110d0b0b07,
  0x1311110d0b0b0705050d0b0b070505130d0b0d07050705110d0b0b0705050d07,
  0x7051311290d0b1d0705172b1311250d0b1f07052b07051311110d0b0b070505,
  0x1d0705170d0b1107050b1f07051f17171311110d0b0b07050507050507050b43,
  0xd0b170705110d0b0b0705050d0b1107050b0705050d07050705050d0b3b0705,
  0x51707051107050b1307050d0705070517070511250d0b1307050d0b0b070505,
  0xb0d0705070517070511130d0b0d07050705051f0d0b1f07051311290d0b1d07,
  0x705051f07051f17291311350d0b1d07051707051107050b1307050d0b110705,
  0x7050d0b0b0705051f13114f0d0b1307050d07050705113d0d0b1307050d0b0b,
  0x170d0b1107050b0d07050705111f0d0b1307050d0b0b0705050705114f0d0b13,
  0x251311130d0b0d07050705110d0b0b0705050d07050705050d070507051d1311,
  0x50b0705051307050d0705070505250d0b1f07053d17291311350d0b1d070517,
  0x5250d0b1f07051f07051311170d0b1107050b0705051f171d1311170d0b1107,
  0x705112b0d0b1307050d070507050513112f0d0b1d0705170d0b1107050b0705,
  0x5051307050d0b3507052f2b17291311350d0b1d0705171311110d0b0b070505,
  0x50d0b0b0705050d0b0b0705051307050d0b0b0705050d0b0b0705050d0b0b07,
  0xd0b0b0705050d0b2f0705291f1d293d171d1311170d0b1107050b2507051307,
  0x705490d0b2b07052507051f13111f0d0b1307050d0b1707051107050b130705,
  0x111f0d0b1f07051307050d070507051d0705171311110d0b0b0705053d0d0b3d,
  0x1f1311130d0b0d07050705050705170705113d0d0b1307050d0b0b0705052513,
  0x51707051107050b1f070513113b0d0b1d0705170705110d0b0b0705051f1d17,
  0x1707051107050b0705050d07050705051311350d0b2f0705291311470d0b1d07,
  0x7050b0705053d13113d0d0b3d07052b0d0b2507051f0d0b1f07051307050d0b,
  0x7050705050705353d171d1311170d0b1107050b1f07051f1311130d0b0d0705,
  0x2f1f1d292b173513111d0d0b17070511130d0b0d07050705110d0b0b0705050d,
  0x1307050d0b1d0705170705112b0d0b2507051f0d0b4907051307050d0b350705,
  0x511130d0b0d07050705050d0b1707051107050b1307050d07050705051f0d0b,
  0x51f0d0b2507051311110d0b0b0705050d0b0b0705050d070507051d07051707,
  0x7051107050b0705052b0d0b1307050d070507051d1311170d0b1107050b2507,
  0x50b0d07050705113d0d0b2b07052507051f1d2f1f172913112f0d0b1d070517,
  0xb0d07050705050705291311350d0b1d0705170d0b1107050b1307050d0b1107,
  0x1f07054907051311110d0b0b0705054907052b0d0b2507051f1d171f1311130d,
  0x1d178b1311130d0b0d0705070511430d0b1307050d0b170705112b0d0b250705,
  0x170705110d0b0b07050507051107050b3d07054f07054907052b0705251f1d1f,
  0x3d1311130d0b0d07050705051f07051f171d1311170d0b1107050b0705050705,
  0x52f07051d1f1d171f1311130d0b0d070507050b070505130d0b0d0705070505,
  0x290705352b1f1d252b171f1311250d0b1307050d0b1107050b0d070507052907,
  0x705170705111f0d0b1307050d0b0b07050507050507050b07050513112f0d0b,
  0xb1107050b0705050705172513111f0d0b2507051307050d0b1107050b0d0705,
  0xb1f07052507051307050d0b1107050b0d07050705291f1d3b1f171d1311170d,
  0x705050d0b0b0705050d070507050b0705050d070507051d0d0b170705110705,
  0xd0b430705130d0b0d07050705172b1311250d0b1f07052507051311110d0b0b,
  0x50705177f13114f0d0b2b07052507051f1d2961172f13111d0d0b170705111f,
  0x705170705111f0d0b1307050d070507051107050b1f07054f1311130d0b0d07,
  0xb0b0705050d0b1107050b1f0705250d0b1307050d0b0b0705050d0b2907051d,
  0x5070505252f171f1311250d0b1307050d0b1d0705170d0b1107050b1307050d,
  0x2b07051307050d0b3507051d1311170d0b1107050b0d070507051107050b0d07,
  0x7051f07054f07051307050d0b0b0705051f0d0b1307050d0b1107050b070505,
  0xb1307050d0b1d07051707051107050b0705051307050d0b1707051107050b25,
  0xd0b0b0705051f173b1311350d0b2f0705290705472b171d1311170d0b110705,
  0x7052b1f1d252b171f1311250d0b1307050d0b1107050b0d0705070517131111,
  0xb0d070507050b0705051307050d0b0b07050507051d1311170d0b1107050b3d,
  0x1311350d0b2f0705291311350d0b1d0705170d0b1107050b1f07051f1311130d,
  0xb1107050b0705050d0b0b0705050d0b1d0705170705110d0b0b0705052b0705,
  0x51311110d0b0b0705051f1d17431311130d0b0d07050705111f0d0b1307050d,
  0x7050b0d07050705050705171f1311250d0b1307050d0b0b0705050d0b0b0705,
  0x50b25070513111d0d0b170705110d0b0b0705051f07052507051311170d0b11,
  0x507050b0705050d0b0b0705052b1f1d251f171f13113d0d0b1307050d070507,
  0xd0b1107050b1f07051f0705130d0b0d070507051107050b1f07051307050d07,
  0x2f171f1311250d0b1307050d0b3b07051d0d0b17070511130d0b0d0705070517,
  0x1107050b1f07056117171311110d0b0b0705053d0705430d0b3d07052b070525,
  0xd0b1107050b0705050705111f0d0b2b07051307050d0b3b07051d1311170d0b,
  0xd0b4907052b1f1d251f171f13111f0d0b1307050d070507051107050b130705,
  0xb0705051311110d0b0b0705050d0b170705110d0b0b0705050d0b170705113d,
  0x7054707055313113b0d0b3507052f2b17291311350d0b1d0705171311110d0b,
  0x7050705171311110d0b0b0705052b07052513111f0d0b1f07051311530d0bad,
  0x50d070507050b1f07052b07051307050d0b1107050b1307050d0b0b0705050d,
  0xd07050705110d0b0b0705051307050d07050705110d0b0b0705050d0b0b0705,
  0x7050705171f13112b0d0b1307050d070507053513111d0d0b17070511130d0b,
  0x11130d0b0d0705070517070511130d0b0d070507050b0d070507051107050b0d,
  0x130d0b0d07050705591f1d1d1f17171311110d0b0b07050507051d0d0b170705,
  0x5114f0d0b490705430d0b3d0705670d0b4f07052b07052507051f1d173d1311,
  0x1107050b3d07052b0d0b2507051f07051f1311130d0b0d070507050507051707,
  0x7052f1f1d2925172f13111d0d0b170705110d0b0b070505130d0b0d07050705,
  0x517070511250d0b1f07051f171d1311170d0b1107050b07050513113b0d0b35,
  0x52507051307050d0b1107050b0d07050705051f07051f0d0b1307050d0b1d07,
  0xd0b1107050b0d07050705170705113d0d0b4307053d1f172b1311250d0b1f07]
private def wit (i : ℕ) : ℕ := ((packed[i/32]?.getD 0)/2^(8*(i%32)))%256
private def primeTest (cap F t : ℕ) : Bool :=
  if t ≤ cap then decide t.Prime else decide (t.Coprime F)

private theorem test_sound {cap F t : ℕ} (hi : t < (cap+1)^2) (F_val : F=cap.factorial)
    (test : primeTest cap F t = true) : t.Prime := by
  by_cases small : t ≤ cap
  · simpa [primeTest, small] using test
  have cop : t.Coprime cap.factorial := by simpa [primeTest,small,F_val] using test
  have t2 : 2 ≤ t := by
    by_contra! h
    have cap0 : cap=0 := by omega
    subst cap
    norm_num at hi
    omega
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨t2,fun m hm hs div => ?_⟩
  have root := Nat.sqrt_le' t
  have mc : m ≤ cap := by
    by_contra! bad
    have le := Nat.pow_le_pow_left (show cap+1 ≤ t.sqrt by omega) 2
    omega
  have dv := Nat.dvd_gcd div (Nat.dvd_factorial (by omega : 0 < m) mc)
  rw [cop.gcd_eq_one] at dv
  have := Nat.le_of_dvd Nat.zero_lt_one dv
  omega

private def F : ℕ := 0x2d69b3687bb16071376bf2133f7d95771014f99299a0397f407cf8745e48718bbfc74a6ad6b8819f12101b9f44453adc000000000000000000000
private theorem factorial_cert : F=Nat.factorial 91 := by decide +kernel

private def test (i : ℕ) : Bool :=
  let u := 2*i+1
  let p := wit i
  let q := u+1-p
  if p=0 then decide (u=1 ∨ u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=13)
  else decide (5≤p ∧ p<q ∧ p+q=u+1 ∧ p<(91+1)^2 ∧ q<(91+1)^2) &&
    (primeTest 91 F p && primeTest 91 F q)

private def block : ℕ → ℕ → Bool
  | 0, s => test s
  | d+1, s => block d s && block d (s+2^d)

private theorem sound (d s i : ℕ) (lo : s ≤ i) (hi : i < s+2^d) (ok : block d s=true) :
    test i=true := by
  induction d generalizing s with
  | zero =>
    have eq : i=s := by norm_num at hi;omega
    simpa [eq,block] using ok
  | succ d ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [pow_succ] at hi
    by_cases cut : i < s+2^d
    · exact ih s lo cut a
    · exact ih _ (by omega) (by omega) b

set_option maxHeartbeats 0 in
private theorem b_0 : block 6 0=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_1 : block 6 64=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_2 : block 6 128=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_3 : block 6 192=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_4 : block 6 256=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_5 : block 6 320=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_6 : block 6 384=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_7 : block 6 448=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_8 : block 6 512=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_9 : block 6 576=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_10 : block 6 640=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_11 : block 6 704=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_12 : block 6 768=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_13 : block 6 832=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_14 : block 6 896=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_15 : block 6 960=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_16 : block 6 1024=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_17 : block 6 1088=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_18 : block 6 1152=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_19 : block 6 1216=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_20 : block 6 1280=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_21 : block 6 1344=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_22 : block 6 1408=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_23 : block 6 1472=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_24 : block 6 1536=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_25 : block 6 1600=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_26 : block 6 1664=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_27 : block 6 1728=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_28 : block 6 1792=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_29 : block 6 1856=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_30 : block 6 1920=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_31 : block 6 1984=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_32 : block 6 2048=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_33 : block 6 2112=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_34 : block 6 2176=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_35 : block 6 2240=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_36 : block 6 2304=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_37 : block 6 2368=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_38 : block 6 2432=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_39 : block 6 2496=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_40 : block 6 2560=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_41 : block 6 2624=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_42 : block 6 2688=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_43 : block 6 2752=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_44 : block 6 2816=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_45 : block 6 2880=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_46 : block 6 2944=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_47 : block 6 3008=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_48 : block 6 3072=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_49 : block 6 3136=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_50 : block 6 3200=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_51 : block 6 3264=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_52 : block 6 3328=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_53 : block 6 3392=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_54 : block 6 3456=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_55 : block 6 3520=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_56 : block 6 3584=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_57 : block 6 3648=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_58 : block 6 3712=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_59 : block 6 3776=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_60 : block 6 3840=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_61 : block 6 3904=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_62 : block 6 3968=true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem b_63 : block 6 4032=true := by decide +kernel

private theorem certificate : block 12 0=true := by
  exact (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_0,b_1⟩),(Bool.and_eq_true_iff.mpr ⟨b_2,b_3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_4,b_5⟩),(Bool.and_eq_true_iff.mpr ⟨b_6,b_7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_8,b_9⟩),(Bool.and_eq_true_iff.mpr ⟨b_10,b_11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_12,b_13⟩),(Bool.and_eq_true_iff.mpr ⟨b_14,b_15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_16,b_17⟩),(Bool.and_eq_true_iff.mpr ⟨b_18,b_19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_20,b_21⟩),(Bool.and_eq_true_iff.mpr ⟨b_22,b_23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_24,b_25⟩),(Bool.and_eq_true_iff.mpr ⟨b_26,b_27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_28,b_29⟩),(Bool.and_eq_true_iff.mpr ⟨b_30,b_31⟩)⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_32,b_33⟩),(Bool.and_eq_true_iff.mpr ⟨b_34,b_35⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_36,b_37⟩),(Bool.and_eq_true_iff.mpr ⟨b_38,b_39⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_40,b_41⟩),(Bool.and_eq_true_iff.mpr ⟨b_42,b_43⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_44,b_45⟩),(Bool.and_eq_true_iff.mpr ⟨b_46,b_47⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_48,b_49⟩),(Bool.and_eq_true_iff.mpr ⟨b_50,b_51⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_52,b_53⟩),(Bool.and_eq_true_iff.mpr ⟨b_54,b_55⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_56,b_57⟩),(Bool.and_eq_true_iff.mpr ⟨b_58,b_59⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨b_60,b_61⟩),(Bool.and_eq_true_iff.mpr ⟨b_62,b_63⟩)⟩)⟩)⟩)⟩)⟩)

/-- All odd parts up to 8191 have a common seed throughout each dyadic family. -/
theorem finite_seeds (u : ℕ) (hu : Odd u) (ub : u≤8191) : ∃ y, Seed u y := by
  obtain ⟨i,ei⟩ := hu
  have t := sound 12 0 i (Nat.zero_le _) (by norm_num;omega) certificate
  unfold test at t
  dsimp only at t
  split at t
  · have cases := of_decide_eq_true t
    rw [←ei] at cases
    rcases cases with h|h|h|h|h|h <;> rw [h]
    · exact ⟨_,prime_powers (p:=3) (by decide) (by decide) 0⟩
    · exact ⟨_,prime_powers (p:=3) (by decide) (by decide) 1⟩
    · exact ⟨_,prime_powers (p:=5) (by decide) (by decide) 1⟩
    · exact ⟨_,prime_powers (p:=7) (by decide) (by decide) 1⟩
    · exact ⟨_,prime_powers (p:=3) (by decide) (by decide) 2⟩
    · exact ⟨_,prime_powers (p:=13) (by decide) (by decide) 1⟩

  · obtain ⟨props,primes⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨low,lt,eq,bp,bq⟩ := of_decide_eq_true props
    obtain ⟨passp,passq⟩ := Bool.and_eq_true_iff.mp primes
    have seed := goldbach_seed (test_sound bp factorial_cert passp)
      (test_sound bq factorial_cert passq) low lt
    have eu : wit i+(2*i+1+1-wit i)-1=u := by omega
    rw [eu] at seed
    exact ⟨_,seed⟩

theorem finite_dyadic (a u : ℕ) (hu : Odd u) (ub : u≤8191) :
    ∃ x : ℕ, 0<x ∧ (x-1)%x.totient=2^a*u-1 := by
  obtain ⟨y,h⟩ := finite_seeds u hu ub
  exact ⟨_,dyadic h a⟩


/-- A prime power is covered by an explicit prime-power witness. -/
private def PrimePower (u : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ u=p^e

/-- At these odd parts, the representations involving 3 or equal primes
can occur, and ordinary Goldbach alone need not supply the desired pair. -/
private def Exceptional (u : ℕ) : Prop := (u-2).Prime ∨ ∃ p : ℕ, p.Prime ∧ u+1=2*p

private theorem ordinary_seed {u p q : ℕ} (hu : Odd u) (big : 8191<u) (hn : ¬Exceptional u)
    (hp : p.Prime) (hq : q.Prime) (le : p≤q) (eq : p+q=u+1) : ∃ y, Seed u y := by
  have pq : p<q := by
    by_contra! h
    exact hn (Or.inr ⟨p,hp,by omega⟩)
  have p2 : p≠2 := by
    rintro rfl
    obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
    omega
  have p3 : p≠3 := by
    rintro rfl
    apply hn
    exact Or.inl (show (u-2).Prime from (by rwa [show u-2=q by omega]))
  have p4 : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
  have seed := goldbach_seed hp hq (by have := hp.two_le;omega) pq
  rw [show p+q-1=u by omega] at seed
  exact ⟨_,seed⟩

private theorem extended_seed {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (low : 5≤p) (lt : p<q) :
    ∃ y, Seed (q^j*(p^i*(p+q-1))) y := by
  have h := multiply_power (goldbach_seed hp hq low lt) hp (dvd_mul_right p q) i
  have dq : q∣p^i*(p*q) := (dvd_mul_left q p).trans (dvd_mul_left (p*q) (p^i))
  exact ⟨_,multiply_power h hq dq j⟩

/-- Ordinary binary Goldbach on odd parts outside the two exceptional
forms, after removing prime powers and the finite certified range. -/
def H1 : Prop := ∀ u : ℕ, Odd u → 8191<u → ¬(∃ p e : ℕ, p.Prime ∧ u=p^e) → ¬((u-2).Prime ∨ ∃ p : ℕ, p.Prime ∧ u+1=2*p) →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≤q ∧ p+q=u+1

/-- On the exceptional forms, it suffices to find a sum of distinct primes
after dividing out any powers of those same two primes. -/
def H2 : Prop := ∀ u : ℕ, Odd u → 8191<u → ¬(∃ p e : ℕ, p.Prime ∧ u=p^e) → ((u-2).Prime ∨ ∃ p : ℕ, p.Prime ∧ u+1=2*p) →
  ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ 5≤p ∧ p<q ∧ u=q^j*(p^i*(p+q-1))

theorem main : H1 → H2 → OMA.R_oeis_a268597_R1.H2 := by
  intro h1 h2 n _hn
  obtain ⟨a,u,odd,he⟩ := Nat.exists_eq_two_pow_mul_odd (show n+1≠0 by omega)
  suffices ex : ∃ y, Seed u y by
    obtain ⟨y,hy⟩ := ex
    obtain ⟨pos,eq⟩ := dyadic hy a
    exact ⟨_,pos,by omega⟩
  by_cases small : u≤8191
  · exact finite_seeds u odd small
  by_cases power : PrimePower u
  · obtain ⟨p,e,hp,eu⟩ := power
    have low : 3≤p := by
      have := hp.two_le
      by_contra! bad
      have ep : p=2 := by omega
      subst p
      cases e with
      | zero => simp at eu;omega
      | succ e =>
        have div : 2∣u := by rw [eu,pow_succ];exact dvd_mul_left _ _
        exact odd.not_two_dvd_nat div
    rw [eu]
    exact ⟨_,prime_powers hp low e⟩
  by_cases exc : Exceptional u
  · obtain ⟨p,q,i,j,hp,hq,low,lt,eu⟩ := h2 u odd (by omega) power exc
    rw [eu]
    exact extended_seed hp hq low lt
  · obtain ⟨p,q,hp,hq,le,eq⟩ := h1 u odd (by omega) power exc
    exact ordinary_seed odd (by omega) exc hp hq le eq

end OMA.R_oeis_a268597_R1_H2_R1
